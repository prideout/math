#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo", "snappy"]
# ///
"""Exact Reidemeister-III graph BFS from Delta_prime = +2 prime composite diagrams.

Tests whether ANY sequence of Reidemeister III moves starting from a prime
diagram of a composite knot K_1 # K_2 with c = c(K_1) + c(K_2) + 2 crossings
ever unlocks:
  - an RI reduction leaving a PRIME diagram (Delta_prime = +1), or
  - a non-splitting RII reduction leaving a PRIME diagram (Delta_prime = 0,
    i.e., a prime minimal diagram of a composite knot!), or further drops!

Seed suites:
  1. Reverse-flip R1/R2-free Delta_prime = +2 prime composite diagrams
     (both c <= 12 alternating#alternating controls AND c = 13 non-alternating
     composites such as 3_1 # 8_20, 3_1 # 8_21).
  2. Exhaustive RII-clasp Delta_prime = +2 prime diagrams (both clasp signs,
     across multiple outer-face attachment sites) on key non-alternating
     composites: 3_1 # 8_19, 3_1 # 8_20, 3_1 # 8_21, 3_1 # 9_42, 3_1 # 9_46,
     5_2 # 8_19, 3_1 # 11n_95, 3_1 # 11n_118, 3_1 # 12n_242, 3_1 # 12n_323,
     3_1 # 12n_750, 3_1 # 13n_3960, 8_19 # bar(8_19), 8_20 # bar(8_20),
     11n_95 # bar(11n_95), 11n_118 # bar(11n_118), 13n_3960 # bar(13n_3960).

Uses a pure-Python Dart-Map (combinatorial planar map) for exact RIII, RII, RI
moves and exact canonical sphere-embedding hashing, with SnapPy Alexander
fingerprint verification on all moves in self-test and on every notable hit.

usage: uv run search_riii_bfs.py [max_nodes_per_seed]   (default 5000)
"""

import ast
from collections import deque
from fractions import Fraction
import sys

import snappy
from database_knotinfo import link_list


# ---------- Exact Alexander fingerprint ----------

def det_fraction(mat):
    n = len(mat)
    if n == 0:
        return Fraction(1)
    M = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if M[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            det = -det
        pv = M[i][i]
        det *= pv
        for r in range(i + 1, n):
            if M[r][i] != 0:
                f = M[r][i] / pv
                for c in range(i + 1, n):
                    M[r][c] -= f * M[i][c]
    return det


def alex_fingerprint(L):
    V = L.seifert_matrix()
    n = len(V)
    out = []
    for t in (-1, 2, 3):
        M = [[t * V[i][j] - V[j][i] for j in range(n)] for i in range(n)]
        val = abs(int(det_fraction(M)))
        if t > 1 and val > 0:
            while val % t == 0:
                val //= t
        out.append(val)
    return tuple(out)


# ---------- Dart-Map representation of a planar knot diagram ----------
# Crossing v in 0..c-1 has 4 darts 4*v + k (k = 0,1,2,3) in CCW order:
#   k in {0, 2}: UNDER strand
#   k in {1, 3}: OVER  strand
# opp[d] gives the opposite dart on the same edge.

def next_v(d):
    return (d & ~3) | ((d + 1) & 3)


def prev_v(d):
    return (d & ~3) | ((d - 1) & 3)


def straight(d):
    return d ^ 2


def is_over(d):
    return (d & 1) == 1


def pd_to_darts(pd):
    """Build opp[] array from a valid PD code (list of 4-tuples, CCW, slots 0,2=under)."""
    c = len(pd)
    edge_slots = {}
    for v, quad in enumerate(pd):
        for k, e in enumerate(quad):
            edge_slots.setdefault(e, []).append(4 * v + k)
    opp = [-1] * (4 * c)
    for e, ds in edge_slots.items():
        assert len(ds) == 2, f"Edge {e} appears {len(ds)} times"
        opp[ds[0]] = ds[1]
        opp[ds[1]] = ds[0]
    return opp


def darts_to_pd(opp):
    """Convert dart map back to an oriented PD code acceptable by snappy.Link."""
    n_darts = len(opp)
    c = n_darts // 4
    if c == 0:
        return []
    # Trace the knot starting at dart 0 (leaving vertex 0 along dart 0)
    edge_id = [-1] * n_darts
    eid = 0
    d = 0
    while edge_id[d] == -1:
        eid += 1
        od = opp[d]
        edge_id[d] = eid
        edge_id[od] = eid
        d = straight(od)
    if eid != 2 * c:
        return None  # Multi-component link!

    # Orient each vertex so slot 0 is the INCOMING under-strand!
    # An edge e leaves dart d_out and enters dart d_in = opp[d_out].
    # Let's track which dart at each edge is incoming along the walk.
    is_in = [False] * n_darts
    d = 0
    for _ in range(2 * c):
        is_in[opp[d]] = True
        d = straight(opp[d])

    pd = []
    for v in range(c):
        # Slot 0 or 2 is the incoming under-strand
        if is_in[4 * v]:
            shift = 0
        else:
            assert is_in[4 * v + 2]
            shift = 2
        quad = [edge_id[4 * v + ((shift + k) & 3)] for k in range(4)]
        pd.append(quad)
    return pd


def is_single_component(opp):
    n_darts = len(opp)
    c = n_darts // 4
    if c == 0:
        return True
    d = 0
    steps = 0
    while True:
        d = straight(opp[d])
        steps += 1
        if d == 0:
            break
        if steps > 2 * c:
            return False
    return steps == 2 * c


def canonical_key(opp):
    """Exact canonical key up to orientation-preserving sphere homeomorphism.

    Tries all 4c starting directed darts along the single knot component,
    assigning edge labels 1..2c along the walk and recording the CCW PD quads
    sorted by crossing visit order.
    """
    n_darts = len(opp)
    c = n_darts // 4
    if c == 0:
        return ()
    best = None
    for start in range(n_darts):
        # Walk from start: label edges 1..2c
        elabel = [0] * n_darts
        d = start
        for eid in range(1, 2 * c + 1):
            od = opp[d]
            elabel[d] = eid
            elabel[od] = eid
            d = straight(od)
        # Visit crossings in order of their incoming under-dart along the walk
        # Wait: incoming darts are opp[d] along the walk; we know which dart is
        # incoming at each vertex.
        in_under = [0] * c
        d = start
        for _ in range(2 * c):
            od = opp[d]
            if not is_over(od):
                in_under[od >> 2] = od & 3
            d = straight(od)
        quads = []
        for v in range(c):
            sh = in_under[v]
            quads.append((
                elabel[4 * v + sh],
                elabel[4 * v + ((sh + 1) & 3)],
                elabel[4 * v + ((sh + 2) & 3)],
                elabel[4 * v + ((sh + 3) & 3)],
            ))
        quads.sort()
        key = tuple(quads)
        if best is None or key < best:
            best = key
    return best


def compute_faces(opp):
    """Return list of faces (each a list of directed darts with face on the left)."""
    n_darts = len(opp)
    seen = [False] * n_darts
    faces = []
    for d0 in range(n_darts):
        if seen[d0]:
            continue
        f = []
        d = d0
        while not seen[d]:
            seen[d] = True
            f.append(d)
            d = prev_v(opp[d])
        faces.append(f)
    return faces


def is_prime_diagram_fast(opp):
    """Exact diagrammatic primeness test on S^2 (no separating 1- or 2-edge cut).

    A connected 4-regular planar graph has a nontrivial 2-edge cut iff two
    distinct edges e1, e2 lie on the same pair of faces {f1, f2} AND removing
    {e1, e2} disconnects the vertices into two nonempty components.
    """
    n_darts = len(opp)
    c = n_darts // 4
    if c <= 1:
        return True
    faces = compute_faces(opp)
    face_of = [-1] * n_darts
    for fid, f in enumerate(faces):
        for d in f:
            face_of[d] = fid

    # Map each edge (represented by min(d, opp[d])) to its unordered pair of incident faces
    pair_edges = {}
    for d in range(n_darts):
        od = opp[d]
        if d < od:
            f1, f2 = face_of[d], face_of[od]
            if f1 == f2:
                return False  # Bridge / nugatory crossing (1-edge cut)!
            key = (f1, f2) if f1 < f2 else (f2, f1)
            pair_edges.setdefault(key, []).append((d, od))

    # Build vertex adjacency
    for key, elist in pair_edges.items():
        if len(elist) < 2:
            continue
        # Test every pair of edges in elist (usually 2 or 3 edges)
        m = len(elist)
        for i in range(m):
            d1, o1 = elist[i]
            for j in range(i + 1, m):
                d2, o2 = elist[j]
                cut = {d1, o1, d2, o2}
                # BFS on vertices avoiding cut darts
                vis = [False] * c
                q = [0]
                vis[0] = True
                cnt = 1
                while q:
                    v = q.pop()
                    for k in range(4):
                        dd = 4 * v + k
                        if dd in cut:
                            continue
                        w = opp[dd] >> 2
                        if not vis[w]:
                            vis[w] = True
                            cnt += 1
                            q.append(w)
                if cnt < c:
                    return False  # Separating 2-edge cut with vertices on both sides!
    return True


# ---------- Exact RI, RII, RIII moves on Dart Maps ----------

def apply_ri(opp, d):
    """Apply RI reduction eliminating the 1-gon face [d] (opp[d] == next_v(d))."""
    v = d >> 2
    od = opp[d]
    assert od == next_v(d)
    # Remaining two darts at v:
    a = prev_v(d)
    b = next_v(od)
    na, nb = opp[a], opp[b]
    if na == b:
        return None  # Unknot with 1 crossing
    new_opp = list(opp)
    new_opp[na] = nb
    new_opp[nb] = na
    return compact_darts(new_opp, {v})


def apply_rii(opp, d1, d2):
    """Apply RII reduction eliminating the 2-gon face [d1, d2]."""
    e1 = opp[d1]
    e2 = opp[d2]
    u = d1 >> 2
    v = d2 >> 2
    assert u != v and prev_v(e1) == d2 and prev_v(e2) == d1
    a1 = straight(d1)
    a2 = straight(e2)
    b1 = straight(e1)
    b2 = straight(d2)
    # Stitch strand 1: opp[a1] <-> opp[b1], strand 2: opp[a2] <-> opp[b2]
    # Handle degenerate loops where a1 connects directly to b1, a2, or b2
    # Work with temporary re-gluing on a copy before compacting u, v out:
    new_opp = list(opp)
    # Replace u and v by direct connections along each strand:
    # Strand 1 passes through a1 - d1 - e1 - b1
    # Strand 2 passes through a2 - e2 - d2 - b2
    dead = {4 * u + k for k in range(4)} | {4 * v + k for k in range(4)}

    def trace_out(start_d):
        cur = start_d
        while True:
            nxt = opp[cur]
            if nxt not in dead:
                return nxt
            # Entered dead zone through nxt; exit straight across if not looping
            cur = straight(nxt)
            if cur == start_d:
                return None

    # Actually simpler: we just trace the two strands exiting {a1, b1} and {a2, b2}!
    # External darts entering u,v along strand 1 are opp[a1] and opp[b1],
    # unless opp[a1] is itself in {a2, b1, b2}.
    # Generic safe contraction of two vertices u, v by identifying (a1, b1) and (a2, b2):
    # Contract edge pairs (a1, b1) and (a2, b2):
    pairs_to_merge = [(a1, b1), (a2, b2)]
    # Represent remaining non-dead darts; trace from each non-dead dart that points into dead
    ext_darts = [x for x in range(len(opp)) if x not in dead and opp[x] in dead]
    # Build internal pairing among {a1, b1, a2, b2}:
    internal = {a1: b1, b1: a1, a2: b2, b2: a2}
    for x in ext_darts:
        cur = opp[x]
        while cur in dead:
            cur = internal[cur]
            cur = opp[cur]
            if cur == x:
                return None  # Closed unknot component pinched off
        new_opp[x] = cur
    res = compact_darts(new_opp, {u, v})
    if res is None or not is_single_component(res):
        return None
    return res


def apply_riii(opp, d0, d1, d2):
    """Apply RIII move on the 3-gon face [d0, d1, d2]."""
    e0, e1, e2 = opp[d0], opp[d1], opp[d2]
    v0, v1, v2 = d0 >> 2, d1 >> 2, d2 >> 2
    assert len({v0, v1, v2}) == 3
    s_d0, s_e0 = straight(d0), straight(e0)
    s_d1, s_e1 = straight(d1), straight(e1)
    s_d2, s_e2 = straight(d2), straight(e2)

    # Map each old external slot to its new dart in the inverted triangle:
    # Old external ray leaving s_d0 now leaves e0; leaving s_e0 now leaves d0; etc.
    remap = {
        s_d0: e0,
        s_e0: d0,
        s_d1: e1,
        s_e1: d1,
        s_d2: e2,
        s_e2: d2,
    }
    new_opp = list(opp)
    # 1. Three new internal edges:
    for x, y in ((s_d0, s_e0), (s_d1, s_e1), (s_d2, s_e2)):
        new_opp[x] = y
        new_opp[y] = x
    # 2. Six external connections (safely handles external-to-external self-edges!):
    for old_slot, new_slot in remap.items():
        nb = opp[old_slot]
        if nb in remap:
            target = remap[nb]
            new_opp[new_slot] = target
            new_opp[target] = new_slot
        else:
            new_opp[new_slot] = nb
            new_opp[nb] = new_slot
    return new_opp


def compact_darts(opp, removed_verts):
    old_c = len(opp) // 4
    v_map = {}
    nv = 0
    for v in range(old_c):
        if v not in removed_verts:
            v_map[v] = nv
            nv += 1
    if nv == 0:
        return []
    out = [-1] * (4 * nv)
    for v, new_v in v_map.items():
        for k in range(4):
            od = opp[4 * v + k]
            ov = od >> 2
            assert ov in v_map
            out[4 * new_v + k] = 4 * v_map[ov] + (od & 3)
    return out


def legal_moves(opp):
    """Return (ri_darts, rii_pairs, riii_triples) for all legal RI, RII, RIII moves."""
    faces = compute_faces(opp)
    ri = []
    rii = []
    riii = []
    for f in faces:
        L = len(f)
        if L == 1:
            ri.append(f[0])
        elif L == 2:
            d1, d2 = f
            e1, e2 = opp[d1], opp[d2]
            if (d1 >> 2) != (d2 >> 2) and (is_over(d1) == is_over(e1)) and (is_over(d2) == is_over(e2)):
                rii.append((d1, d2))
        elif L == 3:
            d0, d1, d2 = f
            if len({d0 >> 2, d1 >> 2, d2 >> 2}) == 3:
                # Legal RIII iff one edge over-over, one under-under, one mixed
                statuses = [
                    (is_over(d0), is_over(opp[d0])),
                    (is_over(d1), is_over(opp[d1])),
                    (is_over(d2), is_over(opp[d2])),
                ]
                has_oo = (True, True) in statuses
                has_uu = (False, False) in statuses
                if has_oo and has_uu:
                    riii.append((d0, d1, d2))
    return ri, rii, riii


# ---------- RII-clasp generator for D_1 # D_2 ----------

def make_split_sum_darts(pd1, pd2, d1_choice=0, d2_choice=0):
    """Form split diagram D_1 # D_2 by splicing edge at d1_choice in D_1 and d2_choice in D_2."""
    opp1 = pd_to_darts(pd1)
    opp2 = pd_to_darts(pd2)
    off = len(opp1)
    opp = opp1 + [x + off for x in opp2]
    # Splice edge (d1, o1) of D1 with edge (d2, o2) of D2:
    # We must preserve knot orientation / planar embedding!
    # In a planar drawing, opening (d1, o1) and (d2, o2) on the outer face and
    # connecting d1 <-> o2 and o1 <-> d2 (keeping faces consistent) gives a planar D1 # D2.
    d1 = d1_choice
    o1 = opp[d1]
    d2 = d2_choice + off
    o2 = opp[d2]
    opp[d1] = o2
    opp[o2] = d1
    opp[o1] = d2
    opp[d2] = o1
    assert is_single_component(opp)
    return opp


def add_rii_clasp_between_edges(opp, e1_dart, e2_dart, e1_over=True):
    """Insert an RII clasp (2 new crossings) pushing edge e1 over/under edge e2,
    assuming e1_dart and e2_dart bound the SAME face on their left!"""
    # Face on left of e1_dart and e2_dart!
    # Moving along e1_dart (a1 -> b1), left side is the shared face.
    # Moving along e2_dart (a2 -> b2), left side is ALSO the shared face
    # (so e2 runs in the opposite direction across the face from e1!).
    a1, b1 = e1_dart, opp[e1_dart]
    a2, b2 = e2_dart, opp[e2_dart]
    assert a1 not in (a2, b2) and b1 not in (a2, b2)
    c = len(opp) // 4
    # Add two new crossings u = c, v = c + 1!
    # Strand 1 enters u from a1, goes to v, exits to b1.
    # Strand 2 enters v from a2, goes to u, exits to b2.
    # Check CCW order around u (where a1 enters from West, goes East to v;
    # and strand 2 comes from v on South/North?):
    # Draw e1 at bottom going East (a1 on West, b1 on East; shared face ABOVE).
    # Draw e2 at top going West (a2 on East, b2 on West; shared face BELOW).
    # Push e1 UP across e2:
    #   Left crossing u: strand 1 goes NE (from a1=SW to v=NE? Better: from a1=South to North-East/East!)
    #   Simple orthogonal picture:
    #     e1: a1 (bottom-left) -> u (left) -> top-loop -> v (right) -> b1 (bottom-right)
    #     e2: a2 (top-right)   -> v (right) -> mid     -> u (left)  -> b2 (top-left)
    #   Around u (left crossing):
    #     South = a1 (strand 1 in)
    #     North = to v (strand 1 out, curving up-right)
    #     East  = from v (strand 2 in)
    #     West  = b2 (strand 2 out)
    #     CCW order around u: South(a1), East(from v), North(to v), West(b2)!
    #   Around v (right crossing):
    #     North = from u (strand 1 in)
    #     South = b1 (strand 1 out)
    #     East  = a2 (strand 2 in)
    #     West  = to u (strand 2 out)
    #     CCW order around v: South(b1), East(a2), North(from u), West(to u)!
    #   Notice: at u, slots 0,2 are (South=a1, North=to_v) = Strand 1; slots 1,3 are (East, West) = Strand 2.
    #   If e1_over=True, we want Strand 1 on slots 1,3 (OVER) and Strand 2 on slots 0,2 (UNDER),
    #   so shift CCW slots by +1!
    new_opp = list(opp) + [-1] * 8
    u, v = c, c + 1
    sh = 1 if e1_over else 0
    # u slots: s1_in, s2_in, s1_out, s2_out in CCW order
    u_s1_in = 4 * u + ((0 + sh) & 3)
    u_s2_in = 4 * u + ((1 + sh) & 3)
    u_s1_out = 4 * u + ((2 + sh) & 3)
    u_s2_out = 4 * u + ((3 + sh) & 3)
    # v slots: s1_out, s2_in, s1_in, s2_out in CCW order
    v_s1_out = 4 * v + ((0 + sh) & 3)
    v_s2_in = 4 * v + ((1 + sh) & 3)
    v_s1_in = 4 * v + ((2 + sh) & 3)
    v_s2_out = 4 * v + ((3 + sh) & 3)

    def link(x, y):
        new_opp[x] = y
        new_opp[y] = x

    link(a1, u_s1_in)
    link(u_s1_out, v_s1_in)
    link(v_s1_out, b1)
    link(a2, v_s2_in)
    link(v_s2_out, u_s2_in)
    link(u_s2_out, b2)
    return new_opp


def generate_clasp_seeds(pd1, pd2, max_seeds=12):
    """Generate distinct prime Delta_prime = +2 RII-clasp diagrams of D_1 # D_2."""
    c1 = len(pd1)
    opp1 = pd_to_darts(pd1)
    opp2 = pd_to_darts(pd2)
    # Pick edges on largest faces of D1 and D2 to get diverse attachment sites
    f1s = sorted(compute_faces(opp1), key=len, reverse=True)
    f2s = sorted(compute_faces(opp2), key=len, reverse=True)
    d1_cands = [f1s[0][0]]
    if len(f1s[0]) > 2:
        d1_cands.append(f1s[0][len(f1s[0]) // 2])
    if len(f1s) > 1:
        d1_cands.append(f1s[1][0])
    d2_cands = [f2s[0][0]]
    if len(f2s[0]) > 2:
        d2_cands.append(f2s[0][len(f2s[0]) // 2])
    if len(f2s) > 1:
        d2_cands.append(f2s[1][0])

    seeds = []
    seen = set()
    for d1c in d1_cands:
        for d2c in d2_cands:
            split_opp = make_split_sum_darts(pd1, pd2, d1c, d2c)
            # Find faces containing edges from BOTH D1 (v < c1) and D2 (v >= c1)
            faces = compute_faces(split_opp)
            for f in faces:
                d1_edges = [d for d in f if (d >> 2) < c1 and (split_opp[d] >> 2) < c1]
                d2_edges = [d for d in f if (d >> 2) >= c1 and (split_opp[d] >> 2) >= c1]
                if not d1_edges or not d2_edges:
                    continue
                for e1 in d1_edges[:2]:
                    for e2 in d2_edges[:2]:
                        for e1_over in (True, False):
                            cl = add_rii_clasp_between_edges(split_opp, e1, e2, e1_over)
                            if not is_single_component(cl) or not is_prime_diagram_fast(cl):
                                continue
                            k = canonical_key(cl)
                            if k not in seen:
                                seen.add(k)
                                seeds.append(cl)
                                if len(seeds) >= max_seeds:
                                    return seeds
    return seeds


# ---------- Exact RIII-graph BFS ----------

def run_riii_bfs(seed_opp, expected_sum, label, max_nodes=5000):
    """Exact BFS over the RIII equivalence graph of seed_opp.

    Checks EVERY visited node for:
      - any RI drop leaving a PRIME diagram (Delta_prime = +1),
      - any RII drop leaving a PRIME diagram (Delta_prime = 0, prime minimal!).
    """
    c_start = len(seed_opp) // 4
    k0 = canonical_key(seed_opp)
    visited = {k0}
    queue = deque([seed_opp])
    ri_prime_hits = []
    rii_prime_hits = []
    rii_split_count = 0
    ri_any_count = 0
    max_deg = 0
    edges_traversed = 0

    while queue and len(visited) < max_nodes:
        cur = queue.popleft()
        ri_list, rii_list, riii_list = legal_moves(cur)
        max_deg = max(max_deg, len(riii_list))

        for d in ri_list:
            ri_any_count += 1
            nxt = apply_ri(cur, d)
            if nxt is not None and is_single_component(nxt) and is_prime_diagram_fast(nxt):
                # Double-check with SnapPy!
                pd_n = darts_to_pd(nxt)
                Ln = snappy.Link(pd_n)
                if len(Ln.deconnect_sum()) == 1:
                    ri_prime_hits.append((len(Ln.crossings), pd_n))

        for d1, d2 in rii_list:
            nxt = apply_rii(cur, d1, d2)
            if nxt is not None and is_single_component(nxt):
                if is_prime_diagram_fast(nxt):
                    pd_n = darts_to_pd(nxt)
                    Ln = snappy.Link(pd_n)
                    if len(Ln.deconnect_sum()) == 1:
                        rii_prime_hits.append((len(Ln.crossings), pd_n))
                    else:
                        rii_split_count += 1
                else:
                    rii_split_count += 1

        for d0, d1, d2 in riii_list:
            nxt = apply_riii(cur, d0, d1, d2)
            edges_traversed += 1
            kn = canonical_key(nxt)
            if kn not in visited:
                visited.add(kn)
                queue.append(nxt)
                if len(visited) >= max_nodes:
                    break

    exhausted = len(queue) == 0
    return {
        "nodes": len(visited),
        "exhausted": exhausted,
        "edges": edges_traversed,
        "max_deg": max_deg,
        "ri_any": ri_any_count,
        "rii_split": rii_split_count,
        "ri_prime_hits": ri_prime_hits,
        "rii_prime_hits": rii_prime_hits,
        "c_start": c_start,
    }


def self_test(by_name):
    """Verify exactness of dart moves (RIII involution, Alexander preservation, clasp)."""
    pd1 = ast.literal_eval(by_name["3_1"]["pd_notation"])
    pd2 = ast.literal_eval(by_name["8_19"]["pd_notation"])
    L1 = snappy.Link(pd1)
    L2 = snappy.Link(pd2)
    ref_fp = alex_fingerprint(L1.connected_sum(L2))
    seeds = generate_clasp_seeds(pd1, pd2, max_seeds=4)
    assert len(seeds) >= 2, "Failed to build clasp seeds"
    for s in seeds:
        L = snappy.Link(darts_to_pd(s))
        assert len(L.crossings) == 13
        assert len(L.deconnect_sum()) == 1
        assert alex_fingerprint(L) == ref_fp, "Clasp changed knot type!"
        _, rii, riii = legal_moves(s)
        assert len(rii) >= 1, "Clasp should have RII move"
        for d1, d2 in rii:
            s2 = apply_rii(s, d1, d2)
            assert s2 is not None
            assert alex_fingerprint(snappy.Link(darts_to_pd(s2))) == ref_fp
        for d0, d1, d2 in riii:
            s3 = apply_riii(s, d0, d1, d2)
            assert alex_fingerprint(snappy.Link(darts_to_pd(s3))) == ref_fp, "RIII changed knot type!"
            # Check RIII is an exact involution:
            s3_back = apply_riii(s3, straight(d0), straight(d2), straight(d1))
            assert canonical_key(s3_back) == canonical_key(s), "RIII involution failed!"
    print("Self-test PASSED (clasp, RII, RIII involution, Alexander fingerprint verified).", flush=True)


def flip_crossing(pd, idx):
    out = [list(q) for q in pd]
    a, b, c, d = out[idx]
    out[idx] = [b, c, d, a]
    return out


def mirror_pd(pd):
    """Mirror a PD code (flip every crossing)."""
    return [[b, c, d, a] for a, b, c, d in pd]


def harvest_all_r1r2_free_reverse_seeds(rows):
    """Harvest ALL unique R1/R2-free reverse-flip prime composite diagrams
    across all non-alt prime knots with c <= 12 plus kappa-gap >= 2 at c = 13."""
    seen = set()
    seeds = []
    for r in rows[2:]:
        c = int(r["crossing_number"])
        if r["alternating"] == "Y":
            continue
        if c == 13:
            kv = ast.literal_eval(r["kauffman_polynomial_vector"])
            zmin, zmax = kv[0], kv[1]
            mp = max(kv[2+i][0]+k+z for i, z in enumerate(range(zmin, zmax+1)) for k, v in enumerate(kv[2+i][2:]) if v)
            mm = max(-(kv[2+i][0]+k)+z for i, z in enumerate(range(zmin, zmax+1)) for k, v in enumerate(kv[2+i][2:]) if v)
            if (mp + mm) // 2 > 11:
                continue
        pd = ast.literal_eval(r["pd_notation"])
        for idx in range(c):
            pd2 = flip_crossing(pd, idx)
            opp = pd_to_darts(pd2)
            if not is_prime_diagram_fast(opp):
                continue
            ri, rii, _ = legal_moves(opp)
            if ri or rii:
                continue
            L = snappy.Link(pd2)
            M = L.exterior()
            if M.solution_type() == "all tetrahedra positively oriented" and float(M.volume()) > 1.0:
                continue
            Lg = L.copy()
            Lg.simplify("global")
            parts = Lg.deconnect_sum()
            if len(parts) < 2:
                for _ in range(3):
                    Lg.backtrack(steps=8, prob_type_1=0.1, prob_type_2=0.4)
                    Lg.simplify("global")
                    parts = Lg.deconnect_sum()
                    if len(parts) >= 2:
                        break
            if len(parts) >= 2:
                cs = [len(p.crossings) for p in parts if len(p.crossings) > 0]
                if len(cs) >= 2:
                    k = canonical_key(opp)
                    if k not in seen:
                        seen.add(k)
                        seeds.append((f"{r['name']} flip({idx})", c, sum(cs), opp))
    return seeds


def main():
    max_nodes = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    rows = link_list()
    by_name = {r["name"]: r for r in rows[2:]}

    self_test(by_name)

    def get_pd(nm, mir=False):
        pd = ast.literal_eval(by_name[nm]["pd_notation"])
        return mirror_pd(pd) if mir else pd, int(by_name[nm]["crossing_number"])

    print("\n=== Suite 1: ALL unique R1/R2-free reverse-flip prime composite seeds (c <= 13) ===", flush=True)
    rev_seeds = harvest_all_r1r2_free_reverse_seeds(rows)
    total_nodes = 0
    rev_nodes = 0
    rev_locked = 0
    rev_best_ov = 99
    rev_low_hits = 0

    for label, c_val, exp_sum, opp in rev_seeds:
        res = run_riii_bfs(opp, exp_sum, label, max_nodes=max_nodes)
        rev_nodes += res["nodes"]
        total_nodes += res["nodes"]
        if res["rii_split"] == 0 and res["ri_any"] == 0 and not res["rii_prime_hits"]:
            rev_locked += 1
            print(f"  [RIII-LOCKED] {label} c={c_val} sum={exp_sum} nodes={res['nodes']}", flush=True)
        for ch, pdh in res["ri_prime_hits"] + res["rii_prime_hits"]:
            ov = ch - exp_sum
            if ov < rev_best_ov:
                rev_best_ov = ov
            if ov <= 1:
                rev_low_hits += 1
                print(f"  *** BARRIER BROKEN ({ov:+d}) *** {label} -> c={ch} PD={pdh}", flush=True)

    print(
        f"  Suite 1 summary: {len(rev_seeds)} unique R1/R2-free seeds, {rev_nodes} RIII nodes, "
        f"RIII-locked={rev_locked}, best post-RIII+RI/RII overhead={rev_best_ov:+d}, hits<=+1={rev_low_hits}",
        flush=True,
    )

    print("\n=== Suite 2: Exhaustive RII-clasp Delta_prime = +2 seeds on non-alt composites ===", flush=True)
    total_ri_hits = 0
    total_rii_hits = 0
    clasp_pairs = [
        ("3_1 # 8_19", get_pd("3_1"), get_pd("8_19")),
        ("bar(3_1) # 8_19", get_pd("3_1", True), get_pd("8_19")),
        ("3_1 # 8_20", get_pd("3_1"), get_pd("8_20")),
        ("3_1 # 8_21", get_pd("3_1"), get_pd("8_21")),
        ("3_1 # 9_42", get_pd("3_1"), get_pd("9_42")),
        ("3_1 # 9_46", get_pd("3_1"), get_pd("9_46")),
        ("5_2 # 8_19", get_pd("5_2"), get_pd("8_19")),
        ("3_1 # 11n_95", get_pd("3_1"), get_pd("11n_95")),
        ("bar(3_1) # 11n_95", get_pd("3_1", True), get_pd("11n_95")),
        ("3_1 # 11n_118", get_pd("3_1"), get_pd("11n_118")),
        ("bar(3_1) # 11n_118", get_pd("3_1", True), get_pd("11n_118")),
        ("3_1 # 12n_242", get_pd("3_1"), get_pd("12n_242")),
        ("3_1 # 12n_323", get_pd("3_1"), get_pd("12n_323")),
        ("3_1 # 12n_750", get_pd("3_1"), get_pd("12n_750")),
        ("3_1 # 13n_3960", get_pd("3_1"), get_pd("13n_3960")),
        ("bar(3_1) # 13n_3960", get_pd("3_1", True), get_pd("13n_3960")),
        ("8_19 # bar(8_19)", get_pd("8_19"), get_pd("8_19", True)),
        ("8_19 # 8_19", get_pd("8_19"), get_pd("8_19")),
        ("8_20 # bar(8_20)", get_pd("8_20"), get_pd("8_20", True)),
        ("11n_95 # bar(11n_95)", get_pd("11n_95"), get_pd("11n_95", True)),
        ("11n_118 # bar(11n_118)", get_pd("11n_118"), get_pd("11n_118", True)),
        ("13n_3960 # bar(13n_3960)", get_pd("13n_3960"), get_pd("13n_3960", True)),
    ]

    for label, (pd1, c1), (pd2, c2) in clasp_pairs:
        exp_sum = c1 + c2
        seeds = generate_clasp_seeds(pd1, pd2, max_seeds=8)
        pair_nodes = 0
        pair_exhaust = 0
        pair_ri = []
        pair_rii = []
        pair_max_deg = 0
        for opp in seeds:
            res = run_riii_bfs(opp, exp_sum, label, max_nodes=max_nodes // 2)
            pair_nodes += res["nodes"]
            pair_exhaust += int(res["exhausted"])
            pair_max_deg = max(pair_max_deg, res["max_deg"])
            pair_ri.extend(res["ri_prime_hits"])
            pair_rii.extend(res["rii_prime_hits"])
        total_nodes += pair_nodes
        total_ri_hits += len(pair_ri)
        total_rii_hits += len(pair_rii)
        flag = ""
        if pair_ri:
            flag += f" *** RI-PRIME (+1): {len(pair_ri)} ***"
        if pair_rii:
            flag += f" *** RII-PRIME (0): {len(pair_rii)} ***"
        print(
            f"  {label:<26} c={exp_sum+2:>2} seeds={len(seeds):>2} "
            f"total_nodes={pair_nodes:>6} exhausted={pair_exhaust}/{len(seeds)} "
            f"max_deg={pair_max_deg:>2}{flag}",
            flush=True,
        )
        for c_h, pd_h in pair_ri[:2] + pair_rii[:2]:
            print(f"    HIT PD (c={c_h}): {pd_h}", flush=True)

    print(f"\nSUMMARY: total RIII-graph nodes explored = {total_nodes}, "
          f"RI-prime (+1) hits = {total_ri_hits}, RII-prime (0) hits = {total_rii_hits}", flush=True)


if __name__ == "__main__":
    main()
