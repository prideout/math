#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo", "snappy"]
# ///
"""Exhaustively check Ozawa's primeness conjecture for prime adequate knot diagrams
up to 12 crossings (and thereby settle exact crossing-number additivity for all
adequate # (gap-1) composites with c(K_1) + c(K_2) <= 13, including 3_1 # 9_42,
3_1 # 9_46, and 5_2 # 8_19).

Method:
1. By Menasco (1984) and Kauffman-Murasugi-Thistlethwaite (1987), every prime,
   reduced, single-component 4-regular plane shadow G on c vertices admits an
   alternating crossing assignment representing a prime alternating knot of
   crossing number c.
2. By Menasco-Thistlethwaite's proof of Tait's Flyping Conjecture (1993), G is
   related by a finite sequence of flypes (up to sphere homeomorphism) to the
   tabulated alternating diagram of that prime alternating knot in KnotInfo.
3. Taking the complete flype-closure of all tabulated prime alternating diagrams
   with c crossings therefore yields 100% of all c-crossing prime knot shadows.
4. On every shadow G, we exhaustively test all 2^{c-1} crossing sign assignments
   (up to mirroring) for A- and B-adequacy.
5. Every non-alternating prime adequate diagram is identified via SnapPy (or
   certified hyperbolic) to verify that ZERO composite knots arise.

usage: uv run check_adequate_prime.py [max_c]   (default max_c=11; 12 takes ~1-2 min)
"""

import ast
import sys
from collections import Counter, deque

from database_knotinfo import link_list


def pd_to_shadow(pd):
    """Convert KnotInfo PD notation [[a,b,c,d], ...] to dart array `al` of length 4*n.

    In KnotInfo PD notation, each crossing [a,b,c,d] lists its 4 incident edges in
    counterclockwise cyclic order around the crossing.
    """
    n = len(pd)
    edge_darts = {}
    al = [-1] * (4 * n)
    for v, quad in enumerate(pd):
        for i, e in enumerate(quad):
            d = 4 * v + i
            if e in edge_darts:
                other = edge_darts[e]
                al[d] = other
                al[other] = d
            else:
                edge_darts[e] = d
    assert all(x != -1 for x in al), "Unmatched dart in PD code"
    return al


def is_single_component(al):
    """Check that the 4-regular shadow has a single knot component."""
    n4 = len(al)
    seen = [False] * n4
    d = 0
    cnt = 0
    while not seen[d]:
        seen[d] = True
        d2 = al[d]
        seen[d2] = True
        cnt += 2
        d = (d2 & ~3) | ((d2 + 2) & 3)
    return cnt == n4


# OEIS A264759 counts prime knot shadows up to reflection.
OEIS_A264759 = {
    3: 1, 4: 1, 5: 2, 6: 3, 7: 10, 8: 27, 9: 101, 10: 364,
    11: 1610, 12: 7202, 13: 34659,
}


def canonical_shadow(al):
    """Canonical tuple for a connected 4-regular plane graph up to S^2 homeomorphism."""
    n4 = len(al)
    n = n4 // 4
    best = None
    for start in range(n4):
        for step in (1, 3):
            vmap = [-1] * n
            voff = [0] * n
            order = [0] * n
            v0 = start >> 2
            vmap[v0] = 0
            voff[v0] = start & 3
            order[0] = v0
            tail = 1
            code = [0] * n4
            idx = 0
            pruned = False
            for head in range(n):
                u = order[head]
                off = voff[u]
                u4 = 4 * u
                for k in range(4):
                    d = u4 + ((off + k * step) & 3)
                    od = al[d]
                    w = od >> 2
                    if vmap[w] == -1:
                        vmap[w] = tail
                        voff[w] = od & 3
                        order[tail] = w
                        tail += 1
                    wk = ((od & 3) - voff[w]) & 3
                    if step == 3:
                        wk = (-wk) & 3
                    val = 4 * vmap[w] + wk
                    if best is not None and val != best[idx]:
                        if val > best[idx]:
                            pruned = True
                            break
                        else:
                            # Definitely better from here on
                            best = None
                    code[idx] = val
                    idx += 1
                if pruned:
                    break
            if not pruned:
                best = tuple(code)
    return best


def compute_faces(al):
    """Compute faces of the plane graph `al`.

    Each directed dart d (leaving vertex d>>2 along edge {d, al[d]}) has a face
    to its left, traced by d -> next_ccw(al[d]) = (al[d] & ~3) | ((al[d] + 1) & 3).
    Returns (dart_to_face, faces_list) where faces_list[f] is list of darts on face f.
    """
    n4 = len(al)
    d2f = [-1] * n4
    faces = []
    for d0 in range(n4):
        if d2f[d0] != -1:
            continue
        f = len(faces)
        cyc = []
        d = d0
        while d2f[d] == -1:
            d2f[d] = f
            cyc.append(d)
            od = al[d]
            d = (od & ~3) | ((od + 1) & 3)
        faces.append(cyc)
    return d2f, faces


def is_prime_shadow(al):
    """Return True iff no 2-edge cut separates the vertex set into two nonempty parts."""
    n = len(al) // 4
    d2f, faces = compute_faces(al)
    # Edges are pairs (d, al[d]) with d < al[d]; adjacent faces are (d2f[d], d2f[al[d]])
    by_face_pair = {}
    for d in range(len(al)):
        od = al[d]
        if d < od:
            f1, f2 = d2f[d], d2f[od]
            if f1 == f2:
                return False  # bridge / nugatory crossing!
            key = (f1, f2) if f1 < f2 else (f2, f1)
            by_face_pair.setdefault(key, []).append((d, od))
    # Any 2-edge cut corresponds to two edges sharing the same unordered pair of faces!
    for edges in by_face_pair.values():
        if len(edges) < 2:
            continue
        for i in range(len(edges)):
            for j in range(i + 1, len(edges)):
                e1 = edges[i]
                e2 = edges[j]
                banned = {e1[0], e1[1], e2[0], e2[1]}
                # BFS on vertices avoiding banned darts
                seen = [False] * n
                q = deque([0])
                seen[0] = True
                cnt = 1
                while q:
                    u = q.popleft()
                    for k in range(4):
                        dd = 4 * u + k
                        if dd in banned:
                            continue
                        w = al[dd] >> 2
                        if not seen[w]:
                            seen[w] = True
                            cnt += 1
                            q.append(w)
                if cnt < n:
                    return False
    return True


def all_flypes(al):
    """Generate all shadows obtained from `al` by a single flype."""
    n4 = len(al)
    n = n4 // 4
    d2f, faces = compute_faces(al)
    results = []

    for x in range(n):
        for i in range(4):
            # Adjacent darts d0, d1 at x entering the tangle T
            # In CCW order around x: d0 = 4x+i, d1 = 4x+(i+1), d2 = 4x+(i+2), d3 = 4x+(i+3)
            # Face between d0 and d1 is d2f[al[d0]]? Let's check left-face convention:
            # Left of d0 is the face containing corner (d0, d1) -> wait:
            # trace: d0 -> al[d0] -> next_ccw(al[d0]). So the corner BEFORE d0 at x is
            # (prev_ccw(d0), d0). Let's verify:
            # At vertex u, entering along od = al[d], turning to next_ccw(od) keeps the face
            # to the LEFT of directed dart od->next_ccw, i.e., between od and next_ccw(od) in CCW order!
            # Wait: entering along od (from outside into u) and leaving along next_ccw(od)
            # means the face is in the sector from od to next_ccw(od) CCW!
            # So d2f[d] is the face in the sector from prev_ccw(d) to d (clockwise from d = between d-1 and d)!
            # Let's check both ways cleanly using face adjacency directly:
            d0 = 4 * x + i
            d1 = 4 * x + ((i + 1) & 3)
            d2 = 4 * x + ((i + 2) & 3)
            d3 = 4 * x + ((i + 3) & 3)
            # The 4 faces around x in CCW order:
            # Between d3 and d0: f_30 = d2f[d0]
            # Between d0 and d1: f_01 = d2f[d1]
            # Between d1 and d2: f_12 = d2f[d2]
            # Between d2 and d3: f_23 = d2f[d3]
            f_30 = d2f[d0]  # outside face adjacent to d0 (away from d1)
            f_12 = d2f[d2]  # outside face adjacent to d1 (away from d0)
            # A flype separates T from {x} U R by a simple closed curve crossing:
            # d0 (in sector f_30 -> f_01), d1 (f_01 -> f_12), ea (f_12 -> f_ab), eb (f_ab -> f_30).
            # In faces[f_12], darts have f_12 to their left. So an edge crossing from f_12 to f_ab
            # has one dart `da` in faces[f_12] (so f_ab = d2f[al[da]]).
            # And an edge crossing from f_ab to f_30 has dart `db` in faces[f_30] with d2f[al[db]] == f_ab!
            # Wait: let's check orientation of faces[f_30]: darts in faces[f_30] have f_30 on their left,
            # so al[db] has f_30 on its right and f_ab on its left.
            # Let's simply index darts on f_30 by their opposite face!
            f30_by_opp = {}
            for db in faces[f_30]:
                if db == d0 or al[db] == d0 or db == d3 or al[db] == d3:
                    continue
                f_opp = d2f[al[db]]
                f30_by_opp.setdefault(f_opp, []).append(db)

            for da in faces[f_12]:
                if da == d1 or al[da] == d1 or da == d2 or al[da] == d2:
                    continue
                f_ab = d2f[al[da]]
                if f_ab not in f30_by_opp:
                    continue
                for db in f30_by_opp[f_ab]:
                    if da == db or da == al[db]:
                        continue
                    # Four cut edges: (d0, al[d0]), (d1, al[d1]), (da, al[da]), (db, al[db])
                    banned = {d0, al[d0], d1, al[d1], da, al[da], db, al[db]}
                    # BFS from x using only non-banned darts -> this gives {x} U R!
                    in_R = [False] * n
                    q = deque([x])
                    in_R[x] = True
                    cnt_R = 1
                    while q:
                        u = q.popleft()
                        for k in range(4):
                            dd = 4 * u + k
                            if dd in banned:
                                continue
                            w = al[dd] >> 2
                            if not in_R[w]:
                                in_R[w] = True
                                cnt_R += 1
                                q.append(w)
                    # We need T = complement of in_R to be nonempty, and R = in_R \ {x} nonempty
                    if cnt_R == n or cnt_R == 1:
                        continue
                    # Also verify both endpoints of (d0, d1) on T side are in T,
                    # and each of (da, al[da]) and (db, al[db]) has one end in T and one in R!
                    t0 = al[d0]
                    t1 = al[d1]
                    if in_R[t0 >> 2] or in_R[t1 >> 2]:
                        continue
                    # Identify T-side and R-side darts for ea and eb
                    if (not in_R[da >> 2]) and in_R[al[da] >> 2]:
                        ta, ra = da, al[da]
                    elif in_R[da >> 2] and (not in_R[al[da] >> 2]):
                        ra, ta = da, al[da]
                    else:
                        continue
                    if (not in_R[db >> 2]) and in_R[al[db] >> 2]:
                        tb, rb = db, al[db]
                    elif in_R[db >> 2] and (not in_R[al[db] >> 2]):
                        rb, tb = db, al[db]
                    else:
                        continue
                    # Verify T is connected (so it's a genuine 2-tangle)
                    t_start = t0 >> 2
                    seen_T = {t_start}
                    qt = deque([t_start])
                    while qt:
                        u = qt.popleft()
                        for k in range(4):
                            dd = 4 * u + k
                            if dd in banned:
                                continue
                            w = al[dd] >> 2
                            if not in_R[w] and w not in seen_T:
                                seen_T.add(w)
                                qt.append(w)
                    if len(seen_T) != n - cnt_R:
                        continue

                    # Perform the flype!
                    # Flip T upside down (reverse cyclic order at every vertex in T).
                    # After flipping T, its 4 boundary darts (t0, t1, ta, tb) swap:
                    # t0 <-> t1 (connecting to R's old d2/d3 side) and ta <-> tb (connecting to x)!
                    # Specifically, before flype:
                    #   R has r3 = al[d3] (adjacent to f_30), r2 = al[d2] (adjacent to f_12),
                    #   and rb (adjacent to f_30), ra (adjacent to f_12).
                    #   x sat between (r3, r2) and (t0, t1): d3-r3, d2-r2, d0-t0, d1-t1.
                    # After flype (moving x through T to the (ra, rb) side while rotating T by 180°
                    # about horizontal axis, which reverses cyclic orientation of T):
                    #   - On the left (old x side): r3 (on f_30) connects directly to t1' (Wait: t1 was on f_12,
                    #     after horizontal-axis flip t1 moves to f_30 and t0 moves to f_12!).
                    #     So: r3 <-> t1, r2 <-> t0!
                    #   - On the right (new x side): tb (was on f_30, moves to f_12) and ta (was on f_12, moves to f_30)
                    #     enter x, and ra (on f_12) and rb (on f_30) leave x!
                    #     Keep x's cyclic order (d0, d1, d2, d3) with:
                    #       d0 <-> rb (f_30 side of R? Wait: going CCW around x:
                    #       f_30 is between d3 and d0, f_12 is between d1 and d2.
                    #       With T on the left of x and R on the right of x:
                    #       left-top = tb (f_12), left-bottom = ta (f_30),
                    #       right-bottom = rb (f_30), right-top = ra (f_12).
                    #       Wait: in CCW order around x:
                    #         d0 (bottom-left, f_30..left) -> ta
                    #         d1 (bottom-right, f_30..right) -> rb  -- NO! Check CCW order!
                    # Let's derive the exact cyclic order around the new x cleanly:
                    # Originally around x (CCW):
                    #   d0 (to T, borders f_30 & f_01), d1 (to T, borders f_01 & f_12),
                    #   d2 (to R, borders f_12 & f_23), d3 (to R, borders f_23 & f_30).
                    # So f_30 is at bottom (between d3 and d0), f_12 is at top (between d1 and d2)!
                    # T is to the RIGHT of x (d0 = bottom-right, d1 = top-right), R is to the LEFT (d2 = top-left, d3 = bottom-left)!
                    # Then on the far right of T: ta is top-right (borders f_12 & f_ab), tb is bottom-right (borders f_ab & f_30).
                    # Flipping T top-to-bottom (reversing cyclic order of every vertex in T):
                    #   - Left side of T: t1 moves to bottom-left (borders f_30), t0 moves to top-left (borders f_12).
                    #     Connect directly to R: r3 (bottom) <-> t1, r2 (top) <-> t0!
                    #   - Right side of T: ta moves to bottom-right (borders f_30), tb moves to top-right (borders f_12).
                    #   - Place x on the right of T:
                    #       x's left side connects to T: bottom-left = ta (borders f_30), top-left = tb (borders f_12).
                    #       x's right side connects to R: top-right = ra (borders f_12), bottom-right = rb (borders f_30).
                    #   - In CCW order around x: bottom-right (rb), top-right (ra), top-left (tb), bottom-left (ta)!
                    #     So: d0 <-> rb, d1 <-> ra, d2 <-> tb, d3 <-> ta!
                    new_al = list(al)
                    # Reverse cyclic order at every vertex u in T: swap dart 4u+1 <-> 4u+3
                    def remap_dart(d):
                        u = d >> 2
                        if not in_R[u]:
                            k = d & 3
                            if k == 1:
                                return 4 * u + 3
                            if k == 3:
                                return 4 * u + 1
                        return d

                    for u in range(n):
                        for k in range(4):
                            d = 4 * u + k
                            new_al[remap_dart(d)] = remap_dart(al[d])

                    r2 = al[d2]
                    r3 = al[d3]
                    t0m = remap_dart(t0)
                    t1m = remap_dart(t1)
                    tam = remap_dart(ta)
                    tbm = remap_dart(tb)

                    def link(a, b):
                        new_al[a] = b
                        new_al[b] = a

                    link(r3, t1m)
                    link(r2, t0m)
                    link(d0, rb)
                    link(d1, ra)
                    link(d2, tbm)
                    link(d3, tam)

                    # Sanity check: still planar (V - E + F = 2) and single component!
                    _, new_faces = compute_faces(new_al)
                    assert len(new_faces) == n + 2, f"Planarity failed after flype! F={len(new_faces)} != {n+2}"
                    assert is_single_component(new_al), "Not a single component after flype!"
                    results.append(new_al)
    return results


def adequacy_and_turaev_genus(al, mask):
    """Return Turaev genus g_T(D) if (al, mask) is adequate, else None.

    At crossing v:
      bit v == 0: over-strand is (0, 2), under-strand is (1, 3).
                  A-smoothing pairs (0,1) and (2,3); B-smoothing pairs (1,2) and (3,0).
      bit v == 1: over-strand is (1, 3), under-strand is (0, 2).
                  A-smoothing pairs (1,2) and (3,0); B-smoothing pairs (0,1) and (2,3).
    For a connected diagram with c crossings and s_A, s_B state circles,
    2 * g_T(D) = 2 + c - s_A - s_B.
    """
    n4 = len(al)
    n = n4 // 4
    state_circles = []
    for flip in (0, 1):
        comp = [-1] * n4
        cid = 0
        for d0 in range(n4):
            if comp[d0] != -1:
                continue
            d = d0
            while comp[d] == -1:
                comp[d] = cid
                od = al[d]
                comp[od] = cid
                v = od >> 2
                k = od & 3
                b = ((mask >> v) & 1) ^ flip
                nk = (k ^ 1) if b == 0 else (3 - k)
                d = 4 * v + nk
            cid += 1
        for v in range(n):
            b = ((mask >> v) & 1) ^ flip
            if b == 0:
                if comp[4 * v] == comp[4 * v + 2]:
                    return None
            else:
                if comp[4 * v + 1] == comp[4 * v + 3]:
                    return None
        state_circles.append(cid)
    two_gt = 2 + n - state_circles[0] - state_circles[1]
    assert two_gt >= 0 and two_gt % 2 == 0
    return two_gt // 2


def alternating_masks(al):
    """Return the two alternating crossing masks on connected shadow `al`."""
    n = len(al) // 4
    # Walk along the single knot component; alternating means consecutive visits alternate over/under.
    # At crossing v, visiting along dart d = 4v+k:
    # if k in (0, 2), being OVER requires bit v == 0; being UNDER requires bit v == 1.
    # if k in (1, 3), being OVER requires bit v == 1; being UNDER requires bit v == 0.
    bits = [-1] * n
    d = 0
    over = True  # start with first visit OVER
    for _ in range(2 * n):
        v = d >> 2
        k = d & 3
        need = 0 if ((k in (0, 2)) == over) else 1
        if bits[v] == -1:
            bits[v] = need
        else:
            assert bits[v] == need
        # Move to opposite dart at v, then across edge
        d = al[4 * v + ((k + 2) & 3)]
        over = not over
    m0 = sum(b << v for v, b in enumerate(bits))
    m1 = m0 ^ ((1 << n) - 1)
    return m0, m1


def shadow_and_mask_to_pd(al, mask):
    """Convert (al, mask) to SnapPy PD code [[a,b,c,d], ...].

    In SnapPy PD convention, [a, b, c, d] are the 4 incident edges in CCW order
    starting with the UNDER-strand incoming (or either under-strand end); the first
    and third entries (a, c) are the under-strand, and (b, d) are the over-strand!
    """
    n4 = len(al)
    n = n4 // 4
    # Assign edge labels 1..2n
    eid = [0] * n4
    cur = 1
    for d in range(n4):
        if eid[d] == 0:
            od = al[d]
            eid[d] = cur
            eid[od] = cur
            cur += 1
    pd = []
    for v in range(n):
        if ((mask >> v) & 1) == 0:
            # over is (0, 2), under is (1, 3) -> start at 1: [1, 2, 3, 0]
            pd.append([eid[4 * v + 1], eid[4 * v + 2], eid[4 * v + 3], eid[4 * v + 0]])
        else:
            # over is (1, 3), under is (0, 2) -> start at 0: [0, 1, 2, 3]
            pd.append([eid[4 * v + 0], eid[4 * v + 1], eid[4 * v + 2], eid[4 * v + 3]])
    return pd


def prime_shadows(c, alternating_diagrams):
    """Close the alternating seeds under flypes and check the census count."""
    shadows = {}
    queue = deque()
    for name, pd in alternating_diagrams:
        al = pd_to_shadow(pd)
        assert is_single_component(al)
        assert is_prime_shadow(al), f"Tabulated alternating diagram not prime: {name}"
        canon = canonical_shadow(al)
        if canon not in shadows:
            shadows[canon] = al
            queue.append(al)

    while queue:
        al = queue.popleft()
        for nxt in all_flypes(al):
            assert is_prime_shadow(nxt), "Flype broke primeness!"
            canon = canonical_shadow(nxt)
            if canon not in shadows:
                shadows[canon] = nxt
                queue.append(nxt)

    if c in OEIS_A264759:
        assert len(shadows) == OEIS_A264759[c], (
            f"Shadow count {len(shadows)} != OEIS A264759[{c}]={OEIS_A264759[c]}"
        )
    return list(shadows.values())


def main():
    import snappy

    max_c = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    rows = link_list()
    alt_pds_by_c = {}
    adeq_names_by_c = {}
    for r in rows[2:]:
        c = int(r["crossing_number"])
        if c > max_c:
            continue
        if r["alternating"] == "Y":
            alt_pds_by_c.setdefault(c, []).append((r["name"], ast.literal_eval(r["pd_notation"])))
        elif r["adequate"] == "Y":
            adeq_names_by_c.setdefault(c, set()).add(r["name"])

    for c in range(3, max_c + 1):
        # 1. Build flype-closure of all alternating prime knot shadows with c crossings
        shadows = prime_shadows(c, alt_pds_by_c.get(c, []))

        # 2. Exhaustively test all 2^{c-1} crossing sign assignments on every shadow
        non_alt_adeq_diagrams = 0
        identified_knots = Counter()
        gt_counts = Counter()
        unidentified = []
        hyperbolic_ok = 0

        for al in shadows:
            m0, m1 = alternating_masks(al)
            # Fix bit 0 == 0 (identifies diagram with its mirror image)
            for mask in range(1 << (c - 1)):
                full_mask = mask << 1  # bit 0 is 0
                if full_mask == m0 or full_mask == m1:
                    continue
                gt = adequacy_and_turaev_genus(al, full_mask)
                if gt is not None:
                    non_alt_adeq_diagrams += 1
                    gt_counts[gt] += 1
                    pd = shadow_and_mask_to_pd(al, full_mask)
                    L = snappy.Link(pd)
                    M = L.exterior()
                    ids = M.identify()
                    if not ids:
                        for _ in range(10):
                            M.randomize()
                            ids = M.identify()
                            if ids:
                                break
                    if ids:
                        # Prefer a standard prime knot name (Rolfsen / HT / K{c}n)
                        names = [m.name() for m in ids]
                        chosen = next(
                            (nm for nm in names if nm.startswith(f"{c}_") or nm.startswith(f"K{c}n")),
                            names[0],
                        )
                        identified_knots[chosen] += 1
                    else:
                        if M.solution_type() == "all tetrahedra positively oriented" and M.volume() > 0.5:
                            hyperbolic_ok += 1
                        else:
                            unidentified.append((pd, M.solution_type(), M.alexander_polynomial()))

        expected_adeq = len(adeq_names_by_c.get(c, set()))
        assert len(unidentified) == 0, f"Unidentified diagrams at c={c}!"
        assert len(identified_knots) == expected_adeq and hyperbolic_ok == 0, (
            f"Mismatch at c={c}: got {len(identified_knots)} (+{hyperbolic_ok} hyp), expected {expected_adeq}"
        )
        # Verify every identified name is genuinely a c-crossing prime knot!
        for nm in identified_knots:
            assert nm.startswith(f"{c}_") or nm.startswith(f"K{c}n"), f"Unexpected knot id {nm} at c={c}"
        print(
            f"c={c:>2}: alt_knots={len(alt_pds_by_c.get(c, [])):>4}, "
            f"prime_shadows={len(shadows):>5} (OEIS OK), "
            f"nonalt_adeq_diags={non_alt_adeq_diagrams:>4}, "
            f"prime_ids={len(identified_knots):>2}/{expected_adeq:>2}, "
            f"g_T={dict(sorted(gt_counts.items()))}"
        )


if __name__ == "__main__":
    main()
