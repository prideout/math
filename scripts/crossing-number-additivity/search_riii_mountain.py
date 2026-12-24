#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo", "snappy"]
# ///
"""Mountain-pass Reidemeister-III exploration from Delta_prime = +2 prime diagrams.

Goes beyond single-component pure RIII-BFS by adding two height-bridging moves:

  1. Parity-flipping bridge (RI_up -> RIII* -> RII_down, net -1 crossing):
     From a Delta_prime = +2 prime diagram D (c = c_0 + 2), insert a kink RI_up
     on an edge bounding a 2-gon (creating a legal RIII triangle at c_0 + 3),
     explore the RIII graph at c_0 + 3, and check every RII_down (to c_0 + 1)
     for a PRIME diagram (Delta_prime = +1, breaking Rung 1!).

  2. Mountain-pass jump (RII_up -> RIII* -> RII_down, height +4 bridge):
     From a Delta_prime = +2 prime diagram D (c = c_0 + 2), insert a second RII
     clasp (climbing to c_0 + 4), explore the RIII graph at c_0 + 4, and:
       - check every RII_down -> RIII* -> RII_down (or double RII_down) for a
         PRIME diagram at c_0 (Delta_prime = 0, PRIME MINIMAL DIAGRAM!),
       - check every RI_down -> RII_down for a PRIME diagram at c_0 + 1,
       - harvest ANY brand-new Delta_prime = +2 prime diagram lying in a
         DIFFERENT RIII connected component (to discover RIII-locked R1/R2-free
         prime composite diagrams and expand the reachable RIII-component atlas!).

usage: uv run search_riii_mountain.py [riii_cap]   (default 600)
"""

import ast
from collections import deque
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import snappy
from database_knotinfo import link_list

from search_riii_bfs import (
    add_rii_clasp_between_edges,
    alex_fingerprint,
    apply_ri,
    apply_rii,
    apply_riii,
    canonical_key,
    compute_faces,
    darts_to_pd,
    generate_clasp_seeds,
    is_prime_diagram_fast,
    is_single_component,
    legal_moves,
    mirror_pd,
    pd_to_darts,
    prev_v,
)


def apply_ri_up(opp, e_dart, over_first=False):
    """Insert a 1-gon kink on edge (e_dart, opp[e_dart]), protruding to the LEFT
    of directed dart e_dart. Returns (new_opp, loop_dart)."""
    a = e_dart
    b = opp[e_dart]
    c = len(opp) // 4
    w = c
    sh = 1 if over_first else 0
    s0 = 4 * w + ((0 + sh) & 3)
    s1 = 4 * w + ((1 + sh) & 3)
    s2 = 4 * w + ((2 + sh) & 3)
    s3 = 4 * w + ((3 + sh) & 3)

    new_opp = list(opp) + [-1] * 4
    new_opp[a] = s0
    new_opp[s0] = a
    new_opp[b] = s1
    new_opp[s1] = b
    new_opp[s2] = s3
    new_opp[s3] = s2
    return new_opp, s2


def self_test(by_name):
    pd1 = ast.literal_eval(by_name["3_1"]["pd_notation"])
    pd2 = ast.literal_eval(by_name["8_19"]["pd_notation"])
    ref_fp = alex_fingerprint(snappy.Link(pd1).connected_sum(snappy.Link(pd2)))
    seed = generate_clasp_seeds(pd1, pd2, max_seeds=1)[0]
    k_seed = canonical_key(seed)
    for over_first in (False, True):
        up, loop_d = apply_ri_up(seed, 0, over_first=over_first)
        assert is_single_component(up)
        L_up = snappy.Link(darts_to_pd(up))
        assert len(L_up.crossings) == 14
        assert alex_fingerprint(L_up) == ref_fp, "RI_up altered knot type!"
        back = apply_ri(up, loop_d)
        assert canonical_key(back) == k_seed, "RI_down did not invert RI_up!"
    print("Mountain-pass self-test PASSED (RI_up + RI_down exact inverse + Alexander verified).", flush=True)


def exhaust_riii_component(seed_opp, max_nodes=1200):
    """Return (nodes_dict {key: opp}, has_any_r1_r2, ri_prime_hits, rii_prime_hits)."""
    k0 = canonical_key(seed_opp)
    visited = {k0: seed_opp}
    q = deque([seed_opp])
    has_r1_r2 = False
    ri_prime = []
    rii_prime = []

    while q and len(visited) < max_nodes:
        cur = q.popleft()
        ri_l, rii_l, riii_l = legal_moves(cur)
        if ri_l or rii_l:
            has_r1_r2 = True
        for d in ri_l:
            nxt = apply_ri(cur, d)
            if nxt is not None and is_single_component(nxt) and is_prime_diagram_fast(nxt):
                Ln = snappy.Link(darts_to_pd(nxt))
                if len(Ln.deconnect_sum()) == 1:
                    ri_prime.append((len(Ln.crossings), Ln.PD_code()))
        for d1, d2 in rii_l:
            nxt = apply_rii(cur, d1, d2)
            if nxt is not None and is_single_component(nxt) and is_prime_diagram_fast(nxt):
                Ln = snappy.Link(darts_to_pd(nxt))
                if len(Ln.deconnect_sum()) == 1:
                    rii_prime.append((len(Ln.crossings), Ln.PD_code()))
        for d0, d1, d2 in riii_l:
            nxt = apply_riii(cur, d0, d1, d2)
            kn = canonical_key(nxt)
            if kn not in visited:
                visited[kn] = nxt
                q.append(nxt)
                if len(visited) >= max_nodes:
                    break
    return visited, has_r1_r2, ri_prime, rii_prime


def explore_height_plus3(opp_p2, c_target_p1, riii_cap=250):
    """Try RI_up on edges bounding 2-gons (turning them into RIII triangles at c0+3),
    BFS via RIII at c0+3, and check every RII_down for a PRIME diagram at c0+1!"""
    faces = compute_faces(opp_p2)
    bigon_darts = []
    for f in faces:
        if len(f) == 2:
            # Adding kink protruding to the LEFT of opp[d] puts the single new corner
            # on the RIGHT of opp[d], which IS the interior of bigon f!
            for d in f:
                bigon_darts.append(opp_p2[d])

    hits_p1 = []
    nodes_p3 = 0
    seen_p3 = set()
    # Deduplicate starting darts
    for d in list(dict.fromkeys(bigon_darts))[:12]:
        for over_first in (False, True):
            up, _ = apply_ri_up(opp_p2, d, over_first=over_first)
            _, _, riii0 = legal_moves(up)
            if not riii0:
                continue
            k0 = canonical_key(up)
            if k0 in seen_p3:
                continue
            seen_p3.add(k0)
            q = deque([up])
            local = 0
            while q and local < riii_cap:
                cur = q.popleft()
                local += 1
                nodes_p3 += 1
                _, rii_l, riii_l = legal_moves(cur)
                for d1, d2 in rii_l:
                    dn = apply_rii(cur, d1, d2)
                    if dn is not None and is_single_component(dn) and is_prime_diagram_fast(dn):
                        Ln = snappy.Link(darts_to_pd(dn))
                        if len(Ln.deconnect_sum()) == 1 and len(Ln.crossings) <= c_target_p1:
                            hits_p1.append((len(Ln.crossings), Ln.PD_code()))
                for x0, x1, x2 in riii_l:
                    nxt = apply_riii(cur, x0, x1, x2)
                    kn = canonical_key(nxt)
                    if kn not in seen_p3:
                        seen_p3.add(kn)
                        q.append(nxt)
                        if len(seen_p3) >= riii_cap * 4:
                            break
    return nodes_p3, hits_p1


def explore_height_plus4(opp_p2, known_p2_keys, c0, riii_cap=300, max_jumps=10):
    """Apply RII_up (to c0+4) across distinct faces of opp_p2, run RIII BFS at c0+4,
    harvest NEW prime diagrams at c0+2 (new RIII components!), and check for drops <= c0+1."""
    faces = compute_faces(opp_p2)
    # Candidate non-adjacent edge pairs on faces of size >= 4
    pairs = []
    for f in faces:
        m = len(f)
        if m < 4:
            continue
        for i in range(m):
            for j in range(i + 2, m):
                if i == 0 and j == m - 1:
                    continue
                d1, d2 = f[i], f[j]
                if d1 not in (d2, opp_p2[d2]) and opp_p2[d1] not in (d2, opp_p2[d2]):
                    pairs.append((d1, d2))
    random.shuffle(pairs)
    pairs = pairs[:max_jumps]

    new_p2 = []
    hits_low = []
    nodes_p4 = 0
    seen_p4 = set()

    for d1, d2 in pairs:
        for e1_over in (True, False):
            up = add_rii_clasp_between_edges(opp_p2, d1, d2, e1_over=e1_over)
            if not is_single_component(up):
                continue
            k0 = canonical_key(up)
            if k0 in seen_p4:
                continue
            seen_p4.add(k0)
            q = deque([up])
            local = 0
            while q and local < riii_cap:
                cur = q.popleft()
                local += 1
                nodes_p4 += 1
                ri_l, rii_l, riii_l = legal_moves(cur)
                # Check RII_down (c0+4 -> c0+2): harvest NEW prime c0+2 diagrams!
                for a, b in rii_l:
                    dn = apply_rii(cur, a, b)
                    if dn is None or not is_single_component(dn):
                        continue
                    if is_prime_diagram_fast(dn):
                        kd = canonical_key(dn)
                        if kd not in known_p2_keys:
                            known_p2_keys.add(kd)
                            new_p2.append(dn)
                        # Also check immediate second RII_down or RI_down on dn!
                        ri2, rii2, _ = legal_moves(dn)
                        for x in ri2:
                            dn2 = apply_ri(dn, x)
                            if dn2 is not None and is_single_component(dn2) and is_prime_diagram_fast(dn2):
                                Ln = snappy.Link(darts_to_pd(dn2))
                                if len(Ln.deconnect_sum()) == 1:
                                    hits_low.append((len(Ln.crossings), Ln.PD_code()))
                        for x1, x2 in rii2:
                            dn2 = apply_rii(dn, x1, x2)
                            if dn2 is not None and is_single_component(dn2) and is_prime_diagram_fast(dn2):
                                Ln = snappy.Link(darts_to_pd(dn2))
                                if len(Ln.deconnect_sum()) == 1:
                                    hits_low.append((len(Ln.crossings), Ln.PD_code()))
                # Check RI_down at c0+4 -> c0+3 followed by immediate RII_down -> c0+1!
                for x in ri_l:
                    dn3 = apply_ri(cur, x)
                    if dn3 is not None and is_single_component(dn3):
                        _, rii3, _ = legal_moves(dn3)
                        for y1, y2 in rii3:
                            dn1 = apply_rii(dn3, y1, y2)
                            if dn1 is not None and is_single_component(dn1) and is_prime_diagram_fast(dn1):
                                Ln = snappy.Link(darts_to_pd(dn1))
                                if len(Ln.deconnect_sum()) == 1:
                                    hits_low.append((len(Ln.crossings), Ln.PD_code()))
                for x0, x1, x2 in riii_l:
                    nxt = apply_riii(cur, x0, x1, x2)
                    kn = canonical_key(nxt)
                    if kn not in seen_p4:
                        seen_p4.add(kn)
                        q.append(nxt)
                        if local + len(q) >= riii_cap:
                            break
    return nodes_p4, new_p2, hits_low


def run_mountain_search(label, pd1, c1, pd2, c2, riii_cap=140, max_comps=12):
    c0 = c1 + c2
    ref_fp = alex_fingerprint(snappy.Link(pd1).connected_sum(snappy.Link(pd2)))

    seeds = generate_clasp_seeds(pd1, pd2, max_seeds=6)
    known_p2_keys = set()
    comp_queue = deque()
    n_comps = 0
    n_locked_comps = 0
    total_p2_nodes = 0
    total_p3_nodes = 0
    total_p4_nodes = 0
    all_hits_low = []

    for s in seeds:
        k = canonical_key(s)
        if k not in known_p2_keys:
            known_p2_keys.add(k)
            comp_queue.append(s)

    while comp_queue and n_comps < max_comps:
        seed = comp_queue.popleft()
        n_comps += 1
        comp_nodes, has_r1_r2, ri_h, rii_h = exhaust_riii_component(seed, max_nodes=600)
        total_p2_nodes += len(comp_nodes)
        for k in comp_nodes:
            known_p2_keys.add(k)
        if not has_r1_r2:
            n_locked_comps += 1
            print(f"  [RIII-LOCKED R1/R2-FREE COMPONENT!] {label} c={c0+2} size={len(comp_nodes)}", flush=True)
        all_hits_low.extend(ri_h)
        all_hits_low.extend(rii_h)

        # Sample up to 2 diverse representatives from this RIII component for height +3 and +4 bridges
        reps = list(comp_nodes.values())
        sample_reps = [reps[0]]
        if len(reps) > 2:
            sample_reps.append(reps[-1])

        for rep in sample_reps:
            n3, h1 = explore_height_plus3(rep, c0 + 1, riii_cap=riii_cap // 2)
            total_p3_nodes += n3
            all_hits_low.extend(h1)

            n4, new_p2, h_lo = explore_height_plus4(rep, known_p2_keys, c0, riii_cap=riii_cap // 2, max_jumps=4)
            total_p4_nodes += n4
            all_hits_low.extend(h_lo)
            for np2 in new_p2:
                if len(comp_queue) + n_comps < max_comps:
                    comp_queue.append(np2)

    # Verify any low-crossing hit against exact Alexander fingerprint!
    verified_hits = []
    for c_h, pd_h in all_hits_low:
        Lh = snappy.Link(pd_h)
        assert alex_fingerprint(Lh) == ref_fp, "Move altered knot type!"
        assert len(Lh.deconnect_sum()) == 1
        verified_hits.append((c_h, pd_h))

    flag = f" *** BARRIER BROKEN! min_c={min(x[0] for x in verified_hits)} ***" if verified_hits else ""
    print(
        f"{label:<24} c0={c0:>2}  comps={n_comps:>2} (locked={n_locked_comps})  "
        f"p2={total_p2_nodes:>5}  p3={total_p3_nodes:>5}  p4={total_p4_nodes:>5}{flag}",
        flush=True,
    )
    for c_h, pd_h in verified_hits[:3]:
        print(f"  VERIFIED HIT (c={c_h}, Delta={c_h - c0:+d}): {pd_h}", flush=True)
    return n_comps, n_locked_comps, total_p2_nodes, total_p3_nodes, total_p4_nodes, len(verified_hits)


def main():
    random.seed(20261224)
    riii_cap = int(sys.argv[1]) if len(sys.argv) > 1 else 140
    max_comps = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    rows = link_list()
    by_name = {r["name"]: r for r in rows[2:]}

    self_test(by_name)

    def get_pd(nm, mir=False):
        pd = ast.literal_eval(by_name[nm]["pd_notation"])
        return mirror_pd(pd) if mir else pd, int(by_name[nm]["crossing_number"])

    targets = [
        ("3_1 # 8_19", get_pd("3_1"), get_pd("8_19")),
        ("bar(3_1) # 8_19", get_pd("3_1", True), get_pd("8_19")),
        ("3_1 # 8_20", get_pd("3_1"), get_pd("8_20")),
        ("3_1 # 8_21", get_pd("3_1"), get_pd("8_21")),
        ("3_1 # 9_42", get_pd("3_1"), get_pd("9_42")),
        ("5_2 # 8_19", get_pd("5_2"), get_pd("8_19")),
        ("3_1 # 11n_95", get_pd("3_1"), get_pd("11n_95")),
        ("bar(3_1) # 11n_95", get_pd("3_1", True), get_pd("11n_95")),
        ("3_1 # 11n_118", get_pd("3_1"), get_pd("11n_118")),
        ("3_1 # 12n_242", get_pd("3_1"), get_pd("12n_242")),
        ("3_1 # 13n_3960", get_pd("3_1"), get_pd("13n_3960")),
        ("bar(3_1) # 13n_3960", get_pd("3_1", True), get_pd("13n_3960")),
        ("8_19 # bar(8_19)", get_pd("8_19"), get_pd("8_19", True)),
        ("8_20 # bar(8_20)", get_pd("8_20"), get_pd("8_20", True)),
    ]

    print(f"\n=== Mountain-Pass RIII Exploration (RI_up + RII_up bridges, cap={riii_cap}, comps<={max_comps}) ===", flush=True)
    tot = [0, 0, 0, 0, 0, 0]
    for label, (pd1, c1), (pd2, c2) in targets:
        res = run_mountain_search(label, pd1, c1, pd2, c2, riii_cap=riii_cap, max_comps=max_comps)
        for i in range(6):
            tot[i] += res[i]
    print(
        f"\nSUMMARY: comps={tot[0]} (locked={tot[1]}), p2={tot[2]}, p3={tot[3]}, p4={tot[4]}, "
        f"verified hits (Delta<=+1) = {tot[5]}",
        flush=True,
    )


if __name__ == "__main__":
    main()
