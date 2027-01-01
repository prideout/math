"""Attack on Conjecture 10: Non-isomorphism of Aut(2^Z) and Aut(3^Z).

1. Exact pair-graph reversibility classifier (valid for arbitrary alphabet size n
   and window width w): F is reversible <=> pre-injective (no diamond) AND no
   directed cycle in the off-diagonal pair graph!
2. Exhaustively enumerates:
   - ALL reversible binary (n=2) rules of window w=3 (256 rules) and w=4 (65,536 rules).
   - ALL reversible ternary (n=3) rules of window w=2 (19,683 rules).
3. Computes exact actions on periodic orbits Per_p(n^Z) (p = 1..6), exact
   sign homomorphisms sign_p : Aut(n^Z) -> Z/2Z, and gyration homomorphisms
   gyr_p : Aut(n^Z) -> Z/pZ, comparing the finite-orbit parity/gyration
   profiles of Aut(2^Z) vs Aut(3^Z) and their shift maps sigma_2 vs sigma_3.
"""

from __future__ import annotations

import time
from collections import deque


def is_reversible_ca(table: list[int], n: int, width: int) -> bool:
    """Exact reversibility test for an n-state 1D CA of window `width`.
    `table` has length n^width mapping base-n window int -> output in 0..n-1."""
    n_nodes = n ** (width - 1)
    # Necessary balance check: each symbol appears equally often
    counts = [0] * n
    for out in table:
        counts[out] += 1
    expected = n_nodes
    if any(c != expected for c in counts):
        return False

    # Transitions grouped by output symbol: trans[out][u] = list of v
    trans: list[list[list[int]]] = [[[] for _ in range(n_nodes)] for _ in range(n)]
    for u in range(n_nodes):
        base = u * n
        for b in range(n):
            inp = base + b
            v = inp % n_nodes
            trans[table[inp]][u].append(v)

    # Off-diagonal unordered pairs (u, v) with u < v
    adj: dict[tuple[int, int], list[tuple[int, int]]] = {}
    from_diag: set[tuple[int, int]] = set()
    to_diag: set[tuple[int, int]] = set()

    for u in range(n_nodes):
        for sym in range(n):
            tl = trans[sym][u]
            if len(tl) >= 2:
                for i in range(len(tl)):
                    for j in range(i + 1, len(tl)):
                        a, b = tl[i], tl[j]
                        if a != b:
                            from_diag.add((a, b) if a < b else (b, a))

    all_pairs: list[tuple[int, int]] = []
    for u in range(n_nodes):
        for v in range(u + 1, n_nodes):
            p = (u, v)
            all_pairs.append(p)
            nbrs: list[tuple[int, int]] = []
            for sym in range(n):
                lu, lv = trans[sym][u], trans[sym][v]
                if not lu or not lv:
                    continue
                for u2 in lu:
                    for v2 in lv:
                        if u2 == v2:
                            to_diag.add(p)
                        else:
                            q = (u2, v2) if u2 < v2 else (v2, u2)
                            nbrs.append(q)
            if nbrs:
                adj[p] = nbrs

    # 1. Pre-injectivity (no diamond): BFS from from_diag must not hit to_diag
    seen = set(from_diag)
    dq = deque(from_diag)
    while dq:
        cur = dq.popleft()
        if cur in to_diag:
            return False
        for nxt in adj.get(cur, ()):
            if nxt not in seen:
                seen.add(nxt)
                dq.append(nxt)

    # 2. Injectivity: NO directed cycle anywhere in off-diagonal pair graph (Kahn's topo sort)
    indeg = {p: 0 for p in all_pairs}
    for p, nbrs in adj.items():
        for q in nbrs:
            indeg[q] += 1
    q0 = deque(p for p, d in indeg.items() if d == 0)
    visited = 0
    while q0:
        cur = q0.popleft()
        visited += 1
        for nxt in adj.get(cur, ()):
            indeg[nxt] -= 1
            if indeg[nxt] == 0:
                q0.append(nxt)
    return visited == len(all_pairs)


def eval_on_ring(table: list[int], n: int, width: int, p: int) -> list[int]:
    """Compute exact permutation induced by `table` on n^p ring configurations (0..n^p-1).
    Config idx encodes digits (x_0, x_1, ..., x_{p-1}) in base n (x_0 most significant)."""
    total = n ** p
    pows = [n ** (p - 1 - i) for i in range(p)]
    wpows = [n ** (width - 1 - k) for k in range(width)]
    perm = [0] * total
    for s in range(total):
        digits = [(s // pows[i]) % n for i in range(p)]
        out_val = 0
        for i in range(p):
            w_idx = 0
            for k in range(width):
                w_idx += digits[(i + k) % p] * wpows[k]
            out_val += table[w_idx] * pows[i]
        perm[s] = out_val
    return perm


def sign_and_gyration(perm: list[int], n: int, p: int) -> tuple[int, int, int]:
    """Compute (sign_p in {0,1}, gyration_p in Z/pZ, number_of_exact_p_orbits)
    on exact least-period-p shift orbits of n^Z!"""
    total = n ** p
    pows = [n ** (p - 1 - i) for i in range(p)]

    def shift_left(s: int) -> int:
        top = s // pows[0]
        return (s - top * pows[0]) * n + top

    # Partition states with exact shift period p into shift orbits
    orbit_id: dict[int, int] = {}
    orbit_rep: list[int] = []
    pos_in_orbit: dict[int, int] = {}
    for s in range(total):
        if s in orbit_id:
            continue
        cyc = [s]
        cur = shift_left(s)
        while cur != s:
            cyc.append(cur)
            cur = shift_left(cur)
        if len(cyc) == p:
            oid = len(orbit_rep)
            rep = min(cyc)
            # Re-index starting from rep
            ridx = cyc.index(rep)
            cyc = cyc[ridx:] + cyc[:ridx]
            orbit_rep.append(rep)
            for k, st in enumerate(cyc):
                orbit_id[st] = oid
                pos_in_orbit[st] = k

    m = len(orbit_rep)
    if m == 0:
        return 0, 0, 0

    # Induced permutation on the m orbits + gyration shift sum mod p
    orb_perm = [0] * m
    gyr_sum = 0
    for oid, rep in enumerate(orbit_rep):
        img = perm[rep]
        orb_perm[oid] = orbit_id[img]
        gyr_sum = (gyr_sum + pos_in_orbit[img]) % p

    # Parity of orb_perm
    vis = [False] * m
    swaps = 0
    for i in range(m):
        if not vis[i]:
            cur = i
            clen = 0
            while not vis[cur]:
                vis[cur] = True
                cur = orb_perm[cur]
                clen += 1
            swaps += clen - 1
    return swaps % 2, gyr_sum, m


def main() -> None:
    t0 = time.perf_counter()
    print("=== 1. Exact Enumeration of Reversible Binary 1D CAs (w=3, w=4) ===")
    rev2_w3 = []
    for r in range(256):
        tbl = [(r >> i) & 1 for i in range(8)]
        if is_reversible_ca(tbl, 2, 3):
            rev2_w3.append((r, tbl))
    print(f"  n=2, window=3 (256 rules):    {len(rev2_w3)} reversible rules")

    rev2_w4 = []
    for r in range(65536):
        if r.bit_count() != 8:
            continue
        tbl = [(r >> i) & 1 for i in range(16)]
        if is_reversible_ca(tbl, 2, 4):
            rev2_w4.append((r, tbl))
    print(f"  n=2, window=4 (65,536 rules): {len(rev2_w4)} reversible rules ({time.perf_counter()-t0:.2f}s)")

    print("\n=== 2. Exact Enumeration of Reversible Ternary 1D CAs (w=2, 19,683 rules) ===")
    t1 = time.perf_counter()
    rev3_w2 = []
    for code in range(3 ** 9):
        x = code
        tbl = [0] * 9
        c0 = c1 = c2 = 0
        for i in range(9):
            d = x % 3
            x //= 3
            tbl[i] = d
            if d == 0:
                c0 += 1
            elif d == 1:
                c1 += 1
            else:
                c2 += 1
        if c0 == 3 and c1 == 3 and c2 == 3:
            if is_reversible_ca(tbl, 3, 2):
                rev3_w2.append((code, tbl))
    print(f"  n=3, window=2 (19,683 rules): {len(rev3_w2)} reversible rules ({time.perf_counter()-t1:.2f}s)")

    print("\n=== 3. Exact Orbit Counts & Sign/Gyration Profiles: Aut(2^Z) vs Aut(3^Z) ===")
    print("  Period-p exact shift-orbit counts O_p(n) = (1/p) sum_{d|p} mu(p/d) n^d:")
    for p in range(1, 7):
        # Compute via sign_and_gyration on identity
        id2 = list(range(2 ** p))
        _, _, m2 = sign_and_gyration(id2, 2, p)
        id3 = list(range(3 ** p))
        _, _, m3 = sign_and_gyration(id3, 3, p)
        print(f"    p={p}: O_{p}(2) = {m2:3d} (parity {'even' if m2%2==0 else 'odd '}) | O_{p}(3) = {m3:3d} (parity {'even' if m3%2==0 else 'odd '})")

    # Compare realized (sign_1..sign_4, gyr_2..gyr_4) images for window-4 binary vs window-2 ternary
    sigs2 = set()
    for _, tbl in rev2_w4:
        vec = []
        for p in (1, 2, 3, 4):
            perm = eval_on_ring(tbl, 2, 4, p)
            sg, gy, _ = sign_and_gyration(perm, 2, p)
            vec.append((sg, gy))
        sigs2.add(tuple(vec))

    sigs3 = set()
    for _, tbl in rev3_w2:
        vec = []
        for p in (1, 2, 3, 4):
            perm = eval_on_ring(tbl, 3, 2, p)
            sg, gy, _ = sign_and_gyration(perm, 3, p)
            vec.append((sg, gy))
        sigs3.add(tuple(vec))

    print(f"\n  Distinct (sign_p, gyr_p)_{{p=1..4}} tuples realized:")
    print(f"    n=2 (all {len(rev2_w4)} window-4 RCAs): {len(sigs2)} distinct tuples")
    print(f"    n=3 (all {len(rev3_w2)} window-2 RCAs): {len(sigs3)} distinct tuples")

    # Compare shift map sigma_n gyration signatures (center generator!)
    print("\n  Center generator sigma_n (left shift) gyration/sign signature (p=1..6):")
    for n in (2, 3):
        vals = []
        for p in range(1, 7):
            # Left shift on n^p
            pows = [n ** (p - 1 - i) for i in range(p)]
            perm = [((s - (s // pows[0]) * pows[0]) * n + (s // pows[0])) for s in range(n ** p)]
            sg, gy, m = sign_and_gyration(perm, n, p)
            # Note: sigma fixes every orbit (sg=0) and gyr_p(sigma) = m mod p!
            vals.append(f"p={p}:gyr={gy}")
        print(f"    sigma_{n}: " + ", ".join(vals))


if __name__ == "__main__":
    main()
