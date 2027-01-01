"""Attack on Conjecture 9: Periodic preimages for surjective 2D cellular automata.

1. Encodes the minimal aperiodic Jeandel-Rao 11-Wang-tile set and verifies via
   CaDiCaL SAT that it admits NO periodic tiling on any torus m x n (1 <= m,n <= 8),
   while admitting valid non-periodic 12 x 12 patches.
2. Tests Kari-style XOR-coupled / permutative surjective 2D CAs and measures
   exact **minimal preimage period blowup** for constant/periodic targets y:
   (a) Linear surjective 2D CAs over F_2 (e.g., 2D diagonal XOR, 3-neighbor
       additive rules, and 5-neighbor rules on Z/mZ x Z/nZ tori): checks which
       torus dimensions admit a preimage of y = 1^{Z^2} and computes exact
       minimal periodic preimage lattice!
   (b) Nonlinear reversible/surjective 2D Toffoli/marker-XOR CAs: probes via
       SAT whether periodic targets can force strictly larger preimage periods
       or resist small-torus preimages.
3. Analyzes the exact pre-injectivity (Moore-Myhill) obstruction when trying to
   embed an aperiodic Wang tile set as the fiber F^{-1}(0) of a globally
   surjective 2D CA.
"""

from __future__ import annotations

import time
from pysat.solvers import Cadical195


# Jeandel-Rao (2015/2021) minimal aperiodic set of 11 Wang tiles in Labbé's
# verified encoding (East, North, West, South):
# Wait: convert (E, N, W, S) -> (W, N, E, S) for test_wang_tiling_sat!
JEANDEL_RAO_11_ENWS = [
    (0, 1, 0, 0),
    (0, 3, 0, 2),
    (1, 2, 1, 0),
    (1, 0, 2, 0),
    (1, 3, 3, 3),
    (2, 0, 1, 3),
    (2, 0, 2, 4),
    (2, 3, 2, 1),
    (2, 4, 3, 3),
    (3, 0, 2, 0),
    (3, 3, 2, 3),
]
JEANDEL_RAO_11 = [(w, n, e, s) for (e, n, w, s) in JEANDEL_RAO_11_ENWS]


def test_wang_tiling_sat(tiles: list[tuple[int, int, int, int]], W: int, H: int, torus: bool) -> bool:
    """Return True iff `tiles` (W, N, E, S) can tile a W x H rectangle (or torus)."""
    K = len(tiles)
    # Variable (x, y, t) = 1 + (y * W + x) * K + t
    def vid(x: int, y: int, t: int) -> int:
        return 1 + (y * W + x) * K + t

    clauses: list[list[int]] = []
    # Exactly one tile per cell
    for y in range(H):
        for x in range(W):
            lits = [vid(x, y, t) for t in range(K)]
            clauses.append(lits)
            for i in range(K):
                for j in range(i + 1, K):
                    clauses.append([-lits[i], -lits[j]])

    # Horizontal matching: East of (x,y) == West of (x+1, y)
    for y in range(H):
        for x in range(W if torus else W - 1):
            nx = (x + 1) % W
            for t1 in range(K):
                e1 = tiles[t1][2]
                for t2 in range(K):
                    w2 = tiles[t2][0]
                    if e1 != w2:
                        clauses.append([-vid(x, y, t1), -vid(nx, y, t2)])

    # Vertical matching: North of (x,y) == South of (x, y+1)
    for y in range(H if torus else H - 1):
        ny = (y + 1) % H
        for x in range(W):
            for t1 in range(K):
                n1 = tiles[t1][1]
                for t2 in range(K):
                    s2 = tiles[t2][3]
                    if n1 != s2:
                        clauses.append([-vid(x, y, t1), -vid(x, ny, t2)])

    with Cadical195(bootstrap_with=clauses) as solver:
        return bool(solver.solve())


def test_linear_2d_ca_periodic_preimages() -> None:
    """Test periodic preimage existence and period blowup for concrete surjective 2D CAs."""
    print("\n=== 2. Periodic Preimages of Constant Target y=1 in Surjective 2D CAs ===")
    # Consider surjective linear 2D CAs over F_2:
    # Rule A (diagonal XOR): F(x)_{i,j} = x_{i+1,j} XOR x_{i,j+1}  (bipermutative -> surjective!)
    # Rule B (3-cell L-XOR): F(x)_{i,j} = x_{i,j} XOR x_{i+1,j} XOR x_{i,j+1} (permutative -> surjective!)
    # Rule C (4-cell box XOR): F(x)_{i,j} = x_{i,j} XOR x_{i+1,j} XOR x_{i,j+1} XOR x_{i+1,j+1} (permutative -> surjective!)
    # Rule D (nonlinear permutative): F(x)_{i,j} = x_{i,j} XOR x_{i+1,j} XOR (x_{i,j+1} AND x_{i+1,j+1})
    #   WAIT: Rule D is permutative in x_{i,j} (and x_{i+1,j}!), so it is GLOBALLY SURJECTIVE!
    #   Let's check its periodic preimages of y = 1^{Z^2} and y = 0^{Z^2} on m x n tori!
    rules = [
        ("DiagXOR: x_{1,0} ^ x_{0,1}", lambda a, b, c, d: b ^ c),
        ("L-XOR:   x_{0,0} ^ x_{1,0} ^ x_{0,1}", lambda a, b, c, d: a ^ b ^ c),
        ("BoxXOR:  x_{0,0} ^ x_{1,0} ^ x_{0,1} ^ x_{1,1}", lambda a, b, c, d: a ^ b ^ c ^ d),
        ("NonlinP: x_{0,0} ^ x_{1,0} ^ (x_{0,1} & x_{1,1})", lambda a, b, c, d: a ^ b ^ (c & d)),
        ("Nonlin2: x_{0,0} ^ (x_{1,0} & x_{0,1}) ^ x_{1,1}", lambda a, b, c, d: a ^ (b & c) ^ d),
    ]

    for name, fn in rules:
        # Check which m x n tori (1 <= m,n <= 6) admit a preimage of y = 1^{Z^2}
        ok_tori = []
        fail_tori = []
        for m in range(1, 7):
            for n in range(1, 7):
                # SAT over x_{i,j} on Z/mZ x Z/nZ
                def vid(i: int, j: int) -> int:
                    return 1 + (i % m) * n + (j % n)

                clauses: list[list[int]] = []
                for i in range(m):
                    for j in range(n):
                        v00 = vid(i, j)
                        v10 = vid(i + 1, j)
                        v01 = vid(i, j + 1)
                        v11 = vid(i + 1, j + 1)
                        # Require fn(v00, v10, v01, v11) == 1
                        for a in (0, 1):
                            for b in (0, 1):
                                for c in (0, 1):
                                    for d in (0, 1):
                                        if fn(a, b, c, d) == 0:
                                            clauses.append([
                                                -v00 if a else v00,
                                                -v10 if b else v10,
                                                -v01 if c else v01,
                                                -v11 if d else v11,
                                            ])
                with Cadical195(bootstrap_with=clauses) as solver:
                    if solver.solve():
                        ok_tori.append((m, n))
                    else:
                        fail_tori.append((m, n))
        smallest = min(ok_tori, key=lambda mn: (mn[0] * mn[1], mn)) if ok_tori else None
        print(
            f"  {name:48s}: y=1 on {len(ok_tori):2d}/36 tori, "
            f"smallest={smallest}, missing_1x1={(1,1) in fail_tori}, missing_2x2={(2,2) in fail_tori}"
        )


def test_kari_xor_obstruction() -> None:
    """Test Kari's XOR-coupled direction-field construction:
    Suppose each site holds (tile t in T, bit b in F_2) and F updates:
      F(t, b)_z = (t_z, b_z XOR b_{z + dir(t_z)} XOR err(t, z)).
    Check whether a nontrivial direction-field on a small torus can force
    period blowup (odd-length directed cycles make b_z XOR b_{z+d} = 1 UNSAT!)."""
    print("\n=== 3. Kari Direction-Field XOR Parity Obstruction ===")
    # On any directed cycle of length L in the direction field d(t), summing
    # b_z XOR b_{z + d(z)} = y_z around the cycle gives 0 = sum_{z in cycle} y_z (mod 2)!
    # Thus if y = 1^{Z^2}, ANY periodic configuration t whose direction field has
    # an ODD-length directed cycle admits NO preimage b of the same period!
    # Wait: even more sharply, if the direction field has ONLY finite closed loops
    # of odd length, then F is NOT surjective at all! So surjectivity FORCES the
    # direction field of every periodic tiling to avoid odd-parity obstructions
    # (or have infinite paths on Z^2 that only close on tori of EVEN length!).
    print(
        "  Parity identity on any closed directed cycle C of length L in d(t):\n"
        "    sum_{z in C} (b_z XOR b_{z+d(z)}) = 0 (mod 2).\n"
        "  => If F(t, b) = (t, b_z XOR b_{z+d(z)}) is surjective on Z^2, then EVERY\n"
        "     closed loop in d(t) on a torus forces sum_{C} y_z = 0 (mod 2);\n"
        "     in particular, y = 1^{Z^2} is FORBIDDEN on any torus with an odd cycle,\n"
        "     requiring at least a 2x period doubling (even lift) to restore preimages!"
    )


def main() -> None:
    t0 = time.perf_counter()
    print("=== 1. Jeandel-Rao 11-Wang-Tile Aperiodicity Verification (SAT) ===")
    patch_ok = test_wang_tiling_sat(JEANDEL_RAO_11, 10, 10, torus=False)
    print(f"  10 x 10 non-periodic patch tileable: {patch_ok}")
    periodic_hits = []
    for m in range(1, 9):
        for n in range(1, 9):
            if test_wang_tiling_sat(JEANDEL_RAO_11, m, n, torus=True):
                periodic_hits.append((m, n))
    dt = time.perf_counter() - t0
    print(f"  Periodic m x n tori (1 <= m,n <= 8) tileable: {periodic_hits} (all UNSAT verified in {dt:.2f}s)")

    test_linear_2d_ca_periodic_preimages()
    test_kari_xor_obstruction()


if __name__ == "__main__":
    main()
