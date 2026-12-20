#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Verify the finite arithmetic checks in Note 0008 (Topological concordance order of 12n846).

Uses only the Python standard library (exact rational arithmetic for det M = 701^2
and finite-field arithmetic in F_2803[i]/(i^2 + 1) for the 140 coset representatives
on both eigencharacter axes).
"""

from __future__ import annotations

from fractions import Fraction as Q

# Signed planar diagram of 12n846 (12 crossings, arcs 1..24 in cyclic order).
PD: list[tuple[int, int, int, int]] = [
    (1, 7, 2, 6),
    (12, 4, 13, 3),
    (14, 5, 15, 6),
    (7, 16, 8, 17),
    (22, 10, 23, 9),
    (20, 12, 21, 11),
    (18, 13, 19, 14),
    (15, 24, 16, 1),
    (2, 17, 3, 18),
    (4, 20, 5, 19),
    (10, 22, 11, 21),
    (8, 24, 9, 23),
]

EXPECTED_TRIPLES: list[tuple[int, int, int]] = [
    (2, 0, 11),
    (1, 6, 5),
    (2, 6, 7),
    (8, 2, 3),
    (4, 11, 10),
    (5, 10, 9),
    (6, 8, 9),
    (11, 7, 8),
    (8, 0, 1),
    (9, 2, 1),
    (10, 5, 4),
    (11, 4, 3),
]

# Eigencharacter rows u (eigenvalue 210) and v (eigenvalue 464) on strands 0..11.
U_ROW = [116, 674, 566, 539, 540, 541, 650, 681, 6, 2, 1, 0]
V_ROW = [526, 26, 135, 161, 162, 163, 55, 168, 141, 2, 1, 0]

Q_PRIME = 701
L_PRIME = 2803
ALPHA = 210
BETA = 464


def derive_triples() -> list[tuple[int, int, int]]:
    """Derive the 12 Wirtinger triples (a, b, g) directly from the PD code."""
    under_in = {row[0] for row in PD}
    assert len(under_in) == 12
    # Label strands 0..11 starting just after the undercrossing at arc 1.
    strand: dict[int, int] = {}
    cur = 11
    for arc in range(1, 25):
        strand[arc] = cur
        if arc in under_in:
            cur = (cur + 1) % 12
    triples: list[tuple[int, int, int]] = []
    for a_arc, b_arc, c_arc, d_arc in PD:
        assert strand[b_arc] == strand[d_arc]
        over = strand[b_arc]
        if d_arc == (b_arc % 24) + 1:
            b, g = strand[a_arc], strand[c_arc]
        else:
            assert b_arc == (d_arc % 24) + 1
            b, g = strand[c_arc], strand[a_arc]
        triples.append((over, b, g))
    return triples


def main() -> None:
    triples = derive_triples()
    assert triples == EXPECTED_TRIPLES

    assert (ALPHA * BETA) % Q_PRIME == 1
    assert pow(ALPHA, 5, Q_PRIME) == 1 and pow(BETA, 5, Q_PRIME) == 1
    for row, eig in [(U_ROW, ALPHA), (V_ROW, BETA)]:
        assert row[-2:] == [1, 0]
        for a, b, g in triples:
            assert ((1 - eig) * row[a] + eig * row[b] - row[g]) % Q_PRIME == 0

    def run_det(A, zero, one, add, neg, mul, inv):
        d = one
        for j in range(55):
            k = next((i for i in range(j, 55) if A[i][j] != zero), None)
            if k is None:
                return zero
            if k != j:
                A[j], A[k] = A[k], A[j]
                d = neg(d)
            d = mul(d, A[j][j])
            v = neg(inv(A[j][j]))
            cols = [i for i in range(j + 1, 55) if A[j][i] != zero]
            for B in A[j + 1 :]:
                if B[j] == zero:
                    continue
                u = mul(v, B[j])
                for i in cols:
                    B[i] = add(B[i], mul(u, A[j][i]))
        return d

    def calc(phase, t, zero, one, add, neg, mul, inv, replace=None):
        A = []
        for i, (a, b, g) in enumerate(triples[:-1]):
            for k in range(5):
                row = [zero] * 55

                def put(j, n, x):
                    if j < 11:
                        row[5 * j + n] = add(row[5 * j + n], x)

                diff = k == 4 and i == replace
                if not diff:
                    put(a, k, one)
                    put(g, k, neg(one))
                y = t if (k == 4 and not diff) else one
                put(a, (k + 1) % 5, neg(mul(y, phase(g, k))))
                put(b, (k + 1) % 5, mul(y, phase(a, k)))
                A.append(row)
        return run_det(A, zero, one, add, neg, mul, inv)

    # 1. Exact rational determinant of the 5-fold branched cover presentation.
    det_m = calc(
        lambda j, k: Q(1),
        Q(1),
        Q(0),
        Q(1),
        lambda x, y: x + y,
        lambda x: -x,
        lambda x, y: x * y,
        lambda x: 1 / x,
    )
    assert det_m == Q_PRIME * Q_PRIME == 491401
    print(f"det(M) = {det_m} = {Q_PRIME}^2")

    # 2. Twisted Alexander evaluations in L = F_2803[i]/(i^2 + 1).
    zero, one = (0, 0), (1, 0)

    def add(x, y):
        return ((x[0] + y[0]) % L_PRIME, (x[1] + y[1]) % L_PRIME)

    def neg(x):
        return (-x[0] % L_PRIME, -x[1] % L_PRIME)

    def mul(x, y):
        a, b = x
        c, d = y
        return ((a * c - b * d) % L_PRIME, (a * d + b * c) % L_PRIME)

    def inv(x):
        a, b = x
        m = pow(a * a + b * b, -1, L_PRIME)
        return (a * m % L_PRIME, -b * m % L_PRIME)

    z, r = (717, 924), (1344, 2763)
    Z = [one]
    for _ in range(Q_PRIME):
        Z.append(mul(Z[-1], z))
    assert Z[Q_PRIME] == one and z != one and r != one
    assert inv(r) == (r[0], -r[1] % L_PRIME)

    H = {pow(ALPHA, k, Q_PRIME) for k in range(5)}
    assert H == {1, 89, 210, 464, 638}
    T = sorted({min((s * h) % Q_PRIME for h in H) for s in range(1, Q_PRIME)})
    assert len(T) == 140

    for name, row, eig in [("u", U_ROW, ALPHA), ("v", V_ROW, BETA)]:
        def eval_s(s, rep=None):
            def phase(j, k):
                return Z[(s * row[j] * pow(eig, k, Q_PRIME)) % Q_PRIME]

            return calc(phase, r, zero, one, add, neg, mul, inv, rep)

        p0 = eval_s(0)
        p1 = eval_s(1)
        assert p0 == (2704, 2627)
        assert p1 == zero
        slope = zero
        for i in range(11):
            slope = add(slope, eval_s(1, i))
        assert slope == (272, 2441)
        prod = one
        for s in T:
            if s == 1:
                continue
            val = eval_s(s)
            assert val != zero
            prod = mul(prod, val)
        assert prod == (2428, 1629)
        print(f"axis {name}: P_0(r)={p0}, P_1(r)={p1}, P'_1(r)={slope}, prod={prod}")

    print("OK")


if __name__ == "__main__":
    main()
