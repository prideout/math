#!/usr/bin/env -S uv run --no-project
"""Check workbook/graceful-odd-paths.md by direct construction."""

from itertools import pairwise

from check_even_paths import check, front, last_low
from check_gap_paths import walecki
from check_pendant_paths import alternating, build


SEEDS = {
    (1, 3): [0, 1, 2, 0, 4, 2, 3, 4],
    (3, 1): [0, 2, 1, 0, 4, 3, 2, 4],
    (2, 5): [0, 1, 1, 2, 3, 3, 5, 4, 6, 6, 7, 0, 4, 7],
    (5, 2): [0, 1, 2, 0, 4, 3, 3, 6, 7, 5, 6, 4, 1, 7],
    (4, 4): [0, 1, 2, 0, 5, 2, 6, 3, 1, 5, 7, 6, 8, 7, 3, 8],
    (2, 1): [0, 2, 3, 0, 1, 3],
    (3, 2): [0, 1, 2, 0, 4, 3, 5, 4, 1, 5],
}


def J(a, b):
    """One omission in each of the two parts."""
    n = a + b
    if (a, b) in SEEDS:
        P = SEEDS[a, b].copy()
    elif b == 0:
        P = [(i+1)//2 for i in range(2*a)]
    elif a < b:
        r = a+1
        P = front(a)[:-1] + [r + x for x in J(a, b-r)]
    elif b + 1 < a:
        r = b+1
        T = [0, 2*b + 1, 1] + [z for i in range(b) for z in (i, i+2)]
        P = T[:-1] + [r + x for x in J(a-r, b)]
    elif a == b:
        assert a >= 3
        T = [0, 2, 2, 1]
        if a >= 5:
            T += [x+3 for x in alternating(2*a-6, 1)]
        P = [0, 1] + [n-x for x in T] + T[::-1] + [n-1, n]
    else:
        assert a == b+1 and b >= 3
        V = last_low(b, 1)
        P = [0, n-1, n, 0]
        P += [x for j in range(1, b) for x in (j, j)] + [b]
        P += [x+b+1+i % 2 for i, x in enumerate(V[:-2])]
    check(P, set(range(n+1)) - {a}, set(range(n+1)) - {b}, range(1, 2*n))
    assert P[0] == 0 and P[-1] == n
    return P


def near_zero(q, d):
    """Both sides use 0 through q. Start high d, low 0."""
    assert d > 0 and 3*d < 2*q and (q, d) != (3, 1)
    s, odd = divmod(d, 2)
    S = s+odd
    A = q - 3*s - odd*2
    b = q-s
    assert b == 2*S + A
    if A == S and S in (1, 2):
        return {
            (4, 2): [2, 0, 0, 1, 3, 3, 4, 4, 1, 2],
            (8, 4): [4, 0, 0, 1, 1, 2, 3, 3, 5, 5, 2, 7, 6, 6, 8, 8, 7, 4],
            (7, 3): [3, 0, 0, 1, 1, 3, 2, 5, 5, 6, 6, 7, 7, 2, 4, 4],
        }[q, d]
    if A == 0:
        # Reverse the even-case list on 2S highs and 2S lows.
        assert odd
        V = [(j+1)//2 for j in range(2*S-1)]
        V += [x for j in range(S+1, b+1) for x in (j, j-1)]
        V.append(0)
        V.reverse()
    else:
        V = J(S, A) if odd else J(A, S)
        for j in range(S + A + 1, b+1):
            V += [j, j]
        if odd:
            V.pop()
        V += [A]
    return [d] + [j//2 for j in range(d)] + [
        x + s + (odd if i % 2 else 0) for i, x in enumerate(V)]


if __name__ == "__main__":
    for q in range(2, 50):
        for d in range(1, (2*q-1)//3+1):
            if (q, d) == (3, 1):
                continue
            P = near_zero(q, d)
            check(P, range(q+1), range(q+1), range(2*q+1))
            assert P[:2] == [d, 0] and P[-1] == q-d
            R = [q-x for x in P[::-1]]
            core = list(pairwise(walecki(2*d+3)))
            edges, tip = build(core, d, R[:-1], [R[-1]])
            assert tip == len(edges)
    print("The two starting ranks and the tip at the maximum checked")
