#!/usr/bin/env -S uv run --no-project
"""Verify the constructions in workbook/graceful-double-brooms.md."""

from itertools import pairwise

from check_brooms import broom
from check_even_paths import last_low
from check_gap_paths import starting_at, walecki
from check_junction import reflected
from check_pendant_paths import alternating, check_tree, short_odd


def odd(q, b, d):
    """The odd broom, with either half of the first rank interval."""
    if 2*d < q:
        T = odd(q, b, q-d)
        return [(q+b-1 if i % 2 else q)-x for i, x in enumerate(T)]
    if 2*d == q:
        if d == 0:
            return [0]
        T = [d+(i+1)//2 for i in range(2*d+1)]
        T[d:d] = alternating(2*d, 2*d-1-T[d-1])
        return T
    e = q-d
    T = short_odd(2*q+1, d)
    return [x+b if i % 2 and x >= e else x for i, x in enumerate(T)]


def labels(p, b, d):
    """Return just the path from x1 to B. The unused labels go at B."""
    assert b >= 1 and p >= 1
    n = p+b
    if b == 1:
        return starting_at(n, d)[:-1]
    if (p, d) == (5, 3):
        return [3, 4, 1, 5, 0]
    if (p, d) == (4, 1):
        return [1, 2, 4, 0]
    if p == 2*d:
        return walecki(p)[::-1]
    q = p//2
    assert 0 <= d <= q or (p == 2 and d <= b)
    T = odd(q, b, d) if p % 2 else broom(q, b, d)
    return [n-1-x if i % 2 else x for i, x in enumerate(T)]


def branch(p, b, d):
    R = labels(p, b, d)
    assert len(R) == p and R[0] == d
    U = sorted(set(range(p+b)) - set(R))
    assert len(U) == b
    check_tree([*pairwise(R), *((R[-1], x) for x in U)])
    return R, U


def spine(P, X, Y):
    edges = list(pairwise(P))
    edges += [(P[0], x) for x in X]
    edges += [(P[-1], y) for y in Y]
    check_tree(edges)
    return edges


def prefix(a, r, T):
    """Star with a distinguished leaf, followed by 2r-1 path vertices."""
    assert len(T) == 2*r-1 and 0 <= T[0] <= a
    g = a+r
    P = [g, r-1+T[0]]
    P += [r-2-x if i % 2 else g+1+x for i, x in enumerate(T)]
    X = [r-1+i for i in range(a+1) if i != T[0]]
    assert all(min(x, y) < g <= max(x, y) for x, y in spine(P, X, []))
    assert P[-1] >= g
    return P, X, g


def join(P, X, g, R, Y):
    n = len(R)+len(Y)
    assert P[-1]-g == R[0]

    def shift(x):
        return x+n if x >= g else x

    return ([shift(x) for x in P] + [g+x for x in R],
            [shift(x) for x in X], [g+x for x in Y])


def three(a, b):
    m = a+b+3
    if a % 2 and not b % 2:
        P = [m, 0, m-2, 2]
        U = {*range(3, m-2), m-1}
        X = {1} | reflected(U, m+2, a-1)
        return P, X, U-X
    P = [m, 0, m-1, 1]
    U = set(range(2, m-1))
    X = reflected(U, m+1, a)
    return P, X, U-X


def center(a, b, h):
    """An endpoint of the spine, also after losing its last leaf."""
    # Start at A = 0 and make the b leaves at B into a single group.
    P = walecki(h+b+1)[:h+1]
    m = a+b+h
    X = list(range(h+b+1, m+1))
    Y = sorted(set(range(m+1)) - set(P) - set(X))
    return P, X, Y


def construct(h, j, a, b):
    if j > h-j:
        P, Y, X = construct(h, h-j, b, a)
        return P[::-1], X, Y
    if j == 0:
        return center(a, b, h)
    if h == 3:
        return three(a, b)
    r = (j+1)//2
    p = h-2*r
    T = [i//2 for i in range(2*r-1)]
    if p < 2*r:
        assert j == 2*r-1 and p in (2*r-2, 2*r-1)
        if r != 3:
            T = last_low(r-1, 1)
        elif p == 4 and b > 1:
            if a == 1:
                P, Y, X = construct(h, j, b, a)
                return P[::-1], X, Y
            T = [2, 1, 3, 2, 0, 0, 1]
            r, p = 4, 2
    P, X, g = prefix(a, r, T)
    assert P[j] in (0, a+2*r)
    R, Y = branch(p, b, P[-1]-g)
    return join(P, X, g, R, Y)


def test(h, j, a, b):
    P, X, Y = construct(h, j, a, b)
    m = h+a+b
    assert len(P) == h+1 and len(X) == a and len(Y) == b
    assert P[j] in (0, m)
    spine(P, X, Y)
    if j == 0:
        P, X, Y = center(a-1, b, h)
        assert P[0] == 0
        spine(P, [*X, m], Y)


if __name__ == "__main__":
    for p in range(1, 46):
        for b in (1, 2, 3, 5, 2*p+1):
            for d in range(p//2+1):
                branch(p, b, d)
    for h in range(3, 35):
        for a in (1, 2, 3, 16):
            for b in (1, 2, 5, 21):
                for j in range(h+1):
                    test(h, j, a, b)
    print("Broom roots, preserved extremes and double brooms checked")
