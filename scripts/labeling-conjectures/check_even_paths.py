#!/usr/bin/env -S uv run --no-project
"""Verify the constructions in workbook/graceful-even-paths.md."""

from itertools import pairwise

from check_gap_paths import walecki
from check_pendant_paths import alternating, build


def check(P, X, Y, D):
    assert sorted(P[::2]) == sorted(X)
    assert sorted(P[1::2]) == sorted(Y)
    assert sorted(x + y for x, y in pairwise(P)) == sorted(D)


def block(P, a, j):
    """Complete a run of four-step blocks with the six-step ending."""
    while j <= a:
        assert P[-1] == j
        if j == a - 1:
            P += [a - 1, a + 1, a + 1, a, a - 3, a + 2]
            break
        P += [j + 1, j + 1, j - 2, j + 2]
        j += 2
    return P


def B(a, b):
    """Both ends on the low side."""
    a, b = sorted((a, b))
    n = a + b
    if not a:
        P = [(i + 1) // 2 for i in range(2*b - 1)]
    else:
        if b != 2*a + 1:
            r = a + 1
            P = [0, 2*a + 1, 1] + [z for i in range(a) for z in (i, i+2)]
        else:
            r = a + 2
            if a == 1:
                P = [0, 2, 2, 4, 1, 0, 3]
            else:
                P = block([0, 1, 1, 2*a + 2, 2], a, 2)
        assert P[-1] == r
        P = P[:-1] + [x + r for x in B(a, b-r)]
    check(P, range(n), set(range(n+1)) - {a, b}, range(1, 2*n-1))
    assert P[0] == 0 and P[-1] == n-1
    return P


def front(a):
    if a == 1:
        return [0, 1, 3, 0, 2]
    if a == 2:
        return [0, 2, 1, 0, 5, 1, 3]
    P = [0, 1, 2*a + 1, 0, 2]
    for j in range(2, a, 2):
        if j == a - 2:
            P += [a-2, a-3, a, a-1, a-1, a+1]
        else:
            P += [j+1, j-1, j, j+2]
    return P


def inner(a):
    """The variant of B(a,a+1) with both ends moved in one."""
    if a == 3:
        return [1, 1, 0, 5, 2, 2, 6, 0, 3, 6, 4, 7, 5]
    P = [x + i % 2 for i, x in enumerate(alternating(2*a - 1, 1))]
    T = [0, 1, 2, 0, 4]
    for j in range(4, a+1, 2):
        if j == a - 1:
            T += [a-3, a-2, a-1, a, a-2, a+2]
        else:
            T += [j-1, j-1, j-2, j+2]
    P += [x + (a+2 if i % 2 else a-2) for i, x in enumerate(T) if i]
    P += [0, 2*a-1]
    check(P, range(2*a+1), set(range(2*a+2)) - {a, a+1}, range(1, 4*a+1))
    return P


SEEDS = {
    (1, 3): [0, 1, 2, 0, 4, 2],
    (1, 6): [0, 1, 2, 0, 4, 2, 3, 4, 5, 3, 7, 5],
    (2, 3): [0, 1, 1, 2, 4, 0, 5, 3],
    (2, 4): [0, 1, 1, 3, 3, 0, 5, 2, 6, 4],
    (2, 5): [0, 1, 1, 2, 3, 3, 6, 4, 4, 0, 7, 5],
    (4, 6): [0, 1, 2, 0, 5, 2, 7, 4, 8, 6, 9, 7, 3, 5, 1, 3, 10, 8],
}


def C(a, b):
    """Start high and end low, omitting one sum."""
    a, b = sorted((a, b))
    n = a + b
    if (a, b) in SEEDS:
        P = SEEDS[a, b].copy()
    elif b == a + 1:
        assert a >= 3
        U = [0, 0] + [x + 1 for x in inner(a-1)] + [n]
        P = [n - 2*(i % 2) - x for i, x in enumerate(U[::-1])]
    elif b == 2*a + 1:
        r = a + 2
        T = block([0, 0, 2, 2, 1, 2*a + 2, 3], a, 3)
        P = C(a-1, a)[:-1] + [n-2 + 2*(i % 2) - x
                              for i, x in enumerate(T[::-1])]
    else:
        r = a + 1
        T = front(a)
        assert T[-1] == r
        P = T[:-1] + [x + r for x in C(a, b-r)]
    check(P, set(range(n+1)) - {a, b}, range(n-1),
          set(range(1, 2*n-1)) - {2*n-3})
    assert P[0] == 0 and P[-1] == n-2
    return P


SPECIAL = {
    (3, 1): [1, 1, 0, 0, 3, 2, 2],
    (5, 1): [1, 1, 0, 0, 3, 3, 2, 2, 5, 4, 4],
    (5, 3): [3, 2, 1, 1, 0, 0, 4, 3, 5, 4, 2],
    (11, 7): [7, 3, 5, 0, 0, 1, 1, 2, 2, 4, 3, 6, 6, 5,
              8, 7, 9, 8, 10, 9, 11, 10, 4],
}


def last_low(q, d):
    if (q, d) == (1, 1):
        return [1, 0, 0]
    assert 0 <= 3*d <= 2*q and q != 2*d
    if d == 0:
        return [i // 2 for i in range(2*q+1)]
    if (q, d) in SPECIAL:
        return SPECIAL[q, d]
    s, odd = divmod(d, 2)
    b = q-s
    S = s + odd
    A = b-d
    n = S+A
    if odd:
        P = C(S, A)
        for j in range(n+1, b+1):
            P += [j, j-2]
    else:
        P = B(S, A)
        for j in range(n+1, b+1):
            P += [j, j-1]
    P += [A]
    P = [b - (1+odd)*(i % 2) - x for i, x in enumerate(P[::-1])]
    if odd:
        P.append(b-1)
    P += [x for i in range(b+1, q+1) for x in (i, i-1)]
    return P + [q-d]


def two_leaves(d):
    assert d >= 2
    if d == 2:
        return [2, 2, 1, 1, 0, 0, 5, 3]
    if d == 4:
        return [4, 2, 0, 0, 1, 3, 2, 1, 7, 6, 3, 4, 6, 5, 9, 7]
    P = [d - 1 + 2*(i % 2) - x for i, x in enumerate(C(1, d)[::-1])]
    j, = [i for i, (x, y) in enumerate(pairwise(P)) if x+y == d]
    y = P[j + j % 2]
    V = [x + d + 2*(i % 2) for i, x in enumerate(alternating(2*d, y))]
    P[j+1:j+1] = V if j % 2 else V[::-1]
    return [2*d + 1 - 2*(i % 2) - x for i, x in enumerate(P[::-1])]


if __name__ == "__main__":
    for q in range(1, 50):
        for d in range(max(1, 2*q//3) + 1):
            if q == 2*d:
                continue
            P = last_low(q, d)
            check(P, range(q+1), range(q), range(2*q))
            assert P[0] == d and P[-2:] == [q-1, q-d]
            core = list(pairwise(walecki(2*d + 3)))
            for t in (1, 2, q + 2):
                build(core, d, P[:-1], [q-d, *range(q+1, q+t)])
                rev = [q + t - 1 - x if not i % 2 else q - 1 - x
                       for i, x in enumerate(P[:-1])]
                rev_leaves = [t-1 + d, *range(t-1)]
                d2 = q + t - 1 - d
                core2 = list(pairwise(walecki(2*d2 + 3)))
                build(core2, d2, rev, rev_leaves)
    for d in range(2, 30):
        core = list(pairwise(walecki(4*d + 2)))
        P = two_leaves(d)
        assert P[0] == d and P[-1] == 2*d-1
        for t in (2, 3, 10):
            build(core, d, P, [2*d, d+1, *range(2*d+2, 2*d+t)])
    print("Alternating paths and terminal leaves checked")
