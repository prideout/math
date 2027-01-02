#!/usr/bin/env -S uv run --no-project
"""Construct the alternating brooms of workbook/graceful-brooms.md."""

from itertools import pairwise

from check_even_paths import last_low, two_leaves
from check_gap_paths import walecki
from check_odd_paths import near_zero
from check_pendant_paths import alternating, build


def above(q, t, l, j):
    """Finish with the R high ranks closest to M, with one possible hole."""
    R = q-1-l
    v = R-j
    if v == 0:
        P = [(i+1)//2 for i in range(2*R+1)]
    else:
        P = near_zero(R, v)[1:]
    assert P[0] == 0 and P[-1] == j
    M = q+t-1
    return [l+x if not i % 2 else M-R+x for i, x in enumerate(P[::-1])]


def split(q, t, d):
    l = (q-1)//2
    if d < 2*l:
        return ([d] + alternating(2*l, 2*l-1-d) + above(q, t, l, l))
    assert q == 2*l+2 and d == 2*l and t == q-3
    if q == 8:
        return [6, 0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6, 7, 5, 9, 7]
    U = near_zero(l+1, 2)[3:]
    return [d] + [l+1-x for x in U[::-1]] + [l+1] + above(q, t, l+1, l-1)


def many(q, t, d):
    k = q-2
    if d <= k:
        return alternating(2*q-2, d) + [q-1+d, q-1]
    if 2*d != 3*k:
        return [d] + alternating(2*k+1, 2*k-d) + [2*k+1, k+1]
    if q == 4:
        return [3, 1, 0, 0, 2, 3, t+3, 2]
    w = k//2
    P = near_zero(k+1, w+1)[3:]
    assert P[0] == 1
    return [d] + [k+1-x for x in P[::-1]] + [d+1, k+1]


def broom(q, t, d):
    M = q+t-1
    if q == 1:
        return [d, 0]
    if t == 1:
        return alternating(2*q+1, d)[:-1]
    if d*2 > M:
        P = broom(q, t, M-d)
        return [(q-1 if i%2 else M)-x for i, x in enumerate(P)]
    if t >= q-2:
        return many(q, t, d)
    if d < (q-1)//2:
        return last_low(q, d)[:-1]
    if q == 6:
        return two_leaves(d) if 2*d == q else last_low(q, d)[:-1]
    return split(q, t, d)


def verify(q, t, d, P):
    M = q+t-1
    U = set(range(M+1)) - set(P[::2])
    assert len(U) == t and len(P) == 2*q and P[0] == d
    sums = [x+y for x, y in pairwise(P)] + [P[-1]+x for x in U]
    assert sorted(sums) == list(range(q+M))
    core = list(pairwise(walecki(2*d+3)))
    build(core, d, P, U)


def allowed(q, t, d):
    if q == 1:
        return 0 <= d <= t
    M = q+t-1
    return 0 <= d <= M and min(d, M-d) <= 2*q-4 and not (t == 1 and q == 2*d)


def small(q, t):
    """Check necessity independently by trying the short alternating paths."""
    from itertools import permutations

    good = set()
    for H in permutations(range(q+t), q):
        if H[0] in good:
            continue
        U = set(range(q+t)) - set(H)
        for L in permutations(range(q)):
            P = [x for pair in zip(H, L) for x in pair]
            sums = {x+y for x, y in pairwise(P)} | {L[-1]+x for x in U}
            if len(sums) == 2*q+t-1:
                good.add(H[0])
                break
    assert good == {d for d in range(q+t) if allowed(q, t, d)}


if __name__ == "__main__":
    for q in range(1, 5):
        for t in range(1, 5):
            small(q, t)
    for q in range(1, 25):
        for t in {1, 2, q-3, q-2, q+2, 3*q-6, 3*q-5, 4*q}:
            if t <= 0:
                continue
            for d in range(q+t):
                if allowed(q, t, d):
                    verify(q, t, d, broom(q, t, d))
                if q >= 2 and t >= q-2 and d <= 2*q-4:
                    P = many(q, t, d)
                    assert (P[-1] == q-1) == ((q, d) != (4, 3))
                    verify(q, t, d, P)
    print("Broom criteria, both intervals and terminal zero checked")
