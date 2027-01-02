#!/usr/bin/env -S uv run --no-project
"""Read the small rank lists and check the terminal zero construction."""

from itertools import pairwise
from pathlib import Path

from check_brooms import many
from check_even_paths import B, check, last_low, two_leaves
from check_gap_paths import walecki
from check_odd_paths import near_zero
from check_pendant_paths import alternating, build


WORKBOOK = Path(__file__).resolve().parents[2] / "workbook"


def rows(file, k):
    for block in (WORKBOOK / file).read_text().split("```text\n")[1:]:
        lines = block.split("\n```")[0].splitlines()[1:]
        data = [list(map(int, line.split())) for line in lines]
        yield {tuple(line[:k]): line[k:] for line in data}


_, SHORT = rows("graceful-terminal-zero.md", 4)
DIRECT, PREFIX, BASE = rows("graceful-terminal-lists.md", 3)


def F(s, a, b):
    if (s, a, b) in BASE:
        P = BASE[s, a, b]
    else:
        (r, T), = [(r, T) for (x, y, r), T in PREFIX.items()
                   if (x, y) == (a, b)]
        assert T[0] == b and T[-1] == b+r
        check(T, set(range(r)) | {r+b}, set(range(r)) - {a} | {r+a},
              range(1, 2*r+1))
        P = T[:-1] + [r+x for x in F(s-r, a, b)]
    h = b % 2
    v = s+a+b//2
    assert P[0] == b and P[-1] == v+h
    check(P, set(range(v+1+h)) - {s}, set(range(v+1)) - {a},
          range(1, 2*v+h))
    return P


def R(s, a, b):
    """A path from high b to low a with high s missing."""
    n = 2*s+a+b
    if (s, a, b) in DIRECT:
        P = DIRECT[s, a, b]
    elif s == 0:
        P = [x+1-i%2 for i, x in enumerate(alternating(2*n, b-1))]
    elif a == 0:
        P = B(s, b)
        for j in range(s+b+1, n+1):
            P += [j, j-1]
        P = [b] + P[::-1]
    elif b == 0:
        V = near_zero(3*s-1+a, 2*s-1)
        P = [x+1-s-i%2 for i, x in enumerate(V[2*s:])]
    else:
        v = s+a+b//2
        P = F(s, a, b).copy()
        if b % 2:
            P += [v+1]
        for j in range(v+1+b%2, n):
            P += [j, j]
        P += [n, a]
    assert P[0] == b and P[-1] == a
    check(P, set(range(n+1)) - {s}, range(n), range(1, 2*n))
    return P


def ends(s, i, j):
    c = i+j
    if s == 0:
        return i, j+1
    if j == 0 and i:
        return i+1, 0
    if i == 0 and c <= 2:
        return (1, j) if s == j+1 else (0, j+1)
    if c == 2:
        return (2, 1) if s == 2 else (1, 2)
    if c == 3:
        return (1, 3) if s == 2 else (2, 2)
    return (3, 2) if c == 4 else (3, 3)


def splice(P, u, e, t, v):
    """Grow a solution of size v with t-1 leaves to size u with t."""
    N = v+t+e-2
    n = u-v
    c = 3*v-1-u
    s = n-v
    h = N+v-c
    assert h == N+1+s
    k, = [k for k, (x, y) in enumerate(pairwise(P)) if x+y == h]
    i, j = N-P[k+1-k%2], v-P[k+k%2]
    assert i+j == c
    a, b = ends(s, i, j)
    assert sorted([a-i, b-j]) == [0, 1]
    T = [x+1+(v if r % 2 else N) for r, x in enumerate(R(s, a, b))]
    return P[:k+1] + (T[::-1] if k % 2 else T) + P[k+1:]


def allowed(u, e, d, t):
    """p = 2u+1+e. Test for the extreme label at the new parent."""
    if u == 0:
        return 0 <= d <= e*t
    D = u+e*t-d
    if d < 0 or 2*u-1 > 3**t*(2*D-1):
        return False
    if not e:
        return (u, d) != (3, 1)
    return d <= 2*u-2 and (u, d) != (3, 3) and (t != 1 or u+1 != 2*d)


def reflect(P, u, e, t):
    N = u+t+e-1
    return [(N if i % 2 else u)-x for i, x in enumerate(P[::-1])]


def make(u, e, d, t):
    assert allowed(u, e, d, t)
    D = u+e*t-d
    if u == 0:
        return [0, D] if e else [0]
    if t > 1 and allowed(u, e, d, t-1):
        t0 = next(r for r in range(1, t) if allowed(u, e, d, r))
        P = make(u, e, d, t0)
        return [x+(t-t0)*(i%2) for i, x in enumerate(P)]
    if not e and t == 1:
        if d == 0:
            return [(i+1)//2 for i in range(2*u+1)]
        return near_zero(u, d)[1:]
    if e:
        if t == 1:
            P = last_low(u+1, d)[:-1]
        elif u+1 == 2*d:
            P = two_leaves(d)
        elif t >= u-1:
            P = many(u+1, t, d)
        elif D == 1 and u < 3*t:
            V = near_zero(u, u-t)
            P = [d] + [u-x for x in V[:2:-1]] + [d+1, u]
        else:
            P = None
        if P:
            return reflect(P, u, e, t)
    if u < 9:
        return SHORT[u, e, d, t]
    v = (u+3)//3
    if e and t == 2 and v == 2*D-1:
        v += 1
    P = make(v, e, v+e*(t-1)-D, t-1)
    return splice(P, u, e, t, v)


def verify(u, e, d, t):
    N = u+t+e-1
    P = make(u, e, d, t)
    assert P[0] == 0 and P[-1] == u+e*t-d
    leaves = set(range(N+1)) - set(P[1::2])
    assert len(leaves) == t
    check(P, range(u+1), set(range(N+1)) - leaves,
          set(range(u+N+1)) - leaves)
    raw = [(N if i % 2 else u)-x for i, x in enumerate(P)][::-1]
    core = list(pairwise(walecki(2*d+3)))
    edges, r = build(core, d, raw, [N-x for x in leaves])
    assert r == (0 if e else len(edges))


if __name__ == "__main__":
    for key in SHORT:
        verify(*key)
    for u in range(42):
        for e in (0, 1):
            for d in range(2*u+2):
                for t in (1, 2, 3, 4, 5, u+2):
                    if allowed(u, e, d, t):
                        verify(u, e, d, t)
    for t in range(1, 7):
        for D in (1, 2, 3):
            w = (3**t*(2*D-1)+1)//2
            for u in range(max(1, w-2), w+1):
                for e in (0, 1):
                    if allowed(u, e, u+e*t-D, t):
                        verify(u, e, u+e*t-D, t)
    print("Terminal zero, rank tables and tripling up to six leaves checked")
