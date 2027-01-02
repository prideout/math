#!/usr/bin/env -S uv run --no-project
"""Read and check the constructions in workbook/graceful-junction.md."""

from itertools import pairwise
from pathlib import Path

from check_gap_paths import starting_at, tree, walecki
from check_gaps import check_insert
from check_pendant_paths import check_tree


PATH = Path(__file__).resolve().parents[2] / "workbook" / "graceful-junction.md"


def tables():
    for t in PATH.read_text().split("```text\n")[1:]:
        yield [line.split() for line in t.split("\n```")[0].splitlines()[1:]]


SHORT, BASE, LONG, TAILS, SMALL = tables()
BASE = {(w, u): P for w, u, *P in (map(int, row) for row in BASE)}
TAILS = {(w, e, u): P for w, e, u, *P in (map(int, row) for row in TAILS)}


def reflected(U, c, b):
    available = sorted(x for x in U if c-x in U and x < c-x)
    R = available[:b//2]
    R += [c-x for x in R]
    if b % 2:
        assert not c % 2 and c//2 in U
        R += [c//2]
    assert len(R) == b
    return set(R)


def add(edges, g, A, B, x, y):
    check_insert(edges, A, g)
    n = x+y

    def shifted(p):
        return p if p < g else p+n

    edges = [(shifted(p), shifted(q)) for p, q in edges]
    U = range(g, g+n)
    R = reflected(U, shifted(A)+shifted(B), y)
    edges += [(shifted(B if i in R else A), i) for i in U]
    check_tree(edges)


def short():
    for row in SHORT:
        h, A, B, a, b, g, *P = [int(x) if x != "-" else None for x in row]
        S = [a] if a is not None else []
        edges = tree(len(S), len(S), h, A, B, P[0], P[1:], S)
        if S:
            assert (B, b) in edges
        assert min(P[:2]) == 0 and (max(P[:2]) == len(edges) or h == 5)
        assert abs(abs(2*g-1-2*A) - abs(2*g-1-2*B)) == 2
        for x in range(6):
            for y in range(6):
                if (x+y) % 2 and y % 2 or x == 0:
                    add(edges, g, A, B, y, x)
                else:
                    add(edges, g, A, B, x, y)


def front(w, u):
    if (w, u) in BASE:
        return BASE[w, u].copy()
    r = u - w - 1
    P = front(w, r)
    for j in range(w, 0, -1):
        P += [r+1+j, r+j-1]
    return P + [r+1, r+2*w+1]


def tail(w, e, u):
    if not e:
        assert w == 1
        return [x+1 for x in walecki(u)]
    if (w, e, u) in TAILS:
        return TAILS[w, e, u].copy()

    def read(x):
        return u-int(x[1:] or "0") if x.startswith("U") else int(x)

    row, = [row for row in LONG if row[:2] == [str(w), str(e)]]
    assert u >= int(row[2])
    P = list(map(read, row[3:-1]))
    lo, hi = map(read, row[-1][1:-1].split(","))
    return P[:-1] + [x+lo for x in starting_at(hi-lo+1, P[-1]-lo)]


def check_long():
    for u in range(5, 33):
        for w, e in [(1, 0), (1, 1), (1, 2), (2, 1), (2, 2)]:
            M = 3*u+1
            P = [M-x if i % 2 else x for i, x in enumerate(front(w, u))]
            Q = tail(w, e, u)
            assert Q[0] == w and P[-1] == u+w and P[1] == M
            S = [u+x for x in set(range(1, u+1)) - set(Q)]
            edges = tree(e, 0, 3*u-1-e, u, M-w, 0,
                         P[1:-1]+[u+x for x in Q], S)
            for x in range(w, w+4):
                for y in range(1, 5):
                    if y % 2 == 0 or (x+y-w) % 2:
                        add(edges, 2*u+1, u, M-w, x, y)


def small():
    for row in SMALL:
        a, b, A, B, *R = map(int, row)
        g, *P = R[a+b:]
        t = 1+P[-1]-g if P[-1] >= g else g-P[-1]
        h = len(P)-1
        assert P[0] == 0 and P[1] == a+b+h+2
        edges = tree(a, b, h, A, B, 0, P[1:], R[:a])
        assert all((B, x) in edges for x in R[a:a+b])
        assert all(min(x, y) < g <= max(x, y) for x, y in edges)
        for n in range(t, t+10):
            def shift(x):
                return x+n if x >= g else x
            tip = shift(P[-1])
            j = tip + (n if tip < g else -n) - g
            Q = [tip] + [g+x for x in starting_at(n, j)]
            check_tree([(shift(x), shift(y)) for x, y in edges]
                       + list(pairwise(Q)))
    tree(2, 2, 12, 2, 15, 0,
         [18, 1, 17, 3, 16, 4, 14, 5, 6, 12, 8, 11], [9, 13])


def bare():
    for a in range(1, 15):
        for b in range(1, a+1):
            m = a+b+2
            d = (a-b) % (4 if b % 2 else 2)
            r = (m-d)//2
            S = reflected(range(1, r), r, b)
            T = set(range(1, m+1)) - S - {r, 2*r}
            tree(a, b, 0, 0, r, 2*r, [], list(T))


if __name__ == "__main__":
    short()
    check_long()
    small()
    bare()
    print("Junction labelings, transfers and the distance bound checked")
