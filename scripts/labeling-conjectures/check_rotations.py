#!/usr/bin/env -S uv run --no-project
"""Check the constructions in workbook/graceful-rotations.md."""

from itertools import pairwise
from pathlib import Path

from check_gap_paths import starting_at, tree, walecki
from check_gaps import check_insert
from check_junction import add
from check_pendant_paths import alternating, build, check_tree, ordinary


PATH = Path(__file__).resolve().parents[2] / "workbook" / "graceful-rotations.md"


def tables():
    for t in PATH.read_text().split("```text\n")[1:]:
        yield [line.split() for line in t.split("\n```")[0].splitlines()[1:]]


BRIDGES, OVERLAP, SHORT = tables()


def three_runs(n):
    s, e = divmod(n, 3)
    assert s and e < 2
    F = [3*i//2 for i in range(s+1)]
    C = [(3*i+1)//2 for i in range(s)]
    start = [x+1 for x in F[:-1]]
    return start + (F[::-1]+C if e else C[::-1]+F[:-1])


def lengths(p, t):
    r, odd = divmod(p-t, 2)
    for n in (3*r+odd, 3*r+1+2*odd):
        if n >= 3 and (p == n or p-n >= 3 and p-n != 5):
            yield n


def bridge(t):
    if t <= 5:
        row, = [r for r in BRIDGES if str(t) in r[0].split(",")]
        _, n, peaks, *P = row
        assert int(n) == len(P) and str(t) in peaks.split(",")
        return list(map(int, P))
    k = (t-2)//2 + t % 2
    return alternating(2*k, 1) + [k+1, k+1, k, k]


def extreme(core, P, t):
    edges, tip = build(core, 1, P)
    x = edges[len(core)+t-1][1]
    assert x in (0, len(edges))
    return edges, tip


def early(core, g, P, t, extra):
    edges, tip = extreme(core, P, t)
    G = g + len(P)//2
    assert tip == 1
    assert all(min(x, y) < G <= max(x, y) for x, y in edges)
    Q = [tip] + [G+i for i in starting_at(extra, 1+extra-G)]

    def shift(x):
        return x+extra if x >= G else x

    check_tree([(shift(x), shift(y)) for x, y in edges] + list(pairwise(Q)))


def check_ranges(core, g):
    for t in range(1, 36):
        P = bridge(t)
        least = 3*len(P)//2+g-1
        for extra in (0, 1, 4):
            early(core, g, P, t, least-len(P)+extra)
        for p in range(t+1, 3*t+5):
            choices = list(lengths(p, t))
            if (p-t >= 2 and p <= 3*t-5) or (p-t == 1 and p >= 9):
                assert choices
            if p >= 2*g+11 or (g == 3 and t >= 5 and p >= t+2):
                assert choices or p >= least
            for n in choices:
                A = ordinary(core, 1, p-n) if p != n else core
                extreme(A, three_runs(n), t-p+n)


def short():
    missing = set()
    for r in OVERLAP:
        t, p0 = int(r[0]), int(r[3])
        assert p0 == 3*len(bridge(t))//2+2
        yes = [p for p in range(t+2, p0) if list(lengths(p, t))]
        no = [p for p in range(t+2, p0) if p not in yes]
        assert yes == list(map(int, r[4].split(",")))
        assert no == list(map(int, r[5].split(",")))
        missing.update((p+1, t+1) for p in no)
    for row in SHORT:
        h, j, A, B, a, b, g, *P = [int(x) if x != "-" else None for x in row]
        missing.remove((h, j))
        S = [a] if a is not None else []
        edges = tree(len(S), len(S), h, A, B, P[0], P[1:], S)
        assert P[j] == 0 and min(A, B) < g <= max(A, B)
        assert not S or (B, b) in edges
        assert abs(abs(2*g-1-2*A) - abs(2*g-1-2*B)) == 2
        check_insert(edges, A, g)
        for x in range(6):
            for y in range(6):
                if (x+y) % 2 and y % 2 or x == 0:
                    add(edges, g, A, B, y, x)
                else:
                    add(edges, g, A, B, x, y)
    assert not missing


if __name__ == "__main__":
    short()
    for a, b in [(1, 1), (5, 2), (2, 4)]:
        core = tree(a, b, 1, 0, 2, b+3, [1], range(b+4, a+b+4))
        check_ranges(core, 3)
    for g in (2, 5, 12):
        check_ranges(list(pairwise(walecki(2*g))), g)
    print("Three runs, cut extensions, overlap and seven direct cases checked")
