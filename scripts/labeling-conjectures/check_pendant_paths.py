#!/usr/bin/env -S uv run --no-project
"""Construct the alternating lists and check workbook/graceful-gap-paths.md."""

from itertools import pairwise

from check_gap_paths import starting_at, walecki
from check_gaps import check_insert, insert, working_gaps


def alternating(p, d):
    """Start high at rank d. Reflect a graceful path starting low."""
    a = (p + 1) // 2
    assert 0 <= d < a and p >= 2 and p != 4*d + 1
    path = starting_at(p, a - 1 - d)
    ranks = [a - 1 - x if i % 2 == 0 else x - a for i, x in enumerate(path)]
    assert ranks[0] == d and ranks[-1] == a - 1 - d
    return ranks


def short_odd(p, d):
    e = p // 2 - d
    assert p % 2 and 0 <= e < d
    outer = alternating(2*d, d - 1 - e)
    return ([x + e + 1 - i % 2 for i, x in enumerate(outer)]
            + [i // 2 for i in range(2*e + 1)])


def punctured(d):
    """Missing high rank 2d-1 in the even case p = 6d+2."""
    def blocks(start, stop):
        return [x for j in range(start, stop - 1, -2)
                for x in (j, j - 2, j - 3, j - 1)]

    if d % 2 == 0:
        return blocks(d, 4) + [2, 0, 0, 1] + blocks(2*d, d + 2)
    return ([d, d + 2, d + 1, d]
            + [x for i in range(d - 1, -1, -1) for x in (i, i)]
            + blocks(2*d, d + 5) + [d + 3, d + 1])


def long_even(d):
    r = punctured(d)
    assert sorted(r[::2]) == [*range(2*d - 1), 2*d]
    assert sorted(r[1::2]) == list(range(2*d))
    assert sorted(x + y for x, y in pairwise(r)) == list(range(4*d - 1))
    r.extend(x for i in range(3*d, 2*d, -1) for x in (i, i))
    return r + [2*d - 1, 2*d]


def build(core, d, path, leaves=()):
    """Use the core labeling with attachment label d and the indicated ranks."""
    p, m = len(path), len(core)
    assert path[0] == d
    b = p // 2 + (len(leaves) if p % 2 else 0)

    def place(i, x):
        return b - 1 - x if i % 2 else b + m + 1 + x

    labels = [place(i, x) for i, x in enumerate(path)]
    edges = [(x + b, y + b) for x, y in core]
    edges.extend(pairwise([b + d] + labels))
    edges.extend((labels[-1], place(p, x)) for x in leaves)
    check_tree(edges)
    return edges, labels[-1]


def check_tree(edges):
    n = len(edges)
    assert {x for e in edges for x in e} == set(range(n + 1))
    assert sorted(abs(x - y) for x, y in edges) == list(range(1, n + 1))


def ordinary(core, d, p):
    edges, tip = build(core, d, alternating(p, d))
    if tip != d:
        n = len(edges)
        assert tip == n - d
        edges = [(n - x, n - y) for x, y in edges]
    return edges


def with_gap(core, d, p):
    if p < 4*d + 1:
        path = short_odd(p, d)
    elif p == 6*d + 2:
        path = long_even(d)
    else:
        core = ordinary(core, d, p - 2*d - 1)
        path = short_odd(2*d + 1, d)
    edges, y = build(core, d, path)
    n = len(edges)
    assert y in (d, n - d)
    g = n + 1 - d if y == d else d
    assert check_insert(edges, y, g) == n + 1 - 2*d


def together(core, d, p, t):
    if p == 4*d + 1:
        ranks = [d + (i + 1) // 2 for i in range(2*d + 1)]
        u = 2*d - 1 - ranks[d - 1]
        ranks[d:d] = alternating(2*d, u)
        build(core, d, ranks, [d, *range(2*d + 1, 2*d + t)])
    elif (p, d) == (8, 1):
        build(core, d, [1, 2, 2, 0, 0, 1, 4, 3], [3, *range(5, t + 4)])
    else:
        if p > 2:
            core = ordinary(core, d, p - 2)
        build(core, d, [d, 0], [x for x in range(t + 1) if x != d])


def simultaneous(core, d):
    n = len(core) + 2*d + 1
    w = walecki(n + 1)[:2*d + 1]
    edges = [(x + d + 1, y + d + 1) for x, y in core]
    edges.extend(pairwise([len(core) + 1] + w))
    check_tree(edges)
    for j in range(d, -1, -1):
        g = len(edges) + 1 - j
        check_insert(edges, j, g)
        edges = insert(edges, j, g, j + 2)
        check_tree(edges)


def cuts():
    for m in (4, 5):
        core = list(pairwise(walecki(m + 1)))
        edges, y = build(core, 1, alternating(4, 1))
        valid = [g for x, g, _ in working_gaps(edges) if x == y]
        assert valid == ([4] if m == 5 else [])
    core = list(pairwise(walecki(8)))
    edges, y = build(core, 2, alternating(7, 2))
    assert check_insert(edges, y, 9) == 4


if __name__ == "__main__":
    for d in range(1, 13):
        for m in (2*d, 7*d + 3):
            core = list(pairwise(walecki(m + 1)))
            simultaneous(core, d)
            for p in range(2*d + 1, 6*d + 6):
                if p == 4*d + 1 or (p, d) == (8, 1):
                    for t in (1, 2, m + 2):
                        together(core, d, p, t)
                elif p % 2 or p >= 4*d + 2:
                    with_gap(core, d, p)
            for p in (2, 2*d + 4):
                for t in (d, m + 2):
                    together(core, d, p, t)
    print("Tip gaps, simultaneous insertions and direct extensions checked")
    cuts()
    print("Interior cuts checked")
