#!/usr/bin/env -S uv run --no-project
"""Check the tables and proofs in workbook/graceful-caterpillars.md."""

from itertools import pairwise
from pathlib import Path

from check_gap_paths import check_extension
from check_gaps import check_insert

BOOK = Path(__file__).resolve().parents[2] / "workbook" / "graceful-caterpillars.md"


def rows(block):
    lines = block.split("```", 1)[0].splitlines()[1:]
    return [line.split() for line in lines]


_, short, long = BOOK.read_text().split("```text\n")
SHORT = {int(j): row for j, *row in rows(short)}
LONG = {(int(w), int(k)): list(map(int, path)) for w, k, *path in rows(long)}


def symmetric(pool, total, count):
    pairs = [(x, total - x) for x in pool if x < total - x and total - x in pool]
    out = {v for pair in sorted(pairs)[:count // 2] for v in pair}
    if count % 2:
        assert total % 2 == 0 and total // 2 in pool
        out.add(total // 2)
    assert len(out) == count
    return out


def assigning(a, b, j):
    m = a + b + j + 3
    if j == 2 and not (a % 2 or b % 2):
        a, b = max(a, b), min(a, b)
        n = m - 3
        A, B, c = n, n // 2, 0
        pool = set(range(1, n)) - {B}
        right = symmetric(pool, A + B, b)
        edges = [(A, c), (B, c)] + [(B if x in right else A, x) for x in pool]
        for i in (n + 1, n + 2):
            edges = [(i - x, i - y) for x, y in edges] + [(0, i)]
        return edges + [(0, m)], m
    if j == 2:
        if b % 2 == 0:
            a, b = b, a
        p, A, B, S = [0, m, 1], m - 1, m - 2, (b + 3) // 2
        pool = set(range(2, m - 2)) - {S}
        left = {x for x in pool if S <= B - x <= m - 3 - S}
    elif j == 4 and a % 2 and b % 2:
        p, A, B, S = [0, m, 1, m - 1, 4], 3, m - 2, m - 3
        pool = set(range(5, m - 3))
        left = pool - symmetric(pool, A + B, b - 1)
        pool.add(2)
    elif j == 5 and a == b == 1:
        p, A, B, S = [0, 10, 2, 8, 1, 6], 3, 4, 9
        pool, left = {5, 7}, {7}
    else:
        def value(x):
            if x == "m":
                return m
            return m - int(x[1:]) if x.startswith("M") else int(x)

        row = SHORT[j]
        labels = row[j + 4:]
        *p, A, B, S = map(value, row[:j + 4])
        lo, hi = map(value, labels[-1][1:-1].split(","))
        pool = set(range(lo, hi + 1))
        if len(labels) > 1:
            pool.add(int(labels[0][1:-1]))
        if j <= 1:
            if (a + b) % 2 and a % 2:
                a, b = b, a
            left = symmetric(pool, A + B, a)
        else:
            if (a + b) % 2 and b % 2:
                a, b = b, a
            left = pool - symmetric(pool, A + B, b)

    assert len(p) == j + 1 and p[0] == 0 and len(left) == a and len(pool) == a + b
    edges = list(pairwise(p)) + [(p[-1], A), (p[-1], B)]
    edges += [(A if x in left else B, x) for x in pool]
    return edges + [(0, S)], S


def lengthen(edges, w, k):
    n = len(edges) + 2*k
    assert edges[-1] == (0, n - 2*k - w)
    path = [x if i % 2 == 0 else n - x for i, x in enumerate(LONG[w, k])]
    assert path[0] == 0 and path[-1] == k
    return ([(x + k, y + k) for x, y in edges[:-1]]
            + list(pairwise(path)) + [(0, n - w)])


def penultimate(a, b, j):
    if j == 2 or j in SHORT:
        edges, S = assigning(a, b, j)
        assert edges[-1] == (0, S)
    elif j == 11:
        edges = lengthen(penultimate(a, b, 1), 2, 5)
    else:
        rest = j - (3 if j % 2 else 0)
        k = {6: 3, 10: 5, 14: 7}.get(rest, 3)
        edges = lengthen(penultimate(a, b, j - 2*k), 1, k)

    m = a + b + j + 3
    assert len(edges) == m
    assert {x for e in edges for x in e} == set(range(m + 1))
    assert sorted(abs(x - y) for x, y in edges) == list(range(1, m + 1))
    assert edges[-1][0] == 0 and sum(0 in e for e in edges) == (3 if j == 0 else 2)
    return edges


if __name__ == "__main__":
    for a, b in [(1, 1), (2, 1), (1, 2), (3, 3), (4, 2), (9, 3), (6, 17)]:
        for j in range(30):
            edges = penultimate(a, b, j)
            check_insert(edges, 0, len(edges) + 1)
        for j in (1, 2, 5, 6, 11, 14):
            for p in (0, 1, 4, 7):
                check_extension(penultimate(a, b, j), p)
    print("Penultimate zero, all short rows and all lengthening rules checked")
    print("Path extensions with simultaneous leaves checked")
