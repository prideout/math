# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Test both conclusions of the unit sweep in the sliding workbook."""

import argparse
from collections import Counter

from check_middle import pieces
from check_unit_leaf import first_split, graph, perform, trees


def parents(tree):
    adj = graph(tree, 0)
    p = {0: 0}
    todo = [0]
    for x in todo:
        for y in adj[x]:
            if y not in p:
                p[y] = x
                todo.append(y)
    assert len(p) == len(tree) + 1
    return p


def subtree(tree, outside):
    p = parents(tree)
    keep = {0}
    for i in outside:
        while i not in keep:
            keep.add(i)
            i = p[i]
    return keep


def sweep(tree, core, start, step, stats):
    """Trace one direction from a specified end of B."""
    n = len(tree)
    path = []

    def move(u, v):
        nonlocal tree
        for tree in perform(tree, [(u, v)]):
            path.append(tree)

    side = pieces(tree)[1]
    move(start, start - 1 if start == min(side) else start + 1)
    parent = parents(tree)
    token = {i: abs(i - j) for i, j in parent.items() if i not in core}
    assert token[start] == 1

    def target(i, h, s):
        j = i + s * h
        if 0 <= j <= n:
            return j
        j = i - s * h
        assert j in core
        return j

    # Process target parents before children.
    for i in sorted(token, key=lambda u: -abs(start - u)):
        if i != start:
            move(i, target(i, token[i], 1 if i > start else -1))

    x = start
    seen = set()
    while True:
        seen.add(x)
        y = x + step
        move(x, y)
        adj, b = pieces(tree)
        assert b == {x}
        if y in core:
            d, u = first_split(adj, y, x - step)
            assert u & core and core - u
            if d <= max(x, n - x):
                z = x - d if x >= d else x + d
                if z not in u:
                    move(x, x - step)
                move(x, z)
                stats["split"] += 1
                return None, seen, len(path), pieces(tree)[1]
            stats["core"] += 1
        else:
            d = token[y]
            if d <= max(x, n - x):
                move(x, target(x, d, -step))
                stats["swap"] += 1
                x = y
                continue
            stats["outside"] += 1
        assert d == max(y, n - y) == max(x, n - x) + 1
        assert 2 * y * step > n * step
        return y, seen, len(path), None


def check(tree, lo, hi, stats):
    n = len(tree)
    b = pieces(tree)[1]
    outside = set(range(n + 1)) - set(range(lo, hi + 1))
    if b & outside:
        stats["already"] += 1
        return 0
    core = subtree(tree, outside)
    size = hi - lo + 1
    longest = 0
    leaves = set()
    for step in (-1, 1):
        start = min(b) if step < 0 else max(b)
        wall, reached, length, new = sweep(tree, core, start, step, stats)
        longest = max(longest, length)
        assert longest <= 3 * size + 1
        leaves.update(reached)
        if wall is None:
            assert new & outside
            stats["escaped"] += 1
            return longest
        if step < 0:
            a = wall
        else:
            c = wall
    # If needed, cover the gap between the starting labels.
    if len(b) > 1:
        for step in (-1, 1):
            start = max(b) if step < 0 else min(b)
            wall, reached, length, new = sweep(
                tree, core, start, step, stats
            )
            longest = max(longest, length)
            assert longest <= 3 * size + 1
            leaves.update(reached)
            if wall is None:
                assert new & outside
                stats["escaped"] += 1
                return longest
    assert lo - 1 <= a < min(b) <= max(b) < c <= hi + 1
    assert 2 * a < n < 2 * c and a + c != n
    assert tree[n - a - 1] == a and tree[c - 1] == 0
    block = set(range(a + 1, c))
    assert not block & core and block <= leaves
    stats["spokes"] += 1
    return longest


def run(n, intervals):
    stats = Counter()
    g = n // 3 + 1
    cases = [(g, n - g)]
    if intervals:
        cases = [(a, b) for a in range(2, n - 1) for b in range(a, n - 1)
                 if b - a < min(a, n - b)]
    longest = count = 0
    for tree in trees(n + 1):
        count += 1
        for lo, hi in cases:
            longest = max(longest, check(tree, lo, hi, stats))
    print(f"N={n} trees={count} longest={longest}", dict(stats), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=10)
    parser.add_argument("--intervals", action="store_true")
    args = parser.parse_args()
    for k in range(4, args.max_n + 1):
        run(k, args.intervals)
