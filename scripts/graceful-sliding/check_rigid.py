# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Directly verify the C55 examples, using the original labels.

For each tree try every interior move. Check sealing before and after
each such move by the actual replacements at N - 1. Finally follow a
four-slide path that makes 0 a leaf.
"""

import argparse

from check_small import is_forest
from check_unit_leaf import component, edges, graph


small = {
    17: (6, 9, 2, 10, 8, 4, 5, 0, 0, 0, 6, 3, 2, 3, 0, 0),
    18: (8, 12, 10, 7, 2, 0, 3, 4, 7, 8, 5, 0, 5, 3, 0, 0, 0),
    19: (8, 2, 10, 3, 0, 0, 0, 4, 2, 0, 8, 5, 2, 0, 0, 0, 2, 0),
    20: (12, 8, 2, 10, 6, 14, 2, 0, 3, 2, 7, 6, 4, 2, 0, 0, 0, 0, 0),
    21: (8, 0, 14, 2, 10, 5, 0, 5, 3, 0, 0, 0, 8, 0, 4, 0, 4, 0, 0, 0),
}

# The three reflected positions before the last move.
paths = {
    17: ((2, 11), (5, 6), (12, 1)),
    18: ((6, 6), (12, 6), (11, 1)),
    19: ((2, 10), (15, 4), (8, 1)),
    20: ((1, 13), (2, 11), (12, 1)),
    21: ((2, 2), (15, 2), (3, 1)),
}


def example(m):
    head = (6, m - 9, 2, m - 10, m - 9, 4, m - 10)
    tail = (2, 6, 3, 2, 3, 0, 0)
    starts = small.get(m, head + (0,) * (m - 15) + tail)
    sequence = paths.get(m, ((m - 10, 7), (m - 5, 2), (m - 4, 1)))
    n = m + 1
    tree = tuple(n - d - x for d, x in enumerate(starts, 1)) + (0, 0)
    path = [(d, n - d - x) for d, x in sequence] + [(m, 1)]
    return tree, path


def valid(t):
    return (all(0 <= x < y <= len(t) for x, y in edges(t))
            and is_forest(len(t) + 1, edges(t)))


def change(t, d, p):
    return t[:d - 1] + (p,) + t[d:]


def sealed(t):
    m = len(t) - 1
    assert all(x and y != m for x, y in edges(t)[:m - 1])
    return not any(valid(change(t, d, m - d)) for d in range(1, m))


def potential(t):
    n = len(t)
    return max(set(range(n + 1)) - component(graph(t), n)), sum(t)


def verify(t, path):
    assert valid(t) and t[-2:] == (0, 0) and sealed(t)
    n = len(t)
    initial = potential(t)
    count = 0
    for d in range(1, n - 1):
        for p in range(1, n + 1 - d):
            if p == t[d - 1] or p + d == n - 1:
                continue
            u = change(t, d, p)
            if valid(u):
                assert potential(u) < initial and sealed(u)
                count += 1
    for i, (d, p) in enumerate(path):
        if i < 3:
            assert sealed(t) == (i < 2)
        assert p and p != t[d - 1]
        t = change(t, d, p)
        assert valid(t)
    assert min(t[:-1]) > 0
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=50)
    limit = parser.parse_args().max_vertices
    if limit < 19:
        parser.error("the examples start at 19 vertices")
    total = 0
    for m in range(17, limit - 1):
        total += verify(*example(m))
    print(f"vertices=19..{limit} examples={limit - 18} moves={total}")
