# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the two signed tree identities in the graceful sliding workbook.

The sign comes from rooting the tree at 0, independently of both determinant
calculations. A box has two adjacent choices of each length less than N.
"""

import argparse
from collections import Counter
from itertools import product
from math import comb, factorial, prod


def tree_sign(p):
    """Sign of the permutation of parent lengths times the arc signs."""
    edges = [[] for _ in range(len(p) + 1)]
    for d, x in enumerate(p, 1):
        edges[x].append((x + d, d))
        edges[x + d].append((x, -d))
    order = [0]
    parent = [None] * len(edges)
    parent[0] = 0
    for x in order:
        for y, length in edges[x]:
            if parent[y] is None:
                parent[y] = length
                order.append(y)
    if len(order) < len(edges):
        return 0
    inversions = sum(
        abs(a) > abs(b)
        for i, a in enumerate(parent)
        for b in parent[i + 1 :]
    )
    return (-1) ** (inversions + sum(a < 0 for a in parent))


def positions(n):
    return product(*(range(j) for j in range(n, 0, -1)))


def excess(p):
    return max(
        max(p[j] - p[i], p[i] + i - p[j] - j)
        for j in range(len(p))
        for i in range(j + 1)
    )


def check_escape():
    start = (6, 9, 6, 5, 3, 3, 1, 2, 4, 3, 2, 0, 0)
    n = len(start)

    def put(t, i, v):
        return t[:i - 1] + (v,) + t[i:]

    component = [start]
    for t in component:
        assert excess(t) == 3 and tree_sign(t)
        for d in range(1, n):
            for v in range(n + 1 - d):
                u = put(t, d, v)
                if u not in component and excess(u) <= 3 and tree_sign(u):
                    component.append(u)
    assert set(component) == {start, put(start, 1, 7), put(start, 3, 7)}
    t = start
    for i, v, bound in ((1, 7, 3), (5, 7, 4), (12, 1, 4)):
        t = put(t, i, v)
        assert tree_sign(t) and excess(t) == bound
    assert all(t[:-1])
    print("Excess 3: three trees, escape to an extreme leaf at excess 4")


def components(signs, n):
    """Connect tree corners by slides staying inside the box."""
    left = set(signs)
    while left:
        path = [min(left)]
        left.remove(path[0])
        layers = [0] * n
        for mask in path:
            layers[mask.bit_count()] += signs[mask]
            for i in range(n - 1):
                other = mask ^ (1 << i)
                if other in left:
                    left.remove(other)
                    path.append(other)
        yield sorted(path), layers


def check(n, smaller):
    trees = {p: sign for p in positions(n) if (sign := tree_sign(p))}
    total = sum(
        sign * (-1) ** sum(p)
        * prod(comb(n - d, x) for d, x in enumerate(p, 1))
        for p, sign in trees.items()
    )
    assert total == factorial(n), (n, total)
    stats = Counter()
    first = None
    bits = list(product(range(2), repeat=n - 1))
    for s in positions(n - 1):
        signs = {}
        layers = [0] * n
        for mask, b in enumerate(bits):
            p = tuple(x + step for x, step in zip(s, reversed(b))) + (0,)
            if p in trees:
                value = trees[p] * (-1) ** mask.bit_count()
                signs[mask] = value
                layers[mask.bit_count()] += value
        assert layers == [smaller.get(s, 0)] * n, (n, s, layers)
        if not signs:
            continue
        stats["occupied"] += 1
        parts = list(components(signs, n))
        if not s or excess(s) == 0:
            assert len(parts) == 1
        if len(parts) > 1:
            stats["split"] += 1
        if any(len(set(values)) != 1 for _, values in parts):
            stats["unequal"] += 1
            if first is None:
                first = s, parts
    columns = ("occupied", "split", "unequal")
    print(n, len(trees), total, *(stats[k] for k in columns))
    return trees, first


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-length", type=int, default=8)
    args = parser.parse_args()
    check_escape()
    smaller = {(): 1}
    example = None
    print("N trees weighted occupied split unequal")
    for n in range(1, args.max_length + 1):
        smaller, first = check(n, smaller)
        if example is None and first is not None:
            example = n, *first
    if example:
        print("First unequal box (N, starts, masks and layer sums)")
        print(example)


if __name__ == "__main__":
    main()
