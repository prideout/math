# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check moves on a translated interval and the two period spacings.

Mark x in Q and y outside Q. Exhaust the underlying trees up to
relabelling x, y and the other sites in or out of Q. One W root
anywhere in Q suffices. Ignore lengths except that xy is a new edge.
Test the case in which x and y already belong to the same tree.
"""

import argparse
from heapq import heapify, heappop, heappush
from itertools import product

from check_widening import parts


def trees(n):
    for word in product(range(n), repeat=n - 2):
        degree = [1] * n
        for i in word:
            degree[i] += 1
        leaves = [i for i, d in enumerate(degree) if d == 1]
        heapify(leaves)
        edges = []
        for i in word:
            edges.append((heappop(leaves), i))
            degree[i] -= 1
            if degree[i] == 1:
                heappush(leaves, i)
        edges.append(tuple(leaves))
        yield tuple(edges)


def check_tree(n, tree, q):
    # Orient toward x and store the first and last edges from y.
    x, y = 0, n - 1
    parent = {x: None}
    queue = [x]
    for j in queue:
        for a, b in tree:
            if j in (a, b):
                i = a ^ b ^ j
                if i not in parent:
                    parent[i] = j
                    queue.append(i)
    if parent[y] == x:
        return 0  # xy would not be new
    path = [y]
    while path[-1] != x:
        path.append(parent[path[-1]])
    g, h = set(path[-2:]), set(path[:2])
    join = ((x, y),)
    old = tuple(e for e in tree if set(e) != h)
    after = parts(n, old + join)
    assert after[x] == (1 << n) - 1 and len(old) == n - 2

    def rooted(edges):
        block = set(parts(n, edges))
        assert len(block) == n - len(edges)
        return all(s & q for s in block)

    if rooted(old):
        return 1
    cut = tuple(e for e in tree if set(e) != g)
    if rooted(cut):
        assert rooted(cut + join)
        assert rooted(tuple(e for e in old if set(e) != g) + join)
        return 2

    # All cuts at marked children, oriented toward any
    # original root in Q, should leave y in the piece at x.
    for root in range(n):
        if not q >> root & 1:
            continue
        up = parent.copy()
        z = root
        while z != x:
            up[parent[z]] = z
            z = parent[z]
        cuts = tuple((i, j) for i, j in up.items()
                     if i != root and (q >> i) & 1)
        keep = tuple(e for e in tree
                     if e not in cuts and e[::-1] not in cuts)
        block = parts(n, keep)
        assert rooted(keep) and block[x] == block[y]
        assert (block[x] & q) == 1 << x
    return 3


def test_moves(n):
    counts = [0] * 4
    for tree in trees(n):
        for size in range(1, n):
            counts[check_tree(n, tree, (1 << size) - 1)] += 1
    assert sum(counts) == (n - 1) * n ** (n - 2)
    return counts[1:]


def test_borders(n):
    # The end blocks overlap if their common size exceeds n/2.
    count = 0
    for word in range(1, 1 << n, 2):  # quotient by complementation
        def period(d, length, start=0):
            return ((word ^ (word >> d)) >> start) % (1 << (length - d)) == 0

        periods = [d for d in range(1, n) if period(d, n)]
        if len(periods) < 2:
            continue
        for t in range(2, n):
            p = next(d for d in range(1, t + 1)
                     if period(d, t) and period(d, t, n - t))
            small = [d for d in periods if d <= n - t]
            assert all(y - x >= p for x, y in zip(small, small[1:]))
            large = [d for d in periods if d > n - t and n - d >= p]
            assert all((y - x) % p == 0 for x, y in zip(large, large[1:]))
            count += len(large) >= 2
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--trees", type=int, default=7)
    parser.add_argument("--words", type=int, default=16)
    args = parser.parse_args()
    total = [0, 0, 0]
    for n in range(3, args.trees + 1):
        total = [x + y for x, y in zip(total, test_moves(n))]
        print(n, "cumulative direct, two cuts, pending:", *total, flush=True)
    tests = sum(test_borders(n) for n in range(3, args.words + 1))
    print("end blocks with two shorter borders:", tests)
