# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the signed cube identity with a fixed forest.

Contract the fixed edges. Use one orientation per nonloop join of
each length. Merge all completions of a long tuple and merge tuples
connected by a slide with the short choices fixed. Give each class
a separate basis vector, so the test covers any weights on classes.
"""

import argparse
from collections import Counter
from itertools import combinations, product
from math import prod

from check_arms import Components


def example(n, r, free, shifts):
    """Use spokes except at the indicated nonzero positions."""
    forest = Components(n)
    for d in range(r + 1, n + 1):
        if d not in free:
            p = shifts.get(d, 0)
            assert 0 <= p <= n - d and forest.link(p, p + d)
    roots = [forest.root(x) for x in range(n + 1)]
    ids = {v: i for i, v in enumerate(dict.fromkeys(roots))}
    assert len(ids) == 1 + r + len(free)
    return tuple(ids[x] for x in roots)


def positions(word, d):
    pairs = zip(word, word[d:])
    return sorted({(min(i, j), max(i, j)) for i, j in pairs if i != j})


def det(edges):
    """Incidence determinant with row 0 deleted, entries -1,+1."""
    n = len(edges)
    graph = [[] for _ in range(n + 1)]
    for j, (x, y) in enumerate(edges):
        graph[x].append((y, j, 1))
        graph[y].append((x, j, -1))
    seen, queue = {0}, [0]
    order = [0] * n
    sign = 1
    for x in queue:
        for y, j, s in graph[x]:
            if y in seen:
                continue
            seen.add(y)
            queue.append(y)
            sign *= s
            order[j] = y
    if len(seen) != n + 1:
        return 0
    inversions = sum(i > j for i, j in combinations(order, 2))
    return sign * (-1) ** inversions


def marks(word, r, lists):
    short = [positions(word, d) for d in range(1, r + 1)]
    long = list(product(*lists))
    forest = Components(len(long) - 1)
    covered = set()
    for completion in product(*short):
        base = {}
        for j, row in enumerate(long):
            if not det(row + completion):
                continue
            covered.add(j)
            for i in range(len(row)):
                key = i, row[:i] + row[i + 1:]
                forest.link(j, base.setdefault(key, j))
    return {long[j]: forest.root(j) for j in covered}


def paths(n, edges):
    """Express every edge as a signed path in a spanning forest."""
    forest = Components(n - 1)
    graph = [[] for _ in range(n)]
    for x, y in edges:
        if forest.link(x, y):
            graph[x].append((y, (x, y), 1))
            graph[y].append((x, (x, y), -1))
    answer = {}
    for start, end in edges:
        trace = {start: ()}
        queue = [start]
        for x in queue:
            for y, edge, sign in graph[x]:
                if y not in trace:
                    queue.append(y)
                    trace[y] = trace[x] + ((edge, sign),)
        answer[start, end] = trace[end]
    return answer


def test(n, r, free, shifts):
    word = example(n, r, free, shifts)
    lists = [positions(word, d) for d in free]
    mark = marks(word, r, lists)
    colors = len(set(mark.values()))
    assert colors >= 2
    spans = [paths(max(word) + 1, edges) for edges in lists]
    stats = Counter()
    for dup in combinations(range(len(free)), r):
        slots = tuple(range(len(free))) + dup
        cache = {}

        def value(row):
            if row in cache:
                return cache[row]
            out = Counter()
            sign = det(row)
            if sign:
                for switches in range(1 << r):
                    corner = list(row[:len(free)])
                    for i, j in enumerate(dup):
                        if switches >> i & 1:
                            corner[j] = row[len(free) + i]
                    color = mark[tuple(corner)]
                    out[color] += sign * (-1) ** switches.bit_count()
            cache[row] = out
            return out

        for row in product(*(lists[i] for i in slots)):
            if any(row[j] >= row[len(free) + i] for i, j in enumerate(dup)):
                continue
            stats["arrays"] += 1
            v = value(row)
            odd = any(t % 2 for t in v.values())
            stats["odd"] += odd
            factors = [spans[j][e] for j, e in zip(slots, row)]
            if all(len(path) == 1 for path in factors):
                stats["restricted odd"] += odd
                continue
            stats["expanded"] += 1
            total = Counter()
            nonzero = 0
            for choices in product(*factors):
                new, signs = zip(*choices)
                t = prod(signs)
                nonzero += any(value(new).values())
                for k, c in value(new).items():
                    total[k] += t * c
            assert total == v
            stats["zero sum"] += nonzero > 0 and not any(v.values())
    assert stats["odd"] and stats["restricted odd"]
    print(f"N={n} r={r} classes={colors}", dict(stats), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-r", type=int, default=3)
    limit = parser.parse_args().max_r
    if limit >= 1:
        test(6, 1, (2,), {4: 2})
    if limit >= 2:
        for free in ((4, 6), (3, 4, 6), (4, 5, 6)):
            test(30, 2, free, {8: 6, 18: 2, 24: 1})
    if limit >= 3:
        test(70, 3, (5, 8, 10), {15: 1, 36: 2, 44: 3, 52: 8})
