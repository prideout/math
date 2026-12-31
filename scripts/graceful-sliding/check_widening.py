# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the simultaneous deletion argument on contracted forests.

Each vertex bears a single label. The two intervals are in increasing
order, and a designated subset meets P. Use all forests, including ones
with repeated edge lengths. Recompute all ranks from partitions.
"""

import argparse
from itertools import combinations
from math import gcd

from check_arms import Components


def parts(n, edges):
    c = Components(n - 1)
    for x, y in edges:
        c.link(x, y)
    masks = [0] * n
    for i in range(n):
        masks[c.root(i)] |= 1 << i
    return tuple(masks[c.root(i)] for i in range(n))


def forests(n):
    """Enumerate without repetition, by increasing edge index."""
    pairs = list(combinations(range(n), 2))

    def extend(first, edges, blocks):
        yield edges
        for i in range(first, len(pairs)):
            x, y = pairs[i]
            if blocks[x] == blocks[y]:
                continue
            joined = tuple(blocks[x] if j == blocks[y] else j
                           for j in blocks)
            yield from extend(i + 1, edges + ((x, y),), joined)

    yield from extend(0, (), tuple(range(n)))


def test(n, edges, steps, roots):
    block = parts(n, edges)
    groups = set(block)
    fixed = parts(n, edges + roots)
    rank = {}
    extra = {}
    hits = {}
    for d, pairs in steps.items():
        after = parts(n, edges + pairs)
        rank[d] = len(groups) - len(set(after))
        extra[d] = len(set(fixed)) - len(set(parts(n, edges + roots + pairs)))
        assert 0 <= extra[d] <= rank[d]
        hits[d] = {block[x] for x in range(n) if block[x] != after[x]}

    cuts = {}
    saved = 0
    for i, (x, y) in enumerate(edges):
        cut = edges[:i] + edges[i + 1:]
        side = parts(n, cut)
        rooted = parts(n, cut + roots)
        cost = 1 + (rooted[x] != rooted[y])
        for d, pairs in steps.items():
            after = parts(n, cut + pairs)
            change = len(groups) + 1 - len(set(after)) - rank[d]
            assert change == (after[x] == after[y])
            end = parts(n, cut + roots + pairs)
            gain = len(set(rooted)) - len(set(end)) - extra[d]
            assert gain == (rooted[x] != rooted[y] and end[x] == end[y])
            assert change + gain <= cost
            if change:
                assert change + gain == cost
                saved += 1
                continue
            for u in (x, y):
                word = after[u]
                assert all((word >> a ^ word >> b) & 1 == 0 for a, b in pairs)
                other = {g for g in groups if g != block[u] and word & g}
                assert other <= hits[d] and len(other) <= rank[d]
                assert word == side[u] + sum(other)
            cuts[i, d] = after

    # Check the gcd reduction at every rank threshold. At a possible
    # obstruction also check the two-period representation for each
    # site of degree one or two.
    failures = 0
    for limit in set(rank.values()):
        small = [d for d in steps if rank[d] <= limit]
        g = 0
        seen = set()
        for d in small:
            if gcd(d, g) != g:
                g = gcd(d, g)
                seen |= hits[d]
        assert seen == set().union(*(hits[d] for d in small))
        witness = {}
        for i in range(len(edges)):
            for d in small:
                if (i, d) in cuts:
                    witness[i] = d
                    break
        if len(witness) != len(edges) or not edges:
            continue
        failures += 1
        for x in range(n):
            adj = [i for i, edge in enumerate(edges) if x in edge]
            if len(adj) not in (1, 2):
                continue
            total = 0
            for j, i in enumerate(adj):
                edge = edges[i]
                u = x if not j else sum(edge) - x
                total ^= cuts[i, witness[i]][u]
            leftovers = total ^ (1 << x)
            assert not leftovers & block[x]
            others = {g for g in groups if g & leftovers}
            assert others <= seen and len(others) <= 2 * limit
            assert sum(others) == leftovers
    return len(edges) * len(steps), saved, failures


def check(n):
    # Each window has room for the sum of any two distinct steps.
    k = n // 2
    steps = {d: tuple((x, x + d) for x in range(n - d)
                      if (x < k) == (x + d < k))
             for d in range(1, (k + 1) // 2 + 1)}
    roots = tuple((0, x) for x in range(2, n, 2))
    runs = tests = saved = failures = 0
    for forest in forests(n):
        a, b, c = test(n, forest, steps, roots)
        runs += 1
        tests += a
        saved += b
        failures += c
    print(f"{n} vertices, {runs} forests, {tests} rank tests, "
          f"{saved} rank increases, {failures} blocked thresholds", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-vertices", type=int, default=7)
    for n in range(4, parser.parse_args().max_vertices + 1):
        check(n)
