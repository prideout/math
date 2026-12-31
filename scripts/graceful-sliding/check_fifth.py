# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the end positions in the fifth staircase step.

All pairs point from child to parent, with 0 standing for the root.
A set B or D below is represented by residues modulo 5.
"""

from collections import Counter
from itertools import combinations, product

from check_internal import positions


def forests(options, forbidden, y):
    """Try all partial rooted forests, enforcing the known cuts."""
    order = sorted(options, key=lambda d: len(options[d]))
    parent = {y: 0}
    chosen = {}

    def valid():
        # Follow only the part of each path known so far.
        for start in parent:
            x = start
            while x in parent and x != y:
                d = chosen[x]
                if start in forbidden[d]:
                    return False
                x = parent[x]
        return True

    def visit(i):
        if i == len(order):
            if valid():
                yield {d: (x, parent[x]) for x, d in chosen.items()}
            return
        d = order[i]
        for x, z in options[d]:
            if x in parent:
                continue
            v = z
            while v in parent:
                v = parent[v]
            if v == x:
                continue
            parent[x] = z
            chosen[x] = d
            yield from visit(i + 1)
            del parent[x], chosen[x]

    yield from visit(0)


def patterns(m, edges, b, y, detached):
    def part(x):
        if x and x % 5 in b:
            return 1
        return 2 if x and x % 5 in detached else 0

    possible = {}
    forbidden = {}
    for d in [1, 2, 3, 4, m - 3, m - 2, m - 1, m]:
        arcs = [(v, u) for u, v in edges[d - 1]]
        arcs.extend((u, v) for u, v in edges[d - 1] if u)
        bad = {x for x, z in arcs if (part(x) == 1) != (part(z) == 1)}
        choices = [(x, z) for x, z in arcs
                   if x != y and x not in bad and part(x) == part(z)]
        # Ignore a short length entirely if it could have a child
        # with both partners in the free interval.
        if d < 5 and any(d < x <= m - d for x, _ in choices):
            continue
        assert all(x <= 8 or x > m - 8 for pair in choices for x in pair)
        possible[d] = choices
        forbidden[d] = bad

    # If a slide can enlarge B, one length could have the detached
    # pair of classes as its subtree. Ignore that edge completely.
    skip = [None]
    if detached:
        skip.extend(d for d in possible if d != m)
    for t in skip:
        options = {d: arcs for d, arcs in possible.items() if d != t}
        yield from forests(options, forbidden, y)


def check(m):
    counts = Counter()
    for left, right in product(range(1, 5), repeat=2):
        edges = list(positions(m, left, right, 5))
        for size in (2, 3):
            for b in combinations(range(5), size):
                roots = [v for u, v in edges[4] if not u and v % 5 in b]
                if len(roots) != 1 or roots[0] > 5:
                    continue
                y, = roots
                if size == 2:
                    for pair in combinations(set(range(5)) - set(b), 2):
                        for found in patterns(m, edges, b, y, pair):
                            raise AssertionError((m, left, right, b, pair, found))
                for f in patterns(m, edges, b, y, ()):
                    counts[b, left, right] += 1
                    if b == (0, 1):
                        j = m - m % 5 + 2
                        assert f[3] == (j, j - 3)
                        assert f[j] == (j - 3, 0)
                    elif b == (1, 2, 4):
                        assert set(f[m - 1]) == {1, m}
                        assert f[1] in ((1, 2), (m, m - 1))
                        assert f[4] in ((2, 6), (m - 1, m - 5))
                    else:
                        raise AssertionError((m, left, right, b, f))
    expected = {
        2: {((0, 1), 4, 1): 8, ((0, 1), 4, 2): 26, ((1, 2, 4), 3, 1): 2},
        3: {((0, 1), 4, 1): 10},
    }.get(m % 5, {})
    assert counts == expected, (m, counts)
    print(f"m={m}, surviving partial forests={sum(counts.values())}")


if __name__ == "__main__":
    # The last five sizes cover all m >= 20 by periodicity.
    for m in range(10, 25):
        check(m)
