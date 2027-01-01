#!/usr/bin/env -S uv run --no-project
"""Check the counterexample to Kotzig's graceful sliding conjecture.

The input is a permutation of parent lengths. We check all possible slides
without enumerating the trees in the component.
"""

from functools import cache
from math import prod

# Entry v gives the length of the edge from v to its parent, with root 0.
LENGTH = (
      0,  51,   3,   4,  48,  44,  46,  45,  10,  13,
     12,  39,  31,  23,  38,  26,  22,  35,  29,  24,
     14,  20,  30,  11,  28,   1,   8,  27,   6,   7,
     16,  25,  15,  33,  34,  21,  32,  19,  37,  17,
     18,  40,  42,  36,  43,   9,  41,  47,   5,  49,
     50,   2,  52,
)


def choices(lengths, unit):
    """Return the lists of lower endpoints, indexed by edge length."""
    n = len(lengths) - 1
    assert sorted(lengths) == list(range(n + 1)) and lengths[0] == 0
    positions = [()] * (n + 1)
    for v, d in enumerate(lengths[1:], 1):
        positions[d] = tuple(i for i in (v - d, v) if 0 <= i <= n - d)
        assert positions[d]
    assert unit in positions[1]
    positions[1] = (unit,)
    return positions


def paths(lengths, positions):
    """Possible and compulsory lengths on the path to 0, as sets of bits."""
    n = len(lengths) - 1

    @cache
    def visit(v):
        if v == 0:
            return 0, 0
        d = lengths[v]
        possible, compulsory = 0, (1 << (n + 1)) - 1
        for i in positions[d]:
            assert v in (i, i + d)
            parent = 2 * i + d - v
            # A directed cycle would cause infinite recursion here.
            may, must = visit(parent)
            possible |= may
            compulsory &= must
        return possible | (1 << d), compulsory | (1 << d)

    return list(map(visit, range(n + 1)))


def check(lengths):
    n = len(lengths) - 1
    a = lengths.index(1)
    b = a + 1
    swapped = list(lengths)
    swapped[a], swapped[b] = swapped[b], swapped[a]
    rows = []
    for tokens in (lengths, swapped):
        hole = tokens.index(1)
        for unit in (hole - 1, hole):
            row = choices(tokens, unit)
            rows.append((row, paths(tokens, row)))

    # Each row is a Cartesian product, hence connected. The products
    # are disjoint and miss the star. Count them and find all exits.
    neighbors = [set() for _ in rows]
    size = 0
    for r, (row, masks) in enumerate(rows):
        assert 0 not in row[1]
        size += prod(map(len, row[1:]))
        for s, (other, _) in enumerate(rows[:r]):
            diff = [d for d in range(1, n + 1) if row[d] != other[d]]
            assert any(set(row[d]).isdisjoint(other[d]) for d in diff)
            if len(diff) == 1:
                neighbors[r].add(s)
                neighbors[s].add(r)

        for d in range(1, n + 1):
            allowed = set(row[d])
            for other, _ in rows:
                if all(row[k] == other[k] for k in range(1, n + 1) if k != d):
                    allowed.update(other[d])
            for i in range(n - d + 1):
                x, y = masks[i], masks[i + d]
                # A slide requires the path of exactly one endpoint to use d.
                crosses = (x[0] & ~y[1]) | (y[0] & ~x[1])
                if crosses & (1 << d):
                    assert i in allowed, (r, d, i)

    reached = {0}
    for _ in rows:
        reached = reached.union(*(neighbors[i] for i in reached))
    assert len(reached) == len(rows)
    return size


def main():
    labels = (16, 19, 31, 32)
    rows = ((22, 24, 25, 15), (25, 22, 24, 15), (22, 15, 24, 25))
    for row in rows:
        t = list(LENGTH)
        for v, d in zip(labels, row):
            t[v] = d
        assert check(t) == 1024
        # Each component fixes this edge and hence differs from all
        # the reflections, in which the edge of length 2 is {1, 3}.
        assert t[51] == 2
    assert len(set(rows)) == 3
    print("N = 52, six components of 1,024 trees and a separate star component")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the certificate checks")
    main()
