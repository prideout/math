# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Exhaust the step restoring branch cuts after one final join.

Contract each piece, with the pieces meeting W numbered 0 through
roots-1. Piece 0 contains the blocked end of W. All other pieces
come from cutting one parent edge each. No length restrictions are
used here. Test all possible joins meeting an extra piece, also
when the pieces come from nested branches.
"""

import argparse
from itertools import combinations, product

from check_arms import Components


def partition(n, edges):
    forest = Components(n - 1)
    for x, y in edges:
        if not forest.link(x, y):
            return None
    return tuple(forest.root(i) for i in range(n))


def test(k, n):
    count = across = restored = within = 0
    for parents in product(range(n), repeat=n - k):
        edges = tuple(zip(range(k, n), parents))
        before = partition(n, edges)
        if before is None:
            continue
        assert set(before) == set(range(k))
        count += 1

        # Compute root paths as masks of the cuts they use.
        paths = []
        for x in range(n):
            mask = 0
            while x >= k:
                mask |= 1 << (x - k)
                x = parents[x - k]
            paths.append(mask)

        for x, y in combinations(range(n), 2):
            if y < k:
                continue
            join = ((x, y),)
            if (before[x] == 0) != (before[y] == 0):
                # Joining across U should let us discard the blocked end.
                after = partition(n, edges + join)
                assert after is not None and set(after) == set(after[1:k])
                across += 1
                continue

            # In the tree with all roots identified, each edge on
            # this path, and only such an edge, should work.
            path = paths[x] ^ paths[y]
            assert path
            for i in range(n - k):
                after = partition(n, edges[:i] + edges[i + 1:] + join)
                rooted = after is not None and set(after) == set(after[:k])
                assert rooted == bool(path & (1 << i))
                if rooted:
                    assert all((r == 0) == (s == after[0])
                               for r, s in zip(before, after))
                    restored += 1
                    within += before[x] == 0

    # Cayley's formula for forests with specified roots.
    assert count == k * n ** (n - k - 1)
    return count, across, restored, within


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-pieces", type=int, default=7)
    totals = [0] * 4
    for n in range(3, parser.parse_args().max_pieces + 1):
        for k in range(2, n):
            counts = test(k, n)
            totals = [x + y for x, y in zip(totals, counts)]
        print(n, "forests, exits, omissions, inside U:", *totals, flush=True)
