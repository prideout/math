# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Construct and check the paths in 'Moving the unit edge past the middle'."""

import argparse
from collections import Counter

from check_unit_leaf import component, first_split, graph, perform, trees


def pieces(tree):
    adj = graph(tree)
    return adj, set(range(len(tree) + 1)) - component(adj, 0)


def raise_maximum(tree, stats):
    """Start with the unit edge at b,b+1. Increase max B in at most four slides."""
    n = len(tree)
    adj, side = pieces(tree)
    b = max(side)
    assert 2 * b < n and tree[0] == b
    for attempt in range(3):
        if b - 1 in side:
            stats["inside"] += 1
            d, _ = first_split(adj, b - 1, b)
            if d == 2:
                d, _ = first_split(adj, b, b - 1)
            assert d > 2
            tree, = perform(tree, [(b - 1, b - 1 + d)])
            yield tree
            adj, side = pieces(tree)
            assert max(side) == b and b - 1 not in side

        d, u = first_split(adj, b + 1, b - 1)
        if max(u) > b:
            stats["split"] += 1
            i = b + 1 if b + d in u else b - 1
            yield from perform(tree, [(b, i), (b, b + d)])
            return
        assert min(u) > 0 and attempt < 2, (tree, side, b, d, u, attempt)

        if d != 2:
            stats["higher"] += 1
            moves = [(b - 1, b - 1 + d)]
        else:
            assert b - 1 in adj[b + 1]
            starts = [i for i in u if i >= 2 and i - 2 not in u]
            if starts:
                stats["lower"] += 1
                t = min(starts)
                moves = [(t, t - 2)]
            else:
                assert b == 2 and u == {1} and side == {2}
                stats["pair"] += 1
                for tree in perform(tree, [(1, 2), (2, 4)]):
                    yield tree
                adj, side = pieces(tree)
                assert side == {1}
                # First edge from 4 towards 0 cannot be the longest.
                h, part = first_split(adj, 4, 0)
                assert 2 not in part
                i = 2 if 1 + h in part else 0
                yield from perform(tree, [(1, i), (1, 1 + h)])
                return
        tree, = perform(tree, moves)
        yield tree
        adj, side = pieces(tree)
        assert max(side) == b

    raise AssertionError("maximum has not increased")


def path(tree, stats):
    while True:
        _, side = pieces(tree)
        b = max(side)
        for tree in perform(tree, [(b, b + 1)]):
            yield tree
        if 2 * b >= len(tree):
            return
        steps = list(raise_maximum(tree, stats))
        assert 1 <= len(steps) <= 4
        tree = steps[-1]
        assert max(pieces(tree)[1]) > b
        yield from steps


def run(n):
    stats = Counter()
    count = longest = 0
    for tree in trees(n + 1):
        count += 1
        steps = list(path(tree, stats))
        longest = max(longest, len(steps))
        assert 2 * (steps or [tree])[-1][0] >= n
    assert longest <= 5 * ((n - 1) // 2) + 1
    print(f"N={n} trees={count} longest={longest}", dict(stats), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=10)
    for order in range(2, parser.parse_args().max_n + 1):
        run(order)
