# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Reach a leaf on the edge of length two and check each slide."""

import argparse
from collections import Counter
from itertools import pairwise

from check_small import is_forest
from check_unit_leaf import component, direct, edges, graph, perform, shrink, trees


def sides(tree):
    adj = graph(tree, omit=2)
    a = component(adj, 0)
    return adj, a, set(range(len(adj))) - a


def second(tree, counts):
    n = len(tree)
    adj, a, b = sides(tree)
    near = {1, n - 1}
    if len(b) == 1:
        counts["done"] += 1
        return
    if n == 4:
        (v,) = b - set(edges(tree)[1])
        u = next(i for i in (v - 1, v + 1) if i in a)
        (tree,) = perform(tree, [(v, u)])
        assert len(sides(tree)[2]) == 1
        yield tree
        return
    if b & near:
        counts["outer"] += 1
        old = b
        while True:
            move = direct(adj, b, a, step=2, exclude=n - 1)
            assert move is not None
            for tree in perform(tree, move[1:]):
                yield tree
            adj, a, b = sides(tree)
            if b.isdisjoint(old):
                break
            assert old < b
            counts["growth"] += 1
            old = b
    assert b.isdisjoint(near)
    while len(b) > 1:
        moves = list(shrink(adj, a, b, step=2))
        assert 2 <= len(moves) <= 3
        counts["exchange" if len(moves) == 3 else "direct"] += 1
        for tree in perform(tree, moves):
            yield tree
        old = b
        adj, a, b = sides(tree)
        assert b and b < old
    assert sum(next(iter(b)) in e for e in edges(tree)) == 1


def check(vertices):
    counts = Counter()
    longest = total = 0
    for tree in trees(vertices):
        total += 1
        steps = sum(1 for _ in second(tree, counts))
        assert steps <= 2 * len(tree) - 7
        longest = max(longest, steps)
    keys = "done", "outer", "growth", "direct", "exchange"
    print(vertices, total, *(counts[k] for k in keys), longest, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=10)
    parser.add_argument("--tree", type=int, nargs="+")
    args = parser.parse_args()
    if args.tree:
        t = tuple(args.tree)
        if (len(t) < 4 or any(x < 0 or y > len(t) for x, y in edges(t))
                or not is_forest(len(t) + 1, edges(t))):
            parser.error("Expected a graceful tree on at least five vertices")
        counts = Counter()
        print(t)
        for u, v in pairwise([t, *second(t, counts)]):
            (d,) = [i for i, (x, y) in enumerate(zip(u, v)) if x != y]
            print(v, edges(u)[d], "->", edges(v)[d])
        return
    print("vertices trees done outer growth direct exchange longest")
    for n in range(5, args.max_vertices + 1):
        check(n)


if __name__ == "__main__":
    main()
