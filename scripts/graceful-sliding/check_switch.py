# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the local slides used to open the skipped-length examples."""

import argparse
import itertools
import math


def tree(n, edges):
    edges = list(edges)
    parent = list(range(n))
    for i, j in edges:
        x, y = parent[i], parent[j]
        if x == y:
            return False
        parent = [x if p == y else p for p in parent]
    return len(set(parent)) == 1 and len(edges) == n - 1


def check_path(n, start, moves):
    assert tree(n, start.values())
    t = start.copy()
    for color, pair in moves:
        t[color] = pair
        assert tree(n, t.values()), (start, moves, color, t)


def switch():
    # The two parts of B are U,W, numbered 0,1.
    v, x, z = 2, 3, 4
    start = dict(d=(0, 1), h=(v, 0), unit=(x, 0), m=(z, 1))
    for i, j in itertools.product(range(2), repeat=2):
        check_path(5, start, [
            ("d", (v, z)),
            ("unit", (x, 1 - i)),
            ("m", (x, i)),
            ("h", (v, 1 - j)),
            ("unit", (z, j)),
            ("d", (0, 1)),
        ])


def trade():
    # The two parts of v are 0,1. The slot x uses t.
    b, x, w = 2, 3, 4
    steps = [("m", (b, x)), ("t", (0, 1))]
    check_path(4, dict(m=(0, 1), t=(0, x), unit=(1, b)), steps)
    for i, j in itertools.product(range(2), repeat=2):
        start = dict(m=(0, 1), t=(0, x), unit=(i, b), spoke=(j, w))
        check_path(5, start, [("unit", (b, w)), ("spoke", (b, 1))] + steps)


def periods():
    # The cut slot X has parts 0,1.
    v, b, y = 2, 3, 4
    start = dict(d=(0, 1), unit=(0, b), m=(b, y), spoke=(1, v))
    check_path(5, start, [("d", (v, y))])
    start["unit"] = (v, b)
    check_path(5, start, [("d", (v, 0))])


def puzzle(l):
    # Enumerate actual trees. Place 0 is v and place 1 is B.
    # The common edge, if any, may have any color.
    colors = range(l + 1)
    centers = [1, 1] + [0] * (l - 1)
    slots = tuple(range(2, l + 2))
    states = set()
    for order in itertools.permutations([0, *slots]):
        middle = order.index(0)
        t = list(order)
        t[middle] = 1 - centers[middle]
        states.add(tuple(t))
        for i in colors:
            if centers[i] != centers[middle]:
                t[middle] = t[i]
                states.add(tuple(t))

    def moves(t):
        for i, c in enumerate(centers):
            for j in (1 - c, *slots):
                q = t[:i] + (j,) + t[i + 1:]
                if q in states:
                    yield q

    if l <= 5:
        # Cross-check the parameterization without the two-center argument.
        choices = [(1 - c, *slots) for c in centers]
        direct = {q for q in itertools.product(*choices)
                  if tree(l + 2, zip(centers, q, strict=True))}
        assert direct == states

    groups = {}
    counts = []
    for start in states:
        if start in groups:
            continue
        component = len(counts)
        queue = [start]
        groups[start] = component
        for t in queue:
            for q in moves(t):
                if q not in groups:
                    groups[q] = component
                    queue.append(q)
        counts.append(len(queue))
    assert len(counts) == 2
    assert counts[0] == counts[1]
    for state in states:
        for i, j in ((0, 1), (2, 3)):
            other = list(state)
            other[i], other[j] = other[j], other[i]
            assert groups[state] != groups[tuple(other)]
    assert len(states) == math.factorial(l) * (3 * l - 1)
    print(l, len(states), *counts, sep="\t", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-slots", type=int, default=6)
    args = parser.parse_args()
    switch()
    trade()
    periods()
    print("slots  trees  component sizes")
    for l in range(3, args.max_slots + 1):
        puzzle(l)


if __name__ == "__main__":
    main()
