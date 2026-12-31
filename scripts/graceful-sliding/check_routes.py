# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Exercise both change tables in the interval growth bound.

Use coordinates from 0 increasing out past c. Prescribe long edges,
including their alternative positions, then fill every unused color.
Check every intermediate tree, including the slides lifting each change
of a forest. Large examples stay sparse relative to the star at 0.
"""

import argparse
import random
from collections import Counter

from check_branches import apply, lift, partition


def make_example(c, steps, h, rng):
    a, b = h
    q = next(i for i in range(2, 21)
             if not {i, i + 1} & {a, b, c - a, c - b})
    # The short chorded completion with q isolated. The vertex z
    # will lose contact with 0 on deleting the chord.
    tree = {1: q - 1, q: 1}
    z = c
    if c not in h:
        z = max(h)
        tree[z] = c - z
    table = []
    route = [c + rng.randrange(1, c // 1000)]
    occupied = {0, 1, q, q + 1, a, b, c - a, c - b, c}
    for _ in range(steps):
        while True:
            i = rng.randrange(c // 8, c // 3)
            j = rng.randrange(50, c // 12)
            if q != j and not occupied & {i, j, q + i, i + j}:
                break
        occupied.update([i, j, q + i, i + j])
        x = route[-1]
        route.append(x + i)
        table.extend([(i, q), (j, i), (x, j), (i, x)])

    f = route[-1]
    while True:
        j = rng.randrange(50, c // 12)
        lower = z if 2 * z <= c else z - j
        if not occupied & {j, q + j, lower if lower != z else z + j}:
            break

    # Length d realizes the chord via d+a. Its second position
    # reaches d, placed in the outside tree at f, whose root is 0.
    d = f + 3 * c
    tree[d] = a
    tree[d + a - b] = b
    vertices = set(route) | {c, d + a}
    used = set(route) | {d, d + a - b}
    helper = 2 * d

    def join(new, old):
        nonlocal helper
        assert new not in vertices
        helper += 3 * d
        vertices.update([helper, new])
        for endpoint in [new, old]:
            length = helper - endpoint
            assert length not in used
            used.add(length)
            tree[length] = endpoint

    join(d, f)
    # Each new attachment may land inside the cut-off part, in
    # the tree of a previously used j, or in a different tree.
    roots = [0, q, *route]
    for x, (j0, _) in zip(route, table[1::4]):
        join(x + j0, rng.choice(roots))
        roots.append(j0)
    # A previously external endpoint may now hang below f.
    join(f + j, rng.choice([0, q, *route[:-1]]))

    # Give each missing vertex a missing color pointing uphill.
    # All other labels outside the constructed set use spokes.
    assert len(used) == len(vertices)
    for x, length in zip(sorted(used - vertices), sorted(vertices - used)):
        tree[length] = x
    n = 2 * helper + 1
    tree = {i: x for i, x in tree.items() if x}
    partition(n, tree)

    end = dict(tree)
    for length, position in [(j, lower), (d, 0), (f, j)]:
        if position:
            end[length] = position
        else:
            end.pop(length, None)
    reverse = [(length, tree.get(length, 0)) for length, _ in table]
    for r in range(0, len(reverse), 4):
        reverse[r + 3] = (table[r][0], q)
    table += [(j, q), (f, j), (d, 0), (j, lower)]
    table += reversed(reverse)
    return n, tree, route[0], table, end


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=int, default=20)
    parser.add_argument("--steps", type=int, default=6)
    parser.add_argument("--seed", type=int, default=271828)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    c = 10**10
    counts = Counter()
    chords = [(1, c), (c, 0), (c - 1, 1), (c // 2, 0), (3, 10)]
    for case in range(args.cases):
        h = chords[case % len(chords)]
        n, tree, v, table, end = make_example(c, args.steps, h, rng)
        for d, x in table:
            lift(n, tree, d, x, rng, counts, interval=c, carrier=v)
            counts["changes"] += 1
        unit = min(partition(n, tree, [1])) - 1
        assert unit < c
        apply(n, tree, [(1, unit)], counts)
        assert {d: x for d, x in tree.items() if d != 1} == {
            d: x for d, x in end.items() if d != 1}
    print(args.cases, "routes", dict(counts))


if __name__ == "__main__":
    main()
