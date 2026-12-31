# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Exercise the lifts of reverse-order changes of long edges.

Construct triangular paths with separate distant branches. Each
interior step of the path has *both* private ends outside the interval.
Prepare both attachments, lift, and remove them again. Verify every
intermediate tree using the sparse representation of check_branches.
These prescribed paths need not be shortest.
"""

import argparse
import random
from collections import Counter

from check_branches import apply, branch, lift, partition


def tag(c, x, j, t, blocked, rng):
    """Put t behind the edge of length j, and use it to reach x."""
    if j == t:
        return [(j, x)]
    while True:
        p = rng.randrange(c // 100, 2 * c // 100)
        h = rng.randrange(94 * c // 100, 96 * c // 100)
        labels = {p, j, j + p, t, h, h + p}
        if len(labels) == 6 and not blocked & (labels - {j, t}):
            break
    blocked.update(labels)
    moves = []
    for start, end in [(p, j), (j + p, h), (t, h)]:
        for _ in range(100):
            primes = rng.sample([47, 53, 59, 61, 67, 71, 73, 79, 83,
                                 89, 97, 101, 103, 107, 109, 113], 3)
            steps = list(branch(start, end, primes))
            used = {d for d, _ in steps}
            assert start in used and end not in used
            assert all(u in used and d + u in used | {end}
                       for d, u in steps)
            if not (used - {start}) & blocked:
                blocked.update(used)
                moves.extend(steps)
                break
        else:
            raise ValueError("No disjoint choices in this finite test")
    return moves + [(j, p), (h, p), (j, x)]


def example(c, length, rng):
    # Start with chords {1,c} and {0,c}, and spokes from 2 to c-1.
    # The first chord is realized by a path through 1+d[0].
    d = [10 * c * (i + 1) for i in range(length)] + [c]
    tree = {d[0]: 1, 1 + d[0] - c: c}
    vertices = {c, d[0] + 1}
    colors = set(tree)
    base = 10 * max(d)
    helper = base * (length + 5)

    def join(x, root):
        nonlocal helper
        assert x not in vertices
        helper += 2 * base * (length + 5)
        vertices.update([helper, x])
        for endpoint in [x, root]:
            k = helper - endpoint
            assert k not in colors
            colors.add(k)
            if endpoint:
                tree[k] = endpoint

    tags = {}
    path = []
    reserved = set()
    for i in range(1, length + 1):
        x = (i + 1) * base + 137
        # The child at x can be attached by either of two lengths.
        assert x not in vertices and d[i] not in colors
        vertices.add(x)
        colors.add(d[i])
        tree[d[i]] = x
        join(x + d[i], 0)
        join(x + d[i - 1], 0)
        path.append((d[i - 1], x))

        # At distance j place a label in the tree of the spoke t.
        while True:
            j, t = rng.sample(range(c // 10, 9 * c // 10), 2)
            if i % 3 == 0:
                t = j
            if not reserved & {j, t}:
                break
        reserved.update([j, t])
        join(x + j, t)
        tags[i] = x, j, t

    path.append((c, 0))
    # All unused vertices and colors are above the short interval.
    # Pair their differences, pointing uphill. Everything else is
    # joined to 0 by an implicit spoke.
    assert len(vertices) == len(colors)
    for x, k in zip(sorted(colors - vertices), sorted(vertices - colors)):
        assert min(x, k) > c and k not in tree
        tree[k] = x
    n = 2 * helper + 1
    partition(n, tree)
    return n, tree, tags, path, reserved


def check(c, length, rng, counts):
    n, tree, tags, path, reserved = example(c, length, rng)
    for i in reversed(range(length + 1)):
        d, x = path[i]
        after = dict(tree)
        if x:
            after[d] = x
        else:
            del after[d]
        unit = min(partition(n, after, [1])) - 1
        after.pop(1, None)
        if unit:
            after[1] = unit

        blocked = reserved | {0, 1, c, unit, unit + 1}
        for k, p in tree.items():
            blocked.update([k, p, p + k])
        steps = []
        targets = []
        for index in [i, i + 1]:
            if index in tags:
                v, j, t = tags[index]
                steps.extend(tag(c, v, j, t, blocked, rng))
                targets.append(t)
                counts["tags"] += 1
                counts["larger"] += t > j
        undo = apply(n, tree, steps, counts)
        lift(n, tree, d, x, rng, counts, interval=c, preferred=targets)
        apply(n, tree, [(1, unit)], counts)
        apply(n, tree, undo, counts)
        assert tree == after
        counts["changes"] += 1
    assert tree.get(c, 0) == 0 and tree.get(1, 0) < c


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int, default=8)
    parser.add_argument("--cases", type=int, default=20)
    parser.add_argument("--seed", type=int, default=314159)
    args = parser.parse_args()
    assert args.length >= 1
    rng = random.Random(args.seed)
    counts = Counter()
    for _ in range(args.cases):
        check(10**10, args.length, rng, counts)
    print(args.cases, "paths", dict(counts))


if __name__ == "__main__":
    main()
