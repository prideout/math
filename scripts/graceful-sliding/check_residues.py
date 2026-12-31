# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Pair graceful trees of opposite sign with the same prescribed data.

Only the short interior edges are allowed to move. For each such edge
the lower endpoint stays in its original residue class. The elementary
slides used on the way may touch 0 or N.
"""

import argparse
from collections import Counter, defaultdict
from itertools import product

from check_boxes import positions, tree_sign


def profile(tree):
    n = len(tree)
    return tuple(
        -1 - x % d if 2 * d < n and 0 < x < n - d else x
        for d, x in enumerate(tree, 1)
    )


def edge_at(tree, d, x):
    return tree[: d - 1] + (x,) + tree[d:]


def crossing_partner(tree, d, trees):
    n = len(tree)
    p = tree[d - 1]
    legal = [
        x for x in range(p % d, n + 1 - d, d)
        if edge_at(tree, d, x) in trees
    ]
    assert len(legal) % 2 == 0
    q = legal[legal.index(p) ^ 1]
    other = edge_at(tree, d, q)
    assert trees[tree] == -trees[other]
    return other


def pair_path(tree, trees):
    """Trace slides to the mate, or to the double star for a survivor."""
    path = [tree]
    n = len(tree)
    saved = []
    for d, entry in enumerate(profile(tree), 1):
        if entry >= 0:
            continue
        new = crossing_partner(path[-1], d, trees)
        path.append(new)
        if 0 < new[d - 1] < n - d:
            for j in reversed(saved):
                path.append(crossing_partner(path[-1], j, trees))
            return path, False
        saved.append(d)
    return path, True


def double_stars(n):
    for choices in product((0, 1), repeat=n // 2):
        yield tuple(
            n - d if d < n and choices[min(d, n - d) - 1] else 0
            for d in range(1, n + 1)
        )


def predictions(n, trees):
    expected = {}
    for star in double_stars(n):
        short = range(1, (n - 1) // 2 + 1)
        for bits in product((0, 1), repeat=len(short)):
            key = list(star)
            for d, bit in zip(short, bits):
                if bit:
                    key[d - 1] = -1 - star[d - 1] % d
            assert tuple(key) not in expected
            expected[tuple(key)] = (star, (-1) ** sum(bits) * trees[star])
    assert len(expected) == 2 ** (n - 1)
    return expected


def check(n):
    trees = {p: s for p in positions(n) if (s := tree_sign(p))}
    expected = predictions(n, trees)
    counts = Counter()
    sums = defaultdict(int)
    survivors = {}
    longest = 0
    for p, sign in trees.items():
        key = profile(p)
        sums[key] += sign
        counts[key] += 1
        path, survives = pair_path(p, trees)
        other = path[-1]
        r = sum(x < 0 for x in key)
        if survives:
            assert len(path) == r + 1
            assert key not in survivors
            survivors[key] = (other, sign)
        else:
            assert len(path) - 1 <= 2 * r - 1
            assert profile(other) == key and trees[other] == -sign
            reverse, fixed = pair_path(other, trees)
            assert not fixed and reverse == path[::-1]
            longest = max(longest, len(path) - 1)
    assert expected == survivors
    assert all(sums[key] == expected.get(key, (None, 0))[1] for key in sums)
    largest = max(counts.values())
    print(n, len(trees), len(counts), len(expected), largest, longest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-length", type=int, default=9)
    args = parser.parse_args()
    print("N trees profiles odd largest longest_pair")
    for n in range(1, args.max_length + 1):
        check(n)


if __name__ == "__main__":
    main()
