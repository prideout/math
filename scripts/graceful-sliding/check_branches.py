# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Exercise the branch lemma and the lift of a two-edge change.

A tree is a dictionary of length -> lower endpoint, omitting edges
at 0. Contract the omitted edges to check slides even on huge examples.
We prescribe prime tuples and try the three windows of the proof.
Finding suitable parameters at small orders is not guaranteed.
"""

import argparse
import random
from bisect import bisect_right
from collections import Counter
from math import prod


def partition(n, tree, omit=()):
    """Compute components afresh after contracting all remaining spokes."""
    parent = {i: i for i in (*tree, *omit)}

    def root(x):
        x = parent.get(x, 0)
        while x and x != parent[x]:
            parent[x] = parent.get(parent[x], 0)
            x = parent[x]
        return x

    for d, x in tree.items():
        assert 1 <= d < n and 1 <= x <= n - d
        if d not in omit:
            a, b = root(x), root(x + d)
            assert a != b, ("cycle", d, x)
            parent[a or b] = b if a else a
    parts = {root(i) for i in parent} - {0}
    assert len(parts) == len(omit)
    return {i: root(i) for i in parent if root(i)}


def grow(b, targets):
    """Build multiples of b, visiting the targets in increasing order."""
    seen = [b]
    for goal in sorted(set(targets)):
        while seen[-1] < goal:
            x = seen[-1]
            y = seen[bisect_right(seen, goal - x) - 1]
            yield x, y
            seen.append(x + y)
    return seen


def branch(p, h, primes):
    """Grow to h via p. Compute both sets of residues before growing."""
    m = prod(primes)
    bases = [m // a for a in primes]

    def decompose(gap):
        terms = [b * ((gap * pow(b, -1, a)) % a)
                 for a, b in zip(primes, bases)]
        extra = gap - sum(terms)
        assert extra % m == 0 and extra >= 0
        return extra, terms

    first, t = decompose(p - m)
    second, u = decompose(h - p)
    for b, c, d in zip(bases, t, u):
        yield from grow(b, [m, c, d])
    coins = yield from grow(m, [m + first])
    x = coins[-1]
    for y in t:
        if y:
            yield x, y
            x += y
    assert x == p
    while second:
        y = coins[bisect_right(coins, second) - 1]
        yield x, y
        second -= y
        x += y
    for y in u:
        if y:
            yield x, y
            x += y
    assert x == h


def attach(p, z, primes):
    """Return the label set and moves, or None on an internal collision."""
    if z == 0:
        return {p}, []
    d = abs(z - p)
    h = d if z > p else 2 * d
    if min(p, h - p) < (len(primes) + 1) * prod(primes):
        return None
    steps = list(branch(p, h, primes))
    used = {h} | {x for x, y in steps}
    assert all(y in used and x + y in used for x, y in steps)
    if p > z:
        if used & {d, 3 * d}:
            return None
        used.update([d, 3 * d])
        steps.extend([(d, d), (h, d)])
    steps.append((d, min(p, z)))
    return used, steps


def prepare(n, v, w, blocked, rng):
    for center in [100, 500, 2500]:
        for _ in range(20):
            s = rng.randrange((center - 1) * n // 10000,
                              (center + 1) * n // 10000)
            forbidden = set(blocked)
            moves = []
            for p, z in [(s, v), (s + 1, w)]:
                for _ in range(24):
                    primes = rng.sample([17, 19, 23, 29, 31, 37, 41, 43], 3)
                    result = attach(p, z, primes)
                    if result is None:
                        continue
                    used, steps = result
                    if max(used) >= n or used & forbidden:
                        continue
                    forbidden.update(used)
                    moves.extend(steps)
                    break
                else:
                    break
            else:
                return s, moves
    raise ValueError("No parameters found for this finite example")


def apply(n, tree, moves, counts):
    undo = []
    for d, x in moves:
        assert 1 <= d < n and 0 <= x <= n - d
        old = tree.pop(d, 0)
        if old == x:
            if x:
                tree[d] = x
            continue
        if x:
            tree[d] = x
        partition(n, tree)
        counts["slides"] += 1
        undo.append((d, old))
    return reversed(undo)


def lift(n, tree, d, x, rng, counts, *, interval=None, carrier=None,
         preferred=()):
    expected = dict(tree)
    if x:
        expected[d] = x
    else:
        del expected[d]
    a = partition(n, tree, [1])
    b = partition(n, expected, [1])
    target = min(b) - 1
    expected.pop(1, None)
    if target:
        expected[1] = target
    for j in a:
        for s in [j - 1, j]:
            if ((s in a) != (s + 1 in a)
                    and (s in b) != (s + 1 in b)):
                moves = []
                break
        else:
            continue
        break
    else:
        labels = partition(n, tree, [1, d])
        ends = set()
        forbidden = {0, n, 1, d}
        for t in [tree, expected]:
            for i, y in t.items():
                forbidden.update([i, y, i + y])
            for i in [1, d]:
                y = t.get(i, 0)
                forbidden.update([y, i + y])
            y = t.get(d, 0)
            ends ^= {labels.get(y, 0), labels.get(y + d, 0)}
        if interval is not None:
            # The two components can have arbitrary names. For the
            # route construction, use actual labels in the interval
            # or the nearby label carried along the route.
            choices = {0: 0}
            for i, root in labels.items():
                if i <= interval or i == carrier:
                    choices[root] = min(i, choices.get(root, i))
            for i in preferred:
                assert i <= interval
                choices[labels.get(i, 0)] = i
            ends = {choices[i] for i in ends}
            counts["outside"] += carrier in ends
        v, w = sorted(ends)
        assert w >= v + 2
        s, moves = prepare(interval or n, v, w, forbidden | ends, rng)
        counts["lifts"] += 1
        counts["low"] += sum(0 < z < s for z in ends)
        counts["high"] += sum(z > s for z in ends)

    undo = apply(n, tree, moves, counts)
    apply(n, tree, [(1, s), (d, x), (1, target)], counts)
    apply(n, tree, undo, counts)
    assert tree == expected


def solve(n, tree, rng):
    counts = Counter()
    partition(n, tree)
    k = len(tree)
    while tree.keys() - {1}:
        b = partition(n, tree, [1]).keys() - {1}
        if b:
            lift(n, tree, min(b), 0, rng, counts)
        else:
            lift(n, tree, max(tree), 1, rng, counts)
        counts["changes"] += 1
        assert counts["changes"] <= 2 * k
    apply(n, tree, [(1, 0)], counts)
    assert not tree
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=int, default=10)
    args = parser.parse_args()
    rng = random.Random(2026)
    total = Counter()
    for i in range(args.cases):
        n = 10**10 + i
        # First block the low labels by a small reflected star. Then
        # displace 16 further pairs, each attached by swapped lengths.
        t = 20 + i % 30
        tree = {d: t + 1 - d for d in range(1, t + 1)}
        for j in range(16):
            x = rng.randrange(1000, n // 3)
            y = rng.randrange(n // 3, n - x)
            assert x not in tree and y not in tree
            tree[x], tree[y] = y, x
        total.update(solve(n, tree, rng))
    print(f"{args.cases} trees, {total['changes']} forest changes, "
          f"{total['lifts']} lifts without a common unit pair, "
          f"{total['low']} low and {total['high']} high targets, "
          f"{total['slides']} checked slides")


if __name__ == "__main__":
    main()
