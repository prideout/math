# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Clear successive cycles in the token permutation.

A cycle has one excedance. Write it as an increasing chain whose
first label holds the largest token and whose other labels point
down by the preceding token. Recheck each intermediate free tree.
"""

import argparse
from collections import Counter
from itertools import combinations
from random import Random

from check_two_roots import Two, clear_pair


def route(chain, r):
    """Yield (length, new position), including the bridge to 1."""
    a, d = chain[0], chain[-1]
    b = chain[1]
    assert 0 <= r < a
    if a == 1:
        return
    swap = d, 1
    if r == 0:
        for i in range(1, a):
            yield i, 1
    elif a == 2:
        k = 2
        while k < d and chain[k - 1] == k + 1:
            k += 1
        yield 1, k
        if k == 3:
            yield 2, 0
            yield 1, 2
        elif k >= 4:
            yield k - 1, 0
            yield k - 2, 2
        yield swap
        if k != 3:
            yield 1, 1
        return
    elif r == 1:
        yield 1, a - 1
    elif (a, r) in ((3, 2), (4, 2)):
        if b == a + 1:
            yield 1, a
            yield swap
            yield 1, a - 1
        elif b > a + 2:
            yield 1, 1
            yield 2, a
            yield swap
            yield 2, a - 2
        elif a == 3:
            yield 2, 1
            yield 1, 4
            yield swap
            yield 1, 1
        else:
            yield 3, 3
            yield 2, 1
            yield 4, 0
            yield 1, 1
            yield swap
        return
    elif r == a - 1:
        yield a - 1, 1
        yield 1, a - 2
    elif r == a - 2:
        yield 1, 1
        if a == 5:
            yield 2, 2
            yield 4, 1
        elif a == 6:
            yield 2, 1
            yield 3, 3
        else:
            yield a - 2, 2
            yield 2, a - 4
    else:
        for i, x, _ in reversed(clear_pair(a, 2)):
            yield i, x - 1
        yield a - 1, 1
        yield 1, a - 3
    yield swap


class Tree(Two):
    def __init__(self, chains, stats):
        self.stats = stats
        self.n = max(c[0] + c[-1] for c in chains)
        self.p = {i: 0 for i in range(1, self.n + 1)}
        for chain in chains:
            self.p[chain[-1]] = chain[0]
            for a, b in zip(chain, chain[1:]):
                self.p[a] = b - a
        self.check()
        for chain in chains:
            for a, b in zip(chain, chain[1:]):
                assert self.token[b] == a
            assert self.token[chain[0]] == chain[-1]

    def check(self):
        adj = [[] for _ in range(self.n + 1)]
        for i, x in self.p.items():
            assert 0 <= x < x + i <= self.n
            adj[x].append((x + i, i))
            adj[x + i].append((x, i))
        queue = [0]
        self.token = {0: None}
        for x in queue:
            for y, i in adj[x]:
                if y not in self.token:
                    self.token[y] = i
                    queue.append(y)
        assert len(queue) == self.n + 1

    def clear(self, chain):
        a, d = chain[0], chain[-1]
        after = self.p.copy()

        def anchor(x):
            while x > d:
                step = self.token[x]
                x = x - step if step <= x else x + step
            return x

        assert anchor(d + 1) == 0
        r = anchor(a + d)
        assert r < a
        if r:
            self.stats["cross"] += 1
        for i, x in route(chain, r):
            self.slide(i, x)
        assert self.p[d] == 1
        assert {self.p[i] + i for i in range(1, d)} == set(range(2, d + 1))
        self.sort(d)
        self.slide(d, 0)
        for i in range(d - 1, 0, -1):
            self.slide(i, 0)
        for i in range(1, self.n + 1):
            assert self.p[i] == (0 if i <= d else after[i])


def allowed(chains):
    if len(chains) <= 2:
        return True
    starts = {c[0] for c in chains[:-1]}
    return all(
        c[-1] + 1 not in starts and c[0] + c[-1] not in starts
        for c in chains[:-2]
    )


def test(chains, stats):
    if not allowed(chains):
        return
    t = Tree(chains, stats)
    start = stats["slides"]
    for chain in chains:
        t.clear(chain)
    assert set(t.p.values()) == {0}
    stats["trees"] += 1
    stats["max"] = max(stats["max"], stats["slides"] - start)


def all_chains(labels):
    if not labels:
        yield ()
        return
    for k in range(2, len(labels) + 1):
        for tail in all_chains(labels[k:]):
            yield (labels[:k],) + tail


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--exhaustive", type=int, default=11)
    parser.add_argument("--samples", type=int, default=50)
    args = parser.parse_args()
    stats = Counter()
    for k in range(2, args.exhaustive + 1):
        for labels in combinations(range(1, args.exhaustive + 1), k):
            for chains in all_chains(labels):
                test(chains, stats)
    print("all", dict(stats), flush=True)
    stats = Counter()
    rng = Random(844)
    for _ in range(args.samples):
        a = rng.randrange(2, 20)
        d = rng.randrange(a + 1, 32)
        r = rng.randrange(1, a)
        inside = [x for x in range(a + 1, d) if rng.randrange(2)]
        test([(a, *inside, d), (a + d - r, a + d)], stats)
    print("sample", dict(stats))


if __name__ == "__main__":
    main()
