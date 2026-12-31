# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Sort downward tokens with just 0 and 1 in the root.

There are n-1 tokens at labels 2,...,n. Vertices 0 and 1 are
identified. No right root is needed. The output is the star at 1.
"""

import argparse
from collections import Counter
from itertools import combinations
from random import Random


def clear_pair(a, h):
    """Lower endpoints on [1,a] clearing the pair h, a+1-h at a.

    Return triples (length, old, new) so the same path can be reversed.
    """
    if h == a:
        return []
    u, v = sorted((h - 1, a - h))
    path = []
    while True:
        if u == v:
            path.append((u, u + 1, 1))
            return path
        w = v - u
        path.append((u, v + 1, w + 1))
        if w != u:
            path.append((w, 1, u + 1))
        path.append((v, u + 1, 1))
        if w == u:
            path.append((u, w + 1, 1))
            return path
        u, v = sorted((u, w))


def assignments(n, a, h):
    """The slides apart from smaller sorts and the pair preparation."""
    assert n == a + h and a >= 1 and h >= 2
    m = n - 1
    if a == 1:
        yield m, 1
        yield 1, m - 1
    elif h <= a:
        yield a - 1, h
        yield m, 1
        yield a, 0
    else:
        b = h - 1
        yield h, a
        yield a - 1, h
        yield m, 1
        yield a, b
        if b > a:
            yield b, a
        yield h, 0
        if b > a:
            yield a, b - a
        yield a - 1, 1


class Two:
    def __init__(self, n, chain, stats):
        self.n = n
        self.stats = stats
        self.p = {i: 0 for i in range(1, n)}
        for a, b in zip(chain, chain[1:]):
            self.p[a] = b - a
        self.check()

    def check(self):
        # Reconstruct the tree directly from the lower endpoints.
        n = self.n
        adj = [[] for _ in range(n + 1)]
        for d, x in self.p.items():
            assert 0 <= x < x + d <= n
            adj[x].append((x + d, d))
            adj[x + d].append((x, d))
        queue = [0, 1]
        self.token = {0: None, 1: None}
        for x in queue:
            for y, d in adj[x]:
                if y not in self.token:
                    self.token[y] = d
                    queue.append(y)
        assert len(queue) == n + 1

    def slide(self, d, x):
        assert self.p[d] != x
        self.p[d] = x
        self.check()
        self.stats["slides"] += 1

    def pair(self, a, h, reverse):
        walk = clear_pair(a, h)
        for d, old, new in reversed(walk) if reverse else walk:
            if reverse:
                old, new = new, old
            assert self.p[d] == old
            self.slide(d, new)

    def sort(self, n):
        if n == 1:
            return
        a = self.token[n]
        h = n - a
        assert self.p[a] == h >= 1
        assert all(self.p[i] == 0 for i in range(a + 1, n))
        self.sort(a)
        if h == 1:
            return
        if a == 1:
            self.stats["unit"] += 1
        elif h <= a:
            self.stats["near"] += 1
            self.pair(a, h, reverse=True)
        elif h == a + 1:
            self.stats["equal"] += 1
        else:
            self.stats["far"] += 1
        for d, x in assignments(n, a, h):
            self.slide(d, x)
        if h <= a:
            self.pair(a, h, reverse=False)
        assert self.p[n - 1] == 1
        assert all(self.p[d] + d <= n - 1 for d in range(1, n - 1))
        self.sort(n - 1)
        assert all(self.p[d] == 1 for d in range(1, n))


def test(n, chain, stats):
    t = Two(n, chain, stats)
    start = stats["slides"]
    t.sort(n)
    assert set(t.p.values()) == {1}
    stats["trees"] += 1
    stats["max"] = max(stats["max"], stats["slides"] - start)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--exhaustive", type=int, default=12)
    parser.add_argument("--samples", type=int, default=20)
    args = parser.parse_args()
    stats = Counter()
    for n in range(2, args.exhaustive + 1):
        for k in range(n - 1):
            for inside in combinations(range(2, n), k):
                test(n, (1, *inside, n), stats)
    print("all", dict(stats), flush=True)
    stats = Counter()
    rng = Random(67241)
    for _ in range(args.samples):
        n = rng.randrange(16, 52)
        inside = [x for x in range(2, n) if rng.randrange(2)]
        test(n, [1, *inside, n], stats)
        test(n, [1, 2, n], stats)
    print("sample", dict(stats))


if __name__ == "__main__":
    main()
