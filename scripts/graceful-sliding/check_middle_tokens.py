# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the slides bringing all long tokens to the first q positions.

Work on the free interval [1,m] with both outer intervals contracted to 0.
Sample the long forest first, including long edges with two free ends.
The input has token 1 in [q,s]. The final short tokens are in the thick
case. Test the separate packing estimate on finite intervals as well.
"""

import argparse
from collections import Counter, deque
from random import Random


def root(x, m):
    return x if x <= m else 0


def path(start, target, neighbors):
    prev = {start: None}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        if target(u):
            result = []
            while u != start:
                result.append(u)
                u = prev[u]
            return result[::-1]
        for v in neighbors(u):
            if v not in prev:
                prev[v] = u
                queue.append(v)
    raise AssertionError("The puzzle cannot put the token in place")


class Tree:
    def __init__(self, m, q, rng, stats):
        self.m = m
        self.q = q
        self.s = m - q
        self.slots = range(q, self.s + 1)
        self.p = {}
        self.stats = stats
        for k in range(m, self.s, -1):
            comp = self.components()
            choices = [x for x in range(m + self.s - k + 1)
                       if comp[x] != comp[root(x + k, m)]]
            inner = [x for x in choices if x and x + k <= m]
            if inner and rng.randrange(2):
                choices = inner
            self.p[k] = rng.choice(choices)
        comp = self.components()
        free = sorted(set(comp) - {0})
        assert len(free) == self.s
        x = rng.choice([x for x in free if x in self.slots])
        free.remove(x)
        rng.shuffle(free)
        for d, i in enumerate([x] + free, 1):
            self.p[d] = i
        self.check()
        self.normal()

    def components(self):
        # Name each nonroot component by its maximum.
        a = list(range(self.m + 1))
        for d, x in self.p.items():
            if d <= self.s:
                continue
            u, v = a[x], a[root(x + d, self.m)]
            assert u != v
            w = max(u, v) if u and v else 0
            a = [w if t in (u, v) else t for t in a]
        return a

    def check(self):
        # Orient the original tree anew, independently of the token map.
        m = self.m
        adj = [[] for _ in range(m + 1)]
        for d, x in self.p.items():
            assert 0 <= x <= m and x + d <= m + self.s
            y = root(x + d, m)
            adj[x].append((y, d))
            adj[y].append((x, d))
        queue = [0]
        parent = {0: None}
        for x in queue:
            for y, d in adj[x]:
                if y not in parent:
                    queue.append(y)
                    parent[y] = d
        assert len(queue) == len(self.p) + 1 == m + 1
        self.token = parent

    def slide(self, d, x):
        if self.p[d] == x:
            return
        self.p[d] = x
        self.stats["slides"] += 1
        self.check()

    def normal(self):
        a = self.components()
        for d, x in self.p.items():
            if d <= self.s:
                assert x == a[x] != 0 and self.token[x] == d
            elif x in self.slots:
                assert x + d > self.m
        assert 1 in self.tokens()

    def tokens(self):
        return [self.token[x] for x in self.slots]

    def exchange(self, x, y):
        # Swap the token d=|x-y| with a larger one.
        if x > y:
            x, y = y, x
        d = y - x
        u, v = self.token[x], self.token[y]
        assert min(u, v) == d < max(u, v)
        if u == d:
            self.slide(v, x)
            self.slide(d, y)
        else:
            self.slide(d, x)
            self.slide(u, y)
        assert self.token[x] == v and self.token[y] == u

    def put_one(self, slot):
        x = self.p[1]
        while x != slot:
            y = x + (1 if x < slot else -1)
            self.exchange(x, y)
            x = y

    def put(self, token, dest):
        # Use the smallest nonunit token as the vacancy after deleting 1.
        assert dest in self.slots and token in self.tokens() and token > 1
        if self.token[dest] == token:
            return
        seq = [d for d in self.tokens() if d > 1]
        d = min(seq)
        n = len(seq)
        assert n >= 2 * d and n > 7
        goal = min(dest - self.q, n - 1)

        def moves(pair):
            i, j = pair
            for t in (i - d, i + d, i + 1 - d, i + d - 1):
                if 0 <= t < n:
                    yield t, i if j == t else t if j == i else j

        start = (seq.index(d), seq.index(token))
        walk = path(start, lambda pair: pair[1] == goal, moves)
        i = start[0]
        for t, _ in walk:
            a, b = sorted((i, t))
            if b - a == d:
                self.put_one(self.s)
            else:
                self.put_one(self.q + a + 1)
            self.exchange(self.q + a, self.q + a + d)
            i = t
        self.put_one(self.q if dest == self.s else self.s)
        assert self.token[dest] == token

    def helper(self, x):
        available = set(self.tokens())
        for y in self.slots:
            d = abs(y - x)
            if d > self.q and d in available:
                self.put(d, y)
                return y, d
        raise AssertionError("Missing helper token")

    def import_long(self, k):
        # x is the child of k before the puzzle runs. The root of a
        # nonroot long tree is its maximum throughout the exchanges.
        p = self.p[k]
        if p in self.slots:
            return
        x = p if self.token[p] == k else p + k
        assert self.token[x] == k and x not in self.slots
        if p and p + k <= self.m:
            self.stats["internal"] += 1
        else:
            self.stats["external"] += 1
        y, d = self.helper(x)
        assert self.token[x] == k
        self.slide(d, min(x, y))
        self.slide(k, y)
        z = self.components()[x]
        assert z
        self.slide(d, z)
        self.normal()

    def align(self):
        for k in range(self.s + 1, self.m + 1):
            self.import_long(k)
        assert all(self.p[d] in self.slots
                   for d in range(self.s + 1, self.m + 1))
        for x in range(self.q - 1, 0, -1):
            k = self.m + 1 - x
            if x + self.token[x] not in self.slots:
                self.stats["borrow"] += 1
                y, d = self.helper(x)
                c = self.token[x]
                assert c <= self.s
                self.slide(d, x)
                self.slide(c, y)
            else:
                self.stats["direct"] += 1
            d = self.token[x]
            y = x + d
            self.put(k, y)
            self.slide(k, x)
            self.slide(d, y)
            self.normal()
        self.put(self.s + 1, self.q)
        for x in range(1, self.q + 1):
            assert self.p[self.m + 1 - x] == x
        assert all(self.p[d] > self.q for d in range(1, self.s + 1))
        self.stats["trees"] += 1


def packing_bound(n, g):
    return sum(n // (d + g - 1) for d in range(g, n // 2 + 1))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--samples", type=int, default=12)
    parser.add_argument("--max-q", type=int, default=10)
    args = parser.parse_args()
    stats = Counter()
    rng = Random(2791)
    for q in range(2, args.max_q + 1):
        for i in range(args.samples):
            m = 6 * q + 2 + (rng.randrange(q + 1) if i % 2 else 0)
            Tree(m, q, rng, stats).align()
    for g in range(1, 101):
        for n in range(12 * g, 13 * g + 1):
            assert packing_bound(n, g) > n
    print(dict(stats))


if __name__ == "__main__":
    main()
