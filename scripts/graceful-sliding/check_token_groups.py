# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Finite checks of the residue-class argument.

See workbook/graceful-sliding/token-permutations.md.

Test the two orders of distance exchanges by actual tree slides. Separately
check the placement of a new token at every stage of a center step and the
count of products by two primes. Indices on the boards start at 1.
"""

import argparse
from collections import Counter
from itertools import combinations, permutations
from math import gcd, lcm
from random import Random

from check_middle_tokens import Tree


class Exchange(Tree):
    def swap(self, x, y):
        """Exchange two tokens by their distance, in either order."""
        if x > y:
            x, y = y, x
        d = y - x
        u, v = self.token[x], self.token[y]
        assert d in (u, v)
        e = u + v - d
        # Each component we encounter on the obstructing path has
        # only one vertex, so this is an actual increasing path.
        z = x + e
        steps = []
        while z < y:
            w = z + self.token[z]
            steps.append((z, w))
            z = w
        if z == y:
            self.stats["paths"] += 1
            self.stats["max path"] = max(self.stats["max path"], len(steps))
            for edge in reversed(steps):
                self.swap(*edge)
            self.swap(x, x + e)
            for edge in steps:
                self.swap(*edge)
        elif u == d:
            self.slide(e, x)
            self.slide(d, y)
        else:
            self.slide(d, x)
            self.slide(e, y)
        assert self.token[x] == v and self.token[y] == u

    def outside(self, x, y):
        e, a = self.token[x], self.token[y]
        assert e == abs(x - y) and e <= self.s and a <= self.s
        assert x in self.slots and y not in self.slots
        assert self.p[a] == y and self.p[e] == x
        before = self.token.copy()
        walk = []
        if y > x and a < e:
            assert a <= e - self.q
            z = x + a
            while self.token[z] < e:
                f = self.token[z]
                assert z - f in self.slots and z - f != x
                walk.append((z - f, z))
                self.swap(z - f, z)
            self.stats["preparation"] += len(walk)
        self.swap(x, y)
        for edge in reversed(walk):
            self.swap(*edge)
        before[x], before[y] = a, e
        assert self.token == before
        self.stats["outside"] += 1


def upward(p, s, stats):
    t = Exchange.__new__(Exchange)
    t.m, t.s = len(p), s
    t.q = t.m - t.s
    t.slots = range(t.q, t.s + 1)
    t.p = {d: i for i, d in enumerate(p, 1)}
    t.stats = stats
    t.check()
    return t


def test_exchanges(n, stats):
    for p in permutations(range(1, n + 1)):
        t = upward(p, n, stats)
        for i, d in enumerate(p, 1):
            j = i + d
            if j > n:
                continue
            expected = t.token.copy()
            expected[i], expected[j] = p[j - 1], d
            t.swap(i, j)
            assert t.token == expected
            t.swap(i, j)
            assert all(t.p[e] == x for x, e in enumerate(p, 1))
            stats["round trips"] += 1


def test_boundary(rng, samples, stats):
    for _ in range(samples):
        q = rng.randrange(2, 7)
        m = 26 * q
        t = Exchange(m, q, rng, stats)
        for y in [*range(1, q), *range(m - q + 1, m + 1)]:
            a = t.token[y]
            if a > t.s:
                continue
            e = rng.randint(q, 3 * q)
            if e <= a + q - 1 and e >= a:
                continue
            x = y + e if y < q else y - e
            # Reassign the short tokens to the same maxima to generate
            # the input. Only the subsequent outside exchange is tested.
            old = t.token[x]
            if old > t.s:
                continue
            t.p[old], t.p[e] = t.p[e], t.p[old]
            t.check()
            t.outside(x, y)


def test_overlap(sign, stats):
    # Two disjoint classes modulo 32 and 33 meet just outside I.
    # Both groups are in position to exchange at the same label.
    m, q = 1031, 4
    s = m - q
    e, h = 128, 33
    y = 1 if sign == 1 else m
    x, w = y + sign * e, y + sign * h
    p = {y: 141, x: e, w: h}
    for d in (32, 64, 96):
        p[x + sign * d] = d
    for d in (66, 99):
        p[w + sign * d] = d
    if sign == -1:
        # Put an obstructing path just behind the target on the right.
        p[x + h] = e - h
        p[x + h - (e - h)] = 21
    free = set(range(1, m + 1)) - set(p.values())
    for i in range(1, m + 1):
        if i not in p:
            d = max(free)
            free.remove(d)
            p[i] = d
    t = upward([p[i] for i in range(1, m + 1)], s, stats)
    t.outside(w, y)
    t.outside(x, y)
    t.swap(x, x + sign * h)
    assert all(t.token[x + sign * d] == d for d in (32, 64, 96, h))
    assert t.token[y] == e
    stats["overlaps"] += 1


def step(a, u, v):
    assert 1 <= u < len(a) and 1 <= v < len(a)
    assert abs(u - v) in (a[u], a[v])
    a[u], a[v] = a[v], a[u]


def insert_at_break(a, group, v, d, h, previous, later, stats):
    # previous and later contain the forward moves on either side of
    # this break. a[v] stands for a displaced token, set to h here.
    a = a.copy()
    a[v] = h
    w = v + d
    if w + h >= len(a):
        step(a, v, v - h)
        for x, y in reversed(previous):
            step(a, x, y)
        for e in group:
            step(a, v + e, v)
            step(a, v, v - e)
        c, sign, branch = v, -1, "reflect"
    elif all(v + h not in pair for pair in previous):
        step(a, v, v + h)
        for x, y in reversed(previous):
            step(a, x, y)
        c, sign, branch = v, 1, "backward"
    else:
        step(a, w, v)
        step(a, w, w + h)
        step(a, v, w)
        for x, y in later:
            step(a, x, y)
        c, sign, branch = w, 1, "forward"
    assert all(a[c + sign * e] == e for e in (*group, h))
    stats[branch] += 1


def centers(k, group, stats):
    b, g = max(group), gcd(*group)
    length = 8 * k
    # Independently find the components of the positive center graph.
    free = set(range(1, length - b + 1))
    while free:
        start = free.pop()
        q = [start]
        for x in q:
            for d in group:
                for y in (x - d, x + d):
                    if y in free:
                        q.append(y)
                        free.remove(y)
        reached = set(q).union(x + b for x in q)
        expected = {x for x in range(1, length + 1) if (x - start) % g == 0}
        assert reached == expected
        stats["residues"] += 1
    for v in range(1, length - b + 1):
        for d in group:
            w = v + d
            if w + b > length:
                continue
            a = list(range(k + 1, length + k + 2))
            for e in group:
                a[v + e] = e
            moves = []
            for e in sorted(group - {d}, reverse=True):
                moves += [(v + e, v), (w, v), (w, w + e), (v, w)]
            moves.append((w, w + d))
            before = a.copy()
            seen = set()
            for i, (x, y) in enumerate(moves):
                if i % 4 == 0:
                    assert a[w] == d and a[v] > k
                    seen.add(a[v])
                    for h in range(1, k + 1):
                        if h not in group:
                            insert_at_break(a, group, v, d, h, moves[:i],
                                            moves[i:], stats)
                step(a, x, y)
            seen.add(a[w])
            assert all(a[w + e] == e for e in group)
            assert all(j <= k or j == value or j in seen
                       for j, value in zip(before, a))
            stats["shifts"] += 1


def count_products(rng, samples, stats):
    primes = [11, 13, 17, 19]
    l = len(primes)
    p = 20
    # Scale all the weights to integers. Include repeated spacings,
    # keeping their sum of reciprocals below one for the prefix bound.
    k = 2000
    unit = lcm(*range(1, k + 1)) * p
    inv = [0] + [unit // n for n in range(1, k + 1)]
    for _ in range(samples):
        cover = [0] * (k + 1)
        for _ in range(rng.randint(2, 40)):
            g = rng.randint(40, 100)
            for n in range(g, k + 1, g):
                cover[n] += 1
        x = rng.randint(1, k // (p * p))
        left = right = divisors = smaller = 0
        balance = [0, 0, 0]
        for n in range(1, k + 1):
            w = sum(n % b == 0 for b in primes)
            v = x * inv[n]
            weight = min(unit, v)
            once = min(unit, p * v)
            twice = min(unit, p * p * v)
            if not cover[n]:
                if n * p * p <= k:
                    left += l * (l - 1) * weight
                divisors += w * weight
                smaller += min(unit, v // p)
                right += 2 * (l - 1) * w * once
            elif cover[n] >= 2:
                right += w * (w - 1) * twice
            for i, a in enumerate((weight, once, twice)):
                balance[i] += (1 - cover[n]) * a
        assert min(balance) >= 0
        assert left <= right and divisors <= 2 * l * smaller
        stats["counts"] += 1

    # Check the exponents for 1000 doublings, without rounding.
    h, b = 256, 2
    for _ in range(1000):
        assert b + 28 <= h // 4
        assert b + 56 == 58 * (h // 256)
        h *= 2
        b = 2 * (b + 28)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--length", type=int, default=7)
    parser.add_argument("--bound", type=int, default=6)
    parser.add_argument("--samples", type=int, default=200)
    args = parser.parse_args()
    stats = Counter()
    rng = Random(90413)
    test_exchanges(args.length, stats)
    test_boundary(rng, args.samples, stats)
    for sign in (-1, 1):
        test_overlap(sign, stats)
    print(dict(stats), flush=True)
    stats = Counter()
    for size in range(1, args.bound + 1):
        for group in combinations(range(1, args.bound + 1), size):
            centers(args.bound, set(group), stats)
    count_products(rng, args.samples, stats)
    print(dict(stats))


if __name__ == "__main__":
    main()
