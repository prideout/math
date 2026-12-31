# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Grow the sorted suffix of an upward staircase, checking each slide.

A word of length m gives tokens at labels 1,...,m. The first and last
fixed labels used are 0 and m+s. The end of every pair of slides is
upward, but we check the intermediate trees without that assumption.
"""

import argparse
from collections import Counter
from functools import cache
from random import Random

from check_middle_tokens import Tree


class Plan:
    """Exchange positions in an upward word. Indices here start at 0."""

    def __init__(self, p, s):
        self.a = list(p)
        self.s = s
        self.moves = []

    def swap(self, x, y):
        a = self.a
        assert 0 <= x < y < len(a) and y - x in (a[x], a[y])
        assert y + 1 + a[x] <= len(a) + self.s
        self.moves.append((x, y))
        a[x], a[y] = a[y], a[x]

    def unit(self, dest):
        i = self.a.index(1)
        while i != dest:
            j = i + (1 if i < dest else -1)
            self.swap(min(i, j), max(i, j))
            i = j

    def jump(self, x, y):
        # In the list without 1 move 2 to the other end of [x,y].
        assert y - x in (1, 2)
        self.unit(y if y == x + 1 else y + 1)
        self.swap(x, x + 2)

    def front(self, c):
        """For s>=4, start in decreasing order, bring c and 1 forward."""
        n = len(self.a)
        i = n - 2
        if c == 2:
            while i:
                self.jump(i - 1, i)
                i -= 1
        else:
            j = n - c
            while i > j + 1:
                self.jump(i - 1, i)
                i -= 1
            while i > 1:
                self.jump(i - 2, i)
                self.jump(i - 2, i - 1)
                i -= 1
            while i < n - 2:
                self.jump(i, i + 1)
                i += 1
        self.unit(1)

    def apply(self, k, c, reverse=False):
        offset = len(self.a) - k
        moves = prepare(k, c, self.s)
        for x, y in reversed(moves) if reverse else moves:
            self.swap(offset + x, offset + y)

    def sort(self):
        a = self.a
        n = len(a)
        self.unit(n - 1)
        for k in range(1, n):
            # First position of the suffix is y. Its predecessor is y-1.
            y = n - k
            t = k + 1
            x = a.index(t)
            while x + t < y:
                self.swap(x, x + t)
                x += t
            if x == y - 1:
                continue
            c = y - x
            if c < t:
                self.apply(k, c)
                self.swap(x, y)
                self.swap(y, y + 1)
            else:
                self.unit(y)
            self.swap(x, y)
            self.unit(y - 1)
            if c < t:
                self.swap(y - 1, y)
                self.apply(k + 1, c, reverse=True)
            else:
                self.unit(n - 1)
            assert a[y - 1:] == list(range(t, 0, -1))
        assert a == list(range(n, 0, -1))


@cache
def prepare(n, c, s):
    """From decreasing order to [c,1,remaining in decreasing order]."""
    desc = list(range(n, 0, -1))
    target = [c, 1] + [e for e in desc if e not in (1, c)]
    if s == 3:
        p = Plan(target, s)
        p.sort()
        return tuple(reversed(p.moves))
    p = Plan(desc, s)
    p.front(c)
    assert p.a == target
    assert len(p.moves) <= 12 * n
    return tuple(p.moves)


class Upward(Tree):
    def __init__(self, word, s, stats):
        self.m = len(word)
        self.s = s
        self.p = {d: x for x, d in enumerate(word, 1)}
        self.stats = stats
        self.check()

    def replay(self, moves):
        for i, j in moves:
            x, y = i + 1, j + 1
            d = y - x
            left, right = self.token[x], self.token[y]
            if left == d:
                if right < d:
                    self.stats["smaller on right"] += 1
                self.slide(right, x)
                self.slide(d, y)
            else:
                assert right == d
                self.slide(d, x)
                self.slide(left, y)
            assert self.token[x] == right and self.token[y] == left
        assert all(self.p[d] == self.m + 1 - d for d in self.p)


def words(m, s):
    def gen(i, unused):
        if not i:
            yield ()
        for d in unused:
            if i + d <= m + s:
                for p in gen(i - 1, unused - {d}):
                    yield p + (d,)

    return gen(m, set(range(1, m + 1)))


def sample(m, s, rng):
    p = []
    free = set(range(1, m + 1))
    for i in range(m, 0, -1):
        d = rng.choice([e for e in free if i + e <= m + s])
        p.append(d)
        free.remove(d)
    return p[::-1]


def test(p, s, stats):
    plan = Plan(p, s)
    plan.sort()
    Upward(p, s, stats).replay(plan.moves)
    stats["trees"] += 1
    stats["max"] = max(stats["max"], 2 * len(plan.moves))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--exhaustive", type=int, default=8)
    parser.add_argument("--samples", type=int, default=40)
    parser.add_argument("--max-m", type=int, default=80)
    args = parser.parse_args()
    rng = Random(72901)
    for s in (3, 4):
        stats = Counter()
        for m in range(1, args.exhaustive + 1):
            for p in words(m, s):
                test(p, s, stats)
        print("exhaustive", s, dict(stats), flush=True)
        stats = Counter()
        limit = min(args.max_m, 15) if s == 3 else args.max_m
        for _ in range(args.samples):
            m = rng.randrange(max(1, limit // 2), limit + 1)
            test(sample(m, s, rng), s, stats)
        print("sample", s, dict(stats), flush=True)


if __name__ == "__main__":
    main()
