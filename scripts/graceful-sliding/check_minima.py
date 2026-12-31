# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the local minimum argument at both small and large scales.

Enumerate forests missing 1 and check the score for each step toward
a star. Then lift actual locks with many different displacements. At
these sizes we can find suitable sets of increments by direct search.
With --jumps, merge two pairs of paths and enlarge each set at
geometrically increasing stops. These examples test the slides. The
asymptotic estimates for finding the sets are proved separately.
"""

import argparse
import math
import random
from collections import deque

from check_small import is_forest


def forests(n):
    """Yield lower endpoints for lengths 2..n, and the side missing 0."""
    def generate(word, d):
        if d == 1:
            yield (), [i for i, part in enumerate(word) if part]
            return
        for p, (a, b) in enumerate(zip(word, word[d:])):
            if a == b:
                continue
            child = word.replace(bytes([max(a, b)]), bytes([min(a, b)]))
            for rest, side in generate(child, d - 1):
                yield rest + (p,), side

    yield from generate(bytes(range(n + 1)), n)


def score(forest):
    upper = {p + i for i, p in enumerate(forest, 2)}
    pairs = sum(a == 1 and b == 0 for a, b in zip(forest, forest[1:]))
    assert pairs <= 1
    return len(forest) - len(upper) - pairs


def check(n):
    count = gained = 0
    for forest, side in forests(n):
        count += 1
        if not any(forest):
            continue
        if side == [1]:
            d = max(i for i, p in enumerate(forest, 2) if p)
            new = 1
        else:
            d = min(set(side) - {1})
            new = 0
        assert forest[d - 2] != 0
        other = forest[:d - 2] + (new,) + forest[d - 1:]
        assert is_forest(n + 1, ((p, p + i) for i, p in enumerate(other, 2)))
        assert score(other) <= score(forest)
        gained += score(other) < score(forest)
    print(f"{n+1} vertices, {count} forests, {gained} strict decreases")


def example(n, seed, jumps=False):
    """Make singleton ends 1 and w. The missing lengths are 1 and d."""
    rng = random.Random(seed)
    d = 9
    w = 9 * n // 10
    f = {k: k for k in range(2, n + 1) if k != d}
    # Move the upper endpoint of length w to w+d to attach d.
    # Make a chain of displacements, ending by attaching its first label.
    f[w] = w + d
    base = 114 if jumps else 14
    if jumps:
        assert n >= 32768
        # These two short chains make paths started at different
        # primes meet after just two steps, at labels 51 and 69.
        f.update({32: 38, 38: 70, 40: 58, 58: 98})
    k = base
    while k < w - 2 * base - 12:
        f[k] = k + rng.randint(2, 7)
        k = f[k]
    f[k] = k + base
    length = {x: k for k, x in f.items()}
    blocked = {k + base, w + d, w - d, w + 1}
    if jumps:
        blocked.update([32, 40, 70, 98, base])
    original = {k: x - k for k, x in f.items()}
    original.update({1: w, d: 1})
    current = original.copy()
    moves = []

    def verify():
        assert len(current) == n
        assert all(0 <= p <= n - k for k, p in current.items())
        assert is_forest(n + 1, ((p + k, p) for k, p in current.items()))

    def slide(k, p):
        assert p != current[k]
        moves.append((k, current[k]))
        current[k] = p
        verify()

    verify()
    for k, p in [(1, 0), (1, 1), (d, w - d), (d, w)]:
        test = {**original, k: p}
        assert not is_forest(n + 1, ((a + j, a) for j, a in test.items()))

    # Reserve an auxiliary stop q on each side. Both the small-target
    # reversal and the large-target attachment are used.
    s = n // 9
    q, r = n // 4, n // 3
    x = f[q - 1]
    y = x + q - 1
    u = x + length[y]
    h = f[w - r]
    reserved = [s, s + 1, q, r, x, y, u, h]
    assert x != q and len(set(reserved)) == len(reserved)
    assert not blocked.intersection(reserved)
    free = set(range(15, n)) - {w} - set(reserved) - blocked

    def start():
        """Use a finite search for a branch with primitive increments."""
        for p in sorted(free):
            bank = [p]
            for _ in range(18):
                z = bank[-1]
                candidates = [a for a in bank if length[z] + a in free]
                if not candidates:
                    break
                bank.append(length[z] + min(candidates))
            if (bank[-1] < s - 40 and len(bank) == 19
                    and math.gcd(*(a - p for a in bank)) == 1):
                for a, b in zip(bank, bank[1:]):
                    slide(length[a], b - length[a])
                free.difference_update(bank)
                return bank
        raise AssertionError("No starting branch found")

    # Reserve the second pair of paths and their first two joint steps.
    pending = {23, 29, 46, 58, 69, 92, 121}

    def merge(a, b, end):
        bank = [a, b, 2 * a, 2 * b, end]
        assert set(bank) <= free
        for p in (a, b):
            assert length[p] + p == 2 * p and length[2 * p] + p == end
            slide(length[p], p)
            slide(length[2 * p], p)
        free.difference_update(bank)
        # After the merger we may use either starting increment.
        for p in (a, b):
            label = bank[-1]
            assert length[label] + p in free
            slide(length[label], p)
            bank.append(length[label] + p)
            free.remove(bank[-1])
        while bank[-1] < 550:
            label = bank[-1]
            p = next(p for p in sorted(bank)
                     if length[label] + p in free
                     and length[label] + p not in pending)
            slide(length[label], p)
            bank.append(length[label] + p)
            free.remove(bank[-1])
        high = [p for p in bank if p >= 120]
        assert math.gcd(*(a - high[0] for a in high)) == 1
        return high

    long_jumps = []

    def grow(bank, stops):
        start = bank[-1]
        threshold = max(bank)
        if jumps:
            # Visit intermediate labels at increasing scales.
            v = 2600
            while v * 5 < 4 * s:
                while v not in free:
                    v += 1
                stops.append(v)
                v = 3 * v // 2
        for goal in sorted(stops):
            queue = deque([start])
            previous = {start: None}
            while goal not in previous and queue:
                a = queue.popleft()
                for inc in bank:
                    b = length[a] + inc
                    if b > goal or b in previous or (b != goal and b not in free):
                        continue
                    previous[b] = a
                    queue.append(b)
            assert goal in previous, (start, goal)
            path = []
            x = goal
            while x != start:
                a = previous[x]
                path.append((length[a], x - length[a]))
                free.discard(x)
                x = a
            for move in reversed(path):
                slide(*move)
                if move[1] > threshold:
                    long_jumps.append(move[1])
            if jumps:
                bank.append(goal)
            start = goal

    if jumps:
        first, second = merge(17, 19, 51), merge(23, 29, 69)
    else:
        first, second = start(), start()
    grow(first, [s, q, y])
    slide(q - 1, x)
    slide(length[y], x)
    slide(q - 1, 1)
    grow(second, [s + 1, r, h])
    slide(w - r, r)
    undo = moves.copy()
    slide(1, s)
    slide(d, w - d)
    slide(1, 0)
    for step in reversed(undo):
        slide(*step)
    assert current == {**original, 1: 0, d: w - d}
    extra = ""
    if jumps:
        assert long_jumps
        extra = f", {len(long_jumps)} long jumps, maximum {max(long_jumps)}"
    print(f"{n+1} vertices, seed {seed}, ends 1 and {w}, "
          f"{len(moves)} slides{extra}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=11)
    parser.add_argument("--last-label", type=int)
    parser.add_argument("--examples", type=int, default=3)
    parser.add_argument("--jumps", action="store_true",
                        help="merge prime paths and use earlier stops for jumps")
    args = parser.parse_args()
    if args.last_label is None:
        args.last_label = 65536 if args.jumps else 8192
    if args.jumps and args.last_label < 32768:
        parser.error("--jumps requires --last-label >= 32768")
    for last in range(2, args.max_vertices):
        check(last)
    for trial in range(args.examples):
        example(args.last_label, trial, args.jumps)

