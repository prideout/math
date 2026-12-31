# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Test the recursive branch construction and its seven-slide step.

Use small fixed primes for the recursive splits and random prime triples
for the base cases. A direct test of the resulting tree follows each
slide. This exercises the construction, not the asymptotic prime bounds.
"""

import argparse
import random
from collections import Counter
from math import prod

from check_branches import apply, branch, partition

# eta = 1/20, J = 40. We use integers throughout.
J = 40
PRIMES = (13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
          73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131)
GADGET = [(1, 1), (2, 1), (1, 2), (3, 1), (2, 2), (4, 3), (1, 0)]


def base(p, h, forbidden, rng):
    for _ in range(200):
        factors = rng.sample(PRIMES, 3)
        if min(p, h - p) < 4 * prod(factors):
            continue
        moves = list(branch(p, h, factors))
        used = {h} | {x for x, _ in moves}
        if not used & forbidden:
            return used, moves
    raise ValueError("no base construction found")


def trip(m, u, v, q, r, blocked, rng):
    """Return the two increments, intermediate labels and slides."""
    down = 2 * (v - u) < m
    if down:
        assert u == m
        lo, hi = (m + 7) // 8, m // 4
        rem = (-u - v) % r
    else:
        lo = (5 * (v - u) - m + 5 * J - 1) // (5 * J)
        hi = (10 * (v - u) - m) // (10 * J)
        rem = (v - u) * pow(J, -1, r) % r
    lo += -lo % q
    first = lo + q * ((rem - lo) * pow(q, -1, r) % r)
    for _ in range(200):
        x = rng.randrange(first, hi + 1, q * r)
        if down:
            y = u + v + x
            mid = [u + x]
            moves = [(u, x), (u + x, v)]
        else:
            y = v - u - J * x
            mid = [u + i * x for i in range(1, J + 1)]
            if any(J * z == j * v for j, z in enumerate(mid, 1)):
                continue
            moves = [(u + i * x, x) for i in range(J)] + [(mid[-1], y)]
        assert x % q == y % r == 0
        assert 0 < min(x, y) and max(x, y) <= 3 * m
        used = {x, y, *mid}
        if len(used) == len(mid) + 2 and not used & blocked:
            return (x, y), used, moves
    raise ValueError("no trip found")


def build(n, p, h, forbidden, rng, depth, counts):
    assert 8 * J * 20 * p >= n and 20 * (h - p) >= n and h <= n
    assert not forbidden & {p, h}
    if not depth:
        return base(p, h, forbidden, rng)
    q, r = rng.sample(PRIMES[10:], 2)
    for _ in range(200):
        m = q * r * rng.randrange((n + 20 * q * r - 1) // (20 * q * r),
                                   101 * n // (2000 * q * r) + 1)
        reserved = {j * m for j in range(1, 8)}
        if not reserved & (forbidden | {p, h}):
            break
    else:
        raise ValueError("no common multiple found")
    reserved.update((p, h))
    tasks = []
    trips = []
    for u, v in [(m, p), (p, h)]:
        coins, used, moves = trip(m, u, v, q, r, forbidden | reserved, rng)
        counts["trips"] += 1
        counts["short"] += len(moves) == 2
        tasks.extend(zip((q, r), coins))
        reserved.update(used)
        trips.extend(moves)
    moves = []
    for prime, x in tasks:
        blocked = (forbidden | reserved) - {x, 4 * m}
        local = {b // prime for b in blocked if b % prime == 0}
        labels, steps = build(n // prime, x // prime, 4 * m // prime,
                              local, rng, depth - 1, counts)
        labels = {prime * z for z in labels}
        assert labels & reserved == {x, 4 * m}
        assert not labels & forbidden
        reserved.update(labels)
        moves.extend((prime * d, prime * z) for d, z in steps)
    moves.extend((m * d, m * z) for d, z in GADGET)
    return reserved, moves + trips


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cases", type=int, default=4)
    parser.add_argument("--depth", type=int, choices=(1, 2), default=2)
    args = parser.parse_args()
    rng = random.Random(13)
    counts = Counter()
    for i in range(args.cases):
        n = 10**17 + rng.randrange(10**10)
        p = n // (100 if i % 2 else 4)
        h = n * 9 // 10
        forbidden = {0, n, *rng.sample(range(1, 10**12), 100)}
        used, steps = build(n, p, h, forbidden, rng, args.depth, counts)
        assert not used & forbidden
        assert all({d, z, d + z} <= used | {0} for d, z in steps)
        assert all(d != h for d, _ in steps)
        tree = {}
        undo = apply(n, tree, steps, counts)
        parts = partition(n, tree, [h])
        assert parts[p] == parts[h]
        apply(n, tree, undo, counts)
        assert not tree
    print(f"{args.cases} branches, {counts['trips']} trips, "
          f"{counts['short']} using subtraction, "
          f"{counts['slides']} slides checked including undo")


if __name__ == "__main__":
    main()
