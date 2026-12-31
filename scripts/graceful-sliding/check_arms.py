# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Exercise the lifts for lengths 1 and 6 with 11 pairs of paths.

Construct all 22 paths, check their coverage for every target, and
test an exchange between two singleton ends. The --six case tests
two exchanges through a forest with no length-6 completion.
Rebuild the tree after every slide. This tests explicit paths,
independent of the asymptotic sampling argument.
"""

import argparse
import random
from itertools import pairwise
from math import gcd


class Components:
    def __init__(self, n):
        self.parent = list(range(n + 1))

    def root(self, x):
        p = self.parent
        while p[x] != x:
            p[x] = p[p[x]]
            x = p[x]
        return x

    def link(self, a, b):
        x, y = self.root(a), self.root(b)
        if x == y:
            return False
        self.parent[x] = y
        return True


def parts(n, edges):
    c = Components(n)
    for d, x in edges.items():
        assert d > 0 and 0 <= x <= n - d
        assert c.link(x, x + d)
    return c


def plan(s, rng, ends, d, *, q=1, extra=()):
    """Use one or two progressions to serve a block on each tip side."""
    assert q in (1, 6)
    n = s * s if q == 1 else s * s - 1
    center = s * s // 2
    used = {1, q, d, n, *extra}
    if q == 6:
        used.update(range(1, n, 6))
        used.update(range(5, n, 6))
    # Keep both ends free for the longest edges of the completion.
    blocked = {center, *ends, *range(s), *range(n - s + 1, n + 1)}
    if q == 6:
        blocked.update(range(1, n, 6))
        blocked.update(range(2, n, 6))
    paths = []
    for j in range(22):
        start = center - 11 * s + j * s + (j >= 11)
        block = range(start, start + s)
        tip = n // 3 + j
        lengths = range(j + 2, n * 5 // 8 + 1, s)
        if q == 6:
            # Shifts differing by 3 cannot both hit residues 1 and 2.
            block = [x for x in block if x % 6 not in {1, 2}]
            tip = s * s // 3 + 6 * j
            lengths = [h for i in (12 + 6 * j, 15 + 6 * j)
                       for h in range(i, n * 5 // 8 + 1, s)]
        assert used.isdisjoint(lengths)
        assert blocked.isdisjoint(block) and tip not in blocked
        used.update(lengths)
        blocked.update(block)
        blocked.add(tip)
        paths.append((lengths, block, tip))

    # Choose all edges realizing the progressions before inserting links.
    chains = []
    for lengths, block, tip in paths:
        steps = []
        for h in lengths:
            for _ in range(1000):
                x = rng.randrange(n + 1 - h)
                if x not in blocked and x + h not in blocked:
                    break
            else:
                raise ValueError("no fresh edge found")
            blocked.update((x, x + h))
            steps.append((x, x + h))
        steps.extend((r,) for r in block)
        steps.append((tip,))
        chains.append(steps)

    arms = []
    for steps in chains:
        path = [center]
        for step in steps:
            for _ in range(50 if q == 6 else 1000):
                x = rng.randrange(1, n)
                a, b = abs(path[-1] - x), abs(x - step[0])
                if x not in blocked and a != b and {a, b}.isdisjoint(used):
                    used.update((a, b))
                    blocked.add(x)
                    path.append(x)
                    break
            else:
                # Some residue pairs require two internal vertices.
                for _ in range(20000):
                    x, y = rng.randrange(1, n), rng.randrange(1, n)
                    if x in blocked or y in blocked or x == y:
                        continue
                    keys = {abs(path[-1] - x), abs(x - y), abs(y - step[0])}
                    if len(keys) == 3 and keys.isdisjoint(used):
                        used.update(keys)
                        blocked.update((x, y))
                        path.extend((x, y))
                        break
                else:
                    raise ValueError("no fresh connector found")
            path.extend(step)
        arms.append(path)
    return arms


def certify(n, arms, q=1):
    """Read off the possible targets directly, including both signs."""
    seen = {arms[0][0]}
    placed = {}
    for i, path in enumerate(arms):
        if i % 2:
            assert arms[i - 1][-1] + q == path[-1]
        assert path[0] == arms[0][0]
        reachable = 0
        later = 0
        for x, y in reversed(list(pairwise(path))):
            h = abs(x - y)
            assert y not in seen and 2 <= h < n and h not in placed
            seen.add(y)
            placed[h] = min(x, y)
            later |= 1 << y
            reachable |= later << h | later >> h
        full = (1 << (n + 1)) - 1
        assert reachable & full == full
    assert len(arms) == 22
    return placed


def complete(n, placed, ends, d, rng, q=1):
    """Finish the hub while avoiding the prescribed end labels."""
    c = parts(n, placed)
    edges = dict(placed)

    def priority(h):
        # Only residues 0 and 3 can carry length 3 mod 6 within the
        # hub. Use them while enough such vertices are available.
        if h > n // 2:
            return (True, h)
        return (False, h % 6 == 3, h % 6 != 0, h)

    lengths = range(n, 1, -1)
    if q == 6:
        lengths = sorted(lengths, key=priority, reverse=True)
    for h in lengths:
        if h in (d, q) or h in edges:
            continue
        count = n - h + 1
        start = rng.randrange(count)
        step = rng.randrange(1, count + 1)
        while gcd(step, count) > 1:
            step -= 1
        for offset in range(count):
            x = (start + step * offset) % count
            if x not in ends and x + h not in ends and c.link(x, x + h):
                edges[h] = x
                break
        else:
            raise ValueError(f"failed to complete at length {h}")
    assert len(edges) == n - 2
    return edges


def match(path, z):
    earlier = set()
    for x, r in pairwise(path):
        earlier.add(abs(x - r))
        h = abs(z - r)
        if h in earlier:
            return h, min(z, r)
    raise AssertionError(z)


def exercise(s, seed):
    assert s >= 256 and s % 2 == 0
    n = s * s
    rng = random.Random(seed)
    d = rng.randrange(24, s)
    u = rng.randrange(n // 10, n // 5)
    v = rng.randrange(4 * n // 5, 9 * n // 10)
    arms = plan(s, rng, {u, v}, d)
    placed = certify(n, arms)
    forest = complete(n, placed, {u, v}, d, rng)
    # The two positions of d attach different ends. No unit edge
    # joins the ends, so there is no common unit completion.
    tree = {**forest, d: u, 1: v - 1}
    goal = {**forest, d: v - d, 1: u - 1}
    parts(n, tree)
    parts(n, goal)

    # Every path hangs by its first edge, even with subtrees present.
    loose = forest.copy()
    for path in arms:
        del loose[abs(path[1] - path[0])]
    c = parts(n, loose)
    protected = {c.root(x) for x in (u, u + d, v - d, v, v - 1, u - 1)}
    for a, b in zip(arms[::2], arms[1::2]):
        if c.root(a[1]) not in protected and c.root(b[1]) not in protected:
            break
    else:
        raise AssertionError("all pairs protected")

    def slide(h, x):
        assert tree[h] != x and len(tree) == n
        tree[h] = x
        parts(n, tree)

    first, second = match(a, u), match(b, v)
    slide(*first)
    slide(*second)
    slide(1, a[-1])
    slide(d, v - d)
    slide(1, u - 1)
    for h, _ in (second, first):
        slide(h, placed[h])
    assert tree == goal
    print(f"N={n}, {len(placed)} reserved edges, ends {u},{v}, "
          f"length {d}, seven slides verified")


def six_lift():
    """Pass between two usable forests through an unusable one."""
    s = 528
    n = s * s - 1
    d, f = s - 3, s - 9
    u, v = 6 * (n // 60) + 3, 6 * (n // 54) + 3
    rng = random.Random(1)

    # A double star spans the two residues 1 and 2 modulo 6.
    y = {1: 1}
    for x in range(7, n, 6):
        y[x - 2] = 2
        y[x] = 1
    ends = {u, v, *range(1, n, 6), *range(2, n, 6)}
    arms = plan(s, rng, {u, v}, d, q=6, extra={f})
    placed = certify(n, arms, q=6)
    common = complete(n, placed | y | {f: v}, ends, d, rng, q=6)
    middle = common | {d: u}
    c = parts(n, middle)
    assert all(c.root(i) == c.root(i - 6) for i in range(6, n + 1))
    assert c.root(1) != c.root(u) == c.root(v)

    # Discard arms carrying either position of d and f or the ends
    # of either ordinary completion of length 6.
    loose = middle.copy()
    del loose[d], loose[f]
    for path in arms:
        del loose[abs(path[1] - path[0])]
    c = parts(n, loose)
    protect = {u, v, 1, 2, u + d, v + f, 1 + d, 2 + f, u + 6, v + 6}
    roots = {c.root(x) for x in protect}
    pairs = [(a, b) for a, b in zip(arms[::2], arms[1::2])
             if c.root(a[1]) not in roots and c.root(b[1]) not in roots]
    (a, b), (p, r) = pairs[:2]
    first, second = match(a, 1), match(b, u)
    third, fourth = match(p, 2), match(r, v)
    tree = middle | {d: 1, 6: u}
    goal = middle | {f: 2, 6: v}
    parts(n, tree)

    def slide(h, x):
        assert tree[h] != x and len(tree) == n
        tree[h] = x
        parts(n, tree)

    def restore(move):
        slide(move[0], placed[move[0]])

    slide(*first)
    slide(*second)
    slide(6, a[-1])
    slide(d, u)
    restore(second)
    assert tree == middle | {6: a[-1], first[0]: first[1]}
    slide(*third)
    slide(6, p[-1])
    restore(first)
    assert tree == middle | {6: p[-1], third[0]: third[1]}
    slide(*fourth)
    slide(f, 2)
    slide(6, v)
    restore(fourth)
    restore(third)
    assert tree == goal
    print(f"N={n}, {len(placed)} reserved edges, "
          f"unusable length 6, changes at {d},{f}, 13 slides verified")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scale", type=int, default=256)
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--six", action="store_true",
                        help="test a forest with no length-6 completion")
    args = parser.parse_args()
    if args.six:
        six_lift()
        return
    for seed in range(args.trials):
        exercise(args.scale, seed)


if __name__ == "__main__":
    main()
