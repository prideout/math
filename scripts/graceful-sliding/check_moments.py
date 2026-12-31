# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Exercise the two cubes in the degree theorem for graceful sliding."""

import argparse
from collections import Counter, defaultdict
from itertools import product
from random import Random

from check_arms import parts


def labels(edges):
    return {v for i, a in edges.items() for v in (a, a + i)}


def check_union(n, long, cube):
    c = parts(n, long)
    components = len({c.root(x) for x in labels(long)})
    for i, pair in cube.items():
        for a in pair:
            assert 0 <= a <= n - i and c.link(a, a + i)
    return components


def isolated(long):
    count = Counter(x for i, a in long.items() for x in (a, a + i))
    return {
        i: a for i, a in long.items() if count[a] == count[a + i] == 1
    }


def switches(n, long, cube, d):
    """Return replacements on disjoint sets of lengths."""
    incident = defaultdict(set)
    for i, a in long.items():
        for x in a, a + i:
            incident[x].add(i)
    singles = isolated(long)
    blocked = labels(singles)
    for i, pair in cube.items():
        for a in pair:
            blocked.update((a, a + i))
    early = {i: a for i, a in long.items() if n - i < 560 * d}
    avoid = labels(early) | blocked
    used = set(singles)
    groups = []
    for _ in range(d):
        i = next(
            n - j for j in range(970 * d, 1000 * d) if n - j not in used
        )
        a = next(
            x for x in range(n - i + 1)
            if x not in avoid and x + i not in avoid
            and len(incident.get(x, ())) + len(incident.get(x + i, ())) <= 8
        )
        group = {i: a}
        blocked.update((a, a + i))
        for h in sorted((incident[a] | incident[a + i]) - {i}):
            b = next(
                x for x in range(n - h + 1)
                if x not in blocked and x + h not in blocked
                and (not incident.get(x) or not incident.get(x + h))
            )
            group[h] = b
            blocked.update((b, b + h))
        assert used.isdisjoint(group) and len(group) <= 9
        assert max(group) <= n - 560 * d
        used.update(group)
        avoid.update(labels(group) | labels({h: long[h] for h in group}))
        groups.append(group)
    return groups


def vary(n, long, cube, d):
    """Examine every subset at each stage, keeping the all-on corner."""
    rounds = sizes = 0
    while check_union(n, long, cube) < 12 * d:
        singles = isolated(long)
        groups = switches(n, long, cube, d)
        sizes = max(sizes, *map(len, groups))
        for bits in product((0, 1), repeat=d):
            changed = long.copy()
            for bit, group in zip(bits, groups):
                if bit:
                    changed.update(group)
            check_union(n, changed, cube)
            new = isolated(changed)
            assert singles.items() <= new.items()
            assert len(new) >= len(singles) + sum(bits)
        long = changed
        rounds += 1
        assert rounds <= 12
    return long, rounds, sizes


def expand(n, long, cube):
    c = parts(n, long)
    taken = {
        c.root(x)
        for i, pair in cube.items() for a in pair for x in (a, a + i)
    }
    extra = {}
    for i in cube:
        b = next(
            x for x in range(n - i + 1)
            if c.root(x) not in taken and c.root(x + i) not in taken
            and c.root(x) != c.root(x + i)
        )
        taken.update((c.root(b), c.root(b + i)))
        extra[i] = b
    return extra


def complete(n, long, original, extra):
    """Make the choices parallel, then seek a common completion greedily."""
    t = len(long)
    edges = long | original
    blocked = labels(original) | labels(extra)
    for i, a in original.items():
        b = extra[i]
        for x, y in ((a, b), (a + i, b + i)):
            for z in range(t, n - t + 1):
                h, k = abs(x - z), abs(y - z)
                if z in blocked or h == k or h in edges or k in edges:
                    continue
                blocked.add(z)
                edges[h] = min(x, z)
                edges[k] = min(y, z)
                break
            else:
                raise AssertionError("No path")
    assert len(edges) == t + 5 * len(original)
    c = parts(n, edges)
    rng = Random(17)
    for i in range(n - t, 0, -1):
        if i in edges:
            continue
        count = n - i + 1
        start = rng.randrange(count)
        for step in range(count):
            x = (start + step) % count
            if c.link(x, x + i):
                edges[i] = x
                break
        else:
            raise AssertionError("Greedy completion failed")
    assert len(edges) == n
    return edges


def example(d, kind, rng):
    """Use stars, two centers, and a tree with several high-degree vertices."""
    t = 1000 * d
    n = 3 * t
    long = {n: 0}
    occupied = set()
    for j in range(1, t):
        if kind == 0:
            a = 0
        elif kind == 1:
            a = rng.choice((0, j))
        else:
            # Begin at left endpoints of odd depth or at 0.
            a = j if j % 2 else rng.choice((0, 0, 1))
            if a == 1 and j > 2:
                a = rng.choice(range(1, j, 2))
            if a != j and n - j + a in occupied:
                a = 0
        long[n - j] = a
        occupied.add(n - j + a)
    cube = {}
    if kind == 0 and d >= 2:
        # Along the path the two lengths alternate.
        cube = {13: (t, t + 2), 11: (t + 2, t + 4)}
    c = parts(n, long)
    for i in range(n - t, n - t - d + len(cube), -1):
        ends = []
        count = n - i + 1
        start = rng.randrange(count)
        for step in range(count):
            a = (start + step) % count
            if c.link(a, a + i):
                ends.append(a)
            if len(ends) == 2:
                break
        assert len(ends) == 2
        cube[i] = tuple(ends)
    assert len(cube) == d and check_union(n, long, cube) == 1
    rich, rounds, size = vary(n, long, cube, d)
    extra = expand(n, rich, cube)
    for choices in product(*cube.values()):
        original = dict(zip(cube, choices))
        full = complete(n, rich, original, extra)
        for switch in product((0, 1), repeat=d):
            corner = full.copy()
            for bit, i in zip(switch, cube):
                if bit:
                    corner[i] = extra[i]
            parts(n, corner)
    print(
        f"N={n}, example {kind}, {rounds * 2**d} long forests, "
        f"largest group {size}, {4**d} completed corners",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degree", nargs="?", type=int, default=3)
    args = parser.parse_args()
    if args.degree < 1:
        parser.error("The degree must be positive.")
    rng = Random(20261230)
    for kind in range(3):
        example(args.degree, kind, rng)
