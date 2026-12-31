# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Test root exchanges and disjoint paths in middle growth.

Check pivots, translated walks, cycle rounding and the obstruction to using
a fixed supply of lengths. These tests concern the constructions and leave
aside the thresholds in the asymptotic growth theorem.
"""

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from random import Random


def is_tree(n, edges):
    assert len(edges) == n - 1
    w = bytes(range(n))
    for x, y in edges:
        if w[x] == w[y]:
            return False
        w = w.replace(bytes([w[x]]), bytes([w[y]]))
    return True


def toggle(tree, a, b):
    assert (a in tree) != (b in tree)
    return tree ^ {a, b}


@lru_cache(maxsize=2048)
def fundamental(n, tree, edges):
    graph = defaultdict(set)
    for a in tree:
        for b in edges:
            if b not in tree and is_tree(n, toggle(tree, a, b)):
                graph[a].add(b)
                graph[b].add(a)
    return graph


def pivot_path(n, tree, e, f, b, steps, edges):
    """Swap red e and f by repeatedly toggling with the same blue b."""
    graph = fundamental(n, tree, edges)
    assert f in graph[e]
    seen = {b: None}
    queue = [b]
    for v in queue:
        if v in (e, f):
            break
        for u in graph[v]:
            if u not in seen:
                seen[u] = v
                queue.append(u)
    else:
        raise ValueError("no path to the blue edge")
    path = []
    while v != b:
        path.append(v)
        v = seen[v]
    a = path[-1]
    other = toggle(tree, e, f)
    new = toggle(tree, a, b)
    steps.append((a, b))
    if len(path) == 1:
        steps.append((f if a == e else e, b))
    else:
        assert is_tree(n, toggle(other, a, b))
        assert pivot_path(n, new, e, f, b, steps, edges) < len(path)
        steps.append((a, b))
    return len(path)


def swaps(n):
    counts = Counter()
    edges = frozenset(combinations(range(n), 2))
    for t in combinations(sorted(edges), n - 1):
        if not is_tree(n, t):
            continue
        tree = frozenset(t)
        for e in t:
            for f in fundamental(n, tree, edges)[e]:
                for b in edges - {e, f}:
                    steps = []
                    d = pivot_path(n, tree, e, f, b, steps, edges)
                    assert len(steps) <= 2 * d
                    s = tree
                    for a, blue in steps:
                        assert blue == b
                        s = toggle(s, a, b)
                        assert is_tree(n, s)
                    assert s == toggle(tree, e, f)
                    counts[d] += 1
    print(f"{n=} exchanges={sum(counts.values())} distances={dict(counts)}")


def chain(n):
    tree = frozenset((i, i + 1) for i in range(n - 1))
    edges = tree | frozenset((i, i + 2) for i in range(n - 2))
    e, f, b = (0, 1), (0, 2), (n - 2, n - 1)
    steps = []
    d = pivot_path(n, tree, e, f, b, steps, edges)
    assert len(steps) == 2 * d
    s = tree
    for a, blue in steps:
        assert blue == b
        s = toggle(s, a, b)
        assert is_tree(n, s)
    assert s == toggle(tree, e, f)
    print(f"chain {n=} distance={d} exchanges={len(steps)}")


def used(path):
    return {abs(x - y) for x, y in zip(path, path[1:])}


def gaps(a, cap):
    j = 0
    best = (0, None, None)
    for f in a:
        while f - a[j] > cap:
            j += 1
        best = max(best, (f - a[j], f, a[j])) if f > a[j] else best
    d, f, g = best
    assert d
    return f, g


def shortcut(n, x, y, u, lo, hi, unused, stats):
    if u <= hi:
        stats["sum"] += 1
        return [u]
    v = x + y - u
    if v >= lo:
        stats["difference"] += 1
        return [v]

    # Translate the shortcut itself by a repeated difference.
    bottom = [g for g in unused if g < -lo]
    seen = {}
    for f in unused:
        if f <= n - hi:
            continue
        for g in bottom:
            d = f - g
            if d in seen:
                b = seen[d]
                stats["detour"] += 1
                return [x - g, x + d, v + d, y + d, y - b]
            seen[d] = g
    raise ValueError("no repeated difference")


def shorten(n, a, b, path, stats):
    """Shorten until all translates have multiplicity at most seven."""
    lo, hi = (0, n - n // 3) if b == a else (-min(b), n - max(b))
    while True:
        assert min(path) >= lo and max(path) <= hi
        if len(path) != len(set(path)):
            for j, x in enumerate(path):
                i = path.index(x)
                if i < j:
                    stats["loops"] += 1
                    path = path[:i] + path[j:]
                    break
            continue
        lengths = used(path)
        assert lengths <= a and len(lengths) == len(path) - 1
        shifts = b - lengths
        hits = {}
        repair = None
        for j, v in enumerate(path):
            for t in shifts:
                u = v + t
                i = hits.setdefault(u, j)
                if j - i > 6:
                    middle = shortcut(
                        n, path[i], v, u, lo, hi, a - lengths, stats
                    )
                    repair = path[:i + 1] + middle + path[j:]
                    break
            if repair:
                break
        if not repair:
            return path, shifts
        path = repair


def draw(n, radius, available, start, stats, rng):
    """Return a rainbow walk, allowing a final bin smaller than in the proof."""
    low = {t for t in available if 3 * t <= n}
    high = len(low) < len(available) / 2
    a = available - low if high else low
    supply = sorted(a)
    if high:
        cut = len(a) // 4
        b, supply = set(supply[cut:-cut]), supply[:cut]
    else:
        b = a
    x = min(start, n - start)
    walk = [x]
    while n - 2 * x > radius // 2:
        f, g = gaps(supply, n // 2 - x)
        supply.remove(f)
        supply.remove(g)
        walk.extend((x - g if high or 3 * x > n else x + f, x + f - g))
        x = walk[-1]
    walk, shifts = shorten(n, a, b, walk, stats)
    bins = defaultdict(list)
    for t in sorted(shifts):
        bins[t // (radius // 4)].append(t)
    choices = [t for group in bins.values() if len(group) >= 8 for t in group]
    t = rng.choice(choices)
    s = rng.choice([v for v in bins[t // (radius // 4)] if v != t])
    path = [walk[0]] + [u + t for u in walk] + [walk[-1] + t - s]
    if path[0] != start:
        path = [n - u for u in path]
    assert path[0] == start and 0 <= min(path) <= max(path) <= n
    assert abs(2 * path[-1] - n) <= 2 * radius
    assert used(path) <= available and len(used(path)) == len(path) - 1
    stats["upper" if high else "lower"] += 1
    return path


def routes(samples):
    rng = Random(31)
    stats = Counter()
    a = set(range(334, 501))
    for u in (500, 600, 535):
        # The difference shortcut works for u=600 at the specified labels.
        x, y = (144, 135) if u == 600 else (65, 75)
        path = [x] + shortcut(1000, x, y, u, -380, 520, a, stats) + [y]
        assert min(path) >= -380 and max(path) <= 520
        assert used(path) <= a and len(used(path)) == len(path) - 1
    assert stats["sum"] == stats["difference"] == stats["detour"] == 1
    n, radius = 200003, 12000
    longest = 0
    for _ in range(samples):
        step = rng.choice([1, 3, 5])
        width = radius // 4
        a = rng.choice([n // 3 + 1, 1, n // 2 - step * width])
        available = set(range(a, a + step * width, step))
        path = draw(n, radius, available, rng.randrange(n), stats, rng)
        longest = max(longest, len(path) - 1)
    print(f"paths={samples} {longest=} {dict(stats)}")


def round_paths(r, sources, paths):
    """Round a flow scaled by r, returning the two paths as directed edges."""
    amount = Counter()
    steps = {}
    for start, path in paths:
        v = start
        amount[-1, 2 * v] += 1
        amount[2 * v, 2 * v + 1] += 1
        for x, y, d in path:
            assert x == v
            arc = (2 * x + 1, 2 * y)
            # Parallel edges can use any one of their lengths.
            steps[arc] = d
            amount[arc] += 1
            amount[2 * y, 2 * y + 1] += 1
            v = y
        amount[2 * v + 1, -2] += 1
    cost = sum(amount[a] for a in steps)
    rounds = 0
    while True:
        graph = defaultdict(list)
        for (x, y), c in amount.items():
            assert 0 <= c <= r
            if 0 < c < r:
                graph[x].append((y, (x, y), 1))
                graph[y].append((x, (x, y), -1))
        if not graph:
            break
        assert all(len(row) >= 2 for row in graph.values())
        v = next(iter(graph))
        seen = {}
        cycle = []
        prev = None
        while v not in seen:
            seen[v] = len(cycle)
            v, arc, sign = next(e for e in graph[v] if e[1] != prev)
            cycle.append((arc, sign))
            prev = arc
        cycle = cycle[seen[v]:]
        if sum(s for a, s in cycle if a in steps) > 0:
            cycle = [(a, -s) for a, s in cycle]
        d = min(r - amount[a] if s > 0 else amount[a] for a, s in cycle)
        for a, s in cycle:
            amount[a] += s * d
        rounds += 1

    out = {a: b for (a, b), c in amount.items() if a != -1 and c}
    seen = set()
    lengths = set()
    for u in sources:
        v = 2 * u
        while v != -2:
            assert v not in seen
            seen.add(v)
            w = out[v]
            if (v, w) in steps:
                d = steps[v, w]
                assert d not in lengths
                lengths.add(d)
            v = w
    assert len(lengths) * r <= cost
    assert sum(amount[a] for a in steps) <= cost
    return rounds, len(lengths)


def flows(samples):
    rng = Random(260)
    n, radius, r = 200003, 12000, 10
    stats = Counter()
    ncycles = overlap = longest = 0
    for i in range(samples):
        def site(x):
            return x + n if abs(n - 2 * x) <= 2 * radius else x % 1009

        first = n // 3 + 1 if i % 2 else 1
        a = set(range(first, first + 6000))
        ends = [rng.randrange(n // 4), rng.randrange(n // 4) + 3 * n // 4]
        if site(ends[0]) == site(ends[1]):
            ends[-1] += 1
        sources = list(map(site, ends))
        paths = []
        counts = Counter()
        for j in range(2 * r):
            start = sources[j % 2]
            for _ in range(100):
                raw = draw(n, radius, a, ends[j % 2], stats, rng)
                route = []
                visits = {start: 0}
                for x, y in zip(raw, raw[1:]):
                    u, v = site(x), site(y)
                    if v in visits:
                        while len(route) > visits[v]:
                            del visits[route.pop()[1]]
                    else:
                        route.append((u, v, abs(x - y)))
                        visits[v] = len(route)
                    if v >= n:
                        break
                assert route[-1][1] >= n
                if sources[1 - j % 2] in visits:
                    continue
                if all(counts[v] < r - 1 for v in visits if v != start):
                    break
            else:
                raise ValueError("could not avoid saturated sites")
            counts.update(visits.keys())
            paths.append((start, route))
            a.difference_update(used(raw))
        rounds, size = round_paths(r, sources, paths)
        assert counts[sources[0]] == counts[sources[1]] == r
        overlap += sum(c >= 2 and v not in sources for v, c in counts.items())
        ncycles += rounds
        longest = max(longest, size)
    print(f"flows={samples} {ncycles=} {overlap=} {longest=}")


def blocked_example(m, l, x):
    w, u = m + 2 * l, 2 * x
    h, n = u + w, 2 * u + w
    assert x > w
    z = (set(range(u)) - {x}) | {n, n - x}
    q = set(range(u, h + 1))
    p = set(range(u + l, h - l + 1))
    t = {d: n - d for d in range(h + 1, n + 1)}
    t[n - x] = 0
    t.update({d: u for d in range(w + 1, h)})
    t[h] = x
    left = u + l
    for d in range(m + 1, w + 1):
        left -= (d - m) % 2
        t[d] = left
    assert t[w] == u
    assert all({x - d, x + d} <= z for d in range(1, w + 1))

    def verify(full=False):
        comp = list(range(n + 1))
        for d, a in t.items():
            assert 0 <= a <= n - d
            i, j = comp[a], comp[a + d]
            assert i != j
            comp = [i if k == j else k for k in comp]
        assert set(comp) == {comp[k] for k in q}
        if full:
            assert len(set(comp)) == len({comp[k] for k in p}) == len(p)

    verify(True)
    del t[w]
    verify()
    t[h - x] = x
    verify()
    t[h] = u
    verify()
    t[1] = x - 1
    verify()
    del t[h]
    verify()
    t[h - x] = u
    verify()
    t[w] = u
    verify(True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--vertices", type=int, default=5)
    parser.add_argument("--chain", type=int, default=24)
    parser.add_argument("--samples", type=int, default=250)
    parser.add_argument("--flows", type=int, default=10)
    args = parser.parse_args()
    for n in range(3, args.vertices + 1):
        swaps(n)
    chain(args.chain)
    routes(args.samples)
    flows(args.flows)
    for m in range(2, 13):
        for l in range(1, 13):
            blocked_example(m, l, m + 2 * l + 1)
