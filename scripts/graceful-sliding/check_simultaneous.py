# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Test the constructions in 'Simultaneous short leaves' on actual maxima."""

from collections import Counter
from random import Random

from check_prefix_leaves import example, maximum, parts


def complete(n, r, pos, short):
    """Extend a small prescription by trying actual edges, largest first."""
    groups = parts(n, r, pos, short)
    if not groups:
        return short
    h = max(set(range(1, r + 1)) - short.keys())
    for group in sorted(groups, key=min):
        for x in sorted(group):
            for y in (x + h, x - h):
                if 0 <= y <= n and y not in group:
                    trial = short | {h: min(x, y)}
                    result = complete(n, r, pos, trial)
                    if result:
                        return result


def slide(n, r, pos, fixed, changes):
    short = complete(n, r, pos, fixed)
    assert short and not parts(n, r, pos, short)
    for x, y in changes:
        d = abs(x - y)
        assert r < d <= n and pos.get(d, n - d) != min(x, y)
        pos[d] = min(x, y)
        assert not parts(n, r, pos, short)
    return parts(n, r, pos)


def check_leaves(n, r, pos, short, leaves):
    assert not parts(n, r, pos, short)
    degrees = Counter(t for d, x in short.items() for t in (x, x + d))
    for x in leaves:
        assert degrees[x] == 1 and n - x in pos
        assert all(x not in (p, p + d) for d, p in pos.items())


def finish(n, r, pos, rng, counts):
    groups = parts(n, r, pos)
    assert all(len(s) == 1 for s in groups)
    labels = sorted(min(s) for s in groups)
    gap = next(a for a, b in zip([-1] + labels, labels + [n + 1])
               if b - a > r)
    steps = {x: 1 if x <= gap else -1 for x in labels}

    def ends(x, h):
        return x + steps[x] * h

    free = list(range(1, r + 1))
    rng.shuffle(free)
    short = {}
    for x in sorted(labels, key=lambda x: -abs(x - gap - 1)):
        h = next(d for d in free if ends(x, d) not in steps)
        free.remove(h)
        short[h] = min(x, ends(x, h))
    check_leaves(n, r, pos, short, labels)
    counts["all leaves"] += 1

    def request(edges):
        # Each edge is an ordered pair starting at its designated leaf.
        fixed = {abs(x - y): min(x, y) for x, y in edges}
        leaves = {x for x, _ in edges}
        assert len(fixed) == len(edges) == len(leaves)
        assert all(y not in leaves for _, y in edges)
        free = set(range(1, r + 1)) - fixed.keys()
        match = {}

        def assign(x, tried):
            for h in sorted(free - tried):
                if ends(x, h) in leaves or h in tried:
                    continue
                tried.add(h)
                if h not in match or assign(match[h], tried):
                    match[h] = x
                    return True
            return False

        for x in sorted(steps.keys() - leaves):
            assert assign(x, set())
        short = {h: min(x, ends(x, h)) for h, x in match.items()}
        check_leaves(n, r, pos, short | fixed, leaves)
        counts["requested"] += 1

    for x in labels:
        for h in range(1, r + 1):
            for y in (x - h, x + h):
                if 0 <= y <= n:
                    request([(x, y)])
    for _ in range(50):
        # Point away from the remaining designated leaves.
        size = (r - 1) // 2
        leaves = rng.sample(labels, size)
        free = list(range(1, r + 1))
        rng.shuffle(free)
        edges = []
        for x in leaves:
            y = next(y for h in free for y in (x - h, x + h)
                     if 0 <= y <= n and y not in leaves)
            edges.append((x, y))
            free.remove(abs(x - y))
        request(edges)

def pair_case(n, r, case, counts):
    # Keep all singletons and the three possible obstructions to the
    # exchange explicit. Other than the pair the prefix tree is a star
    # with at most r+1 leaves moved onto other branches.
    a, z = (80 if case == "crowded" else 1), 1470
    x = z - a
    k = n - x
    w = a + k
    single = set()
    if case == "crowded":
        single.update(range(z - r + 1, z))
    elif case == "target":
        single.add(x)
    elif case == "detour":
        single.update([k, w])
    single.update(220 + j for j in range(r - 1 - len(single)))
    group = frozenset({a, z})
    groups = {group} | {frozenset([t]) for t in single}
    if case == "detour":
        pos = {x: a}
        for h, t in enumerate(sorted(({a, z} | single) - {k}), 1):
            pos[n - t] = t - h
        maximum(n, r, pos, groups)
    else:
        pos = example(n, r, sorted(groups, key=min))

    if x in single:
        assert case == "target"
        after = slide(n, r, pos, {a: x, 2: a}, [(0, x)])
        assert after == groups - {group, frozenset([x])} | {
            frozenset([a]), frozenset([z])}
    elif w in single:
        assert case == "detour" and k in single
        after = slide(n, r, pos, {a: x, 2: w}, [(a, w), (0, x)])
        assert after == groups - {group, frozenset([w])} | {
            frozenset([z]), frozenset([a, w])}
        after = slide(n, r, pos, {a: k, 2: a}, [(0, k)])
        assert after == groups - {group, frozenset([k])} | {
            frozenset([a]), frozenset([z])}
    else:
        j = r if case == "crowded" else a
        u, v = z - j, a - j
        assert n - u not in pos and n - v not in pos
        if case == "crowded":
            assert set(range(u + 1, z)) == single
            # Test the alternative attachment using a second spoke.
            short = {1: z - 1, r: z - r - 1}
            tree = complete(n, r, pos, short)
            assert tree and not parts(n, r, pos, tree)
            branch, = parts(n, r, pos, tree, cut=n - u)
            assert u in branch and z not in branch
        changes = [(a, a + n - u), (u, v)]
        after = slide(n, r, pos, {j: u}, changes)
        assert after == groups - {group} | {frozenset([z])}

    counts[case] += 1
    return pos


def run(r):
    rng = Random(r)
    counts = Counter()
    n = 2000
    for case in ["direct", "target", "detour", "crowded"]:
        pos = pair_case(n, r, case, counts)
        finish(n, r, pos, rng, counts)
    print(f"N={n} r={r}", dict(counts))


if __name__ == "__main__":
    for r in [14, 15, 20]:
        run(r)
