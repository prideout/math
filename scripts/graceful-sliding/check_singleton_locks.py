# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the central positions, seven exchanges and shortest-gap square."""

from collections import Counter
from itertools import combinations, pairwise, product

from check_small import find


def check_path(states, sizes, close=()):
    """Each step must give forests and pass the isolation test."""
    before = None
    for i, edges in enumerate(states):
        g = list(range(len(sizes)))
        for a, b in edges:
            x, y = find(g, a), find(g, b)
            assert x != y
            g[x] = y
        sizes_now = Counter()
        for j, size in enumerate(sizes):
            sizes_now[find(g, j)] += size
        assert len(sizes_now) == 2
        root = next((x for x, size in sizes_now.items() if size == 1), None)
        if i:
            diff = [j for j, (u, v) in enumerate(zip(states[i - 1], edges))
                    if u != v]
            assert len(diff) <= 1
            if before is not None and root is not None and before != root:
                assert diff == [2] and {before, root} in close
        before = root
    assert before == 0 or before == 1


def cuts(stats):
    x, y, l, c, r = range(5)
    d, e = (l, c), (c, r)
    for a, b, i, j in product((l, c, r), repeat=4):
        u, v, w, t = (x, a), (y, b), (x, i), (y, j)
        for h, k in product([(l, c), (l, r)], [(c, r), (l, r)]):
            check_path([(d, e, t), (u, e, t), (u, e, h), (u, v, h),
                        (u, v, k), (d, v, k), (d, v, w), (d, e, w)],
                       [1, 1, 2, 2, 2])
            stats["cuts"] += 1

    # Shortest gap. The last coordinate has length two.
    x, y, z, w, r = range(5)
    u, v, h, k = (x, r), (y, r), (x, z), (y, w)
    d, e = (z, r), (w, r)
    check_path([(d, e, h), (u, e, h), (u, e, k), (u, v, k),
                (u, v, h), (d, v, h), (d, v, k), (d, e, k)],
               [1, 1, 1, 1, 2], [{y, z}, {x, w}, {z, w}])
    check_path([((z, w), h), ((x, w), h), ((x, w), (y, z)),
                ((z, w), (y, z))], [1, 1, 1, 2])


def central(n, m, s, marks, stats):
    # Positions are possible on both sides, except at a boundary.
    def far(i):
        return max(i, n - i)

    def options(i):
        return {z for z in (i - m, i + m) if 0 <= z <= n}

    def forbidden(t):
        return any(2 <= j - i < m for i, j in combinations(sorted(t), 2))

    def available(a):
        return len({marks[i] for i in s - {a} if options(i) - {a}}) > 1

    stats["marked sets"] += 1
    for i in s:
        if i + m not in s:
            continue
        x, y = sorted((i, i + m), key=far, reverse=True)
        assert available(x)
        z = x + (1 if x < y else -1)
        assert z not in s and far(z) <= far(x)
        assert forbidden(s - {x} | {z})
        stats["gap m"] += 1
        return
    eligible = {i for i in s if available(i)}
    assert len(eligible) >= 2
    for i in eligible:
        if i + 1 not in s:
            continue
        assert i + 1 in eligible
        blocked = []
        for a, z in [(i, i - 1), (i + 1, i + 2)]:
            if z in (0, n):
                continue
            assert z not in s and forbidden(s - {a} | {z})
            if far(z) <= far(a):
                stats["adjacent"] += 1
                return
            blocked.append((far(z), z))
        assert len(blocked) == 2
        if blocked[0][0] == blocked[1][0]:
            assert n % 2
            stats["odd"] += 1
            return
        assert n % 2 == 0
        center = n // 2
        (k, target), (other, old) = sorted(blocked)
        start = n - target
        assert {start, center} <= eligible
        assert k == far(start) and other == far(old)
        new = s - {start} | {target}
        if forbidden(new) or any(options(j) & new for j in new):
            stats['early'] += 1
            return
        z = n - old
        assert z != old and far(z) == other and abs(z - target) == 1
        assert forbidden(new - {target} | {z})
        stats["even"] += 1
        return
    assert any(i + u not in s and far(i + u) < far(i)
               for i in eligible for u in (-1, 1))
    stats["inward"] += 1


def sets(stats, top):
    for n in range(5, top + 1):
        for m in range(3, n):
            if (m - 1) // 2 * m > n - 2:
                break
            for seq in combinations(range(1, n), m):
                if any(2 <= j - i < m for i, j in combinations(seq, 2)):
                    continue
                groups = [0]
                for i, j in pairwise(seq):
                    groups.append(groups[-1] + int(j - i > m))
                for mask in range(1, 1 << groups[-1]):
                    marks = {j: mask >> k & 1 for j, k in zip(seq, groups)}
                    central(n, m, set(seq), marks, stats)


def cores(n, x, y):
    """All ways to use lengths 3 through n in the remaining tree."""
    pairs = {d: [(i, i + d) for i in range(n + 1 - d)
                 if {x, y}.isdisjoint((i, i + d))]
             for d in range(3, n + 1)}
    pos = {}

    def visit(d, group):
        if d == 2:
            yield pos
            return
        for u, v in pairs[d]:
            a, b = group[u], group[v]
            if a != b:
                pos[d] = (u, v)
                yield from visit(d - 1, [a if z == b else z for z in group])

    yield from visit(n, list(range(n + 1)))


def exchange_test(n, x, y, pos, free):
    # Contract everything outside the freed lengths. Keep the actual
    # label at a singleton to test distances on each exchange.
    g = list(range(n + 1))
    for d, (a, b) in pos.items():
        if d not in free:
            g[find(g, a)] = find(g, b)
    ids = [find(g, i) for i in range(n + 1)]
    counts = Counter(ids)
    leaves = {i for i, c in counts.items() if c == 1}
    axes = [2] + sorted(free)

    def edge(a, b):
        return tuple(sorted((ids[a], ids[b])))

    choices = [{edge(i, i + k) for i in range(n + 1 - k)
                if ids[i] != ids[i + k]} for k in axes]
    common = tuple(edge(*pos[k]) for k in axes[1:])
    start = (edge(x, x + 2),) + common
    goal = (edge(y, y - 2),) + common

    def inspect(state):
        p = list(range(n + 1))
        used = set()
        for u, v in state:
            a, b = find(p, u), find(p, v)
            if a == b:
                return -2
            p[a] = b
            used.update((u, v))
        return next(iter(leaves - used), -1)

    seen = {start}
    queue = [(start, inspect(start))]
    for state, i in queue:
        for axis, moves in enumerate(choices):
            for dest in moves:
                t = state[:axis] + (dest,) + state[axis + 1:]
                if t in seen:
                    continue
                j = inspect(t)
                if j == -2:
                    continue
                if i >= 0 and j >= 0 and abs(i - j) >= 2:
                    if axis or abs(i - j) >= y - x:
                        continue
                if t == goal:
                    return True
                seen.add(t)
                queue.append((t, j))
    return False


def spokes(stats, top):
    for n in range(5, top + 1):
        for x, y in combinations(range(1, n), 2):
            if y - x < 3:
                continue
            for pos in cores(n, x, y):
                stats["cores"] += 1
                adj = [[] for _ in range(n + 1)]
                for a, b in pos.values():
                    adj[a].append(b)
                    adj[b].append(a)
                parent = {0: None}
                queue = [0]
                for a in queue:
                    for b in adj[a]:
                        if b != parent[a]:
                            queue.append(b)
                            parent[b] = a
                assert len(queue) == n - 1
                v, w = x + 1, y - 1
                d, f = abs(v - parent[v]), abs(w - parent[w])
                if d > max(x, n - x) or f > max(y, n - y):
                    assert (2 * y <= n and parent[w] == n or
                            2 * x >= n and parent[v] == 0)
                    stats["spoke"] += 1
                    continue
                gap = y - x
                if all(len(adj[z]) >= 2 for z in pos[gap]):
                    assert exchange_test(n, x, y, pos, {gap})
                    stats["nonpendant gap"] += 1
                    continue
                if exchange_test(n, x, y, pos, {d, f}):
                    stats["two parents"] += 1
                    continue
                # The nested case can also need the gap or a further
                # edge of the path from w to x-1, or the reflected path.
                assert parent[v] == w or parent[w] == v
                u = w if parent[w] == v else v
                assert any(exchange_test(n, x, y, pos, {d, f, k})
                           for k in {gap, *(abs(t - u) for t in adj[u])}
                           if k not in (d, f))
                stats["extra"] += 1


if __name__ == "__main__":
    counts = Counter()
    sets(counts, 21)
    cuts(counts)
    spokes(counts, 11)
    print(counts)
