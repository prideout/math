# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the missing-slot argument on products and on actual lifts.

Use a sparse permutation for the prime-product walks. Then use two small
tokens, build the graph of pulled-back moves explicitly, and solve each
requested placement by a vacancy walk verified slide by slide.
"""

from collections import Counter, deque
from itertools import pairwise
from math import lcm, prod
from random import Random

from check_local_minima import partition, verify
from check_small import find, is_forest


def four(u, d, e):
    w = u + d
    return [(u + e, u), (w, u), (w, w + e), (u, w)]


def advance(u, d, group):
    moves = []
    for e in sorted(set(group) - {d}, reverse=True):
        moves.extend(four(u, d, e))
    return moves + [(u + d, u + 2 * d)]


def walk(u, v, d):
    assert (u - v) % d == 0
    return list(pairwise(range(u, v + 1, d)) if u < v else
                pairwise(range(u, v - 1, -d)))


def assemble(group, h, y):
    meetings = [h + lcm(d, e) for d, e in pairwise(group)]
    moves = []
    for i, d in enumerate(group):
        v = meetings[max(0, i - 1)]
        moves.extend(walk(h + d, v + d, d))
        if i == 0:
            continue
        end = meetings[i] if i < len(meetings) else y
        for x, z in walk(v, end, d):
            part = advance(min(x, z), d, group[:i + 1])
            moves.extend(part if x < z else reversed(part))
    return moves


def digits(n, group, primes):
    a = []
    for d, p in zip(group, primes):
        k = (n * pow(d, -1, p)) % p
        n -= k * d
        a.append(k)
    assert n >= 0 and n % group[-1] == 0
    return a + [n // group[-1]]


def route(y, x, group, primes):
    a = digits(x - y, group, primes)
    steps = [d for d, k in reversed(list(zip(group, a))) for _ in range(k)]
    assert sum(steps) == x - y
    return steps


def products(stats):
    p, s = (13, 17, 23), (19, 11, 29)
    group = tuple(prod(s[:i] + p[i:]) for i in range(4))
    assert max(group) < 2 * min(group)
    h, b = 3, 601322
    y = h + 5 * lcm(*group[-2:])
    rng = Random(173)
    slots = {}
    holes = set(rng.sample(range(min(group), 4_000_000), 800))
    setup = assemble(group, h, y)
    assert all(x not in holes for pair in setup for x in pair)

    def get(x):
        assert min(group) <= x < 4_000_000 and x not in holes
        return slots.get(x, x - h)

    def run(moves):
        for x, z in moves:
            assert abs(x - z) in (get(x), get(z))
            slots[x], slots[z] = get(z), get(x)
            stats["product swaps"] += 1

    run(setup)
    assert get(b + h) == b
    for x in [2 * b + h, *(rng.randrange(1_200_000, 3_300_000)
                           for _ in range(31))]:
        steps = route(y, x, group, s)
        u = y
        places = set()
        for d in steps + [0]:
            places.update(u + a for a in (0, *group, b, -b))
            u += d
        if places & holes:
            assert x != 2 * b + h
            stats["blocked routes"] += 1
            continue
        stats["routes"] += 1
        u = y
        change = []
        for d in steps:
            assert all(get(u + e) == e for e in group)
            anchors = (u - b, u + b, u + d - b, u + d + b)
            fixed = tuple(map(get, anchors))
            if change:
                assert fixed[:2] == last
            last = fixed[2:]
            a = get(u)
            run([(u, u + d)])
            assert get(u + d) == a and tuple(map(get, anchors)) == fixed
            run([(u, u + d)])
            e = next(e for e in group if e != d)
            c = get(u + d + e)
            probe = four(u, d, e)
            run(probe[:3])
            assert get(u + d) == c and tuple(map(get, anchors)) == fixed
            run(probe[3:])
            assert get(u) == c and tuple(map(get, anchors)) == fixed
            assert len({*fixed, a, c}) == 6
            run(reversed(probe))
            stats["copies of K2,4"] += 1
            part = advance(u, d, group)
            run(part)
            change.extend(part)
            u += d
        assert u == x and get(x + b) == x + b - h
        if x == 2 * b + h:
            assert get(x + b) == 3 * b
        run(reversed(change))
    run(reversed(setup))
    assert all(get(x) == x - h for x in slots)


def puzzle(slots, b, group, y):
    """For each pulled-back edge keep a walk and the resulting b-pair."""
    reserved = {y + d for d in group}
    graph = {x: {} for x in slots - reserved}

    def add(steps):
        inverse = {x: x for x in slots}
        for u, w in steps:
            inverse[u], inverse[w] = inverse[w], inverse[u]
        for u in slots:
            w = u + b
            if w not in slots:
                continue
            x, z = inverse[u], inverse[w]
            if x in reserved or z in reserved or z in graph[x]:
                continue
            graph[x][z] = graph[z][x] = (steps, (u, w))

    add([])
    todo = deque([(y, [])])
    seen = {y}
    while todo:
        u, steps = todo.popleft()
        add(steps)
        for d in group:
            w = u + d
            if w not in slots or any(w + e not in slots for e in group):
                continue
            e = next(e for e in group if e != d)
            add(steps + [(u, w)])
            probe = four(u, d, e)
            add(steps + probe[:3])
            add(steps + probe)
            if w not in seen:
                seen.add(w)
                todo.append((w, steps + advance(u, d, group)))
    return graph


def place(graph, occupied, start, goal, vacancy):
    """Search for a walk using only the vacancy and the requested token."""
    todo = deque([(start, vacancy)])
    previous = {todo[0]: None}
    while todo:
        state = todo.popleft()
        a, b = state
        if a == goal:
            walk = []
            while previous[state] is not None:
                before = previous[state]
                walk.append(graph[before[1]][state[1]])
                state = before
            return walk[::-1]
        for x in graph[b]:
            new = (b if a == x else a, x)
            if x not in occupied and new not in previous:
                previous[new] = state
                todo.append(new)
    raise AssertionError("placement unreachable")


class Lift:
    def __init__(self, n, pos, slots, stats):
        self.n = n
        self.pos = pos
        self.stats = stats
        self.reverse = []
        self.parent = [0] * (n + 1)
        adj = [[] for _ in self.parent]
        for d, x in pos.items():
            adj[x].append(x + d)
            adj[x + d].append(x)
        queue = [0]
        for x in queue:
            for z in adj[x]:
                if self.parent[x] != z:
                    self.parent[z] = x
                    queue.append(z)
        assert len(queue) == n + 1
        self.token = slots.copy()
        for x, d in sorted(slots.items(), reverse=True):
            if self.pos[d] != x:
                self.slide(d, x)

    def slide(self, d, x):
        assert self.pos[d] != x
        self.reverse.append((d, self.pos[d]))
        # Re-root exactly the cut-off branch. A legal slide must
        # have just one new endpoint in this branch.
        assert 0 <= x <= self.n - d
        p = self.parent
        z = self.pos[d]
        if p[z] != z + d:
            z += d
            assert p[z] == z - d
        u, v = x, x + d
        for w in (u, v):
            a = w
            while a != z and a:
                a = p[a]
            if w == u:
                first = a == z
            else:
                assert first != (a == z)
        if not first:
            u, v = v, u
        while u != z:
            p[u], v, u = v, u, p[u]
        p[z] = v
        self.pos[d] = x
        self.stats["slides"] += 1

    def swap(self, x, y):
        x, y = sorted((x, y))
        d = y - x
        u, v = self.token[x], self.token[y]
        assert d in (u, v)
        e = u + v - d
        path = []
        z = x + e
        while z < y and z in self.token:
            w = z + self.token[z]
            path.append((z, w))
            z = w
        if z == y:
            self.stats["recursive swaps"] += 1
            self.run(reversed(path))
            self.swap(x, x + e)
            self.run(path)
        elif u == d:
            self.slide(e, x)
            self.slide(d, y)
        else:
            self.slide(d, x)
            self.slide(e, y)
        self.token[x], self.token[y] = v, u
        assert self.pos[v] == x and self.pos[u] == y

    def run(self, moves):
        for x, y in moves:
            self.swap(x, y)

    def permute(self, want):
        group, y, b = (3, 4), 12, 10
        self.run(assemble(group, 0, y))
        graph = puzzle(set(self.token), b, group, y)
        assert self.token[b] == b
        pinned = set()
        for target, d in want:
            slot = {d: x for x, d in self.token.items()}
            plan = place(graph, pinned, slot[d], target, slot[b])
            for steps, pair in plan:
                self.run(steps)
                assert b in (self.token[pair[0]], self.token[pair[1]])
                self.swap(*pair)
                self.run(reversed(steps))
                self.stats["vacancy moves"] += 1
                self.stats["conjugated"] += bool(steps)
            assert self.token[target] == d
            pinned.add(target)
        assert all(self.token[x] == d for x, d in want)


def select(n, m, pos, mark):
    """Select mixed arrows and check the resulting contraction."""
    l = m // 2
    local = range(m + 1)
    f = {x: abs(x - y) for x, y in mark.items()}
    assert len(set(f.values())) == len(mark)
    assert all(pos[f[x]] == min(x, y) for x, y in mark.items())
    assert all(0 < x <= m and 0 <= y <= m for x, y in mark.items())
    g = partition(n, pos, pos.keys() - set(f.values()))
    sizes = Counter(find(g, x) for x in local)
    protect = {x for x in local if x not in mark or sizes[find(g, x)] > 1}
    for x, y in mark.items():
        if x <= l < f[x]:
            protect.add(x)
        if y < x or 2 * f[x] < x:
            protect.add(y)
    for x in list(protect):
        while x in mark and 2 * mark[x] >= 3 * x and mark[x] not in protect:
            x = mark[x]
            protect.add(x)
    slots = {x: f[x] for x in range(1, l + 1) if x not in protect}
    assert all(d <= l for d in slots.values())
    g = partition(n, pos, pos.keys() - set(slots.values()))
    assert all(find(g, x) == find(g, 0) for x in local if x not in slots)
    assert len({find(g, x) for x in local}) == len(slots) + 1
    return slots


def mixed(stats):
    rng = Random(17003)
    for ell in range(4, 130, 2):
        n = 4 * ell
        h = 2 * ell
        f = {x: x for x in range(1, n + 1)}
        for x in range(1, h - 1, 2):
            f[x], f[x + 1] = x + 1, x
        f[h - 1], f[h], f[h + 1] = h + 1, h - 1, h
        assert sum(d > x for x, d in f.items()) == ell
        up = {x + d for x, d in f.items()}
        assert all(f[x] > x and x not in up for x in range(1, h, 4))
        parent = {x: x + d if x < d else x - d for x, d in f.items()}
        initial = {f[x]: min(x, y) for x, y in parent.items()}
        verify(n, initial)
        for m in (n, n - 1, 3 * ell, h):
            pos = initial.copy()
            mark = {x: y for x, y in parent.items() if max(x, y) <= m}
            if m != n:
                for x in rng.sample(sorted(mark), len(mark) // 20):
                    y = mark.pop(x)
                    # Try some reversed arrows too.
                    if y > 0 and y not in mark and rng.randrange(2):
                        mark[y] = x
            slots = select(n, m, pos, mark)
            stats["contractions"] += 1
            stats["slots"] += len(slots)
            tree = Lift(n, pos, slots, stats)
            verify(n, pos)
            for x in sorted(slots):
                y = x + tree.token[x]
                if y in slots:
                    tree.swap(x, y)
                    stats["mixed swaps"] += 1
            for x, d in tree.token.items():
                if x == d:
                    tree.slide(d, 0)
                    stats["installed"] += 1
            verify(n, pos)
            for step in reversed(tree.reverse.copy()):
                tree.slide(*step)
            assert pos == initial


def lock(stats, v, w, q, ys, m=220, n=448, p=86):
    pos = dict.fromkeys(range(1, n + 1), 0)
    pos[w] = q
    pos[q] = v
    pos[v] = w
    verify(n, pos)
    goal = {**pos, v: 0, q: w}
    verify(n, goal)
    for i in (q, v):
        alt = {**pos, i: goal[i]}
        assert not is_forest(n + 1, ((x, x + k) for k, x in alt.items()))
    slots = set(range(1, m // 2 + 1)) - {q, v, w, v + q, w + q}
    tree = Lift(n, pos, {x: x for x in slots}, stats)
    want = []
    attach = []
    for x, z, y in zip((p, p + q), (v, w), ys):
        if y is None:
            want.append((x, abs(x - z)))
            if x > z:
                attach.append((x - z, z))
        else:
            k, t = z - y, 2 * y - z
            assert t + y > m // 2
            want.extend([(x, y - x), (t, k)])
            attach.extend([(y, t), (k, y)])
    assert len({d for _, d in want}) == len({x for x, _ in want}) == len(want)
    tree.permute(want)
    for edge in attach:
        tree.slide(*edge)
    reverse = tree.reverse
    tree.reverse = []
    tree.slide(q, p)
    tree.slide(v, 0)
    tree.slide(q, w)
    for edge in reversed(reverse):
        tree.slide(*edge)
    assert pos == goal
    stats["locks"] += 1


if __name__ == "__main__":
    counts = Counter()
    products(counts)
    lock(counts, 132, 157, 1, [None, None])
    for missing in (1, 5, 7, 13):
        lock(counts, 23, 159, missing, [None, None])
        lock(counts, 23, 183, missing, [None, 118])
        lock(counts, 132, 183, missing, [None, 118])
        if missing != 13:
            lock(counts, 185, 198, missing, [118, 117])
    print(dict(counts))
    counts.clear()
    mixed(counts)
    print(dict(counts))
