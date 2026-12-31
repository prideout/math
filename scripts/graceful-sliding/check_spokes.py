# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the search and temporary attachments for consecutive spokes.

Tests the forest operations, independently recomputing roots after
every insertion and deletion. This does not compute slide paths for
the omission theorem. Use a small m and search up through N-m-1,
so each candidate length has m+1 positions touching the roots.
"""

import argparse
import random
from collections import Counter, deque


def orientation(edges, m, n):
    """Walk from every root, rejecting cycles and unreachable labels."""
    adj = [[] for _ in range(n + 1)]
    for d, a in edges.items():
        assert 2 <= d <= n and 0 <= a <= n - d
        adj[a].append(a + d)
        adj[a + d].append(a)
    roots = [-1] * (n + 1)
    parent = [-1] * (n + 1)
    for i in range(m + 1):
        if roots[i] < 0:
            roots[i] = i
            todo = [i]
            while todo:
                y = todo.pop()
                for z in adj[y]:
                    if z != parent[y]:
                        assert roots[z] == -1
                        parent[z] = y
                        roots[z] = i
                        todo.append(z)
    assert min(roots) >= 0
    return roots, parent


def search(n, m, edges, s, mark):
    """Return one predecessor and all witnesses from it per branch."""
    roots, parent = orientation(edges, m, n)
    assert roots[:m + 1] == list(range(m + 1))
    active = set(range(m + 1, n - m)) & edges.keys()
    branches = {g: set() for g in active}
    for y in range(m + 1, n + 1):
        z = y
        while z > m:
            g = abs(parent[z] - z)
            if g in branches:
                branches[g].add(y)
            z = parent[z]

    marked = {}
    for i in range(n - m + 1):
        if len(set(roots[i:i + m + 1])) >= mark:
            for v in range(i, i + m + 1):
                marked[v] = i
    contacts = {}
    prev = {}
    for g in sorted(active, reverse=True):
        for y in sorted(branches[g]):
            if y not in marked:
                continue
            i = marked[y]
            dest = {}
            for z in range(i, i + m + 1):
                if roots[z] != roots[y] and abs(y - z) not in (1, s):
                    dest.setdefault(roots[z], (y, z))
            assert len(dest) >= 2
            prev[g] = None
            contacts[g] = list(dest.values())[:2]
            break

    todo = deque(prev)
    witness = {}
    while todo:
        f = todo.popleft()
        forbidden = set(roots[f:f + m + 1])
        for y in range(f, f + m + 1):
            if y - f in forbidden:
                continue
            u = y
            while u > m:
                g = abs(parent[u] - u)
                if g in active and g not in prev:
                    todo.append(g)
                    prev[g] = f
                    witness[g] = []
                if prev.get(g) == f:
                    witness[g].append(y)
                u = parent[u]
    assert set(prev) == active
    return roots, branches, prev, witness, contacts


def length(edge):
    a, b = edge
    return abs(a - b)


class Replay:
    """Each intermediate set is checked without using search information."""

    def __init__(self, n, m, forest, stats):
        self.n, self.m = n, m
        self.forest = forest
        self.stats = stats
        self.history = []
        self.roots = orientation(forest, m, n)[0]

    def change(self, d, pos):
        self.history.append((d, self.forest.get(d)))
        if pos is None:
            del self.forest[d]
        else:
            self.forest[d] = pos
        self.roots, _ = orientation(self.forest, self.m, self.n)
        self.stats["edits"] += 1
        short = sum(k <= self.m for k in self.forest)
        holes = self.n - self.m - len(self.forest) + short
        assert short <= 6 and 0 <= holes <= 6
        self.stats["short"] = max(self.stats["short"], short)
        self.stats["holes"] = max(self.stats["holes"], holes)

    def join(self, edge):
        a, b = edge
        assert self.roots[a] != self.roots[b]
        assert length(edge) not in self.forest
        self.change(length(edge), min(edge))

    def drop(self, d):
        self.change(d, None)
        assert self.roots[:self.m + 1] == list(range(self.m + 1))

    def move(self, edge, d):
        self.join(edge)
        self.drop(d)

    def undo(self, lo, hi):
        for d, old in reversed(self.history[lo:hi]):
            self.change(d, old)
        assert self.roots[:self.m + 1] == list(range(self.m + 1))

    def relay(self, base, escape, links):
        """All branches start at w. Links run from earlier to later."""
        self.stats["relay"] = max(self.stats["relay"], len(links))
        self.stats["conflicts"] += 1
        left = len(self.history)
        if length(escape) == length(base):
            # A same-length slide is a single operation.
            d = length(base)
            assert self.forest[d] == min(base)
            self.change(d, min(escape))
        else:
            self.move(escape, length(base))
        right = len(self.history)
        previous = base
        bridge = None
        for i, (current, z) in enumerate(links):
            y, w = current
            f = length(current)
            assert z - f != w
            self.move((y, z), f)
            if i == 0:
                self.undo(left, right)
                released = length(base)
            else:
                self.move(previous, length(links[i - 1][0]))
                released = length(bridge)
                previous = links[i - 1][0]
            self.move((z, z - f), released)
            bridge = (y, z)
            assert self.roots[y] == z - f


def replace(n, m, r, x, h, s, stats, mark=10):
    info = search(n, m, r, s, mark)
    roots, branches, prev, witness, contacts = info
    path, g = [], h
    while g is not None:
        path.append(g)
        g = prev[g]
    path.reverse()
    p = path[0]
    stats["depth"] = max(stats["depth"], len(path))
    reserved = {1, s} | set(map(length, contacts[p]))
    present = {p: contacts[p][0]}
    for i, g in enumerate(path):
        later = set().union(*(branches[d] for d in path[i + 1:]))
        if g == p:
            for pair in contacts[p]:
                assert later.isdisjoint(pair)
        else:
            assert later.isdisjoint(witness[g])
            y = witness[g][0]
            present[g] = y, y - prev[g]

    saved = dict(r)
    test = Replay(n, m, r, stats)

    def dislodge(i):
        y, w = present[path[i]]
        assert test.roots[y] == w and roots[y] != w
        links = []
        limit = i
        used = set()
        while True:
            j = max(j for j in range(limit) if y in branches[path[j]])
            g = path[j]
            current = present[g]
            if not j:
                escape = contacts[p][1]
                break
            t = prev[g]
            if len(witness[g]) > 1:
                z = witness[g][1]
                escape = z, z - t
                break
            banned = set(roots[t:t + m + 1])
            a = current[0]
            z = next(z for z in range(t, t + m + 1)
                     if z - t not in banned and z != a
                     and abs(z - a) not in reserved | used)
            assert all(z not in branches[b] for b in path[j:])
            if test.roots[z] != w:
                escape = a, z
                break
            links.append((current, z))
            used = {abs(z - a)}
            assert roots[z] != w
            limit, y = j, z
        test.relay(current, escape, links[::-1])
        assert test.roots[present[path[i]][0]] != w

    end = 0
    for i, g in enumerate(path):
        if g == h:
            end = len(test.history)
            if test.roots[x] != 0:
                test.move((x, 0), h)
                break
        left = len(test.history)
        if i and test.roots[present[g][0]] == present[g][1]:
            dislodge(i)
        right = len(test.history)
        if g == h and test.roots[x] != 0:
            test.move((x, 0), h)
        else:
            test.move(present[g], g)
            if g == h:
                test.move((x, 0), length(present[g]))
        test.undo(left, right)
    test.undo(0, end)
    del saved[h]
    saved[x] = 0
    assert saved == r


def gain_one(n, m, tree, stats):
    """Follow the parent-length cycle through m+1, checking its result."""
    assert all(tree[d] == 0 for d in range(1, m + 1))
    c = m + 1
    edges = {d: tree[d] for d in range(c, n + 1)}
    roots, parent = orientation(edges, m, n)
    assert roots[:c] == list(range(c))
    perm = {x: abs(parent[x] - x) for x in range(c, n + 1)}
    assert set(perm.values()) == set(perm)
    assert all(perm[x] == x for x in range(n - m, n + 1))
    w = next(i for i in range(1, m) if i != roots[c])
    s = c - w
    edges[s] = w
    orientation(edges, m, n)
    x = perm[c]
    del edges[x]
    while x != c:
        h = perm[x]
        replace(n, m, edges, x, h, s, stats)
        x = h
    edges[c] = 0
    orientation(edges, m, n)
    del edges[s]
    roots, _ = orientation(edges, m, n)
    assert roots[:c] == list(range(c))
    assert edges[c] == 0
    stats["instances"] += 1
    return {**tree, **edges}


def examples(n, m, trials, rng):
    # The first swap leaves a long interval in which every label
    # has only short contacts to its own tree. The second example
    # puts a whole group of nearby labels under one parent.
    c = m + 1
    far = n - 2 * c
    star = dict.fromkeys(range(1, n + 1), 0)
    yield {**star, c: far, far: c}
    cluster = {**star, c: far, far: c}
    hub = far - 1
    for y in range(2 * c, 3 * c - 2):
        cluster[y], cluster[hub - y] = hub - y, y
    yield cluster

    for _ in range(trials):
        tree = star.copy()
        cycle = [c] + rng.sample(range(c + 1, n // 2), rng.randint(1, 6))
        if any(i + j in cycle for i, j in zip(cycle, cycle[1:] + [c])):
            continue
        for x, h in zip(cycle, cycle[1:] + [c]):
            tree[h] = x
        # Switch unrelated pairs to another joint parent.
        for _ in range(n // 4):
            i = rng.randrange(c, n - c)
            j = rng.randrange(c, n - i + 1)
            if (i != j and tree[i] == tree[j] == tree[i + j] == 0 and
                    i not in tree.values() and j not in tree.values()):
                tree[i], tree[j] = j, i
        yield tree



def test_chain(m, steps):
    """Force a long sequence independent of the search strategy.

    At root 0 put the anchors a[i]. The label a[i]+d is in the
    preceding branch by swapping its token with a[i-1]-a[i]-d.
    The intervening short lengths alternate between 2 and 3.
    """
    gap = 4 * m + 4 * steps
    high = [gap * (2 * steps + 5 - i) - i * i
            for i in range(steps + 1)]
    n = high[0] + 2 * m
    forest = dict.fromkeys(range(m + 1, n + 1), 0)

    def children(anchor, u):
        v = anchor - u
        assert u != v and forest[u] == forest[v] == forest[anchor] == 0
        forest[u], forest[v] = v, u

    links = []
    for i, a in enumerate(high[1:], 1):
        z = a + 2 + i % 2
        children(high[i - 1], z)
        links.append(((a, 0), z))
    children(high[0], m + 1)
    target = m + 7
    children(high[-1], target)
    expected = dict(forest)
    del expected[high[-1] - target]
    expected[6] = target
    stats = Counter()
    test = Replay(n, m, forest, stats)
    test.relay((high[0], 0), (m + 1, m - 3), links)
    right = len(test.history)
    assert test.roots[target] != 0
    test.move((target, target + 6), high[-1] - target)
    test.undo(0, right)
    assert forest == expected
    assert test.roots[m + 1:] == [0] * (n - m)
    print("Forced chain", dict(stats))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=512)
    parser.add_argument("--spokes", type=int, default=32)
    parser.add_argument("--trials", type=int, default=12)
    parser.add_argument("--seed", type=int, default=271828)
    parser.add_argument("--chain", type=int, default=24)
    args = parser.parse_args()
    n, m = args.size, args.spokes
    if m < 24 or n < 14 * (m + 1):
        parser.error("use at least 24 spokes and size >= 14*(spokes+1)")
    stats = Counter()
    for tree in examples(n, m, args.trials, random.Random(args.seed)):
        gain_one(n, m, tree, stats)
    print("Search", dict(stats))
    if args.chain > 0:
        test_chain(m, args.chain)


if __name__ == "__main__":
    main()

