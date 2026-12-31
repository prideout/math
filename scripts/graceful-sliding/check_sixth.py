# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Remove the shortest spoke when it has length six.

Enumerate starts with a prescribed blocked branch, or generate examples by
matroid intersection. Check each slide directly. The proof uses the residue
classifications for every N, independently of this test.
"""

import argparse
from collections import Counter, deque
from random import Random

from check_unit_leaf import component, direct, edges, first_split, graph, perform


def branch(tree):
    return component(graph(tree, 6), 6)


def opening(tree):
    side = branch(tree)
    return next(((x, x + 6) for x in range(1, len(tree) - 5)
                 if (x in side) != (x + 6 in side)), None)


def shift(tree, side, step, skip=0):
    """Find a legal translation of an edge inside the given branch."""
    n = len(tree)
    for h, (x, y) in enumerate(edges(tree), 1):
        if h == skip or x not in side or y not in side:
            continue
        assert 1 <= x + step < y + step <= n
        cut = component(graph(tree, h), x)
        if (x + step in cut) != (y + step in cut):
            return x + step, y + step


def lower(tree, side, stats):
    """Translate to shrink the branch, possibly after moving length 1."""
    n = len(tree)
    a, g = min(side), n - max(side)
    if a <= g:
        stats["right"] += 1
        return [shift(tree, side, a)]
    high = max(x % 6 for x in side)
    if high > 6 - a:
        stats["left"] += 1
        return [shift(tree, side, high - 6)]
    if tree[0] not in side:
        return None

    assert a >= 2
    adj = graph(tree)
    u = side - component(adj, 6)
    top = max(u)
    if top + 1 not in side:
        stats["unit out"] += 1
        return [(top, top + 1)]
    pos = (min(u) - 1, min(u))
    if pos[0] not in side:
        stats["unit out"] += 1
        return [pos]
    low = next(perform(tree, [pos]), tree)
    edge = shift(low, side, -1, 1)
    if edge is not None:
        stats["translate"] += 1
        return [pos, edge]
    v = top + 1
    while v != 6:
        w = next(w for w in adj[v] if 6 in component(adj, w, v))
        if w - 1 not in u:
            stats["parent"] += 1
            return [(v, v - 1), (v - 1, w - 1)]
        v = w
    raise AssertionError("upper contact at the root")


def grow(tree, side, stats):
    """Make a slide that moves a branch to the six-spoke side."""
    n = len(tree)
    adj = graph(tree)
    u = set(range(n + 1)) - component(adj, 0)
    assert not u & side
    for b in sorted(u):
        for v in (b - 1, b + 1):
            if v in side:
                stats["unit in"] += 1
                return [(b, v)]

    assert {x % 6 for x in side} == {0, 2}
    assert {x % 6 for x in u} == {4}
    step = direct(adj, set(range(1, n + 1)) - u, u)
    if step:
        stats["shorten"] += 1
        return step[1:]

    b = min(u)
    s = 1 if 2 * b < n else -1
    h, cut = first_split(adj, b + s, b - s)
    t = b + s * h
    assert 0 <= t <= n and t not in u and (t or h > 6)
    v = b + s if t in cut else b - s
    stats["turn"] += 1
    return [(b, v), (b, t)]


def path(tree, stats):
    while not (edge := opening(tree)):
        side = branch(tree)
        moves = lower(tree, side, stats) or grow(tree, side, stats)
        assert None not in moves
        start = tree
        for tree in perform(tree, moves):
            yield tree
        assert tree != start
        assert opening(tree) or branch(tree) <= side
    yield from perform(tree, [edge])


def starts(n, mask, args, rng):
    side = {i for i in range(1, n + 1) if mask >> (i % 6) & 1}
    options = {h: [(x, x + h) for x in range(int(h < 6), n + 1 - h)
                   if (x in side) == (x + h in side)] for h in range(1, n + 1)}
    options[6] = [(0, 6)]
    if n <= args.exhaustive:
        def visit(h, labels):
            if h == 0:
                yield ()
                return
            for x, y in options[h]:
                i, j = labels[x], labels[y]
                if i != j:
                    block = labels.replace(bytes([i]), bytes([j]))
                    for rest in visit(h - 1, block):
                        yield (*rest, x)

        yield from visit(n, bytes(range(n + 1)))
        return

    for _ in range(args.samples):
        tree = sample(n, options, rng)
        if tree is None:
            return
        assert branch(tree) == side
        yield tree


def sample(n, options, rng):
    """Find a common basis of the graphic and length partition matroids."""
    for row in options.values():
        if not row:
            return
        rng.shuffle(row)
    chosen = {}
    order = sorted(options, key=lambda h: (len(options[h]), rng.random()))
    for d in order:
        # A candidate edge can displace any edge on its forest path.
        adj = [[] for _ in range(n + 1)]
        for x, y in chosen.values():
            adj[x].append(y)
            adj[y].append(x)
        todo = deque([d])
        prev = {d: None}
        while todo:
            h = todo.popleft()
            for x, y in options[h]:
                parent = {x: None}
                queue = [x]
                for z in queue:
                    for v in adj[z]:
                        if v not in parent:
                            parent[v] = z
                            queue.append(v)
                if y not in parent:
                    while True:
                        chosen[h] = x, y
                        if h == d:
                            break
                        h, x, y = prev[h]
                    break
                z = y
                while z != x:
                    w = parent[z]
                    j = abs(z - w)
                    if j not in prev:
                        todo.append(j)
                        prev[j] = h, x, y
                    z = w
            else:
                continue
            break
        else:
            return
    tree = tuple(chosen[h][0] for h in range(1, n + 1))
    assert len(component(graph(tree, 0), 0)) == n + 1
    return tree


def check(args):
    rng = Random(args.seed)
    stats = Counter()
    total = count = longest = 0
    for n in range(12, args.max_n + 1):
        for mask in range(1, 64, 2):
            if mask >> (n % 6) & 1:
                continue
            for tree in starts(n, mask, args, rng):
                assert not opening(tree)
                total += 1
                count += n <= args.exhaustive
                for i, t in enumerate(path(tree, stats), 1):
                    assert min(t[:5]) > 0
                    assert i <= 4 * n * n
                assert t[5] > 0
                longest = max(longest, i)
    print(f"exhaustive={count} sampled={total - count} longest={longest}")
    print(dict(stats))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=35)
    parser.add_argument("--exhaustive", type=int, default=14)
    parser.add_argument("--samples", type=int, default=10)
    parser.add_argument("--seed", type=int, default=6)
    check(parser.parse_args())
