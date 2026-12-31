# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the search from both ends and the changes in reverse order.

On small prefixes check only the forest argument, leaving out the new
join in the local-separation case. On constructed prefixes build an
actual completion for every slide, with many shared trees as helpers.
"""

import argparse
from collections import Counter, deque
from itertools import product

from check_arms import parts
from check_copies import complete


def ends(n, w):
    return {*range(w), *range(n + 1 - w, n + 1)}


def search(n, m, w, p, prefer_left=False):
    """Prune to B and search from all its lengths simultaneously."""
    targets = ends(n, w)
    c = parts(n, p)
    seen = {c.root(i) for i in targets}
    assert len(seen) < w
    adj = [set() for _ in range(n + 1)]
    for h, a in p.items():
        adj[a].add(a + h)
        adj[a + h].add(a)
    leaves = [i for i in range(n + 1) if i not in targets and len(adj[i]) == 1]
    parent = {}
    while leaves:
        x = leaves.pop()
        if not adj[x]:
            continue
        y = parent[x] = adj[x].pop()
        adj[y].remove(x)
        if y not in targets and len(adj[y]) == 1:
            leaves.append(y)

    todo = deque(h for h, a in p.items() if a + h in adj[a])
    assert len(todo) >= 2 * w - len(seen)
    via = dict.fromkeys(todo)
    while todo:
        f = todo.popleft()
        j = n - f
        if j >= m:
            last = None
        else:
            for x in ((j, f) if prefer_left else (f, j)):
                move = j if x == j else 0
                if c.root(x) not in seen:
                    last = move
                    break
                while x in parent:
                    y = parent[x]
                    h = abs(x - y)
                    if h not in via:
                        via[h] = f, move
                        todo.append(h)
                    x = y
            else:
                continue
        chain = [(f, last)]
        while via[f] is not None:
            f, move = via[f]
            chain.append((f, move))
        return chain
    raise AssertionError("No stop")


def small(m):
    """Test the forest argument even at sizes too small for the lifts."""
    n = 2 * m
    count = Counter()
    for pos in product(*(range(n + 1 - h) for h in range(m, n + 1))):
        p = dict(enumerate(pos, m))
        try:
            c = parts(n, p)
        except AssertionError:
            continue
        for w in range(2, m + 1):
            target = ends(n, w)
            s = len({c.root(i) for i in target})
            if s == w:
                continue
            chain = search(n, m, w, p)
            count[chain[0][1] is None, len(chain) - 1] += 1
            q = p.copy()
            for h, x in chain:
                if x is None:
                    del q[h]
                else:
                    q[h] = x
                new = parts(n, q)
            assert len({new.root(i) for i in target}) == s + 1
    return count


def build(depth):
    """Make a full binary tree of length discoveries outside B."""
    w = (1 << depth) + 2
    m = 24 * w + 640
    n = 3 * m
    p = dict.fromkeys(range(m, n + 1), 0)
    p[n - w] = w - 1
    for t in range((1 << depth) - 1):
        p[n - (w + 2 * t + 1)] = w + t
        p[n - (w + 2 * t + 2)] = t + 2
    # Each (a, n - b) is a separate tree meeting both ends.
    r = 3 * w + 120
    helpers = []
    for i in range(r):
        a, b = 3 * w + r + 1 + i, 4 * w + 2 * r + 10 + i
        assert a + b < m
        p[n - b] = b
        p[n - a - b] = a
        helpers.append((a, n - b))
    c = parts(n, p)
    assert len({c.root(x) for x in ends(n, w)}) == w - 1
    assert all(c.root(a) == c.root(b) for a, b in helpers)
    assert len({c.root(a) for a, b in helpers}) == r
    return n, m, w, p, helpers


def slide(n, m, p, h, x, helpers):
    old = p.pop(h)
    c = parts(n, p)
    p[h] = old
    before = {c.root(v): v for v in (old, old + h)}
    after = {c.root(v): v for v in (x, x + h)}
    assert len(before) == len(after) == 2
    short, used = [], set()
    blocked = before.keys() | after.keys()
    spare = [t for t in helpers if c.root(t[0]) not in blocked]
    left = [v for k, v in before.items() if k not in after]
    right = [v for k, v in after.items() if k not in before]
    for a, b in zip(left, reversed(right)):
        i, j = next(
            (i, j) for i in spare for j in spare
            if len(used | {abs(a - i[a >= m]), abs(i[0] - j[0]),
                           abs(b - j[b >= m])}) == len(used) + 3
            and i != j
        )
        spare.remove(i)
        spare.remove(j)
        short += [(a, i[a >= m]), (i[0], j[0]), (j[b >= m], b)]
        used.update(abs(u - v) for u, v in short)
    tree = complete(n, m, p, short)
    tree[h] = p[h] = x
    parts(n, tree)


def exercise(depth, prefer_left):
    n, m, w, p, helpers = build(depth)
    chain = search(n, m, w, p, prefer_left)
    assert len(chain) == depth + 1
    for h, x in chain:
        assert x is not None
        slide(n, m, p, h, x, helpers)
    c = parts(n, p)
    assert len({c.root(i) for i in ends(n, w)}) == w
    return n + 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--small", type=int, default=6)
    parser.add_argument("--depth", type=int, default=7)
    args = parser.parse_args()
    for m in range(2, args.small + 1):
        counts = small(m)
        print(f"m={m}, {counts.total()} searches, {sorted(counts.items())}",
              flush=True)
    for d in range(args.depth + 1):
        size = max(exercise(d, side) for side in (True, False))
        print(f"Depth {d}, {size} labels, both orders checked", flush=True)
