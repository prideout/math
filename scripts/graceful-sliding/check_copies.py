# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check local separation on prefixes with chains of prescribed discoveries.

Each slide uses one actual completion. The check concerns the slide and
the net partition change, not connectivity between completions.
"""

import argparse
from itertools import pairwise

from check_arms import parts


NAMES = tuple(20 + i + i // 4 for i in range(60))
U, V = 120, 121
X, Y = NAMES[10], NAMES[20]


def build(depth, separate):
    """Arrange copies with the next length on one path in each copy."""
    m = 500 * (depth + 1)
    lengths = [5 * m + j * (2 * m + j) for j in range(depth, -1, -1)]
    mark = [NAMES[1 + (j % 6)] for j in range(depth)]
    p, blocked = {}, set()

    def insert(i, j):
        h = abs(i - j)
        assert h >= m and h not in p
        p[h] = min(i, j)
        if i >= m:
            blocked.add(i)
        if j >= m:
            blocked.add(j)

    d = lengths[0]
    insert(U, U + d)
    insert(V, U + d)
    for name, (old, new) in zip(mark, pairwise(lengths)):
        insert(name, name + new)
        insert(name + new, name + old)
    if separate:
        insert(4, Y + lengths[-1])
    r = 3 * d
    for j, h in enumerate(lengths[:-1]):
        for name in NAMES:
            if name == mark[j] or (j and name == mark[j - 1]):
                continue
            # The other copies use a distinct intermediate label each.
            while r in p or r - h in p or name + r in blocked:
                r += 1
            insert(name, name + r)
            insert(name + h, name + r)
            r += 1

    # Use spokes for everything else, diverting those whose target
    # already has a parent to a fresh starting label.
    n = r + 2 * m
    fresh = iter(range(200, m))
    for h in sorted(blocked.difference(p)):
        x = next(a for a in fresh if h + a not in blocked and h + a not in p)
        assert h + x <= n
        p[h] = x
    for h in range(m, n + 1):
        p.setdefault(h, 0)
    c = parts(n, p)
    assert c.root(U) == c.root(V)
    assert c.root(U) not in {c.root(i) for i in NAMES}
    labels = {c.root(i): i for i in NAMES}
    assert len(labels) == 60
    for h in lengths[:-1]:
        for i in range(NAMES[0], NAMES[-1] + 1):
            assert labels.get(c.root(i)) == labels.get(c.root(i + h))
    return n, m, lengths, mark, p


def complete(n, m, p, short):
    tree = p.copy()
    for a, b in short:
        h = abs(b - a)
        assert 0 < h < m and h not in tree
        tree[h] = min(a, b)
    c = parts(n, tree)
    # Try attaching a remaining component to the large tree first.
    # A scan of the whole length class is the fallback.
    pending = list(range(1, m)) + [d for d, x in p.items() if x]
    for h in reversed(range(1, m)):
        if h in tree:
            continue
        while pending and c.root(pending[-1]) == c.root(0):
            pending.pop()
        if pending:
            a = pending[-1]
            for i in (a - h, a):
                if 0 <= i <= n - h and c.link(i, i + h):
                    tree[h] = i
                    break
        if h not in tree:
            tree[h] = next(x for x in range(n + 1 - h) if c.link(x, x + h))
    assert len(tree) == n
    parts(n, tree)
    return tree


def connect(pairs, forbidden, edges):
    """Represent each endpoint by (local coordinate, copy offset)."""
    used = {abs(a - b) for a, b in edges}
    for (a, s), (b, t) in pairs:
        i, j = next(
            (i, j) for i in NAMES if i not in forbidden
            for j in NAMES if j not in forbidden
            if len(used | {abs(a - i), abs(i - j), abs(j - b)})
            == len(used) + 3 and a != i and i != j and j != b
        )
        edges.extend([(a + s, i + s), (i, j), (j + t, b + t)])
        used.update([abs(a - i), abs(i - j), abs(j - b)])
        forbidden.update([i, j])
    return edges


def exercise(depth, separate):
    n, m, lengths, mark, p = build(depth, separate)
    original = p.copy()
    h = lengths[-1]
    c = parts(n, p)
    assert (c.root(X + h) != c.root(Y + h)) == separate
    edges = [(X + h, Y + h)] if separate else []
    # Join the two names to opposite sides. The blank targets must
    # stay together. Determine which slide works from the actual cut.
    if depth:
        a = mark[-1]
        ends = [(a, 0), (a, lengths[-2])]
    else:
        ends = [(U, 0), (V, 0)]
    connect(zip([(X, 0), (Y, 0)], ends), {X, Y, *mark}, edges)
    tree = complete(n, m, p, edges)
    del tree[h]
    cut = parts(n, tree)
    x, = [i for i in (X, Y) if cut.root(i) != cut.root(i + h)]
    tree[h] = p[h] = x
    parts(n, tree)

    for j in reversed(range(depth)):
        h, new = lengths[j], mark[j]
        old = p.pop(h)
        common = parts(n, p)
        # Choose representatives after both internal pairs are cut.
        reps = {common.root(i): (i, 0) for i in (*NAMES, U, V)}
        for d in lengths[:-1]:
            for i in NAMES:
                reps.setdefault(common.root(i + d), (i, d))
        before = {common.root(i) for i in (old, old + h)}
        after = {common.root(i) for i in (new, new + h)}
        assert len(before) == len(after) == 2
        pairs = [(reps[i], reps[k]) for i, k in
                 zip(sorted(before - after), sorted(after - before))]
        short = connect(pairs, {X, Y, *mark}, [])
        p[h] = old
        tree = complete(n, m, p, short)
        tree[h] = p[h] = new
        parts(n, tree)

    # Compare full partitions, including all labels outside copies.
    del original[lengths[0]]
    model = parts(n, original)
    assert model.link(x, x + lengths[-1])
    result = parts(n, p)
    joined = {(model.root(i), result.root(i)) for i in range(n + 1)}
    assert len(joined) == m and result.root(U) != result.root(V)
    return n + 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--depth", default=6, type=int)
    args = parser.parse_args()
    assert args.depth >= 0
    for d in range(args.depth + 1):
        size = max(exercise(d, s) for s in (True, False))
        print(f"Depth {d}, {size} labels, both blank cases checked", flush=True)
