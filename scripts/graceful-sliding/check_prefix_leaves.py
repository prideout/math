# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Exercise the exchanges in 'Many short leaves or a short star'.

Positions are stored only for long edges off their spokes. Short edges
are prescribed separately. Contract present spokes when checking that a
prefix is a forest or a completion is a tree.
"""

from collections import Counter
from itertools import combinations
from random import Random


def parts(n, r, pos, short=None, cut=None):
    """Return the partition outside N, checking acyclicity from scratch."""
    if short is None:
        short = {}
    assert all(r < d <= n for d in pos)
    assert all(1 <= d <= r for d in short)
    missing = set(range(1, r + 1)) | pos.keys()
    if cut is not None:
        missing.add(cut)
    parent = {n - d: n - d for d in missing}

    def root(x):
        while x in parent:
            if x == parent[x]:
                return x
            x = parent[x]
        return n

    for d, x in (pos | short).items():
        if d == cut:
            continue
        assert 0 <= x <= n - d
        a, b = root(x), root(x + d)
        assert a != b, ("cycle", d, x)
        if a == n:
            a, b = b, a
        parent[a] = b
    labels = {x: root(x) for x in parent if root(x) != n}
    assert len(set(labels.values())) == r - len(short) + (cut is not None)
    return {frozenset(x for x in labels if labels[x] == a)
            for a in set(labels.values())}


def maximum(n, r, pos, groups):
    """Certify no higher slide, even allowing the short edges to vary."""
    assert parts(n, r, pos) == groups
    outside = set().union(*groups)
    for d, x in pos.items():
        split = parts(n, r, pos, cut=d)
        # Either the cut detaches a single label with no short contacts
        # outside the root tree, or it splits one of the outside trees.
        if x not in outside:
            singleton, = split - groups
            label, = singleton
            assert all(abs(label - t) > r for t in outside)
            assert label == x or (label == x + d and label + d > n)
        else:
            group = next(g for g in groups if x in g)
            assert x + d == max(group)
            # A higher pair must miss the whole component reachable by
            # short edges among outside trees. Its path then avoids group.
            reached = set(group)
            while True:
                size = len(reached)
                for other in groups:
                    if reached.isdisjoint(other) and any(
                        abs(a - b) <= r for a in reached for b in other
                    ):
                        reached.update(other)
                if len(reached) == size:
                    break
            assert all(not (x < t <= n - d or t > x + d) for t in reached)


def example(n, r, groups):
    """Construct a maximum with a star at the largest label of each group."""
    pos = {}
    for h, group in enumerate(groups, 1):
        a, *rest = sorted(group)
        z = max(group)
        g = n - z
        pos[n - a] = a - h
        for b, c in zip([a] + rest, rest):
            pos[z - b] = b
            pos[n - c] = b + g
    maximum(n, r, pos, set(groups))
    return pos


def exchange(n, r, pos, group, leaf, stats):
    before = parts(n, r, pos)
    outside = set().union(*before)
    z = max(group)
    edges = [(d, 2 * x + d - leaf) for d, x in pos.items()
             if leaf in (x, x + d)]
    (d, c), = edges
    assert c in group and leaf > min(group)
    v = c if leaf == z else z
    choices = []
    for j in range(1, r + 1):
        x, y = leaf - j, c - j
        if x in outside or y in outside or n - x in pos or n - y in pos:
            continue
        k = n - x
        w = v + k if leaf == z else v - k
        assert 0 <= w <= n
        if w not in outside:
            choices.append((j, x, y, k, w))
    assert len(choices) >= 2

    j, x, y, k, w = choices[0]
    branch, = parts(n, r, pos, cut=k) - before
    assert x in branch and y not in branch
    stats["w with x" if w in branch else "w with N"] += 1
    stats["top" if leaf == z else "internal label"] += 1
    h = choices[1][0] if w in branch else j
    short = {h: leaf - h}
    # These examples have ample separation between groups.
    free = sorted(set(range(1, r + 1)) - {h})
    for length, other in zip(free, sorted(before - {group}, key=max)):
        short[length] = max(other)
    assert not parts(n, r, pos, short)
    for length, a, b in [(k, v, w), (d, x, y)]:
        assert abs(a - b) == length
        pos[length] = min(a, b)
        assert not parts(n, r, pos, short)
    assert parts(n, r, pos) == (before - {group}) | {frozenset({leaf})}


def leaves(n, r, pos, isolated, request):
    groups = parts(n, r, pos)
    spare = set(range(1, r + 1))
    short = {}
    for group in sorted(groups, key=max):
        if max(group) in isolated:
            continue
        h = min(spare - request)
        short[h] = max(group)
        spare.remove(h)
    for x in sorted(isolated):
        h = min(h for h in spare if x + h not in isolated)
        short[h] = x
        spare.remove(h)
    assert not parts(n, r, pos, short)
    degree = Counter(v for h, x in (pos | short).items() for v in (x, x + h))
    assert all(n - x in pos and degree[x] == 1 for x in isolated)
    assert all(short[h] in isolated for h in request)


def run(r):
    stats = Counter()
    step = r + 1
    n = 56 * r * step
    groups = []
    for i in range(r):
        offsets = [(2 * r + 3 * i), 48 * r - i]
        if i % 2:
            offsets.append(16 * r + 3 * i)
        groups.append(frozenset(j * step for j in offsets))
    pos = example(n, r, groups)
    isolated = set()
    for group in groups[:r - 4]:
        leaf = sorted(group)[1]
        exchange(n, r, pos, group, leaf, stats)
        isolated.add(leaf)
    if r <= 12:
        requests = (set(p) for p in combinations(range(1, r + 1), r - 5))
    else:
        rng = Random(r)
        requests = (set(rng.sample(range(1, r + 1), r - 5)) for _ in range(50))
    for request in requests:
        leaves(n, r, pos, isolated, request)
        stats["requests"] += 1
    print(f"N={n} r={r}", dict(stats))


if __name__ == "__main__":
    # Force w to lie below the cut spoke at the first exchange.
    cases = [frozenset({340, 800}), frozenset({283, 742})]
    cases.extend(frozenset({i * 20}) for i in range(1, 9))
    pos = example(1000, 10, cases)
    stats = Counter()
    exchange(1000, 10, pos, cases[0], 800, stats)
    assert stats["w with x"] == 1
    print("N=1000 r=10", dict(stats))
    for r in [6, 8, 10, 12, 20, 50]:
        run(r)
