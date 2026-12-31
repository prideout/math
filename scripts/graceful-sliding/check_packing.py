# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Exercise the two-mark lemma on prescribed search paths.

The copies have marks at their ends. Almost every interior label in
the later copies belongs to a single tree. Reassigning branches during
the search can change which ordinary tree contains an interior label.
Check every slide on a full graceful tree, allowing fresh completions
of each prefix as in the packing theorem.
"""

import argparse
from collections import Counter
from itertools import pairwise

from check_arms import parts
from check_copies import complete


A, B = 20, 50
C, U, V = 23, 32, 33
J = range(A, B + 1)
INNER = range(A + 1, B)
MODES = ("ordinary", "other-mark", "detached", "nonlocal")


def build(depth, mode):
    m = 100 + 16 * depth
    lengths = [(5 + 2 * j) * m + j * j for j in range(depth + 1)]
    sites = [25 + j % 4 for j in range(depth)]
    p, occupied = {}, set()
    end = 3 * lengths[-1] + m

    def insert(x, y):
        h = abs(x - y)
        assert h >= m and h not in p
        p[h] = min(x, y)
        occupied.update(t for t in (x, y) if t >= m)

    def bridge(x, y):
        nonlocal end
        while end - x in p or end - y in p:
            end += 1
        insert(x, end)
        insert(y, end)
        end += 1

    # One repetition in J. Default spokes will belong to C.
    insert(U, U + lengths[0])
    insert(V, U + lengths[0])
    bridge(0, C)
    for site, (h, k) in zip(sites, pairwise(lengths)):
        for mark in A, B:
            bridge(mark, mark + h)
        # The path from site+h back to C begins with the next length.
        # On replacing this edge the branch will move to site in J.
        insert(site + h, site + h + k)
        bridge(C, site + h + k)

    last = A + lengths[-1]
    if mode == "other-mark":
        bridge(B, last)
    elif mode == "detached":
        assert depth
        bridge(sites[-1] + lengths[-2], last)
    elif mode == "nonlocal":
        bridge(1, last)

    # Fill all unused lengths by spokes. Divert a spoke when its upper
    # endpoint already has a parent, using a different fresh label.
    n = end + 2 * m
    fresh = iter(range(55, m))
    special = {h + i for h in lengths for i in J}
    for h in sorted(occupied.difference(p)):
        x = next(i for i in fresh if h + i not in occupied | special | p.keys())
        assert h + x <= n
        p[h] = x
    for h in range(m, n + 1):
        p.setdefault(h, 0)
    c = parts(n, p)
    assert c.root(U) == c.root(V)
    assert len({c.root(x) for x in J}) == 30
    for h in lengths[:-1]:
        assert all(c.root(x + h) == c.root(x) for x in (A, B))
        assert all(c.root(x + h) in {c.root(C), c.root(U)} for x in INNER)
    target = {"ordinary": C, "other-mark": B, "detached": C, "nonlocal": 1}
    assert c.root(last) == c.root(target[mode])
    return n, m, lengths, sites, p


def routes(cut, before, after, tips, reserve):
    """Try the two orientations using B to reach the detached pieces."""
    reps = {cut.root(i): i for i in J}
    far = {cut.root(x): (x, y) for x, y in tips if cut.root(x) not in reps}
    ends = before | after
    assert len(before) == len(after) == 2
    assert ends <= reps.keys() | far.keys()
    left = sorted(before - after, key=lambda u: u in reps)
    right = sorted(after - before, key=lambda u: u in reps)
    hub = cut.root(B)
    for order in (right, right[::-1]):
        # Short edges and matching paths are on the actual labels.
        path = list(reserve)
        excluded = ends | {hub, cut.root(A)}
        for u, v in zip(left, order):
            if u in far or v in far:
                if hub in ends and hub not in (u, v):
                    break
                if u in far:
                    path.append(far[u])
                    u = hub
                if v in far:
                    path.append(far[v])
                    v = hub
            if u == v:
                continue
            x, y = reps[u], reps[v]
            used = {abs(i - j) for i, j in path}
            z = next(i for i in J if cut.root(i) not in excluded
                     and len(used | {abs(x - i), abs(i - y)}) == len(used) + 2)
            excluded.add(cut.root(z))
            path.extend([(x, z), (z, y)])
        else:
            if len({abs(x - y) for x, y in path}) == len(path):
                return path, len(ends & far.keys())
    raise AssertionError("no route")


def exercise(depth, mode, counts):
    n, m, lengths, sites, p = build(depth, mode)
    for i in reversed(range(depth + 1)):
        h = lengths[i]
        old = p.pop(h)
        new = A if i == depth else sites[i]
        cut = parts(n, p)
        reserve = []
        if i == depth and mode == "nonlocal":
            reserve = [(new + h, new + h + 1)]
            assert cut.link(*reserve[0])

        tips = [(sites[j] + lengths[j], B + lengths[j])
                for j in (i - 1, i) if 0 <= j < depth]
        before = {cut.root(x) for x in (old, old + h)}
        after = {cut.root(x) for x in (new, new + h)}
        short, detached = routes(cut, before, after, tips, reserve)
        assert len(short) <= 6
        p[h] = old
        tree = complete(n, m, p, short)
        tree[h] = p[h] = new
        parts(n, tree)
        counts[detached] += 1

    result = parts(n, p)
    assert len({result.root(i) for i in INNER}) == len(INNER)
    assert len({result.root(i) for i in J}) >= 30
    for j, site in enumerate(sites):
        assert result.root(site) == result.root(site + lengths[j])
    return n + 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=8)
    counts = Counter()
    for d in range(parser.parse_args().depth + 1):
        size = max(exercise(d, mode, counts) for mode in MODES
                   if d or mode != "detached")
        print(f"Depth {d}, up to {size} labels", flush=True)
    print("Slides by number of ends missing J", dict(sorted(counts.items())))
