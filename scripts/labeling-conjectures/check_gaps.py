#!/usr/bin/env -S uv run --no-project
"""Constructions and checks for workbook/graceful-gaps.md."""

from itertools import pairwise, product
from pathlib import Path
from runpy import run_path


def cut_data(edges):
    """Yield gap, m+1 minus coverage, descent count and sum, positions."""
    m = len(edges)
    pos = [None] * (m + 1)
    cover, bad, index = ([0] * (m + 3) for _ in range(3))

    def mark(counts, lo, hi, value=1):
        if lo <= hi:
            counts[lo] += value
            counts[hi + 1] -= value

    for a, b in edges:
        a, b = min(a, b), max(a, b)
        assert 0 <= a < b <= m and pos[b - a] is None
        pos[b - a] = a
        mark(cover, a + 1, b)
    for d in range(1, m):
        a, b = pos[d], pos[d + 1]
        for lo, hi in ((a + 1, min(b, a + d)), (max(a + 1, b + d + 2), a + d)):
            mark(bad, lo, hi)
            mark(index, lo, hi, d)

    k, descents, total = m + 1, 0, 0
    for g in range(m + 2):
        k -= cover[g]
        descents += bad[g]
        total += index[g]
        yield g, k, descents, total, pos


def working_gaps(edges):
    """Yield (parent label, gap, first shifted length) in linear time."""
    for g, k, descents, _, _ in cut_data(edges):
        if not descents:
            for x in (g - k, g + k - 1):
                if 0 <= x <= len(edges):
                    yield x, g, k


def subdivisions(edges):
    """Yield (old edge length, gap, shorter new length) in linear time."""
    m = len(edges)
    for g, k, descents, j, pos in cut_data(edges):
        if k % 2 or descents > 1:
            continue
        a = k // 2
        d = j + 1 if descents else a
        if not 1 <= a <= d or d + a > m + 1:
            continue
        if descents:
            if not (pos[a] < g <= pos[a] + a and a <= j):
                continue
            if a > 1 and pos[a-1] < g <= pos[a-1] + a - 1:
                continue
        x, y = pos[d], pos[d] + d
        if y == g - a or x == g + a - 1:
            yield d, g, a


def insert(edges, x, g, t):
    def shift(y):
        return y if y < g else y + t

    return ([(shift(i), shift(j)) for i, j in edges]
            + [(shift(x), y) for y in range(g, g + t)])


def long_path(h):
    """Return P_h and the gap in its own coordinates. P_5 needs no gap."""
    base = {
        3: ([0, 2, 3], 2),
        4: ([0, 3, 2, 4], 2),
        5: ([0, 4, 3, 5, 2], None),
        6: ([0, 5, 2, 6, 4, 3], 5),
        7: ([0, 6, 3, 7, 2, 4, 5], 4),
        8: ([0, 7, 3, 8, 2, 5, 4, 6], 4),
        11: ([0, 10, 3, 11, 2, 8, 5, 9, 4, 6, 7], 6),
    }
    path, offset = [], 0
    while h not in base:
        assert h >= 9
        path.extend(offset + x for x in (0, h - 1, 2, h, 4, h - 2))
        h -= 6
        offset += 3
    suffix, gap = base[h]
    path.extend(offset + x for x in suffix)
    return path, None if gap is None else offset + gap


def two_stars(a, b, h, tip=True):
    """Label H(a,b,h) with A at 0, returning its edges, tip and optional gap."""
    m = a + b + h + 2
    leaves = []
    if h == 0:
        B, c, path, gap = 1, b + 2, [], 1
    elif not tip and h == 1:
        B, c, path, gap = 2, b + 3, [1], None
    elif not tip and h == 2:
        B, c, path, gap = 1, b + 5, [b + 4, 2], None
        leaves = [b + 3]
    elif h == 1 and b % 2:
        B, c, path, gap = b + 3, b + 4, [1], (b + 5) // 2
        leaves = [b + 2]
    elif h == 1:
        s = b // 2
        B, c, path, gap = 1, 3*s + 4, [2*s + 3], s + 2
        leaves = list(range(s + 2, 2*s + 3))
    elif h == 2:
        B, c, path, gap = 1, 2*b + 4, [b + 2, 2*b + 3], b + 3
        leaves = list(range(b + 3, 2*b + 3))
    elif tip and h == 5:
        B, c, path, gap = 2, b + 8, [3, 6, 4, 5, 1], 4
        leaves = [b + 7]
    else:
        B, c = 2, b + h + 2
        p, g = long_path(h)
        path = [x + 1 for x in p]
        gap = g + 1 if tip else None
    leaves.extend(range(c + 1, m + 1))
    used = [0, B, c] + path + leaves
    others = set(range(m + 1)).difference(used)
    assert len(set(used)) == len(used) and len(path) == h
    assert len(leaves) == a and len(others) == b
    edges = [(0, c), (B, c), *pairwise([c] + path)]
    edges.extend((0, v) for v in leaves)
    edges.extend((B, v) for v in sorted(others))
    return edges, path[-1] if h else c, gap


def check_insert(edges, root, gap):
    m = len(edges)
    k = gap - root if root < gap else root + 1 - gap
    assert (root, gap, k) in working_gaps(edges)
    for t in (1, 3, m + 2):
        enlarged = insert(edges, root, gap, t)
        lengths = sorted(abs(i - j) for i, j in enlarged)
        assert lengths == list(range(1, m + t + 1))
    return k


def check_small_gaps():
    """Compare the two linear tests with direct insertion on small trees."""
    for m in range(6):
        for pos in product(*(range(m + 1 - d) for d in range(1, m + 1))):
            edges = [(x, x + d) for d, x in enumerate(pos, 1)]
            seen = {0}
            for _ in range(m):
                for x, y in edges:
                    if x in seen or y in seen:
                        seen.update((x, y))
            if len(seen) != m + 1:
                continue

            leaves, splits = set(), set()
            for g in range(m + 2):
                new = [x + (x >= g) for x in range(m + 1)]
                lengths = [new[y] - new[x] for x, y in edges]
                palette = set(range(1, m + 2))
                for x in range(m + 1):
                    k = abs(new[x] - g)
                    if set(lengths + [k]) == palette:
                        leaves.add((x, g, k))
                for i, (x, y) in enumerate(edges):
                    other = lengths[:i] + lengths[i+1:]
                    added = [abs(new[x] - g), abs(new[y] - g)]
                    if set(other + added) == palette:
                        splits.add((i + 1, g, min(added)))
            assert leaves == set(working_gaps(edges))
            assert splits == set(subdivisions(edges))
    print("Both linear tests agree with direct checks through six vertices")


def check_attachment(edges, x, g, k, central, pairs):
    """Attach stars of the stated sizes in one gap, in either orientation."""
    r = len(pairs)
    assert 0 <= r < k
    count = central + 2 * sum(pairs)
    t = k + r + count
    M = 2 * k + count - 1
    # Assign children in consecutive rows using nonzero residues mod 2l+1.
    parents = list(range(k + count, k + t))
    new = [(0, p) for p in parents]
    nxt = k
    for j in range(max(pairs, default=0)):
        width = 2 * sum(d > j for d in pairs)
        for i in range(1, width + 1):
            p = M + i - (2 * i) % (width + 1)
            new.append((p, nxt))
            nxt += 1
    new.extend((M, y) for y in range(nxt, nxt + central))
    sizes = [sum(a == p for a, _ in new) for p in parents]
    expected = [central, *pairs, *pairs] + [0] * (k - 1 - r)
    assert sorted(sizes) == sorted(expected)
    assert sorted(v for _, v in new) == list(range(k, k + t))

    def shift(v):
        return v + (v >= g) * t

    def place(v):
        return shift(x) + (v if x < g else -v)

    final = [(shift(u), shift(v)) for u, v in edges]
    final.extend((place(u), place(v)) for u, v in new)
    n = len(edges) + t
    assert {v for e in final for v in e} == set(range(n + 1))
    assert sorted(abs(u - v) for u, v in final) == list(range(1, n + 1))


def check_construction():
    for a, b, h in product((1, 2, 3, 8), (1, 2, 5, 6), range(24)):
        edges, root, gap = two_stars(max(a, b), min(a, b), h)
        k = check_insert(edges, root, gap)
        assert h < 3 or k <= 3
        for r in range(k):
            check_attachment(edges, root, gap, k, 3, list(range(2, r + 2)))
        if h == 2 and a == 1:
            continue  # the arm at A is itself a two-edge path
        edges, _, _ = two_stars(a - 1, b, h, tip=False)
        m = a + b + h + 2
        check_insert(edges + [(0, m)], m, 0)
    print("Leaf and star attachments checked on two stars with a path")


def distances(adj, x):
    todo, dist = [x], {x: 0}
    for y in todo:
        for z in adj[y]:
            if z not in dist:
                dist[z] = dist[y] + 1
                todo.append(z)
    assert len(dist) == len(adj)
    return dist


def check_components():
    scripts = Path(__file__).parents[1]
    path = scripts / "graceful-sliding" / "check_counterexample.py"
    table = run_path(str(path))["LENGTH"]
    example = {20: 34, 21: 41, 23: 12, 25: 24, 26: 18,
               28: 34, 29: 36, 30: 14, 32: 17}
    found = False
    for row in [(22, 24, 25, 15), (25, 22, 24, 15), (22, 15, 24, 25)]:
        count = 0
        t = list(table)
        t[16], t[19], t[31], t[32] = row
        for t[25], t[26] in [(1, 8), (8, 1)]:
            choices = [[u for u in (v - t[v], v + t[v]) if 0 <= u <= 52]
                       for v in range(1, 53)]
            for parents in product(*choices):
                count += 1
                edges = list(enumerate(parents, 1))
                adj = [[] for _ in range(53)]
                for x, y in edges:
                    adj[x].append(y)
                    adj[y].append(x)
                assert not list(subdivisions(edges))
                gaps = set(working_gaps(edges))
                for x, g, k in gaps:
                    if g in (0, 53):
                        assert len(adj[x]) > 1
                        continue
                    assert 25 <= g <= 27 and 14 <= k <= 17
                    if len(adj[x]) == 1:
                        d = distances(adj, x)
                        y = max(d, key=d.get)
                        assert d[y] < max(distances(adj, y).values())
                if row[:2] == (22, 24) and all(
                    parents[x - 1] == y for x, y in example.items()
                ):
                    assert (13, 27, 14) in gaps
                    assert max(distances(adj, 13).values()) == 7
                    assert max(distances(adj, 23).values()) == 8
                    check_insert(edges, 13, 27)
                    found = True
        assert count == 1024
    assert found
    print("No subdivision or diameter extension in the six components")


if __name__ == "__main__":
    check_small_gaps()
    check_construction()
    check_components()
