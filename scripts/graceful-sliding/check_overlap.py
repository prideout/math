# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""All nonisolated trees in the width-three band are connected.

For each boundary partition, a vertex of the overlap graph represents
a slide component of the remaining choices. Two vertices are adjacent
when they share a word of deviations. Loops in this graph are retained.
"""

from collections import Counter, defaultdict
from itertools import product


def first(i):
    return max(0, (i - 2) // 2)


def moves(i):
    return range(first(i), i - first(i) + 1)


def canonical(word):
    keys = list(dict.fromkeys(word))
    return bytes(keys.index(x) for x in word)


def boundaries():
    states = [(0, bytes([0, 1]))]
    step = []
    for i, w in states:
        row = {}
        b = first(i)
        for p in moves(i):
            x, y = w[2 * (p - b)], w[2 * (i - p - b) + 1]
            if x == y:
                continue
            v = w.replace(bytes([x]), bytes([y]))
            if first(i + 1) > b:
                if set(v) != set(v[2:]):
                    continue
                v = v[2:]
            else:
                v += bytes([100, 101])
            target = (i + 1 if i < 4 else 3, canonical(v))
            if target not in states:
                states.append(target)
            row[2 * p - i] = states.index(target)
        step.append(row)
    assert len(states) == 98
    return states, step


def words(state, d):
    i, w = state
    n = i + d
    b = first(i)
    e = i - b
    v = list(range(20, 20 + n - 2 * b + 1))
    for x in range(b, e + 1):
        v[x - b], v[n - x - b] = w[2 * (x - b) : 2 * (x - b) + 2]
    assert len(set(v)) == d + 1
    for choice in product(*(moves(j) for j in range(i, n))):
        z = bytes(v)
        for j, p in enumerate(choice):
            a, c = z[p - b], z[p + d - j - b]
            if a == c:
                break
            z = z.replace(bytes([a]), bytes([c]))
        else:
            yield tuple(2 * p - i - j for j, p in enumerate(choice))


def start(states, d):
    appearances = defaultdict(set)
    sizes = []
    for s, state in enumerate(states):
        remaining = set(words(state, d))
        row = []
        while remaining:
            queue = [min(remaining)]
            remaining.remove(queue[0])
            for t in queue:
                appearances[t].add((s, len(row)))
                for i in range(d):
                    for x in range(-3, 4):
                        v = t[:i] + (x,) + t[i + 1 :]
                        if v in remaining:
                            queue.append(v)
                            remaining.remove(v)
            row.append(len(queue))
        sizes.append(row)
    meet = defaultdict(set)
    for group in appearances.values():
        for v in group:
            meet[v].update(group)
    return sizes, meet


def advance(step, sizes, meet):
    parents = defaultdict(list)
    result = []
    for s, choices in enumerate(step):
        # Nodes with fixed first deviation x and a component of the tail.
        remaining = {
            (x, (a, j))
            for x, a in choices.items()
            for j in range(len(sizes[a]))
        }
        row = []
        while remaining:
            queue = [min(remaining)]
            remaining.remove(queue[0])
            for x, v in queue:
                for y, t in choices.items():
                    if x == y:
                        continue
                    for u in meet[v]:
                        if u[0] == t and (y, u) in remaining:
                            remaining.remove((y, u))
                            queue.append((y, u))
                parents[v].append((x, (s, len(row))))
            total = sum(sizes[a][j] for _, (a, j) in queue)
            if total >= 4:
                assert any(sizes[a][j] >= 4 for _, (a, j) in queue)
            row.append(total)
        result.append(row)
    # An overlap needs the same first deviation and a tail overlap.
    common = defaultdict(set)
    for v, neighbors in meet.items():
        for x, p in parents[v]:
            for u in neighbors:
                common[p].update(q for y, q in parents[u] if x == y)
    return result, common


def profile(sizes, meet):
    # Exact graph on large vertices. Their names include the state.
    large = {v for v in meet if sizes[v[0]][v[1]] >= 4}
    names = {}
    number = Counter()

    def order(a):
        return a[0], sorted(u[0] for u in meet[a] & large), a[1]

    for v in sorted(large, key=order):
        names[v] = v[0], number[v[0]]
        number[v[0]] += 1

    def contacts(v):
        return tuple(sorted(names[u] for u in meet[v] & large))

    graph = tuple(sorted((names[v], contacts(v)) for v in large))
    remaining = set(meet) - large
    pieces = set()

    def label(v):
        return v[0], sizes[v[0]][v[1]], contacts(v)

    # Keep the labeled adjacency matrix of each connected piece.
    # Any ordering works if the two resulting profiles are equal.
    while remaining:
        q = [remaining.pop()]
        for v in q:
            for u in meet[v] & remaining:
                remaining.remove(u)
                q.append(u)
        q.sort(
            key=lambda v: (label(v), sorted(map(label, meet[v] - large)), v)
        )
        pieces.add(
            tuple(
                (label(v), tuple(j for j, u in enumerate(q) if u in meet[v]))
                for v in q
            )
        )
    return graph, pieces


def check():
    states, step = boundaries()
    for n in (2, 3):
        sizes, _ = start(states[:1], n)
        assert len(sizes[0]) == 1
    sizes, meet = start(states, 4)
    keep = {}
    expected = Counter()
    for d in range(4, 23):
        root = sorted(sizes[0])
        expected[d] = expected[d - 4] + expected[d - 10] + 2 * (d == 11)
        assert root[-1] >= 4 and root[:-1] == [1] * expected[d]
        assert len(meet) == sum(map(len, sizes))
        if d >= 20:
            a, b = keep[d] = profile(sizes, meet)
            print(f"d={d} components={len(meet)} large={len(a)} types={len(b)}")
        if d < 22:
            sizes, meet = advance(step, sizes, meet)
    assert keep[20] == keep[22]
    print("Identical profiles at 20 and 22")


if __name__ == "__main__":
    check()
