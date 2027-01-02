#!/usr/bin/env -S uv run --no-project
"""The two passes and the separate three-group case of graceful-early-leaves."""

from collections import defaultdict
from itertools import permutations, product

from check_odd_levels import color
from check_slot_residues import columns
from check_slot_terminal import terminal


def categories(groups):
    result = [[], [], [], []]
    for i, g in enumerate(groups):
        s = len(g)-g.count(0)
        assert min(g) >= 0 and len(g) % 2
        k = (0 if s == len(g) else 1) if s % 2 else (2 if s else 3)
        result[k].append(i)
    return result


def walk(groups, order):
    """Emit (group, live) in child slot order, first outward then back."""
    a, c, b, d = order
    result = []
    k = 0

    def step(i, sign, active):
        nonlocal k
        if sign < 0:
            k -= 1
        assert line[k] == i
        result.append((i, active))
        if sign > 0:
            k += 1

    def forward(i, count, active):
        assert count > 0 and count % 2
        for _ in range(count//2):
            step(i, 1, active)
            step(i, -1, active)
        step(i, 1, active)

    line = a+c+b+d
    zeros = [g.count(0) for g in groups]
    live = [len(g)-z for g, z in zip(groups, zeros)]
    for i in a+c:
        forward(i, live[i], True)
    for i in b:
        forward(i, live[i]-1, True)
    for i in reversed(b):
        step(i, -1, True)
    assert len(result) == sum(live)
    for i in reversed(c):
        step(i, -1, False)
    for i in c:
        forward(i, zeros[i]-1, False)
    for i in b+d:
        forward(i, zeros[i], False)
    assert k == len(groups) and len(result) == sum(map(len, groups))
    return result


def candidates(groups, parts, p):
    """A constant number of orders suffices in the two passes."""
    yield parts
    a, c, b, d = parts
    mark = [next((v % 2 for v in g if v), 0) for g in groups]
    active = [len(g)-g.count(0) for g in groups]

    def start(j, ids):
        return [g if i != j else ids+[x for x in g if x not in ids]
                for i, g in enumerate(parts)]

    for i in (0, 1):
        block = parts[i]
        if not block:
            continue
        u = block[0]
        v = next((z for z in block if mark[z] != mark[u]), None)
        if v is None:
            continue
        other = [z for z in block if z not in (u, v)]
        for x, y in [(u, v), (v, u)]:
            yield start(i, [x, y])
            if other:
                yield start(i, [other[0], x, y])

    mixed = [i for i in b if len({v % 2 for v in groups[i] if v}) == 2]
    r = sum(active[i] for i in a+c)
    if mixed:
        u = mixed[0]
        yield start(2, [u])
        v = next((i for i in b if active[i] % 4 == 0 and i != u), None)
        if v is not None:
            yield start(2, [v, u])
        mixed = set(mixed)
        fixed = next((z for z in b if z not in mixed), None)
        if fixed is not None:
            for pos in (1, 2):
                other = next((z for z in b if z not in (u, fixed)), None)
                if pos == 2 and other is None:
                    continue
                mid = [] if pos == 1 else [other]
                if color(r, p) != color(r+pos, p):
                    yield start(2, [u]+mid+[fixed])
                    yield start(2, [fixed]+mid+[u])
        return
    reps = {(mark[i], active[i] % 4 == 0): i for i in b}
    for (x, y), i in reps.items():
        j = reps.get((1-x, not y))
        if j is not None:
            yield start(2, [i, j])
            yield start(2, [j, i])
            return


def arrange(groups, parts, m, p):
    result = walk(groups, parts)
    slots = defaultdict(list)
    for z, (i, live) in enumerate(result[:m]):
        assert live
        slots[i].append(z)
    counts = [None]*m
    swap = None
    for i, positions in slots.items():
        pos = sorted(positions, key=lambda z: color(z, p))
        vals = sorted((v for v in groups[i] if v), key=lambda v: v % 2)
        for z, v in zip(pos, vals, strict=True):
            counts[z] = v
        x, y = pos[0], pos[-1]
        if color(x, p) != color(y, p) and (counts[x]+counts[y]) % 2:
            swap = x, y
    if sum(color(i, p)*v for i, v in enumerate(counts)) % 2:
        if swap is None:
            return None
        x, y = swap
        counts[x], counts[y] = counts[y], counts[x]
    return result, counts


def choose(groups):
    parts = categories(groups)
    m = sum(len(g)-g.count(0) for g in groups)
    p = sum(map(sum, groups)) % 2
    for order in candidates(groups, parts, p):
        choice = arrange(groups, order, m, p)
        if choice is not None:
            return order, *choice
    return None


def finish(M, edges, parents, counts, first, last, high):
    h, l = terminal(counts) if counts else ([], [])
    for j, z in zip(h+l, columns(h, l)):
        v = last-z//2 if (z+high) % 2 else first+z//2
        edges.append((parents[j], v))
    assert len(edges) == M
    assert sorted(v for u, v in edges) == list(range(1, M+1))
    assert sorted(abs(v-u) for u, v in edges) == list(range(1, M+1))
    return edges


def label(groups):
    """Return ordered pairs of parent and child labels, or None on failure."""
    assert len(groups) % 2 == 1
    choice = choose(groups)
    if choice is None:
        return None
    parts, vertices, counts = choice
    n = len(groups)
    M = n+len(vertices)+sum(counts)
    order = sum(parts, [])
    places = [M-i//2 if i % 2 == 0 else 1+i//2 for i in range(M)]
    roots = dict(zip(order, places))
    edges = [(0, z) for z in roots.values()]
    assigned = defaultdict(list)
    for t, (i, live) in enumerate(vertices):
        edges.append((roots[i], places[n+t]))
        assigned[i].append(counts[t] if live else 0)
    assert all(sorted(assigned[i]) == sorted(g) for i, g in enumerate(groups))
    y = n+len(vertices)
    assert y % 2 == 0
    return finish(M, edges, places[n:n+len(counts)], counts,
                  y//2+1, M-y//2, 1)


def three(a, b, c, s, t):
    """Positive counts at Y1, H1, H3, then direct leaves at H2 and Y2."""
    demand = [b, a, s, t, c]
    assert min(demand) > 0
    p = sum(demand) % 2
    if sum(color(i, p)*v for i, v in enumerate(demand)) % 2:
        return None
    M = 6+sum(demand)
    edges = [(0, M), (0, 2), (0, M-2), (M, 1), (2, M-1), (M-2, M-3)]
    return finish(M, edges, [M-1, 1, M-2, 2, M-3], demand, 3, M-4, 0)


def compare(groups):
    parts = categories(groups)
    p = sum(map(sum, groups)) % 2
    m = sum(len(g)-g.count(0) for g in groups)
    direct = any(arrange(groups, list(map(list, o)), m, p) is not None
                 for o in product(*(permutations(z) for z in parts)))
    assert direct == (label(groups) is not None)


def main():
    # Direct permutations for small representatives of all four parts.
    samples = [[1], [2], [2, 2, 2], [1, 1, 1], [1, 2, 1]]
    samples += [g+[0, 0] for g in samples[:4]]
    samples += [[1, 1, 0], [1, 2, 0], [2, 2, 0],
                [1]*4+[0], [2]*4+[0], [0]]
    for tree in product(samples, repeat=3):
        compare(tree)
    for row in product(samples[9:14], repeat=3):
        compare([[1], [2, 0, 0], *row])
    for a, b, c, s, t in product((2, 4), (1, 3), (1, 5), (2, 6), (2, 8)):
        assert three(a, b, c, s, t) is not None
        assert label([[a], [b]+[0]*t, [c]+[0]*s]) is None
    print('Checked both passes, their parity criterion and three groups.')


if __name__ == '__main__':
    main()
