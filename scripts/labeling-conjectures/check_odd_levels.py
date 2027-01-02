#!/usr/bin/env -S uv run --no-project
"""Construct and check the orders in graceful-odd-levels.md."""

from collections import defaultdict
from itertools import combinations, permutations, product

from check_levels import arrays, transition
from check_slot_residues import columns
from check_slot_terminal import terminal


def color(i, p):
    return (i+p)//2 % 2


def bit(types, p):
    """Types (mark, half-length) of uniform odd blocks in their slot order."""
    s = t = 0
    for i, (a, d) in enumerate(types):
        s ^= a & (color(i, p) ^ t ^ (d & (1 ^ p ^ (i % 2))))
        t ^= d
    return s


def det(x, y):
    return (x[0] & y[1]) ^ (x[1] & y[0])


def add(x, y):
    return x[0] ^ y[0], x[1] ^ y[1]


def transpose(order, i, j):
    order[i], order[j] = order[j], order[i]


def choose(groups, kind, p, target=0):
    """Find the requested bit, with arbitrary positions for each family."""
    n = len(kind)
    base = [None]*n
    types = []
    for children, slots in groups:
        for v, i in zip(children, slots, strict=True):
            base[i] = v
        reps = {kind[v]: v for v in children}
        types.append(reps)
    if bit([kind[v] for v in base], p) == target:
        return base

    def put(order, i, v):
        transpose(order, i, order.index(v))

    def attempt(order, i, j):
        if bit([kind[v] for v in order], p) == target:
            return order
        transpose(order, i, j)
        if bit([kind[v] for v in order], p) == target:
            return order
        transpose(order, i, j)

    # A triangle of distinct types cannot give three zero derivatives.
    for (_, slots), reps in zip(groups, types):
        if len(reps) >= 3:
            i, j = sorted(slots)[:2]
            for u, v in combinations(list(reps.values())[:3], 2):
                order = base[:]
                put(order, i, u)
                put(order, j, v)
                found = attempt(order, i, j)
                if found is not None:
                    return found
            raise AssertionError('triangle')

    # The families left have at most two types each.
    for (_, slots), reps in zip(groups, types):
        if len(reps) != 2:
            continue
        u, v = reps.values()
        slots = sorted(slots)
        for i, j in zip(slots, slots[1:]):
            order = base[:]
            put(order, i, u)
            put(order, j, v)
            found = attempt(order, i, j)
            if found is not None:
                return found
            for (_, other), pair in zip(groups, types):
                if len(pair) != 2 or not det(add(*reps), add(*pair)):
                    continue
                a = next((r for r in other if i < r < j), None)
                b = next((r for r in other if r < i or r > j), None)
                if a is None or b is None:
                    continue
                x, y = pair.values()
                put(order, a, x)
                put(order, b, y)
                for _ in range(2):
                    found = attempt(order, i, j)
                    if found is not None:
                        return found
                    transpose(order, a, b)
                raise AssertionError('crossing')
    return None


def rows(groups, steps, kids, degree):
    """Choose a whole run of ordinary odd levels up to the next test."""
    start = [None]*sum(len(g) for g, _ in groups)
    for group, places in groups:
        for v, z in zip(group, places, strict=True):
            start[z] = v

    def follow(order, key=None, first=()):
        seq = [order]
        for i in range(steps):
            seq.append([v for w in seq[-1]
                        for v in (first if w == key else kids[w])])
        return seq

    seq = follow(start)
    p = sum(degree[v] for v in seq[-1]) % 2

    def success(test):
        return sum(color(i, p)*(degree[v] % 2)
                   for i, v in enumerate(test[-1])) % 2 == 0

    if success(seq):
        return seq
    kind = {v: (degree[v] % 2, 0) for v in seq[-1]}
    for level in seq[-2::-1]:
        for w in level:
            children = kids[w]
            assert len(children) % 2
            u = children[0]
            v = next((v for v in children if kind[u][0] != kind[v][0]), None)
            if v is not None:
                rest = [z for z in children if z not in (u, v)]
                x, *others = rest
                for trio in [[u, v, x], [v, u, x], [x, u, v], [x, v, u]]:
                    new = follow(start, w, trio+others)
                    if success(new):
                        return new
                raise AssertionError('three odd blocks')
            d = (len(children)//2+sum(kind[v][1] for v in children)) % 2
            kind[w] = kind[u][0], d
    order = choose(groups, {v: kind[v] for v in start}, p)
    if order is not None:
        result = follow(order)
        assert success(result)
        return result
    return None


def label(levels):
    """Input is the positive counts at successive levels, in BFS order."""
    parent, degree, kids = arrays(levels)
    M = len(parent)-1
    value = [0]*(M+1)
    if len(levels) == 1:
        return list(range(M+1))
    if any(len(a) % 2 == 0 for a in levels):
        return None
    lo, hi, side = 1, M, 1
    groups = [(kids[0], list(range(degree[0])))]
    top = 1
    while top < len(levels):
        bottom = top
        while (bottom+1 < len(levels)
               and all(c % 2 for c in levels[bottom])):
            bottom += 1
        seq = rows(groups, bottom-top, kids, degree)
        if seq is None:
            return None
        final = bottom+1 == len(levels)
        counts = [degree[v] for v in seq[-1]]
        if final:
            h, l = terminal(counts)
            places, switch = columns(h, l), False
        else:
            h, l, places, switch = transition(counts)
        families = defaultdict(list)
        for j, z in zip(h+l, places):
            families[j].append(z)
        groups = [(kids[v], families[i]) for i, v in enumerate(seq[-1])]
        if final:
            last = [None]*sum(counts)
            for children, slots in groups:
                for v, z in zip(children, slots, strict=True):
                    last[z] = v
            seq.append(last)
        for level in seq:
            for v in level:
                if side:
                    value[v] = hi
                    hi -= 1
                else:
                    value[v] = lo
                    lo += 1
                side ^= 1
        side ^= int(switch)
        top = bottom+1
    assert sorted(value) == list(range(M+1))
    assert sorted(abs(value[v]-value[parent[v]]) for v in range(1, M+1)
                  ) == list(range(1, M+1))
    return value


def audit():
    cases = 0
    for sizes in [(1, 2), (2, 3), (1, 3, 2)]:
        n = sum(sizes)
        order = [[i for i in range(n) if i % len(sizes) == j]
                 for j in range(len(sizes))]
        pattern = [*range(n)]
        families = []
        for a in reversed(sizes):
            families.append(pattern[:a])
            pattern = pattern[a:]
        for slots in [list(range(n)), [i for g in order for i in g]]:
            groups = [(g, [slots[i] for i in g]) for g in families]
            options = [list(permutations(g)) for g in families]
            for u in product(product(range(2), repeat=2), repeat=n):
                possible = set()
                for arrangement in product(*options):
                    vals = [None]*n
                    for batch, (_, positions) in zip(arrangement, groups):
                        for v, i in zip(batch, positions):
                            vals[i] = u[v]
                    word = [a for a, d in vals for _ in range(1+2*d)]
                    for p in (0, 1):
                        b = sum(color(i, p)*x for i, x in enumerate(word)) % 2
                        assert bit(vals, p) == b
                        possible.add((p, b))
                for p, b in product((0, 1), repeat=2):
                    w = choose(groups, dict(enumerate(u)), p, b)
                    assert (w is not None) == ((p, b) in possible)
                    if w is not None:
                        assert bit([u[v] for v in w], p) == b
                        for g, slots0 in groups:
                            assert {w[i] for i in slots0} == set(g)
                cases += 1
    print('Compared', cases, 'short type lists with direct permutations.')


def main():
    audit()
    examples = [
        [[3], [3, 1, 1], [1, 1, 1, 3, 1], [2, 2, 2, 1, 1, 1, 1]],
        [[3], [1, 2, 2], [3, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1]],
    ]
    for n in (3, 5, 7):
        for h in (2, 4, 7):
            tree = [[n]]
            for i in range(h-2):
                row = [1]*sum(tree[-1])
                row[i % len(row)] = 3
                tree.append(row)
            m = sum(tree[-1])
            examples.extend(tree+[[2]*i+[1]*(m-i)] for i in range(m+1))
    for tree in examples:
        assert label(tree) is not None
    print('Checked', len(examples), 'tree labelings.')


if __name__ == '__main__':
    main()
