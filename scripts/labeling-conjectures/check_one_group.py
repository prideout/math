#!/usr/bin/env -S uv run --no-project
"""Earlier leaves with a single group without them. See graceful-one-group."""

from collections import Counter
from itertools import combinations, product

from check_early_leaves import categories, label, three, walk
from check_mixed_centers import audit, finish
from check_slot_residues import columns

# Rows give the first position still needed, high and low parents and cuts.
BOTH = [(-3, 0, 1), (-2, 0, 2)]
SPECIAL = [
    (0, [-3, 0], [0, -3], BOTH),
    (1, [0, -3, -2, 2], [2, -2, -3], [(-3, 1, 2), (-2, 1, 3)]),
    (1, [-2, -3, -2, 3, 4], [0, -3, 2], BOTH),
    (2, [-2, -2, 4, 1, 5], [0, 3], [(-3, 0, 1), (-2, 3, 2)]),
    (3, [-2, -3, 1, -2, 4, 4], [0, -3, 2], BOTH),
    (4, [-2, -2, 1, -3, 2, 5, 5], [0, -3, 3], BOTH),
    (3, [-2, 2, -2, 3, 3], [0, 1], []),
]
LONG = {
    6: [-3, -2, -2, 1, 6],
    7: [-2, -2, -3, 1, 2, 7],
    8: [-2, -3, 1, -2, 2, 3, 8],
    9: [-2, -2, -3, 3, 2, 1, 4, 9],
    10: [-2, -3, 1, 2, -2, 3, 4, 5, 10],
}
SINGLE = {
    6: [-2, -2, 1, 6],
    9: [-2, 2, -2, 1, 4, 3, 9],
    10: [-2, 2, 1, -2, 3, 4, 5, 10],
    11: [-2, 2, 1, -2, 4, 3, 6, 5, 11],
    12: [-2, 2, 1, -2, 4, 5, 3, 7, 6, 12],
    13: [-2, 2, 1, -2, 4, 5, 6, 3, 7, 8, 13],
}


def grow(x, single=False):
    table = SINGLE if single else LONG
    y = next(j for j in table if x >= j and (x-j) % 5 == 0)
    high = table[y][:]
    for z in range(y, x, 5):
        high.extend([z-4, z-3, z-2, z-1, z+5])
    return x-4, high, [0] if single else [0, -3], [] if single else BOTH


def verify_rows():
    for row in SPECIAL:
        audit(row)
    for single, table in enumerate((LONG, SINGLE)):
        for start in table:
            for x in (start, start+15):
                q, h, l, cuts = grow(x, single)
                audit((q, h, l, cuts))
                assert len(h) == x-1-single and len(h)-len(l) == q+1
                expected = Counter(range(q))
                expected.update([-2, -2, x])
                if not single:
                    expected.update([-3, -3])
                assert Counter(h+l) == expected


def enough(row, demand):
    q, H, L, cuts = row
    missing = demand.copy()
    missing.subtract(H+L)
    for j, _, _ in cuts:
        if missing[j] < 0 or missing[j] % 2:
            return False
        missing[j] = 0
    return all(v >= 0 for v in missing.values()) and (
        set(+missing) == set(range(q, max(demand)+1)))


def choice(d):
    single = -3 not in d
    for row in SPECIAL:
        if enough(row, d):
            return row
    for j in range(6, min(max(d), 8)+1):
        if single and j in (7, 8):
            continue
        if d[j] >= 2 and enough(row := grow(j, single), d):
            return row
    j = next((i for i in range(9, max(d)+1) if d[i] > 1), None)
    if j is not None and enough(row := grow(j, single), d):
        return row


def shifted(groups, order, moved, end=1, pick=choice, flip=False,
            leave_ones=False):
    """Stop after crossing back through the remaining groups of type C."""
    a, c, b, d = order
    v = len(a)+len(moved)
    left = a[:-end]+moved+a[-end:]
    line = left+c+b+d
    small = [[x for x in vals if x] if i in moved else vals
             for i, vals in enumerate(groups)]
    raw = walk(small, [left, c, b, d])
    alive = [[x for x in reversed(vals) if x] for vals in groups]
    m = sum(map(len, alive))
    used = raw[:m+len(c)]
    if leave_ones:
        # At the turn, go out through the groups with at least three
        # earlier leaves, then back, consuming all but one of each.
        assert not b
        rich = [i for i in d if len(groups[i]) > 1]
        assert d[:len(rich)] == rich
        used = raw[:m]
        for i in rich:
            used += [(i, False)]*(len(groups[i])-2)
        used += [(i, False) for i in reversed(rich)]
        for i in reversed(c):
            used += [(i, False)]*(groups[i].count(0)-1)
    k = len(line)-v
    demand = Counter()
    for j, i in enumerate(line):
        z = groups[i].count(0)-int(i in c)
        if leave_ones and (i in c or i in d):
            z = 1
        if z:
            demand[j-v] = z
    for z, (i, _) in enumerate(used[:m]):
        demand[k+z] = alive[i].pop()
    assert not any(alive)
    p = sum(demand.values()) % 2
    if sum(((j+p)//2)*r for j, r in demand.items()) % 2:
        return None
    def change(j):
        return j+2*(j % 2)-1 if flip else j

    revised = Counter({change(j): t for j, t in demand.items()})
    row = pick(revised)
    if row is None:
        return None
    h, l = finish(row, revised)

    n = len(line)
    s = n+len(used)
    M = s+sum(demand.values())
    P = [M-i//2 if i % 2 == 0 else 1+i//2 for i in range(M+1)]
    names = dict(zip(line, P))
    edges = [(0, x) for x in names.values()]
    sizes = [[] for _ in line]
    for z, (i, live) in enumerate(used):
        edges.append((names[i], P[n+z]))
        sizes[i].append(demand[k+z] if live else 0)
    for j, i in enumerate(line):
        sizes[i].extend([0]*demand[j-v])
        assert sorted(sizes[i]) == sorted(groups[i])
    edges.extend((P[v+change(j)], P[s+(z ^ flip)])
                 for j, z in zip(h+l, columns(h, l)))
    assert sorted(y for _, y in edges) == list(range(1, M+1))
    assert sorted(abs(x-y) for x, y in edges) == list(range(1, M+1))
    return edges


def one(groups):
    """Use the original passes first. On failure all groups are uniform."""
    a, c, b, d = categories(groups)
    assert len(a) == 1 and not b and not d
    if ans := label(groups):
        return ans
    g = [sorted(vals, reverse=True) for vals in groups]
    if len(c) == 2 and all(len(v)-v.count(0) == 1 for v in groups):
        x, y = c
        return three(g[a[0]][0], g[x][0], g[y][0],
                     g[y].count(0), g[x].count(0))
    for size in (2, 1):
        for take in combinations(c, size):
            rest = sorted(set(c)-set(take), key=lambda i: -g[i].count(0))
            for moved in (list(take), list(reversed(take))):
                if ans := shifted(g, [a, rest, b, d], moved):
                    return ans
    raise AssertionError(groups)


def many(groups):
    """The corollary with arbitrary groups of types B and D."""
    a, c, b, d = categories(groups)
    assert len(c) >= 8 and a
    if ans := label(groups):
        return ans
    mark = sum(groups[c[0]]) % 2
    end = next(i for i in a if sum(groups[i]) % 2 != mark)
    left = [i for i in a if i != end]+[end]
    i, j = next((i, j) for i, j in combinations(c, 2)
                if (len(groups[i])-groups[i].count(0)
                    -len(groups[j])+groups[j].count(0)) % 4 == 0)
    rest = sorted(set(c)-{i, j}, key=lambda z: -groups[z].count(0))
    return shifted(groups, [left, rest, b, d], [i, j])


def main():
    verify_rows()
    total = 0
    for n, sizes in ((3, (1, 3, 5)), (5, (1, 3)), (7, (1, 3))):
        for lengths in product(sizes, repeat=n):
            for marks in ((2,)+(1,)*(n-1), (2, 2)+(1,)*(n-2)):
                groups = [[v]*s+([0, 0] if i else [])
                          for i, (s, v) in enumerate(zip(lengths, marks))]
                assert one(groups)
                total += 1
    for n in (3, 5, 7, 9, 11, 13, 27):
        for k, s, x in product((0, 2, 4), (1, 3, 7, 21), (0, 1)):
            groups = [[2+2*x]]+[[1, 0, 0] for _ in range(n-1)]
            groups[-1] = [1+2*x]+[1]*(s-1)+[0]*(k+2)
            assert one(groups)
            total += 1
    for k, t, x, y in product((8, 9, 10), (2, 4), (1, 2), (1, 3)):
        for extra in ([], [[x, 2, 0]], [[1, 2, 0], [0]], [[0]*y],
                      [[1, 1, 0], [1, 1, 1, 1, 0], [0]*y]):
            g = [[3-x]]+[[x]+[0]*t for _ in range(k)]+extra
            if len(g) % 2 == 0:
                g += [[0]]
            assert many(g)
            total += 1
    print(f"Verified the rows, repeated insertions and {total} trees.")


if __name__ == "__main__":
    main()
