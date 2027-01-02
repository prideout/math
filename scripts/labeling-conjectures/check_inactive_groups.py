#!/usr/bin/env -S uv run --no-project
"""Zero or odd active sizes. See graceful-inactive-groups.md."""

from collections import Counter
from itertools import product

from check_odd_active import (
    audit, categories, enough, label, pair, pick, shifted, size,
)
from check_one_group import BOTH
from check_penultimate import tree
from check_two_groups import FLIPPED, MIDDLE, REGULAR, even, ninth

CUT = [(-3, 0, 1)]
SHORT = [
    # Three leading lengths of the run of ones, before four large counts.
    (2, [-3, 2, -3, 4, 3], [0, 1, 1], CUT),
    (1, [-3, 2, -3, 4, 3], [0, 1, 1], CUT),
    (3, [-3, 2, -3, 4, 2, 5], [0, 1], CUT),
    (2, [-3, 2, -3, 4, 2, 5], [0, 1, 3], CUT),
    (3, [-3, 1, 0, 6, 2, 3], [4, 5, -3], [(-3, 2, 1)]),
    (3, [-2, 2, -2, 3, 3], [0, 1], [(-2, 2, 2)]),
    (1, [0, 1], [1], [(-2, 1, 1)]),
    *REGULAR, MIDDLE,
]
CHANGE = FLIPPED+[
    (1, [-1, -3, -2, 2], [1, -3, -2], [(-2, 1, 2), (-3, 1, 3)]),
    (2, [-2, -3, -3, 3, 4], [-1, -2, 1], [(-2, 0, 1), (-3, 0, 2)]),
]
FULL = {
    5: (None, [0, -2, -3, 4, 3], [2, -2, 4, 1, -3], [(4, 5, 2)]),
    8: (None, [0, -2, 1, 4, 7, -2, 3], [6, 2, 5, 4, -3, -3], [(4, 5, 0)]),
    12: (None, [0, 1, 2, 3, 4, 5, -2, 8, 9], [7, 10, 11, 4, 6, -2, -3, -3],
         [(4, 4, 0)]),
}


def large_odd(x):
    """One negative count at -2. An odd x after x ones has count >= 3."""
    assert x >= 5 and x % 2
    if x % 4 == 1:
        start = 5
        H = [-3, 2, -3, 4, 3, 4]
        I = [4, 3, 6, 1]
    else:
        start = 7
        H = [-3, -3, 2, 6, 4, 1, 5, 6]
        I = [6, 1, 4, 3]
    r = x-start
    high = H[:3]+[i+j for i in range(0, r, 4) for j in I]+[j+r for j in H[3:]]
    return x, [0]+[i+1 for i in high], [1, x-3], [(-2, 1, 1)]


# K is odd. The next extra at y has y-K a positive multiple of four.
SEED = {1: [-2, -2, -3, 1], 3: [-2, -2, -3, 3, 2, 1],
        5: [-3, -2, -2, 4, 3, 2, 1, 5]}


def separated(k, y):
    assert y > k and (y-k) % 4 == 0
    q = (y+k-2)//2
    H = SEED[k]+[z for i in range(k+1, q, 2) for z in (i, i-1)]+[y]
    cuts = BOTH+([(1, 2, 2)] if k == 1 else [])
    return q, H, [0, -3, q-1], cuts


# At position 1 a positive odd count at least three.
NEXT = {
    5: [-2, -2, -3, 1, 5],
    7: [-2, -2, 1, -3, 1, 2, 7],
    9: [-2, -2, 1, -3, 3, 2, 1, 4, 9],
    10: [-2, -3, 1, 2, 1, -2, 3, 4, 5, 10],
    11: [-2, -3, 1, 2, -2, 3, 4, 1, 5, 6, 11],
    12: [-2, -2, 1, 1, -3, 3, 4, 5, 2, 6, 7, 12],
    13: [-2, -3, 1, 2, -2, 3, 4, 5, 1, 6, 7, 8, 13],
}


def later(y):
    t = y if y < 9 else 9+(y-9) % 5
    H = NEXT[t][:]
    for v in range(t, y, 5):
        H += [v-4, v-3, v-2, v-1, v+5]
    if y == 5:
        return 1, H, [0, -3, 1], BOTH
    cut = 2 if t in (7, 9, 12) else 4
    return y-4, H, [0, -3, 1], BOTH+[(1, cut, 2)]


def check_rows():
    for row in SHORT+CHANGE+list(FULL.values()):
        audit(row)
    for k, (_, h, l, _) in FULL.items():
        target = Counter(range(k))
        target.update([-3, -3, -2, -2, 4])
        assert Counter(h+l) == target
    for x in range(5, 24, 2):
        q, h, l, cuts = large_odd(x)
        audit((q, h, l, cuts))
        assert Counter(h+l) == Counter(list(range(x))+[-2, -2, x, x])
    for k in SEED:
        for y in (k+4, k+8, k+20):
            q, h, l, cuts = separated(k, y)
            audit((q, h, l, cuts))
            assert Counter(h+l) == Counter(list(range(q))+[-3, -3, -2, -2, k, y])
    for y in (5, 7, *range(9, 24)):
        q, h, l, cuts = later(y)
        audit((q, h, l, cuts))
        assert Counter(h+l) == Counter(list(range(q))+[-3, -3, -2, -2, 1, 1, y])


def rows(D, flip):
    n = max(D)+1
    x = next((i for i in range(n) if D[i] > 1), n)
    if flip:
        yield from CHANGE
        # In the changed order, old even positions are now odd.
        z = next((j for j in range(5, n, 2) if D[j] >= 2), None)
        if z is not None:
            yield even(z+1)
        return
    yield from SHORT
    if -4 in D and n >= 15:
        yield ninth(n-1)
    if (row := pick(D)) is not None:
        yield row
    if x >= 5 and x % 2 and x < n:
        yield large_odd(x)
    if n in FULL:
        _, h, l, cuts = FULL[n]
        yield n, h, l, cuts
    if x in SEED:
        y = next((j for j in range(x+4, n, 4) if D[j] >= 2), None)
        if y is not None:
            yield separated(x, y)
    if x == 1 and D[1] >= 3:
        y = next((j for j in range(5, n, 2) if D[j] >= 2), None)
        if y is not None:
            yield later(y)


def attempt(g, a, c, d, moved, end=1):
    rest = [i for i in c if i not in moved]
    m = sum(map(size, g))
    for flip in (False, True):
        if flip and (m+len(rest)+len(d)) % 2 == 0:
            continue

        def choice(D):
            return next((r for r in rows(D, flip) if enough(r, D)), None)

        z = shifted(g, [a, rest, [], d], moved, end, choice, flip, True)
        if z is not None:
            return z


def build(groups):
    """Include both active members and earlier leaves in the returned edges."""
    a, c, b, d = categories(groups)
    assert not b and d and len(groups) % 2
    if answer := label(groups):
        return answer
    assert a and c
    d.sort(key=lambda i: -len(groups[i]))
    for i in c:
        if 1 in groups[i] and (len(c) == 1 or groups[i].count(0) >= 4):
            return tree(groups, i)[0]

    g = [sorted(v, reverse=True) for v in groups]
    a.sort(key=lambda i: (g[i][0] % 2, size(g[i]), g[i][0]), reverse=True)
    c.sort(key=lambda i: (g[i][0] % 2, g[i][0]), reverse=True)
    if len(c) == 1:
        if len(a) >= 3:
            i, j = pair(g, a)
            a = [z for z in a if z not in (i, j)]+[i, j]
        moved = c
        end = min(2, len(a))
    elif len(a) == 2 and not any(g[i][0] % 2 for i in a) and len(c) % 2:
        moved = c[:1]
        end = 2
    elif g[c[0]][0] % 2 != g[c[-1]][0] % 2:
        moved = c
        end = 1
    else:
        moved = list(pair(g, c))
        end = 1
    orders = [moved, moved[::-1]]
    if len(c) == 1 and len(a) == 2:
        orders += [moved]
    for i, v in enumerate(orders):
        for t in range(2):
            h = [z[:] for z in g]
            if t and 1 in h[a[0]]:
                V = h[a[0]]
                V.insert(0, V.pop(V.index(1)))
            e = 1 if i == 2 else end
            if answer := attempt(h, a, c, d, v, e):
                return answer
    if len(a) == 1 and len(c) == 3:
        return attempt(g, a, c, d, c)
    raise AssertionError(groups)


def verify(groups):
    edges = build(groups)
    kids = [[] for _ in range(len(edges)+1)]
    for u, v in edges:
        kids[u].append(v)
    got = [sorted(len(kids[z]) for z in kids[v]) for v in kids[0]]
    assert sorted(got) == sorted(sorted(g) for g in groups)


def main():
    check_rows()
    samples = [[1], [2], [1, 1, 1], [3], [2, 2, 2]]
    samples += [v+[0, 0] for v in samples]+[[1, 3, 5, 0, 0, 0, 0]]
    tests = 0
    for g in product(samples, repeat=3):
        if g[0] > g[1] or g[1] > g[2]:
            continue
        verify([*g, [0], [0, 0, 0]])
        tests += 1
    for a, c, d in product((1, 2, 3, 4, 5), (1, 2, 3, 4, 5), (1, 2, 5, 8)):
        if (a+c+d) % 2:
            verify([[2]]*a+[[1, 0, 0]]*c+[[0]*3]*d)
            tests += 1
    for s in range(3, 36, 4):
        for d in (1, 3, 5, 7):
            verify([[2], [2], [2, 0, 0], [1]*s+[0, 0]]+[[0]]*d)
            tests += 1
        verify([[2], [1, 0, 0], [1, 0, 0], [1]*s+[0, 0], [0]])
        tests += 1
    print(f"Checked the rows and {tests} trees with inactive groups.")


if __name__ == "__main__":
    main()
