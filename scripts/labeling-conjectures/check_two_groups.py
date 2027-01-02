#!/usr/bin/env -S uv run --no-project
"""Two groups without earlier leaves and odd active sizes throughout."""

from collections import Counter
from itertools import product

from check_odd_active import audit, categories, enough, label, pair, shifted, size
from check_one_group import BOTH, choice
from check_penultimate import tree

REGULAR = [
    (0, [0], [0], [(-3, 0, 1)]),
    (2, [-3, 1, 0, 4], [4, -3], [(-3, 2, 1)]),
]
MIDDLE = (2, [-2, -2, -3, 3, 3], [0, -3, 1], BOTH)
FLIPPED = [
    (3, [-2, 1, -2, 3, 4], [-1, 2], [(-2, 0, 1)]),
    (1, [-1, -2, 4, 1], [1, 3, -2], [(-2, 3, 2)]),
]
EVEN = {6: [-2, -2, 1, 5], 8: [-2, 1, -2, 2, 3, 7]}

# Complete assignments for the two small exceptions.
FULL = {
    9: (None, [0, -3, 3, 4, -3, 4, 5, 6, 7, 8], [2, 1], [(4, 3, 1)]),
    13: (None, [0, 1, -3, 4, 4, 5, -3, 6, 7, 8, 9, 10, 11, 12],
         [2, 3], [(4, 6, 2)]),
}
LONG = {
    14: [-2, -4, -3, 1, -4, 2, 3, 4, 5, 14],
    15: [-2, -4, -4, 2, 1, -3, 3, 4, 5, 6, 15],
    16: [-2, -3, -4, 2, 1, -4, 3, 4, 5, 6, 7, 16],
    17: [-2, -4, -4, 2, 3, 1, -3, 4, 5, 6, 7, 8, 17],
    18: [-2, -4, -3, 2, 3, 1, -4, 4, 5, 6, 7, 8, 9, 18],
    19: [-4, -4, 2, 1, -2, 3, 4, -3, 5, 6, 7, 8, 9, 10, 19],
    20: [-2, -4, -3, 2, 3, 1, 4, -4, 5, 6, 7, 8, 9, 10, 11, 20],
    21: [-4, -4, 2, 1, -2, 3, 4, 5, -3, 6, 7, 8, 9, 10, 11, 12, 21],
    22: [-4, -4, 2, 1, -3, 3, 4, 5, 6, -2, 7, 8, 9, 10, 11, 12, 13, 22],
}


def even(e):
    assert e >= 6 and e % 2 == 0
    start = 6+(e-6) % 4
    H = EVEN[start][:]
    for j in range(start, e, 4):
        H += [j-4, j-3, j-2, j+3]
    return e-4, H, [-1], [(-2, 0, 1)]


def ninth(x):
    start = 14+(x-14) % 9
    H = LONG[start][:]
    for j in range(start, x, 9):
        H.extend(range(j-8, j))
        H.append(j+9)
    return x-8, H, [0, -3, -2], []


def check_rows():
    for row in REGULAR+FLIPPED+[MIDDLE, *FULL.values()]:
        audit(row)
    for e in range(6, 26, 2):
        q, h, l, cuts = even(e)
        audit((q, h, l, cuts))
        C = Counter(range(1, q))
        C.update([-1, -2, -2, e-1])
        assert Counter(h+l) == C and len(h)-len(l) == q+1
    for x in range(14, 41):
        q, h, l, cuts = ninth(x)
        audit((q, h, l, cuts))
        C = Counter(range(q))
        C.update([-4, -4, -3, -3, -2, -2, x])
        assert Counter(h+l) == C and len(h)-len(l) == q+1


def center(groups):
    a, c, b, d = categories(groups)
    assert len(a) == 2 and len(c) % 2 and not b and not d
    if ans := label(groups):
        return ans
    g = [sorted(t, reverse=True) for t in groups]
    assert all(x % 2 for i in c for x in g[i] if x)
    u, v = sorted(a, key=lambda i: g[i][0] % 2)
    assert g[u][0] % 2 == 0
    mixed = g[v][0] % 2 == 1
    if len(c) == 1 and 1 in g[c[0]]:
        return tree(g)[0]

    def try_one(i):
        remaining = sorted(set(c)-{i}, key=lambda j: -g[j].count(0))
        left = [v, u] if mixed and size(g[i]) % 4 == len(g[v]) % 4 else [u, v]
        order = [left, remaining, [], []]

        def make(rows):
            return lambda D: next((r for r in rows if enough(r, D)), None)

        # When K=2, put a larger odd count in the third position if
        # the first group has at least three active members.
        if len(c) == 3 and size(g[i]) >= 3:
            g[i][0], g[i][2] = g[i][2], g[i][0]
        result = shifted(g, order, [i], end=2, pick=make(REGULAR))
        if result is None:
            D = [*FLIPPED]
            k = len(c)-1
            s = size(g[i])
            for e in {k, k+s+1}:
                if e >= 6:
                    D.append(even(e))
            result = shifted(g, order, [i], end=2, pick=make(D), flip=True)
        if len(c) == 3 and size(g[i]) >= 3:
            g[i][0], g[i][2] = g[i][2], g[i][0]
        return result

    if not mixed or len(c) == 1:
        return try_one(c[0])
    if len(c) == 3:
        for i in c:
            if ans := try_one(i):
                return ans

    # Put two equal residues between the marked group and the unmarked one.
    i, j = pair(g, c)
    rest = sorted(set(c)-{i, j}, key=lambda z: -g[z].count(0))
    moved = sorted([i, j], key=lambda z: -g[z][0])
    if len(c) == 3 and len(g[v]) >= 3:
        g[v][0], g[v][1] = g[v][1], g[v][0]

    def pick(D):
        return MIDDLE if enough(MIDDLE, D) else choice(D)

    if ans := shifted(g, [[v, u], rest, [], []], moved, pick=pick):
        return ans

    # The only remaining case has lengths 1,1,1,1,4k+3.
    i, j, z = sorted(c, key=lambda r: size(g[r]))
    assert len(g[v]) == len(g[u]) == g[v][0] == 1
    assert g[i] == g[j] == [1, 0, 0] and size(g[z]) % 4 == 3
    assert set(g[z]) == {0, 1} and g[z].count(0) == 2
    x = size(g[z])+3
    if x < 14:
        return shifted(g, [[v, u], [j, z], [], []], [i], end=2,
                       pick=lambda D: FULL[x+3])
    return shifted(g, [[v, u], [], [], []], [i, j, z],
                   pick=lambda D: ninth(x))


def main():
    check_rows()
    total = 0
    for n in (1, 3, 5, 7, 9):
        for u, v, d, h in product((1, 3, 5), (1, 3, 5), (1, 2, 3), (1, 3)):
            for s in range(min(4, n)+1):
                g = [[2]*u, [d]*v]+[[h]*(3 if i < s else 1)+[0, 0]
                                    for i in range(n)]
                assert center(g)
                total += 1
    for x, k in product((2, 6), range(13)):
        g = [[x], [1], [1, 0, 0], [1, 0, 0], [1]*(4*k+3)+[0, 0]]
        assert center(g)
        total += 1
    print(f"Verified both recurrences, the short rows and {total} trees.")


if __name__ == "__main__":
    main()
