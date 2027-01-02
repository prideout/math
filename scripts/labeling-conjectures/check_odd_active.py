#!/usr/bin/env -S uv run --no-project
"""Odd numbers of active members at diameter six."""

from collections import Counter
from itertools import combinations, product

from check_one_group import (
    BOTH, SPECIAL, audit, categories, choice, enough, label, shifted,
)

# More cuts for negative positions. In the second row the last two
# groups without earlier leaves follow a pair of groups with them.
ROWS = [
    (1, [0, -3, 1, 2], [0, 3, -3], [(0, 0, 0), (-3, 0, 1)]),
    (0, [-4, 2, -3, 1], [0, 3, -3, -4], [(-3, 0, 1), (-4, 2, 3)]),
    (1, [0, -2, 2, 1], [0, 3, -2],
     [(0, 0, 0), (-3, 0, 1), (-2, 3, 2)]),
    (1, [-3, -2, -2, 4], [0, -3, 0], BOTH),
    (0, *SPECIAL[1][1:]),
]
SPACED = {
    0: [-2, -2, 1, -3, 2, 3, 1, 4, 8],
    2: [-2, -3, -2, 3, 4, 2, 3, 1, 5, 6, 10],
    4: [-2, -3, 1, 2, -2, 4, 5, 6, 5, 3, 7, 8, 12],
}


def extend(k, x):
    assert x >= k+8 and (x-k) % 4 == 0
    H = SPACED[k][:]
    for j in range(k+8, x, 4):
        H += [j-3, j-2, j-1, j+4]
    return x-3, H, [0, -3, k], BOTH


def audit_extra():
    for row in ROWS:
        audit(row)
    for k in SPACED:
        for x in (k+8, k+12, k+28):
            q, h, l, cuts = extend(k, x)
            audit((q, h, l, cuts))
            target = Counter(range(q))
            target.update([-3, -3, -2, -2, k, k+1, x])
            assert Counter(h+l) == target
            assert len(h) == x+1 and len(h)-len(l) == q+1


def pick(C):
    for row in ROWS:
        if enough(row, C):
            return row
    if -2 not in C or -3 not in C:
        return None
    if (row := choice(C)) is not None:
        return row
    for k in SPACED:
        x = next((j for j in range(k+8, max(C)+1, 4) if C[j] >= 2), None)
        if x is not None and enough(row := extend(k, x), C):
            return row


def size(g):
    return len(g)-g.count(0)


def pair(groups, indices):
    """Find two active sizes equal modulo four."""
    return next((i, j) for i, j in combinations(indices[:3], 2)
                if (size(groups[i])-size(groups[j])) % 4 == 0)


def at_least_three(groups):
    a, c, b, d = categories(groups)
    assert not b and not d and len(a) >= 3
    if ans := label(groups):
        return ans
    g = [sorted(v, reverse=True) for v in groups]
    # All the active members of A are unmarked.
    assert all(x % 2 == 0 for i in a for x in g[i])
    if len(c) == 1 or len(c) == 2 and g[c[0]][0] % 2 != g[c[1]][0] % 2:
        i, j = pair(g, a)
        left = [z for z in a if z not in (i, j)]+[i, j]
        moved = sorted(c, key=lambda z: g[z][0] % 2)
        return shifted(g, [left, [], [], []], moved, end=2, pick=pick)
    i, j = pair(g, c)
    rest = sorted(set(c)-{i, j}, key=lambda z: -g[z].count(0))
    # Leave a smallest A last, putting a count of at least four
    # first if there are just three singleton groups.
    left = sorted(a, key=lambda z: (len(g[z]), g[z][0]), reverse=True)
    moved = sorted([i, j], key=lambda z: -g[z][0])
    return shifted(g, [left, rest, [], []], moved, pick=pick)


def main():
    audit_extra()
    total = 0
    for a in range(3, 8):
        for c in range(1, 9):
            if (a+c) % 2 == 0:
                continue
            for i, j in product(range(min(a, 3)+1), range(min(c, 4)+1)):
                for x, t in product((1, 5), (2, 4)):
                    g = [[2]*(3 if z < i else 1) for z in range(a)]
                    g += [[1]*(3 if z < j else x)+[0]*t for z in range(c)]
                    assert at_least_three(g)
                    total += 1
                    if c == 2:
                        g[-1] = [2]*size(g[-1])+[0]*t
                        assert at_least_three(g)
                        total += 1
    for k, m, x in product((0, 2, 4), (1, 3, 5, 9, 13), (1, 3)):
        g = [[2]]*3+[[x]+[1]*(m-1)+[0, 0]]*(k+2)
        assert at_least_three(g)
        total += 1
    print(f"Checked the additional rows and {total} trees.")


if __name__ == "__main__":
    main()
