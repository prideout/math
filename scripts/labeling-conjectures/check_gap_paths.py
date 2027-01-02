#!/usr/bin/env -S uv run --no-project
"""Check the path constructions in workbook/graceful-gaps.md."""

from itertools import pairwise
from pathlib import Path

from check_gaps import check_insert, insert, long_path, two_stars

WORKBOOK = Path(__file__).resolve().parents[2] / "workbook" / "graceful-gaps.md"


def table(section):
    text = WORKBOOK.read_text().split(section + "\n", 1)[1]
    lines = text.split("```text\n", 1)[1].split("```", 1)[0].splitlines()
    return [line.split() for line in lines[1:]]


def small_paths():
    """Read the actual short lists and their gap prescriptions."""
    paths = {}
    for row in table("## Internal vertices"):
        if len(row) > 2:
            h, *path = map(int, row[:-2])
            assert len(path) == h
        for j in row[-2].split(","):
            paths[h, int(j)] = path, int(row[-1])
    return paths


BASE = small_paths()
SHORT = {h: (p[:-2], p[-2], p[-1]) for h, *p in
         (map(int, row) for row in table("### Three short exceptions"))}
AUX = {s: p for s, *p in
       (map(int, row) for row in table("### The auxiliary list"))}


def walecki(n):
    return [i // 2 if i % 2 == 0 else n - 1 - i // 2 for i in range(n)]


def starting_at(n, r):
    """Graceful permutation of 0,...,n-1 starting at r, using Monopoli's idea.

    For r in the lower half it alternates halves, with the middle label
    counted low, except when n = 4r+1 > 1. A reflection inside each
    half sends every length d to n-d. Use it only on alternating paths.
    """
    assert 0 <= r < n
    b = (n - 1) // 2
    if not r:
        return walecki(n)
    if r > b:
        return [n - 1 - x for x in starting_at(n, n - 1 - r)]
    if 2 * r > b:
        return [b - x if x <= b else n + b - x
                for x in starting_at(n, b - r)]

    # Reverse an initial Walecki segment. The remaining interval has
    # forced first entry, r places from one end. Recurse on an even
    # interval, except when a reversed Walecki order finishes the job.
    if n % 2 == 1 or 2 * r == b:
        head = walecki(n)[:2*r + 1][::-1]
        k = n - len(head)
        tail = starting_at(k, r) if k % 2 == 0 else walecki(k)[::-1]
        return head + [n - r - 1 - x for x in tail]
    head = [n - 1 - x for x in reversed(walecki(n)[:2*r + 2])]
    return head + [r + 1 + x for x in starting_at(n - len(head), r)]


def internal_path(h, j):
    """P_h and L, still in local coordinates. Number entries from 1."""
    if (h, j) in BASE:
        return BASE[h, j]
    if j in (2, 5, 7):
        tail, _ = long_path(h - 6)
        gap = {2: 3, 5: h - 2, 7: h - 1}[j]
        return [0, h - 1, 2, h, 4, h - 2] + [x + 3 for x in tail], gap
    if j in (3, 4):
        tail, _ = long_path(h - 4)
        gap = h - 1 if j == 3 else 2
    else:
        tail, cut = internal_path(h - 4, j - 4)
        gap = cut + 2
    return [0, h - 1, 3, h] + [x + 2 for x in tail], gap


def tree(a, b, h, A, B, c, path, at_a):
    """Unused labels are the leaves at B. Check both bijections."""
    m = a + b + h + 2
    assert len(path) == h and len(at_a) == a
    labels = [A, B, c, *path, *at_a]
    at_b = sorted(set(range(m + 1)).difference(labels))
    assert len(at_b) == b and sorted(labels + at_b) == list(range(m + 1))
    edges = [(A, c), (B, c), *pairwise([c] + path)]
    edges.extend((A, x) for x in at_a)
    edges.extend((B, x) for x in at_b)
    assert sorted(abs(x - y) for x, y in edges) == list(range(1, m + 1))
    return edges


def check_internal(a, b, h):
    m = a + b + h + 2
    edges, _, _ = two_stars(a, b, h, tip=False)
    check_insert(edges, 0, m + 1)
    if h == 2:
        edges, _, _ = two_stars(a, b, h)
        check_insert(edges, 2*b + 4, b + 2)
    else:
        check_insert(edges, b + h + 2, 1)
    if h < 2:
        return

    edges, tip, g = two_stars(a, b, h - 1)
    longer = insert(edges, tip, g, 1)
    check_insert(longer, tip + (tip >= g), g)
    for j in range(2, h - 1):
        if (h, j) == (6, 3):
            path = [x + b * (x >= 4) for x in [2, 7, 3, 6, 4, 5]]
            B, c, g = 1, 8 + b, 7 + b
        else:
            p, cut = internal_path(h, j)
            path = [x + 1 for x in p]
            B, c, g = 2, b + h + 2, cut + 1
        edges = tree(a, b, h, 0, B, c, path, range(c + 1, m + 1))
        check_insert(edges, path[j - 1], g)


def positive_path(s, N):
    """Try both parities, checking each auxiliary list and the halving."""
    if s < 11:
        r1 = AUX[s]
    else:
        r1 = [0, s + 1, 3, s - 3, 2, s - 2, 1, s]
        r1.extend(x + 4 for x in starting_at(s - 7, 3))
    options = []
    for e, r in enumerate([walecki(s + 1), r1]):
        assert r[0] == 0 and 1 <= r[-1] <= s - 1
        assert sorted(r) == [*range(s - 1), s - 1 + e, s + e]
        assert sorted(abs(x-y) for x, y in pairwise(r)) == [*range(1, s), s + e]
        p = [x for i in range(1, s) for x in (i, N + 1 - i)] + [s + e]
        p.extend(N - s + 1 - x for x in r)
        assert sorted(abs(x-y) for x, y in pairwise(p)) == sorted(p)[:-1]
        if p[-1] % 2 == 0:
            p.append(p[-1] // 2)
            assert s + 1 < p[-1] < N - 2*s
            options.append(p)
    (path,) = options
    return [x + 1 for x in path]


def check_first(a, b, h):
    """Label the tree, then insert at the first vertex after c."""
    assert a >= b >= 1 and h >= 3
    m = a + b + h + 2
    if h >= 3*b + 2:
        p = [h - 1 - x for x in reversed(walecki(h)[:2*b + 1])]
        p.extend(b + x for x in starting_at(h - 2*b - 1, b))
        path = [a + b + 1 + x for x in p]
        edges = tree(a, b, h, m, m - 1, a, path, range(a))
        assert check_insert(edges, path[0], a + 2*b + 1) == h - 2*b
        return

    s, residue = divmod(h, 3)
    c = h + b + 2
    leaves = []
    if residue == 0:
        path = [x + 2 + b * (x >= s) for x in walecki(h)]
    elif residue == 2:
        path = [x + 2 + b * ((x >= s) + (x > s)) for x in walecki(h)]
        c += b
        leaves = list(range(s + b + 3, s + 2*b + 3))
    elif h in SHORT:
        p, leaf, g = SHORT[h]
        edges = tree(0, 1, h, 0, 1, h + 3, p, [])
        assert edges[-1] == (1, leaf)
        check_insert(edges, 1, g)
        path = [x + (b - 1) * (x >= g) for x in p]
    else:
        path = positive_path(s, b + h)

    leaves.extend(range(c + 1, m + 1))
    edges = tree(a, b, h, 0, 1, c, path, leaves)
    assert check_insert(edges, path[0], c) == c - 2


def small_diameter(a, b):
    """The case of v_1 in H(a,b,2), with the reflected leaf transfers."""
    m = a + b + 4
    if m % 2 and a % 2:
        a, b = b, a
    left = [x for i in range(3, 3 + a // 2) for x in (i, m - i)]
    if a % 2:
        left.append(m // 2)
    edges = tree(a, b, 2, m - 1, 1, 0, [m, 2], left)
    return [(m - x, m - y) for x, y in edges]


def check_extension(core, p):
    """Append a path at 0 and test its vertices singly and simultaneously."""
    n = len(core) + p
    w = walecki(n + 1)[:p + 1]
    sign = -1 if p % 2 else 1
    edges = [(w[p] + sign * x, w[p] + sign * y) for x, y in core]
    edges.extend(pairwise(w))
    check_insert(edges, 0, n + 1)

    blocks = [(0, n + 1, 2)]
    for i in range(1, p + 1):
        g = w[i - 1] + (w[i - 1] < w[i])
        assert check_insert(edges, w[i], g) == n - i + 1
        blocks.append((w[i], g, i))

    def shift(v):
        return v + sum(t for _, g, t in blocks if g <= v)

    final = [(shift(x), shift(y)) for x, y in edges]
    for x, g, t in blocks:
        final.extend((shift(x), y) for y in range(shift(g) - t, shift(g)))
    m = len(final)
    assert {v for e in final for v in e} == set(range(m + 1))
    assert sorted(abs(x - y) for x, y in final) == list(range(1, m + 1))


if __name__ == "__main__":
    for h in range(24):
        check_internal(3, 2, h)
    print("Internal positions, both prefixes and the exceptional pair checked")
    for h in range(3, 61):
        s = h // 3
        for b in {1, max(1, s - 1), s, s + 1, s + 2}:
            check_first(b + h % 2, b, h)
    print("First position, both parities and all short tables checked")
    for a, b in [(1, 1), (1, 4), (4, 3), (3, 3), (2, 6)]:
        for p in (0, 1, 4, 7):
            check_extension(small_diameter(a, b), p)
    print("Reflected pairs and simultaneous insertions on the path checked")
