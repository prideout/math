#!/usr/bin/env -S uv run --no-project
"""Small checks of the cycle criteria in workbook/graceful-mixed-gaps.md."""

from itertools import combinations, combinations_with_replacement, product

from check_gaps import check_insert


def balanced(L, R):
    if not R:
        return sum(L) == 0
    if len(R) % 2:
        return False
    half = {2*sum(s) - sum(R) for s in combinations(R, len(R) // 2)}
    return any(sum(x*y for x, y in zip(L, signs)) in half
               for signs in product((-1, 1), repeat=len(L)))


def test(L, R, n):
    if not R:
        return sum(L) == 0
    constants = [n - 1 + d for d in R]
    if (sum(constants) + sum(L)) % 2:
        return False
    if all(x % 2 for x in constants) and all(x % 2 == 0 for x in L):
        return balanced(L, R)
    return True


def direct(L, R, n, e=None, flanked=True):
    """Build a permutation by assigning the requests, with no cycle tests."""
    maps = [(1, d) for d in L] + [(-1, n - 1 + d) for d in R]
    gaps = (None,) if e is None else range(n + 1)

    def search(h, k, labels, lengths):
        if k == len(maps):
            if labels != lengths or h is None:
                return labels == lengths
            # All unused places are identities.
            c = n + e - h
            return all(i in labels for i in range(min(c, h), max(c, h)))
        slope, c = maps[k]
        for i in range(n):
            j = slope*i + c
            if i in labels or j in lengths or not 0 <= j < n:
                continue
            if h is not None:
                if flanked and i in (h - 1, h):
                    continue
                cross = (i >= h) if slope == 1 else (i < h)
                if cross != (j >= n + e - h):
                    continue
            if search(h, k + 1, labels | {i}, lengths | {j}):
                return True
        return False

    for h in gaps:
        if h is not None:
            c = n + e - h
            if not 0 <= c <= n:
                continue
            if flanked and not (0 < h == c < n):
                continue
        if search(h, 0, set(), set()):
            return True
    return False


def small():
    for t in range(4):
        for left in range(t + 1):
            for L in combinations_with_replacement((-1, 1), left):
                for R in combinations_with_replacement((-1, 0, 1), t - left):
                    E = sum(abs(x) for x in L + R)
                    for w in (E + 1, E + 2):
                        n = w + t
                        assert direct(L, R, n) == test(L, R, n)
                    for e in (-1, 0, 1):
                        for w in (E + abs(e) + 2, E + abs(e) + 3):
                            n = w + t
                            claim = balanced(L, R) and not (n + e) % 2
                            assert direct(L, R, n, e) == claim


def early(L, R, e):
    """Minimum number to equalize the two reflection groups."""
    return next((u for u in range(max(len(R), 2) + 1)
                 if balanced(L, R + (e,)*u)), None)


def unflanked():
    for t in range(4):
        for left in range(t + 1):
            for L in combinations_with_replacement((-1, 1), left):
                for R in combinations_with_replacement((-1, 0, 1), t - left):
                    for e in (-2, 0, 2):
                        if e in R:
                            continue
                        least = early(L, R, e)
                        extreme = not L and (all(d < e for d in R)
                                             or all(d > e for d in R))
                        for u in range(3):
                            for w in (0, 1, 2, 3):
                                ok = direct(L, R + (e,)*u, w + t + u,
                                            e, flanked=False)
                                if ok:
                                    assert (w + left + e) % 2 == 0
                                    assert least is not None
                                    if extreme:
                                        assert least <= u


def example(n, parents):
    """Check the actual enlarged path and the gap at its old tip."""
    h = (n + 4) // 2
    assert n % 2 == 0 and not {h - 1, h}.intersection(parents)

    def shifted(x):
        return x if x < 5 else x + n

    path = [4, 5, 3, 6, 2, 7, 1, 8, 0, 9]
    edges = [(shifted(x), shifted(y)) for x, y in zip(path, path[1:])]
    edges += [(shifted(parents.get(i, 4)), 5 + i) for i in range(n)]
    assert check_insert(edges, shifted(9), 5 + h) == 1 + h


def consecutive(offsets):
    """Place all reflections in pairs and four-cycles."""
    A, B = min(offsets), max(offsets)
    P = max(B, 0) - min(A, 0) + (B - A) // 3
    n = len(offsets) + 2*P
    order = sorted(offsets, reverse=True)
    pairs = list(zip(order[::2], order[1::2]))
    i = max(B, 0)
    targets = {}
    skipped = 0
    while pairs:
        a1, a = pairs.pop(0)
        if a1 == a:
            y = n - 1 - i + a
            if y in targets:
                skipped += 1
                i += 1
                y -= 1
            targets[i] = y
            targets[y] = i
            i += 1
        else:
            pos = next(j for j, (b1, b) in enumerate(pairs) if b1 != b)
            b1, b = pairs.pop(pos)
            y, z = n - 1 - i + a, n - 1 - i + b
            targets.update({i: y, y: i + 1, i + 1: z, z: i})
            i += 2
    assert skipped <= (B - A) // 3
    assert sorted(targets) == sorted(targets.values())
    assert all(0 <= i < n for i in targets)
    assert all((i < n//2) != (j < n//2) for i, j in targets.items())
    assert sorted(i + j + 1 - n for i, j in targets.items()) == sorted(offsets)
    return skipped


def large():
    # The mixed example uses 2 -> 4 -> 14 -> 2 in the block.
    example(16, {2: 2, 4: 8, 14: 6})
    assert not direct((), (1, 2, 3), 19, 4, flanked=False)
    example(20, {4: 6, 16: 7, 5: 9, 18: 8})
    example(12, {3: 8, 11: 9, 4: 7, 9: 6})
    assert consecutive([0, 1, 2, 2, 2, 3]) == 1
    for counts in product((1, 2, 3), repeat=6):
        ds = [i for i, c in enumerate(counts, -2) for _ in range(c)]
        if len(ds) % 2 == sum(ds) % 2 == 0:
            consecutive(ds)
    offsets = [3]*20 + [2]*17 + [0]*11
    D = max(offsets)
    n = 2*len(offsets) + 2*D + 4 + 2
    parents = {}
    for j, d in enumerate(offsets):
        i = D + j
        y = n - 1 - i + d
        parents[i] = parents[y] = d + 5
    assert len(parents) == 2*len(offsets)
    example(n, parents)


if __name__ == "__main__":
    small()
    print("Completion and the flanked gap agree with direct assignment")
    unflanked()
    print("Arbitrary gaps checked with up to two early leaves")
    large()
    print("Mixed cycles, consecutive offsets and reflected pairs checked")
