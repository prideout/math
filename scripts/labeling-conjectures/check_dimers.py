#!/usr/bin/env -S uv run --no-project
"""Small exact checks for workbook/graceful-dimers.md."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import gcd


def decompose(m, b, c, matchings):
    """Round the average to matchings with the average color counts.

    The inputs map occupied rows to shifts 0, b, c. The mean quotas
    must satisfy the cyclic sum congruence. Integers suffice,
    with the potentials scaled by the common denominator q.
    """
    q = len(matchings)
    shifts = (0, b, c)
    assert len(set(shifts)) == 3 and gcd(b, c, m) == 1
    rows = matchings[0].keys()

    def columns(p):
        return Counter((i+d) % m for i, d in p.items())

    cols = columns(matchings[0])
    assert all(v == 1 for v in cols.values())
    assert all(p.keys() == rows and columns(p) == cols for p in matchings)
    edges = Counter(e for p in matchings for e in p.items())
    desired = Counter(d for p in matchings for d in p.values())
    assert all(d in shifts and k % q == 0 for d, k in desired.items())
    quotas = Counter({d: k//q for d, k in desired.items()})

    # Integer solution before imposing nonnegativity.
    ref = Counter(matchings[0].items())
    old = Counter(matchings[0].values())
    i = 0
    for d in (b, c):
        s = quotas[d] - old[d]
        for _ in range(abs(s)):
            j = (i+d if s > 0 else i-d) % m
            k = i if s > 0 else j
            ref[k, d] += 1 if s > 0 else -1
            ref[k, 0] -= 1 if s > 0 else -1
            i = j
    assert i == 0

    # Use only differences to recover a potential H modulo a constant.
    h = {0: 0}
    todo = [0]
    while todo:
        i = todo.pop()
        for step, d, sign in ((c, b, 1), (b, c, -1)):
            j = (i+step) % m
            value = h[i] + sign*(edges[j, d] - q*ref[j, d])
            if j not in h:
                h[j] = value
                todo.append(j)
            assert h[j] == value
    assert len(h) == m

    out = []
    for t in range(q):
        f = [(h[i]+t)//q for i in range(m)]
        p = {}
        for i in range(m):
            for d, dx, dy in ((0, c, b), (b, 0, c), (c, b, 0)):
                k = ref[i, d] + f[i-dx] - f[i-dy]
                assert k in (0, 1)
                if k:
                    assert i not in p
                    p[i] = d
        assert p.keys() == rows and columns(p) == cols
        assert Counter(p.values()) == quotas
        out.append(p)
    assert Counter(e for p in out for e in p.items()) == edges
    return out


def assignments(n, offsets):
    """List all permitted permutations without computing a determinant."""
    def visit(p, used, counts, parity):
        i = len(p)
        if i == n:
            yield p, tuple(counts), parity
            return
        for k, d in enumerate(offsets):
            j = i+d
            if 0 <= j < n and not used >> j & 1:
                counts[k] += 1
                sign = parity ^ ((used >> (j+1)).bit_count() % 2)
                yield from visit(p+(j,), used | 1 << j, counts, sign)
                counts[k] -= 1
    yield from visit((), 0, [0]*len(offsets), 0)


def signed_counts(n, offsets):
    return Counter((v, s) for _, v, s in assignments(n, offsets))


def check_rounding():
    # Integral mean quotas satisfying the cyclic sum congruence.
    count = 0
    for m in range(3, 7):
        for b, c in combinations(range(1, m), 2):
            if gcd(m, b, c) > 1:
                continue
            offsets = (0, b, c, b-m, c-m)
            candidates = []
            for p, _, _ in assignments(m, offsets):
                rule = {i: (j-i) % m for i, j in enumerate(p)}
                candidates.append((rule, Counter(rule.values())))
            for q in (2, 3):
                for group in combinations_with_replacement(candidates, q):
                    r, s = (sum(v[d] for _, v in group) for d in (b, c))
                    if r % q or s % q or (b*r+c*s) % (q*m):
                        continue
                    decompose(m, b, c, [p for p, _ in group])
                    count += 1

    # A proper subgraph with holes in both parts and nonzero changes.
    stay = {i: 0 for i in range(10)}
    move = {i: (3 if i % 5 < 2 else -2) % 11 for i in range(10)}
    decompose(11, 3, 9, [stay, move])
    return count + 1


def capacity(n, a, b):
    g = gcd(a, b)
    return sum(len(range(i, n, g)) // ((a+b)//g) for i in range(g))


def check_intervals():
    for n in range(3, 9):
        for d in combinations(range(1-n, n), 3):
            a, b, c = d
            if a >= 0 or c <= 0:
                continue
            entries = list(assignments(n, d))
            if gcd(b-a, c-a) == 1:
                assert len({v for _, v, _ in entries}) == len(
                    {(v, s) for _, v, s in entries})
            if b == 0:
                for h in range(n+1):
                    want = capacity(h, -a, c) + capacity(n-h, -a, c)
                    got = {v[0]*gcd(a, c)//c for p, v, _ in entries
                           if all(x < h for x in p[:h])}
                    assert got == set(range(want+1))

        for a in range(1-n, 0):
            for b, c in combinations(range(a+1, a+n), 2):
                if gcd(n, b-a, c-a) == 1:
                    entries = signed_counts(n, (a, b, c, a+n))
                    assert len(entries) == len({v for v, _ in entries})


def check_examples():
    assert signed_counts(10, (-2, 0, 3)) == {
        ((0, 10, 0), 0): 1, ((3, 5, 2), 0): 10, ((6, 0, 4), 0): 1}
    assert signed_counts(6, (-2, -1, 1)) == {
        ((0, 3, 3), 1): 1, ((2, 0, 4), 0): 1}
    assert signed_counts(6, (-1, 0, 2)) == {
        ((2, 3, 1), 0): 4, ((0, 6, 0), 0): 1, ((4, 0, 2), 0): 1}
    wanted = (2, 3, 3, 3)
    entries = signed_counts(11, (-6, -3, 1, 6))
    assert entries[wanted, 0] == entries[wanted, 1] == 2

    first, second = (0, 1, 4, 5, 2, 3), (2, 0, 1, 5, 3, 4)
    ms = {p: v for p, v, _ in assignments(6, (-2, -1, 0, 2))}
    assert {p for p in ms if all(k in (i, j) for i, j, k in
            zip(first, second, p))} == {first, second}
    assert tuple(a+b for a, b in zip(ms[first], ms[second])) == (2, 4, 2, 4)
    assert ms[0, 3, 1, 5, 2, 4] == (1, 2, 1, 2)

    path = [0, 9, 1, 8, 2, 7, 3, 6, 4, 5]
    path = [v+10 if v >= 7 else v for v in path]
    edges = list(zip(path, path[1:]))
    edges += [(7+i, p) for i, p in enumerate([3]*3+[0]*2+[5]*3+[3]*2)]
    for k in (0, 1, 6):
        def shift(v):
            return v+k if v >= 9 else v
        new = [(shift(x), shift(y)) for x, y in edges]
        new += [(shift(14), 9+i) for i in range(k)]
        assert sorted(abs(x-y) for x, y in new) == list(range(1, 20+k))


if __name__ == "__main__":
    count = check_rounding()
    check_intervals()
    check_examples()
    print(f"{count} exact dimer roundings, interval tests and examples passed.")
