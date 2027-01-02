#!/usr/bin/env -S uv run --no-project
"""Check graceful-distinct-parents.md and graceful-consecutive-parents.md."""

from itertools import combinations, product
from math import comb

LEFT, RIGHT = 0, 1


def four_columns(A, X, B, Y):
    """Wu's deletion argument. Entries are (side, offset, slot)."""
    rows = [(set(A), set(X)), (set(B), set(Y))]
    n = len(A)+len(B)
    assert len(A) == len(X) and len(B) == len(Y)
    assert sum(map(sum, (A, X, B, Y))) == comb(n, 2)

    def candidates(r, total):
        offsets, slots = rows[r]
        for d in sorted(offsets):
            if total-d in slots:
                yield r, d, total-d

    def delete(edge):
        nonlocal n
        r, d, i = edge
        assert i+d == n-1
        rows[r][0].remove(d)
        rows[r][1].remove(i)
        result.append(edge)
        n -= 1

    result = []
    while n:
        u, v = sorted(range(2), key=lambda r: len(rows[r][0]))
        p, q = len(rows[u][0]), len(rows[v][0])
        edge = next(candidates(u, n-1), None)
        if edge is not None:
            delete(edge)
            continue
        long = next(candidates(v, n-1), None)
        if long is None:
            assert p == q and not result
            return None
        if q != p+1 or p == 0:
            delete(long)
            continue
        second = next(candidates(u, n-2), None)
        if second is not None:
            delete(long)
            delete(second)
            continue
        top, second = next((x, y) for x in candidates(v, n-1)
                           for y in candidates(v, n-2)
                           if x[1] != y[1] and x[2] != y[2])
        delete(top)
        delete(second)
    return result


def build(A, B, h, high):
    """Finish after specifying the crossing edges (side, offset, place)."""
    L, R = set(A), set(B)
    n = len(L)+len(R)
    slots = [set(range(h)), set(range(h, n))]
    result = [None]*n
    for side, d, i in high:
        (L, R)[side].remove(d)
        slots[1-side].remove(i)
        result[i] = (side, d)
    tail = four_columns(L, slots[0], R, {n-1-i for i in slots[1]})
    assert tail is not None
    for side, d, value in tail:
        i = value if side == LEFT else n-1-value
        result[i] = (side, d)
    return result


def first(A, B):
    p, q = len(A), len(B)
    n = p+q
    w, rem = divmod(p*q-sum(A)-sum(B), 2)
    if w < 0 or rem:
        return None
    X = list(range(p))
    if w:
        X[-1] += w
    choices = [X]
    if w >= 2:
        choices.append(X[:-2]+[p-1, X[-1]-1])
    for X in choices:
        Y = {n-1-i for i in range(n) if i not in X}
        result = four_columns(A, X, B, Y)
        if result is not None:
            assignment = [None]*n
            for side, d, j in result:
                assignment[j if side == LEFT else n-1-j] = (side, d)
            return assignment
    assert set(A) == set(B) == {0, 1, 2, 4}
    return None


def continuation(A, B):
    """The old right parent has offset p."""
    p = len(A)
    subsets = {0: []}
    for d in sorted(B):
        for s, subset in list(subsets.items()):
            subsets.setdefault(s+p-d, subset+[d])
    w, rem = divmod(p*len(B)-sum(A)-sum(B), 2)
    if rem or w not in subsets:
        return None
    top = [(RIGHT, d, d+i) for i, d in enumerate(subsets[w])]
    return build(A, B, p+len(top), top)


def f(n, i):
    if n % 2:
        return 2*i % n
    return 2*(i+1) % (n+1)-1


def admissible(p, q, a, b):
    D = p-q
    w, rem = divmod(p+q-D*D, 4)
    x = max(a*b, comb(b+1, 2)-D*b-a*b, comb(a+1, 2)+D*a-a*b)
    return not rem and w >= x and (a+b > 0 or w == 0)


def consecutive(p, q, a, b):
    """Construct a cut with a crossing right requests and b left ones."""
    assert 0 <= a <= q and 0 <= b <= p and admissible(p, q, a, b)
    if a+b == 0:
        return first(range(p), range(q))
    D = p-q
    if b == 0 or comb(a+1, 2)+D*a > a*b or (p-b == q-a and a > b):
        opposite = consecutive(q, p, b, a)
        return [(1-s, d) for s, d in reversed(opposite)]
    h = p-b+a
    high = []
    for i in range(a):
        beta = f(a, a-1-i)
        v = 1+b-a+i+beta
        high.append((RIGHT, p-v, h-1-beta))
    M = comb(b+1, 2)-D*b
    if M <= 2*a*b:
        alpha = [f(b, b-1-i) for i in range(b)]
    else:
        alpha = [b-2*a-D+f(b, i)-i for i in range(b)]
    slack = (p+q-D*D)//4-a*b-max(0, M-2*a*b)
    alpha[alpha.index(max(alpha))] += slack
    for i, x in enumerate(alpha):
        u = 1+2*a-b+i+x
        high.append((LEFT, q-u, h+x))
    return build(range(p), range(q), h, high)


def cuts(assignment, A, B):
    n = len(A)+len(B)
    assert sorted(assignment) == sorted(
        [(LEFT, d) for d in A]+[(RIGHT, d) for d in B])
    lengths = [d+(i if side == LEFT else n-1-i)
               for i, (side, d) in enumerate(assignment)]
    assert sorted(lengths) == list(range(n))
    for h in range(n+1):
        short = {j for i, ((side, _), j) in enumerate(zip(assignment, lengths))
                 if (i < h) == (side == LEFT)}
        if short == set(range(len(short))):
            yield h, len(short)


def direct(A, B):
    """All assignments, choosing the places in order."""
    n = len(A)+len(B)

    def visit(i, L, R, used, partial):
        if i == n:
            yield partial
        for d in L:
            j = i+d
            if j < n and not used >> j & 1:
                yield from visit(i+1, L-{d}, R, used | 1 << j,
                                 partial+[(LEFT, d)])
        for d in R:
            j = n-1-i+d
            if j < n and not used >> j & 1:
                yield from visit(i+1, L, R-{d}, used | 1 << j,
                                 partial+[(RIGHT, d)])
    return visit(0, set(A), set(B), 0, [])


def small():
    cases = 0
    for p in range(6):
        for q in range(p+1):
            n = p+q
            if n > 8:
                continue
            for A in combinations(range(n), p):
                if sum(A)+comb(q, 2) > p*q+2:
                    continue
                for B in combinations(range(n), q):
                    if sum(A)+sum(B) > p*q+2:
                        continue
                    cases += 1
                    given = first(A, B)
                    all_cuts = {z for P in direct(A, B) for z in cuts(P, A, B)}
                    assert bool(all_cuts) == (given is not None)
                    if given is not None:
                        list(cuts(given, A, B))
                    if not B or max(B) <= p:
                        ok = any(h+c == n+p for h, c in all_cuts)
                        result = continuation(A, B)
                        assert ok == (result is not None)
                        if ok:
                            assert any(h+c == n+p
                                       for h, c in cuts(result, A, B))
    assert first([0, 1, 2, 4], [0, 1, 2, 4]) is None
    return cases


def cut_checks():
    cases = 0
    for n in range(1, 41):
        for p in range(n+1):
            q = n-p
            target = set()
            for a, b in product(range(q+1), range(p+1)):
                if not admissible(p, q, a, b):
                    continue
                P = consecutive(p, q, a, b)
                check = (p-b+a, n-a-b)
                assert check in set(cuts(P, range(p), range(q)))
                target.add(check)
                cases += 1
            if n <= 12:
                actual = {z for P in direct(range(p), range(q))
                          for z in cuts(P, range(p), range(q))}
                assert actual == target
    return cases


def double_star(p):
    g = p+1
    m = 2*p+2
    r = g+p
    original = [(0, i) for i in range(g, m+1)]+[(g, i) for i in range(1, g)]
    P = continuation(range(p), range(p))
    edges = [(x+2*p*(x >= g), y+2*p*(y >= g)) for x, y in original]
    for i, (side, d) in enumerate(P):
        x = g-1-d if side == LEFT else g+2*p+d
        edges.append((x, g+i))
    for count in (0, 1, 2, 7):
        start = g+p+1

        def shift(x):
            return x+count*(x >= start)
        new = [(shift(x), shift(y)) for x, y in edges]
        new += [(shift(r+2*p), start+j) for j in range(count)]
        assert sorted(abs(x-y) for x, y in new) == list(range(1, len(new)+1))


if __name__ == "__main__":
    first_count = small()
    cut_count = cut_checks()
    for p in (2, 4, 6, 16):
        double_star(p)
    print(f"{first_count} offset pairs, {cut_count} cut constructions passed.")
