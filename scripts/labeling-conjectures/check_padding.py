#!/usr/bin/env -S uv run --no-project
"""Explicit permutations for workbook/graceful-padding.md."""

from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, permutations
from math import prod


def cyclic_group(group):
    """Try orders within a small group, then lift from residues to a line."""
    a, M = len(group), max(group)
    p = list(range(a+M))
    d = next(ds for ds in permutations(group)
             if len({(i+x) % a for i, x in enumerate(ds)}) == a)
    for i, x in enumerate(d):
        j = i+x
        p[i] = j
        while j >= a:
            p[j] = j-a
            j -= a
    return p


def cyclic(a, pos):
    work = sorted([0]*(-len(pos) % a) + list(pos))
    assert sum(work) % a == 0
    groups = []
    while work:
        size = min(2*a-1, len(work))
        take = next(set(ix) for ix in combinations(range(size), a)
                    if sum(work[i] for i in ix) % a == 0)
        groups.append([work[i] for i in take])
        work = [x for i, x in enumerate(work) if i not in take]
    blocks = [cyclic_group(g) for g in groups]
    want = [-a]*(sum(pos)//a) + list(pos)
    cost = check(want, blocks)
    assert cost <= a-1+(2*a-2)*max(pos)//a
    return blocks


def split(vertices):
    """Split a closed walk at repeats, omitting the repeated last vertex."""
    path, seen = [], {}
    for v in vertices:
        if v in seen:
            j = seen[v]
            yield path[j:]
            for u in path[j:]:
                del seen[u]
            path = path[:j]
        seen[v] = len(path)
        path.append(v)
    assert len(path) == 1


def shifts(cycles, q):
    """Minimize the conditional expectation for base 2 in the packing lemma."""
    totals = Counter()
    chances = []
    for C in cycles:
        assert len(C) == len(set(C))
        row = Counter((s, j+t) for s, j in C for t in range(q))
        chances.append(row)
        totals.update(row.keys())
    values = {v: prod(q+row[v] for row in chances) for v in totals}
    for C, row in zip(cycles, chances):
        for v, w in values.items():
            assert w % (q+row[v]) == 0
            values[v] = w//(q+row[v])
        choices = ([(s, j+t) for s, j in C] for t in range(q))
        best = min(choices, key=lambda vs: sum(values[v] for v in vs))
        for v in best:
            values[v] *= 2
        yield best


def matching(edges):
    """One perfect matching, found with augmenting paths."""
    owner = {}

    def place(u, seen):
        for v in edges[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in owner or place(owner[v], seen):
                owner[v] = u
                return True
        return False

    for u in edges:
        assert place(u, set())
    return {u: v for v, u in owner.items()}


def pack(cycles, types, h, q):
    """Return actual permutations, with added loops, on the indicated sites."""
    W = q+h-1
    edges = {(s, i): Counter() for i in range(W) for s in types}
    for C in shifts(cycles, q):
        for u, v in zip(C, C[1:]+C[:1]):
            edges[u][v] += 1
    B = max(row.total() for row in edges.values())
    r = sum(map(len, cycles))
    assert 2**B * q**r <= len(edges)*(q+1)**r
    for u, row in edges.items():
        if row.total() < B:
            row[u] = B-row.total()
    blocks = []
    for _ in range(B):
        M = matching(edges)
        assert set(M) == set(M.values()) == edges.keys()
        for u, v in M.items():
            edges[u][v] -= 1
            if not edges[u][v]:
                del edges[u][v]
        blocks.append(M)
    assert not any(edges.values())
    return blocks


def general(requests):
    counts = Counter(requests)
    a, b = -min(counts), max(counts)
    h = a+b
    assert a > 0 and b > 0 and sum(requests) == counts[0] == 0
    mass = {v: abs(v)*c for v, c in counts.items()}
    blocks = []
    for x in sorted(v for v in counts if v < 0):
        for y in sorted(v for v in counts if v > 0):
            amount = min(mass[x], mass[y])
            mass[x] -= amount
            mass[y] -= amount
            t = amount//(-x*y)
            blocks += [[(i+y) % (y-x) for i in range(y-x)]]*t
            counts[x] -= t*y
            counts[y] -= t*(-x)
    assert not any(mass.values())
    assert all(v >= 0 for v in counts.values())
    assert counts.total() < (len(counts)-1)*h
    left = sorted(x for x in counts.elements() if x < 0)
    right = sorted(x for x in counts.elements() if x > 0)
    j, path = 0, [(1, a-1)]
    while left or right:
        j += left.pop() if j > 0 else right.pop()
        assert -a < j <= b
        path.append((1, j+a-1))
    cycles = list(split(path))
    for q in (h+1, h):
        extra = [[M[1, i][1] for i in range(q+h-1)]
                 for M in pack(cycles, (1,), h, q)]
        w = check(requests, blocks+extra)
    assert w <= 3*h*h
    return blocks+extra


def check(requests, blocks):
    got = Counter()
    for p in blocks:
        assert sorted(p) == list(range(len(p)))
        got.update(j-i for i, j in enumerate(p))
    w = got.pop(0, 0)
    assert got == Counter(requests)
    return w


def second_gap(requests, blocks, e):
    sizes = [len(p) for p in blocks]
    best = min(range(len(sizes)+1),
               key=lambda i: abs(sum(sizes)-2*sum(sizes[:i])))
    l, r = sum(sizes[:best]), sum(sizes[best:])
    extra = abs(e)+max(sizes)+2
    n = l+r+extra
    n += (n+e) % 2
    cut = (n+e)//2
    assert l < cut < n-r
    p = list(range(n))
    start = 0
    for i, block in enumerate(blocks):
        if i == best:
            start = n-r
        p[start:start+len(block)] = [start+x for x in block]
        start += len(block)
    check(requests, [p])
    assert p[cut-1:cut+1] == [cut-1, cut]
    assert set(p[:cut]) == set(range(cut))


if __name__ == "__main__":
    cases = 0
    for a in range(1, 6):
        for pos in combinations_with_replacement(range(1, 5), 7):
            if sum(pos) % a == 0:
                cyclic(a, pos)
                cases += 1
    cyclic(4, [1, 1, 2, 4])
    mixed = 0
    for row in combinations_with_replacement([-4, -3, -2, -1, 1, 2, 3, 4], 7):
        if sum(row) == 0:
            second_gap(row, general(row), 3)
            mixed += 1
    for row in ([-3]*21+[2]*15+[3]*5+[6]*3, [-5]*8+[-2]*3+[1, 3]+[6]*7,
                [-5, -3, 2, 6]*9, [-7, -6, -3, 1, 4, 5, 6]*4):
        for e in (-2, 0, 5):
            second_gap(row, general(row), e)
            mixed += 1
    print(f"{cases+1} cyclic constructions and {mixed} general ones passed.")
