#!/usr/bin/env -S uv run --no-project
"""Construct and check the all-even case of graceful-even-active.md."""

from itertools import product

from check_early_leaves import categories, finish, label
from check_slot_residues import columns, cuts_for_pairs, insert_pairs
from check_slot_terminal import parity


# Four reversed pairs of intervals, plus isolated pairs. These formulas
# implement the existence theorems without a search for a sequence.
PAIRS = {
    (1, 4): ([(1, 2), (1, 1), (4, 6), (4, 5)],
             [(2, 1, 6, 4), (3, 2, 7, 6), (4, 3, 6, 5), (8, 7, 8, 8)]),
    (1, 5): ([(1, 2), (1, 1), (4, 6), (4, 5)],
             [(2, 1, 6, 4), (3, 2, 7, 6), (4, 3, 8, 8), (6, 5, 8, 7),
              (8, 9, 8, 10)]),
    (1, 6): ([(1, 3), (1, 1), (4, 9), (5, 8)],
             [(2, 1, 6, 5), (3, 2, 5, 4), (3, 3, 7, 9), (6, 6, 8, 11),
              (6, 7, 6, 8), (8, 10, 8, 13)]),
    (1, 3): ([(1, 3), (1, 1), (4, 5), (4, 5)],
             [(2, 1, 6, 4), (3, 2, 3, 3), (6, 5, 8, 7)]),
    (2, 6): ([(1, 4), (1, 1), (5, 9), (7, 8)],
             [(2, 1, 6, 7), (3, 2, 5, 6), (3, 3, 5, 5), (3, 4, 7, 9),
              (6, 8, 8, 11)]),
    (2, 7): ([(1, 3), (1, 2), (5, 10), (6, 8)],
             [(2, 1, 6, 8), (2, 2, 6, 6), (3, 3, 7, 9), (4, 4, 6, 7),
              (5, 5, 7, 10), (8, 11, 8, 13)]),
}


def sequence(n, d=1):
    """Pairs with differences d through n. Hook for n = 2 or 3 mod 4."""
    small = {(1, 0): [], (1, 1): [(1, 2)], (1, 2): [(1, 2), (3, 5)],
             (2, 2): [(1, 3)], (2, 3): [(1, 3), (2, 5)]}
    if (d, n) in small:
        pairs = small[d, n]
    else:
        v = next(k for e, k in PAIRS if e == d and (k-n) % 4 == 0)
        r = (n-v)//4
        assert r >= 0
        runs, points = PAIRS[d, v]
        scheme = [(0, 4), (1, 3), (4, 8), (5, 7)]
        pairs = [(i*r+a+t, j*r+b-t) for (i, j), (a, b) in zip(scheme, runs)
                 for t in range(r)]
        pairs += [(i*r+a, j*r+b) for i, a, j, b in points]
    k = 2*len(pairs)
    target = list(range(1, k+1))
    if n % 4 >= 2:
        target[-1] += 1
    assert sorted(x for P in pairs for x in P) == target
    assert sorted(y-x for x, y in pairs) == list(range(d, n+1))
    return pairs


def triples(b):
    """Each (parent, [child, child]) uses positions in M,1,M-1,2,..."""
    assert b >= 2 and b % 2 == 0
    l = b//4
    k = 3*b//2
    if b % 4:
        high = [(i, k-i) for i in range(k//2+1)]
        low = [(y-x, l+x, l+y) for x, y in sequence(l)]
    elif l % 4 < 2:
        high = [(i, k+1-i) for i in range(1, k//2+1)]
        low = [(y-x, l+x, l+y) for x, y in sequence(l)]
    else:
        high = [(0, k), (1, k-3), (4*l, k-1)]
        for i in range(1, l):
            high += [(2*i+1, k-2*i), (2*i, k-3-2*i)]
        high.extend((i, k-3-i) for i in range(2*l, 3*l-1))
        low = [(y-x, l+x, l+y) for x, y in sequence(l, 2)]
    plan = [(2*i, [2*j, 2*(j-i)-1]) for i, j in high]
    plan += [(4*z-1, [4*x-1, 4*y-1]) for x, y, z in low]
    if b % 4 == 0 and l % 4 >= 2:
        plan.append((2*k-3, [3, 2*k-7]))
    used = [j for v, pair in plan for j in [v]+pair]
    assert len(set(used)) == len(used) == 3*b and 0 <= min(used) <= max(used) <= 3*b
    assert {((v+1)//2) % 2 for v, _ in plan} == {0, 1}
    return plan


def two(q, r):
    """The group at H_0 is unmarked, that at H_1 marked."""
    a = [j for i in range(r+2, r+2+q) for j in (2*i-1, 2*i)]
    b = [j for i in range(1, r+1) for j in (2*i-1, 2*i+2)]
    return [(0, a), (2, b)]


def four(sizes):
    high, low = [0, 1, 2, 0, 0, 3], [2, 1, 0, 3, 0, 0]
    cuts = [(j, j, 0) for j in range(4)]
    cuts_for_pairs(high, low, cuts, set(range(4)), len(high))
    numbers = {j+1: (v-(6 if j == 0 else 2))//2 for j, v in enumerate(sizes)}
    assert all(v >= 0 and v % 2 == 0 for v in numbers.values())
    insert_pairs(high, low, cuts, numbers)
    z = columns(high, low)
    assert sorted(z) == list(range(sum(sizes)))
    word = [None]*len(z)
    for i, j in zip(z, high+low):
        word[i] = j
    for j in range(4):
        assert word.count(j) == sizes[j]
        assert sum(i//2 for i, v in enumerate(word) if v == j) % 2 == 0
    return word


def larger(n, sizes, marks):
    g = next(i for i, s in enumerate(sizes) if s >= 6)
    same = [i for i, x in enumerate(marks) if x == marks[g] and i != g]
    other = [i for i, x in enumerate(marks) if x != marks[g]]
    core = [g]+(other[:3] if len(other) >= 3 else same[:2]+other[:1])
    outer = [i for i in range(len(sizes)) if i not in core]
    pref = [i for i in outer for _ in range(sizes[i]-1)]
    word = pref+[core[j] for j in four([sizes[i] for i in core])]+outer[::-1]
    children = [[] for _ in sizes]
    for z, i in enumerate(word, n):
        children[i].append(z)
    plan = [None]*len(sizes)
    for v, i in enumerate(outer+core):
        plan[i] = v, children[i]
    return plan


def build(groups):
    a, c, b, d = categories(groups)
    n = len(groups)
    assert n % 2 and not a and not c
    ans = label(groups)
    if ans is not None:
        return ans
    live = [[v for v in groups[i] if v] for i in b]
    sizes = list(map(len, live))
    marks = [row[0] % 2 for row in live]
    assert all(s % 4 == 2 for s in sizes) and len(b) % 2 == 0
    assert all(x % 2 == t for row, t in zip(live, marks) for x in row)
    assert sum(marks) % 2
    if len(b) == 2:
        i, j = marks.index(0), marks.index(1)
        plan = two(sizes[i]//2, sizes[j]//2)
        if i:
            plan.reverse()
    elif max(sizes) > 2:
        plan = larger(n, sizes, marks)
    else:
        plan = triples(len(b))

    M = n+sum(map(len, groups))+sum(map(sum, groups))
    N = n+sum(sizes)
    P = [M-i//2 if i % 2 == 0 else 1+i//2 for i in range(N)]

    def counts():
        result = [0]*N
        for i, row, (v, Z) in zip(b, live, plan, strict=True):
            result[v] = groups[i].count(0)
            for z, x in zip(Z, row, strict=True):
                result[z] = x
        return result

    if not parity([x or 1 for x in counts()]):
        assert max(sizes) == 2
        i, j = next((i, j) for i, x in enumerate(marks)
                    for j, y in enumerate(marks) if x != y
                    and ((plan[i][0]+1)//2-(plan[j][0]+1)//2) % 2)
        plan[i], plan[j] = plan[j], plan[i]

    demand = counts()
    free = [i for i, c in enumerate(demand) if not c]
    assert len(free) == len(d)
    for v, i in zip(free, d):
        demand[v] = len(groups[i])
        plan.append((v, []))
    edges = [(0, P[v]) for v, _ in plan]
    edges.extend((P[v], P[z]) for v, Z in plan for z in Z)
    k = N//2
    assert parity(demand)
    assert sorted(abs(u-v) for u, v in edges) == sorted(P)
    return finish(M, edges, P, demand, k+1, M-k-1, 0)


def verify(groups):
    edges = build(groups)
    kids = [[] for _ in range(1+len(edges))]
    for u, v in edges:
        kids[u].append(v)
    got = [sorted(len(kids[z]) for z in kids[v]) for v in kids[0]]
    assert sorted(got) == sorted(sorted(g) for g in groups)


def main():
    for b in range(2, 106, 2):
        triples(b)
    for e in product((0, 4, 8), repeat=4):
        four([6+e[0], 2+e[1], 2+e[2], 2+e[3]])
    samples = [[0], [1, 2, 0], [2, 0, 2], [1, 1, 0], [2]*4+[0]]
    tests = 0
    for G in product(samples, repeat=3):
        if G.count([0]) <= 1:
            verify(G)
            tests += 1
    for b in range(2, 36, 2):
        for v in (0, 1, 2, 3):
            sizes = [2+4*((i+v) % 3) if i < v else 2 for i in range(b)]
            G = [[1+(i != v % b)]*s+[0]*(1+2*(i % 3))
                 for i, s in enumerate(sizes)]
            verify(G+[[0]]*(1+2*(v % 2)))
            tests += 1
    print(f"Checked 52 triple systems, 81 enlarged rows and {tests} trees.")


if __name__ == "__main__":
    main()
