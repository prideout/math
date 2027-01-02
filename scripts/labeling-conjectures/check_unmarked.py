#!/usr/bin/env -S uv run --no-project
"""Unmarked odd groups. See graceful-unmarked.md."""

from collections import Counter
from itertools import product

from check_early_leaves import categories, label, walk
from check_middle_gap import middle
from check_mixed_centers import finish
from check_penultimate import tree
from check_single_active import build as single, size
from check_slot_residues import append, check, columns, signed_identity


def active(groups, i):
    return [v for v in groups[i] if v]


def marked(groups, i):
    return active(groups, i)[0] % 2


def realize(groups, order, requests, vertices, cursor, lists):
    """Finish a partial walk using lists for the last level."""
    H, L = lists
    n = len(groups)
    m = n+len(vertices)
    M = n+sum(map(len, groups))+sum(map(sum, groups))
    P = [M-i//2 if i % 2 == 0 else (i+1)//2 for i in range(M+1)]
    roots = dict(zip(order, P))
    edges = [(0, v) for v in roots.values()]
    seen = [[] for _ in groups]
    for z, i in enumerate(vertices):
        edges.append((roots[i], P[n+z]))
        seen[i].append(requests[n+z-cursor])
    for j, i in enumerate(order):
        seen[i] += [0]*requests[j-cursor]
        assert sorted(seen[i]) == sorted(groups[i])
    assert Counter(H+L) == +requests and (m-cursor) % 2
    for j, z in zip(H+L, columns(H, L)):
        edges.append((P[cursor+j], P[m+z]))
    assert sorted(v for u, v in edges) == list(range(1, M+1))
    assert sorted(abs(u-v) for u, v in edges) == list(range(1, M+1))
    return edges


def promote(groups, order, x, gap, build=middle, active_order=None):
    """One earlier leaf of x goes in the active pass at local position gap."""
    work = [g[:] for g in groups]
    work[x].remove(0)
    work[x].append(1)
    vertices = walk(work, order)
    values = [active(groups, i) for i in range(len(groups))]
    if active_order is not None:
        values = active_order
    values[x].insert(gap, 0)
    m = sum(map(len, values))
    counts = [values[i].pop(0) for i, live in vertices[:m]]
    return realize(groups, sum(order, []), Counter(dict(enumerate(counts))),
                   [i for i, _ in vertices], len(groups), build(counts))


# Extra pair at -1 followed by k ones, a gap and at least three counts >= 2.
def bridge(k):
    if k in (0, 1):
        H = [0, -1, 3, 2] if k else [-1, 2, 1]
        L = [4, -1] if k else [3, -1]
    else:
        if k % 4 == 3:
            start, H, I = 3, [0, -1, -1, 5, 2, 6], [6, 3, 4, 9]
        else:
            start, H, I = 5, [0, -1, 3, -1, 4, 2, 7, 8], [2, 7, 8, 5]
        assert k >= start and (k-start) % 4 == 0
        L = [1]
        signed_identity(H[:5]+L, [-1, -1], I)
        signed_identity(columns(H[:5], L), [], [10+2*i-v
                                                for i, v in enumerate(I)])
        H = H[:5]+[v+r for r in range(0, k-start, 4) for v in I]+[
            v+k-start for v in H[5:]]
    C = Counter([-1, -1]+list(range(k)))
    C.update(range(k+1+(k > 1), k+4))
    check((H, L), k+1+int(k > 1), C)
    return k+1, H, L, [(-1, 0, 0)]


def front(groups, C, B, D, x):
    """Use x first, retain the earlier leaves at the first C group."""
    n = len(groups)
    assert groups[x].count(0) == 1
    B = sorted([i for i in B if i != x],
               key=lambda i: -groups[i].count(0))
    D = [i for i in D if i != x]
    assert all(len(groups[i]) == 1 for i in D)
    work = [g[:] for g in groups]
    work[x].remove(0)
    work[x].append(1)
    raw = walk(work, [[x], C, B, D])
    values = [active(groups, i) for i in range(n)]
    values[x].sort()
    values[x].append(0)
    m = sum(map(len, values))
    vertices = [i for i, _ in raw[:m]]
    data = [values[i].pop(0) for i in vertices]
    large = [i for i in B if groups[i].count(0) >= 3]
    for i in large:
        vertices.extend([i]*(groups[i].count(0)-2))
    vertices += large[::-1]
    for i in C[:0:-1]:
        vertices.extend([i]*(groups[i].count(0)-1))
    k = n-2
    E = groups[C[0]].count(0)
    demand = Counter({-1: E, **dict(enumerate([1]*k+data))})
    hole = k+data.index(0)
    assert min(demand[j] for j in range(hole+1, hole+4)) >= 2
    if demand[hole-1] > 1:
        F = ([-1]*(E//2), [-1]*(E//2))
        for j in range(hole):
            v = demand[j]-2*(j == hole-1)
            append(F, [0]*(v//2+1), [0]*(v//2))
        last = Counter({-1: 2, **{j-hole: v for j, v in demand.items()
                                 if j > hole}})
        append(F, *finish(bridge(0), last))
    else:
        F = finish(bridge(hole), demand)
    return realize(groups, [x]+C+B+D, demand, vertices, 2, F)


def pairs(groups, B, odd):
    """Return a B order with pairs of matching marks."""
    if all(marked(groups, i) for i in B):
        return B
    U = [i for i in B if not marked(groups, i)]
    V = [i for i in B if marked(groups, i)]
    assert len(U) % 2 == int(not odd)
    return U+V


def build(groups):
    A, C, B, D = categories(groups)
    assert (A or C) and B and len(groups) % 2
    assert all(not any(v % 2 for v in groups[i]) for i in A+C)
    if ans := label(groups):
        return ans
    assert all(len({v % 2 for v in active(groups, i)}) == 1 for i in B)
    R = sum(size(groups[i]) for i in A+C)
    if not A and R == 1:
        return single(groups)
    V = [i for i in B if marked(groups, i)]
    U = [i for i in B if not marked(groups, i)]
    if U:
        assert len(B) % 2 == R % 2 and len(V) % 2 and len(D) % 2
        assert all(size(groups[i]) % 4 == 2 for i in B)
    else:
        assert R % 2 and sum(size(groups[i]) for i in B) % 4 == 2

    # Choose a gap after an odd number of unmarked members.
    for x in D+(V if R % 2 else []):
        a, c = A[:], C[:]
        if groups[x].count(0) == 1:
            if not a:
                continue
            a.insert(1, x)
        else:
            r = 1-len(a) % 2
            if r > len(c):
                continue
            c.insert(r, x)
        b = pairs(groups, [i for i in B if i != x], R % 2)
        return promote(groups, [a, c, b, [i for i in D if i != x]], x, 0)

    if not A:
        if R % 2 == 0:
            # R=2 may need an unmarked B first after C.
            assert D
            if R == 2:
                for x in V:
                    if groups[x].count(0) >= 3:
                        return promote(groups, [[], C[:1]+[x]+C[1:],
                                                U+[i for i in V if i != x], D],
                                       x, 0)
            return front(groups, C, U+V, D, D[0])
        assert R >= 3
        return front(groups, C, B, D, D[0] if D else B[0])

    # Only A, B and D. An even number of unmarked A members.
    assert not C and R % 2 == 0 and D and U
    x = D[0]
    assert groups[x].count(0) >= 3
    b = U+V
    if R % 4 == 0:
        if max(size(groups[i]) for i in U) >= 6:
            h = next(i for i in U if size(groups[i]) >= 6)
            b = [h]+[i for i in b if i != h]
        elif len(U) >= 3:
            pass
        elif max(size(groups[i]) for i in V) >= 6:
            h = next(i for i in V if size(groups[i]) >= 6)
            b = [h]+[i for i in b if i != h]
            if 1 in groups[h]:
                if groups[h].count(0) >= 3:
                    return tree(groups, h)[0]
                return promote(groups, [A[:1]+[h]+A[1:], [],
                                        U+[i for i in V if i != h], D], h, 0)
        elif len(V) >= 3:
            b = V[:3]+U+V[3:]
    return promote(groups, [A, [x], b, D[1:]], x, 0)


def main():
    total = 0
    for r in range(1, 6):
        for a in range(r+1):
            for b in range(1, 6):
                d = 1-(r+b) % 2
                for h, e, t in product((1, 3), (1, 3), (1, 3)):
                    O = [[2]*h+([0, 0] if i >= a else []) for i in range(r)]
                    for v in range(1, b+1):
                        E = [[2, 4]+[0]*e for _ in range(b-v)]
                        M = [[1]*((6 if i == 0 else 2))+[0]*t
                             for i in range(v)]
                        if v == b and b % 2 == 0:
                            M[0].extend([1, 1])
                        G = O+M+E+[[0]*e for _ in range(d)]
                        if label(G) is None:
                            build(G)
                            total += 1
    print(f"Checked {total} trees missed by the two passes.")


if __name__ == "__main__":
    main()
