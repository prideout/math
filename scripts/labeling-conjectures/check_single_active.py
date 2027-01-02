#!/usr/bin/env -S uv run --no-project
"""One active member in C. See graceful-single-active.md."""

from collections import Counter

from check_early_leaves import categories, label
from check_even_active import four
from check_mixed_centers import signed
from check_slot_residues import check, columns, cuts_for_pairs


def size(g):
    return len(g)-g.count(0)


def grow(H, L, cuts, counts):
    cuts_for_pairs(H, L, cuts, {j for j, _, _ in cuts}, len(H))
    left = Counter(counts)
    left.subtract(H+L)
    for j, a, b in reversed(cuts):
        u = left.pop(j)
        assert u >= 0 and u % 2 == 0
        H[a:a] = [j]*(u//2)
        L[b:b] = [j]*(u//2)
    assert not any(left.values())
    return check((H, L), len(H)-len(L), Counter(counts))


def base(b):
    """Return C position, H, L and cuts. The ordinary prefix has length m."""
    m = b-1 if b % 2 else b-b % 4
    a = m//2
    assert b >= 3
    H = list(range(m))
    cuts = [(j, j, 0) for j in H]
    if b % 2:
        if a % 2:
            C = m+2
            H += [a, C]
            X = [-1]+[1+((i-1) ^ 1) for i in range(1, a)]
            X += [-1]+list(range(a+1, m+1))
        else:
            C = m
            H += [a, b]
            X = [i ^ 1 for i in range(a)]+[-1]+list(range(a+1, m+1))
        if b == 3:
            cuts += [(3, 4, 0)]
    elif b == m:
        C = m
        H += [a, 0]
        X = [i ^ 1 for i in range(a)]+[m]+list(range(a+1, m+1))
    else:
        C = m
        H += [m-1, m+2, a, m+1]
        X = [-2, 1, 1, 0]+[(i ^ 1)-2 for i in range(4, a+2)]
        X += [-1]+list(range(a+1, m+1))
    L = [m-x for x in X]
    return C, H, L, cuts


def rows(groups, c, B):
    b = len(B)
    C, H, L, cuts = base(b)
    sizes = Counter(H+L)
    js = sorted(set(sizes)-{C})
    assert C % 4 == 0 and len(js) == b
    assert len(H)-len(L) == 1
    assert sorted(columns(H, L)) == list(range(sum(sizes.values())))
    positions = [None]*len(groups)
    positions[C] = c
    rest = B[:]
    adjustable = {j for j, _, _ in cuts}
    for j in js:
        if j not in adjustable:
            i = next(i for i in rest if size(groups[i]) == 2)
        elif sizes[j] > 2:
            i = next(i for i in rest if size(groups[i]) >= 4)
        else:
            continue
        positions[j] = i
        rest.remove(i)
    if b == 3:
        i = next(i for i in rest if size(groups[i]) % 4 == 2)
        positions[b] = i
        rest.remove(i)
    for j in js:
        if positions[j] is None:
            positions[j] = rest.pop()
    assert not rest
    counts = {j: size(groups[positions[j]]) for j in sizes}
    grow(H, L, cuts, counts)
    word = [None]*len(H+L)
    for j, z in zip(H+L, columns(H, L)):
        word[z] = j
    assert word.index(C) % 4 >= 2
    marked = {i for i in B if sum(x % 2 for x in groups[i])}
    if len(marked) < b:
        assert b % 2 and len(marked) % 2
        parity = {j: sum(z//2 for z, v in enumerate(word) if v == j) % 2
                  for j in js}
        if sum(parity[j] for j in js if positions[j] in marked) % 2:
            x, y = next((x, y) for x in js for y in js
                        if parity[x] != parity[y] and positions[x] in marked
                        and positions[y] not in marked)
            positions[x], positions[y] = positions[y], positions[x]
            counts = {j: size(groups[positions[j]]) for j in sizes}
            C, H, L, cuts = base(b)
            grow(H, L, cuts, counts)
            for j, z in zip(H+L, columns(H, L)):
                word[z] = j
    return positions, word


def correct_four(groups, c, B):
    x = next(i for i in B if size(groups[i]) >= 6)
    bit = lambda i: next(v for v in groups[i] if v) % 2
    same = [i for i in B if i != x and bit(i) == bit(x)]
    other = [i for i in B if bit(i) != bit(x)]
    core = [x]+(other[:3] if len(other) >= 3 else same[:2]+other[:1])
    outer = [i for i in B if i not in core]
    positions = [c]+outer+core+[None]*(len(groups)-len(B)-1)
    last = len(outer)+1
    word = [0]+[j for j, i in enumerate(outer, 1)
                for _ in range(size(groups[i])-1)]
    word += [j+last for j in four([size(groups[i]) for i in core])]
    word += list(range(last-1, 0, -1))
    return positions, word


def stack(S, late):
    """Even requests starting at 0. Two separated positions at the end."""
    if not S:
        return []
    if late:
        last = max(S)
        j = last-3 if last-1 not in S else last-4
        if last == j+3:
            H, L = [0, 0, 3], [3, 0, 0]
            cuts = [(0, 0, 0), (3, 2, 0)]
        else:
            H, L = [0, 0, 3, 3, 4], [4, 3, 3, 0, 0]
            cuts = [(0, 0, 0), (3, 2, 0), (4, 4, 0)]
        grow(H, L, cuts, {u-j: v for u, v in S.items() if u >= j})
    else:
        H, L = [], []
        j = len(S)
    prefix = [x for x in range(j) for _ in range(S[x]-1)]
    middle = [None]*len(H+L)
    for z, v in zip(columns(H, L), H+L):
        middle[z] = j+v
    return prefix+middle+list(range(j-1, -1, -1))


def endpoints(groups, c, B, M):
    n, b = len(groups), len(B)
    # t=1 starts from the high end when assigning the remaining active members.
    if n == 3:
        t, C, X = 0, 4, 0
        start = [(-1, 0), (3, 0), (2, 4)]
    elif b <= 2:
        t, C, X = 1, 3, 0
        start = [(n-1, 0), (n+1, 0), (n-3, 3)]
    else:
        t, C, X = 1, -1, 2
        start = [(n-2, 2), (n+1, 2), (n-3, -1)]
    positions = {j: None for j in range(-1, n+2)}
    for z, j in start:
        del positions[z]
    positions[C] = c
    rest = sorted(B, key=lambda i: size(groups[i]))
    positions[X] = rest.pop()
    late = max(0, b-(n-3)) if b > 2 else 0
    for j in range(late):
        positions[n-1+j] = rest.pop()
    if late:
        positions[n-4] = rest.pop()
    for j in range(b-late):
        if positions[j] is None:
            positions[j] = rest.pop()
    assert not rest
    S = Counter({j: size(groups[i]) for j, i in positions.items()
                 if i is not None})
    S.subtract(j for z, j in start)
    word = stack(+S, late)
    assert Counter(word) == +S
    start.extend(enumerate(word, n+2))
    P = {j: (M-(j+t)//2 if (j+t) % 2 == 0 else (j+3-t)//2)
         for j in range(-1, n+2+len(word))}
    return positions, start, P, t


def build(groups):
    A, C, B, D = categories(groups)
    n, b = len(groups), len(B)
    assert n % 2 and not A and len(C) == 1 and b
    c, = C
    assert size(groups[c]) == 1 and sum(groups[c]) % 2 == 0
    ans = label(groups)
    if ans is not None:
        return ans
    assert all(len({x % 2 for x in groups[i] if x}) == 1 for i in B)
    mixed = any(sum(x % 2 for x in groups[i]) == 0 for i in B)
    M = n+sum(map(len, groups))+sum(map(sum, groups))
    sizes = [size(groups[i]) for i in B]
    assert sum(sizes) % 4 == 2
    many = mixed and b >= 5 and max(sizes) > 2
    use = (b >= 3 and
           (b % 4 == 0 or b == 3 or sizes.count(2) >= 1+(b % 4 == 2)))
    if many or use:
        roots, word = (correct_four if many else rows)(groups, c, B)
        positions = dict(enumerate(roots))
        start = list(enumerate(word, n))
        P = {j: M-j//2 if j % 2 == 0 else (j+1)//2
             for j in range(n+len(word))}
        t = 1
    else:
        assert not mixed
        positions, start, P, t = endpoints(groups, c, B, M)
    for j in positions:
        if positions[j] is None:
            positions[j] = D.pop()
    assert not D and set(positions.values()) == set(range(n))
    edges = [(0, P[j]) for j in positions]
    demand = {j: groups[i].count(0) for j, i in positions.items()}
    active = {j: [x for x in groups[i] if x] for j, i in positions.items()}
    for z, j in start:
        edges.append((P[j], P[z]))
        demand[z] = active[j].pop()
    assert not any(active.values())
    assert set(P) == set(demand) and min(demand.values()) > 0
    lo = 1+max(x for x in P.values() if x <= M//2)
    hi = M-(len(P)-(lo-1))
    assert sorted(P.values()) == list(range(1, lo))+list(range(hi+1, M+1))
    h, l = signed([demand[j] for j in sorted(P)], -1)
    offset = min(P)+1
    for j, z in zip(h+l, columns(h, l)):
        v = hi-z//2 if (z+t) % 2 else lo+z//2
        edges.append((P[j+offset], v))
    assert sorted(v for u, v in edges) == list(range(1, M+1))
    assert sorted(abs(v-u) for u, v in edges) == list(range(1, M+1))
    return edges


def main():
    total = 0
    for n in range(3, 19, 2):
        for b in range(1, n):
            for s in (2, 4, 6):
                sizes = [s]*b
                if sum(sizes) % 4 == 0:
                    sizes[0] += 2
                B = [[1, 3]*(h//2)+[0] for h in sizes]
                D = [[0]]*(n-b-1)
                build([[2, 0, 0]]+B+D)
                total += 1
                if b >= 3 and b % 2 and s != 4:
                    E = [[2, 4]*(h//2)+[0]*3 for h in sizes]
                    for x in (1, b-2):
                        build([[4]+[0]*6]+E[:b-x]+B[b-x:]+D)
                        total += 1
    print(f"Checked {total} trees with one active member in C.")


if __name__ == "__main__":
    main()
