#!/usr/bin/env -S uv run --no-project
"""Check the parity spans in graceful-even-centers.md and build labelings."""

from collections import Counter
from itertools import combinations, combinations_with_replacement

from check_balanced_six import block, ends
from check_levels import arrays, order
from check_slot_residues import append, columns, cuts_for_pairs
from check_slot_terminal import masks, terminal


# a,b,c stand for -1,-2,-3. The last digit of a cut is its low
# coordinate and the middle digits give its high coordinate.
# The group counts (even, odd) are read directly from the row.
ROWS = [
    ("c142234", "4a", "a00 c21 421 232 142 352", 0),
    ("b21234", "0", "000 121 231 341 451", 0),
    ("b231234", "30", "000 b21 321 132 242 462", 0),
    ("c12234", "a", "a00 221 131 341 451", 0),
    ("0b31234", "10", "000 110 b11 321 242 462", 0),
    ("0b33144", "12", "000 110 b11 321 241 452", 0),
    ("0011234", "3b", "000 110 320 b21 242 462", 0),
    ("b2110434", "3b2", "000 320 b21 122 242 473", 0),
    ("b2301144", "32b", "000 320 b21 143 253 463", 0),
    ("ac2a4415366", "2c51", "a00 210 c11 421 152 362 694 5104", 0),
    ("ac44a321566", "251c", "a00 210 c11 421 141 374 694 5104", 0),
    ("c1221", "a2", "a00 221 c22 142", 1),
    ("c122", "a", "a00 221 131", 0),
    ("c1a221", "aa2", "a00 221 c33 153", 1),
    ("c121", "a", "a00 221 131", 1),
    ("c1a212", "aa1", "a00 221 142", 0),
]


def decode(z):
    return -1-'abc'.index(z) if z in 'abc' else int(z)


def initial(h, l, text, switch):
    high = tuple(map(decode, h))
    low = tuple(map(decode, l))
    cuts = [(decode(z[0]), int(z[1:-1]), int(z[-1])) for z in text.split()]
    counts = Counter(high+low)
    r = len(counts)
    t = int(-3 in counts)
    assert set(counts) == ({-3, -1} | set(range(1, r-1)) if t else
                           {-2} | set(range(r-1)))
    assert len(high)-len(low) == r-1
    assert switch == 0 or r == 4
    free = {j for j, i, k in cuts}
    assert free <= set(counts)
    cuts_for_pairs(high, low, cuts, free, len(high))
    places(high, low, switch)
    return t, counts, high, low, cuts, switch


def places(high, low, switch):
    result = columns(high, low)
    result = [z ^ switch for z in result]
    assert sorted(result) == list(range(len(result)))
    return result


def kind(sizes):
    odd = sum(a % 2 for a in sizes)
    return len(sizes)-odd, odd


def size(d):
    """Reduced size. Exactly one stays separate."""
    return 1 if d == 1 else 2+(d-2) % 4


def maps(counts, free, sizes, js, avail):
    """Use the first remaining group of each reduced size."""
    if not js:
        yield {}
        return
    j = js[0]
    seen = set()
    for i in sorted(avail):
        m = sizes[i]
        if m in seen or m < counts[j] or (m-counts[j]) % 2:
            continue
        if j not in free and m != 1:
            continue
        seen.add(m)
        for rec in maps(counts, free, sizes, js[1:], avail-{i}):
            rec[j] = i
            yield rec


def arrangements(row, sizes):
    t, counts, H, L, cuts, switch = row
    if kind(sizes) != kind(counts.values()):
        return
    js = sorted(counts)
    free = {j for j, u, v in cuts}
    n = len(js)
    reduced = list(map(size, sizes))
    swaps = [(a, b) for a, b in combinations(range(n), 2)
             if reduced[a] == reduced[b]]
    for fixed in maps(counts, free, reduced, js, set(range(n))):
        for a, b in [(0, 0)]+swaps:
            which = {j: (a if i == b else b if i == a else i)
                     for j, i in fixed.items()}
            h, l = list(H), list(L)
            for j, u, v in reversed(cuts):
                k = (sizes[which[j]]-counts[j])//2
                h[u:u] = [j]*k
                l[v:v] = [j]*k
            assert Counter(h+l) == {j: sizes[which[j]] for j in js}
            yield t, which, h, l, switch


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)


def span(rows, sizes):
    """One bit per group, plus the internal swaps of its members."""
    F = [set(), set()]
    mixed = [set(), set()]
    n = len(sizes)
    for row in rows:
        for _, which, h, l, switch in arrangements(row, sizes):
            children = places(h, l, switch)
            for p in (0, 1):
                D = Counter(which[j] for j, z in zip(h+l, children)
                            if (z+p)//2 % 2)
                F[p].add(sum((a % 2) << i for i, a in D.items()))
                mixed[p].update(i for i, a in D.items() if a < sizes[i])
    for p in (0, 1):
        base = next(iter(F[p]))
        assert rank(z ^ base for z in F[p]) == n-1, (sizes, p)
        assert all(a == 1 or i in mixed[p] for i, a in enumerate(sizes))


def audit(rows):
    covered = set()
    for e, o in [(1, 5), (3, 3), (5, 1), (7, 1), (1, 3)]:
        for E in combinations_with_replacement([2, 4], e):
            for O in combinations_with_replacement([1, 3, 5], o):
                span(rows, E+O)
                covered.add(E+O)
    print(f'Checked both colors for {len(covered)} size lists.')


def take(groups):
    """Make the first block nonconstant in leaf parity when possible."""
    even = [i for i, g in enumerate(groups) if len(g) % 2 == 0]
    odd = [i for i, g in enumerate(groups) if len(g) % 2]
    n = len(groups)
    e = len(even)
    assert n % 2 == 0 and e % 2 == 1 and n >= 4
    if e == 1:
        k, r = 1, min(5, n-1)
    elif e % 4 == 1:
        k, r = 5, 1
    elif len(odd) >= 3:
        k, r = 3, 3
    else:
        k, r = 7, 1
    assert k <= e
    for side in (even, odd):
        for i in side:
            if any((a-groups[i][0]) % 2 for a in groups[i]):
                side.remove(i)
                side.insert(0, i)
                return even[:k]+odd[:r], even[k:], odd[r:]
    i = even[0]
    j = next((z for z in odd if (groups[i][0]-groups[z][0]) % 2), None)
    if j is not None:
        odd.remove(j)
        odd.insert(0, j)
    else:
        i = next((z for z in even if (groups[z][0]-groups[odd[0]][0]) % 2), i)
        even.remove(i)
        even.insert(0, i)
    return even[:k]+odd[:r], even[k:], odd[r:]


def label(groups, rows):
    """Return the labels in breadth-first order."""
    n = len(groups)
    sizes = list(map(len, groups))
    counts = [a for g in groups for a in g]
    m = len(counts)
    N = sum(counts)
    M = n+m+N
    root, degree, kids = arrays([[n], sizes, counts])
    head, even, odd = take(groups)
    tail = even+odd
    k = n//2
    targets = masks(m, sum(a % 2 == 0 for a in counts))
    first = [sizes[i] for i in head]
    for row in rows:
        for t, which, h, l, switch in arrangements(row, first):
            pos = {j: head[a] for j, a in which.items()}
            pos.update(enumerate(tail, len(head)-1))
            assert not (tail and switch)
            for i in range(0, len(even), 4):
                append((h, l), *block("Q", [sizes[a] for a in even[i:i+4]]))
            for i in odd:
                append((h, l), *block("O", [sizes[i]]))
            assert len(h)-len(l) == n-1
            slots = [[] for _ in groups]
            for j, z in zip(h+l, places(h, l, switch)):
                slots[pos[j]].append(z)
            families = [(kids[i+1], slots[i]) for i in range(n)]
            second = order(families, m, degree, targets)
            if second is not None:
                break
        else:
            continue
        break
    else:
        raise AssertionError(groups)

    values = [0]*(M+1)
    for i in range(k+1):
        values[pos[2*(i-1)-t]+1] = M-i
    for i in range(1, k):
        values[pos[2*i+t-1]+1] = i
    lo, hi = k, M-k-1
    start_high = bool(t ^ switch)
    for v, a in zip(second, ends(lo, hi, start_high)):
        values[v] = a
    lo += m//2+int(not start_high)
    hi -= m//2+int(start_high)
    leaves = ends(lo, hi, not start_high)
    h, l = terminal([degree[v] for v in second])
    for j, z in zip(h+l, columns(h, l)):
        v = kids[second[j]].pop()
        values[v] = leaves[z]
    assert sorted(values) == list(range(M+1))
    assert sorted(abs(values[v]-values[root[v]]) for v in range(1, M+1)
                  ) == list(range(1, M+1))
    return values


def main():
    rows = [initial(*r) for r in ROWS]
    audit(rows)
    total = 0
    for e, o in [(1, 3), (1, 5), (3, 3), (5, 1), (7, 1), (9, 3), (11, 7)]:
        for t in range(4):
            sizes = [2+2*((j+t) % 3) for j in range(e)]
            sizes += [1+2*((j+t) % 4) for j in range(o)]
            for i in range(e+o+1):
                groups = [[1+int((j < e) ^ (t % 2))]*a
                          for j, a in enumerate(sizes)]
                if i < e+o:
                    groups[i][0] += 1
                label(groups, rows)
                total += 1
    print(f'Checked the labels and lengths on {total} examples.')


if __name__ == '__main__':
    main()
