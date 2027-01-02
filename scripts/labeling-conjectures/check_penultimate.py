#!/usr/bin/env -S uv run --no-project
"""Leave one or two empty positions before the last active parent."""

from collections import Counter
from itertools import product

from check_early_leaves import categories, walk
from check_slot_residues import CAPS, extend, insert_pairs, residue
from check_slot_terminal import (
    PREFIXES, append, check, columns, cuts_for_pairs, exception, kept, move,
    pair_slots, parity, positions, prefix, terminal, width, with_pairs,
)

# Local lists from cursor 1 to cursor u. The gap is at u+1.
ENDS = {
    "025": ([0, 1, 1, 2], [4, -1], [(2, 2, 0)]),
    "02225": ([0, 1, 1, 1, 2], [1, 4, -1], [(1, 1, 0), (2, 2, 0)]),
    "06669": ([0, 1, 2, 3, -1, 5, 8, 6, 5], [5, 4, 5],
              [(6, 7, 2), (5, 8, 2)]),
}


def audit():
    names = set()
    for name in PREFIXES:
        b, c = positions(name[-2:])
        d = kept(name[:-2], b, c-b)[1]
        assert c-d in (2, 3)
        if c-d == 2 and b <= d:
            names.add(name)
            assert b < d
            high, low, cuts = ENDS[name]
            target = Counter(range(d))
            target.update(i-1 for i in positions(name))
            check((high, low), d-1, target)
            needed = pair_slots(name[:-2]) | {d-1}
            cuts_for_pairs(high, low, cuts, needed, len(high))
    assert names == set(ENDS)


def hole(C):
    """Return None outside the sufficient criterion."""
    n = len(C)-1
    assert C[-2] == 0 and C[-1] % 2 == 1 and all(x > 0 for x in C[:-2])
    if sum(C) % 2 != n % 2 or not parity(C):
        return None
    w = width(C)
    assert w in (n-2, n)
    if w == n-2 and C[-1] > 1:
        return None
    r = min(w, n-1)
    out, (a, word, numbers, b) = prefix(C[:r])
    u, c = r-a, n-a
    left = 0 if w == n else C[w]
    if b is None:
        assert w == n-2 and left % 2 == 0
        b = u
        left -= 1
    assert kept(word, b, c-b)[1] == u
    name = exception(word, b, c-b)
    if name:
        assert w == n-2 and left % 2 == 1
        numbers[u] = left//2
        append(out, *with_pairs(ENDS[name], numbers))
    else:
        block, d = move(word, b, c-b, numbers)
        assert d == u
        append(out, *block)
        if w == n:
            k = C[-1]//2
            append(out, [0]*k, [0]*k)
        else:
            assert left % 2 == 1
            append(out, [-1]*(left//2), [-1]*(left//2+1))
    return check(out, w, Counter(dict(enumerate(C))))



# With two gaps and a final singleton, the number of interior extras
# is odd. The last word needs no following interior request.
SHORT_P = {
    ("0", 1): ([-1, 2], [], []),
    ("0", 5): ([-1, 0, 1, 6], [3, 2], []),
    ("022", 5): ([0, 1, 1, 2, 3], [6, -1, 1], [(1, 1, 0)]),
    ("066", 9): ([0, 1, 2, 3, 4, -1, 7, 5, 10], [6, 5, 5],
                 [(5, 5, 0)]),
}


def last_p(word, u, numbers):
    if (word, u) in SHORT_P:
        return with_pairs(SHORT_P[word, u], numbers)
    w = (u-1)//2
    m = int(word[-1])
    assert u == 2*w+1 and w >= 4 and w+1 >= m
    start = list(range(w)), []
    if m:
        k = 1+numbers[m]
        start[0][m-1:m-1] = [m-1]*k
        start[1].extend([m-1]*k)
    high = [-5, 0, 3, 6] if w % 4 == 0 else [-7, 1, 0, 4, 8, 5]
    high = extend(high, (1, (0, 3, 6, 1)), (w-len(high))//4, high[0])
    assert len(high) == w
    append(start, high, [2, w-3])
    return start


def last_z(word, u, numbers):
    m = int(word[-1])
    extra = numbers.copy()
    if word == "056" and extra[6]:
        word = "056+"
        extra[6] -= 1
    A, H, L, cuts = CAPS[word]
    high, low = H[:], L[:]
    insert_pairs(high, low, cuts, extra)
    w = (u-A-1)//2
    assert u == A+2*w+1 and w >= 2 and w % 2 == 0
    M = A+w+1
    assert M >= m
    high.extend(range(m-1, M-1))
    high.append(M-1+w+2)
    for i in range(0, w-2, 2):
        high.extend((M-1+i, M-1+i+3))
    low.extend((M, M-1+w-2))
    return high, low


def two(C):
    n = len(C)-2
    assert C[-3:] == [0, 0, 1] and all(x > 0 for x in C[:-3])
    if (sum(C)-n) % 2 == 0 or not parity(C):
        return None
    out, (a, word, numbers, b) = prefix(C[:-3])
    assert b is None
    u = n-1-a
    c = u+2
    if residue(word) == c % 4:
        if exception(word, u-1, 3):
            assert word == "0" and u == 2
            # N in place of N-1 gives the same middle label.
            append(out, [0, -1, 3], [])
        else:
            block, d = move(word, u-1, 3, numbers)
            assert d == u-1
            append(out, *block)
    else:
        assert residue(word) == (c+1) % 4
        last = last_p if word in ("0", "022", "066") else last_z
        append(out, *last(word, u, numbers))
    assert Counter(out[0]+out[1]) == Counter(dict(enumerate(C)))
    return out

def verify(C, make=hole):
    ans = make(C)
    if not ans:
        return False
    high, low = ans
    z = columns(high, low)
    N = sum(C)
    l = len(C)//2+1
    h = l+N-1
    P = [h-j//2 if j % 2 == 0 else -l+(j+1)//2 for j in range(len(C))]
    X = [i//2 if i % 2 == 0 else N-1-i//2 for i in z]
    Y = [abs(P[j]-x) for j, x in zip(high+low, X)]
    assert sorted(X) == list(range(N))
    assert sorted(Y) == list(range(l, h+1))
    return True


def choose(counts):
    """Pick zero, one or two positions to leave empty before the final 1."""
    assert counts[-1] == 1 and min(counts) > 0
    if parity(counts):
        return counts, terminal(counts)
    if sum(counts) % 2 == len(counts) % 2:
        C = counts[:-1]+[0, 1]
        return C, hole(C)
    C = counts[:-1]+[0, 0, 1]
    return C, two(C)


def tree(groups, k=None):
    """The diameter-six corollary, including groups with no earlier leaves."""
    parts = categories(groups)
    a, c, b, d = parts
    assert len(groups) % 2
    if k is None:
        assert len(c+b) == 1
        k = (c+b)[0]
    assert groups[k].count(0) >= 2 and 1 in groups[k]
    if k in b:
        b = [k]+[i for i in b if i != k]
        small = [list(g) for g in groups]
        small[k].remove(0)
        small[k].remove(0)
        vertices = walk(small, [a, c, b, d])
        m = sum(active for i, active in vertices)
        vertices[m:m] = [(k, False), (k, False)]
    elif len(c+b) == 1:
        vertices = walk(groups, parts)
    else:
        assert k in c and not b and groups[k].count(0) >= 4
        c = [i for i in c if i != k]+[k]
        small = [list(g) for g in groups]
        small[k].remove(0)
        small[k].remove(0)
        vertices = walk(small, [a, c, b, d])
        m = sum(active for i, active in vertices)
        vertices[m:m] = [(k, False), (k, False)]
    live = [[v for v in g if v] for g in groups]
    live[k].remove(1)
    active = [i for i, used in vertices if used]
    m = len(active)
    assert [i for i, used in vertices[m-1:m+2]] == [k, k, k]
    counts = [live[i].pop() for i in active[:-1]]+[1]
    C, (H, L) = choose(counts)
    s = len(groups)+len(vertices)
    M = s+sum(C)
    order = a+c+b+d
    P = [M-i//2 if i % 2 == 0 else 1+i//2 for i in range(M+1)]
    edges = [(0, x) for x in P[:len(order)]]
    names = dict(zip(order, P))
    parents = P[len(order):s]
    actual = [[] for _ in order]
    for t, (i, used) in enumerate(vertices):
        edges.append((names[i], parents[t]))
        actual[i].append(C[t] if t < len(C) else 0)
    for g, observed in zip(groups, actual):
        assert sorted(g) == sorted(observed)
    edges += [(parents[j], P[s+z]) for j, z in zip(H+L, columns(H, L))]
    assert sorted(v for _, v in edges) == list(range(1, M+1))
    assert sorted(abs(v-u) for u, v in edges) == list(range(1, M+1))
    return edges, len(C)-m


def main():
    audit()
    total = 0
    for n in range(2, 9):
        for start in product((1, 2, 3), repeat=n-1):
            for last in (1, 3):
                total += verify([*start, 0, last])
    for name in ENDS:
        u = int(name[-1])-2
        for t in (0, 7):
            C = [1]*u+[1+2*t, 0, 1]
            for j in positions(name[:-1]):
                C[j] += 1
            for j in pair_slots(name[:-2]):
                C[j+1] += 2*t
            assert verify(C)
            total += 1
    print(f"Checked three endings and {total} last levels with one gap.")

    total = 0
    for name in PREFIXES:
        b, c = positions(name[-2:])
        if c-b == 3 and residue(name[:-2]) == c % 4:
            assert name == "014"
    for (word, u), (H, L, cuts) in SHORT_P.items():
        cuts_for_pairs(H, L, cuts, pair_slots(word), len(H))
    for word in ("0", *PREFIXES):
        for k in (0, 4):
            for u in range(int(word[-1])+1, int(word[-1])+28):
                C = [1]*u+[0, 0, 1]
                for j in positions(word):
                    C[j] += 1
                for j in pair_slots(word):
                    C[j+1] += 2*k
                if parity(C):
                    assert verify(C, two)
                    total += 1
    for n in range(2, 9):
        for start in product((1, 2, 3), repeat=n-1):
            total += verify([*start, 0, 0, 1], two)
    print(f"Checked {total} last levels with two empty positions.")
    pure = [[1], [2], [1, 2, 1], [2, 2, 4], [0], [0, 0, 0]]
    special = [[1, 0, 0], [1, 3, 0, 0, 0], [2, 1, 0, 0, 0],
               [1, 1, 2, 0, 0], [1, 2, 3, 0, 0], [1, 2, 4, 0, 0]]
    results = Counter(tree([*row, [2], g])[1] for row in product(pure, repeat=3)
                      for g in special)
    assert set(results) == {0, 1, 2}
    print("Trees checked by number of empty positions:", dict(results))


if __name__ == "__main__":
    main()
