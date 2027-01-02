#!/usr/bin/env -S uv run --no-project
"""Construct the labelings in graceful-balanced-six.md."""

from collections import Counter
from itertools import permutations

from check_levels import arrays, order
from check_slot_residues import append, check, columns, cuts_for_pairs
from check_slot_terminal import masks, terminal


def line_cuts(n):
    return [(i, i, 0) for i in range(n)]


# High and low parents, then pair insertions in increasing cut order.
ROWS = {
    "O": ("0", "", line_cuts(1)),
    "Q": ("012033", "21", line_cuts(4)),
    "S": ("0123421566", "540", line_cuts(6)+[(6, 8, 3)]),
    "T": ("003144", "2", [(0, 0, 0), (3, 3, 0), (1, 3, 1),
                         (2, 3, 1), (4, 6, 1)]),
    "T1": ("003144", "2", [(0, 0, 0), (1, 1, 0), (3, 3, 0),
                          (2, 3, 1), (4, 6, 1)]),
    "U": ("010434", "2", line_cuts(3)+[(3, 4, 1), (4, 5, 1)]),
    "V": ("01040434", "240", line_cuts(3)+[(3, 4, 1), (4, 7, 3)]),
    "J": ("012343", "4", line_cuts(5)),
    "J3": ("0121", "2", line_cuts(3)),
}


def block(name, sizes):
    a, b, cuts = ROWS[name]
    h, l = list(map(int, a)), list(map(int, b))
    counts = Counter(h+l)
    n = len(sizes)
    assert len(h)-len(l) == n
    cuts_for_pairs(h, l, cuts, set(range(n)), len(h))
    for j, u, v in reversed(cuts):
        x = sizes[j]-counts[j]
        assert x >= 0 and x % 2 == 0
        h[u:u] = [j]*(x//2)
        l[v:v] = [j]*(x//2)
    expected = Counter(dict(enumerate(sizes)))
    if name.startswith("J"):
        assert Counter(h+l) == expected
        m = sum(sizes)
        assert sorted(columns(h, l)) == list(range(m-1))+[m]
        return h, l
    return check((h, l), n, expected)


def use(ordering, chosen):
    """Put chosen groups at specified positions, filling others in order."""
    used = set(chosen.values())
    rest = iter(j for j in ordering if j not in used)
    return [chosen[i] if i in chosen else next(rest)
            for i in range(len(ordering))]


def unlike(indices, color):
    a = indices[0]
    for b in indices[1:]:
        if color(a) != color(b):
            return a, b


def many(even, odd, marked, mixed, size):
    e = len(even)
    has_s = e % 4 != 0
    blocks = ["S"]*has_s+["Q"]*((e-6*has_s)//4)
    blocks += ["O"]*(len(odd)-has_s)
    # The first two even positions have different odd-slot parities.
    if any(v in mixed for v in even):
        target = 0 if has_s else 1
        selected = next(v for v in even if v in mixed)
        even = use(even, {target: selected})
        pairs = [(even, odd)]
    elif mixed:
        pairs = [(even, odd)]
    elif diff := unlike(even, marked.__contains__):
        pairs = [(use(even, {0: a, 1: b}), odd) for a, b in permutations(diff)]
    elif diff := unlike(odd, marked.__contains__):
        pairs = [(even, use(odd, {len(odd)-2: a, len(odd)-1: b}))
                 for a, b in permutations(diff)]
    elif has_s and (diff := unlike(even, lambda v: size[v] % 4)):
        pairs = [(use(even, {0: a, 3: b}), odd) for a, b in permutations(diff)]
    else:
        pairs = [(even, odd)]
    for E, D in pairs:
        if has_s:
            yield blocks, E[:3]+D[:1]+E[3:]+D[1:]
        else:
            yield blocks, E+D


def two(even, odd, marked, mixed, size):
    if len(odd) == 1:
        for a, b in permutations(even):
            yield ["J3"], odd+[a, b]
        return
    before = ["O"]*(len(odd)-3)
    if mixed:
        a, b = sorted(even, key=lambda i: i not in mixed)
        yield before+["T"], odd[:-3]+[a]+odd[-3:]+[b]
        return
    chosen = [i for i in odd if i in marked]
    left = [i for i in odd if i not in marked]
    a, b = sorted(even, key=lambda i: i not in marked)
    if chosen:
        i, j = chosen[:2]
        k = left[0]
        rest = chosen[2:]+left[1:]
        if size[i] % 4 == size[j] % 4:
            for tail in [[i, j, k], [k, i, j]]:
                yield before+["J"], rest+tail+[a, b]
        else:
            for x, y in [(i, j), (j, i)]:
                yield before+["T"], rest+[a, x, k, y, b]
        return
    ordinary = sorted(odd, key=lambda i: size[i] % 4)
    seq = ordinary[:-3]+[a]+ordinary[-3:][::-1]+[b]
    for name in ["T", "T1", "U", "V"]:
        if name != "V" or min(size[a], size[b]) >= 4:
            yield before+[name], seq


def arrangements(groups):
    """Groups are lists of leaf counts. A marking has even total size."""
    size = list(map(len, groups))
    n = len(size)
    even = [i for i in range(n) if size[i] % 2 == 0]
    odd = [i for i in range(n) if size[i] % 2]
    assert n % 2 == sum(size) % 2 == 1
    mixed = {i for i, g in enumerate(groups) if len({x % 2 for x in g}) > 1}
    p = sum(map(sum, groups)) % 2
    marked = {i for i, g in enumerate(groups) if g[0] % 2 != p}
    if not even:
        D = sorted(odd, key=lambda i: i not in marked)
        if not mixed and p:
            D = D[-1:]+D[:-1]
        plans = [(["O"]*n, D)]
    else:
        f = two if len(even) == 2 else many
        plans = f(even, odd, marked, mixed, size)
    for names, seq in plans:
        assert sorted(seq) == list(range(n))
        out = [], []
        r = 0
        for name in names:
            s = r+len(ROWS[name][2])
            append(out, *block(name, [size[i] for i in seq[r:s]]))
            r = s
        assert r == n
        h, l = out
        switch = names[-1].startswith("J")
        yield seq, h, l, switch
        if not switch:
            yield (seq[::-1], [n-1-j for j in reversed(h)],
                   [n-1-j for j in reversed(l)], False)

def ends(lo, hi, high):
    return [hi-j//2 if (j % 2 == 0) == high else lo+j//2
            for j in range(hi-lo+1)]


def label(groups):
    n = len(groups)
    sizes = list(map(len, groups))
    m = sum(sizes)
    counts = [c for g in groups for c in g]
    N = sum(counts)
    M = n+m+N
    parent, degree, kids = arrays([[n], sizes, counts])
    targets = sorted(masks(m, sum(c % 2 == 0 for c in counts)))
    for seq, h, l, switch in arrangements(groups):
        slots = [[] for _ in groups]
        for j, z in zip(h+l, columns(h, l), strict=True):
            slots[j].append(z ^ int(switch))
        families = [(kids[i+1], slots[j]) for j, i in enumerate(seq)]
        second = order(families, m, degree, targets)
        if second is not None:
            break
    else:
        return None
    values = [0]*(M+1)
    for i, x in zip(seq, ends(1, M, True)):
        values[i+1] = x
    lo, hi = n//2+1, M-n//2-1
    for v, x in zip(second, ends(lo, hi, switch)):
        values[v] = x
    lo += m//2+1-int(switch)
    hi -= m//2+int(switch)
    leaves = ends(lo, hi, not switch)
    assert len(leaves) == N
    H, L = terminal([degree[v] for v in second])
    for j, z in zip(H+L, columns(H, L), strict=True):
        v = kids[second[j]].pop()
        values[v] = leaves[z]
    assert sorted(values) == list(range(M+1))
    assert sorted(abs(values[v]-values[parent[v]]) for v in range(1, M+1)
                  ) == list(range(1, M+1))
    return values

def main():
    from itertools import combinations_with_replacement as multisets

    # The small permanent checks are independent of the labeling examples.
    for name, (h, l, cuts) in ROWS.items():
        c = Counter(map(int, h+l))
        for t in [0, 1, 3]:
            block(name, [c[j]+2*t for j in range(len(cuts))])
    print("Verified all", len(ROWS), "rows and their insertion cuts.")
    total = 0
    for e, d in [(0, 3), (2, 3), (4, 1), (6, 1)]:
        for A in multisets(range(4), e):
            for D in multisets(range(4), d):
                groups = [[1+i%2]*(2+2*(i//2)) for i in A]
                groups += [[1+i%2]*(1+2*(i//2)) for i in D]
                assert label(groups)
                total += 1
    for e, d in [(0, 5), (2, 3), (2, 7), (4, 3), (6, 1), (10, 5), (16, 7)]:
        for i in range(e+d):
            sizes = [2+2*(j % 5) for j in range(e)]
            sizes.extend(3+2*(j % 4) for j in range(d))
            groups = [[j % 6+1]*r for j, r in enumerate(sizes)]
            groups[i][0] += 1
            assert label(groups)
            total += 1
        for add in range(4):
            for t in range(4):
                groups = [[1+t%2]*(2+2*((i+add) % 3)) for i in range(e)]
                groups += [[2+(t//2)]*(1+2*((i+add) % 4)) for i in range(d)]
                assert label(groups)
                total += 1
    print("Verified", total, "complete tree labelings.")


if __name__ == "__main__":
    main()
