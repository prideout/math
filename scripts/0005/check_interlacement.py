#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check the formulas of workbook/jones-interlacement.md on small cacti.

Build the Laurent polynomials by tracing the cap circle in the two
smoothings of each box, independently of the cactus product formula.
"""

from collections import Counter
from itertools import product
from math import comb, prod


def path(n):
    word = [0, 0]
    for j in range(1, n):
        word[-1:] = [j, j-1, j]
    return word


def cycle(n):
    return [0, n-1, 1, 0] + [x for j in range(2, n) for x in [j, j-1]]


def glue(word, v, block):
    """Identify 0 of the block with v in the existing chord word."""
    i = word.index(v)
    offset = max(word)
    insert = [offset + j if j else v for j in block[1:]]
    return word[:i] + insert + word[i+1:]


def bracket_terms(word):
    """The coefficient polynomials F_A, represented as Laurent series."""
    n = len(word) // 2
    mate = {}
    for i, x in enumerate(word):
        mate[i] = (word.index(x, i+1) if i == word.index(x)
                   else word.index(x))
    polys = []
    for mask in range(1 << n):
        unseen = set(range(2*n))
        count = 0
        while unseen:
            count += 1
            i = min(unseen)
            while i in unseen:
                unseen.remove(i)
                if mask >> word[i] & 1:
                    i = mate[i]
                i = (i + 1) % (2*n)
        g, rem = divmod(mask.bit_count() + count - 1, 2)
        assert not rem
        polys.append(Counter({j-g: (-1)**(j+g) * comb(2*g, j)
                              for j in range(2*g+1)}))

    # Subset inversion, retaining the negative coefficients.
    for i in range(n):
        for mask in range(1 << n):
            if mask >> i & 1:
                polys[mask].subtract(polys[mask ^ (1 << i)])
    return [{j: c for j, c in p.items() if c} for p in polys]


def graph(word):
    n = len(word) // 2
    adj = []
    for i in range(n):
        a, b = [j for j, x in enumerate(word) if x == i]
        adj.append({x for x, k in Counter(word[a+1:b]).items() if k == 1})

    def walk(line):
        for i in adj[line[-1]]:
            if i == line[0] and len(line) >= 3 and line[1] < line[-1]:
                yield line
            if i > line[0] and i not in line:
                yield from walk(line + [i])

    cycles = [line for i in range(n) for line in walk([i])]
    assert all(len(c) % 2 == 0 for c in cycles)
    edges = {frozenset((i, j)) for i in range(n) for j in adj[i]}
    assert len(edges) == n-1 + len(cycles)
    seen = set()
    for line in cycles:
        for i, v in enumerate(line):
            edge = frozenset((line[i-1], v))
            assert edge not in seen
            seen.add(edge)
    return adj, cycles, edges - seen


def fits(needs, extra):
    """Can the positive sites meet all cycle requirements?"""
    if not needs:
        return True
    return any(extra[i] and fits(needs[1:], extra | {i: extra[i]-1})
               for i in needs[0])


def predict(data, a):
    adj, cycles, bridges = data
    neg = {i for i, t in enumerate(a) if t < 0}
    pos = set(range(len(a))) - neg
    extra = {i: max(a[i]-2, 0) for i in pos}
    private = set()
    for i in pos:
        if a[i] == 1:
            if not any(frozenset((i, j)) in bridges for j in adj[i] & neg):
                return
            if len(adj[i] & neg) == 1:
                private.update(adj[i] & neg)

    needs = []
    deg = {i: len(adj[i] & neg) for i in neg}
    on_cycle = set()
    for line in cycles:
        sites = pos.intersection(line)
        if not sites:
            on_cycle.update(line)
            for i in line:
                deg[i] -= 2
        else:
            runs = sum(x in pos and line[j-1] in neg
                       for j, x in enumerate(line))
            due = len(line)//2 + 1 - len(sites) - runs + (len(sites) == 1)
            needs.extend([sites] * max(0, due))
    if not fits(needs, extra):
        return
    if any(-a[i] < deg[i] + (i in on_cycle) for i in neg):
        return
    u = sum(-a[i] == deg[i] for i in neg - private)
    v = sum(a[i] + len(adj[i] & neg) == 2 for i in pos)
    return len(neg) - sum(deg.values())//2 + u + v


def check(word, samples):
    polys = bracket_terms(word)
    data = graph(word)
    adj, cycles, _ = data
    n = len(adj)
    heads = []
    for mask, p in enumerate(polys):
        active = {i for i in range(n) if mask >> i & 1}
        whole = [c for c in cycles if active.issuperset(c)]
        edges = sum(len(adj[i] & active) for i in active)//2
        f = len(active) - edges + sum(len(c)//2 + 1 for c in whole)
        w = len(active) - edges + sum(map(len, whole))
        assert max(p) == f
        assert p[f] == (-1)**(f + edges)
        assert p.get(f-1, 0) == -w * p[f]
        heads.append((f, p[f], p.get(f-1, 0)))

    count = 0
    for a in samples:
        ratio = predict(data, a)
        if ratio is None:
            continue
        count += 1
        # Directly add the two highest terms of every shifted summand.
        shifts = [0]
        for x in a:
            shifts += [b+x for b in shifts]
        totals = Counter()
        for (d, lead, second), shift in zip(heads, reversed(shifts)):
            totals[d+shift] += lead
            totals[d+shift-1] += second
        high = max(totals)
        assert abs(totals[high]) == 1
        assert totals[high-1] == -ratio * totals[high], (word, a, totals)
    assert count
    return count


def bracket(polys, a):
    shifts = [0]
    for x in a:
        shifts += [k+x for k in shifts]
    out = Counter()
    for k, p in zip(reversed(shifts), polys, strict=True):
        for j, c in p.items():
            out[j+k] += c
    return {j: c for j, c in out.items() if c}


def subsets(vertices):
    for flags in product([False, True], repeat=len(vertices)):
        yield {i for i, add in zip(vertices, flags) if add}


def forest(word):
    """Compare the unique-maximum test with the full Laurent sum."""
    adj, cycles, _ = graph(word)
    assert not cycles
    polys = bracket_terms(word)
    n = len(adj)
    count = third = 0
    for a in product([-3, -2, 2], repeat=n):
        neg = {i for i, x in enumerate(a) if x < 0}
        scores = []
        for group in subsets(neg):
            edges = sum(len(adj[i] & group) for i in group)//2
            score = sum(1-a[i] for i in group) - edges
            scores.append((score, group))
        high = max(b for b, _ in scores)
        winners = [g for b, g in scores if b == high]
        if len(winners) != 1:
            continue
        count += 1
        group, = winners
        deg = [len(row & group) for row in adj]
        costs = [(-x+1-deg[i] if i in group else x-1+deg[i])
                 for i, x in enumerate(a)]
        assert min(costs) >= 1
        tight = {i for i, x in enumerate(costs) if x == 1}
        alpha = max(len(s) for s in subsets(tight)
                    if all(not (adj[i] & (s-group)) for i in s & group))
        ratio = len(group) - sum(deg[i] for i in group)//2 + alpha
        p = bracket(polys, a)
        d = max(p)
        assert d == sum(a) + high
        assert p.get(d-1, 0) == -ratio * p[d]
        assert ratio <= n
        if ratio == n:
            third += 1
            assert p[d-2] == (comb(n, 2)+1) * p[d]
    return count, third


def knot(word, a):
    """Identify joining arcs along the knot, using actual twist parities."""
    colors = list(range(len(word)))

    def join(i, j):
        x, y = colors[i], colors[j]
        colors[:] = [x if k == y else k for k in colors]

    for k, x in enumerate(a):
        u, v = [i for i, e in enumerate(word) if e == k]
        if x % 2:
            join(u-1, v-1)
            join(u, v)
        else:
            join(u-1, v)
            join(u, v-1)
    return len(set(colors)) == 1


def star(d):
    """Root zero is a leaf. Vertex one is the center."""
    word = path(2)
    for _ in range(d-1):
        word = glue(word, 1, path(2))
    return word


def attachments(word, signs, odd, blocks):
    """Use 0 for a lone vertex, 1 for a square, d >= 3 for a star."""
    assert knot(word, [odd]*len(signs))
    a = [s*(2+odd) for s in signs]
    for i, k in enumerate(blocks):
        s = signs[i]
        if k == 1:
            word = glue(word, i, cycle(4))
            a[i] = s*(3-odd)
            a.extend([-2*s, 3*s, 3*s])
        if k >= 3:
            word = glue(word, i, star(k))
            a.extend([s*(k-1), 2*s] + [3*s]*(k-2))
    assert knot(word, a)
    p = bracket(bracket_terms(word), a)
    for sign, power in [(-1, max(p)), (1, min(p))]:
        value = prod(2 if k == 1 else k-1 for s, k in zip(signs, blocks)
                     if k and s == sign)
        assert abs(p[power]) == value
    span = sum(map(abs, a)) + blocks.count(0) + 2*blocks.count(1)
    assert max(p)-min(p) == span


def ties():
    """Two separated centers, including the case with both factors zero."""
    count = 0
    arms = [star(3)]
    for i in [2, 3]:
        arms.append(glue(arms[-1], i, path(2)))
    for left, right in product(arms, repeat=2):
        n, m = len(left)//2, len(right)//2
        for same in [True, False]:
            # Keep centers four edges apart when in the same sign class.
            if n+m+same > 12:
                continue
            w = glue(left, 0, path(3 if same else 2))
            w = glue(w, n+same, right)
            a = [-2]*(n+same)+([-2] if same else [2])*m
            p = bracket(bracket_terms(w), a)
            high = 2*m*(not same) + 1
            # With the same sign the attachment leaf is also tight.
            coefficient = (-1)**(n + same*(1+m)) * (6-n-same)
            if same:
                coefficient *= 6-m-same
            step = high-1-same
            assert max(p) <= step and p.get(step, 0) == coefficient
            if not same and n == m == 6:
                assert knot(w, a)
                assert (min(p), max(p)) == (-11, 11)
            count += 1
    return count


def main():
    count = 0
    for word in [path(5), cycle(4), cycle(6), glue(cycle(4), 0, [0, 1, 0, 1])]:
        count += check(word, product([-2, -1, 1, 2, 4], repeat=len(word)//2))
    for word in [glue(cycle(4), 0, cycle(4)), glue(cycle(6), 0, cycle(4))]:
        n = len(word)//2
        count += check(word, product([2, -3], repeat=n))
        count += check(word, [(i,) + (-2,) * (n-1) for i in range(2, 9)])
    count += check(path(8), [(-2, -2, 2, 2)*2])
    count += check(path(10), [(-2, -2, -2, 1)*2 + (-2, -2)])
    count += check(path(4), [(1, -1, -1, 1)])
    print(f"First two coefficients agree in {count} qualifying cases")
    for word in [star(4), glue(glue(star(4), 0, path(2)), 2, path(2))]:
        cases, third = forest(word)
        assert third
        print(f"Checked {cases} unique maxima, including {third} third terms")
    for blocks in product([0, 1, 3, 4], repeat=2):
        attachments(path(2), [-1, 1], 0, blocks)
    # K_{2,3} has overlapping cycles, beyond the cactus case.
    attachments([0, 1, 2, 3, 4, 1, 0, 4, 3, 2], [-1, -1, 1, 1, 1],
                1, [3, 0, 1, 0, 0])
    print("Both ends and knot parities agree for 17 attachment examples")
    print(f"Cancellation coefficients agree for {ties()} pairs of centers")


if __name__ == "__main__":
    main()
