#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check the matching formula in workbook/jones-state-coefficients.md.

The two computations use different data. One reads the cyclic orders of
the state circles. The other sums over spanning subgraphs of the Tait
graph, without using its embedding or the matching formula.
"""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, prod

from jones_prefix import excludes_one, prefix, unknot_term


def circles(rotation, bands):
    """Boundary walks of the vertices with the selected bands attached.

    The darts of edge i are 2*i and 2*i+1. Return cyclic words in edge
    labels. The input graph has no isolated vertices.
    """
    successor = {}
    for row in rotation:
        successor.update(zip(row, row[1:] + row[:1]))
    todo = set(successor)
    result = []
    while todo:
        i = min(todo)
        word = []
        while i in todo:
            todo.remove(i)
            word.append(i // 2)
            i = successor[i ^ (i // 2 in bands)]
        result.append(tuple(word))
    return result


def interlacement(word):
    ends = defaultdict(list)
    for i, x in enumerate(word):
        ends[x].append(i)
    chords = [pair for pair in ends.values() if len(pair) == 2]
    return [sum(1 << j for j, (c, d) in enumerate(chords)
                if (a < c < b) != (a < d < b)) for a, b in chords]


def independence(word):
    """Independence polynomial of the loop chords evaluated at -1."""
    adj = interlacement(word)

    @cache
    def visit(mask):
        if mask == 0:
            return 1
        bit = mask & -mask
        rest = mask ^ bit
        return visit(rest) - visit(rest & ~adj[bit.bit_length() - 1])

    return visit((1 << len(adj)) - 1)


def pair_weight(left, right, common):
    """Choose the first switched joining band, then use loop chords."""
    def cut(row, e):
        i = row.index(e)
        return row[i+1:] + row[:i]

    result = 0
    for e in common:
        word = cut(left, e) + cut(right, e)
        result += independence([x for x in word if x not in common or x > e])
    return result


def match(words):
    """Number of zero factors, matching bound and even-case coefficient."""
    factors = [independence(row) for row in words]
    bad = [row for row, a in zip(words, factors) if a == 0]
    m = len(bad)
    pairs = defaultdict(dict)
    for i, left in enumerate(bad):
        for j in range(i+1, m):
            common = set(left) & set(bad[j])
            if common:
                pairs[i][j] = pair_weight(left, bad[j], common)

    if not any(any(interlacement(row)) for row in bad):
        # Every nonzero weight other than -1 must belong to a bridge.
        adj = [set() for _ in bad]
        for i in range(m):
            for j, w in pairs[i].items():
                if w:
                    adj[i].add(j)
                    adj[j].add(i)
        for i in range(m):
            for j, w in pairs[i].items():
                if w in (0, -1):
                    continue
                reached = {i}
                todo = list(adj[i] - {j})
                while todo:
                    u = todo.pop()
                    if u not in reached:
                        reached.add(u)
                        todo.extend(adj[u])
                assert j not in reached

    @cache
    def visit(mask):
        if not mask:
            return 0, 1
        bit = mask & -mask
        i = bit.bit_length() - 1
        rest = mask ^ bit
        size, _ = visit(rest)
        perfect = 0
        for j, w in pairs[i].items():
            if rest >> j & 1:
                nu, value = visit(rest ^ (1 << j))
                size = max(size, nu + 1)
                perfect += w * value
        return size, perfect

    nu, value = visit((1 << m) - 1)
    return m, m - nu, value * prod(a for a in factors if a)


def bracket(edges, bands):
    """Exact bracket with constant term at the all-A degree bound.

    Track the partition of vertices visible to later edges. At a given
    partition remember the number of switches from A and the number of
    boundary curves. Adding a band joins components or splits a curve.
    """
    n = 1 + max(max(u, v) for u, v in edges)
    last = {v: i for i, edge in enumerate(edges) for v in edge}
    states = {(tuple(range(n)), 0, n): 1}
    for i, (u, v) in enumerate(edges):
        step = {}
        out = defaultdict(int)
        for (p, switches, count), mult in states.items():
            if p not in step:
                def advance(take):
                    # Canonical labels on the still visible vertices.
                    names = {}
                    dest = []
                    for w, label in enumerate(p):
                        if last[w] <= i:
                            dest.append(-1)
                        else:
                            if take and label == p[v]:
                                label = p[u]
                            dest.append(names.setdefault(label, w))
                    return tuple(dest)

                step[p] = (advance(False), advance(True),
                           1 if p[u] == p[v] else -1)
            stay, take, delta = step[p]
            out[stay, switches + (i in bands), count] += mult
            out[take, switches + (i not in bands), count + delta] += mult
        states = out

    c, = (b for _, s, b in states if s == 0)
    poly = Counter()
    for (_, s, b), mult in states.items():
        d, rem = divmod(s + c - b, 2)
        assert not rem and d >= 0
        for j in range(b):
            poly[d+j] += mult * (-1)**(s+d+j) * comb(b-1, j)
    return {i: x for i, x in poly.items() if x}


def check(rotation, bands, depth=1):
    size = sum(map(len, rotation)) // 2
    all_edges = set(range(size))
    assert len(circles(rotation, all_edges)) == size + 2 - len(rotation)
    vertex = {x: i for i, row in enumerate(rotation) for x in row}
    edges = [(vertex[2*i], vertex[2*i+1]) for i in range(size)]
    a = circles(rotation, bands)
    b = circles(rotation, all_edges - bands)
    poly = bracket(edges, bands)
    bound = (size + len(a) + len(b) - 2) // 2
    term = unknot_term(a)
    assert (term is None) == (sum(poly.values()) % 2 == 0)
    if term is not None:
        power, expected_sign = term
        mirror = (-1)**(size+bound) * expected_sign
        assert unknot_term(b) == (bound-power, mirror)
        # V(1) = 1 and V'(1) = 0 in the writhe normalization.
        value = sum((-1)**j * x for j, x in poly.items())
        assert value == (-1)**abs(power) * expected_sign
        assert sum((-1)**j * x * (j-power) for j, x in poly.items()) == 0
    for words, index in [(a, lambda j: j), (b, lambda j: bound - j)]:
        m, lower, value = match(words)
        assert min(index(j) for j in poly) >= lower
        sign = 1 if words is a else (-1)**(size + bound)
        if m % 2 == 0:
            j = index(m // 2)
            assert poly.get(j, 0) == sign * value
        start, computed = prefix(
            words, bands if words is a else all_edges - bands, depth)
        expected = tuple(sign * poly.get(index(start+i), 0)
                         for i in range(depth+1))
        assert start == (m+1)//2
        assert expected == computed, (words, computed, expected)
    return poly


def rings(n, h, unit=False):
    """Concentric prisms, alternating which color occupies the rungs."""
    assert n >= 4 and n % 2 == 0 and h > 0
    ports = [[[] for _ in range(4)] for _ in range(4*n*h)]
    if unit:
        assert n == 6 and not (h & (h-1))
        a, b = [2, 2, 1, 2, 1, 1], [1]*n
        lengths = [1, 1, 2, 1, 1, 3]
        # The second half reflects the entire first half and swaps colors,
        # including every old gap. Each new central gap has A at zero.
        gaps = []
        while len(gaps) < 2*h-1:
            gaps += [True] + [not flag for flag in reversed(gaps)]
    else:
        a, b = [2] + [1]*(n-1), [2]*n
        lengths = [1]*n
        gaps = [True]*(2*h-1)
    bands = set()
    count = 0

    def add(u, v, direction, copies, color_a):
        nonlocal count
        for _ in range(copies):
            if color_a:
                bands.add(count)
            ports[u][direction].append(2*count)
            ports[v][direction+2].insert(0, 2*count + 1)
            count += 1

    for k in range(2*h):
        outer = 2*n*k
        inner = outer + n
        if k:
            add(outer, outer-n, 0, 3, gaps[k-1])
            add(outer+2, outer-n+2, 0, 2, not gaps[k-1])
        x, y = (b, a) if unit and k % 2 else (a, b)
        for i in range(n):
            j = (i + 1) % n
            add(outer+i, outer+j, 1, x[i], k % 2 == 1)
            add(inner+i, inner+j, 1, y[i], k % 2 == 1)
            v = inner+i
            for _ in range(lengths[i]-1):
                ports.append([[] for _ in range(4)])
                add(v, len(ports)-1, 0, 1, k % 2 == 0)
                v = len(ports)-1
            add(v, outer+i, 0, 1, k % 2 == 0)
    return [sum(row, []) for row in ports], bands, count


def wheel(n):
    rim = [[2*i, 2*n+2*i, 2*((i-1) % n)+1] for i in range(n)]
    return rim + [list(range(2*n+1, 4*n, 2))]


def cancellation():
    """A four-cycle of nonzero weights with opposite matching signs."""
    graph = [
        [30, 2, 22, 18, 0, 42], [12, 46, 4, 32, 6, 48, 20, 23],
        [3, 5, 47, 13], [14, 16, 21], [49, 7, 8, 15], [9, 44, 10, 17],
        [11, 1, 19], [34, 52, 24, 31], [36, 33, 25], [38, 26, 53, 35],
        [40, 37, 27], [43, 28, 39], [50, 29], [45, 41, 51],
    ]
    bands = set(range(6, 15)) | {25}
    words = circles(graph, bands)
    assert len(words) == 4 and unknot_term(words) == (6, 1)
    assert match(words) == (4, 2, 0)
    for i, w in enumerate([-1, -1, -1, 1]):
        u, v = words[i], words[(i+1) % 4]
        assert pair_weight(u, v, set(u) & set(v)) == w
    assert not excludes_one(words, bands, 0)
    assert excludes_one(words, bands, 1)
    poly = check(graph, bands, depth=2)
    assert sum(poly.values()) == 1
    assert min(poly) == 3 and max(poly) == 16
    print("Opposite matching signs at 27 crossings, determinant 1")


def main():
    for pattern in product([False, True], repeat=8):
        bands = {i for i, x in enumerate(pattern) if x}
        poly = check(wheel(4), bands, depth=3)
        words = circles(wheel(4), bands)
        if len(poly) == 1:
            assert not excludes_one(words, bands, 3)
    print("All 256 wheel signings agree")

    # Both matching sums vanish. One further coefficient excludes V = 1.
    for bands in [{4, 8}, set(range(10)) - {4, 8}]:
        words = circles(wheel(5), bands)
        assert match(words) == (2, 1, 0)
        assert unknot_term(words)[0] == 4
        assert not excludes_one(words, bands, 0)
        assert excludes_one(words, bands, 1)
        assert check(wheel(5), bands) == {i: -1 for i in range(2, 7)}
    cancellation()

    for n, h in [(4, 1), (6, 1), (4, 2), (8, 3), (20, 5)]:
        rotation, bands, size = rings(n, h)
        assert size == (8*n+12)*h - 5
        for chosen in [bands, set(range(size)) - bands]:
            words = circles(rotation, chosen)
            assert len(words) == (2*n+5)*h + (2*h-1 if chosen is bands else 0)
            m, lower, coeff = match(words)
            assert (m, lower) == (n*h, n*h//2)
            assert coeff == (-1)**lower * 2**h
            assert prefix(words, chosen, 0) == (lower, (coeff,))
        msg = f"{size} crossings, skip {lower} per end, |coeff|={abs(coeff)}"
        if (n, h) in [(4, 1), (6, 1), (4, 2)]:
            poly = check(rotation, bands)
            span = max(poly) - min(poly)
            assert span == (5*n+12)*h - 4
            assert abs(sum(poly.values())) % 2 == 1
            msg += f", full bracket span {span}"
        print(msg)

    for h in [1, 2, 4]:
        rotation, bands, size = rings(6, h, unit=True)
        assert size == 58*h - 5
        for chosen in [bands, set(range(size)) - bands]:
            words = circles(rotation, chosen)
            assert len(words) == 17*h - (chosen is not bands)
            lead = (-1)**h * 2**h
            assert match(words) == (6*h, 3*h, lead)
            assert prefix(words, chosen, 0) == (3*h, (lead,))
        poly = check(rotation, bands)
        span = max(poly) - min(poly)
        assert span == 40*h - 4
        assert abs(sum(poly.values())) == 1
        print(f"{size} crossings, determinant 1, full bracket span {span}")


if __name__ == "__main__":
    main()
