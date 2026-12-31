# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Test whether the ordinary N-th roots detect every split coloring.

The equations are the two-row minors from the workbook, reduced modulo
[N]. The homogeneous map is injective over every field by the gap. Thus
inconsistency modulo a prime proves inconsistency in characteristic zero.
A successful check never uses floating point or samples subsets of roots.
"""

import argparse
from collections import Counter

from check_projection import blocks, components, extend, joins, partition


def indicators(word, marked):
    # At N-th roots we may use ordinary exponents 0,...,N-1. Changing
    # the reference symbol adds a multiple of [N]. Sum the steps of the
    # marked color to apply its projection to each incidence column.
    symbols = sorted(set(word))[1:]
    color = components(set(word), marked)
    g, cg = [], []
    for v in symbols:
        x = [int(a == v) for a in word[1:]]
        y = []
        total = 0
        for a, b in zip(word, word[1:]):
            if color[a] == color[b]:
                total += (b == v) - (a == v)
            y.append(total)
        assert total == 0
        g.append(x)
        cg.append(y)
    return g, cg


def product(a, b):
    n = len(a)
    z = [0] * n
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                z[(i + j) % n] += x * y
    return z


def equations(word, marked):
    g, cg = indicators(word, marked)
    m = len(g)
    n = len(word) - 1
    d = m - 2
    assert d >= 0
    for j in range(m):
        for i in range(j):
            a, b = product(g[i], cg[j]), product(g[j], cg[i])
            target = product([1] * m + [0] * (n - m),
                             [x - y for x, y in zip(a, b)])
            # A cyclic vector vanishes modulo [N] iff it is constant.
            for k in range(n - 1):
                line = {}
                for t in range(d):
                    u = g[i][k - t] - g[i][-1 - t]
                    v = g[j][-1 - t] - g[j][k - t]
                    if u:
                        line[j * d + t] = u
                    if v:
                        line[i * d + t] = v
                yield line, target[k] - target[-1]


def detected(word, marked, prime=101):
    pivots = {}
    for row, rhs in equations(word, marked):
        rhs %= prime
        while row:
            j = min(row)
            c = row.pop(j)
            if j not in pivots:
                t = pow(c, -1, prime)
                pivots[j] = {k: t * x % prime for k, x in row.items()}, (
                    t * rhs % prime
                )
                break
            old, value = pivots[j]
            rhs = (rhs - c * value) % prime
            for k, x in old.items():
                y = (row.get(k, 0) - c * x) % prime
                if y:
                    row[k] = y
                else:
                    row.pop(k, None)
        else:
            if rhs:
                return True
    return False


def check(n):
    counts = Counter()
    words = {bytes(range(n))}
    for m in reversed(range(2, n - 1)):
        words = {child for w in words for child in extend(w, m + 1)}
        if n < 2 * m + 3:
            continue
        for w in sorted(words):
            parts = sorted(partition(blocks(w, m, joins(w, m))), key=min)
            for mask in range(1, 1 << (len(parts) - 1)):
                group = set().union(*(
                    g for i, g in enumerate(parts) if mask >> i & 1
                ))
                assert detected(w, group), (w, m, group)
                counts[m] += 1
    print(n, sum(counts.values()), dict(sorted(counts.items())), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=14)
    args = parser.parse_args()
    print("vertices  colorings  by first split")
    for n in range(7, args.max_vertices + 1):
        check(n)
