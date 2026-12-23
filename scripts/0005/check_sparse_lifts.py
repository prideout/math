#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check unbounded heights with at most four nonzero powers.

See workbook/jones-lift-heights.md. All arithmetic is exact. The variables
include the heights as well as the powers of the conjugates of U.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product

from check_twist_regions import residue_filter, sift, solution_spaces
import twist_lattices as tl


def add(a, b):
    return tuple(x+y for x, y in zip(a, b, strict=True))


def neg(a):
    return tuple(-x for x in a)


def sub(a, b):
    return add(a, neg(b))


def multiply(poly, terms):
    result = Counter()
    for a, c in poly.items():
        for b, k in terms:
            result[add(a, b)] += c*k
    return {a: c for a, c in result.items() if c}


def divide(poly):
    """Cancel all common factors 1-q before the residue test."""
    columns = defaultdict(dict)
    for a, c in poly.items():
        if c:
            columns[a[:-1]][a[-1]] = c
    assert columns
    while all(sum(p.values()) == 0 for p in columns.values()):
        for u, p in columns.items():
            c, quotient = 0, {}
            for j in range(min(p), max(p)+1):
                c += p.get(j, 0)
                if c:
                    quotient[j] = c
            columns[u] = quotient
    return [(u+(j,), c) for u, p in columns.items() for j, c in p.items()]


def equation(heights, powers, m):
    """Multiply (1) by (2-q-1/q)^length before expanding."""
    length = len(heights)
    zero = (0,)*len(heights[0])
    one = zero[:-1] + (1,)
    denominator = [(zero, 2), (one, -1), (neg(one), -1)]
    poly = Counter()
    for mask in range(1, 1 << length):
        subset = [i for i in range(length) if mask >> i & 1]
        h = [heights[i] for i in subset]
        h.append(add(one, h[0]) if m == 1 else sub(one, h[0]))
        term = {zero: 1}
        for x, y in zip(h, h[1:]):
            term = multiply(term, [(sub(y, x), 1), (sub(x, y), 1),
                                   (one, -1), (neg(one), -1)])
        for i in subset:
            term = multiply(term, [(powers[i], 1), (zero, -1)])
        for _ in range(length-len(subset)):
            term = multiply(term, denominator)
        poly.update(term)
    return divide(poly)


def problem(length, m, gap):
    # Free variables are the first length-1 powers, then heights except
    # the second, and also except the first when we may translate.
    n = 2*length - 3 + (m < 0)
    units = [tuple(int(i == j) for j in range(n+1)) for i in range(n+1)]
    one = units[-1]
    powers = units[:length-1] + [(-1,)*(length-1) + (0,)*(n-length+1) + (m,)]
    h = units[length-1:-1]
    if m == 1:
        h.insert(0, (0,)*(n+1))
    h.insert(1, add(h[0], (0,)*n + (gap,)))

    def last(x):
        return add(one, x) if m == 1 else sub(one, x)

    gaps = [sub(y, x) for x, y in zip(h, h[1:] + [last(h[0])])]
    excluded = powers + gaps
    if abs(gap) == 1:
        # Swap the first two and check for mergers at either end.
        excluded.extend([sub(h[2], h[0]), sub(last(h[1]), h[-1])])
    else:
        for g in gaps:
            excluded.extend([sub(g, one), add(g, one)])
    assert all(map(any, excluded))
    return (equation(h, powers, m), range(n), excluded,
            list(product((0, 1), repeat=n)))


def check(length, m, binary):
    # For the reflection we can reverse the sign of every gap.
    gaps = [1, 2, 3] if m < 0 else [1, -1, 2, -2, 3, -3]
    for gap in gaps:
        p = problem(length, m, gap)
        result, = sift(binary, [p], 16, branch=True)
        spaces = solution_spaces(p, result, 16)
        assert not spaces, (length, m, gap, spaces[:1])
        print(length, m, gap, len(p[0]), len(spaces), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--python", action="store_true")
    args = parser.parse_args()
    with residue_filter(args.python) as binary:
        for length in (3, 4):
            for m in (1, -3, -5):
                check(length, m, binary)
