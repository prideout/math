#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Check the reduced single-power lifts in workbook/jones-lift-heights.md.

The exponent variables range over all integers. Only the number of Y
letters is bounded. Run with uv and assertions enabled.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product
from math import gcd

from check_twist_regions import residue_filter, sift
import twist_lattices as tl


MODULUS = 16


def cases(n):
    """Choose one sign pattern per (possibly twisted) cyclic orbit."""
    twist = 1 if n % 2 else -1
    for signs in product((1, -1), repeat=n):
        if twist == 1 and sum(signs) != 1:
            continue
        periodic = signs + tuple(twist*x for x in signs)
        if any(periodic[i:i+n] > signs for i in range(n)):
            continue
        if twist == -1 and any(tuple(-x for x in periodic[i:i+n]) > signs
                               for i in range(n)):
            continue
        changes = [i for i in range(n)
                   if signs[i] != signs[i-1]*(1 if i else twist)]
        if n - len(changes) <= 3:
            continue
        height = 0 if twist == 1 else -sum(signs)//2
        heights = []
        for x in signs:
            heights.append(height + (x < 0))
            height += x
        for m in ([1] if twist == 1 else [-3, -5]):
            yield signs, changes, heights, m


def parameters(heights, changes, m):
    """Impose the sum of powers and the two additional equations for P."""
    n = len(heights)
    b = [x*(x-1) for x in heights]
    order = sorted(range(n), key=b.__getitem__) if m < 0 else list(range(n))
    rows = [(1,)*n + (-m,)]
    if m < 0:
        rows.extend(tuple(b[i]**j for i in order) + (0,) for j in (1, 2))
    matrix = tl.echelon(rows)
    if matrix is None:
        return None
    units = [tuple(int(i == j) for j in order) + (0,) for i in range(n)]
    forms = tl.parametrize(matrix.values(), units)
    if any(not any(forms[i]) for i in changes):
        return None
    return forms


def multiply(p, r):
    out = Counter()
    for i, a in p.items():
        for j, b in r.items():
            out[i+j] += a*b
    return out


def pairing(distance):
    d = abs(distance)
    if not d:
        return {0: 1}
    return {j: max(1, abs(j)) - d for j in range(1-d, d)}


def divide(p, offsets):
    """Exact Laurent division by the sum of q^i over the given offsets."""
    lo, step = min(p), max(offsets)
    result = {}
    while p:
        k = max(p) - step
        assert k >= lo
        c = result[k] = p[k+step]
        for i in offsets:
            p[k+i] -= c
            if not p[k+i]:
                del p[k+i]
    return result


def equation(heights, forms, m):
    """Expand the trace, collecting by the linear part of the exponent."""
    n = len(forms)
    masks = range(1 << n)
    data = [Counter()]
    for mask in range(1, 1 << n):
        h = [x for i, x in enumerate(heights) if mask >> i & 1]
        last = h[0]+1 if m == 1 else 1-h[0]
        p = Counter({0: 1})
        for x, y in zip(h, h[1:] + [last]):
            p = multiply(p, pairing(y-x))
        data.append(p)
    # Expand each product of factors (q^p - 1) by subset inversion.
    for i in range(n):
        for mask in masks:
            if not mask >> i & 1:
                data[mask].subtract(data[mask | (1 << i)])

    groups = defaultdict(Counter)
    for mask, poly in enumerate(data):
        a = tuple(sum(x for i, x in enumerate(column) if mask >> i & 1)
                  for column in zip(*forms))
        for j, c in poly.items():
            groups[a[:-1]][a[-1]+j] += c
    terms = []
    for u, poly in groups.items():
        p = Counter({i: c for i, c in poly.items() if c})
        if not p:
            continue
        for offsets in [(0, 1), (0, 1), (0, 2)]:
            p = Counter(divide(p, offsets))
        if m == 1:
            p = divide(p, (0, 1, 2))
        terms.extend((u + (i,), c) for i, c in p.items())
    assert terms
    return terms


def check(terms, excluded, binary):
    n = len(terms[0][0]) - 1
    if binary is None:
        candidates = tl.residues(terms, MODULUS, lambda v: True)
    else:
        parities = list(product((0, 1), repeat=n))
        problem = (terms, range(n), excluded, parities)
        candidates, = sift(binary, [problem], MODULUS)

    # Project out the first moments once per distinct system.
    systems = defaultdict(list)
    moments = tl.moments(terms)
    for v in candidates:
        rows = moments(v, MODULUS)
        if rows is None:
            continue
        matrix = tl.echelon(rows)
        if matrix is None or any(tl.value(a, v) % (MODULUS*gcd(*a[:-1]))
                                 for a in matrix.values()):
            continue
        if any(not any(tl.eliminate(a, matrix)) for a in excluded):
            continue
        key = tuple(matrix[i] for i in sorted(matrix))
        systems[key].append(v)

    for rows, points in systems.items():
        matrix = tl.echelon(rows)
        if all(p[i] == 1 for i, p in matrix.items()):
            exps = tl.parametrize(rows, [a for a, c in terms])
            poly = Counter()
            for a, (_, c) in zip(exps, terms, strict=True):
                poly[a] += c
            grouped = [(a, c) for a, c in poly.items() if c]
            omit = tl.parametrize(rows, excluded)
            points = [tuple(x for i, x in enumerate(v) if i not in matrix)
                      for v in points]
        else:
            grouped, omit = terms, excluded
        assert grouped
        remaining = tl.prune(grouped, omit, points, MODULUS)
        assert not remaining, (rows, remaining[:5])
    return sum(map(len, systems.values()))


def run(n, binary, start, stop):
    total = Counter()
    for i, (signs, changes, heights, m) in enumerate(cases(n)):
        if i < start or (stop is not None and i >= stop):
            continue
        forms = parameters(heights, changes, m)
        first = 0
        if forms is not None:
            terms = equation(heights, forms, m)
            first = check(terms, [forms[i] for i in changes], binary)
        label = "".join("+" if x > 0 else "-" for x in signs)
        print(n, i, m, label, first, flush=True)
        total.update(cases=1, first=first)
    print("total", n, dict(total), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, choices=range(5, 11))
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--stop", type=int)
    parser.add_argument("--python", action="store_true")
    args = parser.parse_args()
    with residue_filter(args.python) as executable:
        for size in ([args.size] if args.size else range(5, 11)):
            run(size, executable, args.start, args.stop)
