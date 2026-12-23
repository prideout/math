#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Certify Jones unknot detection through eight generator powers.

Run with uv. An optional argument selects a single word, e.g. 1321232.
See workbook/jones-braid-powers.md for the proof and conventions.
"""

from collections import Counter, defaultdict
from itertools import product
from sys import argv

from twist_groups import Wirtinger, certify
from twist_lattices import (equation, loop_polynomials, maximal, parametrize,
                            solve, value, verify)


WORDS = ("132132", "1321232", "13213212", "12123232", "12321232", "12341234")


def knot(word, exps):
    """Does the braid permutation have just one cycle?"""
    n = max(word) + 1
    p = list(range(n))
    for i, a in zip(word, exps, strict=True):
        if a % 2:
            p[i-1], p[i] = p[i], p[i-1]
    x = 0
    for j in range(n):
        x = p[x]
        if x == 0:
            return j == n-1


def circles(word, mask):
    """Count loops including those formed before closing the braid."""
    n = max(word) + 1
    mate = list(range(n, 2*n)) + list(range(n))
    count = 0

    def join(i, j):
        nonlocal count
        a, b = mate[i], mate[j]
        if a == j:
            count += 1
        else:
            mate[a], mate[b] = b, a
        mate[i], mate[j] = j, i

    for j, i in enumerate(word):
        if mask >> j & 1:
            join(n+i-1, n+i)
    for i in range(n):
        join(i, i+n)
    return count


def divide(poly):
    """Exact Laurent division by q^2 - q + 1. Check the remainder."""
    low = min(poly)
    while poly:
        k = max(poly) - 2
        assert k >= low
        c = poly.pop(k+2)
        for j, t in [(k+1, -c), (k, c)]:
            poly[j] = poly.get(j, 0) - t
            if not poly[j]:
                del poly[j]
        yield k, c


def problem(word, case):
    """Eliminate the final exponent. On five strands leave w/2 free."""
    s = len(word)
    five = max(word) == 4
    loops = loop_polynomials(s, [circles(word, m) for m in range(1 << s)])
    _, h = loops
    # Represent the remaining half-twist counts as affine linear forms.
    width = s if five else s-1
    forms = [tuple(int(i == j) for j in range(width)) + (0,)
             for i in range(s-1)]
    forms.append((-1,)*(s-1) + ((2, 0) if five else (case,)))
    w = 0 if five else case
    assert (w+h) % 2 == 0
    shift = (0,)*(s-1) + ((1,) if five else ()) + ((w+h)//2,)
    terms = equation(loops, forms, shift, shift[-1] + (case if five else 0))
    if not five:
        columns = defaultdict(dict)
        for a, c in terms:
            columns[a[:-1]][a[-1]] = c
        terms = [(u + (j,), c) for u, p in columns.items() for j, c in divide(p)]
    return terms, forms


def presentation(word, rows):
    """Wirtinger presentation including circles at variable sites."""
    n = max(word) + 1
    strands = list(range(1, n+1))
    group = Wirtinger(n)
    for j, (i, row) in enumerate(zip(word, rows, strict=True)):
        strands[i-1:i+1] = group.through(j, row, *strands[i-1:i+1])
    group.relations.extend((x, -i) for i, x in enumerate(strands, 1))
    return group


def trivial(word, rows):
    # Different cuts of the same closed word can make the elimination
    # order more convenient. Accept only a successful proof.
    for i in range(len(word)):
        rotated = word[i:] + word[:i]
        if certify(lambda r: presentation(rotated, r), rows[i:] + rows[:i]):
            return True
    return False


def check(label, case):
    word = tuple(map(int, label))
    five = max(word) == 4
    terms, forms = problem(word, case)

    def allowed(v):
        return ((not five or v[-1] % 2 == case) and
                knot(word, [value(a, v) for a in forms]))

    count, systems = solve(terms, 32 if five else 16, allowed, forms)
    dims = Counter()
    checks = 0
    for matrix in maximal(systems):
        powers = parametrize(matrix, forms)
        d = len(powers[0])-1
        dims[d] += 1
        verify(matrix, terms)
        for parity in product((0, 1), repeat=d):
            rows = tuple(a[:-1] + (value(a, parity),) for a in powers)
            base = [a[-1] for a in rows]
            assert not five or sum(base) % 4 == 2*case
            assert knot(word, base)
            if not trivial(word, rows):
                raise AssertionError((word, rows))
            checks += 1
    print(label, case, count, dict(sorted(dims.items())), checks, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    for label in argv[1:] or WORDS:
        if label not in WORDS:
            raise ValueError(label)
        for case in ((0, 1) if "4" in label else (1, 3)):
            check(label, case)
