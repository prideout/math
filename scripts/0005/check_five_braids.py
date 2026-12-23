#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Exact checks for workbook/jones-five-braids.md."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd


def check_inequalities():
    for d, expected in [(1, [(2, 2)]), (2, [(1, 3)])]:
        survivors = []
        for j in range(-8, 9):
            for k in range(j % 2, 5, 2):
                z = 4 + j - d
                ell = j*j + 3*k*k + 16*(j - d)
                if (j*j + 3*k*k <= 64 and z**3 >= 27*j*j and
                        ell**3 >= 1728*j**4 and 4*z*z >= 3*ell):
                    survivors.append((j, k))
        assert survivors == expected
        print(f"d = {d}, possible (j, |k|) from inequalities: {survivors}")


# A row is two tuples giving the coefficients of 1 and zeta.
indices = range(4)
zero = (0,) * 4
identity = tuple((tuple(int(i == j) for j in indices), zero) for i in indices)


def multiply(matrix, i):
    """Left multiplication by a Burau generator at zeta, zeta^2 = zeta - 1."""
    a, b = matrix[i]
    c, d = matrix[i - 1] if i else (zero, zero)
    e, f = matrix[i + 1] if i < 3 else (zero, zero)
    row = (tuple(e[j] + b[j] - d[j] for j in indices),
           tuple(f[j] + c[j] + d[j] - a[j] - b[j] for j in indices))
    return matrix[:i] + (row,) + matrix[i + 1:]


def times_zeta(pair, exponent):
    a, b = pair
    for _ in range(exponent % 6):
        a, b = -b, a+b
    return a, b


def spectrum_data(matrix, k):
    """Compute det(I-A) from the four elementary symmetric functions."""
    a = sum(matrix[i][0][i] for i in indices)
    b = sum(matrix[i][1][i] for i in indices)
    e2, f2 = 0, 0
    for i, (c, d) in enumerate(matrix):
        for j in range(i):
            e, f = matrix[j]
            e2 += c[i]*e[j] - d[i]*f[j] - c[j]*e[i] + d[j]*f[i]
            f2 += c[i]*f[j] + d[i]*(e[j]+f[j])
            f2 -= c[j]*f[i] + d[j]*(e[i]+f[i])
    # e3 = det(A) * conjugate(trace), det(A) = (-zeta)^k.
    r, s = times_zeta((1-a-b, b), 4*k)
    return (1-a+e2+r, -b+f2+s), (a, b), (e2, f2)


def check_burau():
    """Enumerate the image itself, independently of the trace inequalities."""
    order = {identity: 0}  # exponent of the determinant in base -zeta
    queue = [identity]
    exceptional = Counter()
    values = {w: set() for w in range(0, 12, 2)}
    for matrix in queue:
        k = order[matrix]
        det, trace, e2 = spectrum_data(matrix, k)
        if k == 0 and det[0] < 0:
            exceptional[det[0], *trace] += 1
        for w in values:
            if w % 3 != k:
                continue
            delta, b = times_zeta(det, -w//2)
            assert not b
            if delta % 3 == 1:
                values[w].add(delta)
                if w == 8 and delta == -8:
                    assert trace == (-2, -1) and e2 == (0, 3)
        for i in indices:
            new = multiply(matrix, i)
            exponent = (k + 1) % 3
            if new in order:
                assert order[new] == exponent
            else:
                order[new] = exponent
                queue.append(new)

    assert len(order) == 155520 and list(order.values()).count(0) == 51840
    assert not any(det == -1 for det, _, _ in exceptional)
    cases = {k: count for k, count in exceptional.items() if k[0] == -2}
    assert cases == {(-2, 2, -3): 40, (-2, -1, 3): 40}
    assert values == {0: {-2, 1, 4, 16}, 2: {1, 4}, 4: {-8, -2, 1, 4},
                      6: {-8, -5, -2}, 8: {-8, -2, 1, 4},
                      10: {1, 4}}, values
    print(f"Checked all {len(order)} Burau matrices at the sixth root.")
    print("Alexander values before the Jones derivative test:", values)


def paths():
    for steps in product((1, -1), repeat=5):
        path = [1]
        for step in steps:
            path.append(path[-1] + step)
        if min(path) > 0:
            yield tuple(path)


def jones(word, x):
    """Formula (4) in a rescaled path basis, using rational arithmetic."""
    quantum = [0, 1]
    for _ in range(5):
        quantum.append((x + 1/x)*quantum[-1] - quantum[-2])

    basis = list(paths())
    assert Counter(p[-1] for p in basis) == {6: 1, 4: 4, 2: 5}
    traces = Counter()
    for start in basis:
        column = {start: 1}
        for letter in reversed(word):
            i = abs(letter)
            y = x if letter > 0 else 1/x
            new = Counter(column)
            for p, value in column.items():
                h = p[i - 1]
                if p[i + 1] == h:
                    for a in (h - 1, h + 1):
                        if a > 0:
                            target = p[:i] + (a,) + p[i + 1:]
                            factor = quantum[p[i]] / quantum[h]
                            new[target] -= y * value * factor
            column = new
        traces[start[-1]] += column[start]
    w = sum(1 if i > 0 else -1 for i in word)
    return x**w * sum(quantum[j]*c for j, c in traces.items()) / quantum[2]


def check_torus_knots():
    """Compare positive and mirrored torus knots, including stabilizations."""
    count = 0
    for p in range(2, 6):
        for r in range(1, 12):
            if gcd(p, r) != 1:
                continue
            braid = tuple(range(1, p)) * r
            for signs in product((1, -1), repeat=5-p):
                word = braid + tuple(i*s for i, s in enumerate(signs, start=p))
                for x in (Q(2), Q(2, 3)):
                    t = x*x
                    v = t**((p-1)*(r-1)//2) * (
                        1 - t**(p+1) - t**(r+1) + t**(p+r)
                    ) / (1 - t*t)
                    assert jones(word, x) == jones(tuple(-i for i in word), 1/x)
                    assert jones(word, x) == v
                    count += 1
            if p == 5:
                # At zeta, eigenangles in turns of the torus braid are
                # r*(1/6 + i/5) mod 1. Compare (2) with the torus sum of
                # Gambaudo-Ghys, Proposition 5.1, away from Alexander zeros.
                turns = [Q(1, 6) + Q(i, 5) for i in range(1, 5)]
                angles = [(r*y) % 1 for y in turns]
                if 0 not in angles:
                    signature = sum(1 if (y + Q(j, r)) % 2 < 1 else -1
                                    for y in turns for j in range(1, r))
                    assert sum(angles) == 2 + Q(4*r, 6) + Q(signature, 2)
    print(f"Checked {count} torus knot cases and their mirrors.")


if __name__ == "__main__":
    check_inequalities()
    check_burau()
    check_torus_knots()
