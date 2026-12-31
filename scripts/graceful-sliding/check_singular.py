# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Construct sparse singular evaluations for the graceful sliding workbook.

For each split word produce m independent vectors of weighted layers while
the unweighted layers vanish. Sampling only finds candidates. All witnesses
are checked by elimination, with a second calculation of the layers using
the original incidence columns.
"""

import argparse
from collections import Counter
from random import Random

from check_projection import blocks, extend, joins, partition

P = 101


def eliminate(matrix, columns):
    """Gauss-Jordan elimination on the first 'columns' columns."""
    a = [[x % P for x in row] for row in matrix]
    pivots = []
    factor = 1
    for j in range(columns):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        if i != k:
            factor = -factor
            a[i], a[k] = a[k], a[i]
        pivots.append(j)
        factor = factor * a[k][j] % P
        inv = pow(a[k][j], -1, P)
        a[k] = [v * inv % P for v in a[k]]
        for i, row in enumerate(a):
            if i != k and row[j]:
                a[i] = [(x - row[j] * y) % P for x, y in zip(row, a[k])]
    return a, pivots, factor % P


def determinant(matrix):
    _, pivots, factor = eliminate(matrix, len(matrix))
    return factor if len(pivots) == len(matrix) else 0


def null_sample(steps, u, rng):
    # Each row of the system is one component of K(q)u = 0.
    m = len(u)
    t = len(steps[0]) - m
    rows = [
        [sum(x * y for x, y in zip(u, row[i:])) for i in range(t + 1)]
        for row in steps
    ]
    # Put q_0 last, so we can set it to 1 whenever possible.
    a, pivots, _ = eliminate([row[1:] + row[:1] for row in rows], t)
    if len(pivots) < m:
        return None
    q = [1] + [0] * t
    free = sorted(set(range(t)) - set(pivots))
    for j in rng.sample(free, min(m, len(free))):
        q[j + 1] = rng.randrange(P)
    for row, j in zip(a, pivots):
        q[j + 1] = (-row[t] - sum(row[i] * q[i + 1] for i in free)) % P
    assert sum(x != 0 for x in q) <= 2 * m + 1
    assert all(sum(x * y for x, y in zip(q, r)) % P == 0 for r in rows)
    return q


def layers(word, values, q, marked, z):
    """Sum the positions separately in each incidence column."""
    m = len(values)
    short = [q[0]] + [(b - z * a) % P for a, b in zip(q, q[1:])]
    short.append(-z * q[-1] % P)
    rows = []
    for d in range(1, m + 1):
        weights = short if d < m else q
        row = []
        for val in values:
            row.append(sum(
                weight * (val[i + d] - val[i])
                for i, weight in enumerate(weights)
                if d < m or marked is None or
                tuple(sorted((word[i], word[i + m]))) in marked
            ))
        rows.append(row)
    return determinant(rows)


def witness(word, m, marked, rng):
    assert m * m + m + 1 < P
    values = [[int(x == s) for x in word] for s in sorted(set(word))[1:]]
    steps = [[y - x for x, y in zip(v, v[1:])] for v in values]
    basis = []
    for attempt in range(1, 501):
        u = [1] + [rng.randrange(P) for _ in range(m - 2)]
        u.append(rng.randrange(1, P))
        q = null_sample(steps, u, rng)
        if q is None:
            continue
        # z=0 gives F_(m-1), and u_(m-1) is nonzero.
        value = layers(word, values, q, marked, 0)
        if not value:
            continue
        scale = value * pow(u[-1], -1, P) % P
        # m evaluations determine both polynomials of degree at most m-1.
        for z in range(m):
            assert layers(word, values, q, None, z) == 0
            expected = 0
            for x in u:
                expected = (z * expected + scale * x) % P
            assert layers(word, values, q, marked, z) == expected
        row = [scale * x % P for x in u]
        if len(eliminate(basis + [row], m)[1]) > len(basis):
            basis.append(row)
        if len(basis) == m:
            assert determinant(basis)
            return attempt
    raise AssertionError((word, m, marked, "no full basis in 500 trials"))


def check(n):
    rng = Random(n)
    counts = Counter()
    largest = 0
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
                largest = max(largest, witness(w, m, group, rng))
                counts[m] += 1
    print(n, sum(counts.values()), sum(m * v for m, v in counts.items()),
          largest, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=13)
    print("vertices  colorings  witnesses  most attempts")
    for n in range(7, parser.parse_args().max_vertices + 1):
        check(n)
