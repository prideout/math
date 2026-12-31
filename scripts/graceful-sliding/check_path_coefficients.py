# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check the Boolean coefficient test for graceful sliding.

First interpolate on the entire cube. For larger local splits sum a face
by grouping the bit vectors with a common row sum. Indices start at zero
in the code, so the cost of a path ending at the m-th root is m - 1.
"""

import argparse
from itertools import combinations, permutations, product
from math import isqrt, prod
from random import Random

from check_boxes import positions, tree_sign


def roots(n):
    for k in range((1000 + n - 1) // n, 10000):
        q = k * n + 1
        if all(q % i for i in range(2, isqrt(q) + 1)):
            for x in range(2, q):
                y = pow(x, k, q)
                z = tuple(pow(y, i, q) for i in range(n))
                if len(set(z)) == n:
                    return q, z
    raise ValueError(n)


def pairs(n):
    return tuple(combinations(range(n), 2))


def paths(m):
    for k in range(m - 1):
        for inside in combinations(range(1, m - 1), k):
            yield tuple(zip((0, *inside), (*inside, m - 1)))


def interpolate(n, z, f, q):
    edges = pairs(n)
    masks = [sum(1 << k for k, (i, _) in enumerate(edges) if i == d)
             for d in range(n)]
    b = [1]
    for _, j in edges:
        b += [x * z[j] % q for x in b]
    for s in range(len(b)):
        p = tuple((s & mask).bit_count() for mask in masks)
        b[s] = b[s] * f.get(p, 0) % q
    for i in range(len(edges)):
        step = 1 << i
        for start in range(step, len(b), step * 2):
            for s in range(start, start + step):
                b[s] = (b[s] - b[s - step]) % q
    return b


def face(z, f, q, missing=(), bits=()):
    # Coefficient of the full product in the unfixed variables.
    fixed = dict(zip(missing, bits, strict=True))
    rows = [[1] for _ in z]
    for d, j in pairs(len(z)):
        a = rows[d]
        if (d, j) in fixed:
            if fixed[d, j]:
                rows[d] = [0] + [x * z[j] % q for x in a]
            continue
        rows[d] = [(z[j] * x - y) % q
                   for x, y in zip([0] + a, a + [0])]
    for a in rows:
        a.extend([0] * (len(z) - len(a)))
    return sum(sign * prod(a[t] for a, t in zip(rows, p))
               for p, sign in f.items()) % q


def path_formula(z, f, q, gamma):
    w = list(z)
    for d, j in gamma:
        w[d] = z[j]
    w[gamma[-1][1]] = 1
    # Express H by a top coefficient, with the original roots reordered.
    edges = pairs(len(z))
    h = (-1) ** len(edges) * face(w, f, q)
    den = prod((1 - w[j] * pow(w[d], -1, q)) % q for d, j in edges)
    num = prod((z[j] * pow(w[d], -1, q) - 1) % q
               for d, j in edges if (d, j) not in gamma)
    return h * num * pow(den, -1, q) % q


def check_cube(n):
    f = {p: s for p in positions(n) if (s := tree_sign(p))}
    q, a = roots(n)
    edges = pairs(n)
    index = {e: k for k, e in enumerate(edges)}
    costs = [0]
    for i, j in edges:
        costs += [x + j - i for x in costs]
    leading = {sum(1 << index[e] for e in g): g for g in paths(n)}
    nonzero = set()
    count = orders = 0
    for tail in permutations(a[1:]):
        orders += 1
        z = (1, *tail)
        b = interpolate(n, z, f, q)
        for mask, cost in enumerate(costs):
            if cost > n - 1:
                continue
            actual = b[~mask]
            count += 1
            if mask in leading:
                assert actual == path_formula(z, f, q, leading[mask])
                if actual:
                    nonzero.add(mask)
            else:
                assert not actual
    assert nonzero == set(leading)
    print(f"{n=} {orders=} low-cost coefficients={count} paths={len(nonzero)}")

def check_split(m, repeats, rng):
    n = 2 * m + 2
    # The prefix above m has isolated labels 2,...,m and n-1.
    # Mark the block where length m attaches n-1, necessarily at m+1.
    end = (m + 1,) + (0,) * m + (1, 0)
    f = {}
    for start in product(*(range(n - d + 1) for d in range(1, m))):
        p = start + end
        if (s := tree_sign(p)):
            f[p] = s
    q, a = roots(n)
    orders = [list(a[1:]) for _ in range(repeats)]
    for tail in orders[1:]:
        rng.shuffle(tail)
    count = zero = 0
    successful = set()
    for tail in orders:
        z = (1, *tail)
        for g in paths(m):
            want = path_formula(z, f, q, g)
            for bits in product((0, 1), repeat=len(g)):
                assert face(z, f, q, g, bits) == want
                count += 1
            if want:
                successful.add(g)
            else:
                zero += 1
        for t in range(2, m):
            assert not face(z, f, q, ((0, t - 1),), (0,))
    assert successful == set(paths(m))
    print(f"{n=} split={m} trees={len(f)} faces={count} "
          f"zero path coefficients={zero}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cube", type=int, default=6)
    parser.add_argument("--split", type=int, default=5)
    parser.add_argument("--orders", type=int, default=32)
    args = parser.parse_args()
    for n in range(2, args.cube + 1):
        check_cube(n)
    rng = Random(19)
    for m in range(2, args.split + 1):
        check_split(m, args.orders, rng)
