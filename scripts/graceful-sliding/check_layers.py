# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Check layer independence for split prefixes in the sliding workbook.

Use formal polynomials over the two-element field. The first calculation
sums positions recursively, with no incidence determinants. Compare this
with binary evaluations of the matrix formula.
"""

import argparse
from collections import Counter
from functools import lru_cache
from random import Random

from check_projection import blocks, extend, joins, merge, partition


def add_slot(total, partial, slot):
    """Multiply by a monomial and add, in characteristic two."""
    for term in partial:
        new = term + slot
        if new in total:
            total.remove(new)
        else:
            total.add(new)


def layer_sums(word, m, group):
    """Only the shorter rows permit either q_i or z q_(i-1)."""
    t = len(word) - 1 - m
    width = m.bit_length()
    # A monomial has the z exponent in the lowest digit, then q_0,...,q_t.
    slots = [1 << ((i + 1) * width) for i in range(t + 1)]

    @lru_cache(None)
    def shorter(w, d):
        if not d:
            return {0}
        total = set()
        for i, (x, y) in enumerate(zip(w, w[d:])):
            if x == y or i > t + 1:
                continue
            rest = shorter(merge(w, x, y), d - 1)
            if i <= t:
                add_slot(total, rest, slots[i])
            if i > 0:
                add_slot(total, rest, slots[i - 1] + 1)
        return total

    marked, all_trees = set(), set()
    for i, (x, y) in enumerate(zip(word, word[m:])):
        if x == y:
            continue
        rest = shorter(merge(word, x, y), m - 1)
        add_slot(all_trees, rest, slots[i])
        if (min(x, y), max(x, y)) in group:
            add_slot(marked, rest, slots[i])
    shorter.cache_clear()

    def layers(total):
        result = [set() for _ in range(m)]
        for term in total:
            result[term % (1 << width)].add(term >> width)
        return result

    full = layers(all_trees)
    assert all(part == full[0] for part in full)
    return layers(marked)[::-1] + full[:1]


def check_independence(polys):
    basis = {}
    for poly in polys:
        row = poly.copy()
        while row:
            pivot = max(row)
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
        assert row, "dependent layer polynomials"


def matrix_values(word, m, group, q):
    """All m-minors of the m by (m+1) matrix [K b] over F_2."""
    ids = {s: 1 << i for i, s in enumerate(sorted(set(word)))}
    ids[max(word)] = 0
    v = [0] * (m + 1)
    b = 0
    for i, (x, y) in enumerate(zip(word, word[m:])):
        if not (q >> i) & 1:
            continue
        for j in range(m + 1):
            v[j] ^= ids[word[i + j]]
        if (min(x, y), max(x, y)) in group:
            b ^= ids[x] ^ ids[y]
    cols = [x ^ y for x, y in zip(v, v[1:])] + [b]
    # At full rank, the vector of minors is the unique nonzero relation.
    a = [(x << (m + 1)) | (1 << i) for i, x in enumerate(cols)]
    for j in range(2 * m, m, -1):
        pivot = max(a)
        if not (pivot >> j):
            return 0
        a.remove(pivot)
        a = [x ^ pivot if x >> j & 1 else x for x in a]
    return a[0]


def evaluate(polys, m, q):
    width = m.bit_length()

    def nonzero(term):
        mask = q
        while term:
            if term % (1 << width) and not mask & 1:
                return False
            term >>= width
            mask >>= 1
        return True

    return sum(
        (sum(map(nonzero, poly)) % 2) << i for i, poly in enumerate(polys)
    )


def check(n):
    rand = Random(n)
    words = {bytes(range(n))}
    counts = Counter()
    for m in reversed(range(2, n - 1)):
        words = {child for w in words for child in extend(w, m + 1)}
        if n < 2 * m + 3:
            continue
        for w in sorted(words):
            parts = sorted(partition(blocks(w, m, joins(w, m))), key=min)
            # Up to interchanging the two colors.
            for mask in range(1, 1 << (len(parts) - 1)):
                group = set().union(*(
                    g for i, g in enumerate(parts) if mask >> i & 1
                ))
                polys = layer_sums(w, m, group)
                check_independence(polys)
                for _ in range(4):
                    q = rand.randrange(1, 1 << (n - m))
                    actual = matrix_values(w, m, group, q)
                    assert evaluate(polys, m, q) == actual
                counts[m] += 1
    return counts


def binary_example():
    w = bytes([0, 0, 0, 3, 0, 0, 0, 0, 8, 0, 10, 11, 0])
    polys = layer_sums(w, 4, {(0, 3)})
    check_independence(polys)
    common = (1 << 9) + (1 << 21) + (1 << 24)
    assert polys[2] ^ polys[3] == {common + (1 << i) for i in (21, 24)}
    for q in range(1 << 9):
        value = evaluate(polys, 4, q)
        assert value == matrix_values(w, 4, {(0, 3)}, q)
        assert ((value >> 2) ^ (value >> 3)) & 1 == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=13)
    args = parser.parse_args()
    binary_example()
    print("vertices  colorings  counts by m")
    for n in range(7, args.max_vertices + 1):
        counts = check(n)
        print(n, sum(counts.values()), sorted(counts.items()), flush=True)


if __name__ == "__main__":
    main()
