#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Check examples of Theorem 1 in Note 0009 independently of the Burau traces.

We compute the Kauffman bracket by keeping a sum of planar pairings. A
letter is a signed Artin generator index. The coefficient of a pairing
is a Laurent polynomial in x, where t = x^2. The result for a knot is a
dictionary of coefficients indexed by powers of t.
"""

from collections import Counter
from functools import cache
from itertools import product
from math import comb


@cache
def smooth(row, i):
    """Join bottom neighbors i, i+1. Record any new internal circle."""
    a, b = row[i], row[i + 1]
    if a == i + 1:
        return row, True
    new = list(row)
    new[i], new[i + 1], new[a], new[b] = i + 1, i, b, a
    return tuple(new), False


@cache
def close(row):
    """The closure adds the factor (-x - x^-1)^(circles - 1)."""
    n = len(row) // 2
    unseen = set(range(2 * n))
    circles = 0
    while unseen:
        start = i = next(iter(unseen))
        while i in unseen:
            unseen.remove(i)
            unseen.remove(row[i])
            i = (row[i] + n) % (2 * n)
        assert i == start
        circles += 1
    r = circles - 1
    return [(r - 2 * j, (-1) ** r * comb(r, j)) for j in range(r + 1)]


def jones(n, word):
    identity = tuple(range(n, 2 * n)) + tuple(range(n))
    states = {(identity, 0): 1}
    for g in word:
        # Including the writhe normalization gives -x^s I - x^(2s) E_i.
        s = 1 if g > 0 else -1
        new = Counter()
        for (row, e), c in states.items():
            new[row, e + s] -= c
            joined, loop = smooth(row, abs(g) - 1)
            if loop:
                new[joined, e + 2 * s + 1] += c
                new[joined, e + 2 * s - 1] += c
            else:
                new[joined, e + 2 * s] -= c
        states = {k: c for k, c in new.items() if c}
    result = Counter()
    for (row, e), c in states.items():
        for shift, factor in close(row):
            assert (e + shift) % 2 == 0
            result[(e + shift) // 2] += c * factor
    return {j: c for j, c in result.items() if c}


def inverse(word):
    return [-g for g in reversed(word)]


def permutation(n, word):
    order = list(range(n))
    for g in word:
        i = abs(g) - 1
        order[i], order[i + 1] = order[i + 1], order[i]
    return order


def jet(p):
    """Value and first two derivatives at -1."""
    v = d = dd = 0
    for j, c in p.items():
        term = -c if j % 2 else c
        v += term
        d -= j * term
        dd += j * (j - 1) * term
    return v, d, dd


def check_examples():
    x = [1, -3]
    y = [2] + x + [-2]
    word = (inverse(x) + inverse(y) + x + y + x + inverse(y) * 2
            + inverse(x) + y + [1, 2, 3])
    assert permutation(4, word) == [3, 0, 1, 2]

    j = jones(3, [1, 2] * 5)
    k = jones(4, word)
    assert j == {4: 1, 6: 1, 10: -1}
    # Multiply out t^-6 (t - 1)(t^2 - t + 1)(t^4 - 1)^2(t^6 - 1).
    p = {-6: 1}
    fourth = {4: 1, 0: -1}
    factors = ({1: 1, 0: -1}, {2: 1, 1: -1, 0: 1},
               fourth, fourth, {6: 1, 0: -1})
    for factor in factors:
        new = Counter()
        for e, c in p.items():
            for i, a in factor.items():
                new[e + i] += c * a
        p = new
    p[0] += 1
    assert k == {e: c for e, c in p.items() if c}
    assert jet(j) == (1, 0, -48) and jet(k) == (1, 0, 0)
    print(f"Factorizations verified. At -1, J gives {jet(j)}, K gives {jet(k)}.")


def check_torus():
    """Check both orientations of the twists and the case m = 6Nk + 1."""
    for w in range(-17, 18, 2):
        p = jones(2, [1 if w > 0 else -1] * abs(w))
        assert jet(p)[0] == (w if ((w + 1) // 2) % 2 else -w)
    for m in range(-10, 11):
        if m % 3:
            c = [1, 2] if m > 0 else [-2, -1]
            p = jones(3, c * abs(m))
            assert (jet(p)[2] == 0) == (abs(m) == 1)
    for n in range(1, 7):
        m = 6 * n + 1
        p = jones(3, [1, 2] * m)
        assert p == {m - 1: 1, m + 1: 1, 2 * m: -1}
        assert jet(p) == (1, 0, 2 * (1 - m**2))
    print("Checked the two- and three-strand torus knots.")


def check_three():
    """Try short normal forms with both signs of the central power."""
    count = 0
    for n in (2, 4, 6, 8):
        for letters in product([1, -2], repeat=n):
            if permutation(3, letters) == [0, 1, 2]:
                continue
            for k in (-1, 0, 1):
                full = [1, 2] * 3 if k > 0 else [-2, -1] * 3
                p = jones(3, full * abs(k) + list(letters))
                assert (jet(p)[2] == 0) == (n == 2 and k == 0)
                count += 1
    print(f"Checked the second derivative for {count} three-braid words.")


def check_four():
    """Test the recursion and multiplicities, including the root -1."""
    for m, depth in [(6, 2), (10, 2), (2, 3)]:
        u = [1, -3] * m
        for _ in range(depth):
            w = [2] + u + [-2]
            u = u + w + inverse(u) * 2 + inverse(w) + u
        word = u + [1, 2, 3]
        assert permutation(4, word) == [1, 2, 3, 0]
        p = Counter(jones(4, word))
        p[0] -= 1
        assert any(p.values())
        # Reduce (t d/dt)^i (V - 1) modulo t^N - 1. These remainders
        # vanish for i < r precisely when (t^N - 1)^r divides V - 1.
        n = m // 2
        r = 2 ** (depth - 1) - 1
        for i in range(r):
            residue = [0] * n
            for j, c in p.items():
                residue[j % n] += c * j**i
            assert not any(residue)
        if depth == 3:
            assert jet(p) == (0, 0, 0)
        print(f"Checked {len(word)} crossings for N={n}, r={r}.")


if __name__ == "__main__":
    check_examples()
    check_torus()
    check_three()
    check_four()
