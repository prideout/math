#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Check the t = -1 lift criterion in workbook/jones-writhe-five.md.

Braids are lists of signed generator indices. The bracket calculation
only uses planar pairings. It does not call either Burau representation.
"""

from collections import Counter
from functools import cache
from itertools import product


@cache
def join(row, i):
    """Attach E_i to the bottom. An internal circle has value zero."""
    a, b = row[i], row[i + 1]
    if a == i + 1:
        return None
    new = list(row)
    new[i], new[i + 1], new[a], new[b] = i + 1, i, b, a
    return tuple(new)


@cache
def one_circle(row):
    """Close the four strands, joining each bottom endpoint to the top."""
    i = 0
    for n in range(1, 5):
        i = row[i] ^ 4
        if i == 0:
            return n == 4


def bracket(word):
    """At x=i a crossing is (+/- i) I + E_j. Retain powers of i mod 4."""
    identity = (4, 5, 6, 7, 0, 1, 2, 3)
    states = {(identity, 0): 1}
    for letter in word:
        new = Counter()
        for (row, degree), count in states.items():
            sign = 1 if letter > 0 else -1
            new[row, (degree + sign) % 4] += count
            joined = join(row, abs(letter) - 1)
            if joined:
                new[joined, degree] += count
        states = new
    return sum(count * (1, 0, -1, 0)[k]
               for (row, k), count in states.items() if one_circle(row))


def data(word):
    """Accumulate (B, u, z) by appending a signed generator."""
    a, b, c, d = 1, 0, 0, 1
    x = y = z = 0
    for i in word:
        s = 1 if i > 0 else -1
        if abs(i) == 2:
            a, c, x = a - s * b, c - s * d, x - s * y
        else:
            b, d, y = b + s * a, d + s * c, y + s * x
            if abs(i) == 3:
                y -= s
                z += s * (1 - x)
    D = 2 - a - d
    q = -b * x**2 + (a - d) * x * y + c * y**2
    assert z % 2 == bool(x % 2 or y % 2)
    return (a, b, c, d), (x, y), z, D, q


def check(word):
    w = sum(1 if i > 0 else -1 for i in word)
    assert w % 2
    _, _, z, D, q = data(word)
    actual = bracket(word)
    assert actual == (1 if w % 4 == 3 else -1) * (D * z + q)
    return actual


def inverse(word):
    return [-i for i in reversed(word)]


def power(word, n):
    return word * n if n >= 0 else inverse(word) * (-n)


def lift(fold, x, y):
    """Construct a lift with V(-1)=1 at writhe five, given a solution."""
    S = [1, 2, 1]
    Y = [1, -3]
    X = S + Y + inverse(S)
    assert data(X)[1] == (1, 0) and data(Y)[1] == (0, 1)
    comm = X + Y + inverse(X) + inverse(Y)
    assert data(comm)[1:3] == ((0, 0), 2)
    word = fold + power(X, x) + power(Y, y)
    _, u, z, D, q = data(word)
    assert u == (x, y) and (q + 1 + D) % (2 * D) == 0
    return word + power(comm, ((-1 - q) // D - z) // 2)


def folded_word(word):
    return [1, 2] * 6 + [1 if ch == "L" else -2 for ch in word]


def jones_at_four(word):
    """Use (1) at x=2 modulo 101. A residue other than one certifies V != 1."""
    def trace(n):
        rows = [[int(i == j) for j in range(n)] for i in range(n)]
        inv = pow(4, -1, 101)
        for g in reversed(word):
            i = (abs(g) - 1) % n
            a, b, c = (4, -4, 1) if g > 0 else (1, -inv, inv)
            v = [b * x for x in rows[i]]
            for k, factor in [(i - 1, a), (i + 1, c)]:
                if 0 <= k < n:
                    v = [x + factor * y for x, y in zip(v, rows[k])]
            rows[i] = [x % 101 for x in v]
        return sum(row[i] for i, row in enumerate(rows))

    d = 2 + pow(2, -1, 101)
    f, g = d**4 - 3 * d**2 + 1, d**2 - 1
    return 2**5 * (f + g * trace(3) + trace(2)) * pow(d, -1, 101) % 101


def main():
    for n in (1, 3, 5):
        for word in product((-3, -2, -1, 1, 2, 3), repeat=n):
            check(word)
    print("Bracket agrees on all 7,998 four-braid words of lengths 1, 3, 5.")

    for word, x, y in (("LLRLRRRRRRRLRRR", 5, -3), ("LLRRRLRRRRRRRLR", 3, 3)):
        braid = lift(folded_word(word), x, y)
        assert check(braid) == 1
        v = jones_at_four(braid)
        assert v != 1
        print(f"{word}: constructed V(-1)=1 lift, V(4) = {v} mod 101.")

    B, _, _, D, _ = data(folded_word("LRRRRLLRLLRRRRRRR"))
    assert B == (317, 43, 258, 35) and D == -350
    a, b, c, d = B
    for x, y in product(range(5), repeat=2):
        q = -b * x**2 + (a - d) * x * y + c * y**2
        assert q % 5 == 2 * (x + 3 * y)**2 % 5 != 4
    print("The trace-352 example has no lift with V(-1)=1.")


if __name__ == "__main__":
    main()
