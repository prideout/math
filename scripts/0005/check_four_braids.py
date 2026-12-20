#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Exact checks for the folded three-braid in workbook/jones-writhe-five.md.

L = sigma_1, R = sigma_2^(-1), F = (sigma_1 sigma_2)^3.
A candidate has the form F^k W with W a positive word in L and R.
At t = -1 the two matrices are the positive elementary shears.
"""

from fractions import Fraction as Q


def candidates(k, limit):
    """Enumerate mixed cyclic words of writhe 5 - 6k and trace <= limit."""
    excess = 6 * k - 5  # number of R's minus number of L's
    p = 1
    while 2 + p * (p + excess) <= limit:
        yield from extend("L", p - 1, p + excess, 1, 1, 0, 1, limit)
        p += 1


def extend(word, left, right, a, b, c, d, limit):
    """Appending L or R can only increase a+d for the matrix [[a,b],[c,d]]."""
    if a + d > limit:
        return
    if left == right == 0:
        if all(word <= word[i:] + word[:i] for i in range(1, len(word))):
            yield word, a + d
        return
    if left:
        yield from extend(word + "L", left - 1, right, a, a + b, c, c + d, limit)
    if right:
        yield from extend(word + "R", left, right - 1, a + b, b, c + d, d, limit)


def discriminant(k, word, u):
    """Test the Jones equation at t + 1/t = u using pairs a + b*t over Q."""
    assert 0 < u < 2
    assert 6 * k + word.count("L") - word.count("R") == 5

    def add(x, y):
        return x[0] + y[0], x[1] + y[1]

    def mul(x, y):
        a, b = x
        c, d = y
        return a * c - b * d, a * d + b * c + u * b * d

    def power(n):
        x = (1, 0)
        for _ in range(abs(n)):
            x = mul(x, (0, 1) if n > 0 else (u, -1))
        return x

    # Right multiplication by the reduced Burau matrices of L and R.
    one, zero = (1, 0), (0, 0)
    a, b, c, d = one, zero, zero, one
    for letter in word:
        if letter == "L":
            a, b = mul(a, (0, -1)), add(a, b)
            c, d = mul(c, (0, -1)), add(c, d)
        else:
            assert letter == "R"
            a, b = add(a, b), mul(b, (-u, 1))
            c, d = add(c, d), mul(d, (-u, 1))

    # F acts by t^3. Solve for the unscaled trace z of the 3x3 matrix.
    tr = mul(add(a, d), power(3 * k))
    f, g = u * u + u - 1, u + 1
    x, y = add(power(-2), power(-3))
    z = ((x - f - tr[0]) / g, (y - tr[1]) / g)
    norm = z[0] ** 2 + u * z[0] * z[1] + z[1] ** 2
    r, s = mul(power(-5), mul(z, mul(z, z)))
    return norm**2 + 4 * (2 * r + u * s) + 18 * norm - 27


def kls_trace(a, b, c, d):
    """Trace at -1 for the word sigma_1^a sigma_2^b sigma_1^c sigma_2^d."""
    return 2 - (a + c) * (b + d) + a * b * c * d


def main():
    words = [
        (-5, 2, 6, 2), (-2, -1, 1, 7), (-2, -1, 3, 5),
        (-2, 2, 3, 2), (-1, 1, 2, 3), (-2, 2, 1, 4),
    ]
    traces = [kls_trace(*word) for word in words]
    assert traces == [-122, 22, 28, -26, -8, -8]
    print("Traces for the six words of Korzun, Lanina and Sleptsov:", *traces)

    expected = {
        2: [("LLRLRRRRRRRLRRR", 184), ("LLRRRLRRRRRRRLR", 184)],
        3: [],
    }
    for k in [2, 3]:
        cases = list(candidates(k, 184))
        if k == 3:
            cases.append(("R" * 13, 2))  # sole remaining single-generator case
        counts = [len(cases)]
        for u in (Q(4, 3), Q(1, 2), Q(12, 7)):
            cases = [(w, n) for w, n in cases if discriminant(k, w, u) <= 0]
            counts.append(len(cases))
        assert cases == expected[k]
        print(f"k = {k}: {counts}, survivors = {cases}")


if __name__ == "__main__":
    main()
