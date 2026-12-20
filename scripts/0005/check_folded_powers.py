#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Writhe five with at most two pairs of powers in the folded normal form.

See workbook/jones-writhe-five.md. All tests use exact rational arithmetic.
Interval tests use positivity of coefficients, checked by interpolation.
"""

from fractions import Fraction as Q
from functools import cache


def scaled_disc(r, m):
    """(2g)^4 D(z,u) from (2), with r = 2 sin(theta), w = 5, m = -i b/x^5."""
    d2 = 4 - r**2
    g, f = d2 - 1, d2**2 - 3 * d2 + 1
    # d*U + i*V = 2 exp(5 i theta),  d*X + i*Y = 2g z.
    U = r**4 - 3 * r**2 + 1
    V = r**5 - 5 * r**3 + 5 * r
    X = 2 - V**2 - f * U
    Y = -d2 * U * V + f * V - 2 * m
    a, b = d2 * X**2, Y**2
    return (
        (a + b) ** 2
        + 8 * g * (d2 * U * X * (a - 3 * b) - V * Y * (3 * a - b))
        + 72 * g**2 * (a + b)
        - 432 * g**4
    )


def coefficients(values):
    """Monomial coefficients from f(0), ..., f(n) by forward differences."""
    row = list(values)
    result = [Q(0)] * len(row)
    basis = [Q(1)]  # the polynomial binom(x, j)
    for j in range(len(row)):
        for i, a in enumerate(basis):
            result[i] += row[0] * a
        row = [b - a for a, b in zip(row, row[1:])]
        basis = [(a - j * b) / (j + 1)
                 for a, b in zip([Q(0)] + basis, basis + [Q(0)])]
    return result


def interval_check():
    """For 3/4 <= r <= 6/7 and m <= 1 the scaled discriminant is positive."""
    # The displayed expression has degrees at most 44 in r and 4 in m.
    # Substitute r = (3/4 + (6/7)*s)/(1+s), m = 1-h, where s,h >= 0.
    # Clear the denominator and recover the resulting polynomial exactly.
    rows = []
    for s in range(45):
        r = (Q(3, 4) + Q(6, 7) * s) / (1 + s)
        rows.append(coefficients((1 + s)**44 * scaled_disc(r, 1 - h)
                                 for h in range(5)))
    for column in zip(*rows):
        assert min(coefficients(column)) > 0
    # The endpoint at infinity is covered by the leading coefficients.
    print("All 225 coefficients positive.")


@cache
def cosines(r):
    """2 cos(j phi), where 2 cos(phi) = r."""
    c = [Q(2), r]
    for _ in range(348):
        c.append(r * c[-1] - c[-2])
    return c


def trace(k, runs, r):
    """m for F^k L^a R^b L^c R^d by the two-pair formula in the workbook."""
    a, b, c, d = runs
    p, q = a + c, b + d
    assert q - p == 6 * k - 5
    C = cosines(r)
    A = 2 / (4 - r**2)
    B = 2 - A
    return (-1)**(k + 1) * (
        (B * C[p + q] + A * C[q - p]) / 2
        - A * B * (C[c - a] - C[p]) * (C[d - b] - C[q]) / 4
    )


def runs_left(k):
    """Enumerate using phi/pi in [4/11,3/8]. Swapping a,c or b,d preserves m."""
    excess = 6 * k - 5
    for length in range(excess, 176 if k == 2 else 349, 2):
        if k == 2 and (2 * length + 10) // 11 <= 3 * length // 16:
            continue  # some 2*j/length lies in the interval
        p = (length - excess) // 2
        q = p + excess
        if k == 2 and p:
            yield 0, 0, p, q  # one pair, already impossible for k = 3
        for a in range(1, p // 2 + 1):
            for b in range(1, q // 2 + 1):
                runs = (a, b, p - a, q - b)
                if k == 3 and any((4 * n + 10) // 11 <= 3 * n // 8
                                  for n in runs):
                    continue  # some j/n lies in the interval
                yield runs


def folded_trace(word, r):
    """Trace of W(U,V) for tr U = tr V = r and tr(UV) = r^2 - 1.

    Express each prefix as a*I + b*U + c*V + d*UV. Cayley-Hamilton gives
    U^2 = r*U-I and VU = r*(U+V)-I-UV.
    """
    a, b, c, d = 1, 0, 0, 0
    for letter in word:
        if letter == "L":
            a, b, c, d = (
                -b - c - r * d,
                a + r * (b + c) + (r**2 - 1) * d,
                r * c + d,
                -c,
            )
        else:
            assert letter == "R"
            a, b, c, d = -c, -d, a + r * c, b + r * d
    return 2 * a + r * (b + c) + (r**2 - 1) * d


def check_arc(word, degree):
    """Prove strict negativity on the whole unitary arc for k = 2."""
    # m = -tr W(U,V) has degree at most len(word), so the degree
    # of the scaled discriminant is at most 4*len(word) here.
    assert len(word) >= 15 and degree >= 2 * len(word)
    co = coefficients(
        -scaled_disc(r, -folded_trace(word, r))
        for r in range(4 * len(word) + 1)
    )
    assert not any(co[1::2])
    # Substitute r^2 = 2s/(1+s) and multiply by (1+s)^degree.
    cert = coefficients(
        sum(c * (2 * s)**j * (1 + s)**(degree - j)
            for j, c in enumerate(co[::2]))
        for s in range(degree + 1)
    )
    assert min(cert) > 0
    print(f"{word}: all {degree + 1} coefficients positive.")


def compare_formulas():
    """Compare the trigonometric identity to independent Burau products."""
    from check_four_braids import discriminant

    for k in (2, 3):
        for runs in list(runs_left(k))[::113]:
            a, b, c, d = runs
            word = "L"*a + "R"*b + "L"*c + "R"*d
            for r in (Q(3, 4), Q(1), Q(6, 7), Q(13, 10)):
                u = 2 - r**2
                m = trace(k, runs, r)
                assert m == (-1)**(k+1) * folded_trace(word, r)
                assert scaled_disc(r, m) == (2*(u+1))**4 * discriminant(k, word, u)
    print("Checked the formulas against direct Burau products.")


def main():
    compare_formulas()
    interval_check()
    check_arc("LLRLRRRRRRRLRRR", 30)  # trace 184
    check_arc("LLRRRLRRRRRRRLR", 30)  # trace 184
    check_arc("LRRRRLLRLLRRRRRRR", 54)  # trace 352
    tests = [Q(3, 4), Q(6, 7), Q(2, 3), Q(1), Q(6, 5), Q(9, 10),
             Q(13, 10), Q(4, 5), Q(1, 2)]
    for k in [2, 3]:
        remaining = list(runs_left(k))
        counts = [len(remaining)]
        for r in tests:
            remaining = [v for v in remaining if scaled_disc(r, trace(k, v, r)) <= 0]
            counts.append(len(remaining))
        print(f"k = {k}: {counts}")
        assert not remaining


if __name__ == "__main__":
    main()
