#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Classify the writhe-five folds with three alternating pairs of powers.

Run with uv. The small C++ helper accelerates the integer searches. The
Python checks both their inputs and the final list without floating point.
See "Three pairs of powers" in workbook/jones-writhe-five.md.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from check_folded_powers import coefficients, folded_trace, scaled_disc
from check_lifts import data

# If a <= 1000*r <= b, then lo <= 100*m <= hi. An endpoint +/-200
# just records unitarity. The other endpoints will be strict.
BOUNDS = [
    (750, 875, 100, 200),
    (1230, 1415, -200, 60),
    (755, 850, 102, 200),
    (1275, 1370, -200, 42),
    (1150, 1260, -185, 200),
    (730, 900, 92, 200),
    (500, 1000, -15, 200),
]
S = 1 << 26
D = 8 * 3 * (1 << 11)


def check_bounds():
    """Prove positivity of the discriminant in every forbidden region."""
    for a, b, lo, hi in BOUNDS:
        for value, direction in ((lo, -1), (hi, 1)):
            if abs(value) == 200:
                continue
            rows = []
            for s in range(45):
                r = Q(a + b * s, 1000 * (1 + s))
                rows.append(coefficients(
                    (1 + s)**44 * scaled_disc(r, Q(value, 100) + direction * h)
                    for h in range(5)
                ))
            for column in zip(*rows):
                assert min(coefficients(column)) > 0


def sine(j):
    """S*sin(pi*j/D), with absolute error below 1 (see workbook)."""
    if j > D:
        return -sine(j - D)
    if j > D // 2:
        return sine(D - j)
    scale = 10**15
    t = 3141592653589793 * j // D
    term = total = t
    for n in range(2, 20, 2):
        term = term * t * t // (scale**2 * n * (n + 1))
        total += (-1)**(n // 2) * term
    return (S * total + scale // 2) // scale


def axis(j):
    """Rotation axis of V for phi = pi*j/D."""
    x = S - S**3 // (2 * sine(j)**2)
    return x, isqrt(S**2 - x**2)


def grid(modulus, shortened=False):
    """Constraints at new dyadic angles, or an interior grid for two pairs."""
    samples = []
    for i in range(modulus // 4, modulus // 2 + 1):
        if not shortened and modulus > 8 and i % 2 == 0:
            continue
        j = i * (D // modulus)
        r = 2 * sine(D // 2 - j)  # r*S within 2
        # Allow r to move by .0066 for shortened words. Require a .06
        # violation at the center and reserve .0001 for numerical error.
        radius = 20000 + (66 * S if shortened else 0)
        margin = 1 + (600 if shortened else 0)
        low, high = -200, 200
        for a, b, lo, hi in BOUNDS:
            if (10 * S * a <= 10000 * r - radius
                    and 10000 * r + radius <= 10 * S * b):
                low, high = max(low, lo), min(high, hi)
        if (low, high) != (-200, 200):
            samples.append((j, *axis(j), S * (100 * low - margin) // 10000,
                            S * (100 * high + margin) // 10000 + 1))
    # Try angles near the middle of the arc first.
    samples.sort(key=lambda t: abs(8 * t[0] - 3 * D))
    yield len(samples)
    for row in samples:
        yield from row


def inputs():
    yield S
    yield D
    yield from map(sine, range(2 * D))
    yield from axis(D // 4)
    yield from axis(3 * D // 8)
    yield from grid(1024, shortened=True)
    for power in range(3, 14):
        yield from grid(1 << power)


def canonical(w):
    """Cyclic shifts by pairs and reversal, starting again with L."""
    return min(tuple(w[(i + s * j) % 6] for j in range(6))
               for i in (0, 2, 4) for s in (-1, 1))


def search():
    cases = {2: set(), 3: set()}
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "three_pairs"
        source = Path(__file__).with_name("three_pairs.cpp")
        run(["clang++", "-std=c++20", "-O3", source, "-o", exe], check=True)
        result = run([exe], input=" ".join(map(str, inputs())), text=True,
                     stdout=PIPE, check=True)
    for line in result.stdout.splitlines():
        k, *w = map(int, line.split())
        assert len(w) == 6 and min(w) > 0
        assert sum(w[1::2]) - sum(w[::2]) == 6 * k - 5
        cases[k].add(canonical(w))
    return cases


def positive(c, depth=0):
    """Certify sum c_j*s^j > 0 on [0,infinity], including the leading term.

    Here s parametrizes a finite interval by s/(1+s). For its two halves
    replace s by u/(2+u) and 1+2u, respectively, and clear denominators.
    """
    if min(c) > 0:
        return depth
    assert depth < 8 and c[0] > 0 and c[-1] > 0
    n = len(c) - 1
    left = [sum(c[i] * comb(n - i, j - i) for i in range(j + 1)) << (n - j)
            for j in range(n + 1)]
    right = [sum(c[i] * comb(i, j) for i in range(j, n + 1)) << j
             for j in range(n + 1)]
    return max(positive(left, depth + 1), positive(right, depth + 1))


def on_arc(k, w):
    """Reject at a rational r or return the certified polynomial in r^2."""
    word = "".join(ch * n for ch, n in zip("LRLRLR", w))

    def poly(r):
        return -scaled_disc(r, (-1)**(k + 1) * folded_trace(word, r))

    for b in range(1, 17):
        for a in range(1, isqrt(2 * b**2) + 1):
            r = Q(a, b)
            if r.denominator == b and poly(r) < 0:
                return None

    # Degree <= 4N for N >= 11. Substitute r^2 = 2s/(1+s).
    n = 2 * len(word)
    assert n >= 22
    c = coefficients(poly(r) for r in range(2 * n + 1))
    assert not any(c[1::2]) and all(x.denominator == 1 for x in c)
    c = [int(x) << j for j, x in enumerate(c[::2])]
    cert = [sum(c[i] * comb(n - i, j - i) for i in range(j + 1))
            for j in range(n + 1)]
    assert positive(cert) <= 6
    return c


def lift(w):
    """Return a small solution of (5), or prove impossibility modulo a prime."""
    word = [1, 2] * 6 + [s for n, s in zip(w, (1, -2) * 3) for _ in range(n)]
    (a, b, c, d), _, _, det, _ = data(word)

    def works(x, y, modulus):
        q = -b * x**2 + (a - d) * x * y + c * y**2
        return (q + 1 + det) % modulus == 0

    for p in (5, 7, 19):
        if det % p == 0 and not any(works(x, y, p)
                                    for x, y in product(range(p), repeat=2)):
            return None
    for n in range(65):
        for x in range(n + 1):
            for y in (n - x, x - n):
                if works(x, y, 2 * det):
                    return a + d, (x, y)
    raise AssertionError(f"No certificate for {w}")


def wrong_sign(w, cert):
    """Follow the eigenline through t = i. See 'Beyond the unitary arc'."""
    # cert holds the coefficients of -(2g)^4 D in the variable r^2/2.
    if sum(c * Q(10, 9)**i for i, c in enumerate(cert)) >= 0:
        return False
    word = "".join(ch * n for ch, n in zip("LRLRLR", w))
    m = coefficients(-folded_trace(word, r) for r in range(len(word) + 1))
    assert not any(m[::2])

    def h(u):
        return sum(c * u**i for i, c in enumerate(m[1::2]))

    if h(2) != 0:
        return False

    def endpoint(d):
        g = d**2 - 1
        f = g**2 - g - 1
        c = [1, d - 1]
        for _ in range(8):
            c.append(d * c[-1] - c[-2])
        return g*c[3] - d*c[9] + f*c[4] - (2 - d)*h(4 - d**2)

    n = max(10, len(word))
    test = coefficients(
        -(1 + s)**n * endpoint((Q(4, 3) + Q(17, 12)*s) / (1 + s))
        for s in range(n + 1)
    )
    return min(test) > 0


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable the certificate checks.")
    check_bounds()
    cases = search()
    for k, group in cases.items():
        passed = {w: c for w in group if (c := on_arc(k, w)) is not None}
        print(f"k = {k}: {len(group)} classes, {len(passed)} pass the arc.")
        assert len(passed) == {2: 24, 3: 10}[k]
        if k == 3:
            assert max(map(max, passed)) == 14  # a signature jump requires >=21
            continue
        remaining = []
        for w in passed:
            result = lift(w)
            if result is not None:
                tr, u = result
                remaining.append((tr, w, u))
        assert len(remaining) == 9
        excluded = []
        for tr, w, u in sorted(remaining):
            if wrong_sign(w, passed[w]):
                excluded.append(tr)
                print(f"trace {tr:4}: {w}, u = {u} (wrong eigenline sign)")
            else:
                print(f"trace {tr:4}: {w}, u = {u}")
        assert excluded == [2308]


if __name__ == "__main__":
    main()
