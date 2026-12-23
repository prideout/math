#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Certify the two-pair reduction in workbook/jones-mixed-folds.md."""

from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import factorial

from check_folded_powers import coefficients, folded_trace


def discriminant(r, numerator, denominator):
    """The discriminant at y = numerator/denominator, times denominator^4."""
    a, b = numerator, denominator
    return (a**4 - 2*r*(7 - 2*r*r)*a**3*b + 11*(4 - r*r)*a*a*b*b
            - 8*r*a*b**3 - 16*b**4)


def positive(f, n, low, high):
    """Certify f > 0 on [low, high], given degree <= n."""
    coeffs = coefficients((1+s)**n * f((low + s*high) / (1+s))
                          for s in range(n+1))
    assert min(coeffs) > 0


def cos_sum(x, n):
    return sum((-1)**j * x**(2*j) / factorial(2*j) for j in range(n+1))


def windows():
    # Each tuple gives the angle endpoints in hundredths of pi, bounds for
    # r = 2 cos(phi) in thousandths, and an upper bound for cos(N phi).
    for a, b, low, high, c in [(30, 35, 900, 1180, Q(-1, 2)),
                               (27, 38, 735, 1324, Q(-43, 50))]:
        low, high = Q(low, 1000), Q(high, 1000)
        assert low < 2*cos_sum(Q(b, 100)*Q(355, 113), 5)
        assert high > 2*cos_sum(Q(a, 100)*Q(333, 106), 6)
        assert c == Q(-1, 2) or c*c < Q(3, 4)

        def top(r):
            return 2*c*(3-r*r) + r**9 - 9*r**7 + 27*r**5 - 30*r**3 + 9*r

        positive(lambda r: -top(r), 9, low, high)
        positive(lambda r: discriminant(r, top(r), (3-r*r)*(4-r*r)),
                 36, low, high)

    # For each short frequency, cover a full interval of length pi/200
    # without a wrap of the phase modulo 2 pi.
    for n in range(3, 34, 2):
        if n not in (5, 7):
            assert any(1000 <= (6*n*j) % 2400 <= 1400 - 6*n
                       for j in range(54, 76))


def forbidden(n, e):
    """Some j*pi/e gives a scalar power and falls in a forbidden window."""
    for j in range((27*e + 99)//100, 38*e//100 + 1):
        angle = (6*n*j) % (12*e)
        if 5*e <= angle <= 7*e:
            return True
        if 30*e <= 100*j <= 35*e and 4*e <= angle <= 8*e:
            return True
    return False


def pairs(n, total):
    for a in range(1, total//2 + 1):
        c = total - a
        if not forbidden(n, a) and not forbidden(n, c):
            yield a, c


def candidates():
    for p in range(2, 416):
        n = 2*p + 9
        for (a, c), (b, d) in product(pairs(n, p), pairs(n, p+9)):
            yield a, b, c, d


@cache
def cosines(r, n):
    """2 cos(j phi) for 0 <= j <= n. Use a small cache for short words."""
    seq = [Q(2), r]
    for _ in range(2, n+1):
        seq.append(r*seq[-1] - seq[-2])
    return seq


def trace(w, r):
    a, b, c, d = w
    p, q = a+c, b+d
    assert a <= c and b <= d and q-p == 9
    C = cosines(r, 465 if p+q > 60 else 60)
    g = 3-r*r
    return ((g*C[p+q] + C[9]) / (1+g)
            - g*(C[c-a] - C[p])*(C[d-b] - C[q]) / (1+g)**2)


def test_arc(words):
    samples = [
        882, 848, 1328, 1205, 858, 727, 1043, 943, 799, 1087, 684, 1360,
        814, 974, 1295, 874, 1157, 632, 238, 149, 1014, 561, 1227, 209,
        741, 65, 659, 786, 905, 310, 394, 485, 842, 1099, 1184, 1275, 1364,
    ]
    for n in samples:
        r = Q(n, 1000)
        assert r*r < 2
        words = [w for w in words if discriminant(r, trace(w, r), 3-r*r) <= 0]
    return words


def test_lift(w, prime):
    """The lift congruence has no solution even modulo this prime."""
    a, b, c, d = 1, 0, 0, 1
    for i, j in (w[:2], w[2:]):
        b, d = b + i*a, d + i*c
        a, c = a + j*b, c + j*d
    assert (2 - a - d) % prime == 0
    assert all((-b*x*x + (a-d)*x*y + c*y*y - 1) % prime != 0
               for x, y in product(range(prime), repeat=2))


def beyond(w, end):
    """Follow the negative line from r = sqrt(2) through the first exit."""
    # The odd polynomial m(r) of degree <= N satisfies m(sqrt(2)) = 0.
    n = sum(w)
    co = coefficients(trace(w, Q(j)) for j in range(3, n+4))
    # The coefficients above are in r-3. Evaluate at sqrt(2)-3.
    a, b = 0, 0
    for c in reversed(co):
        a, b = c - 3*a + 2*b, a - 3*b
    assert a == b == 0
    assert 2 < end*end < 3
    positive(lambda r: 4*(3-r*r) - r*trace(w, r), n+1, Q(1414, 1000), end)
    assert discriminant(end, trace(w, end), 3-end*end) > 0


def main():
    windows()
    words = list(candidates())
    assert len(words) == 2695 and max(map(sum, words)) == 465
    print(f"After the angular windows: {len(words)}")
    words = test_arc(words)
    assert len(words) == 25
    print(f"After the unitary arc: {len(words)}")
    for a, b, c, d in words:
        word = "L"*a + "R"*b + "L"*c + "R"*d
        for r in (Q(4, 3), Q(5, 3)):
            assert trace((a, b, c, d), r) == folded_trace(word, r)
    for w, prime in [((1, 5, 6, 11), 13), ((1, 11, 16, 15), 23)]:
        test_lift(w, prime)
        words.remove(w)
    for w, end in [((1, 1, 2, 11), 150), ((1, 1, 6, 15), 147),
                   ((2, 1, 9, 19), 146), ((2, 2, 4, 13), 169)]:
        beyond(w, Q(end, 100))
        words.remove(w)
    assert len(words) == 19 and max(map(sum, words)) == 59
    print(f"After the lift and negative-line tests: {len(words)}")
    for w in words:
        print(*w)


if __name__ == "__main__":
    main()
