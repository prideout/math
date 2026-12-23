#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""Check the growth rates in workbook/prime-knot-counts.md. Takes less than a minute.

A tangle is described by how it joins its four ends: "h" (left to right, twice), "v" (top to bottom,
twice) or "x" (opposite ends). templates.txt comes from templates.cpp. The row "E L c_0 ... c_E"
says that sum_k c_k/L a^(E-k) b^k is the weighted number of ways to fill the E slots of a polyhedral
diagram with tangles h, v (weight a) and x (weight b) so that one closed curve results, summed over
all diagrams with weight 1/|Aut|.
"""

from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import log
from pathlib import Path

import numpy as np

# Rooted 3-connected planar maps by edges (OEIS A000287), from 6 edges on.
ROOTED = dict(
    enumerate(
        [
            1,
            0,
            4,
            6,
            24,
            66,
            214,
            676,
            2209,
            7296,
            24460,
            82926,
            284068,
            981882,
            3421318,
            12007554,
            42416488,
            150718770,
            538421590,
            1932856590,
        ],
        start=6,
    )
)
# Alternating tangles up to flypes, closed curves allowed (OEIS A047051).
TANGLES = [1, 2, 4, 10, 29, 98, 372, 1538, 6755, 30996, 146982, 715120]
# Twice the number of h-tangles, by brute force (check_alternating.py).
H_TANGLES = [0, 2, 2, 6, 18, 42, 202]

QH, QX = {}, {}  # slots n -> coefficients of a^(n-k) b^k, for results of type h (same for v) and x
for line in Path(__file__).with_name("templates.txt").read_text().splitlines():
    e, l, *c = map(int, line.split())
    db = [4 * (k + 1) * Fraction(c[k + 1], l) for k in range(e)]
    da = [4 * (e - k) * Fraction(c[k], l) for k in range(e)]
    QH[e - 1], QX[e - 1] = db, [p - q for p, q in zip(da, db)]
    assert all(q.denominator == 1 and q >= 0 for q in QH[e - 1] + QX[e - 1])
    QH[e - 1], QX[e - 1] = [int(q) for q in QH[e - 1]], [int(q) for q in QX[e - 1]]
SLOTS = max(QH)


def tail(n):
    """Sum over m > n of (number of m-slot templates) / 4^m. The full sum is 1/540."""
    return Fraction(1, 540) - sum(Fraction(ROOTED[m + 1], 4**m) for m in range(5, n + 1))


# --- Sums of tangles: triples (h, x, v). Two v-tangles in a row close up a curve. ---


def mul(p, q, loops=0):
    return (
        p[0] * q[0] + p[1] * q[1],
        p[0] * q[1] + p[1] * q[0],
        p[2] * (q[0] + q[1]) + (p[0] + p[1]) * q[2] + loops * p[2] * q[2],
    )


def add(*ps):
    return tuple(sum(t) for t in zip(*ps))


def geometric(p, loops=0):
    s, d = p[0] + p[1], p[0] - p[1]
    if max(np.real(s), np.real(s + loops * p[2])) >= 1:
        return None
    return (
        (1 / (1 - s) + 1 / (1 - d)) / 2,
        (1 / (1 - s) - 1 / (1 - d)) / 2,
        p[2] / (1 - s) / (1 - s - loops * p[2]),
    )


def polyhedral(a, b, n):
    qh = qx = 0
    for m in range(5, n + 1):
        if m in QH:
            pa, pb = [a**0], [b**0]
            for _ in range(m):
                pa.append(pa[-1] * a)
                pb.append(pb[-1] * b)
            qh += sum(c * pa[m - k] * pb[k] for k, c in enumerate(QH[m]) if c)
            qx += sum(c * pa[m - k] * pb[k] for k, c in enumerate(QX[m]) if c)
    return qh, qx


def system(y, z, n, signs, extra=0, loops=0):
    """One step of the recursion. y = horizontal sums without crossings (h, x, v), those with positive
    crossings (h, x, v), and polyhedral tangles (h, x). signs = 1 for alternating tangles, 2 for all.
    Templates with more than n slots add `extra`: a bound for their number, whatever they join."""
    h0, hp, qh, qx = tuple(y[:3]), tuple(y[3:6]), y[6], y[7]
    a = h0[0] + h0[2] + signs * (hp[0] + hp[2]) + qh
    b = signs * z + 2 * (h0[1] + signs * hp[1]) + qx
    if loops:  # only the totals matter here, so spread them evenly
        nh = nx = extra / 3
    else:
        nh, nx = polyhedral(a, b, n)
        nh, nx = nh + extra / 2, nx + extra
    neutral = add(h0[::-1], (qh, qx, qh))  # vertical sums without crossings, polyhedral tangles
    charged = hp[::-1]  # vertical sums with crossings of one sign
    plus = add(neutral, charged)
    s = geometric(plus, loops)
    if s is None:
        return None
    # Without crossings: positive summands come before negative ones.
    words, single = s, plus
    if signs == 2:
        words = mul(s, add((1, 0, 0), mul(charged, s, loops)), loops)
        single = add(plus, charged)
    # With crossings, collected at the right end: no negative summands.
    twist = mul(s, (z * z / (1 - z * z), z / (1 - z * z), 0 * z), loops)
    return [
        words[0] - 1 - single[0],
        words[1] - single[1],
        words[2] - single[2],
        twist[0],
        twist[1] - z,
        twist[2],
        nh,
        nx,
    ], 2 * a + b


def fixed_point(z, n, signs, extra=0.0, loops=0, cap=None):
    """The least fixed point in floating point, or None. cap bounds the total 2a + b."""
    y = np.zeros(8)
    f = lambda y: system(list(y), z, n, signs, extra, loops)
    for step in range(3000):
        r = f(y)
        if r is None or max(r[0]) > 50 or (cap and r[1] > cap):
            return None
        new = np.array(r[0])
        if np.max(np.abs(new - y)) < 1e-14:
            return new
        y = new
        if step % 25 == 24:  # Newton step from below
            g0 = f(y)
            if g0 is None:
                return None
            jac = np.zeros((8, 8))
            for i in range(8):
                e = y.copy()
                e[i] += 1e-7
                g = f(e)
                if g is None:
                    break
                jac[:, i] = (np.array(g[0]) - np.array(g0[0])) / 1e-7
            else:
                if max(abs(np.linalg.eigvals(jac))) < 1:
                    d = np.linalg.solve(np.eye(8) - jac, np.array(g0[0]) - y)
                    if min(d) > -1e-12 and f(y + d) is not None:
                        y = y + np.maximum(d, 0)
    return y


def threshold(n, signs, extra=0.0, loops=0, cap=None):
    lo, hi = (0.08, 0.3)
    for _ in range(36):
        mid = (lo + hi) / 2
        if fixed_point(mid, n, signs, extra, loops, cap) is None:
            hi = mid
        else:
            lo = mid
    return lo


# --- Certificates ---


def certify_upper(rate, signs, loops):
    """Exact proof that the counting series converges at 1/rate: a point y with system(y) <= y and
    total at most 1/4."""
    n = 4 if loops else SLOTS
    z, extra = 1 / Fraction(rate), tail(n)
    top = threshold(n, signs, float(extra), loops, 0.25)
    assert top > z
    # A fixed point for a slightly larger z leaves room for rounding.
    y = fixed_point((float(z) + top) / 2, n, signs, float(extra), loops, 0.25)
    y = [Fraction(round(t * 10**15) + 100, 10**15) for t in y]
    new, total = system(y, z, n, signs, extra, loops)
    assert all(p <= q for p, q in zip(new, y)) and total <= Fraction(1, 4)
    a = y[0] + y[2] + signs * (y[3] + y[5]) + y[6]
    return float(2 * a)


def certify_lower(rate, n):
    """Numerical proof that the alternating system has no fixed point at z = 1/rate. In s = log y the
    function g = sum u_i system_i(e^s) e^(-s_i) is convex, with sum u_i = 1, and it would be at most 1
    at a fixed point. We minimize it."""
    z = 1 / rate

    def merged(y):  # the two kinds of horizontal sums can be added up when all signs agree
        r = system([y[0], y[1], y[2], 0, 0, 0, y[3], y[4]], z, n, 1)
        if r is None:
            return None
        r = r[0]
        # the call above has all sums in the first triple: a, b and the summands are the same
        return [r[0] + r[3], r[1] + r[4], r[2] + r[5], r[6], r[7]]

    def grad(s, u):
        y = np.exp(s)
        g = np.zeros(5)
        for i in range(5):
            e = y.astype(complex)
            e[i] *= np.exp(1e-30j)
            t = merged(list(e))
            if t is None:
                return None, None
            t = np.array(t) / e
            g[i] = float((u @ t.imag) / 1e-30)
        return float(u @ t.real), g

    good = fixed_point(threshold(n, 1) * (1 - 1e-9), n, 1)
    y = np.array([good[0] + good[3], good[1] + good[4], good[2] + good[5], good[6], good[7]])
    s = np.log(y)
    jac = np.zeros((5, 5))
    for i in range(5):
        jac[i] = grad(s, np.eye(5)[i])[1] + np.eye(5)[i]
    val, vec = np.linalg.eig(jac.T)
    u = np.abs(np.real(vec[:, np.argmax(np.real(val))]))
    u /= u.sum()
    for _ in range(60):  # Newton's method for the minimum
        v, g = grad(s, u)
        hess = np.array([(grad(s + 1e-5 * e, u)[1] - grad(s - 1e-5 * e, u)[1]) / 2e-5 for e in np.eye(5)])
        d = np.linalg.solve((hess + hess.T) / 2, -g)
        t = 1.0
        while True:
            w = grad(s + t * d, u)
            if w[0] is not None and w[0] <= v + 1e-15:
                break
            t /= 2
            if t < 1e-9:
                break
        if np.max(np.abs(g)) < 1e-12 or t < 1e-9:
            break
        s = s + t * d
    v, g = grad(s, u)
    assert v > 1 + 1e-6 and np.max(np.abs(g)) < 1e-10, (v, g)
    return v - 1


# --- Exact series ---


def series(order, loops):
    """Alternating tangles up to flypes: coefficients of 2a and of the total."""

    class S:  # truncated power series
        def __init__(self, c):
            self.c = c

        def __add__(self, o):
            o = lift(o)
            return S([p + q for p, q in zip(self.c, o.c)])

        def __sub__(self, o):
            o = lift(o)
            return S([p - q for p, q in zip(self.c, o.c)])

        def __mul__(self, o):
            o, r = lift(o), [0] * (order + 1)
            for i, p in enumerate(self.c):
                if p:
                    for j in range(order + 1 - i):
                        r[i + j] += p * o.c[j]
            return S(r)

        __radd__, __rmul__ = __add__, __mul__

    lift = lambda o: o if isinstance(o, S) else S([o] + [0] * order)

    def inverse(p):  # 1/(1-p)
        r = [1] + [0] * order
        for i in range(1, order + 1):
            r[i] = sum(p.c[j] * r[i - j] for j in range(1, i + 1))
        return S(r)

    zero, z = lift(0), S([0, 1] + [0] * (order - 1))
    crossings = (inverse(z * z), z * inverse(z * z), zero)
    hh, q = (zero,) * 3, (zero, zero)
    for _ in range(order + 1):
        a, b = hh[0] + hh[2] + q[0], z + 2 * hh[1] + q[1]
        part = add_series(hh[::-1], (q[0], q[1], q[0]))
        s, d = inverse(part[0] + part[1]), inverse(part[0] - part[1])
        half = lambda p: S([Fraction(t, 2) for t in p.c])
        g = (half(s + d), half(s - d), part[2] * s * (inverse(part[0] + part[1] + loops * part[2])))
        w = mul(g, crossings, loops)
        hh = (w[0] - 1 - part[0], w[1] - part[1] - z, w[2] - part[2])
        if loops:  # all fillings of a template: spread evenly, exact totals only
            t = sum((ROOTED[m + 1] * power(2 * a + b, m) for m in range(5, order + 1)), zero)
            q = (S([Fraction(c, 3) for c in t.c]),) * 2
        else:
            pa, pb = [lift(1)], [lift(1)]
            for _ in range(order):
                pa.append(pa[-1] * a)
                pb.append(pb[-1] * b)
            q = tuple(
                sum(
                    (
                        c * (pa[m - k] * pb[k])
                        for m in range(5, order + 1)
                        if m in t
                        for k, c in enumerate(t[m])
                        if c
                    ),
                    zero,
                )
                for t in (QH, QX)
            )
    return (2 * a).c, (2 * a + b).c


def add_series(p, q):
    return tuple(s + t for s, t in zip(p, q))


def power(p, m):
    r = p
    for _ in range(m - 1):
        r = r * p
    return r


# Certified values: rate, signs, loops.
UPPER = {
    "prime links": (10.1426, 2, 1),
    "alternating links": (6.14794, 1, 1),
    "prime knots": (10.0822, 2, 0),
    "alternating knots": (6.0854, 1, 0),
}
LOWER = 5.516


def main():
    print(f"templates with at most {SLOTS} slots; the others contribute at most {float(tail(SLOTS)):.2e}")
    with ProcessPoolExecutor(6) as pool:
        up = {
            k: (
                pool.submit(
                    threshold, 4 if loops else SLOTS, signs, float(tail(4 if loops else SLOTS)), loops, 0.25
                ),
                pool.submit(certify_upper, str(rate), signs, loops),
                rate,
            )
            for k, (rate, signs, loops) in UPPER.items()
        }
        low = {n: pool.submit(threshold, n, 1) for n in (5, 9, 13, 17, 21, SLOTS)}
        cert = pool.submit(certify_lower, LOWER, SLOTS)
        knots, links = pool.submit(series, 9, 0), pool.submit(series, 12, 1)
        assert knots.result()[0][1:8] == H_TANGLES and links.result()[1][1:] == TANGLES
        print("series agree with the brute force count and with OEIS A047051")
        for k, (r, c, rate) in up.items():
            print(f"upper, {k}: {1 / r.result():.6f}, certified {rate} with 2a = {c.result():.6f}")
        for n, r in low.items():
            print(f"lower, alternating knots, at most {n} slots: {1 / r.result():.6f}")
        print(f"lower, certified {LOWER}, margin {cert.result():.1e}")
    print(
        f"window: log({UPPER['prime knots'][0]})/log({LOWER}) = "
        f"{log(UPPER['prime knots'][0]) / log(LOWER):.4f}"
    )


if __name__ == "__main__":
    main()
