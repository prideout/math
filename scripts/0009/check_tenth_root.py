#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Reproduce the exact arithmetic in note 0009 and the Jones workbook.

Use the basis 1, q, q^2, q^3 modulo 1 + q + q^2 + q^3 + q^4.
The two tables use different coordinates for the same discriminants.
Pass --check to compare the results with the Markdown tables in the repo.
"""

import argparse
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Ring:
    coeff: tuple[int, int, int, int]

    def __add__(self, other):
        return Ring(tuple(x + y for x, y in zip(self.coeff, other.coeff)))

    def __neg__(self):
        return Ring(tuple(-x for x in self.coeff))

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        a = [0] * 5
        for i, x in enumerate(self.coeff):
            for j, y in enumerate(other.coeff):
                a[(i + j) % 5] += x * y
        return Ring(tuple(x - a[4] for x in a[:4]))

    def __rmul__(self, n: int):
        return Ring(tuple(n * x for x in self.coeff))

    def conjugate(self):
        a, b, c, d = self.coeff
        return Ring((a - b, -b, d - b, c - b))

    def real(self):
        """Write a real element as x + y*s, with s = -1-q^2-q^3."""
        a, b, c, d = self.coeff
        assert b == 0 and c == d
        return a - c, -c

    def norm(self):
        x, y = (self * self.conjugate()).real()
        return x*x - x*y - y*y

    def first_order(self):
        """Coefficients modulo rho^2, from q = 1-rho."""
        a, b, c, d = self.coeff
        return (a + b + c + d) % 5, (-b - 2*c - 3*d) % 5


zero = Ring((0, 0, 0, 0))
one = Ring((1, 0, 0, 0))


def q_power(k):
    a = [int(i == k % 5) for i in range(5)]
    return Ring(tuple(x - a[4] for x in a[:4]))


def t_power(k):
    return (-1 if k % 2 else 1) * q_power(k)


s = q_power(1) + q_power(-1)
phi = one + s
g = one - s


def trace(w, b):
    rhs = 2*s + t_power((1-w)//2) + t_power((-1-w)//2)
    a = (2*one + s) * q_power(-2*w) * (rhs - q_power(-2*w) * b)
    assert g*q_power(2*w)*a + q_power(-2*w)*b == rhs
    return a


def discriminant(a):
    c = a.conjugate()
    return a*a*c*c - 4*(a*a*a + c*c*c) + 18*a*c - 27*one


def quartic(w, base, step):
    """Expand g^4 D for b = base + step*y by writing C = r + h*y."""
    r = g*trace(w, base)
    h = g*trace(w, base + step) - r
    assert h*h.conjugate() == one
    cube = [r*r*r, 3*r*r*h, 3*r*h*h, h*h*h, zero]
    square = [r*r.conjugate(), r*h.conjugate() + h*r.conjugate(),
              one, zero, zero]
    coeff = []
    for i in range(5):
        c = sum((square[j]*square[i-j] for j in range(i+1)), zero)
        c -= 4*g*(cube[i] + cube[i].conjugate())
        c += 18*g*g*square[i]
        if i == 0:
            c -= 27*g*g*g*g
        x, y = c.real()
        assert min(x-y, x-2*y) > 0  # positive at -2 < tau(s) < -1
        coeff.append(c)
    assert coeff[-1] == one
    return coeff


def negative_at_tau(c):
    """Test 2*x-y < y*sqrt(5), keeping track of signs before squaring."""
    x, y = c.real()
    k = 2*x - y
    if y >= 0:
        return k < 0 or k*k < 5*y*y
    return k < 0 and k*k > 5*y*y


def polynomial(coeff, letter="s"):
    """TeX for a polynomial of degree at most three, in ascending order."""
    result = ""
    for n, power in zip(coeff, ("", letter, letter+"^2", letter+"^3")):
        if not n:
            continue
        result += "-" if n < 0 else "+" if result else ""
        if abs(n) != 1 or not power:
            result += str(abs(n))
        result += power
    return result or "0"


def table_rows(path):
    lines = path.read_text().splitlines()
    return {tuple(cell.strip(" $`") for cell in line.strip("|").split("|"))
            for line in lines if line.startswith("|")}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    check = parser.parse_args().check
    if check:
        repo = Path(__file__).resolve().parents[2]
        note = table_rows(repo / "notes/0009/four-braid-reduction.md")
        book = table_rows(repo / "workbook/jones-unknot-conjecture.md")

    shifts = {5: (zero, one), 7: (2*one, -one), 9: (phi, one)}
    variable = {5: "b", 7: "2-b", 9: r"b-\varphi"}
    coeff = {}
    print("w, y, c3, c2, c1, c0")
    for w, (base, step) in shifts.items():
        coeff[w] = quartic(w, base, step)
        terms = [polynomial(c.real()) for c in coeff[w][3::-1]]
        row = (str(w), variable[w], *terms)
        print(*row)
        if check:
            assert row in note, row

    remaining = set()
    print("Discriminants")
    print("b, w = 5, w = 7, w = 9")
    labels = {phi: r"\varphi", -phi: r"-\varphi"}
    for b in (-2*one, -phi, -one, -s, zero, s, one, phi, 2*one):
        row = [labels.get(b, polynomial(b.real()))]
        for w, (base, step) in shifts.items():
            y = (b - base)*step
            d = discriminant(trace(w, b))
            val = zero
            for c in reversed(coeff[w]):
                val = val*y + c
            assert val == g*g*g*g*d
            row.append(polynomial(d.real()))
            if negative_at_tau(y):
                assert negative_at_tau(d)
                remaining.add((w, b))
            else:
                assert negative_at_tau(-d)
        print(*row)
        if check:
            assert tuple(row) in book, row

    for w in (5, 9):
        remaining.remove((w, -2*one))
        x, y = discriminant(trace(w, -2*one)).real()
        # s = 2 + rho^2/q and 5 is divisible by rho^4.
        assert (x + 2*y) % 5 == 0 and y % 5 == (3 if w == 5 else 1)
        remaining.remove((w, s))
        assert trace(w, s).first_order() == (3, 1)

    print("w, b, |a|^2, lambda, derivative, norm")
    for w, b, root, norm in ((5, -one, q_power(1), 121),
                             (9, -one, q_power(3), 1),
                             (5, phi, -one, 5)):
        remaining.remove((w, b))
        a = trace(w, b)
        x, y = (a*a.conjugate()).real()
        assert y > 0 and 2*x + y > 18  # s > 1/2, so |a|^2 > 9
        assert all(n > 0 for n in discriminant(a).real())
        assert root*root*root - a*root*root + a.conjugate()*root == one
        derivative = 3*root*root - 2*a*root + a.conjugate()
        assert derivative.norm() == norm
        if b == phi:
            assert derivative.first_order() == (0, 1)
        row = (str(w), labels.get(b, polynomial(b.real())), polynomial((x, y)),
               polynomial(root.coeff, "q"), polynomial(derivative.coeff, "q"),
               str(norm))
        print(*row)
        if check:
            assert row in note, row
            assert row[:2] + row[3:] in book, row
    assert not remaining
    if check:
        print("All computed rows agree with note 0009 and the Jones workbook.")


if __name__ == "__main__":
    main()
