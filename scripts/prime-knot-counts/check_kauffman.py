#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo"]
# ///
"""How far Propositions 8 and 9 of workbook/prime-knot-counts.md reach, using the KnotInfo tables.

usage: check_kauffman.py      (a few seconds)

For each nonalternating prime knot with at most 13 crossings, KnotInfo gives a minimal diagram, the
Kauffman polynomial F and whether the knot is adequate. The knot is Kauffman-tight if the z-degree of
F is c - 2. Proposition 9 applies to a crossing x of the diagram if the knot is Kauffman-tight and two
consecutive crossings along the knot, both different from x, are both passed over or both passed
under. Proposition 8 applies to every crossing of an adequate diagram; KnotInfo only says whether the
knot is adequate, so we use that.

As a test, it also confirms two consequences of Thistlethwaite's theorems: the z-degree of F is c - 1
for alternating knots, with leading coefficient k a^j (a + 1/a) where k > 0, and at most c - 2 for the
others.
"""

import ast
from collections import Counter, defaultdict

from database_knotinfo import link_list


class Laurent:
    """Polynomials in a, 1/a and z, as dictionaries from exponent pairs to integer coefficients."""

    def __init__(self, terms):
        self.terms = {k: v for k, v in terms.items() if v}

    @staticmethod
    def of(x):
        return x if isinstance(x, Laurent) else Laurent({(0, 0): x})

    def __add__(self, other):
        terms = defaultdict(int, self.terms)
        for k, v in Laurent.of(other).terms.items():
            terms[k] += v
        return Laurent(terms)

    __radd__ = __add__

    def __neg__(self):
        return Laurent({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        return self + -Laurent.of(other)

    def __rsub__(self, other):
        return Laurent.of(other) - self

    def __mul__(self, other):
        terms = defaultdict(int)
        for (i, j), v in self.terms.items():
            for (k, l), w in Laurent.of(other).terms.items():
                terms[i + k, j + l] += v * w
        return Laurent(terms)

    __rmul__ = __mul__

    def __pow__(self, e):
        (((i, j), v),) = self.terms.items()
        assert v == 1
        return Laurent({(i * e, j * e): 1})


A, Z = Laurent({(1, 0): 1}), Laurent({(0, 1): 1})


def leading(text):
    """The z-degree of a Kauffman polynomial in KnotInfo's notation, and its coefficient in a."""
    F = eval(text.replace("^", "**"), {"__builtins__": {}}, {"a": A, "z": Z})
    d = max(j for _, j in F.terms)
    return d, {i: v for (i, j), v in F.terms.items() if j == d}


def alternating_shape(coefficient):
    """Is it k a^j (a + 1/a) with k > 0?"""
    if len(coefficient) != 2:
        return False
    (e, u), (f, v) = sorted(coefficient.items())
    return f - e == 2 and u == v > 0


def same_level(pd):
    """Pairs of crossings that are consecutive along the knot and both passed over, or both under."""
    ends = defaultdict(list)
    for k, crossing in enumerate(pd):
        for j, edge in enumerate(crossing):
            ends[edge].append((k, j))
    visits, (k, j) = [], (0, 0)
    for _ in range(2 * len(pd)):
        visits.append((k, j % 2))  # positions 0 and 2 are the strand below, 1 and 3 the one above
        out = (k, (j + 2) % 4)
        ((k, j),) = [e for e in ends[pd[k][out[1]]] if e != out]
    return [(u, v) for (u, s), (v, t) in zip(visits, visits[1:] + visits[:1]) if s == t]


def main():
    count, wrong = Counter(), 0
    for row in link_list()[1:]:
        if not row["crossing_number"] or not row["kauffman_polynomial"].strip():
            continue
        n = int(row["crossing_number"])
        d, top = leading(row["kauffman_polynomial"])
        if row["alternating"] == "Y":
            wrong += not (d == n - 1 and alternating_shape(top))
            continue
        wrong += d > n - 2
        tight = d == n - 2
        adequate = row["adequate"] == "Y"
        pairs = same_level(ast.literal_eval(row["pd_notation"]))
        covered = n if adequate else sum(any(x not in p for p in pairs) for x in range(n)) if tight else 0
        for key, value in [
            ("nonalternating knots", 1),
            ("Kauffman-tight", tight),
            ("  with leading coefficient k a^j (a + 1/a)", tight and alternating_shape(top)),
            ("adequate", adequate),
            ("Proposition 8 or 9 applies to some crossing", covered > 0),
            ("crossings of these diagrams", n),
            ("crossings where Proposition 8 or 9 applies", covered),
        ]:
            count[key, n] += value
    keys = list(dict.fromkeys(k for k, _ in count))
    ns = sorted({n for _, n in count})
    print(f"{'crossings':45}" + "".join(f"{n:>8}" for n in ns))
    for key in keys:
        print(f"{key:45}" + "".join(f"{count[key, n]:>8}" for n in ns))
    print("knots that contradict the degree bounds:", wrong)
    assert wrong == 0


if __name__ == "__main__":
    main()
