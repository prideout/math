#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Check Note 0005 by a Kauffman bracket sum, independently of the twist formulas.

Use x = A^(-2), t = x^2 and p = x - x^(-1). A Laurent polynomial in x is a
dictionary from exponent to coefficient. A state of the bracket chooses one
of the two smoothings at each crossing. This differs from the preprint's
"signed state", which chooses the crossing signs.
"""

from collections import Counter
from functools import cache
from itertools import product
from math import comb


def bracket(length: int, *, reverse: bool = False):
    """Precompute the circles of each smoothing of the three-component diagram."""
    # Follow the gray components upward through their clasps. Crossings 0,1
    # are the exterior braid, 2,3 and 4,5 the clasps (top first on each side).
    # The blue loop visits the twist crossings from left to right, then back.
    twists = tuple(range(6, 6 + length))
    loop = (2, 3, *twists, 4, 5, *reversed(twists))
    if reverse:  # Figure 1(b)
        loop = loop[::-1]
    words = [(3, 2, 0, 1), (5, 4, 0, 1), loop]
    n = 6 + length

    # Each visit records the incoming and outgoing arcs of that strand.
    visits = [[] for _ in range(n)]
    start = 0
    for word in words:
        for j, crossing in enumerate(word):
            visits[crossing].append((start + (j - 1) % len(word), start + j))
        start += len(word)

    for choices in product([False, True], repeat=n):
        # The oriented smoothing joins incoming to outgoing on the other
        # strand. The other smoothing joins the two incoming arcs together.
        labels = list(range(2 * n))
        for other, ((a, b), (c, d)) in zip(choices, visits):
            pairs = [(a, c), (b, d)] if other else [(a, d), (b, c)]
            for i, j in pairs:
                old, new = labels[i], labels[j]
                if old != new:
                    labels = [new if k == old else k for k in labels]

        # Each extra circle contributes -x - x^(-1). Include the sign
        # (-1)^w of the writhe normalization, as w and n have the same parity.
        r = len(set(labels)) - 1
        factor = [(r - 2 * k, (-1) ** (n + r) * comb(r, k)) for k in range(r + 1)]
        yield [i for i, other in enumerate(choices) if other], factor


def jones(states, signs: tuple[int, ...], exterior=(1, 1)) -> dict[int, int]:
    """Sum the normalized bracket, keeping the exterior positive by default."""
    signs = exterior + signs
    writhe = sum(signs)
    result = Counter()
    for other, factor in states:
        # After normalization, a crossing of sign s contributes -x^s for
        # the oriented smoothing and -x^(2s) for the other smoothing.
        shift = writhe + sum(signs[i] for i in other)
        for exponent, coefficient in factor:
            result[shift + exponent] += coefficient
    return {e: c for e, c in result.items() if c}


@cache
def expand(exponent: int) -> tuple[Counter, Counter]:
    """Write x^exponent = a(p) + x b(p) by multiplying by x or x^(-1)."""
    a, b = Counter({0: 1}), Counter()
    for _ in range(abs(exponent)):
        a, b = b, a
        if exponent > 0:
            b.update({k + 1: c for k, c in a.items()})
        else:
            a.subtract({k + 1: c for k, c in b.items()})
    return a, b


def layers(v: dict[int, int]) -> dict[int, tuple[int, int]]:
    a, b = Counter(), Counter()
    for exponent, coefficient in v.items():
        for dest, source in zip((a, b), expand(exponent)):
            dest.update({k: coefficient * c for k, c in source.items()})
    return {k: (a[k], b[k]) for k in a.keys() | b.keys() if a[k] or b[k]}


def at_minus_one(v: dict[int, int]) -> int:
    assert all(e % 2 == 0 for e in v)
    return sum(c if e % 4 == 0 else -c for e, c in v.items())


def main() -> None:
    three = list(bracket(3))
    flipped = (1, 1, 1, 1, -1, 1, 1)
    a = jones(three, (1,) * 7)
    b = jones(bracket(3, reverse=True), flipped)
    c = jones(three, flipped)
    assert a == b
    assert c == jones(bracket(1), (1,) * 5)
    values = [at_minus_one(v) for v in (a, b, c)]
    assert values == [20, 20, 4]
    print("Figure 1 at t = -1:", *values)

    five = list(bracket(5))
    degrees = Counter()
    for signs in product([1, -1], repeat=9):
        f = layers(jones(five, signs))
        degrees[max(f)] += 1
        if signs == (1,) * 9:
            assert max(f) == 21 and f[21] == (0, -1)
        else:
            assert max(f) < 21
    print(f"{degrees.total()} sign choices, {degrees[21]} of degree 21, none higher.")

    # Also check the hypothesis simultaneously over all gray crossing signs.
    for signs in product([1, -1], repeat=11):
        f = layers(jones(five, signs[2:], signs[:2]))
        if signs == (-1,) * 11:
            assert max(f) == 22 and f[22] == (-1, 0)
        else:
            assert max(f) < 22
    print("All 2,048 choices: only the all-negative state reaches degree 22.")


if __name__ == "__main__":
    main()
