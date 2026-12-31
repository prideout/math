# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///

"""Slide any graceful double star with centers 0 and N to the star at 0.

A bit at radius i records the attachment of both i and N-i. Set it
to 1 for an attachment to N. Include one bit for the middle vertex
when N is even. Moves give (length, new lower endpoint).
"""

import argparse

from check_small import is_forest


def euclid(a, b):
    """Two displaced labels a < b, both attached to a+b."""
    while True:
        h = b - a
        yield a, h
        if a == h:
            yield b, 0
            yield a, 0
            return
        yield h, a
        yield b, 0
        a, b = sorted((a, h))


def first_pair(n, c):
    """Change just the bit at 1 when c is the first even 0."""
    yield 1, 1
    for i in range(2, c, 2):
        yield i, n - i - 2
    yield n - 2, 1
    yield n - 1, 1
    yield n - c, 2
    yield 1, n - 2
    yield n - 2, 2
    yield n - c, 0
    for i in range(c - 2, 0, -2):
        yield i, n - i
    yield 1, n - 1


def advance(n, a, occupied):
    """Replace the bits 10 or 11 at a, a+1 by 01."""
    h, b = a - 1, a + 1
    u, v, w = n - h, n - a, n - b
    for i in range(1, h):
        yield i, 1
    if occupied:
        if n == 3 * a:
            # The temporary contact b, b+h would meet v.
            yield a, a
            yield v, 0
            yield a, 0
        else:
            yield h, 2
            yield w, 1
            yield h, b
            yield a, 1
            yield h, 1
            yield v, 0
            yield w, b
            yield a, 0
            yield h, 0
    else:
        yield h, 1
        yield v, 1
        yield u, 2
        yield 1, v
        yield a, 1
        yield 1, w
        yield w, 1
        yield b, w
        yield 1, 1
        yield u, 0
        yield v, 0
        yield w, b
        yield a, 0
        yield h, 0
    for i in range(h - 1, 0, -1):
        yield i, 0


def reflect(n, steps):
    for d, x in steps:
        yield d, n - d - x


def change_center(n):
    """Walk from the star at N to the star at 0 by staircase moves."""
    for x in range(n - 1, 0, -1):
        for d in range(n - x, 0, -1):
            yield d, x - 1


def to_zero(n, ones):
    """The set ones contains labels, including both members of each pair."""
    if not ones:
        return
    if 1 in ones:
        yield from reflect(n, to_zero(n, set(range(1, n)) - ones))
        yield from change_center(n)
        return

    m = (n - 1) // 2
    if m >= 2 and 2 in ones:
        if n % 2:
            c = next(i for i in range(4, n, 2) if i not in ones)
            if c == n - 1:
                yield from reflect(n, euclid(1, n - 1))
                yield from change_center(n)
                return
            yield from first_pair(n, c)
            yield from to_zero(n, ones | {1, n - 1})
            return
        even = {i // 2 for i in ones if i % 2 == 0}
        for d, x in to_zero(n // 2, even):
            yield 2 * d, 2 * x
        ones = {i for i in ones if i % 2}

    if n % 2 == 0 and n // 2 in ones:
        yield n // 2, 0
    carry = False
    for a in range(3, m):
        if carry or a in ones:
            yield from advance(n, a, a + 1 in ones)
            carry = True
    if carry or m in ones:
        yield from euclid(m, n - m)


def check(n, bits, trace=False):
    ones = {
        j for i, bit in enumerate(bits, 1) if bit == "1" for j in (i, n - i)
    }
    pos = [n - i if i in ones else 0 for i in range(n + 1)]
    steps = 0
    for d, x in to_zero(n, ones):
        if trace:
            print(f"{d:3}   {pos[d]}-{pos[d] + d} -> {x}-{x + d}")
        assert 1 <= d < n and 0 <= x <= n - d and x != pos[d]
        pos[d] = x
        assert is_forest(n + 1, ((pos[i], pos[i] + i) for i in range(1, n + 1)))
        steps += 1
    assert not any(pos)
    return steps


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-vertices", type=int, default=21)
    parser.add_argument("--example", nargs=2, metavar=("N", "BITS"))
    args = parser.parse_args()
    if args.example:
        n, bits = args.example
        n = int(n)
        if n < 1 or len(bits) != n // 2 or set(bits) - set("01"):
            parser.error("need N >= 1 and exactly floor(N/2) bits")
        print(f"{check(n, bits, True)} slides")
        return

    print("vertices  trees  longest route")
    for n in range(1, args.max_vertices):
        count = 1 << (n // 2)
        longest = max(
            check(n, format(i, f"0{n // 2}b")) for i in range(count)
        )
        print(f"{n + 1:8} {count:6} {longest:14}")


if __name__ == "__main__":
    main()
