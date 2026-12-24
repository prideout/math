#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo==2026.12.16"]
# ///
"""Exclude smaller prime diagrams for prime factor totals through 14 crossings.

Build every prime knot shadow through 13 crossings. Search assignments of
crossings using Kauffman width, adequacy and a modular Jones evaluation.
Recompute any surviving candidates over the integers.
"""

import argparse
import ast
from collections import Counter, defaultdict
from math import comb
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from database_knotinfo import link_list

from check_adequate_prime import (
    adequacy_and_turaev_genus,
    pd_to_shadow,
    prime_shadows,
    shadow_and_mask_to_pd,
)
from check_bounds import kauffman_stats

MODULUS = 1_000_000_007
A = 2
T = pow(A, -4, MODULUS)


def terms(vector):
    low, high, *coefficients = ast.literal_eval(vector)
    assert len(coefficients) == high - low + 1
    return tuple((j, q) for j, q in zip(range(low, high + 1), coefficients) if q)


def mirror(polynomial):
    return tuple((-j, q) for j, q in reversed(polynomial))


def multiply(left, right):
    coefficients = Counter()
    for i, p in left:
        for j, q in right:
            coefficients[i + j] += p * q
    return tuple(sorted((j, q) for j, q in coefficients.items() if q))


def targets(rows, limit):
    """List all multisets of prime factors, with both chiralities."""
    choices = []
    for row in rows:
        c = int(row["crossing_number"])
        if c > limit - 3:
            continue
        name = row["name"]
        polynomial = terms(row["jones_polynomial_vector"])
        kappa = kauffman_stats(row["kauffman_polynomial_vector"])[3]
        choices.append((c, name, polynomial, kappa))
        if mirror(polynomial) != polynomial:
            choices.append((c, name + "*", mirror(polynomial), kappa))
    choices.sort()

    result = defaultdict(list)

    def append_factors(first, total, lower, names, polynomial):
        if len(names) >= 2 and lower < total:
            result[polynomial].append((total, lower, names))
        for i in range(first, len(choices)):
            c, name, factor, kappa = choices[i]
            if total + c > limit:
                break
            append_factors(i, total + c, lower + kappa, (*names, name),
                           multiply(polynomial, factor))

    append_factors(0, 0, 0, (), ((0, 1),))
    return result


def evaluate(polynomial):
    return sum(q * pow(T, j, MODULUS) for j, q in polynomial) % MODULUS


def writhe(shadow, mask):
    c = len(shadow) // 4
    incoming = set()
    dart = 0
    for _ in range(2 * c):
        incoming.add(dart)
        dart = shadow[dart ^ 2]
    assert dart == 0 and len(incoming) == 2 * c
    result = 0
    for v in range(c):
        even = 0 if 4 * v in incoming else 2
        odd = 1 if 4 * v + 1 in incoming else 3
        sign = 1 if (odd - even) % 4 == 3 else -1
        result += -sign if mask >> v & 1 else sign
    return result


def jones(shadow, mask):
    """Independent integer verifier using a direct walk around each state."""
    c = len(shadow) // 4
    w = writhe(shadow, mask)
    polynomial = Counter()
    for state in range(1 << c):
        seen = set()
        circles = 0
        for start in range(4 * c):
            if start in seen:
                continue
            d = start
            circles += 1
            while d not in seen:
                seen.add(d)
                other = shadow[d]
                seen.add(other)
                d = other ^ (3 if state >> (other // 4) & 1 else 1)
        degree = c - 2 * (state ^ mask).bit_count() - 3 * w
        power = circles - 1
        sign = (-1) ** ((power + w) % 2)
        for j in range(circles):
            numerator = degree + 2 * power - 4 * j
            assert numerator % 4 == 0
            polynomial[-numerator // 4] += sign * comb(power, j)
    return tuple(sorted((j, q) for j, q in polynomial.items() if q))


def scan(binary, c, shadows, flags):
    header = f"{c} {len(shadows)} {len(flags)}\n"
    input_data = header + "".join(f"{r} {f}\n" for r, f in flags.items())
    input_data += "".join(" ".join(map(str, shadow)) + "\n" for shadow in shadows)
    result = subprocess.run([binary], input=input_data, text=True,
                            capture_output=True, check=True)
    return [tuple(map(int, line.split())) for line in result.stdout.splitlines()]


def check_conventions(binary, rows):
    """Check mask conventions against knots of both chiralities."""
    for name in ("3_1", "4_1", "5_2", "8_19", "9_42", "11n_95", "11n_118"):
        row = next(row for row in rows if row["name"] == name)
        pd = ast.literal_eval(row["pd_notation"])
        shadow = pd_to_shadow(pd)
        # PD lists the under-strand first, so every bit is 1.
        original = terms(row["jones_polynomial_vector"])
        all_ones = (1 << len(pd)) - 1
        opposite = jones(shadow, 0)
        assert opposite in (original, mirror(original)), (name, opposite, original)
        assert jones(shadow, all_ones) == mirror(opposite)
        for mask in (0, 2, 6):
            value = evaluate(jones(shadow, mask))
            adequate = adequacy_and_turaev_genus(shadow, mask) is not None
            flag = 1 if adequate else 2
            assert (0, mask) in scan(binary, len(pd), [shadow], {value: flag}), name
            assert (0, mask) not in scan(binary, len(pd), [shadow], {value: 3 - flag}), name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=range(6, 15), default=14,
                        help="maximum sum of summand crossing numbers (default 14)")
    parser.add_argument("--show-matches", action="store_true",
                        help="print the PD codes of any surviving diagrams")
    args = parser.parse_args()
    limit = args.through
    rows = link_list()[2:]
    inputs = defaultdict(list)
    for row in rows:
        c = int(row["crossing_number"])
        if c < limit and row["alternating"] == "Y":
            inputs[c].append((row["name"], ast.literal_eval(row["pd_notation"])))
    polynomials = targets(rows, limit)
    print(f"{sum(map(len, polynomials.values()))} products with a Kauffman gap "
          f"give {len(polynomials)} distinct target polynomials.", flush=True)
    misses = Counter()
    with TemporaryDirectory(prefix="crossing-jones-") as scratch:
        binary = str(Path(scratch) / "jones_scan")
        source = Path(__file__).with_name("jones_scan.cpp")
        subprocess.run(["clang++", "-std=c++17", "-O3", "-Wall", "-Wextra",
                        str(source), "-o", binary], check=True)
        check_conventions(binary, rows)
        for c in range(3, limit):
            wanted = {p: [(total, lower, names) for total, lower, names in sums
                          if lower <= c < total]
                      for p, sums in polynomials.items()}
            wanted = {p: sums for p, sums in wanted.items() if sums}
            shadows = prime_shadows(c, inputs[c])
            flags = defaultdict(int)
            for p, sums in wanted.items():
                residue = evaluate(p)
                for _, lower, _ in sums:
                    flags[residue] |= 1 if lower == c else 2
            hits = scan(binary, c, shadows, flags) if wanted else []
            surviving = 0
            for i, mask in hits:
                p = jones(shadows[i], mask)
                adequate = adequacy_and_turaev_genus(shadows[i], mask) is not None
                flag = 1 if adequate else 2
                assert flags[evaluate(p)] & flag, (c, i, mask)
                # A diagram of a knot with Kauffman width kappa is adequate
                # exactly when its crossing count equals kappa.
                survivors = [(total, names) for total, lower, names in wanted.get(p, ())
                             if adequate == (lower == c)]
                if survivors:
                    surviving += 1
                    for total, names in survivors:
                        misses[c, total, names] += 1
                    if args.show_matches:
                        pd = shadow_and_mask_to_pd(shadows[i], mask)
                        print(f"  c={c}, shadow {i}, mask {mask}: {pd}", flush=True)
            print(f"c={c:2}: {len(shadows):5} shadows, "
                  f"{(len(shadows) << (c - 1)) if wanted else 0:9} tested, "
                  f"{len(hits)} modular matches, {surviving} exact matches", flush=True)
    for (c, total, names), count in sorted(misses.items()):
        print(f"Unresolved by Jones at c={c}, sum={total}: "
              f"{' # '.join(names)} ({count} assignments)")
    if misses:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
