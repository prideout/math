#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy"]
# ///
"""Recompute templates.txt up to a given number of crossings and compare it with the stored file.

usage: make_templates.py [--plantri PATH] [--max E] [--write]

Needs plantri 5.5 (https://users.cecs.anu.edu.au/~bdm/plantri/). The default, --max 21, takes a few
seconds. The stored file goes to 25, which takes about ten minutes on ten cores.
"""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import lcm
from pathlib import Path
from subprocess import DEVNULL, PIPE, Popen, run
from tempfile import TemporaryDirectory

from check_growth import ROOTED

HERE = Path(__file__).parent
PARTS = 10


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--plantri", default="plantri")
    parser.add_argument("--max", type=int, default=21)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(PARTS) as pool:
        exe = f"{tmp}/templates"
        run(["clang++", "-O3", "-std=c++20", "-o", exe, HERE / "templates.cpp"], check=True)

        def part(e, i):
            graphs = Popen(
                [args.plantri, "-qc4", "-d", str(e + 2), f"{i}/{PARTS}"], stdout=PIPE, stderr=DEVNULL
            )
            return run([exe], stdin=graphs.stdout, stdout=PIPE, check=True, text=True).stdout

        rows = []
        for e in range(6, args.max + 1):
            total, rooted = defaultdict(Fraction), Fraction(0)
            for out in pool.map(lambda i: part(e, i), range(PARTS)):
                for line in out.splitlines():
                    _, sym, graphs, *counts = map(int, line.split())
                    rooted += Fraction(8 * e * graphs, sym)
                    for k, c in enumerate(counts):
                        total[k] += Fraction(c, sym)
            assert rooted == ROOTED[e], (e, rooted)
            if rooted:
                den = lcm(*(c.denominator for c in total.values()))
                rows.append(" ".join(map(str, [e, den] + [int(total[k] * den) for k in range(e + 1)])))
    file = HERE / "templates.txt"
    if args.write:
        file.write_text("\n".join(rows) + "\n")
    else:
        assert file.read_text().splitlines()[: len(rows)] == rows
        print(
            f"templates.txt is correct up to {args.max} crossings, and the numbers of rooted maps match A000287"
        )


if __name__ == "__main__":
    main()
