#!/usr/bin/env python3
"""Verify active seeds and classic low-period sparkers for C++ gun search."""

from collections import Counter


def step(cells):
    counts = Counter()
    for x, y in cells:
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                if dx or dy:
                    counts[(x + dx, y + dy)] += 1
    return frozenset(c for c, n in counts.items() if n == 3 or (n == 2 and c in cells))


def parse_ascii(rows):
    return frozenset(
        (x, y)
        for y, row in enumerate(rows)
        for x, ch in enumerate(row)
        if ch in "O#*"
    )


def parse_rle(rle):
    cells = set()
    x = y = 0
    num = ""
    for ch in rle:
        if ch.isdigit():
            num += ch
        elif ch in "bo":
            n = int(num) if num else 1
            num = ""
            if ch == "o":
                for i in range(n):
                    cells.add((x + i, y))
            x += n
        elif ch == "$":
            n = int(num) if num else 1
            num = ""
            y += n
            x = 0
        elif ch == "!":
            break
    return frozenset(cells)


SEEDS = {
    "B-heptomino": parse_ascii(["O.OO", "OOO.", ".O.."]),
    "Herschel": parse_ascii(["O..", "OOO", "O.O", "..O"]),
    "R-pentomino": parse_ascii([".OO", "OO.", ".O."]),
    "Pi-heptomino": parse_ascii(["OOO", "O.O", "O.O"]),
    "Century": parse_ascii(["..OO", "OOO.", ".O.."]),
    "QueenBee": parse_ascii(["O...", "O.O.", ".O.O", ".O..", ".O.O", "O.O.", "O..."]),
    "Thunderbird": parse_ascii(["OOO", "...", ".O.", ".O.", ".O."]),
    "HoneyFarm_pre": parse_ascii([".OO.", "O..O", "O..O", ".OO."]),  # wait: pond!
    "Bunnies": parse_ascii(["O.....O.", "..O...O.", "..O..O.O", ".O.O...."]),
    "Lom": parse_ascii(["..O.", ".O.O", "O..O", "OO.."]),
}

SPARKERS = {
    "blinker_p2": (2, parse_rle("3o!")),
    "toad_p2": (2, parse_rle("b3o$3o!")),
    "beacon_p2": (2, parse_rle("2o$2o$2b2o$2b2o!")),
    "caterer_p3": (3, parse_rle("2bo$o3b4o$o3bo$o$3bo$b2o!")),
    "jam_p3": (3, parse_rle("3b2o$2bo2bo$o2bobo$o3bo$o$bo3b2o$2b2o!")),
    "pulsar_p3": (3, parse_rle("2b3o3b3o2$o4bobo4bo$o4bobo4bo$o4bobo4bo$2b3o3b3o2$2b3o3b3o$o4bobo4bo$o4bobo4bo$o4bobo4bo2$2b3o3b3o!")),
    "mold_p4": (4, parse_rle("3b2o$2bo2bo$o2bobo$o2bo$obo$bo!")),
    "mazing_p4": (4, parse_rle("3b2o$bobo$o5bo$2o3b2o$3bobo$2b2o!")),
    "octagon2_p5": (5, parse_rle("3b2o$2bo2bo$bo4bo$o6bo$o6bo$bo4bo$2bo2bo$3b2o!")),
    "unix_p6": (6, parse_rle("b2o$b2o2$o$obo$bo2b2o$4b2o!")),
    "figure8_p8": (8, parse_rle("3o$3o$3o$3b3o$3b3o$3b3o!")),
    "koks_galaxy_p8": (8, parse_rle("6ob2o$6ob2o$7b2o$2o5b2o$2o5b2o$2o5b2o$2o$2ob6o$2ob6o!")),
    "pentadecathlon_p15": (15, parse_rle("2bo4bo$2ob4ob2o$2bo4bo!")),
}

print("=== Active seeds (pop after 0, 5, 10, 20, 40 ticks) ===")
for name, c in SEEDS.items():
    g = c
    pops = [len(g)]
    for t in range(1, 41):
        g = step(g)
        if t in (5, 10, 20, 40):
            pops.append(len(g))
    print(f"  {name:16s}: {pops}")

print("\n=== Sparkers ===")
for name, (exp, c) in SPARKERS.items():
    g = c
    p = 0
    for t in range(1, 30):
        g = step(g)
        if g == c:
            p = t
            break
    status = "OK" if p == exp else f"MISMATCH (got {p})"
    print(f"  {name:20s}: expected={exp:2d} {status}")
