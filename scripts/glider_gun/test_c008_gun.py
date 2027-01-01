#!/usr/bin/env python3
"""Test our C++ discovered conduits (especially C008: Herschel -> Pi + Glider)
and assemble C2/C4 multi-signal closed-loop true-period glider guns!"""

from collections import Counter


def step(cells):
    cnt = Counter()
    for x, y in cells:
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                if dx or dy:
                    cnt[(x + dx, y + dy)] += 1
    return frozenset(p for p, n in cnt.items() if n == 3 or (n == 2 and p in cells))


def parse_ascii(rows):
    return frozenset(
        (x, y)
        for y, r in enumerate(rows)
        for x, ch in enumerate(r)
        if ch in "O#*"
    )


def normalize(cells):
    minx = min(x for x, y in cells)
    miny = min(y for x, y in cells)
    return frozenset((x - minx, y - miny) for x, y in cells), (minx, miny)


def d4_pt(x, y, d4):
    if d4 & 4:
        x = -x
    for _ in range(d4 & 3):
        x, y = -y, x
    return (x, y)


def d4_cells(cells, d4):
    return frozenset(d4_pt(x, y, d4) for x, y in cells)


def to_rle(cells):
    nc, _ = normalize(cells)
    w = max(x for x, y in nc) + 1
    h = max(y for x, y in nc) + 1
    out = f"x = {w}, y = {h}, rule = B3/S23\n"
    for y in range(h):
        row = "".join("o" if (x, y) in nc else "b" for x in range(w)).rstrip("b")
        i = 0
        while i < len(row):
            j = i
            while j < len(row) and row[j] == row[i]:
                j += 1
            if j - i > 1:
                out += str(j - i)
            out += row[i]
            i = j
        out += "!" if y == h - 1 else "$"
    return out


# Active objects
HERSCHEL = parse_ascii(["O..", "OOO", "O.O", "..O"])
PI = parse_ascii(["OOO", "O.O", "O.O"])
CENTURY = parse_ascii(["..OO", "OOO.", ".O.."])
B_HEPT = parse_ascii(["O.OO", "OOO.", ".O.."])

# Catalysts
BLOCK = parse_ascii(["OO", "OO"])
EATER1 = parse_ascii(["OO..", "O.O.", "..O.", "..OO"])
BOAT = parse_ascii(["OO.", "O.O", ".O."])
TUB = parse_ascii([".O.", "O.O", ".O."])

# Verify C008: Herschel at (30,30) + boat@25,40 + eater1@18,30 -> Pi + Glider!
# Find exact orientation of boat@25,40 and eater1@18,30!
def find_conduit(src, dst, cat_specs, max_t=40):
    """Find exact orientations of catalysts at given (ox, oy) that map src@(30,30) -> dst + optional glider."""
    s0 = frozenset((x + 30, y + 30) for x, y in src)
    dst_oris = {}
    for d4 in range(8):
        nc, _ = normalize(d4_cells(dst, d4))
        if nc not in dst_oris:
            dst_oris[nc] = d4

    # Glider shapes
    g0 = parse_ascii([".O.", "..O", "OOO"])
    g1 = step(g0)
    gset = set()
    for b in (g0, g1):
        for d4 in range(8):
            nc, _ = normalize(d4_cells(b, d4))
            gset.add(nc)

    def strip_gliders(cells):
        rem = set(cells)
        comps = []
        while rem:
            p = next(iter(rem))
            stack = [p]
            comp = {p}
            rem.remove(p)
            while stack:
                cx, cy = stack.pop()
                for dx in (-1, 0, 1):
                    for dy in (-1, 0, 1):
                        q = (cx + dx, cy + dy)
                        if q in rem:
                            rem.remove(q)
                            comp.add(q)
                            stack.append(q)
            comps.append(frozenset(comp))
        keep = set()
        gl = 0
        for comp in comps:
            if len(comp) == 5:
                nc, _ = normalize(comp)
                if nc in gset:
                    gl += 1
                    continue
            keep |= comp
        return frozenset(keep), gl

    # Enumerate orientations of each catalyst spec (pat, ox, oy)
    ori_lists = []
    for pat, ox, oy in cat_specs:
        seen = set()
        opts = []
        for d4 in range(8):
            nc, _ = normalize(d4_cells(pat, d4))
            if nc not in seen:
                seen.add(nc)
                opts.append(frozenset((x + ox, y + oy) for x, y in nc))
        ori_lists.append(opts)

    from itertools import product
    for combo in product(*ori_lists):
        cmask = frozenset().union(*combo)
        if cmask & s0:
            continue
        if step(cmask) != cmask:
            continue
        g = s0 | cmask
        for t in range(1, max_t + 1):
            g = step(g)
            if cmask <= g:
                rem, gl = strip_gliders(g - cmask)
                if len(rem) == len(dst):
                    nc, (mx, my) = normalize(rem)
                    if nc in dst_oris:
                        return {
                            "t": t,
                            "gl": gl,
                            "dx": mx - 30,
                            "dy": my - 30,
                            "d4": dst_oris[nc],
                            "cats": frozenset((x - 30, y - 30) for x, y in cmask),
                        }
    return None


c008 = find_conduit(HERSCHEL, PI, [(BOAT, 25, 40), (EATER1, 18, 30)], 35)
c035 = find_conduit(PI, CENTURY, [(EATER1, 24, 33), (EATER1, 33, 22), (EATER1, 26, 22)], 20)
c033 = find_conduit(PI, CENTURY, [(EATER1, 36, 25), (EATER1, 26, 22), (EATER1, 35, 33)], 20)
c038 = find_conduit(PI, CENTURY, [(EATER1, 35, 33), (EATER1, 35, 25), (BLOCK, 23, 30)], 22)
c042 = find_conduit(PI, CENTURY, [(EATER1, 23, 25), (BLOCK, 31, 24), (EATER1, 39, 25)], 24)
c050 = find_conduit(CENTURY, HERSCHEL, [(TUB, 35, 32), (BLOCK, 25, 31), (BLOCK, 30, 37)], 20)

for name, c in [("C008 H->Pi+G", c008), ("C035 Pi->Cen", c035), ("C033 Pi->Cen", c033),
                ("C038 Pi->Cen", c038), ("C042 Pi->Cen", c042), ("C050 Cen->H", c050)]:
    print(name, ":", None if c is None else {k: v for k, v in c.items() if k != "cats"})
