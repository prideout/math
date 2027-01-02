"""How far do the moving cells of each oscillator in a pool reach past its still cells?

For 8 directions, reach = (furthest cell that is ever alive) - (furthest cell that is always alive);
the largest over the directions is the exposure. At exposure 0 nothing can touch the moving part
from outside without first meeting still tissue.

usage (repo root): uv run --offline python scripts/glider_gun/exposure.py POOL [PERIOD,PERIOD,..]
"""

from __future__ import annotations

import collections
import sys

sys.path.insert(0, "scripts/glider_gun")
from verify_conduits import parse_rle, step

DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)]


def exposure(cells: set, p: int) -> int | None:
    """None if the pattern does not have period exactly p."""
    S = [cells]
    for _ in range(p - 1):
        S.append(step(S[-1]))
    if step(S[-1]) != cells or any(S[d] == cells for d in range(1, p) if p % d == 0):
        return None
    still, ever = set.intersection(*S), set().union(*S)
    if not still:
        return 99
    top = lambda s, a, b: max(a * x + b * y for x, y in s)
    return max(top(ever, a, b) - top(still, a, b) for a, b in DIRS)


def main() -> None:
    want = {int(x) for x in sys.argv[2].split(",")} if len(sys.argv) > 2 else None
    tab: dict = collections.defaultdict(collections.Counter)
    for line in open(sys.argv[1]):
        p, _, r = line.split()
        if want is None or int(p) in want:
            tab[int(p)][exposure(parse_rle(r), int(p))] += 1
    for p in sorted(tab):
        print(p, {("not period p" if k is None else k): n for k, n in sorted(tab[p].items(), key=str)})


if __name__ == "__main__":
    main()
