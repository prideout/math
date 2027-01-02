"""Keep oscillators of period <= QMAX that have an exposed spark (protrusion >= 1 past the stator).

Usage: uv run --offline python filter_sparkers.py QMAX < pool > sparkers ; longer periods pass through.
A spark is a rotor cell of some phase that is the outermost live cell ever seen in its 7-wide strip.
"""

import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
from verify_conduits import parse_rle, step

qmax = int(sys.argv[1])
for line in sys.stdin:
    q, name, r = line.split()
    q = int(q)
    g = parse_rle(r)
    w = max(max(x for x, _ in g), max(y for _, y in g))
    if w > 74:
        continue
    if q > qmax:
        print(line.strip())
        continue
    ph = [g]
    for _ in range(q - 1):
        ph.append(step(ph[-1]))
    stat, ever = set.intersection(*ph), set().union(*ph)
    best = 0
    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        for x, y in ever - stat:
            d, s = x * dx + y * dy, x * dy - y * dx
            near = [a * dx + b * dy for a, b in stat if abs(a * dy - b * dx - s) <= 3]
            best = max(best, d - max(near, default=-99) if near else 9)
    if best >= 1:
        print(q, f"{name}_e{best}", r)
