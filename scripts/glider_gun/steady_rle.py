"""Re-phase a gun so that its glider stream is already in flight, then run the strict gate on it.

The gate warms up for 4 periods only. In a wide gun a glider may need longer to cross the core
box, so an RLE that starts with no gliders can be rejected during start-up. This script advances
the pattern by K periods, drops gliders that are more than MARGIN cells outside the original box,
and passes the result to the UNCHANGED verify_true_gun (same defaults as the command line).

Usage: uv run --offline python scripts/glider_gun/steady_rle.py HITFILE [K] [MARGIN]
"""

from __future__ import annotations

import sys

sys.path.insert(0, "scripts/glider_gun")
from gen_rle import rle
from verify_conduits import bbox, components, parse_rle, step
from verify_true_gun import verify_true_gun


def steady(r: str, p: int, k: int, margin: int) -> str:
    g = parse_rle(r)
    x0, x1 = min(x for x, _ in g) - margin, max(x for x, _ in g) + margin
    y0, y1 = min(y for _, y in g) - margin, max(y for _, y in g) + margin
    for _ in range(k * p):
        g = step(g)
        if len(g) > 4000:
            return r
    keep = [c for c in components(g) if all(x0 <= x <= x1 and y0 <= y <= y1 for x, y in c)]
    return rle(set().union(*keep))


if __name__ == "__main__":
    k = int(sys.argv[2]) if len(sys.argv) > 2 else 16
    m = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    for line in open(sys.argv[1]):
        p, name, cats, r = line.split()
        p = int(p)
        raw = verify_true_gun(r, p)
        long = verify_true_gun(r, p, warmup_periods=20)
        s = steady(r, p, k, m)
        res = verify_true_gun(s, p)
        print(f"p={p} {name}\n  raw gate: {raw.get('ok')}  20-period warm-up: {long}\n  steady RLE gate: {res}")
        if res["ok"]:
            print(f"  {bbox(parse_rle(s))} {s}")
