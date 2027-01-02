"""Run verify_true_gun on every `P name cats=... RLE` line of pair_catalyst_guns output.

Usage: uv run --offline python scripts/glider_gun/verify_hits.py FILE...
Prints one line per distinct passing gun (smallest bounding boxes first) and a summary.
"""

from __future__ import annotations

import sys

sys.path.insert(0, "scripts/glider_gun")
from verify_true_gun import verify_true_gun

good, bad = [], {}
for f in sys.argv[1:]:
    for line in open(f):
        p, name, cats, rle = line.split()
        r = verify_true_gun(rle, int(p))
        if r["ok"]:
            w, h = r["init_bbox"]
            good.append((int(p), w * h, r["init_pop"], w, h, r["gliders_per_period"], name, cats, rle))
        else:
            bad.setdefault((p, r["reason"][:70]), []).append(rle)
for g in sorted(good):
    print(f"OK p={g[0]} {g[3]}x{g[4]} pop={g[2]} gpp={g[5]} {g[6]} {g[7]}\n   {g[8]}")
for (p, why), v in bad.items():
    print(f"REJECTED p={p} x{len(v)}: {why}")
