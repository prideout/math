"""Collect pair_catalyst_guns hits that pass the UNCHANGED gate into rles/track_a_guns.json.

Usage: uv run --offline python scripts/glider_gun/save_guns.py HITFILE...
Every stored RLE is the one that passed. `raw` tells whether the gun passed as found or only after
steady_rle.py put its glider stream in flight (start-up artefact of the 4-period warm-up).
"""

from __future__ import annotations

import json
import pathlib
import sys

sys.path.insert(0, "scripts/glider_gun")
from steady_rle import steady
from verify_true_gun import verify_true_gun

OUT = pathlib.Path("scripts/glider_gun/rles/track_a_guns.json")
guns = {g["rle"]: g for g in (json.loads(OUT.read_text()) if OUT.exists() else [])}
bad = 0
for f in sys.argv[1:]:
    for line in open(f):
        p, name, cats, r = line.split()
        p, raw = int(p), True
        res = verify_true_gun(r, p)
        if not res["ok"]:
            raw, r = False, steady(r, p, 16, 2)
            res = verify_true_gun(r, p)
        if not res["ok"]:
            bad += 1
            print("rejected", p, name, res["reason"][:80])
            continue
        w, h = res["init_bbox"]
        guns[r] = {"period": p, "w": w, "h": h, "pop": res["init_pop"], "gliders_per_period": res["gliders_per_period"],
                   "raw": raw, "pair": name, "catalysts": cats, "rle": r}
L = sorted(guns.values(), key=lambda g: (g["period"], g["w"] * g["h"]))
OUT.write_text(json.dumps(L, indent=1) + "\n")
best: dict[int, dict] = {}
for g in L:
    best.setdefault(g["period"], g)
print("stored", len(L), "rejected", bad, {p: (g["w"], g["h"], g["pop"]) for p, g in best.items()})
