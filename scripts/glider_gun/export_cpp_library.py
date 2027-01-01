"""Export verified target hasslers and curated sparkers to a flat text file for the C++ engine."""

from __future__ import annotations

import json
import pathlib
import sys

sys.path.insert(0, "scripts/glider_gun")
from verify_conduits import components, step

RLES_DIR = pathlib.Path("scripts/glider_gun/rles")


def main() -> None:
    cat = json.loads((RLES_DIR / "verified_catalog.json").read_text())

    # 1. Select target hasslers/oscillators for gun conversion
    target_periods = {16, 17, 18, 19, 21, 22, 23, 25, 29, 31, 34, 37, 38}
    targets = []
    for x in cat:
        p = x["period"]
        if p not in target_periods:
            continue
        if max(x["w"], x["h"]) > 55:
            continue
        # Keep all p in {17, 18, 19, 21, 22, 23, 25, 29, 31, 34, 37, 38}, and catalyst-active p16
        if p == 16 and x["active_cats"] == 0 and x["source"] == "catagolue":
            continue
        targets.append(x)
    targets.sort(key=lambda x: (x["period"], -x["active_cats"], -x["rotor"]))

    # 2. Select compact, protruding sparkers for each divisor period d
    sparker_periods = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19}
    sparkers = []
    for d in sorted(sparker_periods):
        cands = [
            x
            for x in cat
            if x["period"] == d and max(x["w"], x["h"]) <= 20 and x["pop"] <= 60
        ]
        # Prefer omni/local named sparkers + highest protrusion/sparks
        cands.sort(
            key=lambda x: (
                0 if x["source"] != "catagolue" else 1,
                -x["max_prot"],
                -x["brief_sparks"],
                x["pop"],
            )
        )
        # Keep up to 6 best sparkers per period d
        cap = 8 if d in {2, 3, 6, 7, 9} else 4
        sparkers.extend(cands[:cap])

    lines: list[str] = []
    lines.append(f"TARGETS {len(targets)}")
    for x in targets:
        g0 = {tuple(c) for c in x["cells"]}
        p = x["period"]
        # Recompute active still-life catalysts
        states = [g0]
        cur = g0
        for _ in range(p - 1):
            cur = step(cur)
            states.append(cur)
        comps = components(g0)
        active_cats = []
        for c in comps:
            if step(c) == c:
                halo = {
                    (cx + dx, cy + dy)
                    for cx, cy in c
                    for dx in (-1, 0, 1)
                    for dy in (-1, 0, 1)
                } - c
                if any((not c.issubset(s)) or (not halo.isdisjoint(s)) for s in states):
                    active_cats.append(sorted(c))
        safe_name = x["name"].replace(" ", "_")
        lines.append(f"TARGET {safe_name} {p} {len(g0)} {len(active_cats)}")
        lines.append(" ".join(f"{cx},{cy}" for cx, cy in sorted(g0)))
        for ac in active_cats:
            lines.append(f"CAT {len(ac)} " + " ".join(f"{cx},{cy}" for cx, cy in ac))

    lines.append(f"SPARKERS {len(sparkers)}")
    for s in sparkers:
        safe_name = s["name"].replace(" ", "_")
        cells = s["cells"]
        lines.append(f"SPARKER {safe_name} {s['period']} {len(cells)}")
        lines.append(" ".join(f"{cx},{cy}" for cx, cy in cells))

    out_path = RLES_DIR / "engine_library.txt"
    out_path.write_text("\n".join(lines) + "\n")
    print(f"Exported {len(targets)} target hasslers and {len(sparkers)} sparkers to {out_path}")
    for d in sorted(sparker_periods):
        names = [s["name"][:22] for s in sparkers if s["period"] == d]
        if names:
            print(f"  sparkers p={d:2d} ({len(names)}): {', '.join(names)}")


if __name__ == "__main__":
    main()
