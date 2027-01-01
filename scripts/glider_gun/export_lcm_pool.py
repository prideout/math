"""Export all compact verified oscillators (p in {2..9, 14..23}) for CRT cross-period spark gun search."""

from __future__ import annotations

import json
import pathlib

RLES_DIR = pathlib.Path("scripts/glider_gun/rles")


def main() -> None:
    cat = json.loads((RLES_DIR / "verified_catalog.json").read_text())
    wanted_ps = {2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 18, 21, 22}
    selected = []
    for p in sorted(wanted_ps):
        cands = [
            x
            for x in cat
            if x["period"] == p and max(x["w"], x["h"]) <= 30
        ]
        # Rank by protrusion + brief sparks + source priority
        cands.sort(
            key=lambda x: (
                -x["max_prot"],
                -x["brief_sparks"],
                0 if x["source"] != "catagolue" else 1,
                x["pop"],
            )
        )
        cap = 16 if p <= 9 else (14 if p in {14, 15} else 10)
        selected.extend(cands[:cap])
        print(f"  p={p:2d}: selected {min(len(cands), cap):2d} / {len(cands):2d}")

    lines = [f"OSCS {len(selected)}"]
    for x in selected:
        nm = x["name"].replace(" ", "_")
        cells = x["cells"]
        lines.append(f"OSC {nm} {x['period']} {len(cells)}")
        lines.append(" ".join(f"{cx},{cy}" for cx, cy in cells))

    out = RLES_DIR / "lcm_pool.txt"
    out.write_text("\n".join(lines) + "\n")
    print(f"Wrote {len(selected)} oscillators to {out}")


if __name__ == "__main__":
    main()
