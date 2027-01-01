"""Build clash-free outward SAT synthesis anchors across all p=17..42 hasslers.

Solves two gaps discovered in sat_catalyst_patch.py:
  1. `David Hilbert` (p=23) and several other hasslers had collar clashes with
     the naive single-direction anchor; here we automatically search all 4
     diagonal exit directions (+-1, +-1) and anchor offsets for EVERY active
     catalyst to find clash-free outward synthesis windows.
  2. Oscillators whose stators touch the rotor at t=0 (such as `54P17.1` for
     p=17, `123P27.1` for p=27, `(p21)`, `(p35)`) had `active_cats = 0`; here
     we extract their peripheral rotor-envelope anchor points directly so even
     p=17 (`54P17.1`) gets clean outward SAT windows!
  3. Also flags which individual catalyst removals already leak an escaping
     glider (high-leverage "glider-leak" catalysts) and writes the ready-to-run
     manifest to `scripts/glider_gun/rles/sat_anchors.json`.
"""

from __future__ import annotations

import json
import pathlib
import sys

sys.path.insert(0, "scripts/glider_gun")
from verify_conduits import GLIDER_PHASES, components, d4_canonical, step

type Cell = tuple[int, int]


def check_catalyst_glider_leak(
    h0: set[Cell], cat: set[Cell], max_ticks: int = 80
) -> tuple[bool, int | None]:
    """Remove `cat` from `h0` and check if an escaping glider appears within max_ticks."""
    cur = h0 - cat
    minx = min(x for x, _ in h0)
    maxx = max(x for x, _ in h0)
    miny = min(y for _, y in h0)
    maxy = max(y for _, y in h0)
    for t in range(1, max_ticks + 1):
        cur = step(cur)
        if not cur:
            return False, None
        for comp in components(cur, radius=1):
            if len(comp) == 5 and d4_canonical(comp) in GLIDER_PHASES:
                xs = [x for x, _ in comp]
                ys = [y for _, y in comp]
                if (
                    max(xs) < minx - 2
                    or min(xs) > maxx + 2
                    or max(ys) < miny - 2
                    or min(ys) > maxy + 2
                ):
                    return True, t
    return False, None


def find_clash_free_window(
    h_ever: set[Cell],
    anchor_cells: set[Cell],
    W: int = 14,
    H: int = 14,
) -> list[dict[str, object]]:
    """Find clash-free outward W x H windows touching `anchor_cells` across all
    4 diagonal exit directions, where the glider exit collar has ZERO overlap
    with `h_ever`."""
    axs = [x for x, _ in anchor_cells]
    ays = [y for _, y in anchor_cells]
    aminx, amaxx = min(axs), max(axs)
    aminy, amaxy = min(ays), max(ays)

    found: list[dict[str, object]] = []
    for dir_x in (-1, 1):
        for dir_y in (-1, 1):
            cx_col = (W - 5) if dir_x > 0 else 4
            cy_col = (H - 5) if dir_y > 0 else 4
            collar_cells = set()
            for ly in range(-1, H + 1):
                for lx in range(-1, W + 1):
                    near_x = (lx >= W - 4) if dir_x > 0 else (lx <= 3)
                    near_y = (ly >= H - 4) if dir_y > 0 else (ly <= 3)
                    on_diag = abs(dir_x * (lx - cx_col) - dir_y * (ly - cy_col)) <= 3
                    if near_x and near_y and on_diag:
                        collar_cells.add((lx, ly))

            # Try inset depths 2, 3, 4 (how far anchor sits inside window)
            best = None
            for inset in (3, 2, 4):
                wx0 = (aminx - inset) if dir_x > 0 else (amaxx + inset - (W - 1))
                wy0 = (aminy - inset) if dir_y > 0 else (amaxy + inset - (H - 1))
                clash = sum(1 for (lx, ly) in collar_cells if (wx0 + lx, wy0 + ly) in h_ever)
                if clash == 0:
                    # Also count how many h_ever cells are actually inside the interior of the window
                    inside = sum(
                        1
                        for (gx, gy) in h_ever
                        if wx0 + 1 <= gx <= wx0 + W - 2 and wy0 + 1 <= gy <= wy0 + H - 2
                    )
                    if inside >= 3:
                        best = {
                            "wx0": wx0,
                            "wy0": wy0,
                            "W": W,
                            "H": H,
                            "dir_x": dir_x,
                            "dir_y": dir_y,
                            "inset": inset,
                            "h_cells_in_window": inside,
                        }
                        break
            if best is not None:
                found.append(best)
    return found


def main() -> None:
    cat_path = pathlib.Path("scripts/glider_gun/rles/verified_catalog.json")
    catalog = json.loads(cat_path.read_text())

    target_periods = set(range(17, 43)) - {22, 30}  # Skip already-synthesized p22, p30
    manifest: list[dict[str, object]] = []

    print("=== Building Clash-Free Outward SAT Anchor Manifest (p = 17..42) ===")
    for item in catalog:
        p = int(item["period"])
        if p not in target_periods:
            continue
        name = str(item["name"])
        h0 = {(int(c[0]), int(c[1])) for c in item["cells"]}
        states = [h0]
        cur = h0
        for _ in range(p - 1):
            cur = step(cur)
            states.append(cur)
        h_ever = set().union(*states)
        stator = set.intersection(*states)
        rotor = h_ever - stator

        # Identify active isolated still-life catalysts
        comps0 = components(h0, radius=1)
        active_cats = []
        for c in comps0:
            if step(c) == c:
                halo = {(x + dx, y + dy) for x, y in c for dx in (-1, 0, 1) for dy in (-1, 0, 1)} - c
                if any((not c.issubset(s)) or (not halo.isdisjoint(s)) for s in states):
                    active_cats.append(c)

        entry_anchors = []
        if active_cats:
            for ci, cat in enumerate(active_cats):
                leaks, leak_t = check_catalyst_glider_leak(h0, cat, max_ticks=70)
                wins = find_clash_free_window(h_ever, cat, W=14, H=14)
                if wins:
                    entry_anchors.append({
                        "kind": "catalyst",
                        "cat_idx": ci,
                        "cat_size": len(cat),
                        "leaks_glider": leaks,
                        "leak_tick": leak_t,
                        "cat_cells": sorted([list(c) for c in cat]),
                        "windows": wins,
                    })
        if not entry_anchors and rotor:
            # Fallback for non-isolated stators (54P17.1) OR concave hasslers whose
            # isolated catalysts sit inside the envelope (David Hilbert p23!):
            extremes = [
                min(rotor, key=lambda c: c[0] + c[1]),
                max(rotor, key=lambda c: c[0] + c[1]),
                min(rotor, key=lambda c: c[0] - c[1]),
                max(rotor, key=lambda c: c[0] - c[1]),
            ]
            for ei, pt in enumerate(sorted(set(extremes))):
                patch = {c for c in rotor if abs(c[0] - pt[0]) <= 2 and abs(c[1] - pt[1]) <= 2}
                wins = find_clash_free_window(h_ever, patch, W=14, H=14)
                if wins:
                    entry_anchors.append({
                        "kind": "rotor_corner",
                        "cat_idx": ei,
                        "cat_size": len(patch),
                        "leaks_glider": False,
                        "leak_tick": None,
                        "cat_cells": sorted([list(c) for c in patch]),
                        "windows": wins,
                    })

        n_wins = sum(len(a["windows"]) for a in entry_anchors)
        n_leaks = sum(1 for a in entry_anchors if a["leaks_glider"])
        manifest.append({
            "period": p,
            "name": name,
            "pop": len(h0),
            "n_active_cats": len(active_cats),
            "n_clash_free_anchors": len(entry_anchors),
            "n_clash_free_windows": n_wins,
            "n_glider_leak_anchors": n_leaks,
            "cells": sorted([list(c) for c in h0]),
            "anchors": entry_anchors,
        })
        print(
            f"  p={p:2d} {name[:28]:28s}: cats={len(active_cats):2d}, "
            f"clash_free_anchors={len(entry_anchors):2d} ({n_wins:2d} windows), "
            f"glider_leaks={n_leaks:2d}"
        )

    out_path = pathlib.Path("scripts/glider_gun/rles/sat_anchors.json")
    out_path.write_text(json.dumps(manifest, indent=2))
    print(f"\nWrote {len(manifest)} period targets -> {out_path}")


if __name__ == "__main__":
    main()
