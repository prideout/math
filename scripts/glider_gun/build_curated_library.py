"""Verify, analyze, and curate hasslers and high-clearance sparkers from our local RLE corpus."""

from __future__ import annotations

import json
import pathlib
from verify_conduits import bbox, components, parse_rle, step

RLES_DIR = pathlib.Path("scripts/glider_gun/rles")
type Cell = tuple[int, int]


def true_period(cells: set[Cell], max_p: int = 80) -> tuple[int | None, list[set[Cell]]]:
    states = [cells]
    cur = cells
    for p in range(1, max_p + 1):
        cur = step(cur)
        if cur == cells:
            return p, states
        states.append(cur)
    return None, states


def analyze_oscillator(cells: set[Cell], states: list[set[Cell]]) -> dict[str, object]:
    p = len(states)
    stator = set.intersection(*states)
    ever = set.union(*states)
    rotor = ever - stator

    # Decompose g0 into static still-life islands vs active core
    g0 = states[0]
    comps0 = components(g0)
    still_cats = [c for c in comps0 if step(c) == c]
    active_cats = []
    for c in still_cats:
        halo = {(x + dx, y + dy) for x, y in c for dx in (-1, 0, 1) for dy in (-1, 0, 1)} - c
        if any((not c.issubset(s)) or (not halo.isdisjoint(s)) for s in states):
            active_cats.append(c)

    # Measure spark protrusion: cells that appear for <= 2 ticks outside stator bbox
    # or at maximum L_inf distance from stator
    if stator:
        sxs = [x for x, _ in stator]
        sys = [y for _, y in stator]
        sminx, smaxx, sminy, smaxy = min(sxs), max(sxs), min(sys), max(sys)
        max_prot = 0
        for c in rotor:
            dx = max(0, sminx - c[0], c[0] - smaxx)
            dy = max(0, sminy - c[1], c[1] - smaxy)
            max_prot = max(max_prot, dx + dy)
    else:
        max_prot = 2

    # Count isolated spark cells (cells in rotor whose phase-existence is brief, <= 2 ticks)
    live_counts: dict[Cell, int] = {}
    for s in states:
        for c in s:
            live_counts[c] = live_counts.get(c, 0) + 1
    brief_sparks = sum(1 for c in rotor if live_counts.get(c, 0) <= max(1, p // 4))

    w, h = bbox(ever)
    return {
        "period": p,
        "pop": len(g0),
        "w": w,
        "h": h,
        "stator": len(stator),
        "rotor": len(rotor),
        "active_cats": len(active_cats),
        "cat_sizes": sorted(len(c) for c in active_cats),
        "max_prot": max_prot,
        "brief_sparks": brief_sparks,
    }


def extract_suboscillator(cells: set[Cell], target_p: int) -> set[Cell] | None:
    """Try removing connected components of cells to isolate a sub-oscillator of period target_p."""
    comps = components(cells, radius=2)
    n = len(comps)
    # Try single components and pairs/complements
    for mask in range(1, 1 << min(n, 10)):
        sub: set[Cell] = set()
        for i in range(min(n, 10)):
            if (mask >> i) & 1:
                sub |= comps[i]
        p, _ = true_period(sub, max_p=target_p + 1)
        if p == target_p:
            return sub
    # Also try radius-1 components
    comps1 = components(cells, radius=1)
    if len(comps1) <= 12:
        for mask in range(1, 1 << len(comps1)):
            sub = set()
            for i in range(len(comps1)):
                if (mask >> i) & 1:
                    sub |= comps1[i]
            p, _ = true_period(sub, max_p=target_p + 1)
            if p == target_p:
                return sub
    return None


def normalize_cells(cells: set[Cell]) -> list[tuple[int, int]]:
    mx = min(x for x, _ in cells)
    my = min(y for _, y in cells)
    return sorted((x - mx, y - my) for x, y in cells)


def main() -> None:
    omni = json.loads((RLES_DIR / "omniperiodicity_rles.json").read_text())
    cat = json.loads((RLES_DIR / "catagolue_oscillators.json").read_text())

    # Deduplicate by normalized canonical cell set across all phases
    seen_hashes: set[tuple[int, tuple[tuple[int, int], ...]]] = set()
    catalog: list[dict[str, object]] = []

    def add_pattern(name: str, source: str, cells: set[Cell], max_p: int = 60) -> None:
        p, states = true_period(cells, max_p=max_p)
        if p is None or p <= 1:
            return
        # Canonical key = min normalized state across all phases
        key_state = min(tuple(normalize_cells(s)) for s in states)
        key = (p, key_state)
        if key in seen_hashes:
            return
        seen_hashes.add(key)
        info = analyze_oscillator(cells, states)
        info["name"] = name
        info["source"] = source
        info["cells"] = normalize_cells(cells)
        catalog.append(info)

    # 1. Load omniperiodicity patterns
    by_name = {d["name"]: d for d in omni}
    for d in omni:
        if d["period"] is not None and 2 <= d["period"] <= 52:
            add_pattern(d["name"], "omni", parse_rle(d["rle"]), max_p=55)

    # Extract 44P7.2 (p7) and unix (p6) from (p42) unix on 44P7.2 / (p21) jam on 44P7.2
    for parent_name, sub_name, tp in [
        ("(p42) unix on 44P7.2", "unix_extracted", 6),
        ("(p21) jam on 44P7.2", "44P7.2_extracted", 7),
    ]:
        if parent_name in by_name:
            sub = extract_suboscillator(parse_rle(by_name[parent_name]["rle"]), tp)
            if sub:
                add_pattern(sub_name, "omni_extracted", sub, max_p=tp + 1)
                print(f"[OK] Extracted {sub_name} (p={tp}, pop={len(sub)}) from {parent_name}")

    # Also add our verified local sparkers & Eater1-QBS
    extras = [
        ("caterer", "2bo$o3b4o$o3bo$o$3bo$b2o!"),
        ("fumarole", "3b2o$bo4bo$bo4bo$bo4bo$2bo2bo$obo2bobo$2o4b2o!"),
        ("clock", "2bo$2o$2b2o$bo!"),
        ("toad", "b3o$3o!"),
        ("beacon", "2o$2o$2b2o$2b2o!"),
        ("bipole", "2o$obo$$2bobo$3b2o!"),
        ("eater1_qbs", "2o$bo$bobo9bo$2b2o9bobo$14bobo$14bo2bo$14bobo$13bobo4b2o$13bo6bobo$22bo$22b2o!"),
    ]
    for name, rle in extras:
        add_pattern(name, "local", parse_rle(rle), max_p=40)

    # 2. Load Catagolue oscillators (verify every single one!)
    cat_verified = 0
    for pk, entries in cat.items():
        p_exp = int(pk[1:])
        for idx, e in enumerate(entries):
            cells = parse_rle(e["rle"])
            p, _ = true_period(cells, max_p=p_exp + 1)
            if p == p_exp:
                add_pattern(f"cat_{e['apgcode']}", "catagolue", cells, max_p=p_exp + 1)
                cat_verified += 1
    print(f"Verified {cat_verified} Catagolue oscillators; total unique catalog = {len(catalog)}")

    # Print summary of target period oscillators (p in {14..23, 25..43})
    print("\n=== TARGET HASSLERS & OSCILLATORS (p in {14..23, 29, 31, 34, 37, 38}) ===")
    target_ps = {14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 29, 30, 31, 34, 37, 38}
    targets = [x for x in catalog if x["period"] in target_ps]
    targets.sort(key=lambda x: (x["period"], -x["active_cats"], -x["rotor"]))
    for x in targets:
        if x["period"] in {14, 15} and x["source"] == "catagolue" and x["active_cats"] == 0 and x["rotor"] < 40:
            continue
        print(
            f"  p={x['period']:2d} | {x['name'][:34]:34s} | {x['w']:2d}x{x['h']:<2d} | "
            f"pop={x['pop']:3d} | rot={x['rotor']:3d} | cats={x['active_cats']} {x['cat_sizes']}"
        )

    # Print top sparkers for periods 2..9, 14, 15, 16
    print("\n=== TOP SPARKERS (p <= 9, compact & protruding) ===")
    for sp in [2, 3, 4, 5, 6, 7, 8, 9]:
        cands = [
            x
            for x in catalog
            if x["period"] == sp and max(x["w"], x["h"]) <= 22 and x["pop"] <= 60
        ]
        cands.sort(key=lambda x: (-x["max_prot"], -x["brief_sparks"], x["pop"]))
        print(f"  p={sp}: {len(cands)} compact candidates; top 5:")
        for x in cands[:5]:
            print(
                f"    {x['name'][:34]:34s} | {x['w']:2d}x{x['h']:<2d} | pop={x['pop']:2d} | "
                f"prot={x['max_prot']} | sparks={x['brief_sparks']}"
            )

    # Save full verified catalog for C++ engine
    (RLES_DIR / "verified_catalog.json").write_text(json.dumps(catalog))
    print(f"\nWrote verified_catalog.json ({len(catalog)} entries)")


if __name__ == "__main__":
    main()
