"""Parallel CaDiCaL 1.9.5 SAT hunter for high-clearance protruding sparkers (p=6,7,8,9,14..23)."""

from __future__ import annotations

import json
import multiprocessing as mp
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

sys.path.insert(0, "scripts/glider_gun")
from life_sat import (
    LifeSATConfig,
    cells_to_rle,
    solve_config,
    step_set,
    verify_oscillator,
)

OUT_PATH = pathlib.Path("scripts/glider_gun/rles/sat_sparkers.json")


def measure_protrusion(cells: set[tuple[int, int]], p: int) -> tuple[int, int, int, int]:
    states = [cells]
    cur = cells
    for _ in range(p - 1):
        cur = step_set(cur)
        states.append(cur)
    stator = set.intersection(*states)
    ever = set.union(*states)
    rotor = ever - stator
    w = max(x for x, _ in ever) - min(x for x, _ in ever) + 1
    h = max(y for _, y in ever) - min(y for _, y in ever) + 1
    if not stator:
        return w, h, 3, len(rotor)
    sminx = min(x for x, _ in stator)
    smaxx = max(x for x, _ in stator)
    sminy = min(y for _, y in stator)
    smaxy = max(y for _, y in stator)
    prot = 0
    for x, y in rotor:
        dx = max(0, sminx - x, x - smaxx)
        dy = max(0, sminy - y, y - smaxy)
        prot = max(prot, dx + dy)
    return w, h, prot, len(rotor)


def make_spark_fixed(
    w: int, h: int, p: int, spark_type: str, clear_rows: int = 2
) -> dict[tuple[int, int, int], bool]:
    """Force clean protruding dot or domino spark on row y = clear_rows - 1 at t = 0.
    Rows y < clear_rows are DEAD at all ticks except the spark cell(s) at t = 0.
    """
    fixed: dict[tuple[int, int, int], bool] = {}
    spark_y = clear_rows - 1
    cx = w // 2
    if spark_type == "dot":
        spark_xs = {cx}
    elif spark_type == "domino":
        spark_xs = {cx - 1, cx} if w % 2 == 0 else {cx, cx + 1}
    elif spark_type == "tri":
        spark_xs = {cx - 1, cx, cx + 1}
    else:
        spark_xs = {cx}

    for t in range(p):
        for y in range(clear_rows):
            for x in range(w):
                if t == 0 and y == spark_y and x in spark_xs:
                    fixed[(t, x, y)] = True
                else:
                    fixed[(t, x, y)] = False
    return fixed


def run_one_job(job: tuple[str, int, int, int, str, str, int, float]) -> dict[str, object]:
    label, p, w, h, sym, spark_type, clear_rows, timeout = job
    fixed = make_spark_fixed(w, h, p, spark_type, clear_rows=clear_rows) if spark_type != "none" else {}
    cfg = LifeSATConfig(w=w, h=h, period=p, symmetry=sym, fixed=fixed)
    status, cells, dt = solve_config(cfg, timeout_sec=timeout, solver_name="cadical195")
    res: dict[str, object] = {
        "label": label,
        "period": p,
        "w": w,
        "h": h,
        "sym": sym,
        "spark_type": spark_type,
        "status": status,
        "dt": round(dt, 2),
    }
    if status == "SAT" and cells:
        ok = verify_oscillator(cells, p)
        ew, eh, prot, rot = measure_protrusion(cells, p)
        res["verified"] = ok
        res["pop"] = len(cells)
        res["bbox"] = f"{ew}x{eh}"
        res["prot"] = prot
        res["rotor"] = rot
        res["rle"] = cells_to_rle(cells)
        res["cells"] = sorted([list(c) for c in cells])
    return res


def main() -> None:
    # Curated batch of protruding sparker SAT jobs targeting our exact bottlenecks:
    # p=6, p=7 (for p=21 & p=14), p=9 (for p=18), plus compact symmetric p=14,16,17,18,19,21,23!
    jobs: list[tuple[str, int, int, int, str, str, int, float]] = [
        # Period 6 protruding sparkers (for p=18 = lcm(6,9))
        ("p6_dot_D2v_11x10", 6, 11, 10, "D2_v", "dot", 2, 20.0),
        ("p6_dom_D2v_12x10", 6, 12, 10, "D2_v", "domino", 2, 20.0),
        ("p6_dot_C1_10x9", 6, 10, 9, "C1", "dot", 2, 20.0),
        ("p6_dom_D2v_14x11", 6, 14, 11, "D2_v", "domino", 2, 20.0),
        # Period 7 protruding sparkers (for p=21 = 3x7 & p=14 = 2x7!)
        ("p7_dot_D2v_11x10", 7, 11, 10, "D2_v", "dot", 2, 25.0),
        ("p7_dot_D2v_13x11", 7, 13, 11, "D2_v", "dot", 2, 25.0),
        ("p7_dom_D2v_12x10", 7, 12, 10, "D2_v", "domino", 2, 25.0),
        ("p7_dom_D2v_14x11", 7, 14, 11, "D2_v", "domino", 2, 25.0),
        ("p7_dot_D2v_15x12", 7, 15, 12, "D2_v", "dot", 2, 25.0),
        ("p7_dom_D2v_16x12", 7, 16, 12, "D2_v", "domino", 2, 25.0),
        ("p7_dot_C1_10x10", 7, 10, 10, "C1", "dot", 2, 25.0),
        ("p7_dot_C1_11x11", 7, 11, 11, "C1", "dot", 2, 25.0),
        # Period 9 protruding sparkers (for p=18 = 2x9 = lcm(6,9)!)
        ("p9_dot_D2v_11x11", 9, 11, 11, "D2_v", "dot", 2, 25.0),
        ("p9_dot_D2v_13x12", 9, 13, 12, "D2_v", "dot", 2, 25.0),
        ("p9_dom_D2v_12x11", 9, 12, 11, "D2_v", "domino", 2, 25.0),
        ("p9_dom_D2v_14x12", 9, 14, 12, "D2_v", "domino", 2, 25.0),
        ("p9_dot_D2v_15x13", 9, 15, 13, "D2_v", "dot", 2, 25.0),
        ("p9_dom_D2v_16x13", 9, 16, 13, "D2_v", "domino", 2, 25.0),
        ("p9_dot_D2v_11x14", 9, 11, 14, "D2_v", "dot", 2, 25.0),
        ("p9_dom_D2v_12x14", 9, 12, 14, "D2_v", "domino", 2, 25.0),
        # Period 18 half-period symmetric protruding sparkers / compact oscillators
        ("p18_dot_hfv_13x11", 18, 13, 11, "half_flip_v", "dot", 2, 25.0),
        ("p18_dom_hfv_14x11", 18, 14, 11, "half_flip_v", "domino", 2, 25.0),
        ("p18_none_D4_13x13", 18, 13, 13, "D4", "none", 0, 25.0),
        ("p18_none_D4_15x13", 18, 15, 13, "D4", "none", 0, 25.0),
        # Period 17, 19, 21, 23 compact symmetric probes
        ("p17_none_D4_15x13", 17, 15, 13, "D4", "none", 0, 25.0),
        ("p17_dot_D2v_13x11", 17, 13, 11, "D2_v", "dot", 2, 25.0),
        ("p19_none_D4_15x15", 19, 15, 15, "D4", "none", 0, 25.0),
        ("p21_none_D4_15x15", 21, 15, 15, "D4", "none", 0, 25.0),
        ("p21_dot_D2v_13x12", 21, 13, 12, "D2_v", "dot", 2, 25.0),
        ("p23_none_D4_15x15", 23, 15, 15, "D4", "none", 0, 25.0),
    ]

    print(f"Launching {len(jobs)} parallel CaDiCaL 1.9.5 SAT jobs across 10 workers...", flush=True)
    t0 = time.monotonic()
    hits: list[dict[str, object]] = []
    all_results: list[dict[str, object]] = []

    with ProcessPoolExecutor(max_workers=10, mp_context=mp.get_context("fork")) as ex:
        futs = [ex.submit(run_one_job, j) for j in jobs]
        for f in as_completed(futs):
            r = f.result()
            all_results.append(r)
            tag = f"[{r['status']:7s}]"
            extra = ""
            if r["status"] == "SAT":
                extra = f" | VERIFIED={r['verified']} | {r['bbox']} pop={r['pop']} prot={r['prot']} rot={r['rotor']}"
                if r["verified"]:
                    hits.append(r)
            print(f"{tag} {r['label']:22s} (p={r['period']:2d}) {r['dt']:5.1f}s{extra}", flush=True)

    OUT_PATH.write_text(json.dumps({"hits": hits, "all": all_results}, indent=2))
    print(f"\nDone in {time.monotonic()-t0:.1f}s | SAT verified hits: {len(hits)} / {len(jobs)}")
    for h in hits:
        print(f"\n--- {h['label']} (p={h['period']}, {h['bbox']}, pop={h['pop']}, prot={h['prot']}) ---")
        print(h["rle"])


if __name__ == "__main__":
    main()
