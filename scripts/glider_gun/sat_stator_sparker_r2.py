"""Round 2 Stator-Ring CDCL SAT hunter: wider/taller rotor boxes + clear_rows=1 for p=6,7,8,9,14..23."""

from __future__ import annotations

import json
import multiprocessing as mp
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

sys.path.insert(0, "scripts/glider_gun")
from sat_stator_sparker import measure_prot, solve_stator_ring_sparker
from life_sat import cells_to_rle, verify_oscillator

OUT_PATH = pathlib.Path("scripts/glider_gun/rles/sat_stator_sparkers_r2.json")


def run_job(job: tuple[str, int, int, int, str, tuple[int, int, int, int], str, int, float]) -> dict[str, object]:
    label, p, w, h, sym, rbox, stype, crows, to = job
    status, cells, dt = solve_stator_ring_sparker(w, h, p, sym, rbox, stype, crows, to)
    res: dict[str, object] = {"label": label, "period": p, "status": status, "dt": round(dt, 2)}
    if status == "SAT" and cells:
        ok = verify_oscillator(cells, p)
        bb, prot, rot = measure_prot(cells, p)
        res["verified"] = ok
        res["bbox"] = bb
        res["pop"] = len(cells)
        res["prot"] = prot
        res["rotor"] = rot
        res["rle"] = cells_to_rle(cells)
        res["cells"] = sorted([list(c) for c in cells])
    return res


def main() -> None:
    jobs = [
        # Period 6: clear_rows=1 (y=0 spark, y=1 in rotor!) + wider D2_v & C1 rotors
        ("p6_dot_c1r_D2v_13x10", 6, 13, 10, "D2_v", (3, 1, 9, 6), "dot", 1, 25.0),
        ("p6_dom_c1r_D2v_14x10", 6, 14, 10, "D2_v", (3, 1, 10, 6), "domino", 1, 25.0),
        ("p6_dot_c1r_D2v_15x11", 6, 15, 11, "D2_v", (3, 1, 11, 7), "dot", 1, 25.0),
        ("p6_dom_c1r_D2v_16x11", 6, 16, 11, "D2_v", (3, 1, 12, 7), "domino", 1, 25.0),
        ("p6_dot_c1r_C1_11x10", 6, 11, 10, "C1", (2, 1, 8, 6), "dot", 1, 25.0),
        ("p6_dom_c1r_C1_12x10", 6, 12, 10, "C1", (2, 1, 9, 6), "domino", 1, 25.0),
        ("p6_dot_c2r_D2v_15x12_r9x7", 6, 15, 12, "D2_v", (3, 2, 11, 8), "dot", 2, 25.0),
        ("p6_dom_c2r_D2v_16x12_r10x7", 6, 16, 12, "D2_v", (3, 2, 12, 8), "domino", 2, 25.0),
        # Period 7: clear_rows=1 + wider/taller D2_v & C1 rotors (targeting p=21 = 3x7 & p=14 = 2x7!)
        ("p7_dot_c1r_D2v_13x10", 7, 13, 10, "D2_v", (3, 1, 9, 6), "dot", 1, 30.0),
        ("p7_dom_c1r_D2v_14x10", 7, 14, 10, "D2_v", (3, 1, 10, 6), "domino", 1, 30.0),
        ("p7_dot_c1r_D2v_15x11", 7, 15, 11, "D2_v", (3, 1, 11, 7), "dot", 1, 30.0),
        ("p7_dom_c1r_D2v_16x11", 7, 16, 11, "D2_v", (3, 1, 12, 7), "domino", 1, 30.0),
        ("p7_dot_c1r_C1_11x10", 7, 11, 10, "C1", (2, 1, 8, 6), "dot", 1, 30.0),
        ("p7_dom_c1r_C1_12x10", 7, 12, 10, "C1", (2, 1, 9, 6), "domino", 1, 30.0),
        ("p7_dot_c2r_D2v_15x12_r9x7", 7, 15, 12, "D2_v", (3, 2, 11, 8), "dot", 2, 30.0),
        ("p7_dom_c2r_D2v_16x12_r10x7", 7, 16, 12, "D2_v", (3, 2, 12, 8), "domino", 2, 30.0),
        # Period 8: clear_rows=1 (targeting p=16, 24)
        ("p8_dot_c1r_D2v_13x10", 8, 13, 10, "D2_v", (3, 1, 9, 6), "dot", 1, 25.0),
        ("p8_dom_c1r_D2v_14x10", 8, 14, 10, "D2_v", (3, 1, 10, 6), "domino", 1, 25.0),
        # Period 9: clear_rows=1 + taller Snacker-like D2_v rotors (targeting p=18 = 2x9 = lcm(6,9)!)
        ("p9_dot_c1r_D2v_13x11", 9, 13, 11, "D2_v", (3, 1, 9, 7), "dot", 1, 30.0),
        ("p9_dom_c1r_D2v_14x11", 9, 14, 11, "D2_v", (3, 1, 10, 7), "domino", 1, 30.0),
        ("p9_dot_c1r_D2v_15x12", 9, 15, 12, "D2_v", (3, 1, 11, 8), "dot", 1, 30.0),
        ("p9_dom_c1r_D2v_16x12", 9, 16, 12, "D2_v", (3, 1, 12, 8), "domino", 1, 30.0),
        ("p9_dot_c1r_D2v_11x16_tall", 9, 11, 16, "D2_v", (3, 1, 7, 12), "dot", 1, 30.0),
        ("p9_dom_c1r_D2v_12x16_tall", 9, 12, 16, "D2_v", (3, 1, 8, 12), "domino", 1, 30.0),
        # Period 14, 15, 16, 17, 18, 19, 21, 23: compact Stator-Ring protruding sparkers!
        ("p14_dom_c1r_D2v_12x11", 14, 12, 11, "D2_v", (2, 1, 9, 7), "domino", 1, 30.0),
        ("p15_dot_c1r_D2v_13x11", 15, 13, 11, "D2_v", (3, 1, 9, 7), "dot", 1, 30.0),
        ("p17_dot_c1r_D2v_13x11", 17, 13, 11, "D2_v", (3, 1, 9, 7), "dot", 1, 30.0),
        ("p18_dom_c1r_D2v_14x11", 18, 14, 11, "D2_v", (3, 1, 10, 7), "domino", 1, 30.0),
        ("p19_dot_c1r_D2v_13x11", 19, 13, 11, "D2_v", (3, 1, 9, 7), "dot", 1, 30.0),
        ("p21_dot_c1r_D2v_13x11", 21, 13, 11, "D2_v", (3, 1, 9, 7), "dot", 1, 30.0),
    ]

    print(f"Launching {len(jobs)} Round-2 Stator-Ring SAT jobs across 10 workers...", flush=True)
    t0 = time.monotonic()
    hits = []
    results = []
    with ProcessPoolExecutor(max_workers=10, mp_context=mp.get_context("fork")) as ex:
        futs = [ex.submit(run_job, j) for j in jobs]
        for f in as_completed(futs):
            r = f.result()
            results.append(r)
            extra = ""
            if r["status"] == "SAT":
                extra = f" | VERIFIED={r['verified']} | {r['bbox']} pop={r['pop']} prot={r['prot']} rot={r['rotor']}"
                if r["verified"]:
                    hits.append(r)
            print(f"[{r['status']:7s}] {r['label']:28s} (p={r['period']:2d}) {r['dt']:5.1f}s{extra}", flush=True)

    OUT_PATH.write_text(json.dumps({"hits": hits, "results": results}, indent=2))
    print(f"\nDone in {time.monotonic()-t0:.1f}s | Verified SAT protruding sparkers: {len(hits)} / {len(jobs)}")
    for h in hits:
        print(f"\n=== {h['label']} (p={h['period']}, {h['bbox']}, pop={h['pop']}, prot={h['prot']}) ===")
        print(h["rle"])


if __name__ == "__main__":
    main()
