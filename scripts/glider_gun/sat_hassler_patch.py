"""Fixed Local-Window Hassler-Patch SAT with zero collar overlap & live positive-control test.

Takes a verified period-p hassler H and a removed active catalyst C_i on H's outer
perimeter, places a compact local synthesis window extending OUTWARD into empty
space (asserting 0 live cells of H in the glider exit collar!), clamps the inward
boundary to H's exact periodic trajectory H_states[t], and asks CaDiCaL 1.9.5 to
synthesize ANY arbitrary still-life catalyst patch (or period-p local mechanism)
that keeps the inward hassler intact while emitting a period-p glider outward.
"""

from __future__ import annotations

import json
import multiprocessing as mp
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

sys.path.insert(0, "scripts/glider_gun")
from life_sat import (
    CNFBuilder,
    LifeSATConfig,
    _sat_worker,
    cells_to_rle,
    encode_b3s23_from_SM,
    encode_sum_cap5,
    encode_triplet_unary,
    solve_config,
    step_set,
)
from sat_gun_synth import glider_stream_periodic, verify_infinite_gun
from verify_conduits import parse_rle


def self_test_on_p22_gun() -> None:
    """Positive control: clamp the bottom p22 hassler + exit collar of our 45x21 p22 gun,
    and verify that the local interaction window around the spark collision is SAT!"""
    rle = (
        "18b2o$19bo$19bobo13b3o$20b2o3bo8bo3bo$24bob2o6bo4bo$23bo4bo6b2obo$"
        "24bo3bo8bo3b2o$25b3o13bobo$43bo$43b2o$$2o$bo7bo$bobo14b2o$2b2o12b2o2bo$"
        "6b3o7b2ob2o$6b2ob2o7b3o$6bo2b2o12b2o$7b2o14bobo$17bo7bo$25b2o!"
    )
    G0 = parse_rle(rle)
    P = 22
    # Warm up 1 period so glider #1 is present in exact periodic steady state
    cur = G0
    for _ in range(P):
        cur = step_set(cur)
    Gs = [cur]
    for _ in range(P - 1):
        cur = step_set(cur)
        Gs.append(cur)

    # Crop a 10x10 window right over the spark-synthesis zone (x in [16..25], y in [5..14])
    wx0, wy0, W, H = 16, 5, 10, 10
    fixed: dict[tuple[int, int, int], bool] = {}
    skip_tr: set[tuple[int, int, int]] = set()
    for t in range(P):
        gt = Gs[t]
        for ly in range(-1, H + 1):
            for lx in range(-1, W + 1):
                gx, gy = wx0 + lx, wy0 + ly
                if lx <= 0 or ly <= 0 or lx >= W - 1 or ly >= H - 1:
                    fixed[(t, lx, ly)] = (gx, gy) in gt
                    if lx < 0 or ly < 0 or lx >= W or ly >= H:
                        skip_tr.add((t, lx, ly))

    cfg = LifeSATConfig(
        w=W, h=H, period=P, symmetry="C1", fixed=fixed, skip_transition=skip_tr,
        enforce_true_period=False, require_nonempty=False,
    )
    status, cells, dt = solve_config(cfg, timeout_sec=10.0)
    assert status == "SAT", f"Positive control on p22 gun window FAILED: {status}"
    print(f"[SELF-TEST] p22 gun 10x10 spark-synthesis window -> {status} in {dt:.3f}s")


def run_outward_patch_job(
    job: tuple[str, int, list[list[int]], list[list[int]], int, int, int, bool, float]
) -> dict[str, object]:
    """Place a 14x14 window extending OUTWARD from a perimeter catalyst so the glider
    collar sits strictly in empty space (0 live cells of H in collar!)."""
    label, p, h_cells_list, cat_cells_list, dir_x, dir_y, ph, still_ring, timeout = job
    H0 = {(c[0], c[1]) for c in h_cells_list}
    cat = {(c[0], c[1]) for c in cat_cells_list}

    Hs = [H0]
    cur = H0
    for _ in range(p - 1):
        cur = step_set(cur)
        Hs.append(cur)
    H_ever = set().union(*Hs)

    # Anchor window so catalyst sits 3 cells from the INWARD edge, leaving ~10 cells of
    # completely empty outward space toward the corner (dir_x, dir_y)!
    cat_xs = [x for x, _ in cat]
    cat_ys = [y for _, y in cat]
    W, H = 14, 14
    if dir_x > 0:
        wx0 = min(cat_xs) - 3
    else:
        wx0 = max(cat_xs) + 3 - (W - 1)
    if dir_y > 0:
        wy0 = min(cat_ys) - 3
    else:
        wy0 = max(cat_ys) + 3 - (H - 1)

    # Launch glider origin UPSTREAM of the collar (6 cells inward!) so the periodic stream
    # is 100% continuous and B3/S23-consistent across t = p-1 -> 0 inside the entire collar!
    cx_col = (W - 5) if dir_x > 0 else 4
    cy_col = (H - 5) if dir_y > 0 else 4
    ox = cx_col - 8 * dir_x
    oy = cy_col - 8 * dir_y
    stream = glider_stream_periodic(p, ox, oy, phase_shift=ph, dx_sign=dir_x, dy_sign=dir_y, n_copies=8)

    # Check zero clash between intact H_ever and the outward glider collar!
    collar_cells = set()
    for ly in range(-1, H + 1):
        for lx in range(-1, W + 1):
            near_x = (lx >= W - 4) if dir_x > 0 else (lx <= 3)
            near_y = (ly >= H - 4) if dir_y > 0 else (ly <= 3)
            on_diag = abs(dir_x * (lx - cx_col) - dir_y * (ly - cy_col)) <= 3
            if near_x and near_y and on_diag:
                collar_cells.add((lx, ly))

    clash = sum(1 for (lx, ly) in collar_cells if (wx0 + lx, wy0 + ly) in H_ever)
    if clash > 0:
        return {"label": label, "period": p, "status": "SKIP_CLASH", "dt": 0.0, "clash": clash}

    fixed: dict[tuple[int, int, int], bool] = {}
    skip_tr: set[tuple[int, int, int]] = set()
    for t in range(p):
        ht = Hs[t]
        st = stream[t]
        for ly in range(-1, H + 1):
            for lx in range(-1, W + 1):
                gx, gy = wx0 + lx, wy0 + ly
                in_outer_rim = (lx < 0 or ly < 0 or lx >= W or ly >= H)
                if (lx, ly) in collar_cells:
                    fixed[(t, lx, ly)] = (lx, ly) in st
                    if in_outer_rim or lx == 0 or ly == 0 or lx == W - 1 or ly == H - 1:
                        skip_tr.add((t, lx, ly))
                elif in_outer_rim or lx == 0 or ly == 0 or lx == W - 1 or ly == H - 1:
                    fixed[(t, lx, ly)] = (gx, gy) in ht
                    if in_outer_rim:
                        skip_tr.add((t, lx, ly))

    cfg = LifeSATConfig(
        w=W, h=H, period=p, symmetry="C1", fixed=fixed, skip_transition=skip_tr,
        enforce_true_period=False, require_nonempty=False,
    )
    status, local_cells, dt = solve_config(cfg, timeout_sec=timeout, solver_name="cadical195")
    res: dict[str, object] = {"label": label, "period": p, "status": status, "dt": round(dt, 2)}
    if status == "SAT" and local_cells is not None:
        glued = {c for c in H0 if not (wx0 <= c[0] < wx0 + W and wy0 <= c[1] < wy0 + H)}
        for lx, ly in local_cells:
            glued.add((wx0 + lx, wy0 + ly))
        ok, gpp = verify_infinite_gun(glued, p)
        res["verified_gun"] = ok
        res["gliders_per_p"] = gpp
        res["rle"] = cells_to_rle(glued)
    return res


def main() -> None:
    self_test_on_p22_gun()

    lib_lines = pathlib.Path("scripts/glider_gun/rles/engine_library.txt").read_text().splitlines()
    idx = 0
    nt = int(lib_lines[idx].split()[1])
    idx += 1
    wanted_ps = {16, 18, 19, 21, 22, 23, 25}
    jobs = []
    for _ in range(nt):
        parts = lib_lines[idx].split()
        idx += 1
        name, p, ncells, ncats = parts[1], int(parts[2]), int(parts[3]), int(parts[4])
        h_cells = [[int(a) for a in pair.split(",")] for pair in lib_lines[idx].split()]
        idx += 1
        cats = []
        for _ in range(ncats):
            cparts = lib_lines[idx].split()
            idx += 1
            cats.append([[int(a) for a in pair.split(",")] for pair in cparts[2:]])
        if p not in wanted_ps or not cats:
            continue
        hcx = sum(c[0] for c in h_cells) / len(h_cells)
        hcy = sum(c[1] for c in h_cells) / len(h_cells)
        # Pick the most peripheral catalyst (farthest from hassler centroid)
        best_ci = max(
            range(len(cats)),
            key=lambda i: (
                abs(sum(c[0] for c in cats[i]) / len(cats[i]) - hcx)
                + abs(sum(c[1] for c in cats[i]) / len(cats[i]) - hcy)
            ),
        )
        cat = cats[best_ci]
        ccx = sum(c[0] for c in cat) / len(cat)
        ccy = sum(c[1] for c in cat) / len(cat)
        dx = 1 if ccx >= hcx else -1
        dy = 1 if ccy >= hcy else -1
        for ph in (0, p // 2):
            jobs.append((f"{name[:20]}_p{p}_c{best_ci}_ph{ph}", p, h_cells, cat, dx, dy, ph, False, 15.0))

    print(f"Launching {len(jobs)} zero-clash outward Hassler-Patch SAT jobs...", flush=True)
    t0 = time.monotonic()
    hits = []
    results = []
    with ProcessPoolExecutor(max_workers=10, mp_context=mp.get_context("fork")) as ex:
        futs = [ex.submit(run_outward_patch_job, j) for j in jobs]
        for f in as_completed(futs):
            r = f.result()
            results.append(r)
            extra = ""
            if r["status"] == "SAT":
                extra = f" | VERIFIED_GUN={r.get('verified_gun')} gpp={r.get('gliders_per_p')}"
                if r.get("verified_gun"):
                    hits.append(r)
            print(f"[{r['status']:10s}] {r['label']:34s} (p={r['period']:2d}) {r['dt']:5.1f}s{extra}", flush=True)

    out = pathlib.Path("scripts/glider_gun/rles/sat_hassler_patch_results.json")
    out.write_text(json.dumps({"hits": hits, "results": results}, indent=2))
    print(f"\nDone in {time.monotonic()-t0:.1f}s | Verified SAT guns: {len(hits)} / {len(results)}")
    for h in hits:
        print(f"\n=== VERIFIED SAT GUN: {h['label']} ===")
        print(h["rle"])


if __name__ == "__main__":
    main()
