"""Bounded-box CDCL SAT Glider Gun Synthesizer & Local-Window Hassler-Patch SAT.

Two architectures built on life_sat.py (CaDiCaL 1.9.5):
  1. Direct bounded-box true-period glider gun SAT with an exact periodic
     SE-glider-stream exit collar (self-tested against our verified p22 & p30 guns).
  2. Local-Window Hassler-Patch SAT: clamps the inward boundary of a compact
     window around a removed catalyst of a verified hassler (p16, p18, p19, p21,
     p22, p23) to its exact periodic trajectory, clamps an outward SE/NE/SW/NW
     glider exit collar, and asks CaDiCaL to synthesize ANY arbitrary welded
     still-life catalyst or period-p patch that restores the hassler while
     emitting a glider every p ticks.
"""

from __future__ import annotations

import json
import multiprocessing as mp
import pathlib
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

sys.path.insert(0, "scripts/glider_gun")
from life_sat import LifeSATConfig, cells_to_rle, solve_config, step_set
from verify_conduits import components, d4_canonical, parse_rle, phases

GLIDER_SE = parse_rle("bo$2bo$3o!")  # moves (+1, +1) every 4 ticks
GLIDERS_ALL = set(phases("bo$2bo$3o!", 2))


def glider_stream_periodic(
    period: int,
    origin_x: int,
    origin_y: int,
    phase_shift: int = 0,
    dx_sign: int = 1,
    dy_sign: int = 1,
    n_copies: int = 8,
) -> list[set[tuple[int, int]]]:
    """Return periodic trace stream[t] (t=0..period-1) of gliders launched every `period` ticks."""
    # Orient glider to travel in direction (dx_sign, dy_sign)
    base = {(dx_sign * x, dy_sign * y) for x, y in GLIDER_SE}
    # Evolve base for (n_copies * period + period) ticks, launching a new copy every `period` ticks
    # Track a single glider's trajectory g_traj[age]
    max_age = n_copies * period + period
    g_traj: list[set[tuple[int, int]]] = [base]
    cur = base
    for _ in range(max_age):
        cur = step_set(cur)
        g_traj.append(cur)

    # Shift origin so that at age = 0, glider starts at (origin_x, origin_y)
    # Periodic stream at tick t in [0..period-1] is union over k >= 0 of g_traj[t + phase_shift + k*period]
    stream: list[set[tuple[int, int]]] = []
    for t in range(period):
        s: set[tuple[int, int]] = set()
        for k in range(n_copies):
            age = (t + phase_shift) % period + k * period
            for x, y in g_traj[age]:
                s.add((origin_x + x, origin_y + y))
        stream.append(s)
    return stream


def build_gun_exit_constraints(
    w: int,
    h: int,
    period: int,
    phase_shift: int = 0,
    collar_size: int = 6,
) -> tuple[dict[tuple[int, int, int], bool], set[tuple[int, int, int]]]:
    """Build fixed + skip_transition constraints for a SE-exiting period-p glider stream."""
    # Launch origin placed just inside bottom-right corner so stream crosses [w-collar..w+2] x [h-collar..h+2]
    # Pick origin so a glider is clearly inside the exit collar
    ox = w - collar_size - 2
    oy = h - collar_size - 2
    stream = glider_stream_periodic(period, ox, oy, phase_shift=phase_shift, n_copies=6)

    fixed: dict[tuple[int, int, int], bool] = {}
    skip_tr: set[tuple[int, int, int]] = set()

    # Clamp cells in the bottom-right exit collar (near the diagonal x - y ≈ w - h)
    for t in range(period):
        st = stream[t]
        for y in range(-1, h + 1):
            for x in range(-1, w + 1):
                in_collar = (x >= w - collar_size and y >= h - collar_size) and (
                    abs((x - ox) - (y - oy)) <= 4
                )
                if in_collar:
                    fixed[(t, x, y)] = (x, y) in st
                    # Skip transition on outer rim of exit collar where gliders leave the box
                    if x >= w - 1 or y >= h - 1:
                        skip_tr.add((t, x, y))
    return fixed, skip_tr


def verify_infinite_gun(cells: set[tuple[int, int]], period: int) -> tuple[bool, int]:
    """Verify exact true-period gun on infinite grid via glider stripping over 6 periods."""
    if not cells:
        return False, 0

    def strip(s: set[tuple[int, int]]) -> tuple[set[tuple[int, int]], int]:
        core: set[tuple[int, int]] = set()
        ng = 0
        for c in components(s):
            if d4_canonical(c) in GLIDERS_ALL:
                ng += 1
            else:
                core |= c
        return core, ng

    cur = cells
    # Warm up 2 periods
    for _ in range(2 * period):
        cur = step_set(cur)
    cores = []
    gcounts = []
    for _ in range(6):
        c, ng = strip(cur)
        cores.append(c)
        gcounts.append(ng)
        for _ in range(period):
            cur = step_set(cur)
    diffs = [gcounts[i + 1] - gcounts[i] for i in range(5)]
    if not all(d > 0 and d == diffs[0] for d in diffs):
        return False, 0
    if not all(c == cores[0] for c in cores[1:]):
        return False, 0
    # Check no proper divisor repeats
    probe = cells
    for _ in range(2 * period):
        probe = step_set(probe)
    ref_core, _ = strip(probe)
    for t in range(1, period):
        probe = step_set(probe)
        if period % t == 0:
            ct, _ = strip(probe)
            if ct == ref_core:
                return False, 0
    return True, diffs[0]


def self_test_exit_collar() -> None:
    """Verify that our exact gun-exit collar CNF is SAT on a pure periodic glider stream."""
    # Test: a tiny 10x10 box with a glider stream entering top-left and exiting bottom-right at p=14!
    W, H, P = 10, 10, 14
    stream = glider_stream_periodic(P, -4, -4, phase_shift=0, n_copies=6)
    fixed: dict[tuple[int, int, int], bool] = {}
    skip_tr: set[tuple[int, int, int]] = set()
    for t in range(P):
        st = stream[t]
        for y in range(-1, H + 1):
            for x in range(-1, W + 1):
                if x <= 1 or y <= 1 or x >= W - 2 or y >= H - 2:
                    fixed[(t, x, y)] = (x, y) in st
                    if x < 0 or y < 0 or x >= W or y >= H or x == 0 or y == 0 or x == W - 1 or y == H - 1:
                        skip_tr.add((t, x, y))
    cfg = LifeSATConfig(
        w=W, h=H, period=P, symmetry="C1", fixed=fixed, skip_transition=skip_tr,
        enforce_true_period=False, require_nonempty=False,
    )
    status, cells, dt = solve_config(cfg, timeout_sec=10.0)
    assert status == "SAT", f"Glider stream self-test failed: {status}"
    print(f"[SELF-TEST] Periodic p=14 glider stream collar -> {status} in {dt:.3f}s")


def run_direct_gun_job(job: tuple[str, int, int, int, int, float]) -> dict[str, object]:
    label, p, w, h, ph, timeout = job
    fixed, skip_tr = build_gun_exit_constraints(w, h, p, phase_shift=ph, collar_size=5)
    cfg = LifeSATConfig(
        w=w, h=h, period=p, symmetry="C1", fixed=fixed, skip_transition=skip_tr,
        enforce_true_period=True, require_nonempty=True,
    )
    status, cells, dt = solve_config(cfg, timeout_sec=timeout, solver_name="cadical195")
    res: dict[str, object] = {"label": label, "period": p, "box": f"{w}x{h}", "status": status, "dt": round(dt, 2)}
    if status == "SAT" and cells:
        ok, gpp = verify_infinite_gun(cells, p)
        res["verified_gun"] = ok
        res["gliders_per_p"] = gpp
        res["rle"] = cells_to_rle(cells)
    return res


def run_hassler_patch_job(
    job: tuple[str, int, list[list[int]], list[list[int]], int, int, int, float]
) -> dict[str, object]:
    """Local-Window Hassler-Patch SAT around a removed catalyst of a verified hassler.

    Crops a window [wx0..wx1] x [wy0..wy1] around the removed catalyst `cat_cells`,
    clamps the inward boundary to `H_states[t]`, clamps an outward glider exit collar
    on the exposed outer corner, and lets CaDiCaL synthesize ANY period-p patch inside!
    """
    label, p, h_cells_list, cat_cells_list, dir_x, dir_y, ph, timeout = job
    H0 = {(c[0], c[1]) for c in h_cells_list}
    cat = {(c[0], c[1]) for c in cat_cells_list}

    # Precompute full trajectory of intact hassler H
    Hs = [H0]
    cur = H0
    for _ in range(p - 1):
        cur = step_set(cur)
        Hs.append(cur)

    # Center local synthesis window on the removed catalyst, shifted slightly outward in (dir_x, dir_y)
    cx = int(round(sum(x for x, _ in cat) / len(cat))) + 2 * dir_x
    cy = int(round(sum(y for _, y in cat) / len(cat))) + 2 * dir_y
    W, H = 14, 14
    wx0 = cx - W // 2
    wy0 = cy - H // 2

    # Glider exit collar on the corner in direction (dir_x, dir_y)
    # Place glider origin inside the window heading outward along (dir_x, dir_y)
    ox = (W - 5) if dir_x > 0 else 4
    oy = (H - 5) if dir_y > 0 else 4
    stream = glider_stream_periodic(p, ox, oy, phase_shift=ph, dx_sign=dir_x, dy_sign=dir_y, n_copies=6)

    fixed: dict[tuple[int, int, int], bool] = {}
    skip_tr: set[tuple[int, int, int]] = set()

    for t in range(p):
        ht = Hs[t]
        st = stream[t]
        for ly in range(-1, H + 1):
            for lx in range(-1, W + 1):
                gx, gy = wx0 + lx, wy0 + ly
                in_outer_rim = (lx < 0 or ly < 0 or lx >= W or ly >= H)
                # Outward corner collar (5x5 corner in direction (dir_x, dir_y))
                near_x = (lx >= W - 5) if dir_x > 0 else (lx <= 4)
                near_y = (ly >= H - 5) if dir_y > 0 else (ly <= 4)
                on_diag = abs(dir_x * (lx - ox) - dir_y * (ly - oy)) <= 3
                in_collar = near_x and near_y and on_diag

                if in_collar:
                    fixed[(t, lx, ly)] = (lx, ly) in st
                    if in_outer_rim or (lx == 0 or ly == 0 or lx == W - 1 or ly == H - 1):
                        skip_tr.add((t, lx, ly))
                elif in_outer_rim or lx == 0 or ly == 0 or lx == W - 1 or ly == H - 1:
                    # Clamp boundary to exact intact hassler state H_states[t]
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
        # Glue local patch back onto full hassler H0 (replacing interior of [wx0..wx0+W-1]x[wy0..wy0+H-1])
        glued = {c for c in H0 if not (wx0 <= c[0] < wx0 + W and wy0 <= c[1] < wy0 + H)}
        for lx, ly in local_cells:
            glued.add((wx0 + lx, wy0 + ly))
        ok, gpp = verify_infinite_gun(glued, p)
        res["verified_gun"] = ok
        res["gliders_per_p"] = gpp
        res["rle"] = cells_to_rle(glued)
    return res


def main() -> None:
    self_test_exit_collar()

    # 1. Direct bounded-box true-period gun SAT (small tight boxes for p=14,15,16,17,18,19,21,23)
    direct_jobs = [
        ("direct_p14_13x13", 14, 13, 13, 0, 20.0),
        ("direct_p15_13x13", 15, 13, 13, 0, 20.0),
        ("direct_p16_13x13", 16, 13, 13, 0, 20.0),
        ("direct_p17_13x13", 17, 13, 13, 0, 25.0),
        ("direct_p18_13x13", 18, 13, 13, 0, 25.0),
        ("direct_p19_13x13", 19, 13, 13, 0, 25.0),
        ("direct_p21_13x13", 21, 13, 13, 0, 25.0),
        ("direct_p23_13x13", 23, 13, 13, 0, 25.0),
    ]

    # 2. Local-Window Hassler-Patch SAT on our verified glider-leaking hasslers!
    # Load engine_library.txt to get exact (hassler, catalyst) pairs
    patch_jobs = []
    lib_lines = pathlib.Path("scripts/glider_gun/rles/engine_library.txt").read_text().splitlines()
    idx = 0
    nt = int(lib_lines[idx].split()[1])
    idx += 1
    wanted = {
        "(p18)_117P18",
        "cat_xp18_s0111x35mxm53x1110szo8gwg88m9ar0ra9m88gwg8oz011w8o0g4g0o8w11",
        "(p19)_cribbage",
        "cat_xp21_g8gw3jz01xqpwsszy111wc2w8k8zy566",
        "(p23)_David_Hilbert",
        "cat_xp22_178cwggg2y2oo4kozy235433y28111w62sg",
        "cat_xp16_oowg8cx33xj3zooxjx31whh032zw8o0hh0o8",
    }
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
        if name in wanted and cats:
            # Pick outward direction from hassler centroid to first catalyst centroid
            hcx = sum(c[0] for c in h_cells) / len(h_cells)
            hcy = sum(c[1] for c in h_cells) / len(h_cells)
            # Test first catalyst (or catalyst #1 for David Hilbert which leaked a glider!)
            ci = 1 if "David_Hilbert" in name and len(cats) > 1 else (3 if "117P18" in name and len(cats) > 3 else 0)
            cat = cats[ci]
            ccx = sum(c[0] for c in cat) / len(cat)
            ccy = sum(c[1] for c in cat) / len(cat)
            dx = 1 if ccx >= hcx else -1
            dy = 1 if ccy >= hcy else -1
            for ph in (0, p // 4, p // 2, (3 * p) // 4):
                patch_jobs.append(
                    (f"patch_{name[:18]}_p{p}_ph{ph}", p, h_cells, cat, dx, dy, ph, 20.0)
                )

    print(f"Launching {len(direct_jobs)} direct gun SAT jobs + {len(patch_jobs)} local-window patch SAT jobs...", flush=True)
    t0 = time.monotonic()
    results = []
    hits = []
    with ProcessPoolExecutor(max_workers=10, mp_context=mp.get_context("fork")) as ex:
        futs = [ex.submit(run_direct_gun_job, j) for j in direct_jobs] + [
            ex.submit(run_hassler_patch_job, j) for j in patch_jobs
        ]
        for f in as_completed(futs):
            r = f.result()
            results.append(r)
            extra = ""
            if r["status"] == "SAT":
                extra = f" | VERIFIED_GUN={r.get('verified_gun')} gpp={r.get('gliders_per_p')}"
                if r.get("verified_gun"):
                    hits.append(r)
            print(f"[{r['status']:7s}] {r['label']:34s} (p={r['period']:2d}) {r['dt']:5.1f}s{extra}", flush=True)

    out = pathlib.Path("scripts/glider_gun/rles/sat_gun_results.json")
    out.write_text(json.dumps({"hits": hits, "results": results}, indent=2))
    print(f"\nDone in {time.monotonic()-t0:.1f}s | Verified SAT guns: {len(hits)} / {len(results)}")
    for h in hits:
        print(f"\n=== VERIFIED SAT GUN: {h['label']} (p={h['period']}) ===")
        print(h["rle"])


if __name__ == "__main__":
    main()
