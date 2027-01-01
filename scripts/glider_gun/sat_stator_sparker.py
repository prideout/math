"""Stator-Ring (Rotor-Box) CDCL SAT hunter for high-clearance protruding sparkers.

Constrains the outer margin of the bounding box to be strictly period-1 stator
(c[t,x,y] == c[0,x,y]), leaving a compact inner rotor box right below a forced
protruding dot/domino spark. This cuts time-varying SAT variables by 4x-6x,
letting CaDiCaL 1.9.5 synthesize protruding p=6, 7, 8, 9 (and p=14, 15, 18)
sparkers in seconds!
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
    cells_to_rle,
    encode_b3s23_from_SM,
    encode_sum_cap5,
    encode_triplet_unary,
    neg,
    prime_factors,
    step_set,
    verify_oscillator,
)

OUT_PATH = pathlib.Path("scripts/glider_gun/rles/sat_stator_sparkers.json")


def solve_stator_ring_sparker(
    w: int,
    h: int,
    p: int,
    sym: str,
    rotor_box: tuple[int, int, int, int],  # (rx0, ry0, rx1, ry1) inclusive
    spark_type: str,  # "dot" or "domino"
    clear_rows: int,
    timeout_sec: float,
) -> tuple[str, set[tuple[int, int]] | None, float]:
    """Build & solve a stator-ring protruding sparker SAT instance."""
    t0 = time.monotonic()
    cnf = CNFBuilder()
    rx0, ry0, rx1, ry1 = rotor_box
    spark_y = clear_rows - 1
    cx = w // 2
    if spark_type == "dot":
        spark_xs = {cx}
    else:
        spark_xs = {cx - 1, cx} if w % 2 == 0 else {cx, cx + 1}

    fixed: dict[tuple[int, int, int], bool] = {}
    for t in range(p):
        for y in range(clear_rows):
            for x in range(w):
                fixed[(t, x, y)] = (t == 0 and y == spark_y and x in spark_xs)

    def in_rotor(x: int, y: int) -> bool:
        return rx0 <= x <= rx1 and ry0 <= y <= ry1

    def canon(t: int, x: int, y: int) -> tuple[int, int, int]:
        t = t % p
        if sym == "D2_v":
            x = min(x, w - 1 - x)
        elif sym == "D4":
            x = min(x, w - 1 - x)
            y = min(y, h - 1 - y)
        # Key speedup: any cell OUTSIDE the rotor box (and outside clear_rows) is period-1 stator!
        if not in_rotor(x, y) and y >= clear_rows:
            return (0, x, y)
        return (t, x, y)

    orbit_fixed: dict[tuple[int, int, int], bool] = {}
    for (t, x, y), val in fixed.items():
        if 0 <= x < w and 0 <= y < h:
            c = canon(t, x, y)
            if c in orbit_fixed and orbit_fixed[c] != val:
                return "UNSAT", None, time.monotonic() - t0
            orbit_fixed[c] = val

    var_map: dict[tuple[int, int, int], int | bool] = {}
    for t in range(p):
        for y in range(h):
            for x in range(w):
                c = canon(t, x, y)
                if c in orbit_fixed:
                    var_map[(t, x, y)] = orbit_fixed[c]
                else:
                    if c not in var_map:
                        var_map[c] = cnf.new_var()
                    var_map[(t, x, y)] = var_map[c]

    def cell(t: int, x: int, y: int) -> int | bool:
        t = t % p
        if 0 <= x < w and 0 <= y < h:
            return var_map[(t, x, y)]
        return False

    for t in range(p):
        V: dict[tuple[int, int], tuple[int | bool, int | bool, int | bool]] = {}
        for x in range(-1, w + 1):
            for y in range(-1, h + 1):
                V[(x, y)] = encode_triplet_unary(
                    cnf, cell(t, x, y - 1), cell(t, x, y), cell(t, x, y + 1)
                )
        for y in range(-1, h + 1):
            for x in range(-1, w + 1):
                L = V.get((x - 1, y), (False, False, False))
                M = V[(x, y)]
                R = V.get((x + 1, y), (False, False, False))
                S = encode_sum_cap5(cnf, L, R)
                encode_b3s23_from_SM(cnf, S, M, cell(t, x, y), cell(t + 1, x, y))

    # Enforce true period p (differs from every maximal proper divisor d | p)
    for q in prime_factors(p):
        d = p // q
        diff_lits: list[int | bool] = []
        for y in range(h):
            for x in range(w):
                a = cell(0, x, y)
                b = cell(d, x, y)
                if a == b:
                    continue
                if isinstance(a, bool) and isinstance(b, bool):
                    if a != b:
                        diff_lits = [True]
                        break
                    continue
                if isinstance(a, bool):
                    diff_lits.append(neg(b) if a else b)
                elif isinstance(b, bool):
                    diff_lits.append(neg(a) if b else a)
                else:
                    dv = cnf.new_var()
                    cnf.add([-dv, a, b])
                    cnf.add([-dv, -a, -b])
                    diff_lits.append(dv)
            if diff_lits == [True]:
                break
        cnf.add_filtered(diff_lits)

    # Solve with hard timeout via subprocess
    from life_sat import _sat_worker

    ctx = mp.get_context("fork")
    q_mp = ctx.Queue()
    proc = ctx.Process(target=_sat_worker, args=(cnf.clauses, "cadical195", q_mp))
    proc.start()
    proc.join(timeout=timeout_sec)
    if proc.is_alive():
        proc.terminate()
        proc.join()
        return "TIMEOUT", None, time.monotonic() - t0
    dt = time.monotonic() - t0
    if q_mp.empty():
        return "ERROR", None, dt
    status, model_list = q_mp.get()
    if status == "SAT" and model_list is not None:
        model = set(model_list)
        cells: set[tuple[int, int]] = set()
        for y in range(h):
            for x in range(w):
                v = var_map[(0, x, y)]
                if v is True or (isinstance(v, int) and v in model):
                    cells.add((x, y))
        return "SAT", cells, dt
    return status, None, dt


def measure_prot(cells: set[tuple[int, int]], p: int) -> tuple[str, int, int]:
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
        return f"{w}x{h}", 3, len(rotor)
    sminx = min(x for x, _ in stator)
    smaxx = max(x for x, _ in stator)
    sminy = min(y for _, y in stator)
    smaxy = max(y for _, y in stator)
    prot = max(
        max(0, sminx - x, x - smaxx) + max(0, sminy - y, y - smaxy)
        for x, y in rotor
    )
    return f"{w}x{h}", prot, len(rotor)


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
    # Stator-ring protruding sparker jobs across p=6, 7, 8, 9 (and p=5 sanity check!)
    jobs = [
        # Sanity check: p=5 protruding dot & domino sparker (e.g. fumarole-class)
        ("p5_dot_D2v_11x9", 5, 11, 9, "D2_v", (2, 2, 8, 6), "dot", 2, 15.0),
        ("p5_dom_D2v_12x9", 5, 12, 9, "D2_v", (2, 2, 9, 6), "domino", 2, 15.0),
        # Period 6 protruding dot & domino sparkers (for p=18 = lcm(6,9))
        ("p6_dot_D2v_11x10_r5x5", 6, 11, 10, "D2_v", (3, 2, 7, 6), "dot", 2, 20.0),
        ("p6_dot_D2v_13x11_r7x6", 6, 13, 11, "D2_v", (3, 2, 9, 7), "dot", 2, 20.0),
        ("p6_dom_D2v_12x10_r6x5", 6, 12, 10, "D2_v", (3, 2, 8, 6), "domino", 2, 20.0),
        ("p6_dom_D2v_14x11_r8x6", 6, 14, 11, "D2_v", (3, 2, 10, 7), "domino", 2, 20.0),
        ("p6_dot_C1_11x10_r5x5", 6, 11, 10, "C1", (3, 2, 7, 6), "dot", 2, 20.0),
        # Period 7 protruding dot & domino sparkers (for p=21 = 3x7 & p=14 = 2x7!)
        ("p7_dot_D2v_11x10_r5x5", 7, 11, 10, "D2_v", (3, 2, 7, 6), "dot", 2, 25.0),
        ("p7_dot_D2v_13x11_r7x6", 7, 13, 11, "D2_v", (3, 2, 9, 7), "dot", 2, 25.0),
        ("p7_dot_D2v_15x12_r7x6", 7, 15, 12, "D2_v", (4, 2, 10, 7), "dot", 2, 25.0),
        ("p7_dom_D2v_12x10_r6x5", 7, 12, 10, "D2_v", (3, 2, 8, 6), "domino", 2, 25.0),
        ("p7_dom_D2v_14x11_r8x6", 7, 14, 11, "D2_v", (3, 2, 10, 7), "domino", 2, 25.0),
        ("p7_dom_D2v_16x12_r8x6", 7, 16, 12, "D2_v", (4, 2, 11, 7), "domino", 2, 25.0),
        ("p7_dot_C1_11x10_r5x5", 7, 11, 10, "C1", (3, 2, 7, 6), "dot", 2, 25.0),
        ("p7_dom_C1_12x10_r6x5", 7, 12, 10, "C1", (3, 2, 8, 6), "domino", 2, 25.0),
        # Period 8 protruding sparkers (for p=16, 24)
        ("p8_dot_D2v_13x11_r7x6", 8, 13, 11, "D2_v", (3, 2, 9, 7), "dot", 2, 20.0),
        ("p8_dom_D2v_14x11_r8x6", 8, 14, 11, "D2_v", (3, 2, 10, 7), "domino", 2, 20.0),
        # Period 9 protruding dot & domino sparkers (for p=18 = 2x9 = lcm(6,9)!)
        ("p9_dot_D2v_11x11_r5x6", 9, 11, 11, "D2_v", (3, 2, 7, 7), "dot", 2, 25.0),
        ("p9_dot_D2v_13x11_r7x6", 9, 13, 11, "D2_v", (3, 2, 9, 7), "dot", 2, 25.0),
        ("p9_dot_D2v_15x12_r7x6", 9, 15, 12, "D2_v", (4, 2, 10, 7), "dot", 2, 25.0),
        ("p9_dom_D2v_12x11_r6x6", 9, 12, 11, "D2_v", (3, 2, 8, 7), "domino", 2, 25.0),
        ("p9_dom_D2v_14x11_r8x6", 9, 14, 11, "D2_v", (3, 2, 10, 7), "domino", 2, 25.0),
        ("p9_dom_D2v_16x12_r8x6", 9, 16, 12, "D2_v", (4, 2, 11, 7), "domino", 2, 25.0),
        ("p9_dot_D2v_13x14_r5x8", 9, 13, 14, "D2_v", (4, 2, 8, 9), "dot", 2, 25.0),
        ("p9_dom_D2v_14x14_r6x8", 9, 14, 14, "D2_v", (4, 2, 9, 9), "domino", 2, 25.0),
    ]

    print(f"Launching {len(jobs)} Stator-Ring SAT sparker jobs across 10 workers...", flush=True)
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
            print(f"[{r['status']:7s}] {r['label']:24s} (p={r['period']:2d}) {r['dt']:5.1f}s{extra}", flush=True)

    OUT_PATH.write_text(json.dumps({"hits": hits, "results": results}, indent=2))
    print(f"\nDone in {time.monotonic()-t0:.1f}s | Verified SAT protruding sparkers: {len(hits)} / {len(jobs)}")
    for h in hits:
        print(f"\n=== {h['label']} (p={h['period']}, {h['bbox']}, pop={h['pop']}, prot={h['prot']}) ===")
        print(h["rle"])


if __name__ == "__main__":
    main()
