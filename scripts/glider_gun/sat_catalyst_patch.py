"""Milestone 1 of Problem 3: Catalyst-Restricted Local-Window Hassler-Patch SAT.

Extends scripts/glider_gun/sat_hassler_patch.py by restricting cells outside a
narrow reaction channel around the perturbed hassler catalyst to be period-1
(still-life catalysts: x[t, lx, ly] == x[0, lx, ly] for all t in 0..p-1).
This cuts ~3000 free time-varying variables down to ~250-400 variables, making
outward glider-ejection synthesis tractable for prime and tight composite
periods (18, 19, 21, 22, 23) from our verified engine library.
"""

from __future__ import annotations

import pathlib
import sys
import time
from pysat.solvers import Cadical195

sys.path.insert(0, "scripts/glider_gun")
from life_sat import (
    CNFBuilder,
    cells_to_rle,
    encode_b3s23_from_SM,
    encode_sum_cap5,
    encode_triplet_unary,
    step_set,
)
from sat_gun_synth import glider_stream_periodic, verify_infinite_gun


def solve_catalyst_restricted_patch(
    label: str,
    p: int,
    h_cells: list[list[int]],
    cat_cells: list[list[int]],
    dir_x: int,
    dir_y: int,
    ph: int,
    channel_half_width: int = 2,
    timeout_sec: float = 12.0,
) -> dict[str, object]:
    """Synthesize a period-1 catalyst patch outside a narrow diagonal reaction
    channel connecting the active hassler region to the outward glider exit collar."""
    t0 = time.perf_counter()
    H0 = {(c[0], c[1]) for c in h_cells}
    cat = {(c[0], c[1]) for c in cat_cells}

    Hs = [H0]
    cur = H0
    for _ in range(p - 1):
        cur = step_set(cur)
        Hs.append(cur)
    H_ever = set().union(*Hs)

    cat_xs = [x for x, _ in cat]
    cat_ys = [y for _, y in cat]
    W, H = 14, 14
    wx0 = (min(cat_xs) - 3) if dir_x > 0 else (max(cat_xs) + 3 - (W - 1))
    wy0 = (min(cat_ys) - 3) if dir_y > 0 else (max(cat_ys) + 3 - (H - 1))

    cx_col = (W - 5) if dir_x > 0 else 4
    cy_col = (H - 5) if dir_y > 0 else 4
    ox = cx_col - 8 * dir_x
    oy = cy_col - 8 * dir_y
    stream = glider_stream_periodic(
        p, ox, oy, phase_shift=ph, dx_sign=dir_x, dy_sign=dir_y, n_copies=8
    )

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
        return {"label": label, "period": p, "status": "SKIP_CLASH", "dt": 0.0}

    # Reaction channel: cells near the diagonal from catalyst centroid to exit collar,
    # PLUS cells adjacent to H_ever that actively vary over time in Hs.
    h_varying = {
        c
        for c in H_ever
        if not all(c in Hs[t] for t in range(p))
    }
    in_channel: set[tuple[int, int]] = set()
    for ly in range(1, H - 1):
        for lx in range(1, W - 1):
            gx, gy = wx0 + lx, wy0 + ly
            # On diagonal corridor from catalyst to collar OR within Chebyshev dist 2 of H's rotor
            on_corridor = abs(dir_x * (lx - cx_col) - dir_y * (ly - cy_col)) <= channel_half_width
            near_rotor = any(
                (gx + dx, gy + dy) in h_varying
                for dx in range(-2, 3)
                for dy in range(-2, 3)
            )
            if on_corridor or near_rotor:
                in_channel.add((lx, ly))

    cnf = CNFBuilder()
    vmap: dict[tuple[int, int, int], int | bool] = {}
    static_vars: dict[tuple[int, int], int] = {}
    n_free_static = 0
    n_free_dyn = 0

    for ly in range(-1, H + 1):
        for lx in range(-1, W + 1):
            gx, gy = wx0 + lx, wy0 + ly
            in_outer_rim = lx < 0 or ly < 0 or lx >= W or ly >= H
            on_border = lx == 0 or ly == 0 or lx == W - 1 or ly == H - 1
            if (lx, ly) in collar_cells:
                for t in range(p):
                    vmap[(t, lx, ly)] = (lx, ly) in stream[t]
            elif in_outer_rim or on_border:
                for t in range(p):
                    vmap[(t, lx, ly)] = (gx, gy) in Hs[t]
            elif (lx, ly) in in_channel:
                n_free_dyn += p
                for t in range(p):
                    vmap[(t, lx, ly)] = cnf.new_var()
            else:
                # Period-1 still-life catalyst cell! Single variable shared across all t!
                v = cnf.new_var()
                static_vars[(lx, ly)] = v
                n_free_static += 1
                for t in range(p):
                    vmap[(t, lx, ly)] = v

    # Encode B3/S23 transitions on all interior cells (excluding outer rim and collar borders)
    for t in range(p):
        col_cache: dict[tuple[int, int], tuple[int | bool, int | bool, int | bool]] = {}

        def get_col(cx: int, cy: int) -> tuple[int | bool, int | bool, int | bool]:
            key = (cx, cy)
            if key not in col_cache:
                col_cache[key] = encode_triplet_unary(
                    cnf, vmap[(t, cx, cy - 1)], vmap[(t, cx, cy)], vmap[(t, cx, cy + 1)]
                )
            return col_cache[key]

        for ly in range(0, H):
            for lx in range(0, W):
                on_border = lx == 0 or ly == 0 or lx == W - 1 or ly == H - 1
                if (lx, ly) in collar_cells and on_border:
                    continue
                L = get_col(lx - 1, ly)
                M = get_col(lx, ly)
                R = get_col(lx + 1, ly)
                S = encode_sum_cap5(cnf, L, R)
                encode_b3s23_from_SM(cnf, S, M, vmap[(t, lx, ly)], vmap[((t + 1) % p, lx, ly)])

    # Solve with clean multiprocessing timeout
    import multiprocessing as mp

    def _run(clauses: list[list[int]], q: mp.Queue) -> None:
        with Cadical195(bootstrap_with=clauses) as solver:
            if solver.solve():
                q.put(("SAT", solver.get_model()))
            else:
                q.put(("UNSAT", None))

    ctx = mp.get_context("fork")
    q = ctx.Queue()
    proc = ctx.Process(target=_run, args=(cnf.clauses, q))
    proc.start()
    proc.join(timeout_sec)
    dt = time.perf_counter() - t0
    if proc.is_alive():
        proc.terminate()
        proc.join()
        return {
            "label": label,
            "period": p,
            "status": "TIMEOUT",
            "dt": round(dt, 2),
            "dyn_vars": n_free_dyn,
            "stat_vars": n_free_static,
        }
    st, model_list = q.get()
    res: dict[str, object] = {
        "label": label,
        "period": p,
        "status": st,
        "dt": round(dt, 2),
        "dyn_vars": n_free_dyn,
        "stat_vars": n_free_static,
    }
    if st == "SAT" and model_list is not None:
        model = set(model_list)
        glued = {c for c in H0 if not (wx0 <= c[0] < wx0 + W and wy0 <= c[1] < wy0 + H)}
        for ly in range(H):
            for lx in range(W):
                val = vmap[(0, lx, ly)]
                alive = val if isinstance(val, bool) else (int(val) in model)
                if alive:
                    glued.add((wx0 + lx, wy0 + ly))
        ok, gpp = verify_infinite_gun(glued, p)
        res["verified_gun"] = ok
        res["gliders_per_p"] = gpp
        res["rle"] = cells_to_rle(glued)
    return res


def main() -> None:
    lib_path = pathlib.Path("scripts/glider_gun/rles/engine_library.txt")
    if not lib_path.exists():
        print("Engine library not found; skipping.")
        return
    lib_lines = lib_path.read_text().splitlines()
    idx = 0
    nt = int(lib_lines[idx].split()[1])
    idx += 1
    wanted_ps = {17, 18, 19, 21, 23}
    targets = []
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
        if p in wanted_ps and cats:
            targets.append((name, p, h_cells, cats))

    print(f"Loaded {len(targets)} hasslers for periods {sorted(wanted_ps)}", flush=True)
    # Test top 2 hasslers per period across 2 phases with narrow channel_half_width=1 (ultra-compact!)
    seen_p: dict[int, int] = {}
    counts = {"SAT": 0, "UNSAT": 0, "TIMEOUT": 0, "SKIP_CLASH": 0}
    for name, p, h_cells, cats in targets:
        if seen_p.get(p, 0) >= 2:
            continue
        seen_p[p] = seen_p.get(p, 0) + 1
        hcx = sum(c[0] for c in h_cells) / len(h_cells)
        hcy = sum(c[1] for c in h_cells) / len(h_cells)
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
            res = solve_catalyst_restricted_patch(
                f"{name}_ph{ph}", p, h_cells, cat, dx, dy, ph, channel_half_width=1, timeout_sec=8.0
            )
            st = str(res["status"])
            counts[st] = counts.get(st, 0) + 1
            print(
                f"  p={p:2d} {name:20s} ph={ph:2d}: {st:10s} dt={res['dt']:5.2f}s "
                f"dyn={res.get('dyn_vars','-')} stat={res.get('stat_vars','-')}"
                + (f" GUN={res.get('verified_gun')} gpp={res.get('gliders_per_p')}" if st == "SAT" else ""),
                flush=True,
            )
    print(f"Summary: {counts}")


if __name__ == "__main__":
    main()
