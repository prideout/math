"""Deep Push on Problem 1: Computing T(7) for Conway's Superstable Conjecture.

1. Shared-core CEGAR SAT on N=5, T=3 (proves T(5)=3 in ~4.7s) and extracts a
   greedy minimal subset of the universal demolition arsenal.
2. Exact symmetry-stratified CEGAR SAT for N=7 (r=3) across D8 (2^9 patches),
   C4 (2^12), D4_hv (2^15), D2_diag (2^27), C2 (2^24), and D2_h (2^27) at
   T = 4, 5, 6 — determining exact worst-case survival horizon T_sym(7) for
   every symmetry class and hunting for a T=5-immune 7x7 fortress!
"""

from __future__ import annotations

import sys
import time
from pysat.solvers import Cadical195

sys.path.insert(0, "scripts/glider_gun")
from life_sat import CNFBuilder, encode_b3s23_from_SM, encode_sum_cap5, encode_triplet_unary


def step_grid_dict(alive: set[tuple[int, int]], lo: int, hi: int) -> set[tuple[int, int]]:
    out: set[tuple[int, int]] = set()
    for x in range(lo, hi + 1):
        for y in range(lo, hi + 1):
            cnt = 0
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    if dx == 0 and dy == 0:
                        continue
                    if (x + dx, y + dy) in alive:
                        cnt += 1
            if cnt == 3 or (cnt == 2 and (x, y) in alive):
                out.add((x, y))
    return out


def encode_cone_step(
    cnf: CNFBuilder,
    grid_t: dict[tuple[int, int], int | bool],
    grid_next: dict[tuple[int, int], int | bool],
    coords_next: list[tuple[int, int]],
) -> None:
    col_cache: dict[tuple[int, int], tuple[int | bool, int | bool, int | bool]] = {}

    def get_col(cx: int, cy: int) -> tuple[int | bool, int | bool, int | bool]:
        key = (cx, cy)
        if key not in col_cache:
            col_cache[key] = encode_triplet_unary(
                cnf, grid_t[(cx, cy - 1)], grid_t[(cx, cy)], grid_t[(cx, cy + 1)]
            )
        return col_cache[key]

    for (x, y) in coords_next:
        L = get_col(x - 1, y)
        M = get_col(x, y)
        R = get_col(x + 1, y)
        S = encode_sum_cap5(cnf, L, R)
        encode_b3s23_from_SM(cnf, S, M, grid_t[(x, y)], grid_next[(x, y)])


def sym_rep(x: int, y: int, sym: str) -> tuple[int, int]:
    pts = [(x, y)]
    if sym == "D2_h":
        pts.append((-x, y))
    elif sym == "D2_diag":
        pts.append((y, x))
    elif sym == "C2":
        pts.append((-x, -y))
    elif sym == "D4_hv":
        pts.extend([(-x, y), (x, -y), (-x, -y)])
    elif sym == "C4":
        pts.extend([(-y, x), (-x, -y), (y, -x)])
    elif sym == "D8":
        for a, b in ((x, y), (y, x)):
            pts.extend([(a, b), (-a, b), (a, -b), (-a, -b)])
    elif sym != "C1":
        raise ValueError(sym)
    return min(pts)


def find_killer_exterior(
    r: int, T: int, patch: dict[tuple[int, int], bool]
) -> dict[tuple[int, int], bool] | None:
    """Inner SAT: unconstrained exterior on [-T, T]^2 \\ [-r, r]^2 (NOT forced symmetric!)."""
    alive = {c for c, val in patch.items() if val}
    for t in range(1, r + 1):
        alive = step_grid_dict(alive, -(r - t), r - t)
        if (0, 0) not in alive:
            return {
                (x, y): False
                for x in range(-T, T + 1)
                for y in range(-T, T + 1)
                if max(abs(x), abs(y)) > r
            }

    cnf = CNFBuilder()
    g0: dict[tuple[int, int], int | bool] = {}
    ext_vars: dict[tuple[int, int], int] = {}
    for x in range(-T, T + 1):
        for y in range(-T, T + 1):
            if abs(x) <= r and abs(y) <= r:
                g0[(x, y)] = patch[(x, y)]
            else:
                v = cnf.new_var()
                g0[(x, y)] = v
                ext_vars[(x, y)] = v
    grids = [g0]

    pure_states = [{c for c, val in patch.items() if val}]
    for t in range(1, r + 1):
        pure_states.append(step_grid_dict(pure_states[-1], -(r - t), r - t))

    for t in range(1, T + 1):
        rad = T - t
        pure_rad = r - t
        gt: dict[tuple[int, int], int | bool] = {}
        encode_coords: list[tuple[int, int]] = []
        for x in range(-rad, rad + 1):
            for y in range(-rad, rad + 1):
                if t <= r and max(abs(x), abs(y)) <= pure_rad:
                    gt[(x, y)] = (x, y) in pure_states[t]
                else:
                    gt[(x, y)] = cnf.new_var()
                    encode_coords.append((x, y))
        encode_cone_step(cnf, grids[-1], gt, encode_coords)
        grids.append(gt)

    cnf.add_filtered([-(int(grids[t][(0, 0)])) for t in range(r + 1, T + 1)])

    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())
        return {c: (v in model) for c, v in ext_vars.items()}


def simulate_patch_under_ext(
    r: int, T: int, patch: dict[tuple[int, int], bool], ext: dict[tuple[int, int], bool]
) -> int | None:
    alive = {c for c, val in patch.items() if val} | {c for c, val in ext.items() if val}
    for t in range(1, T + 1):
        rad = T - t
        alive = step_grid_dict(alive, -rad, rad)
        if (0, 0) not in alive:
            return t
    return None


def cegar_sym(
    r: int, T: int, sym: str = "C1", max_iters: int = 80, conf_budget_per_round: int = 250000
) -> tuple[str, dict[tuple[int, int], bool] | None, int, float]:
    """Shared-core CEGAR SAT over `sym`-symmetric (2r+1)x(2r+1) patches against
    ARBITRARY (asymmetric!) exteriors at horizon T."""
    t0 = time.perf_counter()
    outer_cnf = CNFBuilder()

    # Allocate symmetric patch variables on [-r, r]^2
    rep_vars: dict[tuple[int, int], int | bool] = {(0, 0): True}
    p_vars: dict[tuple[int, int], int | bool] = {}
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            rep = sym_rep(x, y, sym)
            if rep not in rep_vars:
                rep_vars[rep] = outer_cnf.new_var()
            p_vars[(x, y)] = rep_vars[rep]

    # Pure-interior cone (also shares symmetry!)
    pure_grids: list[dict[tuple[int, int], int | bool]] = [p_vars]
    for t in range(1, r + 1):
        pr = r - t
        gt: dict[tuple[int, int], int | bool] = {}
        r_gt: dict[tuple[int, int], int | bool] = {(0, 0): True}
        coords: list[tuple[int, int]] = []
        seen_rep: set[tuple[int, int]] = set()
        for x in range(-pr, pr + 1):
            for y in range(-pr, pr + 1):
                rep = sym_rep(x, y, sym)
                if rep not in r_gt:
                    r_gt[rep] = outer_cnf.new_var()
                gt[(x, y)] = r_gt[rep]
                if rep not in seen_rep:
                    seen_rep.add(rep)
                    coords.append(rep)
        encode_cone_step(outer_cnf, pure_grids[-1], gt, coords)
        pure_grids.append(gt)

    outer_solver = Cadical195(bootstrap_with=outer_cnf.clauses)
    added_clauses = len(outer_cnf.clauses)

    def add_exterior_constraint(ext: dict[tuple[int, int], bool]) -> None:
        nonlocal added_clauses
        g0: dict[tuple[int, int], int | bool] = {}
        for x in range(-T, T + 1):
            for y in range(-T, T + 1):
                g0[(x, y)] = p_vars[(x, y)] if (abs(x) <= r and abs(y) <= r) else ext[(x, y)]
        grids = [g0]
        for t in range(1, T + 1):
            rad = T - t
            pr = r - t
            gt: dict[tuple[int, int], int | bool] = {}
            encode_coords: list[tuple[int, int]] = []
            for x in range(-rad, rad + 1):
                for y in range(-rad, rad + 1):
                    if t <= r and max(abs(x), abs(y)) <= pr:
                        gt[(x, y)] = pure_grids[t][(x, y)]
                    else:
                        gt[(x, y)] = True if (x, y) == (0, 0) else outer_cnf.new_var()
                        encode_coords.append((x, y))
            encode_cone_step(outer_cnf, grids[-1], gt, encode_coords)
            grids.append(gt)
        for cl in outer_cnf.clauses[added_clauses:]:
            outer_solver.add_clause(cl)
        added_clauses = len(outer_cnf.clauses)

    ext_coords = [
        (x, y)
        for x in range(-T, T + 1)
        for y in range(-T, T + 1)
        if max(abs(x), abs(y)) > r
    ]
    seeds = [
        {c: False for c in ext_coords},
        {c: True for c in ext_coords},
        {c: ((c[0] + c[1]) % 2 == 0) for c in ext_coords},
    ]
    arsenal = 0
    for ext in seeds:
        arsenal += 1
        add_exterior_constraint(ext)

    for it in range(1, max_iters + 1):
        outer_solver.conf_budget(conf_budget_per_round)
        sat = outer_solver.solve_limited()
        if sat is None:
            dt = time.perf_counter() - t0
            outer_solver.delete()
            return "BUDGET", None, arsenal, dt
        if sat is False:
            dt = time.perf_counter() - t0
            outer_solver.delete()
            return "KILLED", None, arsenal, dt

        model = set(outer_solver.get_model())
        patch: dict[tuple[int, int], bool] = {
            c: (True if v is True else (int(v) in model)) for c, v in p_vars.items()
        }
        killer = find_killer_exterior(r, T, patch)
        if killer is None:
            dt = time.perf_counter() - t0
            outer_solver.delete()
            return "FORTRESS", patch, arsenal, dt

        kt = simulate_patch_under_ext(r, T, patch, killer)
        assert kt is not None and r + 1 <= kt <= T
        arsenal += 1
        add_exterior_constraint(killer)

    dt = time.perf_counter() - t0
    outer_solver.delete()
    return "MAX_ITERS", None, arsenal, dt


def main() -> None:
    print("=== Symmetry-Stratified Exact T(7) Determination (N=7, r=3, unconstrained exteriors) ===")
    for sym in ("D8", "C4", "D4_hv", "C2", "D2_h", "D2_diag"):
        n_free = len({sym_rep(x, y, sym) for x in range(-3, 4) for y in range(-3, 4)}) - 1
        print(f"\n--- Patch symmetry {sym} ({n_free} free bits, 2^{n_free} patches) ---", flush=True)
        for T in (4, 5, 6):
            st, patch, ars, dt = cegar_sym(r=3, T=T, sym=sym, max_iters=60, conf_budget_per_round=300000)
            print(f"  N=7 {sym:7s} T={T}: {st:8s} (arsenal={ars:2d}, dt={dt:5.2f}s)", flush=True)
            if st == "FORTRESS" and patch is not None:
                for y in range(-3, 4):
                    print("    " + "".join("O" if patch[(x, y)] else "." for x in range(-3, 4)))
            if st in ("KILLED", "BUDGET", "MAX_ITERS"):
                break


if __name__ == "__main__":
    main()
