"""Attack on Conjecture 1: Conway's superstable configurations in Game of Life.

1. Exhaustively verifies the N=1 (T=1) and N=3 (T=2, universal all-1s ring)
   demolition theorems.
2. Analyzes N=5 (16,777,216 patches with live center) via CEGAR SAT (CaDiCaL):
   checks whether every 5x5 patch can be killed at center c=(0,0) by the
   earliest light-cone tick T=3, or by T=4, and extracts either a universal
   finite arsenal of exterior demolition patterns or a T-immune fortress patch!
"""

from __future__ import annotations

import sys
import time
from pysat.solvers import Cadical195

sys.path.insert(0, "scripts/glider_gun")
from life_sat import CNFBuilder, encode_b3s23_from_SM, encode_sum_cap5, encode_triplet_unary


def step_grid_dict(alive: set[tuple[int, int]], lo: int, hi: int) -> set[tuple[int, int]]:
    """Advance B3/S23 by 1 step, keeping cells in [lo, hi]^2."""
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


def verify_n3_universal_ring() -> None:
    """Verify that the single all-1s 5x5 ring kills ALL 256 3x3 patches at t<=2."""
    ring = {
        (x, y)
        for x in range(-2, 3)
        for y in range(-2, 3)
        if max(abs(x), abs(y)) == 2
    }
    others = [(x, y) for x in range(-1, 2) for y in range(-1, 2) if (x, y) != (0, 0)]
    max_kill_t = 0
    for mask in range(1 << 8):
        alive = {(0, 0)} | ring
        for i, cell in enumerate(others):
            if (mask >> i) & 1:
                alive.add(cell)
        # Step to t=1 (valid on [-1,1]^2) and t=2 (valid at (0,0))
        s1 = step_grid_dict(alive, -1, 1)
        if (0, 0) not in s1:
            max_kill_t = max(max_kill_t, 1)
            continue
        s2 = step_grid_dict(s1, 0, 0)
        assert (0, 0) not in s2, f"Patch mask={mask} survived t=2!"
        max_kill_t = max(max_kill_t, 2)
    print(f"[N=3 VERIFIED] All 256 patches with live center killed by all-1s ring in <= {max_kill_t} ticks.")


def encode_cone_step(
    cnf: CNFBuilder,
    grid_t: dict[tuple[int, int], int | bool],
    grid_next: dict[tuple[int, int], int | bool],
    coords_next: list[tuple[int, int]],
) -> None:
    """Encode B3/S23 transitions from grid_t into grid_next for all coords_next."""
    # Precompute vertical 3-sums for needed (x, y)
    # For cell (x,y), need columns x-1, x, x+1 at rows y-1, y, y+1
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


def find_killer_exterior(
    r: int, T: int, patch: dict[tuple[int, int], bool]
) -> dict[tuple[int, int], bool] | None:
    """Inner SAT: given fixed patch on [-r, r]^2, find exterior on [-T, T]^2 \\ [-r, r]^2
    that makes center (0,0) DEAD at some tick t in [1, T]. Returns None if immune!"""
    cnf = CNFBuilder()
    grids: list[dict[tuple[int, int], int | bool]] = []
    # At tick t, we only need cells in [-(T-t), T-t]^2!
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
    grids.append(g0)

    for t in range(1, T + 1):
        rad = T - t
        gt: dict[tuple[int, int], int | bool] = {}
        coords = [(x, y) for x in range(-rad, rad + 1) for y in range(-rad, rad + 1)]
        for c in coords:
            gt[c] = cnf.new_var()
        encode_cone_step(cnf, grids[-1], gt, coords)
        grids.append(gt)

    # Require center (0,0) dies at some tick t in 1..T: OR_{t=1..T} (not grids[t][(0,0)])
    cnf.add_filtered([-(int(grids[t][(0, 0)])) for t in range(1, T + 1)])

    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        if not solver.solve():
            return None
        model = set(solver.get_model())
        return {c: (v in model) for c, v in ext_vars.items()}


def simulate_patch_under_ext(
    r: int, T: int, patch: dict[tuple[int, int], bool], ext: dict[tuple[int, int], bool]
) -> int | None:
    """Return first tick t in 1..T where (0,0) is dead, or None if alive through T."""
    alive = {c for c, val in patch.items() if val} | {c for c, val in ext.items() if val}
    for t in range(1, T + 1):
        rad = T - t
        alive = step_grid_dict(alive, -rad, rad)
        if (0, 0) not in alive:
            return t
    return None


def cegar_superstable_box(r: int, T: int, max_iters: int = 80) -> None:
    """CEGAR loop for N = 2r+1 box at horizon T:
    Outer solver maintains symbolic patch P on [-r, r]^2 with P[(0,0)]=True,
    and requires P to keep (0,0) alive for t=1..T against every discovered exterior E_k."""
    t0 = time.perf_counter()
    N = 2 * r + 1
    outer_cnf = CNFBuilder()
    p_vars: dict[tuple[int, int], int | bool] = {}
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            if (x, y) == (0, 0):
                p_vars[(0, 0)] = True
            else:
                p_vars[(x, y)] = outer_cnf.new_var()

    # Seed with 3 natural exteriors: all-0, all-1, checkerboard
    seed_exts: list[dict[tuple[int, int], bool]] = []
    ext_coords = [
        (x, y)
        for x in range(-T, T + 1)
        for y in range(-T, T + 1)
        if max(abs(x), abs(y)) > r
    ]
    seed_exts.append({c: False for c in ext_coords})
    seed_exts.append({c: True for c in ext_coords})
    seed_exts.append({c: ((c[0] + c[1]) % 2 == 0) for c in ext_coords})

    outer_solver = Cadical195()
    added_clauses = 0

    def add_exterior_constraint(ext: dict[tuple[int, int], bool]) -> None:
        nonlocal added_clauses
        # Encode forward cone of P + ext; force center (0,0) alive at t=1..T
        g0: dict[tuple[int, int], int | bool] = {}
        for x in range(-T, T + 1):
            for y in range(-T, T + 1):
                if abs(x) <= r and abs(y) <= r:
                    g0[(x, y)] = p_vars[(x, y)]
                else:
                    g0[(x, y)] = ext[(x, y)]
        grids = [g0]
        for t in range(1, T + 1):
            rad = T - t
            gt: dict[tuple[int, int], int | bool] = {}
            coords = [(x, y) for x in range(-rad, rad + 1) for y in range(-rad, rad + 1)]
            for c in coords:
                if c == (0, 0):
                    gt[c] = True  # Force survival at center!
                else:
                    gt[c] = outer_cnf.new_var()
            encode_cone_step(outer_cnf, grids[-1], gt, coords)
            grids.append(gt)
        for cl in outer_cnf.clauses[added_clauses:]:
            outer_solver.add_clause(cl)
        added_clauses = len(outer_cnf.clauses)

    for ext in seed_exts:
        add_exterior_constraint(ext)

    arsenal: list[dict[tuple[int, int], bool]] = list(seed_exts)
    for it in range(1, max_iters + 1):
        sat = outer_solver.solve()
        if not sat:
            dt = time.perf_counter() - t0
            print(
                f"[N={N}, T={T} PROVED KILLED!] UNSAT after {it-1} CEGAR rounds "
                f"({len(arsenal)} universal exteriors) in {dt:.2f}s!"
            )
            outer_solver.delete()
            return
        model = set(outer_solver.get_model())
        patch: dict[tuple[int, int], bool] = {
            c: (True if v is True else (int(v) in model)) for c, v in p_vars.items()
        }
        killer = find_killer_exterior(r, T, patch)
        if killer is None:
            dt = time.perf_counter() - t0
            print(
                f"[N={N}, T={T} FORTRESS FOUND!] Patch survives EVERY exterior through t={T} "
                f"(found at round {it} in {dt:.2f}s):"
            )
            for y in range(-r, r + 1):
                row = "".join("O" if patch[(x, y)] else "." for x in range(-r, r + 1))
                print(f"  {row}")
            outer_solver.delete()
            return
        kill_t = simulate_patch_under_ext(r, T, patch, killer)
        assert kill_t is not None and kill_t <= T
        arsenal.append(killer)
        add_exterior_constraint(killer)
        if it % 5 == 0 or it <= 5:
            print(
                f"  [N={N}, T={T}] round {it:2d}: candidate killed at t={kill_t}, "
                f"arsenal={len(arsenal)}, outer_vars={outer_cnf.nvars}, dt={time.perf_counter()-t0:.2f}s"
            )

    dt = time.perf_counter() - t0
    print(f"[N={N}, T={T}] Hit max_iters={max_iters} in {dt:.2f}s (arsenal={len(arsenal)}).")
    outer_solver.delete()


def main() -> None:
    verify_n3_universal_ring()
    print("\n--- Testing N=3 at T=2 via CEGAR (sanity check) ---")
    cegar_superstable_box(r=1, T=2, max_iters=10)
    print("\n--- Attacking N=5 at T=3 (earliest light-cone tick) ---")
    cegar_superstable_box(r=2, T=3, max_iters=100)
    print("\n--- Attacking N=7 at T=4 (earliest light-cone tick for 7x7!) ---")
    cegar_superstable_box(r=3, T=4, max_iters=40)


if __name__ == "__main__":
    main()
