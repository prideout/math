"""Attack on Conjecture 4: Limiting density of random Game of Life.

1. Exact analytical formula for rho_p(1) and its exact maximum over p in (0,1).
2. Exact sparse-soup (p -> 0+) leading coefficient c_t = lim_{p->0} rho_p(t)/p^3
   for all t >= 1 (proved by classifying all 3-cell patterns in Z^2!).
3. Rigorous universal upper bound on rho_p(t) for ALL t >= 1 (and t >= 2) and
   ALL p in (0,1), proved via SAT (CaDiCaL): finds exact M_1(k) = max live cells
   in any k x k window of F({0,1}^{Z^2}), giving rho_p(t) <= M_1(k) / k^2!
4. Finite-torus Bernoulli(p) simulation (256x256, multiple p values) tracking
   rho_p(t) out to t = 2000.
"""

from __future__ import annotations

import math
import sys
import time
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical195

sys.path.insert(0, "scripts/glider_gun")
from life_sat import (
    CNFBuilder,
    encode_b3s23_from_SM,
    encode_sum_cap5,
    encode_triplet_unary,
    step_set,
)


def exact_rho1_analysis() -> None:
    """Exact polynomial rho_p(1) = 28 p^3 (1-p)^5 (3-p) and its maximum."""
    def rho1(p: float) -> float:
        return 28.0 * (p ** 3) * ((1.0 - p) ** 5) * (3.0 - p)

    # Derivative of p^3 (1-p)^5 (3-p) vanishes when:
    # 3(1-p)(3-p) - 5p(3-p) - p(1-p) = 9p^2 - 28p + 9 = 0
    # Wait: let's check algebra:
    # 3(3 - 4p + p^2) - 5(3p - p^2) - (p - p^2) = 9 - 28p + 9p^2 = 0!
    p_star = (28.0 - math.sqrt(28.0 ** 2 - 4 * 9 * 9)) / 18.0
    print("=== 1. Exact Generation-1 Density Polynomial ===")
    print("  rho_p(1) = 56 p^3 (1-p)^5 + 28 p^3 (1-p)^6 = 28 p^3 (1-p)^5 (3 - p)")
    print(f"  rho_(1/2)(1) = 35/128 = {rho1(0.5):.7f}")
    print(f"  Exact maximizer p* = (14 - sqrt(115))/9 = {p_star:.7f}")
    print(f"  Maximum max_p rho_p(1) = {rho1(p_star):.7f}")


def exact_sparse_soup_p3() -> None:
    """Classify all 3-cell patterns whose birth/survival affects (0,0) at t >= 1,
    yielding the exact leading Taylor coefficient c_t = lim_{p->0+} rho_p(t)/p^3!"""
    print("\n=== 2. Exact Sparse-Soup Leading Coefficient lim_{p->0} rho_p(t) / p^3 ===")
    # Any 3-cell configuration that does not die at t=1 must have all 3 cells
    # within the 3x3 Moore neighborhood of some cell born/surviving at t=1.
    # For a 3-cell configuration S to have (0,0) alive at some t >= 1:
    # First enumerate all 3-cell subsets of [-2,2]^2 up to translation that survive t=1!
    coords = [(x, y) for x in range(-2, 3) for y in range(-2, 3)]
    from itertools import combinations

    seen_shapes: set[tuple[tuple[int, int], ...]] = set()
    survivors: list[tuple[tuple[int, int], ...]] = []

    def norm(pts: set[tuple[int, int]]) -> tuple[tuple[int, int], ...]:
        mx = min(x for x, _ in pts)
        my = min(y for _, y in pts)
        return tuple(sorted((x - mx, y - my) for x, y in pts))

    for triple in combinations(coords, 3):
        s0 = set(triple)
        s1 = step_set(s0)
        if not s1:
            continue
        sh = norm(s0)
        if sh not in seen_shapes:
            seen_shapes.add(sh)
            survivors.append(sh)

    # For each surviving 3-cell shape, track its population at t = 1, 2, 3, 4, 5, 10!
    # By translation invariance, each shape S contributes |F^t(S)| to c_t!
    totals = {t: 0 for t in (1, 2, 3, 4, 5, 10)}
    by_fate: dict[str, int] = {}
    for sh in survivors:
        cur = set(sh)
        pops = []
        for t in range(1, 11):
            cur = step_set(cur)
            if t in totals:
                totals[t] += len(cur)
            pops.append(len(cur))
        fate = f"pops(1..4)={tuple(pops[:4])}"
        by_fate[fate] = by_fate.get(fate, 0) + 1

    print(f"  Total translation-distinct 3-cell shapes surviving to t=1: {len(survivors)}")
    for fate, cnt in sorted(by_fate.items()):
        print(f"    {cnt:3d} shapes with {fate}")
    for t in (1, 2, 3, 4, 5, 10):
        print(f"  Exact c_{t} = lim_{{p->0}} rho_p({t}) / p^3 = {totals[t]}")


def max_image_density_sat(k: int, steps: int = 1) -> int:
    """Compute exact M_steps(k) = max number of live cells in a k x k window
    that can appear in F^steps({0,1}^{Z^2}) via SAT (CaDiCaL 1.9.5)."""
    # Preimage at t=0 lives on [-steps, k-1+steps]^2
    cnf = CNFBuilder()
    grids: list[dict[tuple[int, int], int]] = []
    for t in range(steps + 1):
        pad = steps - t
        gt: dict[tuple[int, int], int] = {}
        for x in range(-pad, k + pad):
            for y in range(-pad, k + pad):
                gt[(x, y)] = cnf.new_var()
        grids.append(gt)

    for t in range(steps):
        pad_next = steps - (t + 1)
        col_cache: dict[tuple[int, int], tuple[int | bool, int | bool, int | bool]] = {}

        def get_col(cx: int, cy: int) -> tuple[int | bool, int | bool, int | bool]:
            key = (cx, cy)
            if key not in col_cache:
                col_cache[key] = encode_triplet_unary(
                    cnf, grids[t][(cx, cy - 1)], grids[t][(cx, cy)], grids[t][(cx, cy + 1)]
                )
            return col_cache[key]

        for x in range(-pad_next, k + pad_next):
            for y in range(-pad_next, k + pad_next):
                L = get_col(x - 1, y)
                M = get_col(x, y)
                R = get_col(x + 1, y)
                S = encode_sum_cap5(cnf, L, R)
                encode_b3s23_from_SM(cnf, S, M, grids[t][(x, y)], grids[t + 1][(x, y)])

    out_vars = [grids[steps][(x, y)] for x in range(k) for y in range(k)]

    # Binary search / descending test for max sum(out_vars)
    lo, hi = 0, k * k
    while lo < hi:
        mid = (lo + hi + 1) // 2
        card = CardEnc.atleast(lits=out_vars, bound=mid, top_id=cnf.nvars, encoding=EncType.totalizer)
        with Cadical195(bootstrap_with=cnf.clauses + card.clauses) as solver:
            if solver.solve():
                lo = mid
            else:
                hi = mid - 1
    return lo


def simulate_torus_density() -> None:
    """Fast vectorized 256x256 torus Bernoulli(p) density trajectory."""
    print("\n=== 4. Torus Bernoulli(p) Density Trajectory (256x256, 4 trials/p) ===")
    L = 256
    rng = np.random.default_rng(20270101)
    sample_ts = [0, 1, 2, 5, 10, 50, 200, 500, 1000]
    for p in (0.1, 0.35, 0.5, 0.7):
        acc = {t: 0.0 for t in sample_ts}
        trials = 4
        for _ in range(trials):
            g = (rng.random((L, L)) < p).astype(np.uint8)
            acc[0] += float(g.mean())
            for t in range(1, max(sample_ts) + 1):
                nb = (
                    np.roll(g, 1, 0) + np.roll(g, -1, 0)
                    + np.roll(g, 1, 1) + np.roll(g, -1, 1)
                    + np.roll(np.roll(g, 1, 0), 1, 1)
                    + np.roll(np.roll(g, 1, 0), -1, 1)
                    + np.roll(np.roll(g, -1, 0), 1, 1)
                    + np.roll(np.roll(g, -1, 0), -1, 1)
                )
                g = ((nb == 3) | ((nb == 2) & (g == 1))).astype(np.uint8)
                if t in acc:
                    acc[t] += float(g.mean())
        row = " ".join(f"t={t}:{acc[t]/trials:.4f}" for t in (0, 1, 10, 200, 1000))
        print(f"  p={p:.2f} -> {row}", flush=True)


def main() -> None:
    exact_rho1_analysis()
    exact_sparse_soup_p3()
    print("\n=== 3. Rigorous Universal Upper Bounds on rho_p(t) via SAT ===")
    for k in (2, 3, 4, 5, 6):
        t0 = time.perf_counter()
        m1 = max_image_density_sat(k, steps=1)
        dt = time.perf_counter() - t0
        print(f"  [1-step image, t>=1] k={k}: M_1({k}) = {m1:2d}/{k*k:2d} = {m1/(k*k):.5f}  ({dt:.2f}s)", flush=True)
    for k in (2, 3, 4):
        t0 = time.perf_counter()
        m2 = max_image_density_sat(k, steps=2)
        dt = time.perf_counter() - t0
        print(f"  [2-step image, t>=2] k={k}: M_2({k}) = {m2:2d}/{k*k:2d} = {m2/(k*k):.5f}  ({dt:.2f}s)", flush=True)
    simulate_torus_density()


if __name__ == "__main__":
    main()
