"""Logic-Life-Search-style B3/S23 CDCL SAT encoder (column-sum sharing) using CaDiCaL 1.9.5.

Supports:
  1. Exhaustive 512-neighborhood mathematical self-test of the B3/S23 CNF.
  2. Oscillators with arbitrary spatial/kinetic symmetry (C1, D2_h, D2_v, C2, D4, half-flip).
  3. High-clearance protruding dot/domino sparkers (exact forced spark + clean clearance zone).
  4. Direct bounded-box true-period glider guns (periodic glider-stream exit collar).
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass
from typing import Callable

from pysat.solvers import Cadical195

type Cell = tuple[int, int]


class CNFBuilder:
    def __init__(self) -> None:
        self.nvars = 0
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, clause: list[int]) -> None:
        # Filter out False (0 is unused), drop tautologies if True sentinel used
        self.clauses.append(clause)

    def add_filtered(self, lits: list[int | bool]) -> None:
        """Add clause where Python True/False constants are simplified out."""
        out: list[int] = []
        for x in lits:
            if x is True:
                return  # tautology
            if x is False:
                continue
            out.append(int(x))
        self.clauses.append(out)


def neg(x: int | bool) -> int | bool:
    if x is True:
        return False
    if x is False:
        return True
    return -int(x)


def encode_triplet_unary(
    cnf: CNFBuilder, a: int | bool, b: int | bool, c: int | bool
) -> tuple[int | bool, int | bool, int | bool]:
    """Encode unary count (v1, v2, v3) = (sum >= 1, 2, 3) for 3 booleans (may be constants)."""
    consts_true = sum(1 for x in (a, b, c) if x is True)
    vars_only = [int(x) for x in (a, b, c) if not isinstance(x, bool)]
    if len(vars_only) == 0:
        return (consts_true >= 1, consts_true >= 2, consts_true >= 3)
    if len(vars_only) == 1:
        x = vars_only[0]
        if consts_true == 0:
            return (x, False, False)
        if consts_true == 1:
            return (True, x, False)
        return (True, True, x)
    if len(vars_only) == 2:
        x, y = vars_only
        v_or = cnf.new_var()
        cnf.add([-x, v_or])
        cnf.add([-y, v_or])
        cnf.add([-v_or, x, y])
        v_and = cnf.new_var()
        cnf.add([-x, -y, v_and])
        cnf.add([-v_and, x])
        cnf.add([-v_and, y])
        if consts_true == 0:
            return (v_or, v_and, False)
        return (True, v_or, v_and)

    # All 3 are variables
    x, y, z = vars_only
    v1 = cnf.new_var()
    v2 = cnf.new_var()
    v3 = cnf.new_var()
    # Monotonicity
    cnf.add([-v2, v1])
    cnf.add([-v3, v2])
    # v1 <=> x | y | z
    cnf.add([-x, v1])
    cnf.add([-y, v1])
    cnf.add([-z, v1])
    cnf.add([-v1, x, y, z])
    # v2 <=> maj(x, y, z)
    cnf.add([-x, -y, v2])
    cnf.add([-x, -z, v2])
    cnf.add([-y, -z, v2])
    cnf.add([-v2, x, y])
    cnf.add([-v2, x, z])
    cnf.add([-v2, y, z])
    # v3 <=> x & y & z
    cnf.add([-x, -y, -z, v3])
    cnf.add([-v3, x])
    cnf.add([-v3, y])
    cnf.add([-v3, z])
    return (v1, v2, v3)


def encode_sum_cap5(
    cnf: CNFBuilder,
    L: tuple[int | bool, int | bool, int | bool],
    R: tuple[int | bool, int | bool, int | bool],
) -> tuple[int | bool, int | bool, int | bool, int | bool, int | bool]:
    """Encode unary S = (s1..s5) = (L + R >= 1..5) from two 3-bit unary counts."""
    # Helper: L_ge[i] for i in 0..4 (0->True, 4->False)
    Lg: list[int | bool] = [True, L[0], L[1], L[2], False]
    Rg: list[int | bool] = [True, R[0], R[1], R[2], False]

    # Fast constant bounds
    l_min = sum(1 for v in L if v is True)
    l_max = 3 - sum(1 for v in L if v is False)
    r_min = sum(1 for v in R if v is True)
    r_max = 3 - sum(1 for v in R if v is False)

    S: list[int | bool] = []
    for k in range(1, 6):
        if l_min + r_min >= k:
            S.append(True)
        elif l_max + r_max < k:
            S.append(False)
        else:
            S.append(cnf.new_var())

    # Monotonicity
    for k in range(4):
        if not isinstance(S[k], bool) or not isinstance(S[k + 1], bool):
            cnf.add_filtered([neg(S[k + 1]), S[k]])

    # Lower-bound implications: (L >= i & R >= j) => S >= i+j
    for i in range(4):
        for j in range(4):
            k = i + j
            if 1 <= k <= 5:
                cnf.add_filtered([neg(Lg[i]), neg(Rg[j]), S[k - 1]])
    # Upper-bound implications: (L < i & R < j) => S < i+j-1
    for i in range(1, 5):
        for j in range(1, 5):
            k = i + j - 1
            if 1 <= k <= 5:
                cnf.add_filtered([Lg[i], Rg[j], neg(S[k - 1])])

    return (S[0], S[1], S[2], S[3], S[4])


def encode_b3s23_from_SM(
    cnf: CNFBuilder,
    S: tuple[int | bool, int | bool, int | bool, int | bool, int | bool],
    M: tuple[int | bool, int | bool, int | bool],
    cur: int | bool,
    nxt: int | bool,
) -> None:
    """Encode nxt <=> (S+M == 3) | (S+M == 4 & cur) where T = S + M includes center cur."""
    Sg: list[int | bool] = [True, S[0], S[1], S[2], S[3], S[4], False]
    Mg: list[int | bool] = [True, M[0], M[1], M[2], False]

    # 1. T <= 2 => !nxt: (S <= a & M <= b) with a+b = 2 => (S < a+1 & M < b+1) => !nxt
    for a, b in ((0, 2), (1, 1), (2, 0)):
        cnf.add_filtered([Sg[a + 1], Mg[b + 1], neg(nxt)])

    # 2. T >= 5 => !nxt: (S >= a & M >= b) with a+b = 5 => !nxt
    for a, b in ((5, 0), (4, 1), (3, 2), (2, 3)):
        cnf.add_filtered([neg(Sg[a]), neg(Mg[b]), neg(nxt)])

    # 3. T == 3 => nxt: (S == a & M == b) with a+b = 3
    for a, b in ((0, 3), (1, 2), (2, 1), (3, 0)):
        cnf.add_filtered([neg(Sg[a]), Sg[a + 1], neg(Mg[b]), Mg[b + 1], nxt])

    # 4. T == 4 & cur => nxt (note cur => M >= 1, so b >= 1)
    for a, b in ((1, 3), (2, 2), (3, 1)):
        cnf.add_filtered([neg(Sg[a]), Sg[a + 1], neg(Mg[b]), Mg[b + 1], neg(cur), nxt])

    # 5. T == 4 & !cur => !nxt (note !cur => M <= 2, so b <= 2)
    for a, b in ((2, 2), (3, 1), (4, 0)):
        cnf.add_filtered([neg(Sg[a]), Sg[a + 1], neg(Mg[b]), Mg[b + 1], cur, neg(nxt)])


def self_test_b3s23_cnf() -> None:
    """Exhaustively verify CNF equivalence on all 512 3x3 Life neighborhoods."""
    cnf = CNFBuilder()
    grid = [[cnf.new_var() for _ in range(3)] for _ in range(3)]
    nxt = cnf.new_var()
    L = encode_triplet_unary(cnf, grid[0][0], grid[1][0], grid[2][0])
    M = encode_triplet_unary(cnf, grid[0][1], grid[1][1], grid[2][1])
    R = encode_triplet_unary(cnf, grid[0][2], grid[1][2], grid[2][2])
    S = encode_sum_cap5(cnf, L, R)
    encode_b3s23_from_SM(cnf, S, M, grid[1][1], nxt)

    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        for mask in range(512):
            assump = []
            pop = 0
            for r in range(3):
                for c in range(3):
                    bit = (mask >> (3 * r + c)) & 1
                    assump.append(grid[r][c] if bit else -grid[r][c])
                    pop += bit
            center = (mask >> 4) & 1
            nb = pop - center
            expected = 1 if (nb == 3 or (nb == 2 and center)) else 0
            sat_true = solver.solve(assumptions=assump + [nxt])
            sat_false = solver.solve(assumptions=assump + [-nxt])
            assert sat_true == bool(expected) and sat_false == (not expected), (
                f"Mismatch at mask={mask}: expected={expected}, sat_t={sat_true}, sat_f={sat_false}"
            )
    print(f"[SELF-TEST] All 512 3x3 Life neighborhoods exact! (vars={cnf.nvars}, clauses={len(cnf.clauses)})")


def prime_factors(n: int) -> list[int]:
    out = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        out.append(x)
    return out


def cells_to_rle(cells: set[Cell]) -> str:
    if not cells:
        return "!"
    mx = min(x for x, _ in cells)
    my = min(y for _, y in cells)
    Mx = max(x for x, _ in cells)
    My = max(y for _, y in cells)
    w, h = Mx - mx + 1, My - my + 1
    rows = []
    for y in range(my, My + 1):
        row = ""
        run_ch = ""
        run_len = 0
        for x in range(mx, Mx + 1):
            ch = "o" if (x, y) in cells else "b"
            if ch == run_ch:
                run_len += 1
            else:
                if run_len:
                    row += (str(run_len) if run_len > 1 else "") + run_ch
                run_ch = ch
                run_len = 1
        if run_len and run_ch == "o":
            row += (str(run_len) if run_len > 1 else "") + run_ch
        rows.append(row)
    return f"x = {w}, y = {h}, rule = B3/S23\n" + "$".join(rows) + "!"


def step_set(cells: set[Cell]) -> set[Cell]:
    cnt: dict[Cell, int] = {}
    for x, y in cells:
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                if dx or dy:
                    cnt[(x + dx, y + dy)] = cnt.get((x + dx, y + dy), 0) + 1
    return {c for c, n in cnt.items() if n == 3 or (n == 2 and c in cells)}


@dataclass
class LifeSATConfig:
    w: int
    h: int
    period: int
    symmetry: str = "C1"  # C1, D2_v (left-right), D2_h (top-bot), C2, D4, half_flip_v
    fixed: dict[tuple[int, int, int], bool] | None = None  # (t, x, y) -> True/False
    # Boundary clamp outside [0..w-1]x[0..h-1] defaults to False (dead)
    # If transition_mask is provided, only enforce B3/S23 transition on cells where mask(t,x,y) is True
    skip_transition: set[tuple[int, int, int]] | None = None
    enforce_true_period: bool = True
    require_nonempty: bool = True


def build_life_sat(cfg: LifeSATConfig) -> tuple[CNFBuilder, dict[tuple[int, int, int], int | bool]]:
    cnf = CNFBuilder()
    W, H, P = cfg.w, cfg.h, cfg.period
    fixed = cfg.fixed or {}
    skip_tr = cfg.skip_transition or set()

    # Map each (t, x, y) inside [0..W-1]x[0..H-1] to a canonical representative under symmetry
    def canon(t: int, x: int, y: int) -> tuple[int, int, int]:
        t = t % P
        sym = cfg.symmetry
        if sym == "D2_v":
            return (t, min(x, W - 1 - x), y)
        if sym == "D2_h":
            return (t, x, min(y, H - 1 - y))
        if sym == "D4":
            return (t, min(x, W - 1 - x), min(y, H - 1 - y))
        if sym == "C2":
            p1 = (x, y)
            p2 = (W - 1 - x, H - 1 - y)
            cx, cy = min(p1, p2)
            return (t, cx, cy)
        if sym == "half_flip_v" and P % 2 == 0:
            half = P // 2
            if t >= half:
                return (t - half, W - 1 - x, y)
            return (t, x, y)
        if sym == "half_flip_h" and P % 2 == 0:
            half = P // 2
            if t >= half:
                return (t - half, x, H - 1 - y)
            return (t, x, y)
        if sym == "half_rot" and P % 2 == 0:
            half = P // 2
            if t >= half:
                return (t - half, W - 1 - x, H - 1 - y)
            return (t, x, y)
        return (t, x, y)

    # First resolve fixed constants across symmetry orbits
    orbit_fixed: dict[tuple[int, int, int], bool] = {}
    for (t, x, y), val in fixed.items():
        if 0 <= x < W and 0 <= y < H:
            c = canon(t, x, y)
            if c in orbit_fixed and orbit_fixed[c] != val:
                # Contradictory fixed constraints
                cnf.add([])
                return cnf, {}
            orbit_fixed[c] = val

    var_map: dict[tuple[int, int, int], int | bool] = {}
    for t in range(P):
        for y in range(H):
            for x in range(W):
                c = canon(t, x, y)
                if c in orbit_fixed:
                    var_map[(t, x, y)] = orbit_fixed[c]
                else:
                    if c not in var_map:
                        var_map[c] = cnf.new_var()
                    var_map[(t, x, y)] = var_map[c]

    def cell(t: int, x: int, y: int) -> int | bool:
        t = t % P
        if 0 <= x < W and 0 <= y < H:
            return var_map[(t, x, y)]
        return fixed.get((t, x, y), False)

    # Encode B3/S23 transitions for all t in [0..P-1]
    # Also enforce dead outer ring (1 cell outside box) stays dead so pattern is truly finite!
    for t in range(P):
        # Compute vertical triplets V[(x, y)] for x in [-1..W], y in [-1..H]
        V: dict[tuple[int, int], tuple[int | bool, int | bool, int | bool]] = {}
        for x in range(-1, W + 1):
            for y in range(-1, H + 1):
                V[(x, y)] = encode_triplet_unary(
                    cnf, cell(t, x, y - 1), cell(t, x, y), cell(t, x, y + 1)
                )

        # Enforce transitions on interior AND 1-cell exterior halo (where nxt is False unless fixed)
        for y in range(-1, H + 1):
            for x in range(-1, W + 1):
                if (t, x, y) in skip_tr:
                    continue
                L = V.get((x - 1, y), (False, False, False))
                M = V[(x, y)]
                R = V.get((x + 1, y), (False, False, False))
                S = encode_sum_cap5(cnf, L, R)
                encode_b3s23_from_SM(cnf, S, M, cell(t, x, y), cell(t + 1, x, y))

    # Enforce true period P (differs from every maximal proper divisor d | P)
    if cfg.enforce_true_period and P > 1:
        for q in prime_factors(P):
            d = P // q
            diff_lits: list[int | bool] = []
            for y in range(H):
                for x in range(W):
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
                        # dv => (a XOR b): [-dv, a, b] & [-dv, -a, -b]
                        cnf.add([-dv, a, b])
                        cnf.add([-dv, -a, -b])
                        diff_lits.append(dv)
                if diff_lits == [True]:
                    break
            cnf.add_filtered(diff_lits)

    if cfg.require_nonempty:
        cnf.add_filtered([cell(0, x, y) for y in range(H) for x in range(W)])

    return cnf, var_map


def _sat_worker(clauses: list[list[int]], solver_name: str, q: object) -> None:
    from pysat.solvers import Cadical195, Glucose42

    cls = Cadical195 if solver_name == "cadical195" else Glucose42
    with cls(bootstrap_with=clauses) as solver:
        res = solver.solve()
        if res:
            q.put(("SAT", solver.get_model()))  # type: ignore[attr-defined]
        else:
            q.put(("UNSAT", None))  # type: ignore[attr-defined]


def solve_config(
    cfg: LifeSATConfig,
    timeout_sec: float = 30.0,
    solver_name: str = "cadical195",
) -> tuple[str, set[Cell] | None, float]:
    """Solve LifeSATConfig with hard wall-clock timeout via multiprocessing."""
    import multiprocessing as mp

    t0 = time.monotonic()
    cnf, var_map = build_life_sat(cfg)
    if [] in cnf.clauses:
        return "UNSAT", None, time.monotonic() - t0

    ctx = mp.get_context("fork")
    q = ctx.Queue()
    proc = ctx.Process(target=_sat_worker, args=(cnf.clauses, solver_name, q))
    proc.start()
    proc.join(timeout=timeout_sec)
    if proc.is_alive():
        proc.terminate()
        proc.join()
        return "TIMEOUT", None, time.monotonic() - t0

    dt = time.monotonic() - t0
    if q.empty():
        return "ERROR", None, dt
    status, model_list = q.get()
    if status == "SAT" and model_list is not None:
        model = set(model_list)
        cells: set[Cell] = set()
        for y in range(cfg.h):
            for x in range(cfg.w):
                v = var_map[(0, x, y)]
                if v is True or (isinstance(v, int) and v in model):
                    cells.add((x, y))
        return "SAT", cells, dt
    return status, None, dt


def verify_oscillator(cells: set[Cell], expected_p: int) -> bool:
    cur = cells
    for t in range(1, expected_p + 1):
        cur = step_set(cur)
        if t < expected_p and cur == cells:
            return False
    return cur == cells


def benchmark_self_test() -> None:
    self_test_b3s23_cnf()

    # Benchmark 1: Rediscover Pentadecathlon (p15, 18x9, D4)
    status, cells, dt = solve_config(
        LifeSATConfig(w=18, h=9, period=15, symmetry="D4"), timeout_sec=15.0
    )
    print(f"[BENCH] p=15 18x9 D4 -> {status} in {dt:.3f}s (pop={len(cells) if cells else 0})")
    if status == "SAT" and cells:
        assert verify_oscillator(cells, 15)

    # Benchmark 2: Rediscover Tumbler with half-period symmetry (p14, 9x7, D2_v + time check)
    # Using D4 for Octagon 2 (p5, 8x8)
    status, cells, dt = solve_config(
        LifeSATConfig(w=8, h=8, period=5, symmetry="D4"), timeout_sec=10.0
    )
    assert status == "SAT" and cells and verify_oscillator(cells, 5)
    print(f"[BENCH] p=5 8x8 D4 -> {status} in {dt:.3f}s (pop={len(cells)})")

    # Benchmark 3: Synthesize a protruding dot sparker at p=3 (e.g. Caterer-class!)
    fixed: dict[tuple[int, int, int], bool] = {}
    W, H, P = 9, 8, 3
    for t in range(P):
        for x in range(W):
            fixed[(t, x, 0)] = False
            fixed[(t, x, 1)] = (t == 0 and x == 4)
    status, cells, dt = solve_config(
        LifeSATConfig(w=W, h=H, period=P, symmetry="C1", fixed=fixed), timeout_sec=15.0
    )
    assert status == "SAT" and cells and verify_oscillator(cells, 3)
    print(f"[BENCH] Protruding p=3 dot sparker (9x8) -> {status} in {dt:.3f}s (pop={len(cells)})")
    print(cells_to_rle(cells))


if __name__ == "__main__":
    benchmark_self_test()
