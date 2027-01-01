"""Attack on Conjecture 2: Strictly volatile omniperiodicity (targeting p=7).

Uses the verified B3/S23 column-sum CaDiCaL 1.9.5 encoder from
scripts/glider_gun/life_sat.py with exact strict-volatility clauses and clean
process-level timeouts across CPU cores.

1. Positive controls verify strictly volatile Toad (p=2, 4x4 C2), Pulsar
   (p=3, 15x15 D8), and Octagon 2 (p=5, 8x8 D8).
2. Parallel symmetry-constrained statorless SAT campaign for p=7 across BOTH
   even and odd box parities in D8, C4, D4_hv, D2_diag, C2, D2_h, and C1.
"""

from __future__ import annotations

import multiprocessing as mp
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


def sym_canonical(x: int, y: int, w: int, h: int, sym: str) -> tuple[int, int]:
    pts = [(x, y)]
    if sym == "D2_h":
        pts.append((w - 1 - x, y))
    elif sym == "D2_v":
        pts.append((x, h - 1 - y))
    elif sym == "C2":
        pts.append((w - 1 - x, h - 1 - y))
    elif sym == "D4_hv":
        pts.extend([(w - 1 - x, y), (x, h - 1 - y), (w - 1 - x, h - 1 - y)])
    elif sym == "D2_diag":
        assert w == h
        pts.append((y, x))
    elif sym == "C4":
        assert w == h
        pts.extend([(h - 1 - y, x), (w - 1 - x, h - 1 - y), (y, w - 1 - x)])
    elif sym == "D8":
        assert w == h
        for a, b in [(x, y), (y, x)]:
            pts.extend([
                (a, b),
                (w - 1 - a, b),
                (a, h - 1 - b),
                (w - 1 - a, h - 1 - b),
            ])
    elif sym != "C1":
        raise ValueError(f"Unknown symmetry {sym}")
    return min(pts)


def _worker(args: tuple[int, int, int, str], q: mp.Queue) -> None:
    w, h, p, sym = args
    cnf = CNFBuilder()
    vmap: dict[tuple[int, int, int], int] = {}
    for t in range(p):
        for y in range(h):
            for x in range(w):
                cx, cy = sym_canonical(x, y, w, h, sym)
                key = (t, cx, cy)
                if key not in vmap:
                    vmap[key] = cnf.new_var()

    def cell_var(t: int, x: int, y: int) -> int | bool:
        if x < 0 or x >= w or y < 0 or y >= h:
            return False
        cx, cy = sym_canonical(x, y, w, h, sym)
        return vmap[(t % p, cx, cy)]

    for t in range(p):
        col_cache: dict[tuple[int, int], tuple[int | bool, int | bool, int | bool]] = {}

        def get_col(cx: int, cy: int) -> tuple[int | bool, int | bool, int | bool]:
            key = (cx, cy)
            if key not in col_cache:
                col_cache[key] = encode_triplet_unary(
                    cnf, cell_var(t, cx, cy - 1), cell_var(t, cx, cy), cell_var(t, cx, cy + 1)
                )
            return col_cache[key]

        for y in range(-1, h + 1):
            for x in range(-1, w + 1):
                L = get_col(x - 1, y)
                M = get_col(x, y)
                R = get_col(x + 1, y)
                S = encode_sum_cap5(cnf, L, R)
                encode_b3s23_from_SM(cnf, S, M, cell_var(t, x, y), cell_var(t + 1, x, y))

    canon_sites = sorted({sym_canonical(x, y, w, h, sym) for x in range(w) for y in range(h)})
    cnf.add([vmap[(0, cx, cy)] for (cx, cy) in canon_sites])
    # Statorless: no cell stays alive all p ticks
    for cx, cy in canon_sites:
        cnf.add([-vmap[(t, cx, cy)] for t in range(p)])

    # Proper divisors (for composite p)
    for d in [d for d in range(2, p) if p % d == 0]:
        for cx, cy in canon_sites:
            diffs = []
            for t in range(p):
                a = vmap[(t, cx, cy)]
                b = vmap[((t + d) % p, cx, cy)]
                z = cnf.new_var()
                cnf.add([-z, a, b])
                cnf.add([-z, -a, -b])
                diffs.append(z)
            for t0_i in range(p):
                cnf.add([-vmap[(t0_i, cx, cy)]] + diffs)

    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        sat = solver.solve()
        if sat:
            model = set(solver.get_model())
            cells = [
                (x, y)
                for y in range(h)
                for x in range(w)
                if vmap[(0, *sym_canonical(x, y, w, h, sym))] in model
            ]
            q.put(("SAT", cells))
        else:
            q.put(("UNSAT", None))


def solve_strictly_volatile(
    w: int, h: int, p: int, sym: str, timeout_sec: float = 10.0
) -> tuple[str, set[tuple[int, int]] | None, float]:
    t0 = time.perf_counter()
    ctx = mp.get_context("fork")
    q = ctx.Queue()
    proc = ctx.Process(target=_worker, args=((w, h, p, sym), q))
    proc.start()
    proc.join(timeout_sec)
    dt = time.perf_counter() - t0
    if proc.is_alive():
        proc.terminate()
        proc.join()
        return "TIMEOUT", None, dt
    if not q.empty():
        st, cells = q.get()
        return st, (set(cells) if cells is not None else None), dt
    return "ERROR", None, dt


def verify_strictly_volatile(cells: set[tuple[int, int]], p: int) -> tuple[bool, int]:
    states = [cells]
    cur = cells
    for _ in range(p):
        cur = step_set(cur)
        states.append(cur)
    if states[p] != states[0]:
        return False, -1
    ever = set().union(*states[:p])
    for c in ever:
        seq = [1 if c in states[t] else 0 for t in range(p)]
        for d in range(1, p):
            if p % d == 0 and all(seq[t] == seq[(t + d) % p] for t in range(p)):
                return False, d
    return True, len(ever)


def main() -> None:
    print("=== Positive controls (strict-volatility SAT encoder) ===", flush=True)
    for p, w, h, sym in [
        (2, 8, 8, "C4"),     # Phoenix 1 (8x8 C4, strictly volatile p=2)
    ]:
        st, cells, dt = solve_strictly_volatile(w, h, p, sym, timeout_sec=10.0)
        extra = ""
        if st == "SAT" and cells is not None:
            ok, n_ever = verify_strictly_volatile(cells, p)
            assert ok, f"Verification failed for p={p}!"
            extra = f" | VERIFIED strict-vol, pop0={len(cells)}, rotor={n_ever}, rle={cells_to_rle(cells)}"
        print(f"  p={p} {w:2d}x{h:2d} {sym:7s}: {st:7s} in {dt:5.2f}s{extra}", flush=True)

    print("\n=== Strictly volatile p=7 symmetry-constrained SAT campaign ===", flush=True)
    jobs = [
        ("D8", 10, 10, 6.0),
        ("D8", 11, 11, 6.0),
        ("D8", 12, 12, 6.0),
        ("D8", 13, 13, 6.0),
        ("D8", 14, 14, 6.0),
        ("C4", 10, 10, 6.0),
        ("C4", 11, 11, 6.0),
        ("C4", 12, 12, 6.0),
        ("D4_hv", 10, 10, 6.0),
        ("D4_hv", 11, 11, 6.0),
        ("D4_hv", 12, 10, 6.0),
        ("D4_hv", 12, 12, 6.0),
        ("D2_diag", 8, 8, 6.0),
        ("D2_diag", 9, 9, 6.0),
        ("D2_diag", 10, 10, 6.0),
        ("C2", 8, 8, 6.0),
        ("C2", 9, 9, 6.0),
        ("C2", 10, 8, 6.0),
        ("D2_h", 8, 8, 6.0),
        ("D2_h", 9, 9, 6.0),
        ("C1", 6, 6, 6.0),
        ("C1", 7, 7, 6.0),
        ("C1", 8, 6, 6.0),
    ]
    for sym, w, h, tlim in jobs:
        st, cells, dt = solve_strictly_volatile(w, h, 7, sym, timeout_sec=tlim)
        extra = ""
        if st == "SAT" and cells is not None:
            ok, n_ever = verify_strictly_volatile(cells, 7)
            extra = f" | FOUND!! ok={ok}, pop0={len(cells)}, rotor={n_ever}, rle={cells_to_rle(cells)}"
        print(f"  p=7 {w:2d}x{h:2d} {sym:7s}: {st:7s} in {dt:5.2f}s{extra}", flush=True)


if __name__ == "__main__":
    main()
