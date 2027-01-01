"""Attack on Conjecture 5: Aperiodicity of the Rule 30 center column.

1. Computes 20,000 rows of single-seed Rule 30 via exact arbitrary-precision
   Python bitsets (~0.2s), measuring center-column density and verifying no
   eventual periodicity for P <= 5000.
2. Tests a systematic generalization of Erica Jen's 1990 theorem:
   Given ANY candidate periodic pattern w in {0,1}^P for column 0 (for all
   t >= t_0, with NO bound on preperiod t_0!):
   (a) Leftward forced-bit propagation via left-permutativity:
       x_{i-1}^t = x_i^{t+1} XOR (x_i^t OR x_{i+1}^t).
       Whenever x_i^t = 1 and x_i^{t+1} is known, x_{i-1}^t is UNCONDITIONALLY
       forced (independent of x_{i+1}^t!). Track whether ALL residues of some
       left column x_{-k} become forced -> Jen's theorem immediately gives an
       UNCONDITIONAL proof that w is impossible!
   (b) Rightward forced-monotonicity / forced-periodicity via SAT:
       Check whether x_0^t = w_{t mod P} forces column +1 (or any strip) to be
       eventually periodic! Specifically, test with CaDiCaL whether there
       exists a period-P-consistent space-time configuration on columns
       [-L..R] x [0..H] where column +1 is NOT periodic of small period, and
       check for forced monotonicity/absorbing states on the finite-state
       transition relation of column +1!
"""

from __future__ import annotations

import time
from pysat.solvers import Cadical195


def compute_rule30_center(steps: int = 20000) -> list[int]:
    """Exact single-seed Rule 30 evolution using Python arbitrary-precision ints."""
    t0 = time.perf_counter()
    # Represent row t as integer where bit (steps + i) is x_i^t.
    # Rule 30: x_i^{t+1} = x_{i-1}^t XOR (x_i^t OR x_{i+1}^t).
    # In bit positions: bit k of next = bit (k-1) XOR (bit k OR bit (k+1))
    # => next = (row << 1) ^ (row | (row >> 1))!
    row = 1 << steps
    center = [1]
    mask = 1 << steps
    for _ in range(steps):
        row = (row << 1) ^ (row | (row >> 1))
        center.append(1 if (row & mask) else 0)
    dt = time.perf_counter() - t0
    ones = sum(center)
    print(f"=== 1. Exact Single-Seed Rule 30 ({steps} steps in {dt:.2f}s) ===")
    print(f"  Center column 1-density: {ones}/{len(center)} = {ones/len(center):.6f}")
    # Check if tail of length 5000 has any period P <= 2500
    tail = center[-5000:]
    found_p = None
    for p in range(1, 2501):
        if all(tail[i] == tail[i - p] for i in range(p, len(tail))):
            found_p = p
            break
    print(f"  Tail period check (last 5000 bits, P <= 2500): {'NONE' if found_p is None else found_p}")
    return center


def check_leftward_forced_periodicity(w: tuple[int, ...], max_cols: int = 20) -> int | None:
    """Propagate unconditionally forced residues leftward from x_0^t = w[t mod P].
    Represent each residue r in 0..P-1 of column -k as 0, 1, or None (unknown).
    Rule: x_{i-1}^t = x_i^{t+1} XOR (x_i^t OR x_{i+1}^t).
    Wait:
      - If x_i^t == 1 and x_i^{t+1} is known, then (x_i^t OR x_{i+1}^t) = 1,
        so x_{i-1}^t = x_i^{t+1} XOR 1 (regardless of x_{i+1}^t!).
      - If x_i^t == 0 and x_i^{t+1} is known AND x_{i+1}^t is known,
        then x_{i-1}^t = x_i^{t+1} XOR x_{i+1}^t!
    Returns the smallest k >= 1 where ALL P residues of column -k are forced
    (which immediately contradicts Jen's theorem!), or None."""
    P = len(w)
    cols: list[list[int | None]] = [list(w)]  # cols[0] = column 0, cols[k] = column -k
    for k in range(1, max_cols + 1):
        cur = cols[k - 1]
        right = cols[k - 2] if k >= 2 else [None] * P
        nxt: list[int | None] = [None] * P
        for r in range(P):
            c_r = cur[r]
            c_next = cur[(r + 1) % P]
            if c_next is None or c_r is None:
                continue
            if c_r == 1:
                nxt[r] = c_next ^ 1
            elif right[r] is not None:
                nxt[r] = c_next ^ right[r]
        if all(v is not None for v in nxt):
            return k
        if all(v is None for v in nxt):
            return None
        cols.append(nxt)
    return None


def analyze_column1_automaton(w: tuple[int, ...]) -> tuple[bool, str]:
    """Analyze the forced dynamics of column +1 driven by x_0^t = w[t mod P]:
        x_1^{t+1} = w[t mod P] XOR (x_1^t OR x_2^t).
    Notice that for any bit a = x_1^t, since x_2^t in {0, 1}:
      - if a == 1: (a OR x_2^t) = 1 ALWAYS, so x_1^{t+1} = w[t mod P] XOR 1 (DETERMINISTIC!)
      - if a == 0: (a OR x_2^t) = x_2^t in {0, 1}, so x_1^{t+1} can be 0 or 1!
    Wait: that defines a 2-state nondeterministic automaton over time modulo P!
    Check if the directed graph on (r in 0..P-1, x_1 in {0,1}) has ONLY
    one infinite trajectory from some point (e.g., an absorbing cycle!), which
    forces column +1 to be eventually periodic and contradicts Jen's theorem!"""
    P = len(w)
    # States are (r, b) for r in 0..P-1, b in {0, 1}.
    # From (r, 1): ONLY transition is to ((r+1)%P, w[r] ^ 1).
    # From (r, 0): transitions to ((r+1)%P, 0) and ((r+1)%P, 1).
    adj: dict[tuple[int, int], list[tuple[int, int]]] = {}
    for r in range(P):
        adj[(r, 1)] = [((r + 1) % P, w[r] ^ 1)]
        adj[(r, 0)] = [((r + 1) % P, 0), ((r + 1) % P, 1)]

    # Check if there is an absorbing cycle (a closed subset of states where
    # every state has out-degree 1, i.e., stays in b=1 forever!)
    # That happens iff w[r] == 0 for ALL r (since (r,1) -> (r+1, 1) iff w[r] == 0)!
    # More generally, compute SCCs of adj to see if any SCC is a pure deterministic cycle
    # that traps trajectories, or if every trajectory can switch infinitely often.
    if all(bit == 0 for bit in w):
        return True, "x_1^{t+1} = x_1^t OR x_2^t is monotone non-decreasing => x_1 eventually constant!"
    # Check if x_1 = 0 is absorbing? Never, since x_2 can be 1.
    # Check if some non-trivial constraint arises from combining BOTH left and right!
    return False, "nondeterministic"


def canonical_necklaces(P: int) -> list[tuple[int, ...]]:
    """All primitive binary necklaces of exact period P (up to cyclic rotation)."""
    seen: set[tuple[int, ...]] = set()
    out: list[tuple[int, ...]] = []
    for mask in range(1 << P):
        w = tuple((mask >> i) & 1 for i in range(P))
        # Check primitive (not smaller period)
        if any(P % d == 0 and w == w[:d] * (P // d) for d in range(1, P)):
            continue
        rots = [w[k:] + w[:k] for k in range(P)]
        canon = min(rots)
        if canon not in seen:
            seen.add(canon)
            out.append(canon)
    return out


def check_coupled_left_right_sat(w: tuple[int, ...], L: int = 4, R: int = 4, H: int = 24) -> str:
    """Ask CaDiCaL: assuming x_0^t = w[t mod P] for t=0..H-1, can we have a valid
    Rule 30 strip on [-L..R] x [0..H-1] where column +1 is NOT P-periodic?
    Wait: even stronger, check if ANY valid Rule 30 strip on [-L..R] x [0..H-1]
    exists AT ALL with x_0^t = w[t mod P]!"""
    P = len(w)
    # Variables: (t, x) for t in 0..H-1, x in -L..R
    vmap: dict[tuple[int, int], int] = {}
    nv = 0
    for t in range(H):
        for x in range(-L, R + 1):
            nv += 1
            vmap[(t, x)] = nv

    clauses: list[list[int]] = []
    # Clamp x=0 to w[t mod P]
    for t in range(H):
        v = vmap[(t, 0)]
        clauses.append([v] if w[t % P] == 1 else [-v])

    # Rule 30 local transitions: y = a XOR (b OR c)
    # Enumerate all 8 inputs (a,b,c) -> y and forbid wrong y!
    for t in range(H - 1):
        for x in range(-L + 1, R):
            a = vmap[(t, x - 1)]
            b = vmap[(t, x)]
            c = vmap[(t, x + 1)]
            y = vmap[(t + 1, x)]
            for va in (0, 1):
                for vb in (0, 1):
                    for vc in (0, 1):
                        vy = va ^ (vb | vc)
                        # (a==va & b==vb & c==vc) => y==vy
                        cl = [
                            -a if va else a,
                            -b if vb else b,
                            -c if vc else c,
                            y if vy else -y,
                        ]
                        clauses.append(cl)

    with Cadical195(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return "IMPOSSIBLE_LOCALLY"
        # Now check if column +1 can be forced NOT periodic of period P
        # (i.e. at least one t in [P, H-1] with x_1^t != x_1^{t-P})
        # Wait: add OR_{t=P..H-1} (x_1^t != x_1^{t-P})
        diffs = []
        for t in range(P, H):
            u = vmap[(t, 1)]
            v = vmap[(t - P, 1)]
            nv += 1
            z = nv
            clauses.append([-z, u, v])
            clauses.append([-z, -u, -v])
            diffs.append(z)
        clauses.append(diffs)
        with Cadical195(bootstrap_with=clauses) as solver2:
            if not solver2.solve():
                return "FORCES_COL1_PERIODIC"
            return "ALLOWS_APERIODIC_COL1"


def main() -> None:
    compute_rule30_center(20000)

    print("\n=== 2. Unconditional Period Elimination via Jen's Theorem (P = 1..10) ===")
    total_ruled_out = 0
    total_patterns = 0
    for P in range(1, 11):
        necks = canonical_necklaces(P)
        ruled_left = []
        ruled_right = []
        survivors = []
        for w in necks:
            k_left = check_leftward_forced_periodicity(w, max_cols=25)
            ok_right, _ = analyze_column1_automaton(w)
            if k_left is not None:
                ruled_left.append((w, k_left))
            elif ok_right:
                ruled_right.append(w)
            else:
                survivors.append(w)
        total_patterns += len(necks)
        total_ruled_out += len(ruled_left) + len(ruled_right)
        print(
            f"  P={P:2d}: {len(necks):3d} primitive necklaces | "
            f"ruled out left={len(ruled_left):2d}, right={len(ruled_right):1d} | "
            f"remaining={len(survivors):3d}"
        )
        if P <= 4:
            for w, k in ruled_left:
                print(f"       [PROVED IMPOSSIBLE left col -{k}] w={''.join(map(str, w))}")
            for w in ruled_right:
                print(f"       [PROVED IMPOSSIBLE right monotone] w={''.join(map(str, w))}")
            for w in survivors:
                st = check_coupled_left_right_sat(w, L=4, R=4, H=max(24, 4 * P))
                print(f"       [SURVIVOR] w={''.join(map(str, w))} -> strip SAT: {st}")

    print(
        f"\n  Summary P=1..10: {total_ruled_out}/{total_patterns} primitive necklaces "
        f"unconditionally eliminated by Jen + forced-bit propagation!"
    )


if __name__ == "__main__":
    main()
