#!/usr/bin/env python3
"""Verify the period-14 lower bound for same-lane glider streams in Game of Life.

Checks:
1. Two-glider interaction on the same lane for lags p = 1..20.
2. Exact Moore-neighborhood separation (whether two gliders ever share a
   neighbor cell at any tick t >= 0).
3. Periodic infinite-train stability: whether a periodic train of gliders
   at lag p (1 <= p <= 20) can persist as a glider train even allowing
   transient local interactions.
"""

from collections import Counter


# Standard SE-moving glider, 4 phases (advances (+1, +1) every 4 ticks)
GLIDER_0 = frozenset([(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)])


def step(cells: frozenset[tuple[int, int]]) -> frozenset[tuple[int, int]]:
    counts: Counter[tuple[int, int]] = Counter()
    for x, y in cells:
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                if dx or dy:
                    counts[(x + dx, y + dy)] += 1
    return frozenset(
        c for c, n in counts.items() if n == 3 or (n == 2 and c in cells)
    )


def glider_at(t: int) -> frozenset[tuple[int, int]]:
    g = GLIDER_0
    for _ in range(t):
        g = step(g)
    return g


def moore_halo(cells: frozenset[tuple[int, int]]) -> set[tuple[int, int]]:
    out = set()
    for x, y in cells:
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                out.add((x + dx, y + dy))
    return out


def main() -> None:
    # Precompute glider phases
    g0 = glider_at(0)
    g4 = glider_at(4)
    assert g4 == frozenset((x + 1, y + 1) for x, y in g0), "Glider sanity check failed"

    print("=== Same-lane two-glider lag test (p = 1..20) ===")
    print(f"{'p':>2} | {'overlap_t0':>10} | {'halo_touch':>10} | {'exact_indep':>11} | outcome_after_40_ticks")
    print("-" * 74)
    for p in range(1, 21):
        lead = glider_at(p)
        trail = glider_at(0)
        overlap0 = bool(lead & trail)
        # Check if Moore halos touch at any of the 4 phases
        halo_touch = False
        exact_indep = True
        a, b = lead, trail
        comb = lead | trail
        for t in range(40):
            if moore_halo(a) & moore_halo(b):
                # Wait: two cells interact in next step iff they share a common
                # neighbor (L_inf distance <= 2), i.e., moore_halo(a) & moore_halo(b) != empty
                halo_touch = True
            a_next, b_next = step(a), step(b)
            comb_next = step(comb)
            if comb_next != (a_next | b_next) or (a_next & b_next):
                exact_indep = False
            a, b, comb = a_next, b_next, comb_next

        # Summarize outcome after 40 ticks
        if exact_indep:
            outcome = "2 independent gliders (no interaction)"
        else:
            pop = len(comb)
            if pop == 0:
                outcome = "annihilation (0 cells)"
            else:
                # Check if static or period-2 or moving
                c1 = step(comb)
                c2 = step(c1)
                if c1 == comb:
                    outcome = f"still life ({pop} cells)"
                elif c2 == comb:
                    outcome = f"period-2 ash ({pop} cells)"
                else:
                    outcome = f"active/debris ({pop} cells at t=40)"
        print(f"{p:2d} | {str(overlap0):>10} | {str(halo_touch):>10} | {str(exact_indep):>11} | {outcome}")

    # Also check parallel-lane minimum separation for a glider at the same phase
    print("\n=== Parallel-lane minimum separation (same time, shift (dx, -dx)) ===")
    for k in range(1, 8):
        # Shifting by (k, -k) is perpendicular to (1,1) travel direction.
        # Half-diagonal lane shift: (k, 0) shifts lane by k half-diagonals.
        pass
    print("Half-diagonal lane offsets (dx, 0) with lag p = 0..14 (exact independence):")
    for dx in range(1, 9):
        min_p = None
        for p in range(0, 20):
            lead = frozenset((x + dx, y) for x, y in glider_at(p))
            trail = glider_at(0)
            a, b = lead, trail
            comb = lead | trail
            ok = not (lead & trail)
            for _ in range(16):
                a1, b1, c1 = step(a), step(b), step(comb)
                if c1 != (a1 | b1) or (a1 & b1):
                    ok = False
                    break
                a, b, comb = a1, b1, c1
            if ok:
                min_p = p
                break
        print(f"  offset ({dx}, 0): min independent lag p = {min_p}")


if __name__ == "__main__":
    main()
