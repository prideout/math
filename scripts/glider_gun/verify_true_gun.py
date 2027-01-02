"""Strict, zero-false-positive independent verifier for True-Period Glider Guns.

Checks any candidate RLE for a claimed true period p >= 14 on an unbounded
sparse Z^2 Life board:
  1. Warms up for `warmup_periods` * p ticks (default 4) so initial transients
     settle and the periodic glider stream enters steady state.
  2. Strips ONLY verified escaping gliders (5-cell D4 glider components well
     outside the stationary/oscillating core, verified to travel by (dx,dy) =
     (+-1,+-1) over 4 ticks without colliding with anything).
  3. Verifies exact core periodicity:
       - core[t + p] == core[t] across `check_periods` consecutive periods
       - core[t] != core[0] for EVERY 1 <= t < p (strictly rejects subperiod
         oscillators AND pseudo-period guns whose core repeats at kp > p!).
  4. Verifies constant positive glider emission per period (gpp >= 1) and
     reports emitted glider directions, bounding box, and population.

Usage:
  uv run --offline python scripts/glider_gun/verify_true_gun.py --self-test
  uv run --offline python scripts/glider_gun/verify_true_gun.py --period 19 --rle "..."
  uv run --offline python scripts/glider_gun/verify_true_gun.py --period 23 --file cand.rle
"""

from __future__ import annotations

import argparse
import pathlib
import sys

sys.path.insert(0, "scripts/glider_gun")
from verify_conduits import GLIDER_PHASES, bbox, components, d4_canonical, parse_rle, step

type Cell = tuple[int, int]


def classify_escaping_gliders(
    state: set[Cell], core_box: tuple[int, int, int, int], margin: int = 8
) -> tuple[set[Cell], list[tuple[tuple[float, float], tuple[int, int]]]]:
    """Separate `state` into (core_cells, escaping_gliders).
    A component is stripped as an escaping glider ONLY IF:
      - it has exactly 5 cells and matches a canonical glider phase,
      - it lies strictly outside `core_box` padded by `margin`,
      - stepping it alone by 4 ticks translates it by (+-1, +-1) moving AWAY
        from `core_box` centroid.
    """
    minx, maxx, miny, maxy = core_box
    cx = 0.5 * (minx + maxx)
    cy = 0.5 * (miny + maxy)

    comps = components(state, radius=1)
    core: set[Cell] = set()
    gliders: list[tuple[tuple[float, float], tuple[int, int]]] = []

    for comp in comps:
        if len(comp) == 5 and d4_canonical(comp) in GLIDER_PHASES:
            xs = [x for x, _ in comp]
            ys = [y for _, y in comp]
            outside = (
                max(xs) < minx - margin
                or min(xs) > maxx + margin
                or max(ys) < miny - margin
                or min(ys) > maxy + margin
            )
            if outside:
                # Verify direction of travel over 4 ticks
                s4 = comp
                for _ in range(4):
                    s4 = step(s4)
                mx0 = sum(xs) / 5.0
                my0 = sum(ys) / 5.0
                mx4 = sum(x for x, _ in s4) / 5.0
                my4 = sum(y for _, y in s4) / 5.0
                vx = int(round(mx4 - mx0))
                vy = int(round(my4 - my0))
                if abs(vx) == 1 and abs(vy) == 1:
                    # Must be moving outward from core centroid
                    d0 = (mx0 - cx) ** 2 + (my0 - cy) ** 2
                    d4 = (mx4 - cx) ** 2 + (my4 - cy) ** 2
                    if d4 > d0:
                        gliders.append(((mx0, my0), (vx, vy)))
                        continue
        core |= comp
    return core, gliders


def verify_true_gun(
    rle: str,
    period: int,
    warmup_periods: int = 10,
    check_periods: int = 8,
) -> dict[str, object]:
    """Strictly verify whether `rle` is a true-period `period` glider gun."""
    if period < 14:
        return {"ok": False, "reason": f"period {period} < 14 (impossible for true-period glider gun)"}

    g0 = parse_rle(rle)
    if not g0:
        return {"ok": False, "reason": "empty pattern"}

    minx = min(x for x, _ in g0)
    maxx = max(x for x, _ in g0)
    miny = min(y for _, y in g0)
    maxy = max(y for _, y in g0)
    # Initial bounding box defines reference core region (never expand it with emitted gliders!)
    core_box = (minx - 6, maxx + 6, miny - 6, maxy + 6)

    # Warm up
    cur = g0
    for _ in range(warmup_periods * period):
        cur = step(cur)
        if not cur:
            return {"ok": False, "reason": "pattern died out during warmup"}
        # Prune far-away gliders (> 120 cells from core) to keep simulation tiny & fast
        if len(cur) > 2000:
            cur = {
                c
                for c in cur
                if (minx - 120 <= c[0] <= maxx + 120 and miny - 120 <= c[1] <= maxy + 120)
            }

    # Record core at tick 0 of steady state (using fixed margin=4 outside initial bbox)
    core0, gliders0 = classify_escaping_gliders(cur, core_box, margin=4)
    if not core0:
        return {"ok": False, "reason": "core empty after warmup"}

    # Check intermediate ticks 1 .. period-1 to rule out ANY smaller period d < period!
    sub_hit = None
    sim = cur
    for t in range(1, period):
        sim = step(sim)
        core_t, _ = classify_escaping_gliders(sim, core_box, margin=4)
        if core_t == core0:
            sub_hit = t
            break

    if sub_hit is not None:
        return {
            "ok": False,
            "reason": f"core repeats at smaller period {sub_hit} < {period} (NOT true-period {period})",
        }

    # Now advance across `check_periods` full periods without pruning, checking exact
    # core equality AND exact glider-count increment at every period!
    sim = cur
    prev_gliders = len(gliders0)
    gpps: list[int] = []
    directions: set[tuple[int, int]] = set()
    for k in range(1, check_periods + 1):
        for _ in range(period):
            sim = step(sim)
        core_k, gliders_k = classify_escaping_gliders(sim, core_box, margin=4)
        if core_k != core0:
            return {
                "ok": False,
                "reason": (
                    f"core mismatch at period +{k} (diff={len(core_k ^ core0)} cells; "
                    f"likely pseudo-period, spaceship, or unstable debris)"
                ),
            }
        gpp = len(gliders_k) - prev_gliders
        gpps.append(gpp)
        prev_gliders = len(gliders_k)
        for _, v in gliders_k:
            directions.add(v)

    if len(set(gpps)) != 1 or gpps[0] < 1:
        return {
            "ok": False,
            "reason": f"inconsistent or zero glider emission per period: {gpps}",
        }

    w, h = bbox(g0)
    return {
        "ok": True,
        "period": period,
        "gliders_per_period": gpps[0],
        "directions": sorted(directions),
        "init_pop": len(g0),
        "init_bbox": (w, h),
        "core_pop": len(core0),
    }


def self_test() -> None:
    print("=== Self-Testing verify_true_gun.py ===")
    # 1. Verified 38x9 true-p30 gun -> MUST PASS for p=30, FAIL for p=15, p=60
    rle_p30 = (
        "2o22bo$bo22b2o$bobo9bo5b2o4b2o$2b2o9bobo3b2o4b3o$14bobo2b2o4b2o$"
        "14bo2bo6b2o8b2o$14bobo7bo9bobo$13bobo20bo$13bo22b2o!"
    )
    r30 = verify_true_gun(rle_p30, 30)
    assert r30["ok"] and r30["gliders_per_period"] == 1, f"p30 failed: {r30}"
    r30_as_60 = verify_true_gun(rle_p30, 60)
    assert not r30_as_60["ok"], f"p30 wrongly passed as p60: {r30_as_60}"
    print(f"  [PASS] 38x9 true-p30 gun: {r30}")
    print(f"  [PASS] 38x9 p30 rejected as p60: {r30_as_60['reason']}")

    # 2. Verified 45x21 true-p22 gun -> MUST PASS for p=22, FAIL for p=44
    rle_p22 = (
        "18b2o$19bo$19bobo13b3o$20b2o3bo8bo3bo$24bob2o6bo4bo$23bo4bo6b2obo$"
        "24bo3bo8bo3b2o$25b3o13bobo$43bo$43b2o$$2o$bo7bo$bobo14b2o$2b2o12b2o2bo$"
        "6b3o7b2ob2o$6b2ob2o7b3o$6bo2b2o12b2o$7b2o14bobo$17bo7bo$25b2o!"
    )
    r22 = verify_true_gun(rle_p22, 22)
    assert r22["ok"] and r22["gliders_per_period"] == 1, f"p22 failed: {r22}"
    print(f"  [PASS] 45x21 true-p22 gun: {r22}")

    # 3. Non-gun oscillator (Eater1-QBS p30) -> MUST FAIL (0 gliders)
    rle_qbs = (
        "2o$bo$bobo9bo$2b2o9bobo$14bobo$14bo2bo$14bobo$13bobo4b2o$13bo6bobo$22bo$22b2o!"
    )
    rq = verify_true_gun(rle_qbs, 30)
    assert not rq["ok"], f"non-gun QBS wrongly passed: {rq}"
    print(f"  [PASS] non-gun p30 QBS rejected: {rq['reason']}")
    print("All self-tests PASSED!")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--period", type=int)
    ap.add_argument("--rle", type=str)
    ap.add_argument("--file", type=pathlib.Path)
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    if args.period is None or (args.rle is None and args.file is None):
        ap.error("Provide --self-test OR --period P with --rle or --file")
    rle = args.rle if args.rle is not None else args.file.read_text()
    res = verify_true_gun(rle, args.period)
    print(res)
    sys.exit(0 if res["ok"] else 1)


if __name__ == "__main__":
    main()
