"""From-scratch stator-ring sparkers at p = 13, 17, 19, with p = 3, 4, 5 as controls (attack 3).

usage (repo root): uv run --offline --with python-sat python scripts/glider_gun/sat_ring_odd.py \
    PERIODS TIMEOUT WORKERS OUT
"""

from __future__ import annotations

import json
import multiprocessing as mp
import sys
from concurrent.futures import ProcessPoolExecutor, as_completed

sys.path.insert(0, "scripts/glider_gun")
from sat_stator_sparker import run_job

# w, h, symmetry, rotor box (inclusive), spark, clear rows
SHAPES = [
    (9, 8, "D2_v", (2, 2, 6, 5), "dot", 2),
    (11, 9, "D2_v", (3, 2, 7, 5), "dot", 2),
    (11, 9, "D2_v", (2, 2, 8, 6), "dot", 2),
    (10, 8, "D2_v", (2, 2, 7, 5), "domino", 2),
    (12, 9, "D2_v", (3, 2, 8, 5), "domino", 2),
    (12, 9, "D2_v", (2, 2, 9, 6), "domino", 2),
    (9, 8, "C1", (3, 2, 5, 4), "dot", 2),
    (10, 9, "C1", (3, 2, 6, 5), "dot", 2),
    (10, 8, "C1", (3, 2, 6, 4), "domino", 2),
    (11, 10, "D2_v", (3, 2, 7, 6), "dot", 2),
    (13, 11, "D2_v", (3, 2, 9, 7), "dot", 2),
    (14, 11, "D2_v", (3, 2, 10, 7), "domino", 2),
]


def main() -> None:
    ps, to, wk, out = [int(x) for x in sys.argv[1].split(",")], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    jobs = [(f"{w}x{h}_{s}_{'.'.join(map(str, rb))}_{k}", p, w, h, s, rb, k, c, to) for w, h, s, rb, k, c in SHAPES for p in ps]
    cnt: dict = {}
    with open(out, "a") as f, ProcessPoolExecutor(wk, mp_context=mp.get_context("fork")) as ex:
        for fu in as_completed([ex.submit(run_job, j) for j in jobs]):
            r = fu.result()
            cnt[r["period"], r["status"]] = cnt.get((r["period"], r["status"]), 0) + 1
            print(r["status"], r["period"], r["label"], r["dt"], r.get("verified", ""), r.get("rle", ""), flush=True)
            f.write(json.dumps(r) + "\n")
    print(dict(sorted(cnt.items())))


if __name__ == "__main__":
    main()
