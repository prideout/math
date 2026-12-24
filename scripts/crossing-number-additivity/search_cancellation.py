#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo", "snappy"]
# ///
"""Search for crossing-number cancellation c(K_1 # K_2) < c(K_1) + c(K_2) on
high-deficiency non-adequate composite knots using SnapPy/Spherogram.

For each candidate pair (K_1, K_2), we form the connected sum across multiple
choices of connecting arcs (to vary the initial local entanglement), run
randomized Reidemeister-move walks with temporary crossing increases
(`backtrack`), and apply `simplify('global')` after each walk.

usage: uv run search_cancellation.py [trials_per_pair]   (default 40)
"""

import ast
import random
import sys

import snappy
from database_knotinfo import link_list


def make_link(pd, mirror=False):
    L = snappy.Link(pd)
    if mirror:
        L = L.mirror()
    return L


def search_pair(name1, pd1, mir1, name2, pd2, mir2, expected, trials=40):
    best = expected
    best_pd = None
    for t in range(trials):
        L1 = make_link(pd1, mir1)
        L2 = make_link(pd2, mir2)
        # Mildly perturb each factor before summing to vary the attachment site
        if t > 0:
            L1.backtrack(steps=4, prob_type_1=0.2, prob_type_2=0.4)
            L2.backtrack(steps=4, prob_type_1=0.2, prob_type_2=0.4)
        L = L1.connected_sum(L2)
        L.simplify("global")
        if len(L.crossings) < best:
            best = len(L.crossings)
            best_pd = L.PD_code()
        # Run 3 stages of backtrack + global simplification (allows crossing spikes)
        for steps, p1, p2 in ((12, 0.15, 0.45), (24, 0.1, 0.4), (40, 0.1, 0.35)):
            L.backtrack(steps=steps, prob_type_1=p1, prob_type_2=p2)
            L.simplify("global")
            if len(L.crossings) < best:
                best = len(L.crossings)
                best_pd = L.PD_code()
    tag1 = f"bar({name1})" if mir1 else name1
    tag2 = f"bar({name2})" if mir2 else name2
    status = "CANCELLATION FOUND!!" if best < expected else "no drop"
    print(f"{tag1 + ' # ' + tag2:<28} expected={expected:>2}  best={best:>2}  ({trials} trials)  {status}")
    if best_pd is not None:
        print("  DROPPED PD:", best_pd)
    return best < expected


def main():
    random.seed(20261224)
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    rows = link_list()
    by_name = {
        r["name"]: (int(r["crossing_number"]), ast.literal_eval(r["pd_notation"]))
        for r in rows[2:]
        if r["pd_notation"].strip()
    }

    candidates = [
        ("3_1", False, "9_42", False),
        ("3_1", False, "9_42", True),
        ("3_1", False, "9_46", False),
        ("5_2", False, "8_19", False),
        ("9_42", False, "9_42", True),
        ("9_46", False, "9_46", False),
        ("9_46", False, "9_46", True),
        ("10_132", False, "10_132", True),
        ("11n_19", False, "11n_19", True),
        ("12n_242", False, "12n_242", True),
        ("13n_3960", False, "13n_3960", True),
        ("13n_3960", False, "13n_3960", False),
    ]

    found_any = False
    for n1, m1, n2, m2 in candidates:
        c1, pd1 = by_name[n1]
        c2, pd2 = by_name[n2]
        if search_pair(n1, pd1, m1, n2, pd2, m2, c1 + c2, trials=trials):
            found_any = True
    print(f"\nAny cancellation found: {found_any}")


if __name__ == "__main__":
    main()
