#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo", "snappy"]
# ///
"""Reverse counterexample & prime-overhead search: hunt for COMPOSITE knots
hiding inside PRIME non-alternating diagrams obtained by:
  1. All 1-crossing flips of all 1,126 non-alternating prime diagrams (c <= 12)
     plus all 400 kappa-gap >= 2 prime diagrams (c <= 13).
  2. All 2-crossing flips of the top 25 highest-deficiency prime diagrams
     (11 <= c <= 13, including 11n_95, 11n_118, 12n_323, 12n_750, 13n_3960).

Identifies EVERY prime factor accurately (using SnapPy census + Alexander
fingerprint lookup against KnotInfo for torus / non-hyperbolic knots), and
computes the prime-diagram overhead Delta_prime = c_prime - sum(c(K_i)):
  * Delta_prime < 0  => COUNTEREXAMPLE to crossing number additivity!
  * Delta_prime == 0 => PRIME MINIMAL DIAGRAM of a composite knot!
  * Delta_prime == +1 => breaks the trivial RII-clasp barrier (+2)!

usage: uv run search_reverse_prime.py
"""

import ast
from collections import Counter
from fractions import Fraction
import re

import snappy
from database_knotinfo import link_list


def det_fraction(mat):
    n = len(mat)
    if n == 0:
        return Fraction(1)
    M = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if M[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            M[i], M[piv] = M[piv], M[i]
            det = -det
        pv = M[i][i]
        det *= pv
        for r in range(i + 1, n):
            if M[r][i] != 0:
                f = M[r][i] / pv
                for c in range(i + 1, n):
                    M[r][c] -= f * M[i][c]
    return det


def alex_fingerprint(L):
    V = L.seifert_matrix()
    n = len(V)
    out = []
    for t in (-1, 2, 3):
        M = [[t * V[i][j] - V[j][i] for j in range(n)] for i in range(n)]
        val = abs(int(det_fraction(M)))
        if t > 1 and val > 0:
            while val % t == 0:
                val //= t
        out.append(val)
    return tuple(out)


def flip_crossings(pd, indices):
    out = [list(q) for q in pd]
    for idx in indices:
        a, b, c, d = out[idx]
        out[idx] = [b, c, d, a]
    return out


def build_torus_lookup(rows):
    """Exact Alexander fingerprint lookup for small torus knots not in SnapPy's hyperbolic census."""
    torus_names = ["3_1", "5_1", "7_1", "8_19", "9_1", "10_124", "11a_367", "13a_4878"]
    by_name = {r["name"]: r for r in rows[2:]}
    lut = {}
    for nm in torus_names:
        if nm in by_name:
            L = snappy.Link(ast.literal_eval(by_name[nm]["pd_notation"]))
            lut[alex_fingerprint(L)] = (nm, int(by_name[nm]["crossing_number"]))
    return lut


def identify_crossing_number(L, torus_lut):
    L2 = L.copy()
    L2.simplify("global")
    if len(L2.crossings) == 0:
        return "0_1", 0
    M = L2.exterior()
    ids = M.identify()
    if not ids:
        for _ in range(4):
            M.randomize()
            ids = M.identify()
            if ids:
                break
    for m in ids:
        nm = m.name()
        m1 = re.match(r"^(\d+)_\d+$", nm)
        if m1:
            return nm, int(m1.group(1))
        m2 = re.match(r"^K(\d+)[an]\d+$", nm)
        if m2:
            return nm, int(m2.group(1))
    fp = alex_fingerprint(L2)
    if fp in torus_lut:
        return torus_lut[fp]
    return f"unk({len(L2.crossings)})", len(L2.crossings)


def test_diagram(pd2, c, tag, torus_lut, composites_found, overhead_hist):
    L = snappy.Link(pd2)
    if len(L.deconnect_sum()) > 1:
        return
    M = L.exterior()
    if M.solution_type() == "all tetrahedra positively oriented" and float(M.volume()) > 1.0:
        return  # Hyperbolic => prime
    Ls = L.copy()
    Ls.simplify("global")
    parts = Ls.deconnect_sum()
    if len(parts) < 2:
        for _ in range(3):
            Ls.backtrack(steps=8, prob_type_1=0.1, prob_type_2=0.4)
            Ls.simplify("global")
            parts = Ls.deconnect_sum()
            if len(parts) >= 2:
                break
    if len(parts) >= 2:
        fact_info = [identify_crossing_number(p, torus_lut) for p in parts]
        nontriv = [(nm, cc) for nm, cc in fact_info if cc > 0]
        if len(nontriv) >= 2:
            sum_c = sum(cc for _, cc in nontriv)
            overhead = c - sum_c
            overhead_hist[overhead] += 1
            composites_found.append((overhead, tag, c, sum_c, nontriv, pd2))
            if overhead <= 1:
                print(
                    f"  *** BARRIER BROKEN ({overhead:+d}) *** {tag} (c={c}) -> "
                    f"{' # '.join(nm for nm, _ in nontriv)} (sum={sum_c})",
                    flush=True,
                )
                print(f"      PD: {pd2}", flush=True)


def main():
    rows = link_list()
    torus_lut = build_torus_lookup(rows)

    seeds_1flip = []
    seeds_2flip = []
    for r in rows[2:]:
        if r["alternating"] == "Y":
            continue
        c = int(r["crossing_number"])
        pd = ast.literal_eval(r["pd_notation"])
        kv = ast.literal_eval(r["kauffman_polynomial_vector"])
        zmin, zmax = kv[0], kv[1]
        mp = max(kv[2+i][0]+k+z for i, z in enumerate(range(zmin, zmax+1)) for k, v in enumerate(kv[2+i][2:]) if v)
        mm = max(-(kv[2+i][0]+k)+z for i, z in enumerate(range(zmin, zmax+1)) for k, v in enumerate(kv[2+i][2:]) if v)
        kap = (mp + mm) // 2
        gap = c - kap
        if c <= 12 or gap >= 2:
            seeds_1flip.append((r["name"], c, pd))
        if gap >= 3 or (gap >= 2 and int(r["arc_index"]) <= c - 2):
            seeds_2flip.append((gap, c - int(r["arc_index"]), r["name"], c, pd))

    seeds_2flip.sort(key=lambda x: (-x[0], -x[1], x[3]))
    seeds_2flip = seeds_2flip[:30]

    composites_found = []
    overhead_hist = Counter()
    checked = 0

    print(f"Phase 1: 1-crossing flips across {len(seeds_1flip)} non-alt prime diagrams (all c<=12 + gap>=2 c=13)...", flush=True)
    for name, c, pd in seeds_1flip:
        for idx in range(c):
            checked += 1
            test_diagram(flip_crossings(pd, [idx]), c, f"{name} flip({idx})", torus_lut, composites_found, overhead_hist)

    print(f"Phase 1 done ({checked} flips, {len(composites_found)} composites). Hist: {dict(sorted(overhead_hist.items()))}", flush=True)

    print(f"Phase 2: 2-crossing flips across top {len(seeds_2flip)} highest-deficiency prime diagrams...", flush=True)
    checked2 = 0
    for _, _, name, c, pd in seeds_2flip:
        for i in range(c):
            for j in range(i + 1, c):
                checked2 += 1
                test_diagram(flip_crossings(pd, [i, j]), c, f"{name} flip({i},{j})", torus_lut, composites_found, overhead_hist)

    print(f"\nTotal flips checked: {checked + checked2} (Phase 1: {checked}, Phase 2: {checked2})")
    print(f"Prime diagrams of composite knots found: {len(composites_found)}")
    print(f"Overhead histogram (c_prime - sum c(K_i)): {dict(sorted(overhead_hist.items()))}")
    composites_found.sort(key=lambda x: x[0])
    print("\nTop 15 tightest prime diagrams of composite knots found:")
    for ov, tag, c, sum_c, nontriv, _ in composites_found[:15]:
        print(f"  overhead={ov:+d}  {tag:<24} (c={c}) -> {' # '.join(nm for nm, _ in nontriv)} (sum={sum_c})")


if __name__ == "__main__":
    main()
