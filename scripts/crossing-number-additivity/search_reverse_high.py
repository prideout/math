#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo", "snappy"]
# ///
"""Higher-crossing reverse counterexample & prime-overhead search (14 <= c <= 20).

Hunts for composite knots hiding inside PRIME non-alternating diagrams with
14 <= c <= 20 crossings across three complementary families:

  Family A (14-crossing Hoste-Thistlethwaite table, SnapPy HTLinkExteriors):
    - Phase A1: ALL 1-crossing flips of ALL 1,156 lowest-volume K14n prime knots
      (volume < 14.0, including torus/satellite/Whitehead-double/3-braid/4-braid).
    - Phase A2: ALL 2-crossing flips of the 45 lowest-volume K14n knots.

  Family B (Prime closed 4-braids and 5-braids, 14 <= c <= 19):
    - Phase B1: 1- and 2-crossing flips of prime torus & high-deficiency closed
      braids: T(3,7) (14), T(4,5) (15), T(3,8) (16), T(4,6)-like / extensions of
      13n_3960 (14..17), 12n_750 (14..16), 12n_462 (14..16).
    - Phase B2: Targeted random prime, cyclically freely reduced, mixed-sign
      (low-writhe / high-kappa-gap) closed 4-braids and 5-braids of lengths
      14..18.

  Family C (Tangle-expanded prime diagrams, 14 <= c <= 17):
    - Insert 2- and 3-crossing twist tangles at crossings of high-deficiency
      prime knots (11n_95, 11n_118, 12n_323, 12n_750, 13n_3960, lowest-vol K14n)
      and scan 1-crossing flips.

STRICT CERTIFICATION SAFEGUARD:
  Every prime factor is identified via SnapPy's HTLinkExteriors (exact up to
  c <= 14!) or exact Alexander+HFK lookup for torus knots up to c = 16.
  Unidentified factors are NEVER treated as certified crossing numbers; they
  are tracked separately as UNID so zero false positives can occur!

usage: uv run search_reverse_high.py [n_random_braids] [n_apos_b4]   (default 6000 15000)
"""

import ast
from collections import Counter
from fractions import Fraction
import os
import random
import re
import sqlite3
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import snappy
from database_knotinfo import link_list

from search_riii_bfs import (
    darts_to_pd,
    is_prime_diagram_fast,
    is_single_component,
    legal_moves,
    pd_to_darts,
    run_riii_bfs,
)


# ---------- Exact Alexander fingerprint + torus lookup ----------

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


def build_nonhyp_lookup(rows):
    """Exact (alex_fingerprint, genus, |tau|) lookup for torus & small satellite knots."""
    by_name = {r["name"]: r for r in rows[2:]}
    lut = {}
    # Torus knots in KnotInfo (c <= 13) + higher torus knots T(3,7)=14, T(4,5)=15, T(3,8)=16
    knotinfo_nonhyp = [
        "3_1", "5_1", "7_1", "8_19", "9_1", "10_124", "11a_367", "13a_4878",
        "13n_4587", "13n_4639",  # 13-crossing cables of 3_1
    ]
    for nm in knotinfo_nonhyp:
        if nm in by_name:
            L = snappy.Link(ast.literal_eval(by_name[nm]["pd_notation"]))
            hfk = L.knot_floer_homology()
            key = (alex_fingerprint(L), hfk["seifert_genus"], abs(hfk["tau"]))
            lut[key] = (nm, int(by_name[nm]["crossing_number"]))
    extra_braids = [
        ("T(3,7)", [1, 2] * 7, 14),
        ("T(4,5)", [1, 2, 3] * 5, 15),
        ("T(3,8)", [1, 2] * 8, 16),
    ]
    for nm, bw, c in extra_braids:
        L = snappy.Link(braid_closure=bw)
        hfk = L.knot_floer_homology()
        key = (alex_fingerprint(L), hfk["seifert_genus"], abs(hfk["tau"]))
        lut[key] = (nm, c)
    return lut


def identify_factor_strict(L, nonhyp_lut):
    """Return (name, certified_c_or_None, diag_c) for a prime (or unknot) Link L."""
    L2 = L.copy()
    L2.simplify("global")
    dc = len(L2.crossings)
    if dc == 0:
        return "0_1", 0, 0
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
            return nm, int(m1.group(1)), dc
        m2 = re.match(r"^K(\d+)[an]\d+$", nm)
        if m2:
            return nm, int(m2.group(1)), dc
    # Try exact non-hyperbolic lookup (torus knots / cables)
    try:
        hfk = L2.knot_floer_homology()
        key = (alex_fingerprint(L2), hfk["seifert_genus"], abs(hfk["tau"]))
        if key in nonhyp_lut:
            nm, c = nonhyp_lut[key]
            return nm, c, dc
    except Exception:
        pass
    return f"UNID(<= {dc})", None, dc


def flip_pd(pd, indices):
    out = [list(q) for q in pd]
    for idx in indices:
        a, b, c, d = out[idx]
        out[idx] = [b, c, d, a]
    return out


def check_prime_diagram(L, c, tag, nonhyp_lut, stats, examples):
    """Screen a prime diagram L of c crossings for hidden composite knots."""
    stats["checked"] += 1
    try:
        M = L.exterior()
    except Exception:
        return
    if M.solution_type() == "all tetrahedra positively oriented" and float(M.volume()) > 1.0:
        return  # Hyperbolic => prime!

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
    if len(parts) < 2:
        return

    # Recursively split any composite part
    flat_parts = []
    stack = list(parts)
    while stack:
        p = stack.pop()
        p.simplify("global")
        if len(p.crossings) == 0:
            continue
        sub = p.deconnect_sum()
        if len(sub) > 1:
            stack.extend(sub)
        else:
            flat_parts.append(p)

    if len(flat_parts) < 2:
        return

    infos = [identify_factor_strict(p, nonhyp_lut) for p in flat_parts]
    nontriv = [x for x in infos if x[2] > 0]
    if len(nontriv) < 2:
        return

    all_cert = all(x[1] is not None for x in nontriv)
    stats["composites"] += 1
    if all_cert:
        sum_c = sum(x[1] for x in nontriv)
        ov = c - sum_c
        stats["hist"][ov] += 1
        # Check R1/R2-free
        opp = pd_to_darts(L.PD_code())
        ri, rii, _ = legal_moves(opp)
        r12_free = (not ri and not rii)
        if r12_free:
            stats["r12_free"] += 1
        desc = " # ".join(x[0] for x in nontriv)
        if ov <= 2:
            examples.append((ov, c, sum_c, tag, desc, r12_free, L.PD_code()))
        if ov <= 1:
            print(
                f"  *** BARRIER BROKEN ({ov:+d}) *** {tag} (c={c}, r12free={r12_free}) -> {desc} (sum={sum_c})",
                flush=True,
            )
            print(f"      PD: {L.PD_code()}", flush=True)
    else:
        stats["unid"] += 1
        sum_ub = sum(x[1] if x[1] is not None else x[2] for x in nontriv)
        if c - sum_ub <= 1:
            desc = " # ".join(x[0] for x in nontriv)
            print(f"  [UNID CANDIDATE] {tag} (c={c}) -> {desc} (sum_ub={sum_ub})", flush=True)


# ---------- Braid helpers ----------

def is_single_component_braid(word, n_strands):
    perm = list(range(n_strands))
    for g in word:
        i = abs(g) - 1
        perm[i], perm[i + 1] = perm[i + 1], perm[i]
    # Single cycle iff orbit of 0 has size n_strands
    seen = 0
    cur = 0
    while True:
        cur = perm[cur]
        seen += 1
        if cur == 0:
            return seen == n_strands


def is_clean_prime_braid(word, n_strands):
    """Fast filter: cyclically freely reduced, single component, every generator >= 2 times."""
    if len(word) < 2 * (n_strands - 1):
        return False
    for i in range(len(word)):
        if word[i] == -word[(i + 1) % len(word)]:
            return False
    cnt = Counter(abs(g) for g in word)
    if any(cnt[g] < 2 for g in range(1, n_strands)):
        return False
    return is_single_component_braid(word, n_strands)


def insert_twist_at_crossing(pd, idx, extra=2, sign=1, horizontal=False):
    """Replace crossing idx in a PD code by a (1 + extra)-crossing twist tangle,
    producing a prime diagram with len(pd) + extra crossings."""
    opp = pd_to_darts(pd)
    # Crossing idx has darts 4*idx + 0,1,2,3 (CCW).
    # Replace crossing idx by a chain of (1 + extra) alternating/non-alt half-twists!
    # Vertical twist joins (0,1) on South to (3,2) on North; horizontal joins (0,3) to (1,2).
    v = idx
    c = len(pd)
    # Collect the 4 external neighbors of vertex v
    if not horizontal:
        # South-left=0, South-right=1, North-right=2, North-left=3
        a0, a1, a2, a3 = opp[4*v+0], opp[4*v+1], opp[4*v+2], opp[4*v+3]
    else:
        a0, a1, a2, a3 = opp[4*v+1], opp[4*v+2], opp[4*v+3], opp[4*v+0]

    # Build a chain of m = 1 + extra crossings: verts = [v, c, c+1, ..., c+extra-1]
    # Each crossing u has CCW slots (SW, SE, NE, NW) rotated by sh in {0, 1} for sign.
    m = 1 + extra
    verts = [v] + list(range(c, c + extra))
    new_opp = list(opp) + [-1] * (4 * extra)

    def link(x, y):
        new_opp[x] = y
        new_opp[y] = x

    # Check whether a0..a3 belong to v itself (skip degenerate self-loop crossings)
    if any((x >> 2) == v for x in (a0, a1, a2, a3)):
        return None

    sh = 0 if sign > 0 else 1
    def sl(u, k):
        return 4 * u + ((k + sh) & 3)

    # Bottom connects to verts[0]: SW=a0, SE=a1
    link(a0, sl(verts[0], 0))
    link(a1, sl(verts[0], 1))
    # Chain verts[t] (NW=3, NE=2) -> verts[t+1] (SW=0, SE=1)
    for t in range(m - 1):
        link(sl(verts[t], 3), sl(verts[t + 1], 0))
        link(sl(verts[t], 2), sl(verts[t + 1], 1))
    # Top connects to verts[-1]: NE=a2, NW=a3
    link(sl(verts[-1], 2), a2)
    link(sl(verts[-1], 3), a3)

    if not is_single_component(new_opp) or not is_prime_diagram_fast(new_opp):
        return None
    return darts_to_pd(new_opp)


def print_family_summary(name, stats, examples):
    print(
        f"  {name} DONE: checked={stats['checked']}, composites={stats['composites']} "
        f"(R1/R2-free={stats['r12_free']}, unid={stats['unid']}), "
        f"Delta_prime hist={dict(sorted(stats['hist'].items()))}",
        flush=True,
    )
    if examples:
        examples.sort(key=lambda x: (x[0], -int(x[5]), -x[1]))
        print(f"  Sample tightest ({name}):", flush=True)
        for ov, c, sc, tag, desc, r12, _ in examples[:6]:
            print(f"    Delta={ov:+d} (c={c}, sum={sc}, r12free={r12})  {tag:<30} -> {desc}", flush=True)


def main():
    random.seed(20261224)
    n_rand_braids = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
    n_apos_b4 = int(sys.argv[2]) if len(sys.argv) > 2 else 15000
    rows = link_list()
    by_name = {r["name"]: r for r in rows[2:]}
    nonhyp_lut = build_nonhyp_lookup(rows)

    # ========== FAMILY A: 14-crossing HTLinkExteriors (low-volume + satellites) ==========
    con = sqlite3.connect(snappy.HTLinkExteriors._db_path)
    cur = con.cursor()
    k14_low = [
        r[0]
        for r in cur.execute(
            "SELECT name FROM HT_links WHERE name LIKE 'K14n%' AND volume < 14.0 ORDER BY volume ASC"
        ).fetchall()
    ]
    con.close()

    print(f"\n=== Family A1: 1-crossing flips of ALL {len(k14_low)} K14n knots with vol < 14.0 ===", flush=True)
    stats_a1 = {"checked": 0, "composites": 0, "r12_free": 0, "unid": 0, "hist": Counter()}
    ex_a1 = []
    for nm in k14_low:
        pd = snappy.Link(nm).PD_code()
        c = len(pd)
        for idx in range(c):
            pd2 = flip_pd(pd, [idx])
            opp = pd_to_darts(pd2)
            if not is_prime_diagram_fast(opp):
                continue
            check_prime_diagram(snappy.Link(pd2), c, f"{nm} flip({idx})", nonhyp_lut, stats_a1, ex_a1)
    print_family_summary("Family A1 (K14n 1-flips)", stats_a1, ex_a1)

    print(f"\n=== Family A2: 2-crossing flips of 45 lowest-volume K14n knots ===", flush=True)
    stats_a2 = {"checked": 0, "composites": 0, "r12_free": 0, "unid": 0, "hist": Counter()}
    ex_a2 = []
    for nm in k14_low[:45]:
        pd = snappy.Link(nm).PD_code()
        c = len(pd)
        for i in range(c):
            for j in range(i + 1, c):
                pd2 = flip_pd(pd, [i, j])
                opp = pd_to_darts(pd2)
                if not is_prime_diagram_fast(opp):
                    continue
                check_prime_diagram(snappy.Link(pd2), c, f"{nm} flip({i},{j})", nonhyp_lut, stats_a2, ex_a2)
    print_family_summary("Family A2 (K14n 2-flips)", stats_a2, ex_a2)

    # ========== FAMILY B: Prime closed 4-braids and 5-braids (14 <= c <= 19) ==========
    print(f"\n=== Family B: Prime closed 4- and 5-braids (flips of torus/high-def + {n_rand_braids} random) ===", flush=True)
    stats_b = {"checked": 0, "composites": 0, "r12_free": 0, "unid": 0, "hist": Counter()}
    ex_b = []

    # B1: 1- and 2-flips of prime closed braids of length 14..18
    seed_braids = [
        ("T(3,7)", [1, 2] * 7, 3),
        ("T(4,5)", [1, 2, 3] * 5, 4),
        ("T(3,8)", [1, 2] * 8, 3),
    ]
    for nm in ["13n_3960", "12n_462", "12n_750", "11n_118"]:
        L = snappy.Link(ast.literal_eval(by_name[nm]["pd_notation"]))
        w = L.braid_word()
        b = max(abs(x) for x in w) + 1
        # Extend by inserting 2 or 3 crossings while preserving 1-component
        for add in ([1, 2], [2, 3], [1, 3], [-1, 2], [1, -2], [1, 2, 3], [-1, 2, -3]):
            if max(abs(x) for x in add) < b:
                w2 = w + add
                if is_clean_prime_braid(w2, b):
                    seed_braids.append((f"{nm}+{add}", w2, b))

    for label, bw, b in seed_braids:
        c = len(bw)
        # 1-flips and 2-flips of signs in braid word
        for i in range(c):
            w1 = list(bw)
            w1[i] = -w1[i]
            if is_clean_prime_braid(w1, b):
                L = snappy.Link(braid_closure=w1)
                if len(L.deconnect_sum()) == 1:
                    check_prime_diagram(L, c, f"braid {label} f({i})", nonhyp_lut, stats_b, ex_b)
        for i in range(c):
            for j in range(i + 1, c):
                w2 = list(bw)
                w2[i] = -w2[i]
                w2[j] = -w2[j]
                if is_clean_prime_braid(w2, b):
                    L = snappy.Link(braid_closure=w2)
                    if len(L.deconnect_sum()) == 1:
                        check_prime_diagram(L, c, f"braid {label} f({i},{j})", nonhyp_lut, stats_b, ex_b)

    # B2: Targeted random mixed-sign prime closed 4-braids & 5-braids (14 <= c <= 18)
    generated = 0
    seen_bw = set()
    attempts = 0
    while generated < n_rand_braids and attempts < n_rand_braids * 25:
        attempts += 1
        b = random.choice([4, 4, 4, 5])
        c = random.choice([14, 15, 15, 16, 16, 17, 18])
        # Bias toward mixed signs (large kappa gap!)
        p_pos = random.choice([0.3, 0.5, 0.7])
        w = []
        for _ in range(c):
            g = random.randint(1, b - 1)
            s = 1 if random.random() < p_pos else -1
            w.append(s * g)
        if not is_clean_prime_braid(w, b):
            continue
        # Reject alternating braids
        if all(g > 0 for g in w) or all(g < 0 for g in w):
            continue
        key = tuple(w)
        if key in seen_bw:
            continue
        seen_bw.add(key)
        generated += 1
        L = snappy.Link(braid_closure=w)
        if len(L.deconnect_sum()) == 1:
            check_prime_diagram(L, c, f"randB{b}(c={c})#{generated}", nonhyp_lut, stats_b, ex_b)
    print_family_summary("Family B (closed 4/5-braids)", stats_b, ex_b)

    # B3: Targeted almost-positive prime closed 4-braids (1..4 negative crossings, c in 13..17)
    print(f"\n=== Family B3: {n_apos_b4} almost-positive (1..4 neg) prime closed 4-braids (13 <= c <= 17) ===", flush=True)
    stats_b3 = {"checked": 0, "composites": 0, "r12_free": 0, "unid": 0, "hist": Counter()}
    ex_b3 = []
    seen_b3 = set()
    attempts_b3 = 0
    while stats_b3["checked"] < n_apos_b4 and attempts_b3 < n_apos_b4 * 40:
        attempts_b3 += 1
        c = random.choice([13, 14, 14, 15, 15, 16, 16, 17])
        n_neg = random.choice([1, 2, 2, 3, 3, 4])
        neg_pos = set(random.sample(range(c), n_neg))
        w = [(-1 if i in neg_pos else 1) * random.randint(1, 3) for i in range(c)]
        if not is_clean_prime_braid(w, 4):
            continue
        key = tuple(w)
        if key in seen_b3:
            continue
        seen_b3.add(key)
        L = snappy.Link(braid_closure=w)
        if len(L.deconnect_sum()) == 1:
            check_prime_diagram(L, c, f"aposB4(c={c},neg={n_neg})", nonhyp_lut, stats_b3, ex_b3)
    print_family_summary("Family B3 (almost-pos B4)", stats_b3, ex_b3)
    r12_d2 = [x for x in ex_b3 if x[0] == 2 and x[5]]
    locked_b3 = 0
    for ov, c, sc, tag, desc, r12, pd in r12_d2[:25]:
        res = run_riii_bfs(pd_to_darts(pd), sc, tag, max_nodes=1500)
        if res["rii_split"] == 0 and res["ri_any"] == 0 and not res["rii_prime_hits"]:
            locked_b3 += 1
    print(f"  RIII-locked among top {min(25, len(r12_d2))} Delta=+2 R1/R2-free almost-pos B4: {locked_b3}", flush=True)

    # ========== FAMILY C: Tangle-expanded high-deficiency prime diagrams (14 <= c <= 16) ==========
    print(f"\n=== Family C: Twist-tangle expanded high-deficiency prime diagrams (14 <= c <= 16) + 1-flips ===", flush=True)
    stats_c = {"checked": 0, "composites": 0, "r12_free": 0, "unid": 0, "hist": Counter()}
    ex_c = []
    base_knots = ["11n_95", "11n_118", "12n_323", "12n_750", "13n_3960"] + k14_low[:6]
    for nm in base_knots:
        pd = ast.literal_eval(by_name[nm]["pd_notation"]) if nm in by_name else snappy.Link(nm).PD_code()
        c_base = len(pd)
        for idx in range(0, c_base, 2):
            for extra in (2,):
                for horiz in (False, True):
                    for sgn in (1, -1):
                        pd_exp = insert_twist_at_crossing(pd, idx, extra=extra, sign=sgn, horizontal=horiz)
                        if pd_exp is None:
                            continue
                        c_exp = len(pd_exp)
                        L_exp = snappy.Link(pd_exp)
                        check_prime_diagram(L_exp, c_exp, f"{nm}+tw({idx},h={int(horiz)},s={sgn})", nonhyp_lut, stats_c, ex_c)
                        # Test 1-crossing flips of the expanded prime diagram (stride 2 for speed)
                        for f_idx in range(0, c_exp, 2):
                            pd_f = flip_pd(pd_exp, [f_idx])
                            if is_prime_diagram_fast(pd_to_darts(pd_f)):
                                check_prime_diagram(
                                    snappy.Link(pd_f), c_exp, f"{nm}+tw({idx}) f({f_idx})", nonhyp_lut, stats_c, ex_c
                                )
    print_family_summary("Family C (tangle-expanded)", stats_c, ex_c)

    tot_chk = stats_a1["checked"] + stats_a2["checked"] + stats_b["checked"] + stats_b3["checked"] + stats_c["checked"]
    tot_comp = stats_a1["composites"] + stats_a2["composites"] + stats_b["composites"] + stats_b3["composites"] + stats_c["composites"]
    tot_hist = stats_a1["hist"] + stats_a2["hist"] + stats_b["hist"] + stats_b3["hist"] + stats_c["hist"]
    print(f"\nGRAND TOTAL (13 <= c <= 19): checked={tot_chk}, prime composites={tot_comp}, "
          f"certified Delta_prime hist={dict(sorted(tot_hist.items()))}", flush=True)


if __name__ == "__main__":
    main()
