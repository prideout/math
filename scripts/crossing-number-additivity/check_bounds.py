#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo"]
# ///
"""Verify additive crossing-number lower bounds across KnotInfo (<= 13 crossings).

usage: uv run check_bounds.py      (a few seconds)

Checks all additive (or shifted-additive) crossing-number lower bounds used in
workbook/crossing-number-additivity.md across the 12,965 nontrivial prime knots
with at most 13 crossings in KnotInfo:

1. Kauffman diagonal width:  kappa(K) = (M_+(K) + M_-(K)) / 2 <= c(K),
   strictly additive under connected sum, with equality iff K is adequate.
2. Kauffman z-degree:        deg_z F_K(a, z) <= c(K) - 1 (<= c(K) - 2 for
   prime non-alternating diagrams), plus leading z-coefficient shapes.
3. Arc index:                alpha(K) - 2 <= c(K) (alpha(K) <= c(K) for prime
   non-alternating knots; alpha(K_1 # K_2) = alpha(K_1) + alpha(K_2) - 2).
4. Seifert-braid bound:      2*g(K) + beta(K) - 1 <= c(K), strictly additive.
5. Jones span & Khovanov-width refinement:
   span V_K <= c(K), and span V_K + (w_Kh_red(K) - 1) <= c(K) (over Q and F_2).
6. Signed-crossing decomposition (Theorem 1):
   c_+(D) >= max(M_-/2, g + e_max/2, g + tau, g + s_Ras/2, (2/3)*(j_max + w_Kh - 1)),
   c_-(D) >= max(M_+/2, g - e_min/2, g - tau, g - s_Ras/2, (2/3)*(-j_min + w_Kh - 1)),
   plus the mixed exact classes C_{+-} and C_{-+}, Cromwell's positive-knot
   check, and hyperbolic volume comparison.
"""

import ast
from collections import Counter

from database_knotinfo import link_list

V_OCT = 3.663862376708876


def kauffman_stats(vec_str):
    """Return (deg_z, M_+, M_-, kappa, top_coeffs) from a KnotInfo Kauffman vector."""
    kv = ast.literal_eval(vec_str)
    zmin, zmax = kv[0], kv[1]
    m_plus = -10**9
    m_minus = -10**9
    for idx, z in enumerate(range(zmin, zmax + 1)):
        row = kv[2 + idx]
        amin = row[0]
        for k, val in enumerate(row[2:]):
            if val != 0:
                a = amin + k
                if a + z > m_plus:
                    m_plus = a + z
                if -a + z > m_minus:
                    m_minus = -a + z
    assert (m_plus + m_minus) % 2 == 0
    top = kv[-1][2:]
    while top and top[0] == 0:
        top.pop(0)
    while top and top[-1] == 0:
        top.pop()
    return zmax, m_plus, m_minus, (m_plus + m_minus) // 2, tuple(top)


def homfly_emin_emax(vec_str):
    """Return (e_min, e_max) of v-degrees in P_K(v, z).

    KnotInfo stores exponents of v^2, so we multiply by 2.
    """
    hv = ast.literal_eval(vec_str)
    return min(row[0] for row in hv[2:]) * 2, max(row[1] for row in hv[2:]) * 2


def reduced_khovanov_diagonals(vec_str):
    """Count diagonals q - 2*t supporting reduced Khovanov homology."""
    entries = ast.literal_eval(vec_str)
    diags = {q - 2 * t for num, _den, t, q in entries if num != 0}
    if not diags:
        return 0
    dmin, dmax = min(diags), max(diags)
    assert (dmax - dmin) % 2 == 0
    return (dmax - dmin) // 2 + 1


def main():
    rows = link_list()
    alt_checked = 0
    non_alt_by_c = Counter()
    adeq_by_c = Counter()
    kappa_gap1_by_c = Counter()
    kauff_tight_by_c = Counter()
    arc_tight_by_c = Counter()
    arc_tight_non_adeq_by_c = Counter()
    sb_known_by_c = Counter()
    sb_tight_by_c = Counter()
    sb_tight_non_adeq_by_c = Counter()
    alt_union_by_c = Counter()
    all_three_fail_by_c = Counter()

    kappa_gaps = Counter()
    arc_gaps = Counter()
    sb_gaps = Counter()
    jones_gaps = Counter()
    kh_jones_gaps = Counter()
    kh_improves = 0
    kh_checked = 0
    f2_beats_q = 0
    vol_beats_kappa = 0

    # Signed-crossing decomposition stats (c <= 12 where g and HOMFLY are complete)
    alt_signed_checked = 0
    alt_c_pm = 0
    alt_c_mp = 0
    alt_either_mixed = 0
    alt_both_mixed = 0
    nonalt_c_pm = Counter()
    nonalt_c_pm_nonadeq = Counter()
    nonalt_c_mp = Counter()
    nonalt_c_mp_nonadeq = Counter()
    nonalt_either_mixed = Counter()
    brand_new_exact = []
    pos_braid_check = [0, 0]
    pos_knot_check = [0, 0]

    # Leading z-coefficient shapes for Kauffman-tight prime knots
    sq_shape_knots = Counter()
    other_wide_shapes = Counter()

    worst_kappa = (2.0, None)
    worst_arc = (2.0, None)
    worst_sb = (2.0, None)
    worst_jones = (2.0, None)
    worst_kh_jones = (2.0, None)

    stubborn_small = []
    smallest_non_sb_alt = None

    for r in rows[2:]:  # skip header and unknot 0_1
        name = r["name"]
        c = int(r["crossing_number"])
        alt = r["alternating"] == "Y"
        adeq = r["adequate"] == "Y"

        deg_z, mp, mm, kappa, top_coeffs = kauffman_stats(r["kauffman_polynomial_vector"])
        assert kappa <= c, f"kappa > c on {name}"

        a_str = r["arc_index"].strip()
        alpha = int(a_str) if a_str.isdigit() else None

        g_str = r["three_genus"].strip()
        g = int(g_str) if g_str.isdigit() else None
        b_str = r["braid_index"].strip()
        sb = (2 * g + int(b_str) - 1) if (g is not None and b_str.isdigit()) else None
        if sb is not None:
            assert sb <= c, f"2g+beta-1 > c on {name}"

        j_str = r["jones_polynomial_vector"].strip()
        jspan = jmin = jmax = None
        if j_str:
            jv = ast.literal_eval(j_str)
            jmin, jmax = jv[0], jv[1]
            jspan = jmax - jmin
            assert jspan <= c, f"span V > c on {name}"

        kh_str = r["khovanov_reduced_rational_vector"].strip()
        kh_w = reduced_khovanov_diagonals(kh_str) if kh_str else None
        kh2_str = r["khovanov_reduced_mod2_vector"].strip()
        if kh_w is not None and kh2_str:
            if reduced_khovanov_diagonals(kh2_str) > kh_w:
                f2_beats_q += 1
        if jspan is not None and kh_w is not None:
            kh_checked += 1
            assert jspan + (kh_w - 1) <= c, f"span V + w_Kh - 1 > c on {name}"

        h_str = r["homfly_polynomial_vector"].strip()
        if g is not None and h_str:
            emin, emax = homfly_emin_emax(h_str)
            lp_list = [mm // 2, g + emax // 2]
            lm_list = [mp // 2, g - emin // 2]
            t_str = r["ozsvath_szabo_tau_invariant"].strip()
            if t_str and t_str.lstrip("-").isdigit():
                tau = int(t_str)
                lp_list.append(g + tau)
                lm_list.append(g - tau)
            s_str = r["rasmussen_invariant"].strip()
            if s_str and s_str.lstrip("-").isdigit():
                ras = int(s_str)
                lp_list.append(g + ras // 2)
                lm_list.append(g - ras // 2)
            if jmax is not None and kh_w is not None:
                lp_list.append((2 * (jmax + kh_w - 1)) / 3)
                lm_list.append((2 * (-jmin + kh_w - 1)) / 3)

            lp, lm = max(lp_list), max(lm_list)
            assert lp + lm <= c + 1e-9, f"Signed-crossing violation on {name}: {lp}+{lm} > {c}"

            in_pm = (g + emax // 2 + mp // 2 == c)
            in_mp = (mm // 2 + g - emin // 2 == c)
            if alt:
                alt_signed_checked += 1
                if in_pm:
                    alt_c_pm += 1
                if in_mp:
                    alt_c_mp += 1
                if in_pm or in_mp:
                    alt_either_mixed += 1
                if in_pm and in_mp:
                    alt_both_mixed += 1
            else:
                if in_pm:
                    nonalt_c_pm[c] += 1
                    if not adeq:
                        nonalt_c_pm_nonadeq[c] += 1
                if in_mp:
                    nonalt_c_mp[c] += 1
                    if not adeq:
                        nonalt_c_mp_nonadeq[c] += 1
                if in_pm or in_mp:
                    nonalt_either_mixed[c] += 1
                if (in_pm or in_mp) and (not adeq) and (sb is not None and sb < c):
                    brand_new_exact.append((name, c, int(lp), int(lm), kappa, sb))

            if r["positive_braid"] == "Y":
                pos_braid_check[0] += 1
                if (g + emax // 2 == c and mp == 0) or (g - emin // 2 == c and mm == 0):
                    pos_braid_check[1] += 1
            if r["positive"] == "Y":
                pos_knot_check[0] += 1
                if emin == 2 * g or emax == -2 * g:
                    pos_knot_check[1] += 1

        if alt:
            alt_checked += 1
            assert adeq, f"alternating not adequate on {name}"
            assert kappa == c, f"alternating kappa != c on {name}"
            assert deg_z == c - 1, f"alternating deg_z != c-1 on {name}"
            if alpha is not None:
                assert alpha == c + 2, f"alternating alpha != c+2 on {name}"
            if jspan is not None:
                assert jspan == c, f"alternating span V != c on {name}"
            if sb is not None and sb < c and smallest_non_sb_alt is None:
                smallest_non_sb_alt = (name, c, g, int(b_str), sb)
            continue

        # Non-alternating prime knots
        non_alt_by_c[c] += 1
        assert (kappa == c) == adeq, f"kappa == c differs from adequate on {name}"
        if adeq:
            adeq_by_c[c] += 1
        if kappa == c - 1:
            kappa_gap1_by_c[c] += 1
        if deg_z == c - 2:
            kauff_tight_by_c[c] += 1
            if len(top_coeffs) > 3:
                if top_coeffs == (1, 0, 2, 0, 1):
                    sq_shape_knots[c] += 1
                else:
                    other_wide_shapes[(c, top_coeffs)] += 1
        kappa_gaps[c - kappa] += 1
        if kappa / c < worst_kappa[0]:
            worst_kappa = (kappa / c, (name, c, kappa))

        v_str = r["volume"].strip()
        if v_str:
            try:
                if 2 + float(v_str) / V_OCT > kappa:
                    vol_beats_kappa += 1
            except ValueError:
                pass

        if alpha is not None:
            assert alpha <= c, f"non-alt alpha > c on {name}"
            arc_gaps[c - alpha] += 1
            if alpha == c:
                arc_tight_by_c[c] += 1
                if not adeq:
                    arc_tight_non_adeq_by_c[c] += 1
            if alpha / c < worst_arc[0]:
                worst_arc = (alpha / c, (name, c, alpha))

        if sb is not None:
            sb_known_by_c[c] += 1
            sb_gaps[c - sb] += 1
            if sb == c:
                sb_tight_by_c[c] += 1
                if not adeq:
                    sb_tight_non_adeq_by_c[c] += 1
            if sb / c < worst_sb[0]:
                worst_sb = (sb / c, (name, c, sb))

        if jspan is not None:
            jones_gaps[c - jspan] += 1
            if jspan / c < worst_jones[0]:
                worst_jones = (jspan / c, (name, c, jspan))
            if kh_w is not None:
                kh_lb = jspan + (kh_w - 1)
                kh_jones_gaps[c - kh_lb] += 1
                if kh_w > 1:
                    kh_improves += 1
                if kh_lb / c < worst_kh_jones[0]:
                    worst_kh_jones = (kh_lb / c, (name, c, jspan, kh_w))

        covered_with_alt = adeq or (alpha == c)
        if covered_with_alt:
            alt_union_by_c[c] += 1
        if not adeq and alpha != c and sb != c:
            all_three_fail_by_c[c] += 1
            if len(stubborn_small) < 10:
                stubborn_small.append((name, c, kappa, alpha, sb, jspan))

    cs = sorted(non_alt_by_c)
    print(f"Alternating prime knots verified (c <= 13): {alt_checked}")
    print(f"Smallest alternating knot with 2g+beta-1 < c: {smallest_non_sb_alt}")
    print()

    header = f"{'Metric':<40}" + "".join(f"{c:>7}" for c in cs) + f"{'Total':>8}"
    print(header)
    print("-" * len(header))

    def row_line(label, counter):
        tot = sum(counter[c] for c in cs)
        print(f"{label:<40}" + "".join(f"{counter[c]:>7}" for c in cs) + f"{tot:>8}")

    row_line("Nonalternating prime knots", non_alt_by_c)
    row_line("Adequate (kappa = c)", adeq_by_c)
    row_line("Kauffman diag gap 1 (kappa = c - 1)", kappa_gap1_by_c)
    row_line("Kauffman-tight (deg_z F = c - 2)", kauff_tight_by_c)
    row_line("Arc-tight (alpha = c)", arc_tight_by_c)
    row_line("  of which non-adequate", arc_tight_non_adeq_by_c)
    row_line("Seifert-braid known (g, beta)", sb_known_by_c)
    row_line("Seifert-braid-tight (2g+beta-1 = c)", sb_tight_by_c)
    row_line("  of which non-adequate", sb_tight_non_adeq_by_c)
    row_line("Signed-crossing class C_+- (c <= 12)", nonalt_c_pm)
    row_line("Signed-crossing class C_-+ (c <= 12)", nonalt_c_mp)
    row_line("Union C_+- U C_-+ (c <= 12)", nonalt_either_mixed)
    row_line("Adequate or arc-tight (A # K_0 exact)", alt_union_by_c)
    row_line("Fails adequate, arc-tight, and SB", all_three_fail_by_c)

    print()
    print("Signed-crossing decomposition (Theorem 1, c <= 12):")
    print(f"  Alternating checked: {alt_signed_checked}")
    print(f"  In C_+- : {alt_c_pm}  |  In C_-+ : {alt_c_mp}")
    print(f"  In C_+- U C_-+ : {alt_either_mixed} ({100*alt_either_mixed/alt_signed_checked:.1f}%)  |  Both: {alt_both_mixed}")
    print(f"  Positive knots with e_min = 2g (Cromwell): {pos_knot_check[1]}/{pos_knot_check[0]}")
    print(f"  Positive braids in C_+- (or mirror):       {pos_braid_check[1]}/{pos_braid_check[0]}")
    print(f"  Non-adequate, non-SB knots exact via Thm 1: {len(brand_new_exact)}")
    for item in brand_new_exact:
        print("   ", item)
    print()
    print("Leading z-coeff shapes of Kauffman-tight prime knots (a-span > 2):")
    print("  (a + 1/a)^2 shape by c:", dict(sorted(sq_shape_knots.items())))
    print("  other wide shapes:     ", dict(sorted(other_wide_shapes.items())))
    print()
    print("Additional negative checks (c <= 12):")
    print(f"  F_2 Khovanov width > Q Khovanov width: {f2_beats_q}")
    print(f"  Volume bound (2 + vol/v_oct) > kappa:  {vol_beats_kappa}")
    print()
    print("Gap distributions on nonalternating prime knots:")
    print("  c - kappa:", dict(sorted(kappa_gaps.items())))
    print("  c - alpha:", dict(sorted(arc_gaps.items())))
    print("  c - (2g+beta-1) [c<=12]:", dict(sorted(sb_gaps.items())))
    print("  c - span(V) [c<=12]:", dict(sorted(jones_gaps.items())))
    print("  c - (span(V)+w_Kh-1) [c<=12]:", dict(sorted(kh_jones_gaps.items())))
    print(f"  Khovanov width > 1 count (out of {kh_checked} checked): {kh_improves}")
    print()
    print("Worst ratios on nonalternating prime knots:")
    print("  min kappa / c:                ", worst_kappa)
    print("  min alpha / c:                ", worst_arc)
    print("  min (2g+beta-1) / c [c<=12]:  ", worst_sb)
    print("  min span(V) / c [c<=12]:      ", worst_jones)
    print("  min (span(V)+w_Kh-1)/c [<=12]:", worst_kh_jones)
    print()
    print("Smallest nonalternating knots failing adequate, arc-tight, and SB:")
    for item in stubborn_small:
        print(" ", item)


if __name__ == "__main__":
    main()
