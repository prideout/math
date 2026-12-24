#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo", "snappy"]
# ///
"""Counterexample and prime-overhead search via Grid-Diagram (Dynnikov) Intertwining.

Given minimal grid diagrams G_1 (size a_1) and G_2 (size a_2) from KnotInfo,
we construct the exact minimal composite grid diagram G_1 # G_2 of size
N = a_1 + a_2 - 2 (Cromwell's theorem). We then run simulated annealing using
exact Dynnikov grid moves:
  - non-interleaving adjacent row commutations,
  - non-interleaving adjacent column commutations,
  - cyclic row and column shifts (globally sweeping strands over infinity on S^2).

Every Dynnikov move is an exact knot isotopy (double-checked against the exact
Alexander fingerprint via Seifert matrix). On low-crossing states visited during
annealing, we convert the grid diagram directly to a planar snappy.Link and run
optimize_overcrossings() + simplify('global'), tracking:
  - best overall crossing number c_found (counterexample iff c_found < c_1 + c_2),
  - best raw grid crossing number c_grid,
  - best PRIME diagram crossing number c_prime (overhead Delta_prime = c_prime - sum c_i).

usage: uv run search_grid_intertwined.py [sa_steps]   (default 25000)
"""

import ast
from fractions import Fraction
import math
import random
import sys

import snappy
from database_knotinfo import link_list


# ---------- Exact Alexander fingerprint for knot-type certification ----------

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


# ---------- Grid representation: rows[r] = (c1, c2) with c1 < c2 ----------

def parse_knotinfo_grid(grid_str):
    pts = ast.literal_eval(grid_str)
    n = max(r for r, _ in pts)
    by_row = [[] for _ in range(n)]
    for r, c in pts:
        by_row[r - 1].append(c - 1)
    rows = [tuple(sorted(cs)) for cs in by_row]
    assert all(len(x) == 2 for x in rows)
    return rows


def mirror_grid(rows):
    """Reverse column order (reflects diagram in the plane -> mirror image)."""
    n = len(rows)
    return [tuple(sorted((n - 1 - c1, n - 1 - c2))) for c1, c2 in rows]


def grid_cols(rows):
    n = len(rows)
    by_col = [[] for _ in range(n)]
    for r, (c1, c2) in enumerate(rows):
        by_col[c1].append(r)
        by_col[c2].append(r)
    return [tuple(sorted(rs)) for rs in by_col]


def grid_crossings(rows):
    """Count vertical-over-horizontal crossings in O(N^2)."""
    cols = grid_cols(rows)
    total = 0
    for c, (r1, r2) in enumerate(cols):
        for r in range(r1 + 1, r2):
            c1, c2 = rows[r]
            if c1 < c < c2:
                total += 1
    return total


def connect_sum_grids(rows1, rows2):
    """Cromwell connected sum of N1 x N1 and N2 x N2 grids -> (N1 + N2 - 2) grid.

    Glues the rightmost vertical segment (col N1 - 1) of G1 to the leftmost
    vertical segment (col 0) of G2, merging their two endpoint rows and
    deleting both glued vertical segments.
    """
    n1, n2 = len(rows1), len(rows2)
    cols1 = grid_cols(rows1)
    cols2 = grid_cols(rows2)
    a, b = cols1[n1 - 1]   # rows in G1 containing col n1 - 1 (a < b)
    c_row, d = cols2[0]    # rows in G2 containing col 0 (c_row < d)

    def other(pair, val):
        return pair[1] if pair[0] == val else pair[0]

    ca = other(rows1[a], n1 - 1)
    cb = other(rows1[b], n1 - 1)
    ec = other(rows2[c_row], 0) + (n1 - 2)  # shift G2 cols 1..n2-1 -> n1-1..n1+n2-3
    ed = other(rows2[d], 0) + (n1 - 2)

    out = []
    # Below merged row 1
    for r in range(0, a):
        out.append(rows1[r])
    for r in range(0, c_row):
        x, y = rows2[r]
        out.append((x + n1 - 2, y + n1 - 2))
    # Merged row 1: a of G1 + c_row of G2
    out.append((ca, ec))
    # Strictly between merged rows
    for r in range(a + 1, b):
        out.append(rows1[r])
    for r in range(c_row + 1, d):
        x, y = rows2[r]
        out.append((x + n1 - 2, y + n1 - 2))
    # Merged row 2: b of G1 + d of G2
    out.append((cb, ed))
    # Above merged row 2
    for r in range(b + 1, n1):
        out.append(rows1[r])
    for r in range(d + 1, n2):
        x, y = rows2[r]
        out.append((x + n1 - 2, y + n1 - 2))

    assert len(out) == n1 + n2 - 2
    return out


def grid_to_link(rows):
    """Convert grid diagram directly to a snappy.Link (vertical OVER horizontal)."""
    n = len(rows)
    cols = grid_cols(rows)

    # Trace the knot around corners: (r, c) alternating horizontal & vertical moves
    start = (0, rows[0][0])
    # Collect oriented sequence of segments (each segment is a list of crossing ids)
    cross_id = {}
    cid = 0
    for c, (r1, r2) in enumerate(cols):
        for r in range(r1 + 1, r2):
            c1, c2 = rows[r]
            if c1 < c < c2:
                cross_id[(r, c)] = cid
                cid += 1

    if cid == 0:
        return snappy.Link([])

    # Walk the closed curve: start at corner (0, rows[0][0]), first go horizontal
    # Record each crossing visit with (cid, is_vertical, direction)
    # Direction: for horizontal, +1 = left->right, -1 = right->left
    #            for vertical,   +1 = bottom->top, -1 = top->bottom
    visits = []
    cur_r, cur_c = start
    horiz = True
    while True:
        if horiz:
            c1, c2 = rows[cur_r]
            nxt_c = c2 if cur_c == c1 else c1
            step = 1 if nxt_c > cur_c else -1
            for c in range(cur_c + step, nxt_c, step):
                if (cur_r, c) in cross_id:
                    visits.append((cross_id[(cur_r, c)], False, step))
            cur_c = nxt_c
        else:
            r1, r2 = cols[cur_c]
            nxt_r = r2 if cur_r == r1 else r1
            step = 1 if nxt_r > cur_r else -1
            for r in range(cur_r + step, nxt_r, step):
                if (r, cur_c) in cross_id:
                    visits.append((cross_id[(r, cur_c)], True, step))
            cur_r = nxt_r
        horiz = not horiz
        if (cur_r, cur_c) == start and horiz:
            break

    assert len(visits) == 2 * cid, f"Multi-component grid! visited {len(visits)} vs {2*cid}"

    # Assign edge labels 1 .. 2*cid along the walk: edge k leaves visit k-1 and enters visit k
    m = len(visits)
    slots = [[None, None, None, None] for _ in range(cid)]
    # In PD notation for crossing x = (in_under, next_ccw, out_under, prev_ccw):
    # At (r, c), vertical is OVER, horizontal is UNDER.
    # Let u_in, u_out be incoming/outgoing horizontal edges; o_in, o_out vertical edges.
    # Counterclockwise order around (r, c):
    #   East (c+), North (r+), West (c-), South (r-).
    # If horiz goes East (step=+1): u_in is West, u_out is East.
    #   CCW from West: South, East, North -> [West, South, East, North].
    #   Wait: if vert goes North (step=+1), South=o_in, North=o_out -> [u_in, o_in, u_out, o_out].
    #   If vert goes South (step=-1), South=o_out, North=o_in -> [u_in, o_out, u_out, o_in].
    # If horiz goes West (step=-1): u_in is East, u_out is West.
    #   CCW from East: North, West, South -> [East, North, West, South].
    #   If vert goes North (step=+1), North=o_out, South=o_in -> [u_in, o_out, u_out, o_in].
    #   If vert goes South (step=-1), North=o_in, South=o_out -> [u_in, o_in, u_out, o_out].
    horiz_info = {}
    vert_info = {}
    for idx, (x, is_v, step) in enumerate(visits):
        e_in = idx + 1
        e_out = (idx + 1) % m + 1
        if is_v:
            vert_info[x] = (e_in, e_out, step)
        else:
            horiz_info[x] = (e_in, e_out, step)

    pd = []
    for x in range(cid):
        u_in, u_out, h_step = horiz_info[x]
        o_in, o_out, v_step = vert_info[x]
        if h_step * v_step > 0:
            pd.append([u_in, o_in, u_out, o_out])
        else:
            pd.append([u_in, o_out, u_out, o_in])
    return snappy.Link(pd)


# ---------- Dynnikov grid moves (exact isotopies at fixed grid size N) ----------

def non_interleaving(p1, p2):
    """Two open intervals (a, b) and (c, d) are non-interleaving iff disjoint or nested."""
    a, b = p1
    c, d = p2
    return (b < c) or (d < a) or (a < c and d < b) or (c < a and b < d)


def try_random_dynnikov_move(rows, cols):
    """Propose an exact Dynnikov move and return (kind, idx, delta_c) or None."""
    n = len(rows)
    r_type = random.random()
    if r_type < 0.45:
        # Row commutation between row i and i+1
        i = random.randrange(n - 1)
        if not non_interleaving(rows[i], rows[i + 1]):
            return None
        # Compute exact delta crossings: only crossings on rows i and i+1 change!
        # Wait: if row i and i+1 are non-interleaving, swapping them only changes
        # crossings involving the 4 endpoints of rows i and i+1!
        return ("row_swap", i)
    elif r_type < 0.90:
        # Column commutation between col j and j+1
        j = random.randrange(n - 1)
        if not non_interleaving(cols[j], cols[j + 1]):
            return None
        return ("col_swap", j)
    elif r_type < 0.95:
        # Cyclic row shift by +1 or -1
        d = random.choice((1, -1))
        return ("row_shift", d)
    else:
        # Cyclic col shift by +1 or -1
        d = random.choice((1, -1))
        return ("col_shift", d)


def apply_move(rows, move):
    n = len(rows)
    kind, arg = move
    if kind == "row_swap":
        out = list(rows)
        out[arg], out[arg + 1] = out[arg + 1], out[arg]
        return out
    elif kind == "col_swap":
        j = arg
        out = []
        for c1, c2 in rows:
            if c1 == j:
                c1 = j + 1
            elif c1 == j + 1:
                c1 = j
            if c2 == j:
                c2 = j + 1
            elif c2 == j + 1:
                c2 = j
            out.append((c1, c2) if c1 < c2 else (c2, c1))
        return out
    elif kind == "row_shift":
        if arg == 1:
            return rows[1:] + rows[:1]
        return rows[-1:] + rows[:-1]
    else:  # col_shift
        d = arg
        return [tuple(sorted(((c1 + d) % n, (c2 + d) % n))) for c1, c2 in rows]


def is_prime_diagram(L):
    return len(L.deconnect_sum()) == 1


def inspect_grid_in_snappy(rows, alex_ref, best_all, best_prime):
    L = grid_to_link(rows)
    assert alex_fingerprint(L) == alex_ref, "Grid move altered knot type!"
    for step in range(4):
        c = len(L.crossings)
        if c < best_all[0]:
            best_all[0] = c
            best_all[1] = L.PD_code()
        if is_prime_diagram(L) and c < best_prime[0]:
            best_prime[0] = c
            best_prime[1] = L.PD_code()
        if step == 0:
            L.optimize_overcrossings()
        elif step == 1:
            L.simplify("basic")
        elif step == 2:
            L.simplify("global")


def run_grid_search(label, grid_list, expected, sa_steps=25000, prime_bias=False):
    rows = grid_list[0]
    for g in grid_list[1:]:
        rows = connect_sum_grids(rows, g)

    n = len(rows)
    L_init = grid_to_link(rows)
    alex_ref = alex_fingerprint(L_init)

    cur_rows = list(rows)
    cur_cols = grid_cols(cur_rows)
    cur_c = grid_crossings(cur_rows)
    best_grid_c = cur_c

    def energy(r_state, c_val):
        if not prime_bias or c_val > expected + 2:
            return c_val
        L_tmp = grid_to_link(r_state)
        return c_val if is_prime_diagram(L_tmp) else c_val + 3.0

    cur_e = energy(cur_rows, cur_c)

    best_all = [expected, None]
    best_prime = [10**9, None]
    inspect_grid_in_snappy(cur_rows, alex_ref, best_all, best_prime)

    # Multi-restart simulated annealing: heat up to thoroughly entangle, then cool
    restarts = 5
    steps_per = sa_steps // restarts
    checked = 0
    for rs in range(restarts):
        for step in range(steps_per):
            frac = step / max(1, steps_per - 1)
            temp = 4.0 if frac < 0.35 else 2.5 * (0.06 ** ((frac - 0.35) / 0.65))
            mv = try_random_dynnikov_move(cur_rows, cur_cols)
            if mv is None:
                continue
            cand_rows = apply_move(cur_rows, mv)
            cand_c = grid_crossings(cand_rows)
            cand_e = energy(cand_rows, cand_c)
            de = cand_e - cur_e
            if de <= 0 or random.random() < math.exp(-de / temp):
                cur_rows = cand_rows
                cur_cols = grid_cols(cur_rows)
                cur_c = cand_c
                cur_e = cand_e
                if cur_c < best_grid_c:
                    best_grid_c = cur_c
                    inspect_grid_in_snappy(cur_rows, alex_ref, best_all, best_prime)
                    checked += 1
                elif prime_bias and cur_c <= expected + 2 and cur_e == cur_c and (cur_c < best_prime[0] or step % 250 == 0):
                    inspect_grid_in_snappy(cur_rows, alex_ref, best_all, best_prime)
                    checked += 1
                elif frac > 0.45 and cur_c <= best_grid_c + 4 and step % 400 == 0:
                    inspect_grid_in_snappy(cur_rows, alex_ref, best_all, best_prime)
                    checked += 1
        inspect_grid_in_snappy(cur_rows, alex_ref, best_all, best_prime)
        checked += 1

    p_str = f"{best_prime[0]:>2} ({best_prime[0] - expected:+d})" if best_prime[0] < 10**8 else "none"
    flag = (
        " *** COUNTEREXAMPLE! ***"
        if best_all[0] < expected
        else (" [PRIME MINIMAL!]" if best_prime[0] == expected else "")
    )
    print(
        f"{label:<28} N={n:>2} exp={expected:>2}  best_grid={best_grid_c:>2}  "
        f"best={best_all[0]:>2}  best_prime={p_str:<10} (chk={checked:>2}){flag}",
        flush=True,
    )
    if best_all[0] < expected or best_prime[0] <= expected + 1:
        print("  NOTABLE PD:", best_all[1] if best_all[0] < expected else best_prime[1], flush=True)


def main():
    random.seed(20261224)
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    prime_bias = "--prime" in sys.argv[1:]
    sa_steps = int(args[0]) if args else 25000

    rows = link_list()
    by_name = {r["name"]: r for r in rows[2:]}

    def get_grid(nm, mir=False):
        r = by_name[nm]
        g = parse_knotinfo_grid(r["grid_notation"])
        if mir:
            g = mirror_grid(g)
        return g, int(r["crossing_number"])

    specs = [
        ("3_1 # 8_19", [get_grid("3_1"), get_grid("8_19")]),
        ("3_1 # 8_20", [get_grid("3_1"), get_grid("8_20")]),
        ("3_1 # 11n_95", [get_grid("3_1"), get_grid("11n_95")]),
        ("bar(3_1) # 11n_95", [get_grid("3_1", True), get_grid("11n_95")]),
        ("3_1 # 11n_118", [get_grid("3_1"), get_grid("11n_118")]),
        ("bar(3_1) # 11n_118", [get_grid("3_1", True), get_grid("11n_118")]),
        ("3_1 # 12n_242", [get_grid("3_1"), get_grid("12n_242")]),
        ("3_1 # 13n_3960", [get_grid("3_1"), get_grid("13n_3960")]),
        ("bar(3_1) # 13n_3960", [get_grid("3_1", True), get_grid("13n_3960")]),
        ("5_2 # 8_19", [get_grid("5_2"), get_grid("8_19")]),
        ("8_19 # bar(8_19)", [get_grid("8_19"), get_grid("8_19", True)]),
        ("11n_95 # bar(11n_95)", [get_grid("11n_95"), get_grid("11n_95", True)]),
        ("11n_118 # bar(11n_118)", [get_grid("11n_118"), get_grid("11n_118", True)]),
        ("12n_323 # bar(12n_323)", [get_grid("12n_323"), get_grid("12n_323", True)]),
        ("12n_750 # bar(12n_750)", [get_grid("12n_750"), get_grid("12n_750", True)]),
        ("13n_3960 # bar(13n_3960)", [get_grid("13n_3960"), get_grid("13n_3960", True)]),
        ("13n_3960 # 13n_3960", [get_grid("13n_3960"), get_grid("13n_3960")]),
    ]

    for label, items in specs:
        grids = [g for g, _ in items]
        exp = sum(c for _, c in items)
        run_grid_search(label, grids, exp, sa_steps=sa_steps, prime_bias=prime_bias)


if __name__ == "__main__":
    main()
