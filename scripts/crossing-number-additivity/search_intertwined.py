#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["database-knotinfo", "snappy"]
# ///
"""Counterexample and prime-overhead search via braid-space intertwining.

For high-deficiency and incompatible-certifier composite knots, we form the
composite closed braid beta_1 * shift(beta_2) in B_{b_1 + b_2 - 1}, conjugate
deeply across the shared strand, apply far commutations, braid relations,
signed braid moves, and cyclic free reduction, then convert to a planar Link
and apply SnapPy's optimize_overcrossings() and simplify('global').

Tracks:
  - best overall crossing number c_found (counterexample iff c_found < exp),
  - best braid word length found,
  - best PRIME diagram crossing number c_prime (len(L.deconnect_sum()) == 1),
    measuring the prime-diagram overhead Delta_prime = c_prime - (c_1 + c_2).

usage: uv run search_intertwined.py [braid_trials]   (default 60)
"""

import ast
from fractions import Fraction
import random
import sys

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
    """Exact Alexander invariant: (|Delta(-1)|, |Delta(2)|/2^k, |Delta(3)|/3^k) via Seifert matrix."""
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


def free_reduce_cyclic(word):
    w = []
    for g in word:
        if w and w[-1] == -g:
            w.pop()
        else:
            w.append(g)
    i, j = 0, len(w) - 1
    while i < j and w[i] == -w[j]:
        i += 1
        j -= 1
    return w[i : j + 1]


def free_reduce_linear(word):
    w = []
    for g in word:
        if w and w[-1] == -g:
            w.pop()
        else:
            w.append(g)
    return w


def braid_scramble_and_shorten(word, n_strands, steps=60):
    """Conjugate by a random word and push it INTO the braid via braid relations
    before applying cyclic reduction, so the two summands genuinely intertwine."""
    w = list(word)
    # 1. Random cyclic shift first so conjugation hits an interior point
    if w:
        r = random.randrange(len(w))
        w = w[r:] + w[:r]
    # 2. Conjugate by a short word crossing the shared strand, then immediately
    # shift cyclically by a non-zero offset and mix with linear reduction ONLY
    # so the conjugator is pushed into the word instead of trivially cancelling.
    conj_len = random.randint(3, 8)
    conj = [random.choice([-1, 1]) * random.randint(1, n_strands - 1) for _ in range(conj_len)]
    w = conj + w + [-g for g in reversed(conj)]
    w = free_reduce_linear(w)

    # Phase 1: mixing without cyclic cancellation at the conj boundary
    for phase in range(2):
        n_steps = steps // 2
        for _ in range(n_steps):
            if len(w) < 3:
                break
            if phase == 1:
                r = random.randrange(len(w))
                w = w[r:] + w[:r]
            i = 0
            while i < len(w) - 1:
                a, b = w[i], w[i + 1]
                if a == -b:
                    del w[i : i + 2]
                    i = max(0, i - 1)
                    continue
                if abs(abs(a) - abs(b)) >= 2 and random.random() < 0.55:
                    w[i], w[i + 1] = b, a
                elif i < len(w) - 2:
                    c = w[i + 2]
                    if a == c and abs(a - b) == 1 and (a * b > 0):
                        if random.random() < 0.6:
                            w[i : i + 3] = [b, a, b]
                    elif a == -c and abs(abs(a) - abs(b)) == 1:
                        # Exact braid identity: s_i^{e1} s_j^{e2} s_i^{-e1} = s_j^{-e1} s_i^{e2} s_j^{e1}
                        e1 = 1 if a > 0 else -1
                        e2 = 1 if b > 0 else -1
                        if random.random() < 0.55:
                            w[i : i + 3] = [-e1 * abs(b), e2 * abs(a), e1 * abs(b)]
                i += 1
            w = free_reduce_linear(w) if phase == 0 else free_reduce_cyclic(w)
    return w


def shift_braid(word, shift):
    return [(g + shift if g > 0 else g - shift) for g in word]


def mirror_braid(word):
    return [-g for g in word]


def is_prime_diagram(L):
    return len(L.deconnect_sum()) == 1


def record(L, best_all, best_prime):
    c = len(L.crossings)
    if c < best_all[0]:
        best_all[0] = c
        best_all[1] = L.PD_code()
    if is_prime_diagram(L) and c < best_prime[0]:
        best_prime[0] = c
        best_prime[1] = L.PD_code()


def run_candidate(label, braids, expected, braid_trials=60):
    comp_word = []
    shift = 0
    for w, b in braids:
        comp_word.extend(shift_braid(w, shift))
        shift += b - 1
    n_strands = shift + 1

    L_ref = snappy.Link(braid_closure=comp_word)
    alex_ref = alex_fingerprint(L_ref)

    best_all = [expected, None]
    best_prime = [10**9, None]
    best_braid_len = len(comp_word)

    for _ in range(braid_trials):
        w = braid_scramble_and_shorten(comp_word, n_strands, steps=45)
        if len(w) < best_braid_len:
            best_braid_len = len(w)
        L = snappy.Link(braid_closure=w)
        assert alex_fingerprint(L) == alex_ref, "Braid move altered knot type!"
        try:
            record(L, best_all, best_prime)
            L.optimize_overcrossings()
            record(L, best_all, best_prime)
            L.simplify("basic")
            record(L, best_all, best_prime)
            L.simplify("global")
            record(L, best_all, best_prime)
        except Exception:
            pass

    p_str = f"{best_prime[0]:>2} ({best_prime[0] - expected:+d})" if best_prime[0] < 10**8 else "none"
    flag = (
        " *** COUNTEREXAMPLE! ***"
        if best_all[0] < expected
        else (" [PRIME MINIMAL!]" if best_prime[0] == expected else "")
    )
    print(
        f"{label:<28} exp={expected:>2}  best={best_all[0]:>2}  "
        f"braid_len={best_braid_len:>2}  best_prime={p_str:<10}{flag}",
        flush=True,
    )
    if best_all[0] < expected or best_prime[0] <= expected:
        print("  NOTABLE PD:", best_all[1] if best_all[0] < expected else best_prime[1], flush=True)


def main():
    random.seed(20261224)
    braid_trials = int(sys.argv[1]) if len(sys.argv) > 1 else 60

    rows = link_list()
    by_name = {r["name"]: r for r in rows[2:]}

    def get_braid(nm, mir=False):
        r = by_name[nm]
        L = snappy.Link(ast.literal_eval(r["pd_notation"]))
        w = L.braid_word()
        b = max(abs(x) for x in w) + 1
        if mir:
            w = mirror_braid(w)
        return w, b, int(r["crossing_number"])

    t45 = ([1, 2, 3] * 5, 4, 15)

    specs = [
        ("3_1 # 12n_750", [get_braid("3_1"), get_braid("12n_750")]),
        ("bar(3_1) # 12n_750", [get_braid("3_1", True), get_braid("12n_750")]),
        ("3_1 # 11n_118", [get_braid("3_1"), get_braid("11n_118")]),
        ("bar(3_1) # 11n_118", [get_braid("3_1", True), get_braid("11n_118")]),
        ("5_2 # T(4,5)", [get_braid("5_2"), t45]),
        ("9_2 # T(4,5)", [get_braid("9_2"), t45]),
        ("11n_118 # bar(11n_118)", [get_braid("11n_118"), get_braid("11n_118", True)]),
        ("12n_462 # bar(12n_462)", [get_braid("12n_462"), get_braid("12n_462", True)]),
        ("12n_749 # bar(12n_749)", [get_braid("12n_749"), get_braid("12n_749", True)]),
        ("12n_750 # bar(12n_750)", [get_braid("12n_750"), get_braid("12n_750", True)]),
        ("12n_750 # 12n_750", [get_braid("12n_750"), get_braid("12n_750")]),
        ("12n_830 # bar(12n_830)", [get_braid("12n_830"), get_braid("12n_830", True)]),
        ("13n_3960 # bar(13n_3960)", [get_braid("13n_3960"), get_braid("13n_3960", True)]),
        ("13n_3960 # 13n_3960", [get_braid("13n_3960"), get_braid("13n_3960")]),
        ("12n_750 # bar(750) # 750", [get_braid("12n_750"), get_braid("12n_750", True), get_braid("12n_750")]),
    ]

    for label, items in specs:
        braids = [(w, b) for w, b, _ in items]
        exp = sum(c for _, _, c in items)
        run_candidate(label, braids, exp, braid_trials=braid_trials)


if __name__ == "__main__":
    main()
