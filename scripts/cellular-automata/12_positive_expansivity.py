"""Attack on Conjecture 12: Decidability of positive expansivity for 1D CAs.

1. Implements our exact Sigma_1^0 compactness semi-decision procedure in CaDiCaL:
   A 1D CA F with local window [-rL, rR] is positively expansive with observation
   window [-k, k] and separation horizon T IF AND ONLY IF both SAT problems
     - StealthRight(k, T): exists (x, y) with x_{k+1} != y_{k+1} and
                           F^t(x)_{[-k, k]} == F^t(y)_{[-k, k]} for all 0 <= t <= T
     - StealthLeft(k, T):  exists (x, y) with x_{-k-1} != y_{-k-1} and
                           F^t(x)_{[-k, k]} == F^t(y)_{[-k, k]} for all 0 <= t <= T
   are UNSAT!
2. Runs this semi-decision engine on:
   (a) ALL 256 elementary 1D CAs (rL=1, rR=1): certifies every positively
       expansive ECA with its exact minimal (k, T), and checks whether ALL
       non-positively-expansive surjective ECAs admit a small PERIODIC stealth
       pair (probing the co-r.e. witness hypothesis!).
   (b) ALL 582 surjective binary window-4 CAs (rL=1, rR=2): discovers every
       positively expansive rule (checking for non-bipermutative examples!)
       and measures worst-case minimal (k, T) horizons.
   (c) Non-linear surjective non-closing window-5 rules (e.g., Rule 30 o Rule 86,
       anchored at [-2..2]): certifies positive expansivity and records exact (k, T)!
"""

from __future__ import annotations

import sys
import time
from pysat.solvers import Cadical195

sys.path.insert(0, "scripts/cellular-automata")
from importlib import import_module

m08 = import_module("08_jointly_periodic_1d")
analyze_binary_ca_de_bruijn = m08.analyze_binary_ca_de_bruijn


def encode_ca_step_sat(
    clauses: list[list[int]],
    rule: int,
    width: int,
    in_vars: list[int],
    out_var: int,
) -> None:
    """Encode out_var <=> rule(in_vars[0..width-1]) where in_vars[0] is MSB."""
    for mask in range(1 << width):
        val = (rule >> mask) & 1
        cl = []
        for i in range(width):
            bit = (mask >> (width - 1 - i)) & 1
            v = in_vars[i]
            cl.append(-v if bit else v)
        cl.append(out_var if val else -out_var)
        clauses.append(cl)


def check_pos_expansive_horizon(
    rule: int, rL: int, rR: int, k: int, T: int
) -> tuple[bool, bool, bool]:
    """Exact compactness SAT certificate for positive expansivity at (k, T).
    Returns (is_certified, right_ok, left_ok)."""
    width = rL + rR + 1

    def check_side(target_pos: int) -> bool:
        """Returns True iff Stealth(target_pos, k, T) is UNSAT (side is determined!)."""
        # At tick t, we need sites in [L_t, R_t] where:
        # At t=T: [-k, k]
        # Going backward: at t, we need [-k - (T-t)*rL, k + (T-t)*rR],
        # AND at t=0 we also need target_pos!
        ranges: list[tuple[int, int]] = []
        for t in range(T + 1):
            lo = -k - (T - t) * rL
            hi = k + (T - t) * rR
            if t == 0:
                lo = min(lo, target_pos)
                hi = max(hi, target_pos)
            ranges.append((lo, hi))

        nv = 0
        xvar: dict[tuple[int, int], int] = {}
        yvar: dict[tuple[int, int], int] = {}
        for t in range(T + 1):
            lo, hi = ranges[t]
            for pos in range(lo, hi + 1):
                nv += 1
                xvar[(t, pos)] = nv
                if -k <= pos <= k:
                    # Identical inside observation window [-k, k]! Share variable!
                    yvar[(t, pos)] = nv
                else:
                    nv += 1
                    yvar[(t, pos)] = nv

        clauses: list[list[int]] = []
        # Require x_{0, target_pos} != y_{0, target_pos}
        ux = xvar[(0, target_pos)]
        uy = yvar[(0, target_pos)]
        clauses.append([ux, uy])
        clauses.append([-ux, -uy])

        # Encode transitions for both x and y
        for t in range(T):
            lo_n, hi_n = ranges[t + 1]
            for pos in range(lo_n, hi_n + 1):
                xin = [xvar[(t, pos + off)] for off in range(-rL, rR + 1)]
                encode_ca_step_sat(clauses, rule, width, xin, xvar[(t + 1, pos)])
                yin = [yvar[(t, pos + off)] for off in range(-rL, rR + 1)]
                encode_ca_step_sat(clauses, rule, width, yin, yvar[(t + 1, pos)])

        with Cadical195(bootstrap_with=clauses) as solver:
            return not solver.solve()

    rok = check_side(k + 1)
    if not rok:
        return False, False, False
    lok = check_side(-k - 1)
    return (rok and lok), rok, lok


def find_periodic_stealth_pair(rule: int, rL: int, rR: int, k: int = 1, max_p: int = 10) -> tuple[int, int, int] | None:
    """Check if there exists a spatially periodic stealth pair x != y on Z/pZ
    whose orbits agree forever on [-k, k] (a finite, recognizable co-r.e. witness
    proving F is NOT positively expansive with window [-k, k]!)."""
    width = rL + rR + 1
    wmask = (1 << width) - 1
    for p in range(max(2 * k + 2, 2), max_p + 1):
        # Compute full transition map on Z/pZ
        n = 1 << p
        nxt = [0] * n
        for s in range(n):
            out = 0
            for i in range(p):
                win = 0
                for off in range(-rL, rR + 1):
                    bit = (s >> ((i + off) % p)) & 1
                    win = (win << 1) | bit
                if (rule >> win) & 1:
                    out |= 1 << i
            nxt[s] = out

        # Partition refinement (Hopcroft / Moore equivalence) for observation window [-k, k]:
        # Two states are initially equivalent iff they agree on bits {0, 1, ..., 2k} (mod p).
        obs_mask = (1 << (2 * k + 1)) - 1
        cls = [s & obs_mask for s in range(n)]
        while True:
            sig_map: dict[tuple[int, int], int] = {}
            new_cls = [0] * n
            for s in range(n):
                key = (cls[s], cls[nxt[s]])
                cid = sig_map.get(key)
                if cid is None:
                    cid = len(sig_map)
                    sig_map[key] = cid
                new_cls[s] = cid
            if len(sig_map) == len(set(cls)):
                break
            cls = new_cls
        # If any equivalence class has >= 2 distinct states, we found a PERIODIC stealth pair!
        if len(set(cls)) < n:
            by_c: dict[int, list[int]] = {}
            for s, c in enumerate(cls):
                by_c.setdefault(c, []).append(s)
            for members in by_c.values():
                if len(members) >= 2:
                    return p, members[0], members[1]
    return None


def is_bipermutative(rule: int, width: int) -> bool:
    """Check if rule is both leftmost- and rightmost-permutive."""
    half = 1 << (width - 1)
    left_ok = all(((rule >> x) & 1) != ((rule >> (x | half)) & 1) for x in range(half))
    right_ok = all(((rule >> (2 * x)) & 1) != ((rule >> (2 * x + 1)) & 1) for x in range(half))
    return left_ok and right_ok


def main() -> None:
    t0 = time.perf_counter()
    print("=== 1. Sigma_1^0 Positive Expansivity Certification on ALL 256 ECAs (rL=1, rR=1) ===")
    pe_ecas = []
    surj_non_pe = []
    for r in range(256):
        surj, _, _ = analyze_binary_ca_de_bruijn(r, 3)
        if not surj:
            continue  # Positive expansivity implies surjectivity!
        certified = None
        for k in (0, 1):
            for T in range(1, 5):
                ok, _, _ = check_pos_expansive_horizon(r, 1, 1, k, T)
                if ok:
                    certified = (k, T)
                    break
            if certified:
                break
        if certified:
            pe_ecas.append((r, certified, is_bipermutative(r, 3)))
        else:
            surj_non_pe.append(r)

    print(f"  Certified positively expansive ECAs: {len(pe_ecas)}")
    for r, (k, T), bp in pe_ecas:
        print(f"    ECA {r:3d}: certified at window k={k}, horizon T={T} (bipermutative={bp})")

    # Check periodic stealth pairs for ALL 26 remaining surjective ECAs!
    witnessed = 0
    max_wp = 0
    for r in surj_non_pe:
        wit = find_periodic_stealth_pair(r, 1, 1, k=1, max_p=10)
        if wit is not None:
            witnessed += 1
            max_wp = max(max_wp, wit[0])
    print(
        f"  Non-PE surjective ECAs: {len(surj_non_pe)} | "
        f"Periodic stealth-pair witness found (k=1): {witnessed}/{len(surj_non_pe)} (max p={max_wp})"
    )

    print("\n=== 2. Positive Expansivity Scan on ALL 582 Surjective Binary Window-4 CAs (rL=1, rR=2) ===")
    t1 = time.perf_counter()
    pe4 = []
    non_bp_pe4 = []
    surj4 = [r for r in range(65536) if analyze_binary_ca_de_bruijn(r, 4)[0]]
    for r in surj4:
        certified = None
        for k in (0, 1):
            for T in range(1, 4):
                ok, _, _ = check_pos_expansive_horizon(r, 1, 2, k, T)
                if ok:
                    certified = (k, T)
                    break
            if certified:
                break
        if certified:
            bp = is_bipermutative(r, 4)
            pe4.append((r, certified, bp))
            if not bp:
                non_bp_pe4.append((r, certified))

    dt1 = time.perf_counter() - t1
    print(
        f"  Tested all {len(surj4)} surjective window-4 rules in {dt1:.2f}s: "
        f"{len(pe4)} certified positively expansive ({len(non_bp_pe4)} NON-bipermutative!)"
    )
    from collections import Counter
    print(f"  Minimal (k, T) distribution among certified PE window-4 rules: {dict(Counter(x[1] for x in pe4))}")
    for r, (k, T) in non_bp_pe4[:8]:
        print(f"    NON-BIPERMUTATIVE PE window-4: rule=0x{r:04x}, min (k={k}, T={T})")

    # Check periodic stealth pairs for all non-certified surjective window-4 rules!
    non_pe4 = [r for r in surj4 if not any(x[0] == r for x in pe4)]
    wit4 = 0
    unwit4 = []
    for r in non_pe4:
        wit = find_periodic_stealth_pair(r, 1, 2, k=1, max_p=10)
        if wit is not None:
            wit4 += 1
        else:
            unwit4.append(r)
    print(
        f"  Non-certified surjective window-4 rules: {len(non_pe4)} | "
        f"Periodic stealth-pair witnesses (k=1, p<=10): {wit4}/{len(non_pe4)} "
        f"(unwitnessed={len(unwit4)})"
    )
    # Test unwitnessed ones at larger horizon T=4..5 or larger k=2!
    for r in unwit4[:5]:
        ok2, _, _ = check_pos_expansive_horizon(r, 1, 2, 1, 4)
        wit_deep = find_periodic_stealth_pair(r, 1, 2, k=1, max_p=12)
        print(f"    deep check 0x{r:04x}: PE(k=1,T=4)={ok2}, stealth(p<=12)={wit_deep is not None}")

    print("\n=== 3. Non-Linear Surjective Non-Closing Window-5 Test (Rule 30 o Rule 86, rL=2, rR=2) ===")
    # Rule 30 o Rule 86 = 0x7871788e
    for name, r5 in [
        ("Rule 30 o Rule 86", 0x7871788E),
        ("Rule 45 o Rule 86", 0xB4B2B44D),
        ("Rule 30 o Rule 89", 0x74D48BD4),
    ]:
        t2 = time.perf_counter()
        bp = is_bipermutative(r5, 5)
        cert = None
        for k in (0, 1):
            for T in range(1, 4):
                ok, _, _ = check_pos_expansive_horizon(r5, 2, 2, k, T)
                if ok:
                    cert = (k, T)
                    break
            if cert:
                break
        dt2 = time.perf_counter() - t2
        print(f"  {name:18s} (0x{r5:08x}, biperm={bp}): certified={cert} in {dt2:.3f}s")


if __name__ == "__main__":
    main()
