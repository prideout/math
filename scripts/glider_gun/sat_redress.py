"""Re-dress a known period-p hassler by SAT so that it throws an exposed spark (attack 3).

A window W wide and D deep sits on one side of the hassler H. Its two sides and its bottom are
clamped to H(t) and its top (the outside) to vacuum. The top ZONE rows lie beyond every cell of H
outside the window. Cells there may move but must be dead at some tick (so nothing static is in the
way), and some cell in the outermost ZONE - MINP + 1 rows must be alive at some tick: a spark that
sticks out MINP or more rows. Below the zone, cells within HALO of a moving cell of H, and cells
within HW columns of the window's middle in the top rows, are free at every tick; all others are
arbitrary still-life tissue. UNSAT is a proof for that window.

Usage (repo root):
  uv run --offline --with python-sat python scripts/glider_gun/sat_redress.py --periods 13,17,19 \
      --width 11 --depth 9 --timeout 10 --workers 4 --budget 50 --out /tmp/gg/redress.jsonl
"""

from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import pathlib
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

sys.path.insert(0, "scripts/glider_gun")
from gen_rle import rle
from life_sat import CNFBuilder, encode_b3s23_from_SM, encode_sum_cap5, encode_triplet_unary
from sat_outward import _run, orbit
from verify_conduits import d4_canonical, parse_rle

ZONE = 3
ROT = [lambda x, y: (x, y), lambda x, y: (-y, x), lambda x, y: (-x, -y), lambda x, y: (y, -x)]


def solve(job):
    name, r, p, k, wx, L, W, D, hw, halo, minp, to = job
    t0 = time.monotonic()
    Hs = [{ROT[k](*c) for c in s} for s in orbit(parse_rle(r), p)]
    rotor = set().union(*Hs) - set.intersection(*Hs)
    y0 = L - ZONE - 1  # row y0 is the dead outer border; zone rows are y0+1..L-1; tissue starts at L
    cnf = CNFBuilder()
    v, nd, ns = {}, 0, 0
    for x in range(-1, W + 1):
        for y in range(-1, D + 1):
            g = (wx + x, y0 + y)
            if y <= 0:
                for t in range(p):
                    v[t, x, y] = False
            elif x <= 0 or x >= W - 1 or y >= D - 1:
                for t in range(p):
                    v[t, x, y] = g in Hs[t]
            elif y <= ZONE or (abs(2 * x - W + 1) <= 2 * hw and y <= ZONE + 2) or any(
                (g[0] + i, g[1] + j) in rotor for i in range(-halo, halo + 1) for j in range(-halo, halo + 1)
            ):
                nd += 1
                for t in range(p):
                    v[t, x, y] = cnf.new_var()
                if y <= ZONE:
                    cnf.add([-v[t, x, y] for t in range(p)])
            else:
                ns += 1
                u = cnf.new_var()
                for t in range(p):
                    v[t, x, y] = u
    cnf.add([v[t, x, y] for t in range(p) for x in range(1, W - 1) for y in range(1, ZONE - minp + 2)])
    for t in range(p):
        col: dict = {}

        def get(x, y):
            if (x, y) not in col:
                col[x, y] = encode_triplet_unary(cnf, v[t, x, y - 1], v[t, x, y], v[t, x, y + 1])
            return col[x, y]

        for y in range(D):
            for x in range(W):
                key = (v[t, x, y], v[(t + 1) % p, x, y])
                nb = [v[t, x + i, y + j] for i in (-1, 0, 1) for j in (-1, 0, 1)]
                if all(isinstance(z, bool) for z in nb) and isinstance(key[1], bool):
                    n = sum(nb)
                    if (n == 3 or (n == 4 and key[0])) != key[1]:
                        cnf.add([])
                    continue
                encode_b3s23_from_SM(cnf, encode_sum_cap5(cnf, get(x - 1, y), get(x + 1, y)), get(x, y), *key)
    res = {"id": name, "p": p, "win": [k, wx, L, W, D], "hw": hw, "halo": halo, "minp": minp, "dyn": nd, "stat": ns}
    if any(not c for c in cnf.clauses):
        return res | {"st": "CONTRADICTION"}
    ctx = mp.get_context("fork")
    q = ctx.Queue()
    pr = ctx.Process(target=_run, args=(cnf.clauses, q))
    pr.start()
    try:
        m = q.get(timeout=to)
        st = "SAT" if m is not None else "UNSAT"
    except Exception:
        m, st = None, "TIMEOUT"
    pr.terminate()
    pr.join()
    res |= {"st": st, "sec": round(time.monotonic() - t0, 2)}
    if m is not None:
        on = {x for x in m if x > 0}
        g = {c for c in Hs[0] if not (0 <= c[0] - wx < W and 0 <= c[1] - y0 < D)}
        for x in range(W):
            for y in range(D):
                z = v[0, x, y]
                if z if isinstance(z, bool) else z in on:
                    g.add((wx + x, y0 + y))
        S = orbit(g, p)
        from verify_conduits import step

        period = next((q for q in range(1, p + 1) if p % q == 0 and (S[q] if q < p else step(S[-1])) == g), 0)
        res |= {"rle": rle(g), "period": period, "same": d4_canonical(g) in {d4_canonical(s) for s in Hs}}
    return res


def windows(Hs, W, D):
    """(wx, L): every cell of H above row L is inside the window, and 3+ moving cells are inside."""
    ever = set().union(*Hs)
    rotor = ever - set.intersection(*Hs)
    top = min(y for _, y in ever)
    out = []
    for wx in range(min(x for x, _ in ever) - W + 3, max(x for x, _ in ever) - 1):
        for L in range(top - 1, top + D):
            y0 = L - ZONE - 1
            if any(y < L + 1 and not wx + 1 < x < wx + W - 2 for x, y in ever):
                break
            if any(y <= y0 + 1 and wx < x < wx + W - 1 for x, y in ever):
                continue
            if sum(wx < x < wx + W - 1 and L <= y < y0 + D - 1 for x, y in rotor) >= 3:
                out.append((wx, L))
    return out


def satisfied(Hs, wx, L, W, D, minp):
    """Does H itself meet every constraint of this window? Then the instance must be SAT (control)."""
    stat = set.intersection(*Hs)
    ins = [{(x, y) for x, y in s if wx < x < wx + W - 1 and y < L} for s in Hs]
    return not any(y < L for _, y in stat) and any(y <= L - minp for s in ins for _, y in s)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--periods", default="13,17,19")
    ap.add_argument("--pool", default="scripts/glider_gun/rles/golly_pool.txt")
    ap.add_argument("--width", type=int, default=11)
    ap.add_argument("--depth", type=int, default=9)
    ap.add_argument("--hw", type=int, default=1)
    ap.add_argument("--halo", type=int, default=1)
    ap.add_argument("--minp", type=int, default=2)
    ap.add_argument("--timeout", type=float, default=10)
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--budget", type=float, default=50)
    ap.add_argument("--out", default="/tmp/gg/redress.jsonl")
    ap.add_argument("--dry", action="store_true")
    ap.add_argument("--control", action="store_true", help="only windows that H itself solves; all must be SAT")
    a = ap.parse_args()
    ps = {int(x) for x in a.periods.split(",")}
    out = pathlib.Path(a.out)
    done = set()
    if out.exists():
        for line in out.read_text().splitlines():
            d = json.loads(line)
            done.add((d["id"], tuple(d["win"]), d["hw"], d["halo"], d["minp"]))
    jobs, seen, tot = [], set(), {}
    for line in open(a.pool):
        q, name, r = line.split()
        p = int(q)
        if p not in ps:
            continue
        H = orbit(parse_rle(r), p)
        m = min(map(len, H))
        key = str(min(sorted(d4_canonical(s)) for s in H if len(s) == m))
        if key in seen:
            continue
        seen.add(key)
        sides = set()
        for k in range(4):
            Hs = [{ROT[k](*c) for c in s} for s in H]
            # skip sides equal to an earlier one up to mirror, translation and phase
            def sig(f):
                x0 = min(f * x for s in Hs for x, _ in s)
                y0 = min(y for s in Hs for _, y in s)
                tr = [tuple(sorted((f * x - x0, y - y0) for x, y in s)) for s in Hs]
                return hash(frozenset(tr))
            if sides & {sig(1), sig(-1)}:
                continue
            sides.add(sig(1))
            for wx, L in windows(Hs, a.width, a.depth):
                if a.control and not satisfied(Hs, wx, L, a.width, a.depth, a.minp):
                    continue
                tot[p, name] = tot.get((p, name), 0) + 1
                if (name, (k, wx, L, a.width, a.depth), a.hw, a.halo, a.minp) not in done:
                    jobs.append((name, r, p, k, wx, L, a.width, a.depth, a.hw, a.halo, a.minp, a.timeout))
    print({f"{p}:{n}": c for (p, n), c in tot.items()}, "todo", len(jobs), flush=True)
    if a.dry:
        return
    random.Random(5).shuffle(jobs)
    t0, cnt, it = time.monotonic(), {}, iter(jobs)
    with open(out, "a") as f, ProcessPoolExecutor(a.workers, mp_context=mp.get_context("spawn")) as ex:
        pend = set()
        while True:
            while len(pend) < a.workers and time.monotonic() - t0 < a.budget:
                j = next(it, None)
                if j is None:
                    break
                pend.add(ex.submit(solve, j))
            if not pend:
                break
            fu = next(as_completed(pend))
            pend.remove(fu)
            d = fu.result()
            cnt[d["p"], d["st"]] = cnt.get((d["p"], d["st"]), 0) + 1
            if d["st"] == "SAT":
                print("SAT", d["p"], d["id"], d["win"], "period", d["period"], "same" if d["same"] else "NEW", d["rle"], flush=True)
            f.write(json.dumps(d) + "\n")
            f.flush()
    print(dict(sorted(cnt.items())), "left", sum(1 for _ in it), f"{time.monotonic() - t0:.0f}s")


if __name__ == "__main__":
    main()
