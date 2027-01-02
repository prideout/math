"""Outward gun synthesis by SAT: one instance per (hassler, window, exit corner), all p phases at once.

Window W x W over a period-p hassler H. Cells on its border (and just outside) are clamped to H(t),
except at the exit corner, where they are clamped to a period-p glider stream whose phase is chosen
by the solver (one-hot selector s_0..s_{p-1}). Interior cells are
  * free at every tick (dynamic) in the diagonal reaction channel |d| <= HW and within distance HALO
    of a moving cell of H, and
  * static everywhere else (arbitrary, possibly welded, still-life tissue), or of period DIV | p if
    DIV > 1 (e.g. p = 26 with DIV = 2 or 13).
UNSAT is therefore a proof for that window, corner, lane and dynamic region, for every phase.

Usage (from the repo root):
  uv run --offline --with python-sat python scripts/glider_gun/sat_outward.py --control
  uv run --offline --with python-sat python scripts/glider_gun/sat_outward.py --periods 23,31 \
      --hw 2 --size 14 --timeout 20 --workers 5 --budget 90 --out /tmp/gg/sat23.jsonl
Windows already listed in --out are skipped, so a sweep can be resumed.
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
from pysat.solvers import Cadical195

from gen_rle import rle
from life_sat import CNFBuilder, encode_b3s23_from_SM, encode_sum_cap5, encode_triplet_unary
from verify_conduits import d4_canonical, parse_rle, step

GL = {(1, 0), (2, 1), (0, 2), (1, 2), (2, 2)}


def orbit(g: set, p: int) -> list[set]:
    out = [g]
    for _ in range(p - 1):
        out.append(step(out[-1]))
    return out


def stream(p: int, cx: int, cy: int, dx: int, dy: int) -> list[set]:
    """Cells at tick t of an endless period-p stream through (cx, cy) heading (dx, dy)."""
    n = 60 // p + 3
    c = {(cx - 24 * dx + dx * (x - 1), cy - 24 * dy + dy * (y - 1)) for x, y in GL}
    tr = [c]
    for _ in range((n + 5) * p + 120):
        tr.append(step(tr[-1]))
    return [set().union(*(tr[a] for a in range(t, len(tr), p))) for t in range(p)]


def build(Hs: list[set], p: int, wx: int, wy: int, W: int, dx: int, dy: int, hw: int, halo: int, div: int):
    ever, stat = set().union(*Hs), set.intersection(*Hs)
    rotor = ever - stat
    cc = W - 5
    cx, cy = (cc if dx > 0 else W - 1 - cc), (cc if dy > 0 else W - 1 - cc)
    diag = lambda x, y: dx * (x - cx) - dy * (y - cy)
    collar = {
        (x, y)
        for x in range(-1, W + 1)
        for y in range(-1, W + 1)
        if (x >= W - 4 if dx > 0 else x <= 3) and (y >= W - 4 if dy > 0 else y <= 3) and abs(diag(x, y)) <= 3
    }
    if any((wx + x + i, wy + y + j) in ever for x, y in collar for i in (-1, 0, 1) for j in (-1, 0, 1)):
        return None
    st = stream(p, cx, cy, dx, dy)
    cnf = CNFBuilder()
    sel = [cnf.new_var() for _ in range(p)]
    cnf.add(list(sel))
    for a in range(p):
        for b in range(a):
            cnf.add([-sel[a], -sel[b]])
    v: dict = {}
    nd = ns = 0
    for x in range(-1, W + 1):
        for y in range(-1, W + 1):
            g = (wx + x, wy + y)
            if (x, y) in collar:
                for t in range(p):
                    on = [f for f in range(p) if (x, y) in st[(t + f) % p]]
                    if not on:
                        v[t, x, y] = False
                        continue
                    u = v[t, x, y] = cnf.new_var()
                    s = set(on)
                    for f in range(p):
                        cnf.add([-sel[f], u if f in s else -u])
            elif x <= 0 or y <= 0 or x >= W - 1 or y >= W - 1:
                for t in range(p):
                    v[t, x, y] = g in Hs[t]
            elif abs(diag(x, y)) <= hw or any(
                (g[0] + i, g[1] + j) in rotor for i in range(-halo, halo + 1) for j in range(-halo, halo + 1)
            ):
                nd += 1
                for t in range(p):
                    v[t, x, y] = cnf.new_var()
            else:
                ns += 1
                vs = [cnf.new_var() for _ in range(div)]
                for t in range(p):
                    v[t, x, y] = vs[t % div]
    for t in range(p):
        col: dict = {}

        def get(x, y):
            if (x, y) not in col:
                col[x, y] = encode_triplet_unary(cnf, v[t, x, y - 1], v[t, x, y], v[t, x, y + 1])
            return col[x, y]

        for y in range(W):
            for x in range(W):
                if (x, y) in collar and (x in (0, W - 1) or y in (0, W - 1)):
                    continue
                key = (v[t, x, y], v[(t + 1) % p, x, y])
                nb = [v[t, x + i, y + j] for i in (-1, 0, 1) for j in (-1, 0, 1)]
                if all(isinstance(z, bool) for z in nb) and isinstance(key[1], bool):
                    n = sum(nb)
                    if (n == 3 or (n == 4 and key[0])) != key[1]:
                        cnf.add([])  # the clamped data contradict each other
                    continue
                encode_b3s23_from_SM(cnf, encode_sum_cap5(cnf, get(x - 1, y), get(x + 1, y)), get(x, y), *key)
    return cnf, v, sel, nd, ns


def _run(clauses, q):
    with Cadical195(bootstrap_with=clauses) as s:
        q.put(s.get_model() if s.solve() else None)


def solve(job):
    """job = (id, hassler rle, p, wx, wy, W, dx, dy, hw, halo, div, timeout)."""
    jid, r, p, wx, wy, W, dx, dy, hw, halo, div, to = job
    H0 = parse_rle(r) if isinstance(r, str) else {tuple(c) for c in r}
    Hs = orbit(H0, p)
    return solve_states(jid, Hs, p, wx, wy, W, dx, dy, hw, halo, div, to)


def solve_states(jid, Hs, p, wx, wy, W, dx, dy, hw, halo, div, to):
    t0 = time.monotonic()
    b = build(Hs, p, wx, wy, W, dx, dy, hw, halo, div)
    res = {"id": jid, "p": p, "win": [wx, wy, W, dx, dy], "hw": hw, "halo": halo, "div": div}
    if b is None:
        return res | {"st": "CLASH"}
    cnf, v, _, nd, ns = b
    if any(not c for c in cnf.clauses):
        return res | {"st": "CONTRADICTION", "dyn": nd, "stat": ns}
    te = time.monotonic()
    ctx = mp.get_context("fork")
    q = ctx.Queue()
    pr = ctx.Process(target=_run, args=(cnf.clauses, q), daemon=False)
    pr.start()
    try:
        m = q.get(timeout=to)
        st = "SAT" if m is not None else "UNSAT"
    except Exception:
        m, st = None, "TIMEOUT"
    pr.terminate()
    pr.join()
    res |= {"st": st, "enc": round(te - t0, 2), "sec": round(time.monotonic() - te, 2), "dyn": nd, "stat": ns}
    if m is not None:
        on = {x for x in m if x > 0}
        g = {c for c in Hs[0] if not (wx <= c[0] < wx + W and wy <= c[1] < wy + W)}
        for x in range(W):
            for y in range(W):
                z = v[0, x, y]
                if z if isinstance(z, bool) else z in on:
                    g.add((wx + x, wy + y))
        res["rle"] = rle(g)
    return res


def windows(Hs: list[set], p: int, W: int, stride: int) -> list[tuple]:
    """Windows whose interior meets 3+ moving cells of H and whose exit corner points away from H."""
    ever, stat = set().union(*Hs), set.intersection(*Hs)
    rotor = ever - stat
    mx = (min(x for x, _ in ever) + max(x for x, _ in ever)) / 2
    my = (min(y for _, y in ever) + max(y for _, y in ever)) / 2
    out = []
    for dx in (-1, 1):
        for dy in (-1, 1):
            for wx in range(int(min(x for x, _ in ever)) - W + 3, int(max(x for x, _ in ever)) - 1, stride):
                for wy in range(int(min(y for _, y in ever)) - W + 3, int(max(y for _, y in ever)) - 1, stride):
                    n = sum(wx + 2 <= x <= wx + W - 3 and wy + 2 <= y <= wy + W - 3 for x, y in rotor)
                    if not 3 <= n <= 45:
                        continue
                    ex, ey = (wx + W - 1 if dx > 0 else wx), (wy + W - 1 if dy > 0 else wy)
                    # the glider must leave: nothing of H ahead of the exit corner
                    if any(dx * (x - ex) > -6 and dy * (y - ey) > -6 and abs(dx * (x - ex) - dy * (y - ey)) <= 7 for x, y in ever):
                        continue
                    # some moving cell must reach the channel, or nothing can ever enter it
                    cc = W - 5
                    cx, cy = wx + (cc if dx > 0 else W - 1 - cc), wy + (cc if dy > 0 else W - 1 - cc)
                    if min((abs(dx * (x - cx) - dy * (y - cy)) for x, y in rotor if wx < x < wx + W - 1 and wy < y < wy + W - 1), default=99) > 4:
                        continue
                    out.append((wx, wy, dx, dy, n))
    return out


def control(W: int, hw: int, halo: int, to: float = 8, tries: int = 10) -> bool:
    """Erase the interior of a window of known guns; the solver must find some gun there."""
    from verify_true_gun import verify_true_gun

    ok_all = True
    guns = [(22, "18b2o$19bo$19bobo13b3o$20b2o3bo8bo3bo$24bob2o6bo4bo$23bo4bo6b2obo$24bo3bo8bo3b2o$25b3o13bobo$43bo$43b2o$$2o$bo7bo$bobo14b2o$2b2o12b2o2bo$6b3o7b2ob2o$6b2ob2o7b3o$6bo2b2o12b2o$7b2o14bobo$17bo7bo$25b2o!")]
    guns += [(g["period"], g["rle"]) for g in json.load(open("scripts/glider_gun/rles/track_a_guns.json")) if (g["period"], g["pop"]) in ((24, 74), (40, 104))]
    for p, r in guns:
        g = parse_rle(r)
        for _ in range(12 * p):
            g = step(g)
        S = orbit(g, p)
        # true stream cells = those that leave; find a window whose border off the collar repeats
        done = False
        base = parse_rle(r)
        x0, x1 = min(x for x, _ in base) - 4, max(x for x, _ in base) + 4
        y0, y1 = min(y for _, y in base) - 4, max(y for _, y in base) + 4
        near = [{c for c in s if x0 - 14 <= c[0] <= x1 + 14 and y0 - 14 <= c[1] <= y1 + 14} for s in S]
        cand = []
        for dx in (-1, 1):
            for dy in (-1, 1):
                for wx in range(x0 - 6, x1 - 6):
                    for wy in range(y0 - 6, y1 - 6):
                        cc = W - 5
                        cx, cy = wx + (cc if dx > 0 else W - 1 - cc), wy + (cc if dy > 0 else W - 1 - cc)
                        # does a glider pass exactly through the centre of the collar?
                        cells = {(cx + i, cy + j) for i in range(-1, 2) for j in range(-1, 2)}
                        if any(d4_canonical(s & cells) == d4_canonical(GL) and len(s & cells) == 5 and not any((cx + i, cy + j) in s for i in range(-3, 4) for j in range(-3, 4) if max(abs(i), abs(j)) > 1) for s in near):
                            cand.append((wx, wy, dx, dy))
        random.Random(1).shuffle(cand)
        n = 0
        for wx, wy, dx, dy in cand:
            if n >= tries:
                break
            # H := gun with the escaping gliders beyond/inside the collar removed
            ex = wx + (W - 5 if dx > 0 else 4)
            ey = wy + (W - 5 if dy > 0 else 4)
            Hs = [{c for c in s if not (dx * (c[0] - ex) >= -3 and dy * (c[1] - ey) >= -3 and abs(dx * (c[0] - ex) - dy * (c[1] - ey)) <= 4)} for s in near]
            res = solve_states("ctl", Hs, p, wx, wy, W, dx, dy, hw, halo, 1, to)
            if res["st"] in ("CLASH", "CONTRADICTION"):
                continue
            n += 1
            if res["st"] == "SAT":
                res["gate"] = verify_true_gun(res["rle"], p)["ok"]
            print(f"control p={p} window {(wx, wy, dx, dy)}: {res['st']} gate={res.get('gate')} enc={res['enc']} sec={res['sec']} dyn={res['dyn']} stat={res['stat']}", flush=True)
            if res.get("gate"):
                done = True
                break
        ok_all &= done
    print("CONTROL", "PASSED" if ok_all else "FAILED")
    return ok_all


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--control", action="store_true")
    ap.add_argument("--periods", default="23")
    ap.add_argument("--pool", default="scripts/glider_gun/rles/golly_pool.txt")
    ap.add_argument("--hw", type=int, default=2)
    ap.add_argument("--halo", type=int, default=2)
    ap.add_argument("--div", type=int, default=1)
    ap.add_argument("--size", type=int, default=14)
    ap.add_argument("--stride", type=int, default=1)
    ap.add_argument("--timeout", type=float, default=20)
    ap.add_argument("--workers", type=int, default=5)
    ap.add_argument("--budget", type=float, default=80)
    ap.add_argument("--only", default="")
    ap.add_argument("--out", default="/tmp/gg/sat_outward.jsonl")
    ap.add_argument("--dry", action="store_true")
    a = ap.parse_args()
    if a.control:
        sys.exit(0 if control(a.size, a.hw, a.halo) else 1)
    ps = {int(x) for x in a.periods.split(",")}
    out = pathlib.Path(a.out)
    done = set()
    if out.exists():
        for line in out.read_text().splitlines():
            d = json.loads(line)
            done.add((d["id"], tuple(d["win"]), d["hw"], d["halo"], d["div"]))
    jobs, seen, tot = [], set(), {}
    for line in open(a.pool):
        q, name, r = line.split()
        p = int(q)
        if p not in ps or (a.only and a.only not in name):
            continue
        Hs = orbit(parse_rle(r), p)
        key = min(sorted(d4_canonical(s)) for s in Hs if len(s) == min(map(len, Hs)))
        if str(key) in seen:
            continue
        seen.add(str(key))
        ws = windows(Hs, p, a.size, a.stride)
        # drop windows equivalent under the hassler's symmetry
        ev = set().union(*Hs)
        wd, uw = [], set()
        for wx, wy, dx, dy, n in ws:  # content seen from the exit corner, up to the diagonal flip and phase
            best = None
            for fl in (0, 1):
                tr = []
                for t in range(p):
                    row = []
                    for x, y in Hs[t]:
                        if wx - 1 <= x <= wx + a.size and wy - 1 <= y <= wy + a.size:
                            u, w = (x - wx if dx > 0 else a.size - 1 - x + wx), (y - wy if dy > 0 else a.size - 1 - y + wy)
                            row.append((w, u) if fl else (u, w))
                    tr.append(hash(tuple(sorted(row))))
                k0 = tr.index(min(tr))
                c = tuple(tr[k0:] + tr[:k0])
                best = c if best is None or c < best else best
            if best not in uw:
                uw.add(best)
                wd.append((wx, wy, dx, dy, n))
        del ev
        ws = wd
        tot[p, name] = len(ws)
        for wx, wy, dx, dy, n in ws:
            if (name, (wx, wy, a.size, dx, dy), a.hw, a.halo, a.div) not in done:
                jobs.append((name, r, p, wx, wy, a.size, dx, dy, a.hw, a.halo, a.div, a.timeout))
    print({f"{p}:{n}": c for (p, n), c in tot.items()}, "todo", len(jobs), flush=True)
    if a.dry:
        return
    random.Random(5).shuffle(jobs)
    t0, cnt, it = time.monotonic(), {}, iter(jobs)
    secs = []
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
            k = (d["p"], d["st"])
            cnt[k] = cnt.get(k, 0) + 1
            if "sec" in d:
                secs.append(d["sec"] + d["enc"])
            if d["st"] == "SAT":
                from verify_true_gun import verify_true_gun

                d["gate"] = verify_true_gun(d["rle"], d["p"])
                print("SAT", d["p"], d["id"], d["win"], d["gate"], "\n  ", d["rle"], flush=True)
            f.write(json.dumps(d) + "\n")
            f.flush()
    print(dict(sorted(cnt.items())), f"mean {sum(secs) / max(1, len(secs)):.2f}s/instance, left {sum(1 for _ in it)}, {time.monotonic() - t0:.0f}s")


if __name__ == "__main__":
    main()
