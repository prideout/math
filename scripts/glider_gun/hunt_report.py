"""Sort the output of sym_hassler_hunt: true period, reach (see exposure.py), new or already in the pool.

usage (repo root): uv run --offline python scripts/glider_gun/hunt_report.py HUNT.txt [HUNT2.txt ..] [--save]
Guns at any period are put through verify_true_gun. With --save, oscillators of period 17, 19 or 23
with reach >= 1 are appended to rles/new_prime_hasslers.txt and verified guns of an open period to
rles/open_period_guns.json.
"""

from __future__ import annotations

import collections
import json
import pathlib
import sys

sys.path.insert(0, "scripts/glider_gun")
from exposure import exposure
from verify_conduits import d4_canonical, parse_rle, step
from verify_true_gun import verify_true_gun

OPEN = {17, 19, 23, 26, 29, 31}
RLES = pathlib.Path("scripts/glider_gun/rles")


def key(cells: set, p: int) -> str:
    S = [cells]
    for _ in range(p - 1):
        S.append(step(S[-1]))
    m = min(map(len, S))
    return str(min(sorted(d4_canonical(s)) for s in S if len(s) == m))


def main() -> None:
    save = "--save" in sys.argv
    known: dict = {}
    for line in open(RLES / "golly_pool.txt"):
        p, name, r = line.split()
        if int(p) >= 7:
            known[key(parse_rle(r), int(p))] = name
    tab: dict = collections.defaultdict(collections.Counter)
    for f in [a for a in sys.argv[1:] if not a.startswith("--")]:
        for line in open(f):
            p, kind, name, r = line.split()
            p = int(p)
            if kind == "gun":
                v = verify_true_gun(r, p)
                tab[p, "gun"]["verified" if v.get("ok") else "rejected"] += 1
                if v.get("ok") and p in OPEN:
                    print("OPEN-PERIOD GUN", p, name, r)
                    if save:
                        g = RLES / "open_period_guns.json"
                        d = json.loads(g.read_text()) if g.exists() else []
                        g.write_text(json.dumps(d + [{"period": p, "name": name, "rle": r}], indent=1))
                continue
            c = parse_rle(r)
            e, k = exposure(c, p), known.get(key(c, p))
            tab[p, "osc"][f"reach {e} {'known' if k else 'not in pool'}"] += 1
            if p in OPEN:
                print("  open period", p, name, "reach", e, k or "not in pool", r)
            if p in (17, 19, 23) and e and not k and save:
                with open(RLES / "new_prime_hasslers.txt", "a") as h:
                    h.write(f"{p} {name} {r}\n")
    for k in sorted(tab):
        print(*k, dict(tab[k]))


if __name__ == "__main__":
    main()
