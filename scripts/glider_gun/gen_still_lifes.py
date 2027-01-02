"""Enumerate every strict-enough still life with at most MAXPOP cells (D4 classes).

Method: a connected (Chebyshev-2 linked) cell set is grown cell by cell only to
repair a violated neighbourhood, branching over the undecided cells around the
first violated cell. Output: one RLE per line, `name rle`. Pseudo still lifes made
of independent islands are dropped. Checked against the known counts
2,1,5,4,9,10,25,46 for 4..11 cells.
"""

from __future__ import annotations

import sys
from collections import Counter

sys.path.insert(0, "scripts/glider_gun")
from verify_conduits import components, d4_canonical

MAXPOP = int(sys.argv[1]) if len(sys.argv) > 1 else 10
NB = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1) if i or j]
found: set[frozenset] = set()


def rec(on: set, off: set) -> None:
    """Decide cells until every live cell and its halo is stable."""
    best = None
    for c in sorted(on | {(x + i, y + j) for x, y in on for i, j in NB}):
        nbs = [(c[0] + i, c[1] + j) for i, j in NB]
        n_on = sum(p in on for p in nbs)
        und = [p for p in nbs if p not in on and p not in off]
        if c in on:
            if n_on > 3 or n_on + len(und) < 2:
                return
            ok = n_on in (2, 3) and not und
        else:
            if c not in off:
                und = [c]
                ok = False
            else:
                if n_on == 3 and not und:
                    return
                ok = not und
        if not ok and (best is None or len(und) < len(best)):
            best = und
            if len(und) == 1:
                break
    if best is None:
        found.add(d4_canonical(on))
        return
    p = best[0]
    rec(on, off | {p})
    if len(on) < MAXPOP:
        rec(on | {p}, off)


def rle(cells) -> str:
    w = max(x for x, _ in cells) + 1
    h = max(y for _, y in cells) + 1
    rows = []
    for y in range(h):
        s, x = "", 0
        row = [(x, y) in cells for x in range(w)]
        while x < w:
            k = x
            while k < w and row[k] == row[x]:
                k += 1
            if row[x] or k < w:
                s += (str(k - x) if k - x > 1 else "") + ("o" if row[x] else "b")
            x = k
        rows.append(s)
    return "$".join(rows) + "!"


def strict(c) -> bool:
    cs = components(set(c), 1)
    if len(cs) == 1:
        return True
    # every proper split into islands must break stability (drop pseudo still lifes)
    def stable(s):
        n = Counter((x + i, y + j) for x, y in s for i, j in NB)
        return all(n[p] in (2, 3) for p in s) and all(k != 3 or p in s for p, k in n.items())
    for m in range(1, 2 ** (len(cs) - 1)):
        a = set().union(*(cs[i] for i in range(len(cs)) if m >> i & 1))
        if stable(a) and stable(set(c) - a):
            return False
    return True


sys.setrecursionlimit(10000)
# first live cell in scan order at the origin: everything lexicographically smaller is dead
R = MAXPOP
rec({(0, 0)}, {(x, y) for x in range(-R, 1) for y in range(-R, R + 1) if (x, y) < (0, 0)})
good = sorted((c for c in found if strict(c)), key=lambda c: (len(c), sorted(c)))
cnt = Counter(len(c) for c in good)
print("counts", dict(sorted(cnt.items())), file=sys.stderr)
i = Counter()
for c in good:
    i[len(c)] += 1
    print(f"s{len(c)}_{i[len(c)]}", rle(c))
