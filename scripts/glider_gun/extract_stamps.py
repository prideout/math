"""Split Golly stamp-collection RLEs into separate oscillators and verify each period.

Usage: uv run --offline python extract_stamps.py OUT MAXP FILE...
Cells are clustered by Chebyshev distance <= 2 of everything that is alive during 60 ticks, so parts
that interact stay together. Output lines: `period name rle`, duplicates (D4 + phase) removed.
Source patterns: Golly, Patterns/Life (see the file headers for discovery credits).
"""

from __future__ import annotations

import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).parent))
from gen_rle import rle
from verify_conduits import d4_canonical, parse_rle, step


def clusters(seeds: set, r: int) -> list[set]:
    rem, out = set(seeds), []
    nb = [(i, j) for i in range(-r, r + 1) for j in range(-r, r + 1) if i or j]
    while rem:
        s = rem.pop()
        comp, st = {s}, [s]
        while st:
            x, y = st.pop()
            for i, j in nb:
                p = (x + i, y + j)
                if p in rem:
                    rem.remove(p)
                    comp.add(p)
                    st.append(p)
        out.append(comp)
    return out


def main() -> None:
    out, maxp = open(sys.argv[1], "w"), int(sys.argv[2])
    seen, n, per = set(), 0, {}
    for f in sys.argv[3:]:
        g = parse_rle(pathlib.Path(f).read_text())
        ever, h = set(g), g
        for _ in range(60):
            h = step(h)
            ever |= h
        tag = re.sub(r"[^a-z0-9]", "", pathlib.Path(f).stem)[:10]
        for k, comp in enumerate(clusters(ever, 2)):
            c0 = comp & g
            if not c0:
                continue
            c, p = step(c0), 1
            while c != c0 and p <= maxp:
                c, p = step(c), p + 1
            if c != c0 or p < 2:
                continue
            forms, c = [], c0
            for _ in range(p):
                forms.append(c)
                c = step(c)
            key = (p, d4_canonical(min(forms, key=lambda z: (len(z), sorted(d4_canonical(z))))))
            if key in seen:
                continue
            seen.add(key)
            n += 1
            per[p] = per.get(p, 0) + 1
            out.write(f"{p} {tag}{k} {rle(c0)}\n")
    print(n, dict(sorted(per.items())))


if __name__ == "__main__":
    main()
