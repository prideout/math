#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the figures for Note 0013.

Figure 1: the r x r array as a hypergraph, with a weak weighting from {1, 2}.
Figure 2: rows of an incidence matrix that are separated, or almost equal.
"""

from __future__ import annotations

from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0013"

BLUE = "#316DCA"
ORANGE = "#D96B27"
GRAY = "#6E7781"
LIGHT = "#C9D1D9"


def text(x: float, y: float, s: str, color: str = GRAY, size: int = 15, weight: int = 400) -> str:
    return (f'<text x="{x:.1f}" y="{y:.1f}" fill="{color}" font-size="{size}" '
            f'font-weight="{weight}">{s}</text>')


def save(name: str, title: str, width: int, height: int, items: list[str]) -> None:
    svg = (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
           f'viewBox="0 0 {width} {height}" text-anchor="middle" '
           f'font-family="Helvetica, Arial, sans-serif">\n<title>{title}</title>\n'
           + "\n".join(items) + "\n</svg>\n")
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    (OUT_DIR / name).write_text(svg, encoding="utf-8")
    print(OUT_DIR / name)


def array_figure() -> None:
    """Edges are rows and columns, vertices are cells, and each vertex shows its sum."""
    rows, cols = [1, 2, 2, 1], [2, 1, 1, 2]
    n, step, x0, y0 = 4, 54.0, 100.0, 78.0
    color = {1: BLUE, 2: ORANGE}
    items = []
    span = (n - 1) * step + 40
    for i, lab in enumerate(rows):
        items.append(f'<rect x="{x0 - 20:.1f}" y="{y0 + i * step - 20:.1f}" width="{span:.1f}" '
                     f'height="40" rx="20" fill="{color[lab]}" fill-opacity="0.10" '
                     f'stroke="{color[lab]}" stroke-width="2"/>')
        items.append(text(x0 - 38, y0 + i * step + 5, str(lab), color[lab], 15, 600))
    for j, lab in enumerate(cols):
        items.append(f'<rect x="{x0 + j * step - 20:.1f}" y="{y0 - 20:.1f}" width="40" '
                     f'height="{span:.1f}" rx="20" fill="{color[lab]}" fill-opacity="0.10" '
                     f'stroke="{color[lab]}" stroke-width="2"/>')
        items.append(text(x0 + j * step, y0 - 32, str(lab), color[lab], 15, 600))
    sums = [[a + b for b in cols] for a in rows]
    assert all(len(set(line)) > 1 for line in sums + [list(c) for c in zip(*sums)])
    for i in range(n):
        for j in range(n):
            x, y = x0 + j * step, y0 + i * step
            items.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="12" fill="white" '
                         f'stroke="{GRAY}" stroke-width="1.8"/>')
            items.append(text(x, y + 4.6, str(sums[i][j]), GRAY, 13, 600))
    save("figure1.svg", "A weak weighting of the array hypergraph", 340, 290, items)


def rows_figure() -> None:
    """Five vertices of one edge as rows; a filled square means that the edge contains the vertex."""
    cell, gap, m = 15.0, 9.0, 20
    shared = set(range(2))

    # Panel (a): every row has three private edges of its own.
    private = [set(range(2 + 3 * k, 5 + 3 * k)) for k in range(5)]
    left = [shared | p for p in private]
    left[0].add(17)
    left[2].add(17)
    # Panel (b): the rows agree except in a few columns.
    base = {0, 1, 3, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19}
    right = [base, base ^ {5}, base ^ {12}, base ^ {5, 12}, base ^ {15}]

    def panel(x0: float, rows: list[set[int]], hot, caption: str) -> list[str]:
        out = []
        for i, row in enumerate(rows):
            y = 26 + i * (cell + gap)
            for j in range(m):
                on = j in row
                fill = (ORANGE if hot(i, j) else BLUE) if on else "white"
                stroke = ORANGE if hot(i, j) else (BLUE if on else LIGHT)
                out.append(f'<rect x="{x0 + j * (cell + 1.5):.1f}" y="{y:.1f}" width="{cell:.1f}" '
                           f'height="{cell:.1f}" rx="2.5" fill="{fill}" '
                           f'fill-opacity="{0.85 if on else 1}" stroke="{stroke}" '
                           f'stroke-width="1.4"/>')
        out.append(text(x0 + m * (cell + 1.5) / 2, 176, caption))
        return out

    items = panel(30, left, lambda i, j: j in private[i], "(a) Many private edges")
    varies = {j for j in range(m) if len({j in r for r in right}) > 1}
    items += panel(420, right, lambda i, j: j in varies, "(b) Few edges that matter")
    save("figure2.svg", "Separated rows and close rows", 780, 192, items)


if __name__ == "__main__":
    array_figure()
    rows_figure()
