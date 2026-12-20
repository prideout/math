#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the SVG figures for Note 0007 (The Tutte Polynomial Detects a Cycle of Length at Least Six).

Figure 1 checks by brute-force cycle enumeration that panel (a) has circumference 5
and panel (b) has a 6-cycle. Figure 2 illustrates the two cases of the four-vertex
weighted-cycle lemma.

The figures have no background, and their colors are legible on both the light and
the dark theme of GitHub.
"""

from __future__ import annotations

from itertools import permutations
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0007"

WIDTH = 800  # Roughly the width of a note on GitHub.
RADIUS = 13  # Vertex radius when labeled.

GRAY = "#6E7781"
BLUE = "#316DCA"
ORANGE = "#BC4C00"
RED = "#CF222E"

Point = tuple[float, float]
Edge = tuple[int, int]


def max_cycle_length(n: int, edges: list[Edge]) -> int:
    """Return the circumference (longest simple cycle length) of a small graph."""
    adj = {frozenset(e) for e in edges}
    best = 0
    for length in range(3, n + 1):
        for cyc in permutations(range(n), length):
            if cyc[0] != min(cyc):
                continue
            if all(frozenset((cyc[i], cyc[(i + 1) % length])) in adj for i in range(length)):
                best = length
                break
    return best


class Figure:
    def __init__(self, height: int) -> None:
        self.height = height
        self.items: list[str] = []

    def text(
        self,
        x: float,
        y: float,
        content: object,
        *,
        fill: str = GRAY,
        size: int = 14,
        bold: bool = False,
        italic: bool = False,
    ) -> None:
        weight = ' font-weight="bold"' if bold else ""
        style = ' font-style="italic"' if italic else ""
        self.items.append(
            f'<text x="{x:.1f}" y="{y:.1f}" dy=".35em" font-size="{size}" '
            f'fill="{fill}"{weight}{style}>{content}</text>'
        )

    def line(
        self,
        p: Point,
        q: Point,
        stroke: str = GRAY,
        *,
        width: float = 2.5,
        dashed: bool = False,
        opacity: float = 1.0,
    ) -> None:
        dash = ' stroke-dasharray="6,4"' if dashed else ""
        op = f' stroke-opacity="{opacity:.2f}"' if opacity < 1.0 else ""
        self.items.append(
            f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" '
            f'stroke="{stroke}" stroke-width="{width}"{dash}{op}/>'
        )

    def curve(
        self,
        p: Point,
        ctrl: Point,
        q: Point,
        stroke: str = BLUE,
        *,
        width: float = 2.5,
    ) -> None:
        self.items.append(
            f'<path d="M {p[0]:.1f} {p[1]:.1f} Q {ctrl[0]:.1f} {ctrl[1]:.1f} '
            f'{q[0]:.1f} {q[1]:.1f}" fill="none" stroke="{stroke}" stroke-width="{width}"/>'
        )

    def vertex(
        self,
        p: Point,
        label: object = "",
        *,
        fill: str = GRAY,
        radius: float = 6,
        italic: bool = False,
    ) -> None:
        self.items.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{radius}" fill="{fill}"/>')
        if label != "":
            self.text(*p, label, fill="#FFFFFF", size=13, italic=italic)

    def save(self, name: str) -> None:
        OUT_DIR.mkdir(parents=True, exist_ok=True)
        path = OUT_DIR / name
        path.write_text(
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{self.height}" '
            f'viewBox="0 0 {WIDTH} {self.height}" text-anchor="middle" '
            f'font-family="Helvetica, Arial, sans-serif">\n' + "\n".join(self.items) + "\n</svg>\n",
            encoding="utf-8",
        )
        print(path)


def figure1() -> None:
    """A 6-vertex graph of circumference 5 with two series pairs, and adding chord 13."""
    # Vertices: 0..4 are the 5-cycle, 5 is the outside vertex x adjacent to 0 and 2.
    offsets: list[Point] = [
        (-100.0, 0.0),   # 0
        (0.0, 0.0),      # 1
        (100.0, 0.0),    # 2
        (64.0, 96.0),    # 3
        (-64.0, 96.0),   # 4
        (0.0, -78.0),    # 5 (x)
    ]
    labels = ["0", "1", "2", "3", "4", "x"]
    base_edges: list[Edge] = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (2, 5)]
    chord_edges: list[Edge] = base_edges + [(1, 3)]

    assert max_cycle_length(6, base_edges) == 5
    assert max_cycle_length(6, chord_edges) == 6

    fig = Figure(252)
    cy = 108.0

    # Panel (a): two disjoint series pairs (orange at x, blue at 1).
    pts_a = [(210.0 + dx, cy + dy) for dx, dy in offsets]
    orange_a = {(0, 5), (2, 5)}
    blue_a = {(0, 1), (1, 2)}
    for u, v in base_edges:
        color = ORANGE if (u, v) in orange_a else BLUE if (u, v) in blue_a else GRAY
        width = 3.5 if color != GRAY else 2.2
        fig.line(pts_a[u], pts_a[v], color, width=width)
    for i, p in enumerate(pts_a):
        vcolor = ORANGE if i == 5 else BLUE if i == 1 else GRAY
        fig.vertex(p, labels[i], fill=vcolor, radius=RADIUS, italic=(i == 5))
    fig.text(210.0, 236.0, "(a)", size=15)

    # Panel (b): adding chord 13 creates the red 6-cycle 0-x-2-1-3-4-0.
    pts_b = [(590.0 + dx, cy + dy) for dx, dy in offsets]
    cycle6 = {(0, 5), (2, 5), (1, 2), (1, 3), (3, 4), (4, 0)}
    for u, v in chord_edges:
        in_cyc = (u, v) in cycle6
        fig.line(pts_b[u], pts_b[v], RED if in_cyc else GRAY, width=3.5 if in_cyc else 2.0)
    for i, p in enumerate(pts_b):
        fig.vertex(p, labels[i], fill=RED, radius=RADIUS, italic=(i == 5))
    fig.text(590.0, 236.0, "(b)", size=15)

    fig.save("figure1.svg")


def figure2() -> None:
    """Two cases of Lemma 5 on a 4-vertex weighted multigraph: finding a weight-6 cycle."""
    fig = Figure(252)
    cy = 112.0
    half = 66.0

    def square(cx: float) -> list[Point]:
        return [
            (cx - half, cy - half),  # 0: top-left
            (cx + half, cy - half),  # 1: top-right
            (cx + half, cy + half),  # 2: bottom-right
            (cx - half, cy + half),  # 3: bottom-left
        ]

    # Panel (a): two sides available with parallel weight-1 edges (top and bottom).
    pts_a = square(210.0)
    # Faint dashed weight-2 edges on top and bottom (replaced).
    fig.line(pts_a[0], pts_a[1], ORANGE, width=3.0, dashed=True, opacity=0.45)
    fig.line(pts_a[3], pts_a[2], ORANGE, width=3.0, dashed=True, opacity=0.45)
    # Active weight-2 sides (left and right).
    fig.line(pts_a[0], pts_a[3], ORANGE, width=4.0)
    fig.line(pts_a[1], pts_a[2], ORANGE, width=4.0)
    # Active parallel weight-1 arcs (top and bottom).
    fig.curve(pts_a[0], (210.0, cy - half - 36.0), pts_a[1], BLUE, width=2.8)
    fig.curve(pts_a[3], (210.0, cy + half + 36.0), pts_a[2], BLUE, width=2.8)
    # Weight labels.
    fig.text(210.0, cy - half - 30.0, "1", fill=BLUE, bold=True)
    fig.text(210.0, cy + half + 30.0, "1", fill=BLUE, bold=True)
    fig.text(210.0 - half - 18.0, cy, "2", fill=ORANGE, bold=True)
    fig.text(210.0 + half + 18.0, cy, "2", fill=ORANGE, bold=True)
    for p in pts_a:
        fig.vertex(p, fill=GRAY, radius=7)
    fig.text(210.0, 234.0, "(a)", size=15)

    # Panel (b): both diagonals are weight-1, paired with two opposite weight-2 sides.
    pts_b = square(590.0)
    # Faint dashed top and bottom weight-2 sides (not used).
    fig.line(pts_b[0], pts_b[1], ORANGE, width=3.0, dashed=True, opacity=0.45)
    fig.line(pts_b[3], pts_b[2], ORANGE, width=3.0, dashed=True, opacity=0.45)
    # Active opposite weight-2 sides (left and right).
    fig.line(pts_b[0], pts_b[3], ORANGE, width=4.0)
    fig.line(pts_b[1], pts_b[2], ORANGE, width=4.0)
    # Active weight-1 diagonals.
    fig.line(pts_b[0], pts_b[2], BLUE, width=2.8)
    fig.line(pts_b[1], pts_b[3], BLUE, width=2.8)
    # Weight labels.
    fig.text(590.0 - half - 18.0, cy, "2", fill=ORANGE, bold=True)
    fig.text(590.0 + half + 18.0, cy, "2", fill=ORANGE, bold=True)
    fig.text(590.0 - 26.0, cy - 40.0, "1", fill=BLUE, bold=True)
    fig.text(590.0 + 26.0, cy - 40.0, "1", fill=BLUE, bold=True)
    for p in pts_b:
        fig.vertex(p, fill=GRAY, radius=7)
    fig.text(590.0, 234.0, "(b)", size=15)

    fig.save("figure2.svg")


if __name__ == "__main__":
    figure1()
    figure2()
