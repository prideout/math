#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the SVG figures for Note 0006 (Ringel's Conjecture for Large Trees).

Every drawn copy is checked to be rainbow, its translates are checked to
decompose the complete graph, and both matchings of the switcher are checked to
use the same colors apart from the one that is switched.

Figure 2 is a Mermaid diagram in the note itself.

The figures have no background, and their colors are legible on both the light
and the dark theme of GitHub.
"""

from __future__ import annotations

import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0006"

WIDTH = 800  # Roughly the width of a note on GitHub.
RADIUS = 15  # Vertex radius.

GRAY = "#6E7781"
BLUE = "#316DCA"
RED = "#CF222E"
ORANGE = "#BC4C00"
PURPLE = "#8250DF"
COLORS = {1: BLUE, 2: RED, 3: ORANGE, 4: PURPLE}

Point = tuple[float, float]
Edge = tuple[int, int]


def color(x: int, y: int, n: int) -> int:
    """The cyclic distance of x and y modulo 2n + 1."""
    d = (x - y) % (2 * n + 1)
    return min(d, 2 * n + 1 - d)


def check_decomposition(copy: list[Edge], n: int) -> None:
    """Check that the copy is rainbow, and that its translates decompose K_{2n+1}."""
    size = 2 * n + 1
    assert sorted(color(x, y, n) for x, y in copy) == list(range(1, n + 1))
    covered = [frozenset(((x + i) % size, (y + i) % size)) for i in range(size) for x, y in copy]
    assert len(covered) == len(set(covered)) == size * (size - 1) // 2


def polygon(n: int, center: Point, radius: float) -> list[Point]:
    """The vertices of a regular n-gon, clockwise from the top."""
    angles = [2 * math.pi * i / n - math.pi / 2 for i in range(n)]
    return [(center[0] + radius * math.cos(a), center[1] + radius * math.sin(a)) for a in angles]


class Figure:
    def __init__(self, height: int) -> None:
        self.height = height
        self.items: list[str] = []

    def text(self, x: float, y: float, content: object, *, fill: str = GRAY, size: int = 15) -> None:
        self.items.append(
            f'<text x="{x:.1f}" y="{y:.1f}" dy=".35em" font-size="{size}" fill="{fill}">{content}</text>'
        )

    def variable(self, x: float, y: float, letter: str, subscript: object = "", *, fill: str = GRAY) -> None:
        self.text(
            x,
            y,
            f'<tspan font-style="italic">{letter}</tspan><tspan dy="4" font-size="11">{subscript}</tspan>',
            fill=fill,
        )

    def line(self, p: Point, q: Point, stroke: str, *, width: float = 2, dashed: bool = False) -> None:
        dash = ' stroke-dasharray="5 5"' if dashed else ""
        self.items.append(
            f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" '
            f'stroke="{stroke}" stroke-width="{width}"{dash}/>'
        )

    def vertex(self, p: Point, label: object = "", *, fill: str = GRAY, radius: float = RADIUS) -> None:
        self.items.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{radius}" fill="{fill}"/>')
        if label != "":
            self.text(*p, label, fill="#FFFFFF", size=14)

    def save(self, name: str) -> None:
        path = OUT_DIR / name
        path.write_text(
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{self.height}" '
            f'viewBox="0 0 {WIDTH} {self.height}" text-anchor="middle" '
            f'font-family="Helvetica, Arial, sans-serif">\n' + "\n".join(self.items) + "\n</svg>\n",
            encoding="utf-8",
        )
        print(path)


def figure1() -> None:
    """A rainbow copy of a tree in K_9, one of its translates, and K_9."""
    n, size = 4, 9
    # The tree has the path a-b-c-d and the edge b-e.
    tree = [(0, 1), (1, 2), (2, 3), (1, 4)]
    position = [1, 0, 4, 6, 3]
    copy = [(position[u], position[v]) for u, v in tree]
    check_decomposition(copy, n)

    fig = Figure(290)
    everything = [(x, y) for x in range(size) for y in range(x)]
    panels = [
        ("(a)", 140, copy, 3),
        ("(b)", 400, [((x + 1) % size, (y + 1) % size) for x, y in copy], 3),
        ("(c)", 660, everything, 1.5),
    ]
    for name, x, edges, width in panels:
        points = polygon(size, (x, 125), 105)
        for u, v in edges:
            fig.line(points[u], points[v], COLORS[color(u, v, n)], width=width)
        used = {v for e in edges for v in e}
        for i, p in enumerate(points):
            if i in used:
                fig.vertex(p, i)
            else:
                fig.vertex(p, radius=4)
        fig.text(x, 272, name)
    fig.save("figure1.svg")


def figure3() -> None:
    """A switcher for three colors, in two of its three states."""
    d = 3

    def matching(j: int) -> dict[int, tuple[str, int]]:
        """The edge used at each x_i when the color c_j is absorbed."""
        return {i: ("c", i) if i == j else ("e", i) if i < j else ("e", i - 1) for i in range(1, d + 1)}

    for j in range(1, d + 1):
        assert sorted(matching(j).values()) == sorted([("c", j)] + [("e", i) for i in range(1, d)])

    fig = Figure(215)
    for name, left, j in [("(a)", 60, 1), ("(b)", 460, 3)]:
        chosen = matching(j)
        for i in range(1, d + 1):
            x = left + 140 * (i - 1)
            options = [(("c", i), 0)]
            if i > 1:
                options.append((("e", i - 1), -42))
            if i < d:
                options.append((("e", i), 42))
            for (letter, k), dx in options:
                end = (x + dx, 45)
                stroke = BLUE if letter == "c" else {1: RED, 2: ORANGE}[k]
                used = chosen[i] == (letter, k)
                fig.line((x, 140), end, stroke, width=3.5 if used else 1.5, dashed=not used)
                fig.vertex(end, radius=5, fill=stroke if used else GRAY)
                fig.variable(end[0], 22, letter, k, fill=stroke)
            fig.vertex((x, 140), radius=7)
            fig.variable(x, 166, "x", i)
        fig.text(left + 140, 200, name)
    fig.save("figure3.svg")


if __name__ == "__main__":
    figure1()
    figure3()
