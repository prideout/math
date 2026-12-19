#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the SVG figures for Note 0003 (A Proof of the List 1-2-3 Conjecture).

The sums in Figure 1 are computed from the chosen labels, and the matchings in
Figure 3 are checked to have the largest deficiency of all sets of edges. Figure 2
is a Mermaid diagram in the note itself.

The figures have no background, and their colors are legible on both the light
and the dark theme of GitHub.
"""

from __future__ import annotations

import math
from itertools import combinations
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0003"

WIDTH = 800  # Roughly the width of a note on GitHub.
RADIUS = 17  # Radius of a vertex that shows a sum.

GRAY = "#6E7781"
BLUE = "#316DCA"
RED = "#CF222E"
ORANGE = "#BC4C00"

Point = tuple[float, float]
Edge = tuple[int, int]


def neighbors(edges: list[Edge], chosen: set[Edge]) -> set[Edge]:
    """N(F): the edges that share a vertex with another edge, which is in F."""
    return {f for f in edges if any(e != f and set(e) & set(f) for e in chosen)}


def check_matching(edges: list[Edge], matching: set[Edge]) -> None:
    """Check that the matching has the largest deficiency |F| - |N(F)|."""
    ends = [v for e in matching for v in e]
    assert len(ends) == len(set(ends)), "not a matching"
    largest = max(
        size - len(neighbors(edges, set(subset)))
        for size in range(len(edges) + 1)
        for subset in combinations(edges, size)
    )
    assert len(matching) - len(neighbors(edges, matching)) == largest > 0


class Figure:
    def __init__(self, height: int) -> None:
        self.height = height
        self.items: list[str] = []

    def text(self, x: float, y: float, content: object, *, fill: str = GRAY, size: int = 15) -> None:
        self.items.append(
            f'<text x="{x:.1f}" y="{y:.1f}" dy=".35em" font-size="{size}" fill="{fill}">{content}</text>'
        )

    def italic(self, x: float, y: float, letter: str, subscript: object = "", *, fill: str = GRAY) -> None:
        self.text(
            x,
            y,
            f'<tspan font-style="italic">{letter}</tspan><tspan dy="4" font-size="11">{subscript}</tspan>',
            fill=fill,
        )

    def line(self, p: Point, q: Point, stroke: str, *, width: float = 2) -> None:
        self.items.append(
            f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" '
            f'stroke="{stroke}" stroke-width="{width}"/>'
        )

    def vertex(self, p: Point, label: object = "", *, fill: str = GRAY, radius: float = 6) -> None:
        self.items.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{radius}" fill="{fill}"/>')
        if label != "":
            self.text(*p, label, fill="#FFFFFF")

    def block(self, x: float, y: float, width: float, height: float, color: str, opacity: float) -> None:
        self.items.append(
            f'<rect x="{x}" y="{y}" width="{width}" height="{height}" fill="{color}" '
            f'fill-opacity="{opacity}" stroke="{GRAY}" stroke-width="1.5"/>'
        )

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
    """Two choices from the same lists: one with equal sums at an edge, one valid."""
    positions = [(0, -95), (-125, 0), (125, 0), (0, 95)]
    # Each edge has its list, and the offset of the list from its midpoint.
    lists: dict[Edge, tuple[list[int], Point]] = {
        (0, 1): ([1, 2, 4], (-30, -17)),
        (0, 2): ([0, 1, 3], (30, -17)),
        (1, 2): ([2, 5, 6], (0, -14)),
        (1, 3): ([1, 3, 7], (-30, 17)),
        (2, 3): ([-1, 2, 3], (34, 17)),
    }
    smallest = {e: min(values) for e, (values, _) in lists.items()}
    valid = smallest | {(0, 1): 2}

    fig = Figure(278)
    for name, x, chosen, conflicts in [("(a)", 205, smallest, [(0, 2)]), ("(b)", 595, valid, [])]:
        points = [(x + dx, 122 + dy) for dx, dy in positions]
        sums = [sum(label for e, label in chosen.items() if v in e) for v in range(4)]
        assert [e for e in lists if sums[e[0]] == sums[e[1]]] == conflicts
        for e, (values, (dx, dy)) in lists.items():
            assert len(set(values)) == 3 and chosen[e] in values
            p, q = (points[v] for v in e)
            fig.line(p, q, RED if e in conflicts else GRAY)
            spans = []
            for i, value in enumerate(values):
                style = f' fill="{BLUE}" font-weight="bold"' if value == chosen[e] else ""
                gap = ' dx="8"' if i else ""
                spans.append(f"<tspan{gap}{style}>{str(value).replace('-', '−')}</tspan>")
            fig.text((p[0] + q[0]) / 2 + dx, (p[1] + q[1]) / 2 + dy, "".join(spans))
        red = {v for e in conflicts for v in e}
        for v, p in enumerate(points):
            fig.vertex(p, str(sums[v]).replace("-", "−"), fill=RED if v in red else BLUE, radius=RADIUS)
        fig.text(x, 262, name)
    fig.save("figure1.svg")


def figure3() -> None:
    """The matching M and the set D = N(M) in two trees."""
    fig = Figure(170)

    def draw(points: list[Point], edges: list[Edge], matching: set[Edge]) -> None:
        check_matching(edges, matching)
        around = neighbors(edges, matching)
        assert matching | around == set(edges)
        for u, v in edges:
            fig.line(points[u], points[v], BLUE if (u, v) in matching else ORANGE, width=4)
        for p in points:
            fig.vertex(p)

    path = [(60 + 90 * i, 75) for i in range(4)]
    draw(path, [(0, 1), (1, 2), (2, 3)], {(0, 1), (2, 3)})
    for i in range(3):
        fig.italic(105 + 90 * i, 53, "x", i + 1, fill=ORANGE if i == 1 else BLUE)
    fig.text(195, 154, "(a)")

    spine = [(420 + 80 * i, 110) for i in range(5)]
    teeth = [(x, 35) for x, _ in spine]
    pairs = {(i, i + 5) for i in range(5)}
    draw(spine + teeth, [(i, i + 1) for i in range(4)] + sorted(pairs), pairs)
    fig.text(580, 154, "(b)")

    fig.save("figure3.svg")


def figure4() -> None:
    """The blocks of the coefficient matrix of the differences."""
    fig = Figure(235)
    left, top, columns, rows = 290, 40, (110, 190), (65, 115)
    fig.block(left, top, columns[0], rows[0], BLUE, 0.15)
    fig.block(left + columns[0], top, columns[1], rows[0], GRAY, 0)
    fig.block(left, top + rows[0], columns[0], rows[1], GRAY, 0.1)
    fig.block(left + columns[0], top + rows[0], columns[1], rows[1], ORANGE, 0.15)

    x = (left + columns[0] / 2, left + columns[0] + columns[1] / 2)
    y = (top + rows[0] / 2, top + rows[0] + rows[1] / 2)
    fig.italic(x[0], 22, "D")
    fig.italic(x[1], 22, "E \\ D")
    fig.italic(left - 18, y[0], "M")
    fig.italic(left - 30, y[1], "E \\ M")
    fig.italic(x[0], y[0], "A", fill=BLUE)
    fig.text(x[1], y[0], 0)
    fig.italic(x[1], y[1], "B", fill=ORANGE)
    fig.save("figure4.svg")


if __name__ == "__main__":
    figure1()
    figure3()
    figure4()
