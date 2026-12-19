#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the SVG figure for Note 0002 (The 1-2-3 Theorem).

Every valid labeling is checked before it is drawn: all edge labels must lie in
{1, 2, 3}, and adjacent vertices must have different sums of incident labels.

The figure has no background, and its colors are legible on both the light and
the dark theme of GitHub.
"""

from __future__ import annotations

import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0002"

WIDTH = 800  # Roughly the width of a note on GitHub.
RADIUS = 17  # Vertex radius.
LABEL_OFFSET = 14  # Distance from an edge to its label.

GRAY = "#6E7781"
BLUE = "#316DCA"
RED = "#CF222E"

Point = tuple[float, float]
Edge = tuple[int, int]


def polygon(n: int, center: Point, radius: float, start_deg: float = -90.0) -> list[Point]:
    """The vertices of a regular n-gon, clockwise from `start_deg`."""
    start = math.radians(start_deg)
    angles = [start + 2 * math.pi * i / n for i in range(n)]
    return [(center[0] + radius * math.cos(a), center[1] + radius * math.sin(a)) for a in angles]


def label_position(p: Point, q: Point, center: Point | None, t: float = 0.5) -> Point:
    """A point beside pq, a fraction t along it, facing away from `center`."""
    x, y = p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])
    length = math.dist(p, q)
    nx, ny = (q[1] - p[1]) / length, (p[0] - q[0]) / length
    side = (x - center[0]) * nx + (y - center[1]) * ny if center else 0.0
    if abs(side) < 1e-6:
        side = nx if abs(ny) < 1e-6 else -ny
    offset = math.copysign(LABEL_OFFSET, side)
    return x + offset * nx, y + offset * ny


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
        size: int = 15,
        bold: bool = False,
        italic: bool = False,
    ) -> None:
        weight = ' font-weight="bold"' if bold else ""
        style = ' font-style="italic"' if italic else ""
        self.items.append(
            f'<text x="{x:.1f}" y="{y:.1f}" dy=".35em" font-size="{size}" '
            f'fill="{fill}"{weight}{style}>{content}</text>'
        )

    def line(self, p: Point, q: Point, stroke: str = GRAY, *, width: float = 2) -> None:
        self.items.append(
            f'<line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" '
            f'stroke="{stroke}" stroke-width="{width}"/>'
        )

    def vertex(
        self,
        p: Point,
        label: object,
        *,
        fill: str = BLUE,
        italic: bool = False,
    ) -> None:
        self.items.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{RADIUS}" fill="{fill}"/>')
        self.text(*p, label, fill="#FFFFFF", italic=italic)

    def graph_name(self, x: float, y: float, letter: str, subscript: int) -> None:
        self.text(
            x,
            y,
            f'<tspan font-style="italic">{letter}</tspan><tspan dy="4" font-size="11">{subscript}</tspan>',
        )

    def labeled_graph(
        self,
        points: list[Point],
        edges: list[Edge],
        labels: list[int],
        *,
        center: Point | None = None,
        label_at: dict[int, float] | None = None,
    ) -> None:
        """Draw a valid 1-2-3 labeling, checking that adjacent sums differ."""
        assert len(edges) == len(labels)
        assert all(label in (1, 2, 3) for label in labels)
        sums = [0] * len(points)
        for (u, v), label in zip(edges, labels):
            sums[u] += label
            sums[v] += label
        assert all(sums[u] != sums[v] for u, v in edges), f"conflict in sums: {sums}"

        for idx, ((u, v), label) in enumerate(zip(edges, labels)):
            self.line(points[u], points[v], GRAY)
            t = (label_at or {}).get(idx, 0.5)
            lx, ly = label_position(points[u], points[v], center, t)
            self.text(lx, ly, label, fill=BLUE, bold=True)
        for p, total in zip(points, sums):
            self.vertex(p, total, fill=BLUE)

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
    """K_2 (impossible) alongside valid 1-2-3 labelings of K_3, C_4, and K_4."""
    fig = Figure(212)
    name_y = 194.0

    # K_2: any chosen label x gives both endpoints sum x.
    k2_pts = [(48.0, 96.0), (140.0, 96.0)]
    fig.line(k2_pts[0], k2_pts[1], RED)
    fig.text(94.0, 78.0, "x", fill=BLUE, bold=True, italic=True)
    for p in k2_pts:
        fig.vertex(p, "x", fill=RED, italic=True)
    fig.graph_name(94.0, name_y, "K", 2)

    # K_3: labels 1, 2, 3 give distinct sums 4, 3, 5.
    k3_center = (280.0, 108.0)
    k3_pts = polygon(3, k3_center, 66.0)
    fig.labeled_graph(k3_pts, [(0, 1), (1, 2), (2, 0)], [1, 2, 3], center=k3_center)
    fig.graph_name(280.0, name_y, "K", 3)

    # C_4: labels 1, 1, 2, 2 give sums 3, 2, 3, 4 (non-adjacent vertices tie at 3).
    c4_center = (480.0, 96.0)
    c4_pts = polygon(4, c4_center, 74.0, start_deg=-135.0)
    fig.labeled_graph(c4_pts, [(0, 1), (1, 2), (2, 3), (3, 0)], [1, 1, 2, 2], center=c4_center)
    fig.graph_name(480.0, name_y, "C", 4)

    # K_4: three spokes labeled 1 and outer triangle 1, 2, 3 give sums 3, 5, 4, 6.
    k4_center = (686.0, 110.0)
    outer = polygon(3, k4_center, 82.0)
    k4_pts = [k4_center, outer[0], outer[1], outer[2]]
    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1)]
    k4_labels = [1, 1, 1, 1, 2, 3]
    fig.labeled_graph(
        k4_pts,
        k4_edges,
        k4_labels,
        center=k4_center,
        label_at={0: 0.5, 1: 0.44, 2: 0.44},
    )
    fig.graph_name(686.0, name_y, "K", 4)

    fig.save("figure1.svg")


if __name__ == "__main__":
    figure1()
