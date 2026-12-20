#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the SVG figures for Note 0001 (Antimagic Graph Conjecture).

Every labeling is checked before it is drawn: the labels must be a bijection onto
{1, ..., |E|}, and the vertex sums must be pairwise distinct, except in the two
counterexamples (K_2 and the cyclic labeling of C_6).

The figures have no background, and their colors are legible on both the light
and the dark theme of GitHub.
"""

from __future__ import annotations

import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0001"

WIDTH = 800  # Roughly the width of a note on GitHub.
RADIUS = 17  # Vertex radius.
LABEL_OFFSET = 13  # Distance from an edge to its label.

GRAY = "#6E7781"
BLUE = "#316DCA"
RED = "#CF222E"
ORANGE = "#BC4C00"
PURPLE = "#8250DF"

Point = tuple[float, float]
Edge = tuple[int, int]


def vertex_sums(n: int, edges: list[Edge], labels: list[int], *, antimagic: bool = True) -> list[int]:
    """Return the vertex sums, after checking that the labeling is as claimed."""
    assert len(labels) == len(edges)
    assert sorted(labels) == list(range(1, len(edges) + 1)), f"not a bijection: {labels}"
    sums = [0] * n
    for (u, v), label in zip(edges, labels):
        sums[u] += label
        sums[v] += label
    assert (len(set(sums)) == n) == antimagic, f"expected antimagic={antimagic}: {sums}"
    return sums


def polygon(n: int, center: Point, radius: float) -> list[Point]:
    """The vertices of a regular n-gon, clockwise from the top."""
    angles = [2 * math.pi * i / n - math.pi / 2 for i in range(n)]
    return [(center[0] + radius * math.cos(a), center[1] + radius * math.sin(a)) for a in angles]


def label_position(p: Point, q: Point, center: Point | None, t: float) -> Point:
    """A point beside pq, a fraction t of the way along it, facing away from `center`.

    Without a center, or if it is in line with pq, the label goes above the edge,
    or to the right of a vertical edge.
    """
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

    def text(self, x: float, y: float, content: object, *, fill: str = GRAY, size: int = 15) -> None:
        self.items.append(
            f'<text x="{x:.1f}" y="{y:.1f}" dy=".35em" font-size="{size}" fill="{fill}">{content}</text>'
        )

    def graph(
        self,
        points: list[Point],
        edges: list[Edge],
        labels: list[int],
        *,
        antimagic: bool = True,
        center: Point | None = None,
        label_at: dict[int, float] | None = None,
        vertex_colors: dict[int, str] | None = None,
        edge_colors: dict[int, str] | None = None,
    ) -> None:
        """Draw a graph with its edge labels, and the vertex sums in the vertices.

        `label_at` moves a label along its edge, from the default of 0.5. It and
        `edge_colors` are indexed by label rather than by edge.
        """
        sums = vertex_sums(len(points), edges, labels, antimagic=antimagic)
        for (u, v), label in zip(edges, labels):
            (x1, y1), (x2, y2) = points[u], points[v]
            color = (edge_colors or {}).get(label, GRAY)
            self.items.append(
                f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
                f'stroke="{color}" stroke-width="2"/>'
            )
            t = (label_at or {}).get(label, 0.5)
            x, y = label_position(points[u], points[v], center, t)
            self.text(x, y, label, fill=color)
        for i, ((x, y), total) in enumerate(zip(points, sums)):
            color = (vertex_colors or {}).get(i, BLUE)
            self.items.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{RADIUS}" fill="{color}"/>')
            self.text(x, y, total, fill="#FFFFFF")

    def graph_name(self, x: float, y: float, letter: str, subscript: int) -> None:
        self.text(
            x,
            y,
            f'<tspan font-style="italic">{letter}</tspan><tspan dy="4" font-size="11">{subscript}</tspan>',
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


def cycle(n: int) -> list[Edge]:
    return [(i, (i + 1) % n) for i in range(n)]


def figure1() -> None:
    """Labelings of K_2, P_4, C_5, and K_4."""
    fig = Figure(210)
    y, name_y = 90, 192

    fig.graph([(30, y), (100, y)], [(0, 1)], [1], antimagic=False, vertex_colors={0: RED, 1: RED})
    fig.graph_name(65, name_y, "K", 2)

    fig.graph([(170 + 62 * i, y) for i in range(4)], [(0, 1), (1, 2), (2, 3)], [1, 3, 2])
    fig.graph_name(263, name_y, "P", 4)

    center = (480, y + 6)
    fig.graph(polygon(5, center, 68), cycle(5), [1, 2, 3, 4, 5], center=center)
    fig.graph_name(480, name_y, "C", 5)

    center = (692, y + 18)
    edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    fig.graph([center, *(polygon(3, center, 84)[i] for i in (0, 2, 1))], edges, [1, 2, 3, 4, 5, 6], center=center)
    fig.graph_name(692, name_y, "K", 4)

    fig.save("figure1.svg")


def figure2() -> None:
    """A labeling of the Petersen graph."""
    fig = Figure(410)
    center = (WIDTH / 2, 220)
    points = polygon(5, center, 198) + polygon(5, center, 108)
    edges = cycle(5) + [(i, i + 5) for i in range(5)] + [(i + 5, (i + 2) % 5 + 5) for i in range(5)]
    labels = [1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11, 12, 13, 14, 15]
    fig.graph(points, edges, labels, center=center, label_at={k: 0.23 for k in range(11, 16)})
    fig.save("figure2.svg")


def figure3() -> None:
    """Two labelings of C_6: in cyclic order, and with odd and even arcs."""
    fig = Figure(270)
    for x, name, labels, antimagic in [
        (230, "(a)", [1, 2, 3, 4, 5, 6], False),
        (570, "(b)", [1, 3, 5, 6, 4, 2], True),
    ]:
        center = (x, 118)
        fig.graph(
            polygon(6, center, 95),
            cycle(6),
            labels,
            antimagic=antimagic,
            center=center,
            vertex_colors={} if antimagic else {0: RED, 3: RED},
            edge_colors={2: PURPLE, 4: PURPLE, 6: PURPLE} if antimagic else {},
        )
        fig.text(x, 252, name)
    fig.save("figure3.svg")


def figure4() -> None:
    """A tree without vertices of degree 2, and the spider S_{3,3,3}."""
    fig = Figure(262)
    y, name_y = 120, 246

    offsets = [(-95, 0), (0, 0), (95, 0), (-158, -62), (-158, 62), (0, -82), (0, 82), (126, -80), (178, 0), (126, 80)]
    edges = [(0, 1), (1, 2), (0, 3), (0, 4), (1, 5), (1, 6), (2, 7), (2, 8), (2, 9)]
    fig.graph([(195 + dx, y + dy) for dx, dy in offsets], edges, [8, 9, 1, 2, 3, 4, 5, 6, 7])
    fig.text(195, name_y, "(a)")

    hub = (590.0, float(y))
    points = [hub]
    for angle in (212, 0, 148):
        dx, dy = math.cos(math.radians(angle)), math.sin(math.radians(angle))
        points += [(hub[0] + 60 * k * dx, hub[1] + 60 * k * dy) for k in (1, 2, 3)]
    edges = [(0, 1), (1, 2), (2, 3), (0, 4), (4, 5), (5, 6), (0, 7), (7, 8), (8, 9)]
    degree_two = {v: ORANGE for v in range(10) if sum(v in e for e in edges) == 2}
    fig.graph(points, edges, [1, 2, 4, 3, 5, 7, 6, 8, 9], vertex_colors=degree_two)
    fig.text(590, name_y, "(b)")

    fig.save("figure4.svg")


def figure5() -> None:
    """Small trees with their coefficients c(T), which check_coefficients.py explains."""
    fig = Figure(160)
    y = 62
    spokes = [(290 + 46 * math.cos(math.radians(a)), y + 8 + 46 * math.sin(math.radians(a))) for a in (-90, 30, 150)]
    for points, edges, value in [
        ([(50 + 42 * i, y) for i in range(4)], [(0, 1), (2, 3), (1, 2)], 0),
        ([(290, y + 8), *spokes], [(0, 1), (0, 2), (0, 3)], 0),
        ([(425, y), (425, y - 42), (467, y), (425, y + 42), (383, y)], [(0, 1), (0, 2), (0, 3), (0, 4)], 24),
        ([(536, y - 34), (536, y + 34), (562, y), (604, y), (646, y)], [(0, 2), (1, 2), (2, 3), (3, 4)], 8),
        ([(696 + 21 * i, y + (21 if i % 2 else -21)) for i in range(5)], [(0, 1), (1, 2), (2, 3), (3, 4)], 196),
    ]:
        for u, v in edges:
            (x1, y1), (x2, y2) = points[u], points[v]
            color = RED if len(points) == 4 and (u, v) == (1, 2) else GRAY
            fig.items.append(
                f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{color}" stroke-width="2"/>'
            )
        fig.items += [f'<circle cx="{a:.1f}" cy="{b:.1f}" r="7" fill="{BLUE}"/>' for a, b in points]
        xs = [a for a, _ in points]
        fig.text((min(xs) + max(xs)) / 2, 142, value)
    fig.save("figure5.svg")


if __name__ == "__main__":
    figure1()
    figure2()
    figure3()
    figure4()
    figure5()
