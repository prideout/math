#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the SVG figures for Note 0003 (A Proof of the List 1-2-3 Conjecture).

The sums in Figures 1, 2, 5, and 6 are computed from the chosen labels, the
matchings in Figures 3 and 4 are checked to have the largest deficiency of all
sets of edges, and the graphs in Figures 4 and 6 are checked to be claw-free.

The figures have no background, and their colors are legible on both the light
and the dark theme of GitHub.
"""

from __future__ import annotations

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
            self.text(*p, label, fill="#FFFFFF", italic=italic)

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
    """Small examples: K_2 fails for any label x, P_3 allows non-adjacent ties, K_3 fails with {1, 2}."""
    fig = Figure(180)
    y, name_y = 82.0, 164.0

    # K_2: any chosen label x gives both endpoints sum x.
    k2_pts = [(75.0, y), (175.0, y)]
    fig.line(k2_pts[0], k2_pts[1], RED)
    fig.text(125.0, y - 18, "x", fill=BLUE, bold=True, italic=True)
    for p in k2_pts:
        fig.vertex(p, "x", fill=RED, radius=RADIUS, italic=True)
    fig.italic(125.0, name_y, "K", 2)

    # P_3: choosing 1 on both edges gives valid sums 1, 2, 1.
    p3_pts = [(305.0, y), (395.0, y), (485.0, y)]
    p3_labels: dict[Edge, int] = {(0, 1): 1, (1, 2): 1}
    p3_sums = [sum(val for e, val in p3_labels.items() if v in e) for v in range(3)]
    assert [e for e in p3_labels if p3_sums[e[0]] == p3_sums[e[1]]] == []
    for (u, v), val in p3_labels.items():
        fig.line(p3_pts[u], p3_pts[v], GRAY)
        fig.text((p3_pts[u][0] + p3_pts[v][0]) / 2, y - 18, val, fill=BLUE, bold=True)
    for v, p in enumerate(p3_pts):
        fig.vertex(p, p3_sums[v], fill=BLUE, radius=RADIUS)
    fig.italic(395.0, name_y, "P", 3)

    # K_3: any choice from {1, 2} repeats a label and creates a conflict on the opposite edge.
    k3_pts = [(665.0, 26.0), (613.0, 116.0), (717.0, 116.0)]
    k3_edges: dict[Edge, tuple[int, Point]] = {
        (0, 1): (1, (-16.0, -8.0)),
        (0, 2): (1, (16.0, -8.0)),
        (1, 2): (2, (0.0, 17.0)),
    }
    k3_sums = [sum(val for e, (val, _) in k3_edges.items() if v in e) for v in range(3)]
    k3_conflicts = [e for e in k3_edges if k3_sums[e[0]] == k3_sums[e[1]]]
    assert k3_conflicts == [(1, 2)]
    for e, (val, (dx, dy)) in k3_edges.items():
        p, q = k3_pts[e[0]], k3_pts[e[1]]
        fig.line(p, q, RED if e in k3_conflicts else GRAY)
        fig.text((p[0] + q[0]) / 2 + dx, (p[1] + q[1]) / 2 + dy, val, fill=BLUE, bold=True)
    k3_red = {v for e in k3_conflicts for v in e}
    for v, p in enumerate(k3_pts):
        fig.vertex(p, k3_sums[v], fill=RED if v in k3_red else BLUE, radius=RADIUS)
    fig.italic(665.0, name_y, "K", 3)

    fig.save("figure1.svg")


def figure2() -> None:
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
    fig.save("figure2.svg")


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
    for i, (x, y) in enumerate(path):
        fig.italic(x, y + 22, "b", i + 1, fill=GRAY)
    fig.text(195, 154, "(a)")

    spine = [(420 + 80 * i, 110) for i in range(5)]
    teeth = [(x, 35) for x, _ in spine]
    pairs = {(i, i + 5) for i in range(5)}
    draw(spine + teeth, [(i, i + 1) for i in range(4)] + sorted(pairs), pairs)
    fig.text(580, 154, "(b)")

    fig.save("figure3.svg")


def vertex_neighbors(adj: dict[int, set[int]], chosen: set[int]) -> set[int]:
    """N(F): the vertices adjacent to at least one vertex in F."""
    return {u for v in chosen for u in adj[v]}


def is_claw_free(adj: dict[int, set[int]]) -> bool:
    """Return True if no vertex has three pairwise nonadjacent neighbors."""
    for v, nbrs in adj.items():
        for a, b, c in combinations(nbrs, 3):
            if b not in adj[a] and c not in adj[a] and c not in adj[b]:
                return False
    return True


def fmt_num(value: int) -> str:
    """Format an integer with a typographic minus sign."""
    return str(value).replace("-", "−")


def list_spans(values: list[int], chosen: int) -> str:
    """Render a vertex or edge list with the chosen value in bold blue."""
    spans = []
    for i, value in enumerate(values):
        style = f' fill="{BLUE}" font-weight="bold"' if value == chosen else ""
        gap = ' dx="8"' if i else ""
        spans.append(f"<tspan{gap}{style}>{fmt_num(value)}</tspan>")
    return "".join(spans)


def figure4() -> None:
    """A 5-edge tree G with matching M and its claw-free line graph."""
    # G has 3 spine vertices (0, 1, 2) and 3 pendant vertices (3, 4, 5).
    g_edges: list[Edge] = [
        (0, 3),  # e_1 (blue)
        (1, 4),  # e_2 (blue)
        (2, 5),  # e_3 (blue)
        (0, 1),  # e_4 (orange)
        (1, 2),  # e_5 (orange)
    ]
    matching = {(0, 3), (1, 4), (2, 5)}
    check_matching(g_edges, matching)
    around = neighbors(g_edges, matching)
    assert matching | around == set(g_edges)

    # Build the line graph H of G, indexed 0..4 for e_1..e_5.
    h_edges: list[Edge] = [
        (i, j)
        for i in range(len(g_edges))
        for j in range(i + 1, len(g_edges))
        if set(g_edges[i]) & set(g_edges[j])
    ]
    adj: dict[int, set[int]] = {i: set() for i in range(len(g_edges))}
    for u, v in h_edges:
        adj[u].add(v)
        adj[v].add(u)
    assert is_claw_free(adj)
    indep = {0, 1, 2}
    assert all(v not in adj[u] for u in indep for v in indep)
    n_indep = vertex_neighbors(adj, indep)
    assert n_indep == {3, 4}
    assert all(len(adj[v] & indep) <= 2 for v in adj)
    largest = max(
        size - len(vertex_neighbors(adj, set(subset)))
        for size in range(len(adj) + 1)
        for subset in combinations(adj, size)
    )
    assert len(indep) - len(n_indep) == largest > 0

    fig = Figure(185)

    # Panel (a): G
    g_pts: list[Point] = [
        (95.0, 118.0),
        (200.0, 118.0),
        (305.0, 118.0),
        (95.0, 42.0),
        (200.0, 42.0),
        (305.0, 42.0),
    ]
    for e in g_edges:
        fig.line(g_pts[e[0]], g_pts[e[1]], BLUE if e in matching else ORANGE, width=4)
    for p in g_pts:
        fig.vertex(p)
    fig.italic(75.0, 80.0, "e", 1, fill=BLUE)
    fig.italic(180.0, 80.0, "e", 2, fill=BLUE)
    fig.italic(325.0, 80.0, "e", 3, fill=BLUE)
    fig.italic(147.5, 138.0, "e", 4, fill=ORANGE)
    fig.italic(252.5, 138.0, "e", 5, fill=ORANGE)
    fig.text(200.0, 169.0, "(a)")

    # Panel (b): line graph of G
    h_pts: list[Point] = [
        (490.0, 45.0),
        (600.0, 45.0),
        (710.0, 45.0),
        (545.0, 120.0),
        (655.0, 120.0),
    ]
    for u, v in h_edges:
        fig.line(h_pts[u], h_pts[v], GRAY)
    for i, p in enumerate(h_pts):
        fill = BLUE if i in indep else ORANGE
        fig.items.append(f'<circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="16" fill="{fill}"/>')
        fig.italic(p[0], p[1] - 1.5, "e", i + 1, fill="#FFFFFF")
    fig.text(600.0, 169.0, "(b)")

    fig.save("figure4.svg")


def figure5() -> None:
    """Failure cases for Theorem 3 with unit weights: K_1, P_3 (list size 2), and K_{1,3}."""
    fig = Figure(196)
    name_y = 180.0

    # K_1: empty neighborhood sum is 0, so forbidding 0 always fails.
    k1_pt = (115.0, 92.0)
    fig.text(k1_pt[0], k1_pt[1] - 32, "x", fill=BLUE, bold=True, italic=True)
    fig.vertex(k1_pt, 0, fill=RED, radius=RADIUS)
    fig.text(k1_pt[0], k1_pt[1] + 32, "≠ 0", fill=RED, bold=True)
    fig.italic(115.0, name_y, "K", 1)

    # P_3: with center list {1, 2} and leaves forbidding 1 and 2, every choice fails.
    p3_list = [1, 2]
    p3_forbid = {0: 1, 2: 2}
    assert all(any(choice == f for f in p3_forbid.values()) for choice in p3_list)
    p3_choice = 1
    p3_pts = [(290.0, 92.0), (380.0, 92.0), (470.0, 92.0)]
    fig.line(p3_pts[0], p3_pts[1], GRAY)
    fig.line(p3_pts[1], p3_pts[2], GRAY)
    fig.vertex(p3_pts[1], fill=GRAY, radius=6)
    fig.text(p3_pts[1][0], p3_pts[1][1] - 24, list_spans(p3_list, p3_choice))
    for idx in (0, 2):
        conflict = p3_choice == p3_forbid[idx]
        fig.vertex(p3_pts[idx], p3_choice, fill=RED if conflict else BLUE, radius=RADIUS)
        fig.text(
            p3_pts[idx][0],
            p3_pts[idx][1] + 32,
            f"≠ {p3_forbid[idx]}",
            fill=RED if conflict else GRAY,
            bold=conflict,
        )
    fig.italic(380.0, name_y, "P", 3)

    # Claw K_{1,3}: with center list {1, 2, 3} and leaves forbidding 1, 2, 3, every choice fails.
    claw_list = [1, 2, 3]
    claw_forbid = [1, 2, 3]
    assert all(any(choice == f for f in claw_forbid) for choice in claw_list)
    claw_choice = 2
    center = (660.0, 48.0)
    leaves = [(590.0, 114.0), (660.0, 114.0), (730.0, 114.0)]
    for leaf in leaves:
        fig.line(center, leaf, GRAY)
    fig.vertex(center, fill=GRAY, radius=6)
    fig.text(center[0], center[1] - 24, list_spans(claw_list, claw_choice))
    for leaf, forbid in zip(leaves, claw_forbid):
        conflict = claw_choice == forbid
        fig.vertex(leaf, claw_choice, fill=RED if conflict else BLUE, radius=RADIUS)
        fig.text(
            leaf[0],
            leaf[1] + 32,
            f"≠ {forbid}",
            fill=RED if conflict else GRAY,
            bold=conflict,
        )
    fig.italic(660.0, name_y, "K", "1,3")

    fig.save("figure5.svg")


def figure6() -> None:
    """Two choices of vertex labels in the Theorem 3 game on a claw-free graph."""
    # Diamond graph K_4 - e (claw-free, no isolated vertices).
    weights: dict[Edge, tuple[int, Point]] = {
        (0, 1): (1, (-13, -12)),
        (0, 2): (2, (13, -12)),
        (1, 2): (-1, (0, -14)),
        (1, 3): (2, (-13, 13)),
        (2, 3): (1, (13, 13)),
    }
    adj: dict[int, set[int]] = {v: set() for v in range(4)}
    for u, v in weights:
        adj[u].add(v)
        adj[v].add(u)
    assert is_claw_free(adj)
    assert all(len(nbrs) > 0 for nbrs in adj.values())

    lists: dict[int, list[int]] = {
        0: [1, 2, 4],
        1: [0, 2, 3],
        2: [-1, 1, 2],
        3: [2, 3, 5],
    }
    forbidden: dict[int, int] = {0: 0, 1: 1, 2: 4, 3: 2}
    positions: list[Point] = [(0, -80), (-95, 0), (95, 0), (0, 80)]
    # Offset of the (list, forbidden) annotation block from each vertex.
    ann_offsets: list[tuple[float, float, float]] = [
        (0.0, -52.0, -33.0),     # top: above circle
        (-56.0, -10.0, 10.0),    # left: left of circle
        (56.0, -10.0, 10.0),     # right: right of circle
        (0.0, 34.0, 53.0),       # bottom: below circle
    ]

    smallest = {v: min(vals) for v, vals in lists.items()}
    valid = smallest | {0: 2}

    fig = Figure(328)
    cy = 150.0
    for name, cx, chosen, expected_conflicts in [("(a)", 200.0, smallest, [2]), ("(b)", 600.0, valid, [])]:
        pts = [(cx + dx, cy + dy) for dx, dy in positions]
        sums: dict[int, int] = {}
        for v in range(4):
            assert len(set(lists[v])) == 3 and chosen[v] in lists[v]
            total = 0
            for (a, b), (w, _) in weights.items():
                assert w != 0
                if a == v:
                    total += w * chosen[b]
                elif b == v:
                    total += w * chosen[a]
            sums[v] = total
        conflicts = [v for v in range(4) if sums[v] == forbidden[v]]
        assert conflicts == expected_conflicts

        for (u, v), (w, (dx, dy)) in weights.items():
            p, q = pts[u], pts[v]
            fig.line(p, q, GRAY)
            fig.text((p[0] + q[0]) / 2 + dx, (p[1] + q[1]) / 2 + dy, fmt_num(w), size=14)

        for v, p in enumerate(pts):
            conflict = v in conflicts
            fig.vertex(p, fmt_num(sums[v]), fill=RED if conflict else BLUE, radius=RADIUS)
            ox, list_dy, forb_dy = ann_offsets[v]
            fig.text(p[0] + ox, p[1] + list_dy, list_spans(lists[v], chosen[v]))
            fig.text(
                p[0] + ox,
                p[1] + forb_dy,
                f"≠ {fmt_num(forbidden[v])}",
                fill=RED if conflict else GRAY,
                bold=conflict,
            )

        fig.text(cx, 312.0, name)

    fig.save("figure6.svg")


if __name__ == "__main__":
    figure1()
    figure2()
    figure3()
    figure4()
    figure5()
    figure6()
