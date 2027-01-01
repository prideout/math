#!/usr/bin/env -S uv run --no-project
"""Generate SVG arc-diagram figures for note 0016 (The Graceful Sliding Conjecture)."""

from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0016"

# Palette matching existing notes in this repository
TEXT_DARK = "#24292F"
TEXT_MUTED = "#57606A"
EDGE_SLATE = "#6E7781"
EDGE_GHOST = "#B6C2CF"
BASELINE = "#D0D7DE"

BLUE_FILL = "#EAF2FB"
BLUE_STROKE = "#316DCA"

ORANGE_FILL = "#FDF0E6"
ORANGE_STROKE = "#D96B27"

GREEN_FILL = "#E6F6EC"
GREEN_STROKE = "#1A7F37"
RED_STROKE = "#CF222E"

NEUTRAL_FILL = "#F6F8FA"
NEUTRAL_STROKE = "#57606A"


def arc_svg(x1: float, x2: float, y: float, stroke: str, width: float = 2.0,
            dashed: str | None = None, opacity: float = 1.0,
            aspect: float = 1.0) -> str:
    rx = (x2 - x1) / 2.0
    ry = rx * aspect
    attrs = [
        f'd="M {x1:.1f},{y:.1f} A {rx:.1f},{ry:.1f} 0 0,1 {x2:.1f},{y:.1f}"',
        'fill="none"',
        f'stroke="{stroke}"',
        f'stroke-width="{width}"',
        'stroke-linecap="round"',
    ]
    if dashed:
        attrs.append(f'stroke-dasharray="{dashed}"')
    if opacity < 1.0:
        attrs.append(f'opacity="{opacity:.2f}"')
    return f'<path {" ".join(attrs)}/>'


def apex_label(x1: float, x2: float, y: float, text: str, color: str,
               pill_r: float = 8.5, font_size: float = 11.0) -> list[str]:
    cx = (x1 + x2) / 2.0
    cy = y - (x2 - x1) / 2.0
    return [
        f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{pill_r:.1f}" fill="#FFFFFF"/>',
        (f'<text x="{cx:.1f}" y="{cy:.1f}" dy=".35em" text-anchor="middle" '
         f'font-size="{font_size:.1f}" font-weight="700" fill="{color}">{text}</text>'),
    ]


def vertex_svg(x: float, y: float, label: str, fill: str, stroke: str,
               text_color: str, r: float = 12.0, font_size: float = 12.5) -> list[str]:
    return [
        (f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r:.1f}" fill="{fill}" '
         f'stroke="{stroke}" stroke-width="1.8"/>'),
        (f'<text x="{x:.1f}" y="{y:.1f}" dy=".35em" text-anchor="middle" '
         f'font-size="{font_size:.1f}" font-weight="700" fill="{text_color}">{label}</text>'),
    ]


def make_figure1() -> str:
    """Three arc diagrams on [0, 4]: star (graceful), path (graceful), non-graceful."""
    width, height = 780, 198
    y_base = 124.0
    dx = 46.0
    n = 4
    panels = [
        {
            "x0": 40.0,
            "edges": [(0, 4, EDGE_SLATE, None), (0, 3, EDGE_SLATE, None),
                      (0, 2, EDGE_SLATE, None), (0, 1, EDGE_SLATE, None)],
            "title": "(a) Star (graceful)",
            "sub": "lengths 1, 2, 3, 4",
        },
        {
            "x0": 298.0,
            "edges": [(0, 4, EDGE_SLATE, None), (1, 4, EDGE_SLATE, None),
                      (1, 3, EDGE_SLATE, None), (2, 3, EDGE_SLATE, None)],
            "title": "(b) Path (graceful)",
            "sub": "lengths 1, 2, 3, 4",
        },
        {
            "x0": 556.0,
            "edges": [(0, 4, EDGE_SLATE, None), (0, 2, RED_STROKE, "5,3"),
                      (1, 3, RED_STROKE, "5,3"), (3, 4, EDGE_SLATE, None)],
            "title": "(c) Not graceful",
            "sub": "lengths 1, 2, 2, 4",
        },
    ]

    lines = [
        (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">'),
        "<title>Arc diagrams of two graceful trees and one non-graceful tree on [0, 4]</title>",
    ]

    for p in panels:
        x0 = p["x0"]
        xs = [x0 + i * dx for i in range(n + 1)]
        cx = (xs[0] + xs[-1]) / 2.0

        # Subtle baseline
        lines.append(
            f'<line x1="{xs[0]:.1f}" y1="{y_base:.1f}" x2="{xs[-1]:.1f}" y2="{y_base:.1f}" '
            f'stroke="{BASELINE}" stroke-width="1.5"/>'
        )
        # Arcs (draw longest first)
        for u, v, color, dash in p["edges"]:
            sw = 2.3 if dash else 2.0
            lines.append(arc_svg(xs[u], xs[v], y_base, color, width=sw, dashed=dash))
        # Apex labels
        for u, v, color, _ in p["edges"]:
            lbl_color = RED_STROKE if color == RED_STROKE else TEXT_MUTED
            lines.extend(apex_label(xs[u], xs[v], y_base, str(v - u), lbl_color))
        # Vertices
        for i, x in enumerate(xs):
            lines.extend(vertex_svg(x, y_base, str(i), BLUE_FILL, BLUE_STROKE, BLUE_STROKE, r=12.0))
        # Captions
        lines.append(
            f'<text x="{cx:.1f}" y="164.0" text-anchor="middle" font-size="13" '
            f'font-weight="600" fill="{TEXT_DARK}">{p["title"]}</text>'
        )
        lines.append(
            f'<text x="{cx:.1f}" y="182.0" text-anchor="middle" font-size="11.5" '
            f'fill="{TEXT_MUTED}">{p["sub"]}</text>'
        )

    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def make_figure2() -> str:
    """Cut criterion on [0, 5]: removing {0,2}, legal slide to {1,3}, illegal slide to {3,5}."""
    width, height = 780, 232
    y_base = 160.0
    dx = 39.0
    n = 5
    comp_b = {1, 2}
    base_edges = [(0, 5), (0, 4), (0, 3), (1, 2)]

    lines = [
        (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">'),
        "<title>Cut criterion for sliding an edge of length 2 on [0, 5]</title>",
        # Arrow marker for slide motion
        "<defs>",
        ('  <marker id="arr-green" viewBox="0 0 10 10" refX="7" refY="5" '
         'markerWidth="6" markerHeight="6" orient="auto-start-reverse">'),
        f'    <path d="M 0 1.5 L 8 5 L 0 8.5 z" fill="{GREEN_STROKE}"/>',
        "  </marker>",
        "</defs>",
        # Top legend
        f'<circle cx="290" cy="18" r="6" fill="{BLUE_FILL}" stroke="{BLUE_STROKE}" stroke-width="1.8"/>',
        (f'<text x="302" y="22.5" font-size="12" font-weight="600" '
         f'fill="{BLUE_STROKE}">component A</text>'),
        f'<circle cx="418" cy="18" r="6" fill="{ORANGE_FILL}" stroke="{ORANGE_STROKE}" stroke-width="1.8"/>',
        (f'<text x="430" y="22.5" font-size="12" font-weight="600" '
         f'fill="{ORANGE_STROKE}">component B</text>'),
    ]

    panels = [
        ("a", 32.0, '(a) Cut of <tspan font-style="italic">T</tspan> − {0, 2}', "components A and B"),
        ("b", 292.5, "(b) Legal slide to {1, 3}", "bridges A and B"),
        ("c", 553.0, "(c) Illegal slide to {3, 5}", "cycle in A; B isolated"),
    ]

    for kind, x0, title, sub in panels:
        xs = [x0 + i * dx for i in range(n + 1)]
        cx = (xs[0] + xs[-1]) / 2.0

        lines.append(
            f'<line x1="{xs[0]:.1f}" y1="{y_base:.1f}" x2="{xs[-1]:.1f}" y2="{y_base:.1f}" '
            f'stroke="{BASELINE}" stroke-width="1.5"/>'
        )

        # Base edges
        for u, v in base_edges:
            if kind == "c" and (u, v) in {(0, 3), (0, 5)}:
                lines.append(arc_svg(xs[u], xs[v], y_base, RED_STROKE, width=2.0, opacity=0.45))
            else:
                lines.append(arc_svg(xs[u], xs[v], y_base, EDGE_SLATE, width=1.8))

        # Special length-2 arcs
        if kind == "a":
            lines.append(arc_svg(xs[0], xs[2], y_base, EDGE_SLATE, width=2.0, dashed="4,3"))
            lines.extend(apex_label(xs[0], xs[2], y_base, "2", TEXT_MUTED, pill_r=8.0, font_size=10.5))
        elif kind == "b":
            lines.append(arc_svg(xs[0], xs[2], y_base, EDGE_GHOST, width=1.6, dashed="4,3"))
            lines.append(arc_svg(xs[1], xs[3], y_base, GREEN_STROKE, width=2.6))
            # Motion arrow from apex of (0,2) to apex of (1,3)
            ax1 = (xs[0] + xs[2]) / 2.0
            ax2 = (xs[1] + xs[3]) / 2.0
            ay = y_base - dx - 10.5
            lines.append(
                f'<line x1="{ax1 + 4:.1f}" y1="{ay:.1f}" x2="{ax2 - 6:.1f}" y2="{ay:.1f}" '
                f'stroke="{GREEN_STROKE}" stroke-width="1.6" marker-end="url(#arr-green)"/>'
            )
            lines.extend(apex_label(xs[1], xs[3], y_base, "2", GREEN_STROKE, pill_r=7.5, font_size=10.5))
        elif kind == "c":
            lines.append(arc_svg(xs[0], xs[2], y_base, EDGE_GHOST, width=1.6, dashed="4,3"))
            lines.append(arc_svg(xs[3], xs[5], y_base, RED_STROKE, width=2.6, dashed="5,3"))
            lines.extend(apex_label(xs[3], xs[5], y_base, "2", RED_STROKE, pill_r=7.0, font_size=10.5))

        # Base edge labels (only on panel a to keep b & c uncluttered, or subtle on all)
        for u, v in base_edges:
            if kind == "a":
                lines.extend(apex_label(xs[u], xs[v], y_base, str(v - u), TEXT_MUTED, pill_r=7.5, font_size=10.0))

        # Vertices colored by component
        for i, x in enumerate(xs):
            if i in comp_b:
                lines.extend(vertex_svg(x, y_base, str(i), ORANGE_FILL, ORANGE_STROKE, ORANGE_STROKE, r=11.0, font_size=12.0))
            else:
                lines.extend(vertex_svg(x, y_base, str(i), BLUE_FILL, BLUE_STROKE, BLUE_STROKE, r=11.0, font_size=12.0))

        lines.append(
            f'<text x="{cx:.1f}" y="198.0" text-anchor="middle" font-size="13" '
            f'font-weight="600" fill="{TEXT_DARK}">{title}</text>'
        )
        lines.append(
            f'<text x="{cx:.1f}" y="216.0" text-anchor="middle" font-size="11.5" '
            f'fill="{TEXT_MUTED}">{sub}</text>'
        )

    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def make_figure3() -> str:
    """Complete slide graph S_3 on [0, 3]: four trees joined by three slides."""
    width, height = 780, 192
    y_base = 118.0
    dx = 38.0
    n = 3

    length_colors = {
        1: ORANGE_STROKE,
        2: BLUE_STROKE,
        3: EDGE_SLATE,
    }

    trees = [
        {"x0": 36.0,  "pos": (0, 0, 0), "shape": "star at 0"},
        {"x0": 234.0, "pos": (1, 0, 0), "shape": "path"},
        {"x0": 432.0, "pos": (1, 1, 0), "shape": "path"},
        {"x0": 630.0, "pos": (2, 1, 0), "shape": "star at 3"},
    ]
    transitions = [
        (1, ORANGE_STROKE),
        (2, BLUE_STROKE),
        (1, ORANGE_STROKE),
    ]

    lines = [
        (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">'),
        "<title>The complete slide graph S_3 on four vertices</title>",
        "<defs>",
        ('  <marker id="arr-orange" viewBox="0 0 10 10" refX="7" refY="5" '
         'markerWidth="5.5" markerHeight="5.5" orient="auto-start-reverse">'),
        f'    <path d="M 0 1.5 L 8 5 L 0 8.5 z" fill="{ORANGE_STROKE}"/>',
        "  </marker>",
        ('  <marker id="arr-blue" viewBox="0 0 10 10" refX="7" refY="5" '
         'markerWidth="5.5" markerHeight="5.5" orient="auto-start-reverse">'),
        f'    <path d="M 0 1.5 L 8 5 L 0 8.5 z" fill="{BLUE_STROKE}"/>',
        "  </marker>",
        "</defs>",
        # Top legend for edge lengths
        f'<line x1="252" y1="20" x2="274" y2="20" stroke="{ORANGE_STROKE}" stroke-width="2.6" stroke-linecap="round"/>',
        f'<text x="281" y="24" font-size="12" font-weight="600" fill="{ORANGE_STROKE}">length 1</text>',
        f'<line x1="354" y1="20" x2="376" y2="20" stroke="{BLUE_STROKE}" stroke-width="2.6" stroke-linecap="round"/>',
        f'<text x="383" y="24" font-size="12" font-weight="600" fill="{BLUE_STROKE}">length 2</text>',
        f'<line x1="456" y1="20" x2="478" y2="20" stroke="{EDGE_SLATE}" stroke-width="2.2" stroke-linecap="round"/>',
        f'<text x="485" y="24" font-size="12" font-weight="600" fill="{TEXT_MUTED}">length 3</text>',
    ]

    for idx, t in enumerate(trees):
        x0 = t["x0"]
        xs = [x0 + i * dx for i in range(n + 1)]
        cx = (xs[0] + xs[-1]) / 2.0
        p1, p2, p3 = t["pos"]

        lines.append(
            f'<line x1="{xs[0]:.1f}" y1="{y_base:.1f}" x2="{xs[-1]:.1f}" y2="{y_base:.1f}" '
            f'stroke="{BASELINE}" stroke-width="1.5"/>'
        )
        # Draw arcs longest to shortest
        edges = [(p3, p3 + 3, 3), (p2, p2 + 2, 2), (p1, p1 + 1, 1)]
        for u, v, d in edges:
            sw = 2.0 if d == 3 else 2.6
            lines.append(arc_svg(xs[u], xs[v], y_base, length_colors[d], width=sw))

        # Vertices
        for i, x in enumerate(xs):
            lines.extend(vertex_svg(x, y_base, str(i), NEUTRAL_FILL, NEUTRAL_STROKE, TEXT_DARK, r=11.0, font_size=12.0))

        # Position vector & shape
        vec_str = f"({p1}, {p2}, {p3})"
        lines.append(
            f'<text x="{cx:.1f}" y="152.0" text-anchor="middle" font-size="12.5" '
            f'font-weight="600" fill="{TEXT_DARK}">{vec_str}</text>'
        )
        lines.append(
            f'<text x="{cx:.1f}" y="170.0" text-anchor="middle" font-size="11.5" '
            f'fill="{TEXT_MUTED}">{t["shape"]}</text>'
        )

        # Double-headed slide arrow to next tree
        if idx < len(transitions):
            slide_d, color = transitions[idx]
            marker = "arr-orange" if slide_d == 1 else "arr-blue"
            ax_mid = (xs[-1] + trees[idx + 1]["x0"]) / 2.0
            ay = 96.0
            lines.append(
                f'<line x1="{ax_mid - 16:.1f}" y1="{ay:.1f}" x2="{ax_mid + 16:.1f}" y2="{ay:.1f}" '
                f'stroke="{color}" stroke-width="1.8" '
                f'marker-start="url(#{marker})" marker-end="url(#{marker})"/>'
            )
            lines.append(
                f'<text x="{ax_mid:.1f}" y="{ay - 10:.1f}" text-anchor="middle" '
                f'font-size="11.5" font-weight="600" fill="{color}">slide {slide_d}</text>'
            )

    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def make_branch() -> str:
    """Two cuts of the same branch in the counterexample on 53 vertices."""
    points = {
        0: (38, 104),
        49: (132, 104),
        51: (207, 40),
        5: (207, 168),
        2: (328, 40),
        46: (328, 168),
    }
    edges = [(0, 49), (49, 51), (49, 5), (5, 2), (5, 46)]
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="780" height="218" '
        'viewBox="0 0 780 218" font-family="Helvetica, Arial, sans-serif">',
        "<title>Two cuts of the branch at 49</title>",
        "<desc>Cutting 0 to 49 leaves 2 and 51 together. Cutting 49 to "
        "5 leaves 2 and 46 together. Neither dashed pair crosses.</desc>",
        f'<path d="M390 20V191" stroke="{BASELINE}"/>',
    ]
    panels = [
        (0, (0, 49), (51, 2), {49, 51, 5, 2, 46}),
        (390, (49, 5), (46, 2), {5, 2, 46}),
    ]
    for offset, cut, pair, inside in panels:
        lines.append(f'<g transform="translate({offset} 0)">')
        for u, v in [*edges, pair]:
            x, y = points[u]
            a, b = points[v]
            style = ""
            color = BLUE_STROKE if u in inside else EDGE_SLATE
            if (u, v) == pair:
                color = ORANGE_STROKE
                style = ' stroke-dasharray="6 5"'
            elif (u, v) == cut:
                color = EDGE_GHOST
                style = ' stroke-dasharray="2 5"'
            lines.append(
                f'<path d="M{x} {y}L{a} {b}" stroke="{color}" stroke-width="2.5" '
                f'stroke-linecap="round"{style}/>'
            )
            if (u, v) == cut:
                lines.append(
                    f'<g transform="translate({(x+a)/2} {(y+b)/2})">'
                    f'<path d="M-6 7L0 -7M0 7L6 -7" stroke="{RED_STROKE}" '
                    'stroke-width="2" stroke-linecap="round"/></g>'
                )
        for v, (x, y) in points.items():
            fill = BLUE_FILL if v in inside else NEUTRAL_FILL
            ink = BLUE_STROKE if v in inside else TEXT_MUTED
            lines.extend(vertex_svg(x, y, str(v), fill, ink, ink, r=17, font_size=14))
        d = abs(cut[0] - cut[1])
        lines.append(
            f'<text x="195" y="209" fill="{TEXT_DARK}" text-anchor="middle" '
            f'font-size="14" font-weight="600">Cut length {d}</text></g>'
        )
    return "\n".join([*lines, "</svg>", ""])


def make_figure4() -> str:
    """Diptych on [0, 13]: a tangled graceful tree with spokes {0,1},{0,2},{0,3} -> star at 0."""
    width, height = 780, 198
    y_base = 148.0
    dx = 23.5
    n = 13
    aspect = 0.64

    # Graceful tree on [0, 13] with consecutive spokes {0,1}, {0,2}, {0,3}
    # Forced top spokes: {0,10}, {0,11}, {0,12}, {0,13}
    # Middle edges (lengths 4..9): {2,6}, {7,12}, {3,9}, {1,8}, {5,13}, {4,13}
    left_edges = [
        (0, 13), (0, 12), (0, 11), (0, 10),
        (4, 13), (5, 13), (1, 8), (3, 9), (7, 12), (2, 6),
        (0, 3), (0, 2), (0, 1),
    ]
    right_edges = [(0, d) for d in range(n, 0, -1)]

    def edge_style(d: int) -> tuple[str, float, float]:
        if d <= 3:
            return ORANGE_STROKE, 2.4, 1.0
        if d <= 9:
            return BLUE_STROKE, 1.9, 0.92
        return BLUE_STROKE, 1.5, 0.42

    lines = [
        (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">'),
        "<title>Diptych showing a graceful tree with consecutive spokes transformed into the star at 0</title>",
        "<defs>",
        ('  <marker id="arr-slate" viewBox="0 0 10 10" refX="7" refY="5" '
         'markerWidth="6" markerHeight="6" orient="auto">'),
        f'    <path d="M 0 1.5 L 8 5 L 0 8.5 z" fill="{TEXT_MUTED}"/>',
        "  </marker>",
        "</defs>",
        # Top legend (centered on 780px)
        f'<line x1="210" y1="18" x2="232" y2="18" stroke="{ORANGE_STROKE}" stroke-width="2.5" stroke-linecap="round"/>',
        f'<text x="239" y="22" font-size="12" font-weight="600" fill="{ORANGE_STROKE}">spokes {{0, 1}}, {{0, 2}}, {{0, 3}}</text>',
        f'<line x1="414" y1="18" x2="436" y2="18" stroke="{BLUE_STROKE}" stroke-width="2.0" stroke-linecap="round"/>',
        f'<text x="443" y="22" font-size="12" font-weight="600" fill="{BLUE_STROKE}">remaining edges</text>',
    ]

    panels = [
        (26.0, left_edges, "(a) Starting tree with spokes {0, 1}, {0, 2}, {0, 3}"),
        (448.5, right_edges, "(b) Star at 0"),
    ]

    for x0, edges, caption in panels:
        xs = [x0 + i * dx for i in range(n + 1)]
        cx = (xs[0] + xs[-1]) / 2.0

        lines.append(
            f'<line x1="{xs[0]:.1f}" y1="{y_base:.1f}" x2="{xs[-1]:.1f}" y2="{y_base:.1f}" '
            f'stroke="{BASELINE}" stroke-width="1.4"/>'
        )
        for u, v in edges:
            color, sw, op = edge_style(v - u)
            lines.append(arc_svg(xs[u], xs[v], y_base, color, width=sw, opacity=op, aspect=aspect))

        for i, x in enumerate(xs):
            if i <= 3:
                lines.extend(vertex_svg(x, y_base, str(i), ORANGE_FILL, ORANGE_STROKE, ORANGE_STROKE, r=9.0, font_size=9.5))
            else:
                lines.extend(vertex_svg(x, y_base, str(i), NEUTRAL_FILL, NEUTRAL_STROKE, TEXT_DARK, r=9.0, font_size=9.5))

        lines.append(
            f'<text x="{cx:.1f}" y="180.0" text-anchor="middle" font-size="12.5" '
            f'font-weight="600" fill="{TEXT_DARK}">{caption}</text>'
        )

    # Center transition arrow
    lines.append(
        f'<line x1="354" y1="112" x2="422" y2="112" stroke="{TEXT_MUTED}" '
        f'stroke-width="2.0" marker-end="url(#arr-slate)"/>'
    )
    lines.append(
        f'<text x="390" y="101" text-anchor="middle" font-size="12" font-weight="600" '
        f'fill="{TEXT_MUTED}">13 slides</text>'
    )

    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def make_figure5() -> str:
    """Tree on [0, 10] with consecutive spokes {0,1}, {0,2}: arc diagram and rooted tree."""
    width, height = 780, 278
    y_base = 208.0
    dx = 43.0
    x0 = 26.0
    n = 10
    aspect = 0.72

    # Roots after deleting {0,1} and {0,2}
    tree_0 = {0, 3, 5, 8, 9, 10}
    tree_1 = {1, 4, 7}
    tree_2 = {2, 6}

    def v_style(i: int) -> tuple[str, str, str]:
        if i in tree_1:
            return ORANGE_FILL, ORANGE_STROKE, ORANGE_STROKE
        if i in tree_2:
            return GREEN_FILL, GREEN_STROKE, GREEN_STROKE
        return BLUE_FILL, BLUE_STROKE, BLUE_STROKE

    lines = [
        (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">'),
        "<title>Graceful tree on [0, 10] with consecutive spokes {0, 1} and {0, 2}</title>",
        # Top legend (centered on 780px)
        f'<line x1="176" y1="18" x2="198" y2="18" stroke="{TEXT_DARK}" stroke-width="2.8" stroke-linecap="round"/>',
        f'<text x="205" y="22" font-size="12" font-weight="600" fill="{TEXT_DARK}">consecutive spokes</text>',
        f'<circle cx="348" cy="18" r="5.5" fill="{BLUE_FILL}" stroke="{BLUE_STROKE}" stroke-width="1.8"/>',
        f'<text x="360" y="22" font-size="12" font-weight="600" fill="{BLUE_STROKE}">tree at 0</text>',
        f'<circle cx="444" cy="18" r="5.5" fill="{ORANGE_FILL}" stroke="{ORANGE_STROKE}" stroke-width="1.8"/>',
        f'<text x="456" y="22" font-size="12" font-weight="600" fill="{ORANGE_STROKE}">tree at 1</text>',
        f'<circle cx="540" cy="18" r="5.5" fill="{GREEN_FILL}" stroke="{GREEN_STROKE}" stroke-width="1.8"/>',
        f'<text x="552" y="22" font-size="12" font-weight="600" fill="{GREEN_STROKE}">tree at 2</text>',
    ]

    # Panel (a): Arc diagram on [0, 10]
    xs = [x0 + i * dx for i in range(n + 1)]
    cx_a = (xs[0] + xs[-1]) / 2.0
    lines.append(
        f'<line x1="{xs[0]:.1f}" y1="{y_base:.1f}" x2="{xs[-1]:.1f}" y2="{y_base:.1f}" '
        f'stroke="{BASELINE}" stroke-width="1.5"/>'
    )

    # Edges grouped cleanly, drawn longest to shortest
    arcs = [
        (0, 10, BLUE_STROKE, 1.7, 0.55),
        (0, 9,  BLUE_STROKE, 1.7, 0.55),
        (0, 8,  BLUE_STROKE, 1.7, 0.55),
        (3, 10, BLUE_STROKE, 2.2, 1.0),
        (1, 7,  ORANGE_STROKE, 2.3, 1.0),
        (5, 10, BLUE_STROKE, 2.2, 1.0),
        (2, 6,  GREEN_STROKE, 2.3, 1.0),
        (4, 7,  ORANGE_STROKE, 2.3, 1.0),
        (0, 2,  TEXT_DARK, 2.8, 1.0),
        (0, 1,  TEXT_DARK, 2.8, 1.0),
    ]
    for u, v, color, sw, op in arcs:
        lines.append(arc_svg(xs[u], xs[v], y_base, color, width=sw, opacity=op, aspect=aspect))

    for i, x in enumerate(xs):
        fill, stroke, tc = v_style(i)
        lines.extend(vertex_svg(x, y_base, str(i), fill, stroke, tc, r=11.0, font_size=11.5))

    lines.append(
        f'<text x="{cx_a:.1f}" y="246.0" text-anchor="middle" font-size="13" '
        f'font-weight="600" fill="{TEXT_DARK}">(a) Arc diagram on [0, 10]</text>'
    )
    lines.append(
        f'<text x="{cx_a:.1f}" y="264.0" text-anchor="middle" font-size="11.5" '
        f'fill="{TEXT_MUTED}">spokes {{0, 1}}, {{0, 2}} force {{0, 8}}, {{0, 9}}, {{0, 10}}</text>'
    )

    # Panel (b): Conventional rooted tree on the right
    pos = {
        0:  (636.0,  64.0),
        1:  (540.0, 122.0),
        7:  (540.0, 170.0),
        4:  (540.0, 214.0),
        2:  (594.0, 122.0),
        6:  (594.0, 170.0),
        8:  (644.0, 122.0),
        9:  (684.0, 122.0),
        10: (728.0, 122.0),
        5:  (704.0, 174.0),
        3:  (752.0, 174.0),
    }
    tree_edges = [
        (0, 1, TEXT_DARK, 2.8, 1.0, (-12, -4)),
        (0, 2, TEXT_DARK, 2.8, 1.0, (-11, 2)),
        (1, 7, ORANGE_STROKE, 2.2, 1.0, (-11, 0)),
        (7, 4, ORANGE_STROKE, 2.2, 1.0, (-11, 0)),
        (2, 6, GREEN_STROKE, 2.2, 1.0, (-11, 0)),
        (0, 8, BLUE_STROKE, 1.7, 0.65, (-9, 4)),
        (0, 9, BLUE_STROKE, 1.7, 0.65, (8, -2)),
        (0, 10, BLUE_STROKE, 1.7, 0.65, (14, -5)),
        (10, 5, BLUE_STROKE, 2.2, 1.0, (-11, -2)),
        (10, 3, BLUE_STROKE, 2.2, 1.0, (11, -2)),
    ]
    for u, v, color, sw, op, (lx_off, ly_off) in tree_edges:
        x1, y1 = pos[u]
        x2, y2 = pos[v]
        lines.append(
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{color}" stroke-width="{sw}" opacity="{op:.2f}"/>'
        )
        mx = (x1 + x2) / 2.0 + lx_off
        my = (y1 + y2) / 2.0 + ly_off
        lbl_col = TEXT_DARK if color == TEXT_DARK else color
        lines.append(
            f'<text x="{mx:.1f}" y="{my:.1f}" dy=".35em" text-anchor="middle" '
            f'font-size="10.5" font-weight="600" fill="{lbl_col}">{abs(v - u)}</text>'
        )

    for i, (vx, vy) in pos.items():
        fill, stroke, tc = v_style(i)
        lines.extend(vertex_svg(vx, vy, str(i), fill, stroke, tc, r=11.0, font_size=11.5))

    cx_b = 644.0
    lines.append(
        f'<text x="{cx_b:.1f}" y="246.0" text-anchor="middle" font-size="13" '
        f'font-weight="600" fill="{TEXT_DARK}">(b) Rooted at 0</text>'
    )
    lines.append(
        f'<text x="{cx_b:.1f}" y="264.0" text-anchor="middle" font-size="11.5" '
        f'fill="{TEXT_MUTED}">1 and 2 carry nontrivial branches</text>'
    )

    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def make_figure6() -> str:
    """Four snapshots on [0, 7] escaping a frozen-spoke trap by moving spokes 1, 2."""
    width, height = 780, 366
    dx = 38.0
    n = 7
    aspect = 0.68

    def edge_color(d: int) -> tuple[str, float, float]:
        if d in (1, 2):
            return ORANGE_STROKE, 2.5, 1.0
        if d in (3, 4):
            return BLUE_STROKE, 2.5, 1.0
        return EDGE_SLATE, 1.6, 0.55

    # Clockwise 2x2 layout: (1) TL -> (2) TR -> (3) BR -> (4) BL
    panels = [
        {
            "x0": 42.0, "y": 134.0,
            "pos": (0, 0, 1, 3, 0, 0, 0),
            "title": "(1) Start: (0, 0, 1, 3, 0, 0, 0)",
            "sub": "length 4 cannot slide while spokes 1, 2 stay fixed",
        },
        {
            "x0": 472.0, "y": 134.0,
            "pos": (1, 1, 1, 3, 0, 0, 0),
            "title": "(2) Spokes 1, 2 moved off 0",
            "sub": "{0, 1} → {1, 2}, then {0, 2} → {1, 3}",
        },
        {
            "x0": 472.0, "y": 308.0,
            "pos": (1, 1, 0, 0, 0, 0, 0),
            "title": "(3) Lengths 4, 3 placed at 0",
            "sub": "{3, 7} → {0, 4}, then {1, 4} → {0, 3}",
        },
        {
            "x0": 42.0, "y": 308.0,
            "pos": (0, 0, 0, 0, 0, 0, 0),
            "title": "(4) Star at 0: (0, 0, 0, 0, 0, 0, 0)",
            "sub": "{1, 3} → {0, 2}, then {1, 2} → {0, 1}",
        },
    ]

    lines = [
        (f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">'),
        "<title>Reaching the star at 0 on [0, 7] by temporarily moving spokes 1 and 2</title>",
        "<defs>",
        ('  <marker id="arr-orange" viewBox="0 0 10 10" refX="7" refY="5" '
         'markerWidth="6" markerHeight="6" orient="auto">'),
        f'    <path d="M 0 1.5 L 8 5 L 0 8.5 z" fill="{ORANGE_STROKE}"/>',
        "  </marker>",
        ('  <marker id="arr-blue" viewBox="0 0 10 10" refX="7" refY="5" '
         'markerWidth="6" markerHeight="6" orient="auto">'),
        f'    <path d="M 0 1.5 L 8 5 L 0 8.5 z" fill="{BLUE_STROKE}"/>',
        "  </marker>",
        "</defs>",
        # Top legend (centered on 780px)
        f'<line x1="176" y1="18" x2="198" y2="18" stroke="{ORANGE_STROKE}" stroke-width="2.6" stroke-linecap="round"/>',
        f'<text x="205" y="22" font-size="12" font-weight="600" fill="{ORANGE_STROKE}">lengths 1, 2 (initial spokes)</text>',
        f'<line x1="390" y1="18" x2="412" y2="18" stroke="{BLUE_STROKE}" stroke-width="2.6" stroke-linecap="round"/>',
        f'<text x="419" y="22" font-size="12" font-weight="600" fill="{BLUE_STROKE}">lengths 3, 4</text>',
        f'<line x1="514" y1="18" x2="536" y2="18" stroke="{EDGE_SLATE}" stroke-width="1.8" stroke-linecap="round" opacity="0.7"/>',
        f'<text x="543" y="22" font-size="12" font-weight="600" fill="{TEXT_MUTED}">lengths 5, 6, 7</text>',
    ]

    for p in panels:
        x0 = p["x0"]
        y = p["y"]
        xs = [x0 + i * dx for i in range(n + 1)]
        cx = (xs[0] + xs[-1]) / 2.0

        lines.append(
            f'<line x1="{xs[0]:.1f}" y1="{y:.1f}" x2="{xs[-1]:.1f}" y2="{y:.1f}" '
            f'stroke="{BASELINE}" stroke-width="1.5"/>'
        )
        # Draw longest to shortest
        for d in range(n, 0, -1):
            u = p["pos"][d - 1]
            v = u + d
            color, sw, op = edge_color(d)
            lines.append(arc_svg(xs[u], xs[v], y, color, width=sw, opacity=op, aspect=aspect))

        for i, x in enumerate(xs):
            lines.extend(vertex_svg(x, y, str(i), NEUTRAL_FILL, NEUTRAL_STROKE, TEXT_DARK, r=10.5, font_size=11.0))

        lines.append(
            f'<text x="{cx:.1f}" y="{y + 28:.1f}" text-anchor="middle" font-size="12.5" '
            f'font-weight="600" fill="{TEXT_DARK}">{p["title"]}</text>'
        )
        lines.append(
            f'<text x="{cx:.1f}" y="{y + 44:.1f}" text-anchor="middle" font-size="11" '
            f'fill="{TEXT_MUTED}">{p["sub"]}</text>'
        )

    # Arrows connecting (1) -> (2) -> (3) -> (4)
    # (1) -> (2): top horizontal arrow pointing right
    lines.append(
        f'<line x1="344" y1="104" x2="432" y2="104" stroke="{ORANGE_STROKE}" '
        f'stroke-width="2.0" marker-end="url(#arr-orange)"/>'
    )
    lines.append(
        f'<text x="390" y="94" text-anchor="middle" font-size="11.5" font-weight="600" '
        f'fill="{ORANGE_STROKE}">slide 1, then 2</text>'
    )

    # (2) -> (3): vertical arrow on the right pointing down
    lines.append(
        f'<line x1="605" y1="186" x2="605" y2="210" stroke="{BLUE_STROKE}" '
        f'stroke-width="2.0" marker-end="url(#arr-blue)"/>'
    )
    lines.append(
        f'<text x="615" y="202" text-anchor="start" font-size="11.5" font-weight="600" '
        f'fill="{BLUE_STROKE}">slide 4, then 3</text>'
    )

    # (3) -> (4): bottom horizontal arrow pointing left
    lines.append(
        f'<line x1="436" y1="278" x2="348" y2="278" stroke="{ORANGE_STROKE}" '
        f'stroke-width="2.0" marker-end="url(#arr-orange)"/>'
    )
    lines.append(
        f'<text x="390" y="268" text-anchor="middle" font-size="11.5" font-weight="600" '
        f'fill="{ORANGE_STROKE}">slide 2, then 1</text>'
    )

    lines.append("</svg>")
    return "\n".join(lines) + "\n"


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    (OUT_DIR / "figure1.svg").write_text(make_figure1(), encoding="utf-8")
    (OUT_DIR / "figure2.svg").write_text(make_figure2(), encoding="utf-8")
    (OUT_DIR / "figure3.svg").write_text(make_figure3(), encoding="utf-8")
    (OUT_DIR / "figure4.svg").write_text(make_figure4(), encoding="utf-8")
    (OUT_DIR / "figure5.svg").write_text(make_figure5(), encoding="utf-8")
    (OUT_DIR / "figure6.svg").write_text(make_figure6(), encoding="utf-8")
    (OUT_DIR / "branch.svg").write_text(make_branch(), encoding="utf-8")
    print(f"Wrote 7 figures to {OUT_DIR}")


if __name__ == "__main__":
    main()
