#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the figures for Note 0014 (Asymptotic Gracious Labelings).

Figure 1: Three labelings of the 3-comet illustrating gracious (and graceful),
          strictly bipartite range-relaxed, and edge-relaxed labelings.
Figure 2: Gracious labelings of two graphs with cycles, the 3 x 3 grid and the
          hexagon.
Figure 3: The three cevians of Lemma 2, and the densities of labels and lengths
          for a comet.
"""

from __future__ import annotations

from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0014"

BLUE = "#316DCA"
ORANGE = "#D96B27"
RED = "#CF222E"
GRAY = "#57606A"
LIGHT = "#D0D7DE"
BG_BLUE = "#EAF2FB"
BG_ORANGE = "#FDF0E6"


def text(
    x: float,
    y: float,
    s: str,
    color: str = GRAY,
    size: int = 13,
    weight: int = 400,
    anchor: str = "middle",
) -> str:
    return (
        f'<text x="{x:.1f}" y="{y:.1f}" fill="{color}" font-size="{size}" '
        f'font-weight="{weight}" text-anchor="{anchor}">{s}</text>'
    )


def save(name: str, title: str, width: int, height: int, items: list[str]) -> None:
    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">\n'
        f"<title>{title}</title>\n"
        + "\n".join(items)
        + "\n</svg>\n"
    )
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    (OUT_DIR / name).write_text(svg, encoding="utf-8")
    print(OUT_DIR / name)


def draw_comet_panel(
    cx: float,
    cy: float,
    center: int,
    legs: list[tuple[int, int]],
    caption: str,
    subcaption: str,
    dup_length: int | None = None,
) -> list[str]:
    """Draw a 3-comet with center in A (blue), middle vertices in B (orange),
    and leaves in A (blue), showing vertex labels and edge lengths."""
    out: list[str] = []
    # Positions for 3 legs: left, top, right-ish? Better: symmetric 3-ray layout
    # Center at bottom-middle, 3 legs fanning upward? Or standard 120-deg star!
    # Standard 3-ray layout: up (-90 deg), down-left (150 deg), down-right (30 deg)
    import math

    angles = [-90, 150, 30]
    r1, r2 = 50.0, 98.0
    pts_mid = [
        (cx + r1 * math.cos(math.radians(a)), cy + r1 * math.sin(math.radians(a)))
        for a in angles
    ]
    pts_leaf = [
        (cx + r2 * math.cos(math.radians(a)), cy + r2 * math.sin(math.radians(a)))
        for a in angles
    ]

    # Verify graciousness (every edge goes from A < B)
    lengths: list[int] = []
    for mid, leaf in legs:
        assert center < mid and leaf < mid, f"Not gracious: {center}, {mid}, {leaf}"
        lengths.extend([mid - center, mid - leaf])
    if dup_length is None:
        assert len(set(lengths)) == 6, f"Expected 6 distinct lengths, got {lengths}"

    # Draw edges first
    for idx, ((mx, my), (lx, ly), (mid, leaf)) in enumerate(
        zip(pts_mid, pts_leaf, legs)
    ):
        d1 = mid - center
        d2 = mid - leaf
        # Normal vector for offsetting edge length labels cleanly
        ang = math.radians(angles[idx])
        nx, ny = -math.sin(ang), math.cos(ang)
        if idx == 0:
            ox, oy = 14.0, 0.0
        elif idx == 1:
            ox, oy = -7.0, -12.0
        else:
            ox, oy = 7.0, -12.0

        for (x1, y1, x2, y2, d) in [
            (cx, cy, mx, my, d1),
            (mx, my, lx, ly, d2),
        ]:
            is_dup = dup_length is not None and d == dup_length
            stroke = RED if is_dup else GRAY
            dash = ' stroke-dasharray="4,3"' if is_dup else ""
            sw = 2.2 if is_dup else 1.7
            out.append(
                f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
                f'stroke="{stroke}" stroke-width="{sw}"{dash}/>'
            )
            tx = (x1 + x2) / 2 + ox
            ty = (y1 + y2) / 2 + oy + 4.0
            out.append(
                text(tx, ty, str(d), color=RED if is_dup else GRAY, size=11, weight=600)
            )

    # Draw vertices
    def node(x: float, y: float, val: int, side_b: bool) -> None:
        color = ORANGE if side_b else BLUE
        bg = BG_ORANGE if side_b else BG_BLUE
        out.append(
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="13.5" fill="{bg}" '
            f'stroke="{color}" stroke-width="2"/>'
        )
        out.append(text(x, y + 4.5, str(val), color=color, size=13, weight=700))

    node(cx, cy, center, side_b=False)
    for (mx, my), (lx, ly), (mid, leaf) in zip(pts_mid, pts_leaf, legs):
        node(mx, my, mid, side_b=True)
        node(lx, ly, leaf, side_b=False)

    out.append(text(cx, cy + 92, caption, color="#24292F", size=13, weight=600))
    out.append(text(cx, cy + 110, subcaption, color=GRAY, size=11.5, weight=400))
    return out


def figure1() -> None:
    """Three labelings of the 3-comet: gracious, bipartite range-relaxed, edge-relaxed."""
    items: list[str] = []
    # Legend at top
    items.append(f'<circle cx="290" cy="18" r="6" fill="{BG_BLUE}" stroke="{BLUE}" stroke-width="1.8"/>')
    items.append(text(302, 22.5, "part A (lower)", color=BLUE, size=12, weight=600, anchor="start"))
    items.append(f'<circle cx="420" cy="18" r="6" fill="{BG_ORANGE}" stroke="{ORANGE}" stroke-width="1.8"/>')
    items.append(text(432, 22.5, "part B (upper)", color=ORANGE, size=12, weight=600, anchor="start"))

    cy = 148.0
    # (a) Exact gracious (and graceful) on {0..6}: A={0,1,2,4}, B={3,5,6}
    items += draw_comet_panel(
        135.0,
        cy,
        center=0,
        legs=[(3, 1), (5, 4), (6, 2)],
        caption="(a) Gracious (and graceful)",
        subcaption="range 6, all 6 lengths",
    )
    # (b) Strictly bipartite range-relaxed on {0..7}: A={0,1,2,3}, B={4,5,7}
    items += draw_comet_panel(
        390.0,
        cy,
        center=0,
        legs=[(4, 3), (5, 2), (7, 1)],
        caption="(b) Bipartite range-relaxed",
        subcaption="range 7, all 6 lengths",
    )
    # (c) Edge-relaxed on {0..6}: A={0,1,2,3}, B={4,5,6}, length 5 repeats
    items += draw_comet_panel(
        645.0,
        cy,
        center=0,
        legs=[(4, 3), (5, 2), (6, 1)],
        caption="(c) Edge-relaxed",
        subcaption="range 6, 5 distinct lengths",
        dup_length=5,
    )
    save("figure1.svg", "Gracious, range-relaxed, and edge-relaxed labelings of the 3-comet", 780, 274, items)


def draw_graph(
    pos: dict[int, tuple[float, float]], edges: list[tuple[int, int]], upper: set[int]
) -> list[str]:
    """Draw a graph whose vertices are given by their labels."""
    lengths = []
    out: list[str] = []
    for a, b in edges:
        a, b = (b, a) if a in upper else (a, b)
        assert a not in upper and b in upper and a < b, f"Not gracious: {a}, {b}"
        lengths.append(b - a)
        (x1, y1), (x2, y2) = pos[a], pos[b]
        out.append(
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{GRAY}" stroke-width="1.7"/>'
        )
        # Place the length beside the middle of the edge.
        norm = ((x2 - x1) ** 2 + (y2 - y1) ** 2) ** 0.5
        nx, ny = (y2 - y1) / norm, (x1 - x2) / norm
        if ny > 0.01 or (abs(ny) <= 0.01 and nx < 0):
            nx, ny = -nx, -ny
        out.append(
            text(
                (x1 + x2) / 2 + 11 * nx,
                (y1 + y2) / 2 + 10 * ny + 4,
                str(b - a),
                size=11,
                weight=600,
            )
        )
    assert len(set(lengths)) == len(lengths), lengths
    for label, (x, y) in pos.items():
        color, bg = (ORANGE, BG_ORANGE) if label in upper else (BLUE, BG_BLUE)
        out.append(
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="13.5" fill="{bg}" '
            f'stroke="{color}" stroke-width="2"/>'
        )
        out.append(text(x, y + 4.5, str(label), color=color, size=13, weight=700))
    return out


def figure2() -> None:
    """Gracious labelings of a grid (range m) and of a hexagon (range m + 1)."""
    import math

    items: list[str] = []
    rows = [[0, 12, 9], [5, 1, 11], [4, 10, 3]]
    pos = {
        rows[i][j]: (75.0 + 72 * j, 34.0 + 72 * i) for i in range(3) for j in range(3)
    }
    edges = [(rows[i][j], rows[i][j + 1]) for i in range(3) for j in range(2)]
    edges += [(rows[i][j], rows[i + 1][j]) for i in range(2) for j in range(3)]
    items += draw_graph(pos, edges, {12, 5, 11, 10})
    items.append(text(147, 222, "(a) m = 12, range 12", color="#24292F", weight=600))

    ring = [0, 7, 3, 6, 1, 2]
    pos = {
        label: (
            400.0 + 76 * math.cos(math.radians(60 * k - 120)),
            106.0 + 76 * math.sin(math.radians(60 * k - 120)),
        )
        for k, label in enumerate(ring)
    }
    edges = [(ring[k], ring[(k + 1) % 6]) for k in range(6)]
    items += draw_graph(pos, edges, {7, 6, 2})
    items.append(text(400, 222, "(b) m = 6, range 7", color="#24292F", weight=600))
    save("figure2.svg", "Gracious labelings of a grid and of a hexagon", 540, 236, items)


def density_panel(
    x0: float,
    y0: float,
    caption: str,
    name_low: str,
    name_high: str,
    colors: tuple[str, str],
) -> list[str]:
    """Stacked densities of a comet: (1, 0) below 1/3 and (1/4, 3/4) above."""
    w, h = 165.0, 130.0
    c = 1 / 3
    first, second = colors
    out = [
        f'<rect x="{x0:.1f}" y="{y0 - h:.1f}" width="{c * w:.1f}" height="{h:.1f}" '
        f'fill="{first}" fill-opacity="0.18"/>',
        f'<rect x="{x0 + c * w:.1f}" y="{y0 - h / 4:.1f}" width="{(1 - c) * w:.1f}" '
        f'height="{h / 4:.1f}" fill="{first}" fill-opacity="0.18"/>',
        f'<rect x="{x0 + c * w:.1f}" y="{y0 - h:.1f}" width="{(1 - c) * w:.1f}" '
        f'height="{3 * h / 4:.1f}" fill="{second}" fill-opacity="0.18"/>',
        f'<line x1="{x0:.1f}" y1="{y0 - h:.1f}" x2="{x0 + w:.1f}" y2="{y0 - h:.1f}" '
        f'stroke="#24292F" stroke-width="2"/>',
        f'<line x1="{x0:.1f}" y1="{y0:.1f}" x2="{x0 + w + 8:.1f}" y2="{y0:.1f}" '
        f'stroke="#24292F" stroke-width="1.5"/>',
        f'<line x1="{x0:.1f}" y1="{y0:.1f}" x2="{x0:.1f}" y2="{y0 - h - 10:.1f}" '
        f'stroke="#24292F" stroke-width="1.5"/>',
        text(x0, y0 + 16, "0", size=11),
        text(x0 + c * w, y0 + 16, "c", size=12, weight=600),
        text(x0 + w, y0 + 16, "1", size=11),
        text(x0 - 10, y0 - h + 4, "1", size=11),
        text(x0 + c * w / 2, y0 - h / 2 + 4, name_low, color=first, size=12, weight=600),
        text(
            x0 + (1 + c) * w / 2,
            y0 - 5 * h / 8 + 4,
            name_high,
            color=second,
            size=12,
            weight=600,
        ),
        text(x0 + w / 2, y0 + 42, caption, color="#24292F", weight=600),
    ]
    return out


def figure3() -> None:
    """The cevians of the triangle 0 <= x <= y <= 1, and the comet's densities."""
    items: list[str] = []
    c = 1 / 3
    x0, y0, size = 40.0, 200.0, 165.0

    def at(x: float, y: float) -> tuple[float, float]:
        return x0 + size * x, y0 - size * y

    corners = [at(0, 0), at(0, 1), at(1, 1)]
    points = " ".join(f"{x:.1f},{y:.1f}" for x, y in corners)
    items.append(
        f'<polygon points="{points}" fill="#F6F8FA" stroke="{GRAY}" stroke-width="1.4"/>'
    )
    cevians = [
        ("I", (1, 1), (0, c), BLUE, 0.40, (2, 16)),
        ("II", (0, 0), (c, 1), RED, 0.86, (12, 4)),
        ("III", (0, 1), (c, c), ORANGE, 0.86, (17, 5)),
    ]
    for name, vertex, foot, color, t, (dx, dy) in cevians:
        (x1, y1), (x2, y2) = at(*vertex), at(*foot)
        items.append(
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{color}" stroke-width="2.4"/>'
        )
        items.append(f'<circle cx="{x2:.1f}" cy="{y2:.1f}" r="3.6" fill="{color}"/>')
        xt, yt = x1 + t * (x2 - x1) + dx, y1 + t * (y2 - y1) + dy
        items.append(text(xt, yt, name, color=color, size=12, weight=700))
    items.append(text(x0 - 6, y0 + 15, "(0, 0)", size=11))
    items.append(text(x0 - 4, y0 - size - 8, "(0, 1)", size=11))
    items.append(text(x0 + size, y0 - size - 8, "(1, 1)", size=11))
    items.append(text(x0 + size * c + 2, y0 - size - 8, "(c, 1)", size=11))
    items.append(text(x0 - 19, y0 - size * c + 4, "(0, c)", size=11))
    items.append(text(x0 + size * c + 23, y0 - size * c + 11, "(c, c)", size=11))
    items.append(text(x0 + size / 2, y0 + 42, "(a) Cevians", color="#24292F", weight=600))

    items += density_panel(270.0, y0, "(b) Labels", "A", "B", (BLUE, ORANGE))
    items += density_panel(
        500.0, y0, "(c) Lengths", "leaf", "hub edges", ("#6E40C9", "#1A7F37")
    )
    save("figure3.svg", "Three cevians, and the densities for a comet", 700, 256, items)


if __name__ == "__main__":
    figure1()
    figure2()
    figure3()
