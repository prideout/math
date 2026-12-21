#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate Figure 1 for Note 0012: degree-2 twin-free hypergraph vs. simple 3-regular dual."""

from __future__ import annotations

import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0012"
WIDTH = 800
HEIGHT = 270

BLUE = "#316DCA"
ORANGE = "#D96B27"
GRAY = "#6E7781"


def main() -> None:
    items: list[str] = []

    # Panel (a): 3-uniform twin-free hypergraph on 6 vertices (4 edges, every vertex deg 2).
    # Place 4 hyperedge centers at K_4 positions, and 6 vertices at midpoints of the 6 pairs.
    # Actually draw the 4 edges cleanly as 3 outer lobes + 1 inner triangle!
    cx1, cy1 = 215.0, 126.0
    R = 82.0
    tri = [
        (cx1 + R * math.cos(math.radians(-90 + 120 * k)),
         cy1 + R * math.sin(math.radians(-90 + 120 * k)))
        for k in range(3)
    ]
    # 3 inner vertices on a smaller triangle, 3 outer vertices on sides
    r_in = 34.0
    inner = [
        (cx1 + r_in * math.cos(math.radians(-90 + 120 * k)),
         cy1 + r_in * math.sin(math.radians(-90 + 120 * k)))
        for k in range(3)
    ]
    outer = [
        (0.5 * (tri[k][0] + tri[(k + 1) % 3][0]),
         0.5 * (tri[k][1] + tri[(k + 1) % 3][1]))
        for k in range(3)
    ]
    # Push outer slightly outward
    outer = [
        (cx1 + 1.45 * (x - cx1), cy1 + 1.45 * (y - cy1))
        for x, y in outer
    ]
    # 4 hyperedges (each of size 3):
    # e0 (center, label 1, BLUE): inner[0], inner[1], inner[2]
    # e1 (top-right, label 2, ORANGE): inner[0], outer[0], outer[2]
    # e2 (bottom-right, label 2, ORANGE): inner[1], outer[0], outer[1]
    # e3 (bottom-left, label 1, BLUE): inner[2], outer[1], outer[2]
    # Check incidences:
    # inner[0]: e0, e1 (sum 3)
    # inner[1]: e0, e2 (sum 3)
    # inner[2]: e0, e3 (sum 2)
    # outer[0]: e1, e2 (sum 4)
    # outer[1]: e2, e3 (sum 3)
    # outer[2]: e1, e3 (sum 3)
    # Check each edge non-monochromatic:
    # e0: {3, 3, 2}; e1: {3, 4, 3}; e2: {3, 4, 3}; e3: {2, 3, 3} -> ALL NON-MONOCHROMATIC!
    def hull(pts: list[tuple[float, float]], pad: float) -> str:
        mx = sum(p[0] for p in pts) / len(pts)
        my = sum(p[1] for p in pts) / len(pts)
        ordered = sorted(pts, key=lambda p: math.atan2(p[1] - my, p[0] - mx))
        n = len(ordered)
        normals = []
        for i in range(n):
            x1, y1 = ordered[i]
            x2, y2 = ordered[(i + 1) % n]
            dx, dy = x2 - x1, y2 - y1
            d = math.hypot(dx, dy) or 1.0
            nx, ny = dy / d, -dx / d
            if nx * (0.5 * (x1 + x2) - mx) + ny * (0.5 * (y1 + y2) - my) < 0:
                nx, ny = -nx, -ny
            normals.append((nx, ny))
        parts: list[str] = []
        for i in range(n):
            x1, y1 = ordered[i]
            x2, y2 = ordered[(i + 1) % n]
            nx, ny = normals[i]
            px, py = normals[(i - 1) % n]
            sx, sy = x1 + pad * px, y1 + pad * py
            ex, ey = x1 + pad * nx, y1 + pad * ny
            if i == 0:
                parts.append(f"M {sx:.1f} {sy:.1f}")
            parts.append(f"A {pad:.1f} {pad:.1f} 0 0 1 {ex:.1f} {ey:.1f}")
            parts.append(f"L {x2 + pad * nx:.1f} {y2 + pad * ny:.1f}")
        parts.append("Z")
        return " ".join(parts)

    edges = [
        ([inner[0], inner[1], inner[2]], BLUE, "1", (cx1, cy1 + 5)),
        ([inner[0], outer[0], outer[2]], ORANGE, "2", (cx1, cy1 - 66)),
        ([inner[1], outer[0], outer[1]], ORANGE, "2", (cx1 + 72, cy1 + 48)),
        ([inner[2], outer[1], outer[2]], BLUE, "1", (cx1 - 72, cy1 + 48)),
    ]
    for pts, col, lab, (lx, ly) in edges:
        items.append(
            f'<path d="{hull(pts, 16.5)}" fill="{col}" fill-opacity="0.11" '
            f'stroke="{col}" stroke-width="2.1"/>'
        )
        items.append(
            f'<text x="{lx:.1f}" y="{ly:.1f}" fill="{col}" font-size="14" '
            f'font-weight="600">{lab}</text>'
        )

    v_info = [
        (inner[0], "3"), (inner[1], "3"), (inner[2], "2"),
        (outer[0], "4"), (outer[1], "3"), (outer[2], "3"),
    ]
    for (x, y), s in v_info:
        items.append(
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="10.5" fill="white" '
            f'stroke="{GRAY}" stroke-width="2"/>'
        )
        items.append(
            f'<text x="{x:.1f}" y="{y + 4.2:.1f}" fill="{GRAY}" '
            f'font-size="12" font-weight="600">{s}</text>'
        )

    items.append(
        f'<text x="{cx1:.1f}" y="250" fill="{GRAY}" font-size="15">'
        f'(a) Twin-free 3-uniform hypergraph</text>'
    )

    # Middle duality arrow
    items.append(f'<line x1="362" y1="126" x2="438" y2="126" stroke="{GRAY}" stroke-width="2.2"/>')
    items.append(f'<path d="M 444 126 L 434 121 L 434 131 Z" fill="{GRAY}"/>')
    items.append(f'<path d="M 356 126 L 366 121 L 366 131 Z" fill="{GRAY}"/>')
    items.append(f'<text x="400" y="114" fill="{GRAY}" font-size="13">dual</text>')

    # Panel (b): K_4 with vertex colors 1 (BLUE) and 2 (ORANGE)
    cx2, cy2 = 585.0, 126.0
    k4 = [
        (cx2, cy2 + 8),
        (cx2, cy2 - 78),
        (cx2 + 76, cy2 + 54),
        (cx2 - 76, cy2 + 54),
    ]
    k4_cols = [(BLUE, "1"), (ORANGE, "2"), (ORANGE, "2"), (BLUE, "1")]
    for i in range(4):
        for j in range(i + 1, 4):
            items.append(
                f'<line x1="{k4[i][0]:.1f}" y1="{k4[i][1]:.1f}" '
                f'x2="{k4[j][0]:.1f}" y2="{k4[j][1]:.1f}" '
                f'stroke="{GRAY}" stroke-width="2.4"/>'
            )
    for (x, y), (col, lab) in zip(k4, k4_cols):
        items.append(
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="14" fill="white" '
            f'stroke="{col}" stroke-width="2.8"/>'
        )
        items.append(
            f'<text x="{x:.1f}" y="{y + 5:.1f}" fill="{col}" '
            f'font-size="15" font-weight="600">{lab}</text>'
        )

    items.append(
        f'<text x="{cx2:.1f}" y="250" fill="{GRAY}" font-size="15">'
        f'(b) Dual 3-regular graph K<tspan dy="3" font-size="11">4</tspan></text>'
    )

    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{HEIGHT}" '
        f'viewBox="0 0 {WIDTH} {HEIGHT}" text-anchor="middle" '
        f'font-family="Helvetica, Arial, sans-serif">\n'
        "<title>Degree-2 twin-free hypergraph and its 3-regular dual</title>\n"
        + "\n".join(items)
        + "\n</svg>\n"
    )
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    p = OUT_DIR / "figure1.svg"
    p.write_text(svg, encoding="utf-8")
    print(p)


if __name__ == "__main__":
    main()
