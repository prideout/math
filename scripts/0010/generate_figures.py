#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate Figure 1 for Note 0010: the 3-uniform twin 6-cycle."""

from __future__ import annotations

import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0010"
WIDTH = 800
HEIGHT = 330

BLUE = "#316DCA"
ORANGE = "#D96B27"
GRAY = "#6E7781"


def convex_capsule(pts: list[tuple[float, float]], pad: float) -> str:
    """Smooth convex offset hull around a list of points using circular-arc corners."""
    cx = sum(x for x, _ in pts) / len(pts)
    cy = sum(y for _, y in pts) / len(pts)
    # Order CCW in SVG coordinates (+y down -> clockwise visually, CCW in standard angle)
    ordered = sorted(pts, key=lambda p: math.atan2(p[1] - cy, p[0] - cx))
    n = len(ordered)
    # Compute outward unit normal for each edge (ordered[i] -> ordered[(i+1)%n])
    normals = []
    for i in range(n):
        x1, y1 = ordered[i]
        x2, y2 = ordered[(i + 1) % n]
        dx, dy = x2 - x1, y2 - y1
        d = math.hypot(dx, dy) or 1.0
        # Test which normal points away from centroid
        nx, ny = dy / d, -dx / d
        if nx * (0.5 * (x1 + x2) - cx) + ny * (0.5 * (y1 + y2) - cy) < 0:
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


def main() -> None:
    cx, cy = 400.0, 165.0
    R = 104.0

    # 6 positions around a hexagon:
    # Even indices (0, 2, 4): single vertex.
    # Odd indices (1, 3, 5): twin pair (radially separated slightly).
    nodes: list[list[tuple[float, float]]] = []
    for k in range(6):
        ang = math.radians(-90 + 60 * k)
        ux, uy = math.cos(ang), math.sin(ang)
        if k % 2 == 0:
            nodes.append([(cx + R * ux, cy + R * uy)])
        else:
            r_in, r_out = R - 14.0, R + 14.0
            nodes.append([
                (cx + r_in * ux, cy + r_in * uy),
                (cx + r_out * ux, cy + r_out * uy),
            ])

    # 6 hyperedges e_0..e_5: e_k connects position k and (k+1)%6 (total 3 vertices each).
    edge_labels = [1, 1, 2, 2, 3, 3]
    # Verify weak weighting!
    sums = []
    for k in range(6):
        s = edge_labels[(k - 1) % 6] + edge_labels[k]
        sums.append(s)
    for k in range(6):
        assert sums[k] != sums[(k + 1) % 6], (k, sums)

    items: list[str] = []

    # Draw 6 hyperedges as clean translucent loops.
    for k in range(6):
        pts = nodes[k] + nodes[(k + 1) % 6]
        col = BLUE if k % 2 == 0 else ORANGE
        path_d = convex_capsule(pts, pad=18.0)
        items.append(
            f'<path d="{path_d}" fill="{col}" fill-opacity="0.10" '
            f'stroke="{col}" stroke-width="2.2" stroke-opacity="0.85"/>'
        )
        # Label outside the midpoint of the hyperedge.
        ang = math.radians(-90 + 60 * k + 30)
        lx = cx + (R + 40.0) * math.cos(ang)
        ly = cy + (R + 40.0) * math.sin(ang) + 5.0
        items.append(
            f'<text x="{lx:.1f}" y="{ly:.1f}" fill="{col}" font-size="16" '
            f'font-weight="600">{edge_labels[k]}</text>'
        )

    # Draw vertices with their sums.
    for k in range(6):
        s = sums[k]
        is_twin = (k % 2 == 1)
        for x, y in nodes[k]:
            items.append(
                f'<circle cx="{x:.1f}" cy="{y:.1f}" r="11" '
                f'fill="white" stroke="{GRAY}" stroke-width="2"/>'
            )
            items.append(
                f'<text x="{x:.1f}" y="{y + 4.5:.1f}" fill="{GRAY}" '
                f'font-size="13" font-weight="600">{s}</text>'
            )
        if is_twin:
            ang = math.radians(-90 + 60 * k)
            tx = cx + (R + 42.0) * math.cos(ang)
            ty = cy + (R + 42.0) * math.sin(ang) + 4.0
            if k == 1:
                items.append(
                    f'<text x="{tx + 24:.1f}" y="{ty:.1f}" fill="{GRAY}" '
                    f'font-size="13">twins</text>'
                )

    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{HEIGHT}" '
        f'viewBox="0 0 {WIDTH} {HEIGHT}" text-anchor="middle" '
        f'font-family="Helvetica, Arial, sans-serif">\n'
        "<title>3-uniform twin 6-cycle with a valid weak weighting from 1, 2, 3</title>\n"
        + "\n".join(items)
        + "\n</svg>\n"
    )
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    p = OUT_DIR / "figure1.svg"
    p.write_text(svg, encoding="utf-8")
    print(p)


if __name__ == "__main__":
    main()
