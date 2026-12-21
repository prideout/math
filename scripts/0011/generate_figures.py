#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate Figure 1 for Note 0011: the Fano plane sharpness example (r = 3)."""

from __future__ import annotations

import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0011"
WIDTH = 800
HEIGHT = 300

BLUE = "#316DCA"
ORANGE = "#D96B27"
GRAY = "#6E7781"


def main() -> None:
    cx, cy = 400.0, 168.0
    R = 128.0  # circumradius of equilateral triangle

    # 3 corners (top, bottom-right, bottom-left)
    corners = [
        (cx + R * math.cos(math.radians(-90 + 120 * k)),
         cy + R * math.sin(math.radians(-90 + 120 * k)))
        for k in range(3)
    ]
    # 3 midpoints of opposite sides: m_k is opposite corner k
    mids = [
        (0.5 * (corners[(k + 1) % 3][0] + corners[(k + 2) % 3][0]),
         0.5 * (corners[(k + 1) % 3][1] + corners[(k + 2) % 3][1]))
        for k in range(3)
    ]
    center = (cx, cy)
    inradius = R / 2.0  # distance from centroid to each midpoint

    pts = corners + mids + [center]
    labels = ["1", "2", "3", "4", "5", "6", "7"]

    items: list[str] = []

    # 3 triangle sides
    for k in range(3):
        x1, y1 = corners[k]
        x2, y2 = corners[(k + 1) % 3]
        items.append(
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{GRAY}" stroke-width="2.4"/>'
        )
    # 3 medians
    for k in range(3):
        x1, y1 = corners[k]
        x2, y2 = mids[k]
        items.append(
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{GRAY}" stroke-width="2.4"/>'
        )
    # Inscribed circle (7th line)
    items.append(
        f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{inradius:.1f}" '
        f'fill="none" stroke="{ORANGE}" stroke-width="2.6"/>'
    )

    # 7 points labeled 1..7
    for (x, y), lab in zip(pts, labels):
        items.append(
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="15" '
            f'fill="white" stroke="{BLUE}" stroke-width="2.6"/>'
        )
        items.append(
            f'<text x="{x:.1f}" y="{y + 5.5:.1f}" fill="{BLUE}" '
            f'font-size="15" font-weight="600">{lab}</text>'
        )

    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{HEIGHT}" '
        f'viewBox="0 0 {WIDTH} {HEIGHT}" text-anchor="middle" '
        f'font-family="Helvetica, Arial, sans-serif">\n'
        "<title>Fano plane with 7 distinct point-edge labels</title>\n"
        + "\n".join(items)
        + "\n</svg>\n"
    )
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    p = OUT_DIR / "figure1.svg"
    p.write_text(svg, encoding="utf-8")
    print(p)


if __name__ == "__main__":
    main()
