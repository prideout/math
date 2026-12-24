#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Write paper.pdf for Note 0015: one page per polygon, with only figures and captions.

This takes the place of the pdf-note skill for this note. The panels and their captions
come from figure2.svg to figure4.svg, so run generate_figures.py first if those change.
It needs `brew install librsvg`.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET
from datetime import datetime, timezone
from pathlib import Path

NOTE_DIR = Path(__file__).resolve().parents[2] / "notes" / "0015"

# The caption and figure of each page.
PAGES = [
    ("Regular pentagon", "figure2.svg"),
    ("Regular hexagon", "figure3.svg"),
    ("Regular octagon", "figure4.svg"),
]

# Pinned, so that the same figures always give the same file, byte for byte.
DATE = datetime(2026, 12, 24, 12, tzinfo=timezone.utc)

# US Letter. All lengths are in points.
PAGE_WIDTH, PAGE_HEIGHT = 612.0, 792.0
MARGIN = 36.0
COLUMNS = 2
GUTTER = 16.0  # The least space between the two columns.
LEGEND_HEIGHT = 22.0
LEGEND_SCALE = 0.75
STEP_CAPTION_HEIGHT = 23.0  # From the bottom of a panel to the top of the next one.
STEP_CAPTION_SIZE = 8.2
PAGE_CAPTION_HEIGHT = 20.0
PAGE_CAPTION_SIZE = 12.0

SVG = "http://www.w3.org/2000/svg"
ET.register_namespace("", SVG)


def caption(parent: ET.Element, x: float, y: float, size: float, content: str) -> None:
    attributes = {
        "x": f"{x:.2f}", "y": f"{y:.2f}", "font-size": f"{size}", "font-weight": "600",
        "text-anchor": "middle", "fill": "#24292F",
    }
    ET.SubElement(parent, f"{{{SVG}}}text", attributes).text = content


def group(parent: ET.Element, x: float, y: float, scale: float, children: list[ET.Element]) -> None:
    """Add elements, scaled and then moved by (x, y)."""
    transform = f"translate({x:.3f} {y:.3f}) scale({scale:.5f})"
    ET.SubElement(parent, f"{{{SVG}}}g", {"transform": transform}).extend(children)


def compose(name: str, figure: Path) -> ET.ElementTree:
    """Lay out the legend, panels, and captions of a figure on a page."""
    source = ET.parse(figure).getroot()
    legend: list[ET.Element] = []
    frames: list[ET.Element] = []
    drawings: list[ET.Element] = []
    steps: list[str] = []
    for element in source:
        tag = element.tag.removeprefix(f"{{{SVG}}}")
        if tag in ("title", "defs"):
            continue
        if tag == "rect":
            frames.append(element)
        elif tag == "g":
            drawings.append(element)
        elif not frames:
            legend.append(element)
        elif tag == "text":
            steps.append(element.text or "")
        else:
            sys.exit(f"{figure}: unexpected <{tag}> outside of the panels")
    numbers = [int(m[1]) if (m := re.match(r"(\d+)\. ", step)) else None for step in steps]
    if not steps or numbers != list(range(1, len(steps) + 1)) or not len(frames) == len(drawings) == len(steps):
        sys.exit(f"{figure}: expected one frame, drawing, and numbered caption for each step")

    # Make the panels as large as the page allows.
    width, height = (float(frames[0].get(key)) for key in ("width", "height"))
    rows = -(-len(steps) // COLUMNS)
    space = PAGE_HEIGHT - 2 * MARGIN - LEGEND_HEIGHT - PAGE_CAPTION_HEIGHT
    scale = min(
        (PAGE_WIDTH - 2 * MARGIN - (COLUMNS - 1) * GUTTER) / COLUMNS / width,
        (space / rows - STEP_CAPTION_HEIGHT) / height,
    )
    # Narrow columns leave some room, so set them further apart.
    gutter = min((PAGE_WIDTH - 2 * MARGIN - COLUMNS * width * scale) / (COLUMNS - 1), 2 * GUTTER)
    left = (PAGE_WIDTH - COLUMNS * width * scale - (COLUMNS - 1) * gutter) / 2

    page = ET.Element(f"{{{SVG}}}svg", {
        "width": f"{PAGE_WIDTH}pt", "height": f"{PAGE_HEIGHT}pt",
        "viewBox": f"0 0 {PAGE_WIDTH} {PAGE_HEIGHT}", "font-family": source.get("font-family"),
    })
    page.extend(source.findall(f"{{{SVG}}}defs"))
    center = float(source.get("width")) / 2
    group(page, PAGE_WIDTH / 2 - center * LEGEND_SCALE, MARGIN - 5, LEGEND_SCALE, legend)
    for i, (frame, drawing, step) in enumerate(zip(frames, drawings, steps)):
        row, column = divmod(i, COLUMNS)
        x = left + column * (width * scale + gutter)
        y = MARGIN + LEGEND_HEIGHT + row * (height * scale + STEP_CAPTION_HEIGHT)
        dx, dy = (float(frame.get(key)) * scale for key in ("x", "y"))
        group(page, x - dx, y - dy, scale, [frame, drawing])
        caption(page, x + width * scale / 2, y + height * scale + 11.5, STEP_CAPTION_SIZE, step)
    bottom = MARGIN + LEGEND_HEIGHT + rows * (height * scale + STEP_CAPTION_HEIGHT)
    caption(page, PAGE_WIDTH / 2, bottom + 14, PAGE_CAPTION_SIZE, name)
    return ET.ElementTree(page)


def main() -> None:
    output = NOTE_DIR / "paper.pdf"
    with tempfile.TemporaryDirectory() as folder:
        pages = []
        for name, figure in PAGES:
            pages.append(Path(folder) / figure)
            compose(name, NOTE_DIR / figure).write(pages[-1], encoding="utf-8")
        try:
            subprocess.run(
                ["rsvg-convert", "--format=pdf", "--output", output, *pages],
                check=True, env={**os.environ, "SOURCE_DATE_EPOCH": str(int(DATE.timestamp()))},
            )
        except FileNotFoundError:
            sys.exit("rsvg-convert is required: brew install librsvg")
    print(output)


if __name__ == "__main__":
    main()
