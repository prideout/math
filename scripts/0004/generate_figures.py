#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pillow"]
# ///
"""Draw the figures of Note 0004.

Each knot is an alternating diagram with a left-right symmetric projection,
given by a trigonometric series: x(t) is a sum of sines and y(t) is a sum of
cosines, with y pointing down as usual in SVG.

Figures 2 and 3 are rendered with Blender, which has to be in /Applications.
"""

import json
import math
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from PIL import Image, ImageDraw, ImageFont

import ribbon_disk
import slice_movie

NOTE = Path(__file__).resolve().parents[2] / "notes" / "0004"

GRAY = "#6E7781"
BLUE = "#316DCA"
RED = "#CF222E"
TEAL = "#1B9E8A"
GOLD = "#F2A93B"

BLENDER = "/Applications/Blender.app/Contents/MacOS/Blender"

WIDTH = 800
TUBE = 17  # diameter of the tube around a knot
GAP = 5  # space on either side of a strand that passes over another

# Coefficients of sin(kt) in x and of cos(kt) in y, for k = 1, 2, ...
TREFOIL = ([1, 2], [1, -2])
STEVEDORE = (
    [1.212, -0.156, 0.876, 0.352, -0.324, -0.215, 0.042, -0.002, 0.031, -0.007,
     0.028, 0.012],
    [0.27, 1.66, -0.485, -0.131, 0.051, -0.012, -0.167, -0.063, 0.022, 0.04,
     0.008, -0.001],
)


def mix(a: str, b: str, amount: float) -> str:
    """Blend two hex colors."""
    pairs = [(int(a[i : i + 2], 16), int(b[i : i + 2], 16)) for i in (1, 3, 5)]
    return "#" + "".join(f"{round(p + (q - p) * amount):02X}" for p, q in pairs)


class Knot:
    def __init__(self, series, center, size):
        """Scale the curve so that its larger dimension is `size`."""
        self.series, self.scale, self.offset = series, 1, (0, 0)
        points = [self.point(math.tau * i / 720) for i in range(720)]
        low, high = [[f(p[i] for p in points) for i in (0, 1)] for f in (min, max)]
        self.scale = (size - TUBE) / max(high[0] - low[0], high[1] - low[1])
        self.offset = [c - self.scale * (a + b) / 2 for c, a, b in zip(center, low, high)]

    def point(self, t):
        xs, ys = self.series
        x = sum(a * math.sin(k * t) for k, a in enumerate(xs, 1))
        y = sum(b * math.cos(k * t) for k, b in enumerate(ys, 1))
        return self.offset[0] + self.scale * x, self.offset[1] + self.scale * y

    def velocity(self, t):
        xs, ys = self.series
        x = sum(a * k * math.cos(k * t) for k, a in enumerate(xs, 1))
        y = sum(-b * k * math.sin(k * t) for k, b in enumerate(ys, 1))
        return self.scale * x, self.scale * y

    def crossings(self):
        """Pairs of parameters s < t in [0, tau) at which the curve meets itself."""
        n = 400
        ts = [math.tau * (i + 0.5) / n for i in range(n)]
        ps = [self.point(t) for t in ts]
        found = []
        for i in range(n):
            for j in range(i + 2, n - (i == 0)):
                s, t = ts[i], ts[j]
                if math.dist(ps[i], ps[j]) > 3 * math.tau / n * math.hypot(*self.velocity(s)):
                    continue
                for _ in range(20):  # Newton's method for point(s) = point(t)
                    (px, py), (qx, qy) = self.point(s), self.point(t)
                    (ax, ay), (bx, by) = self.velocity(s), self.velocity(t)
                    det = ay * bx - ax * by
                    if abs(det) < 1e-9:
                        break
                    s += ((px - qx) * by - (py - qy) * bx) / det
                    t += ((px - qx) * ay - (py - qy) * ax) / det
                s, t = sorted((s % math.tau, t % math.tau))
                if min(t - s, math.tau - t + s) < 0.05 or math.dist(self.point(s), self.point(t)) > 1e-6:
                    continue
                if all(math.dist((s, t), other) > 1e-4 for other in found):
                    found.append((s, t))
        return found

    def path(self, start, end):
        """Cubic Bezier segments that match the curve and its velocity."""
        n = max(2, math.ceil((end - start) / 0.1))
        h = (end - start) / n
        (x, y), (u, v) = self.point(start), self.velocity(start)
        d = [f"M{x:.1f} {y:.1f}C"]
        for i in range(1, n + 1):
            (x1, y1), (u1, v1) = self.point(start + i * h), self.velocity(start + i * h)
            d.append(
                f"{x + u * h / 3:.1f} {y + v * h / 3:.1f} "
                f"{x1 - u1 * h / 3:.1f} {y1 - v1 * h / 3:.1f} {x1:.1f} {y1:.1f}"
            )
            x, y, u, v = x1, y1, u1, v1
        return " ".join(d)

    def outside(self, t):
        """The complement of a band around the strand that passes over at t."""
        reach = 1.6 * TUBE / math.hypot(*self.velocity(t))
        sides = [], []
        for i in range(-8, 9):
            (x, y), (u, v) = self.point(t + reach * i / 8), self.velocity(t + reach * i / 8)
            r = (TUBE / 2 + GAP) / math.hypot(u, v)
            sides[0].append(f"{x - r * v:.1f} {y + r * u:.1f}")
            sides[1].append(f"{x + r * v:.1f} {y - r * u:.1f}")
        return f"M0 0H{WIDTH}V{WIDTH}H0ZM{' '.join(sides[0] + sides[1][::-1])}Z"

    def svg(self, name, color):
        """Draw the arcs between undercrossings, cut where others pass over them."""
        passes = sorted((t, other) for a, b in self.crossings() for t, other in ((a, b), (b, a)))
        under = passes[1::2]
        assert not {t for t, _ in under} & {other for _, other in under}, "not alternating"
        # A tube lit from the upper left: nested strokes that shrink toward the light.
        dark, light = mix(color, "#000000", 0.42), mix(color, "#FFFFFF", 0.62)
        steps = 18
        layers = []
        for i in range(steps):
            f = i / (steps - 1)
            tone = mix(dark, color, f / 0.5) if f < 0.5 else mix(color, light, (f - 0.5) / 0.5)
            shift = -0.27 * TUBE * f
            layers.append((TUBE * (1 - 0.86 * f), 0.6 * shift, 0.8 * shift, tone))
        # Clip paths, unlike masks, survive the conversion to PDF.
        defs, arcs = [], []
        for i, (start, over) in enumerate(under):
            end = under[(i + 1) % len(under)][0]
            end += math.tau * (end < start)
            defs.append(f'<clipPath id="{name}{i}"><path clip-rule="evenodd" d="{self.outside(over)}"/></clipPath>')
            defs.append(f'<path id="{name}{i}p" d="{self.path(start, end)}"/>')
            arcs.append(
                f'<g clip-path="url(#{name}{i})"><g clip-path="url(#{name}{(i + 1) % len(under)})">'
                + "".join(
                    f'<use href="#{name}{i}p" x="{x:.2f}" y="{y:.2f}" stroke="{tone}" stroke-width="{width:.2f}"/>'
                    for width, x, y, tone in layers
                )
                + "</g></g>"
            )
        return "\n".join(["<defs>", *defs, "</defs>", *arcs])


def slice_examples() -> str:
    """Figure 1: a knot that is not slice next to one that is."""
    height, size = 380, 310
    panels = [("a", TREFOIL, 210, RED), ("b", STEVEDORE, 590, BLUE)]
    parts = []
    for letter, series, x, color in panels:
        parts.append(Knot(series, (x, 10 + size / 2), size).svg(letter, color))
        parts.append(
            f'<text x="{x}" y="{height - 18}" fill="{GRAY}" font-size="16" '
            f'text-anchor="middle">({letter})</text>'
        )
    return "\n".join([
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{height}" '
        f'viewBox="0 0 {WIDTH} {height}" fill="none" font-family="Helvetica, Arial, sans-serif">',
        "<title>The trefoil and the stevedore knot</title>",
        *parts,
        "</svg>",
    ]) + "\n"


def blender(job: dict, folder: str) -> None:
    """Render the panels of a job; see blender_scene.py."""
    scene = Path(folder, "scene.json")
    scene.write_text(json.dumps(job, default=np.ndarray.tolist), encoding="utf-8")
    script = Path(__file__).with_name("blender_scene.py")
    command = [BLENDER, "--background", "--factory-startup", "--python-exit-code", "1"]
    done = subprocess.run([*command, "--python", script, "--", scene], capture_output=True, text=True)
    if done.returncode:
        raise SystemExit(done.stdout + done.stderr)


def slice_movie_panels():
    """The stevedore of Figure 1, drawn at the same size."""
    size = 310
    return slice_movie.panels(Knot(STEVEDORE, (0, 0), size), (size - TUBE) / 100)


def render_slice_movie(output: Path) -> None:
    """Figure 2: level sets of a slice disk for the stevedore knot."""
    pixels, footer, zoom = 600, 90, 3  # zoom is relative to the 800 units of the SVGs
    with tempfile.TemporaryDirectory() as folder:
        job = {"extent": 3.4, "samples": 256, "pixels": [pixels, pixels], "radius": slice_movie.RADIUS, "panels": []}
        for i, (curves, sheets) in enumerate(slice_movie_panels()):
            job["panels"].append({
                "tubes": list(zip(curves, (BLUE, TEAL))),
                "sheets": [(grid, GOLD) for grid in sheets],
                "output": f"{folder}/{i}.png",
            })
        blender(job, folder)
        strip = Image.new("RGBA", (4 * pixels, pixels + footer))
        for i, panel in enumerate(job["panels"]):
            strip.paste(Image.open(panel["output"]), (i * pixels, 0))
    draw = ImageDraw.Draw(strip)
    font = ImageFont.truetype("/System/Library/Fonts/Helvetica.ttc", 16 * zoom)
    for i, letter in enumerate("abcd"):
        draw.text(((i + 0.5) * pixels, pixels + footer / 2), f"({letter})", fill=GRAY, font=font, anchor="mm")
    strip.save(output, optimize=True)


def render_ribbon_disk(output: Path) -> None:
    """Figure 3: a translucent disk that passes through itself."""
    azimuth, elevation = math.radians(-50), math.radians(40)
    right = np.array([-math.sin(azimuth), math.cos(azimuth), 0])
    toward = np.array([*(math.cos(elevation) * np.array([math.cos(azimuth), math.sin(azimuth)])), math.sin(elevation)])
    view = np.stack([right, np.cross(toward, right), toward], axis=1)
    knot, sheets, arcs = ribbon_disk.surface()
    with tempfile.TemporaryDirectory() as folder:
        blender({
            "extent": 6, "samples": 512, "pixels": [2400, 1260], "radius": 0.07,
            "lights": (1100, 450, 0.6), "alpha": 0.7,
            "panels": [{
                "tubes": [(knot @ view, BLUE)],
                "sheets": [([row @ view for row in grid], GOLD) for grid in sheets],
                "arcs": [(arc @ view, RED) for arc in arcs],
                "output": f"{folder}/disk.png",
            }],
        }, folder)
        Image.open(f"{folder}/disk.png").save(output, optimize=True)


if __name__ == "__main__":
    path = NOTE / "figure1.svg"
    path.write_text(slice_examples(), encoding="utf-8")
    print(path)
    path = NOTE / "figure2.png"
    render_slice_movie(path)
    print(path)
    path = NOTE / "figure3.png"
    render_ribbon_disk(path)
    print(path)
