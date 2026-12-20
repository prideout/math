#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pillow", "scikit-image", "scipy"]
# ///
"""Render an animated WebP for Note 0004: a movie of curves in which loops split,
appear, merge and shrink away, next to the disk that it traces out.

The curves stay in a plane, so the disk can be drawn in space, with the radius
as height. This takes about ten minutes, so it is separate from
generate_figures.py.
"""

import math
import tempfile

import numpy as np
from PIL import Image, ImageDraw, ImageFont
from scipy.interpolate import CubicSpline
from skimage.measure import find_contours, marching_cubes

from generate_animation import ease
from generate_figures import BLUE, GOLD, GRAY, NOTE, blender
from slice_movie import length, resample

# Each loop surrounds blobs, given by (x, y, squared radius) at six times.
TIMES = [0, 0.2, 0.4, 0.6, 0.8, 1]
BLOBS = [CubicSpline(TIMES, np.array(blob)) for blob in (
    [(-0.66, 0.04, 0.36), (-1, 0.08, 0.27), (-1.2, 0.12, 0.24), (-1.24, 0.14, 0.17), (-1.24, 0.14, 0), (-1.24, 0.14, -0.3)],
    [(0.16, -0.04, 0.36), (0.2, -0.1, 0.27), (0.04, -0.16, 0.26), (0.06, -0.16, 0.25), (0.3, -0.1, 0.22), (0.46, -0.04, 0.01)],
    [(1.16, 0.18, -1), (1.16, 0.18, -0.46), (1.16, 0.18, -0.01), (1.1, 0.14, 0.21), (0.8, 0.05, 0.2), (0.6, 0, -0.04)],
)]
BLEND = 0.12  # how far apart blobs merge
END = 1.035  # a time at which all loops are gone
EVENTS = ["split", "appear", "merge", "shrink away", "shrink away"]
COUNTS = [1, 2, 3, 2, 1, 0]  # of loops, between the events

FRAME = (1.9, 0.95)  # half the size of the rectangle around the curves
DROP = 2.2  # height of the disk per unit of time
AZIMUTH, ELEVATION = math.radians(16), math.radians(28)  # of the camera, for the disk
RADIUS = 0.06
EXTENT = 4.35
PIXELS = (560, 448)
STEPS = 36  # frames between two events


def field(t, step):
    """A function that is positive inside the loops at time t, on a grid."""
    x, y = (np.arange(-f, f + step / 2, step) for f in FRAME)
    x, y = np.meshgrid(x, y, indexing="ij")
    return np.log(sum(np.exp((r - (x - a) ** 2 - (y - b) ** 2) / BLEND) for a, b, r in (blob(t) for blob in BLOBS)))


def loops(t):
    """The curves at time t, in the plane z = 0."""
    step = 0.02
    return [np.pad(c[:-1] * step - FRAME, ((0, 0), (0, 1))) for c in find_contours(field(t, step), 0)]


def events():
    """The times at which the number of loops changes."""
    times = np.linspace(0, END, 106)
    counts = [len(loops(t)) for t in times]
    found = []
    for s, t, before, after in zip(times, times[1:], counts, counts[1:]):
        if before != after:
            for _ in range(12):
                middle = (s + t) / 2
                s, t = (middle, t) if len(loops(middle)) == before else (s, middle)
            found.append(t)
    assert [counts[0]] + [len(loops(t)) for t in found] == COUNTS, "unexpected loops"
    return found


def surface(t, step=0.04):
    """The part of the disk that the curves trace out up to time t, as (points, faces)."""
    times = np.concatenate([[0], np.arange(step / 2, t - step / 8, step / 2), [t]])
    volume = np.stack([field(s, step) for s in times], axis=-1)
    points, faces, *_ = marching_cubes(volume, 0)
    heights = -DROP * np.interp(points[:, 2], np.arange(len(times)), times)
    return np.column_stack([points[:, :2] * step - FRAME, heights]), faces


def tubes(t):
    """The loops at time t, which become thinner as they shrink to a point."""
    result = []
    for loop in loops(t):
        size = length(loop) / math.tau
        if size > 0.015:
            result.append((resample(loop, 300), BLUE, True, min(RADIUS, 0.5 * size)))
    return result


def schedule(found):
    """Yield (time, label, milliseconds), slowing down at each event."""
    yield 0, "", 1000
    stops = [0, *found]
    for i, (a, b) in enumerate(zip(stops, stops[1:])):
        for u in np.linspace(0, 1, STEPS + 1)[1:]:
            label = EVENTS[i] if u > 0.75 else EVENTS[i - 1] if i and u < 0.45 else ""
            yield a + (b - a) * (0.35 * u + 0.65 * ease(u)), label, 50
    yield stops[-1], EVENTS[-1], 900
    yield stops[-1], "", 2200


def panels(t):
    """The curves at time t, and the disk so far with the same curves on its rim."""
    right = np.array([math.cos(AZIMUTH), math.sin(AZIMUTH), 0])
    toward = np.array([right[1] * math.cos(ELEVATION), -right[0] * math.cos(ELEVATION), math.sin(ELEVATION)])
    view = np.stack([right, np.cross(toward, right), toward], axis=1)
    middle = np.array([0, 0, -DROP * END / 2]) @ view
    border = np.array([(x * FRAME[0], y * FRAME[1], 0) for x, y in ((-1, -1), (1, -1), (1, 1), (-1, 1))])
    level = np.array([0, 0, -DROP * t])

    def place(points):
        return np.round((points @ view) - middle, 4)

    current = tubes(t)
    yield {"tubes": [(border, GRAY, True, 0.012), *current], "sheets": []}
    yield {
        "tubes": [(place(border + level), GRAY, True, 0.012)]
        + [(place(points + level), *rest) for points, *rest in current]
        + ([(place(points), *rest) for points, *rest in tubes(0)] if t else []),
        "sheets": [],
        "meshes": [(place(points), faces, GOLD) for points, faces in ([surface(t)] if t else [])],
    }


def render(movie, samples):
    """Render each (time, label) as an image of both panels."""
    font = ImageFont.truetype("/System/Library/Fonts/Helvetica.ttc", 26)
    with tempfile.TemporaryDirectory() as folder:
        times = sorted({t for t, _ in movie})
        jobs = [{**panel, "output": f"{folder}/{i}-{side}.png"}
                for i, t in enumerate(times) for side, panel in enumerate(panels(t))]
        blender({"extent": EXTENT, "samples": samples, "pixels": PIXELS, "radius": RADIUS,
                 "lights": (1000, 300, 0.5), "alpha": 0.6, "panels": jobs}, folder)
        for t, label in movie:
            image = Image.new("RGBA", (2 * PIXELS[0], PIXELS[1]))
            for side in (0, 1):
                image.paste(Image.open(f"{folder}/{times.index(t)}-{side}.png"), (side * PIXELS[0], 0))
            ImageDraw.Draw(image).text((PIXELS[0] / 2, 396), label, fill=GRAY, font=font, anchor="mm")
            yield image


if __name__ == "__main__":
    movie = list(schedule(events()))
    images = list(render([(t, label) for t, label, _ in movie], 256))
    path = NOTE / "critical-points.webp"
    images[0].save(path, save_all=True, append_images=images[1:], duration=[ms for *_, ms in movie],
                   loop=0, quality=80, alpha_quality=60, method=6)
    print(path)
