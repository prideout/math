#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy", "pillow"]
# ///
"""Render the movie of Figure 2 in Note 0004 as an animated WebP.

This takes more than ten minutes, so it is separate from generate_figures.py.
"""

import math
import tempfile

import numpy as np
from PIL import Image

import slice_movie
from generate_figures import BLUE, GOLD, NOTE, STEVEDORE, TEAL, TUBE, Knot, blender, mix

SIZE = (310 - TUBE) / 100
GAP = 0.3  # least distance between the curves in the picture once they are apart
ROUNDING = 0.09  # width of the filter that rounds the corners left by the cut
STRETCH = np.array([1, 1, 2])  # heights, which the camera does not see, so that tubes do not touch
PLACES = [((-0.8, -0.5), 0.58), ((0.64, 0.28), 0.8)]  # circles, as in slice_movie.panels
PIXELS = 560


def ease(u):
    return u * u * (3 - 2 * u)


def rounded(curve):
    modes = np.fft.rfft(curve, axis=0)
    k = np.arange(len(modes)) * math.tau / slice_movie.length(curve)
    return np.fft.irfft(modes * np.exp(-((k * ROUNDING) ** 2) / 2)[:, None], len(curve), axis=0)


def distance(a, b):
    """Distance in the projection."""
    return np.linalg.norm(a[::3, None, :2] - b[None, ::3, :2], axis=-1).min()


def spread(curves):
    """Move curves that are already apart to a distance of at least GAP."""
    a, b = curves
    away = b.mean(0) - a.mean(0)
    away[2] = 0
    away /= np.linalg.norm(away)
    push = 0
    while distance(a - push * away, b + push * away) < GAP:
        push += 0.002
    return slice_movie.fit([a - push * away, b + push * away], SIZE)


def round_off(curves, steps=40):
    """Blend separated curves into circles."""
    circles = []
    for curve, (center, radius) in zip(curves, PLACES):
        d = curve - curve.mean(0)
        angles = np.unwrap(np.arctan2(d[:, 1], d[:, 0]))
        t = np.sign(angles[-1] - angles[0]) * np.arange(len(curve)) / len(curve) * math.tau
        t += np.angle(np.exp(1j * (angles - t)).mean())
        circles.append(np.stack([center[0] + radius * np.cos(t), center[1] + radius * np.sin(t), 0 * t], axis=1))
    return [[c + (g - c) * u for c, g in zip(curves, circles)] for u in np.linspace(0, 1, steps + 1)[1:]]


def motion(start):
    """The curves from the cut to the circles."""
    states = [slice_movie.fit([rounded(c) for c in slice_movie.fit(s, SIZE)], SIZE)
              for s in slice_movie.untangle(start.cut())]
    states = [[c * STRETCH for c in s] for s in states]
    # They first come apart by themselves. Do not let them come close again.
    apart = next(i for i, s in enumerate(states)
                 if distance(*s) > GAP and not slice_movie.meetings([c[::4] for c in s])[0, 1])
    states[apart:] = [spread(s) for s in states[apart:]]
    return states + round_off(states[-1])


def cut_ends(start, u):
    """The knot with a gap at each end of the band, which is as wide as the band if u = 1."""
    (s, t), half = slice_movie.BAND, slice_movie.BAND_WIDTH / 2 * 100
    ds, dt = (u * half / math.hypot(*start.knot.velocity(p)) for p in (s, t))
    return [start.arc(s + ds, t - dt) * STRETCH, start.arc(t + dt, s - ds + math.tau) * STRETCH]


def extend(start, joined, u):
    """The two pieces of the knot, extended along the sides of the band from both
    ends. They are about to meet if u = 1. The corners become round on the way."""
    pieces = []
    for sharp, piece, smooth in zip(start.cut(), cut_ends(start, 1), joined):
        n = len(smooth)
        corner = n * np.linalg.norm(np.diff(piece / STRETCH, axis=0), axis=1).sum() / slice_movie.length(sharp)
        curve = slice_movie.resample(sharp, n) * STRETCH
        curve += (smooth - curve) * u
        gap = (n - corner) * (1 - u)
        at = np.linspace((corner + n + gap) / 2, (corner + n - gap) / 2 + n, n)
        pieces.append(np.stack([np.interp(at, np.arange(n), curve[:, i], period=n) for i in range(3)], axis=1))
    return pieces


def trimmed(band, u):
    """Draw the ends of the band back, behind the corners of the curves."""
    rows = np.arange(band.shape[1])
    at = np.linspace(10 * u, rows[-1] - 10 * u, len(rows))
    return np.stack([np.stack([np.interp(at, rows, side[:, i]) for i in range(3)], axis=1) for side in band])


def frames():
    """Yield (tubes, sheets, milliseconds). A tube is (points, color) or, if it
    has ends, (points, color, False)."""
    start = slice_movie.Spatial(Knot(STEVEDORE, (0, 0), 310))
    knot = [(start.arc(0, math.tau)[:-1] * STRETCH, BLUE)]
    band = np.array(start.band()) * STRETCH
    core = band.mean(0)
    states = motion(start)
    yield knot, [], 700
    for u in np.linspace(0, 1, 15)[1:]:
        yield knot, [(band[:, : max(2, round(80 * ease(u)) + 1)], GOLD)], 1100 if u == 1 else 50
    for u in np.linspace(0, 1, 17)[1:]:
        yield [(c, BLUE, False) for c in cut_ends(start, ease(u))], [(band, GOLD)], 700 if u == 1 else 50
    for u in np.linspace(0, 1, 31)[1:-1]:
        yield [(c, BLUE, False) for c in extend(start, states[0], ease(u))], [(trimmed(band, ease(u)), GOLD)], 50
    yield [(c, BLUE) for c in states[0]], [(trimmed(band, 1), GOLD)], 700
    for u in np.linspace(0, 1, 13)[1:]:
        left = 1 - ease(u)
        sheets = [(trimmed(core + (band - core) * left, 1), GOLD)] if left > 0.02 else []
        yield list(zip(states[0], (BLUE, mix(BLUE, TEAL, ease(u))))), sheets, 500 if u == 1 else 50

    moves = [max(np.linalg.norm(a - b, axis=1).max() for a, b in zip(p, q)) for p, q in zip(states, states[1:])]
    at = np.concatenate([[0], np.cumsum(moves)])
    for u in np.linspace(0, 1, 97)[1:]:
        x = at[-1] * (0.6 * u + 0.4 * ease(u))
        i = int(np.clip(np.searchsorted(at, x) - 1, 0, len(states) - 2))
        v = (x - at[i]) / max(at[i + 1] - at[i], 1e-12)
        curves = [a + (b - a) * v for a, b in zip(states[i], states[i + 1])]
        yield list(zip(curves, (BLUE, TEAL))), [], 300 if u == 1 else 50
    for u in np.linspace(0, 1, 15)[1:]:
        sheets = []
        for center, radius in PLACES:
            rim = slice_movie.circle(center, radius)
            rim = np.concatenate([rim, rim[:1]])
            middle = np.array([*center, 0])
            radii = np.linspace(1 - ease(u), 1, 25)
            sheets.append(([middle + (rim - middle) * r + [0, 0, 0.25 * (1 - r * r)] for r in radii], GOLD))
        yield list(zip(states[-1], (BLUE, TEAL))), sheets, 2200 if u == 1 else 50


if __name__ == "__main__":
    movie = list(frames())
    with tempfile.TemporaryDirectory() as folder:
        names = [f"{folder}/{i:03}.png" for i in range(len(movie))]
        blender({
            "extent": 3.4, "samples": 96, "pixels": [PIXELS, PIXELS], "radius": slice_movie.RADIUS,
            "panels": [{"tubes": t, "sheets": s, "output": n} for (t, s, _), n in zip(movie, names)],
        }, folder)
        images = [Image.open(name).convert("RGBA") for name in names]
    path = NOTE / "figure2.webp"
    images[0].save(path, save_all=True, append_images=images[1:], duration=[ms for *_, ms in movie],
                   loop=0, quality=80, method=6)
    print(path)
