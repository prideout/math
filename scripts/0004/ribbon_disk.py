"""An immersed disk in space with two ribbon singularities, whose boundary is
the stevedore knot, for Figure 3 of Note 0004.

Two vertical disks in the planes x = -APART and x = APART are joined by a band
that stands on a curve in the plane z = 0. It leaves the first disk, goes around
the second one, passes through both, and goes around the first one to reach the
second. The figure is symmetric under a half-turn about the z-axis.
"""

import math

import numpy as np

APART = 1.15
HALF_WIDTH = 0.24  # of the band; the disks have radius 1
FILLET = 0.22  # radius of the corners where the band meets a disk
TWIST = 1  # half-twists between the disks; the other sign gives the mirror image
TWIST_LENGTH = 1.5

# The band meets the fillets at this distance from the center of a disk.
NECK = math.sqrt((1 + FILLET) ** 2 - (HALF_WIDTH + FILLET) ** 2)


def bezier(*points):
    t = np.linspace(0, 1, 200)[:, None]
    a, b, c, d = np.array(points, float)
    return (1 - t) ** 3 * a + 3 * (1 - t) ** 2 * t * b + 3 * (1 - t) * t**2 * c + t**3 * d


def band():
    """Grid of points: one row for each point of the core."""
    far, side = 1.95, APART + 0.95
    half = np.concatenate([
        bezier((-APART, NECK), (-APART, NECK + 0.5), (-0.75, far), (0, far)),
        bezier((0, far), (1.15, far), (side, 1.65), (side, 0.95)),
        bezier((side, 0.95), (side, 0.35), (APART + 0.75, 0), (APART + 0.35, 0)),
        [(0, 0)],
    ])
    path = np.concatenate([half, -half[::-1]])
    steps = np.linalg.norm(np.diff(path, axis=0), axis=1)
    path = path[np.concatenate([[True], steps > 1e-9])]
    at = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(path, axis=0), axis=1))])
    s = np.linspace(0, at[-1], 1200)
    core = np.stack([np.interp(s, at, path[:, 0]), np.interp(s, at, path[:, 1]), 0 * s], axis=1)
    # The middle of the curve is the segment between the disks, along the x-axis.
    u = np.clip((s - at[-1] / 2) / TWIST_LENGTH + 0.5, 0, 1)
    angle = TWIST * math.pi * u * u * (3 - 2 * u)
    side = np.stack([0 * s, np.sin(angle), np.cos(angle)], axis=1)
    return core[:, None] + HALF_WIDTH * np.linspace(-1, 1, 17)[:, None] * side[:, None]


def outline():
    """Boundary of a disk with its neck, from one side of the band to the other,
    as points (y, z) with the band leaving toward positive y."""
    middle = math.atan2(HALF_WIDTH + FILLET, NECK)
    turn = np.linspace(-math.pi / 2, middle - math.pi, 30)
    corner = np.stack([NECK + FILLET * np.cos(turn), HALF_WIDTH + FILLET + FILLET * np.sin(turn)], axis=1)
    t = np.linspace(middle, math.tau - middle, 300)
    rim = np.stack([np.cos(t), np.sin(t)], axis=1)
    return np.concatenate([corner, rim[1:-1], corner[::-1] * [1, -1]])


def surface():
    """The knot, the sheets, and the arcs in which the band meets the disks."""
    strip = band()
    flat = outline()
    edge = np.concatenate([flat, np.linspace(flat[-1], flat[0], 17)[1:]])
    sheets, rims = [list(strip.transpose(1, 0, 2))], []
    for side in (-1, 1):
        # A half-turn about the z-axis takes the first disk to the second.
        place = lambda p: np.stack([0 * p[:, 0] + side * APART, -side * p[:, 0], p[:, 1]], axis=1)
        rims.append(place(flat))
        sheets.append([place(edge * r) for r in np.linspace(0, 1, 30)])
    # Around the first disk from the upper edge of the band to the lower one, along
    # that edge to the second disk, around it, and back.
    lower, upper = strip[:, 0], strip[:, -1]
    second = rims[1] if np.linalg.norm(rims[1][0] - lower[-1]) < 1e-6 else rims[1][::-1]
    knot = np.concatenate([rims[0], lower[1:-1], second, upper[-2:0:-1]])
    arcs = [np.array([[x, 0, -HALF_WIDTH], [x, 0, HALF_WIDTH]]) for x in (APART, -APART)]
    return knot, sheets, arcs
