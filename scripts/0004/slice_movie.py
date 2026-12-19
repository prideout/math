"""Compute the curves in Figure 2 of Note 0004: cut the stevedore knot along a
band, then pull the two resulting curves apart without letting them cross."""

import math

import numpy as np

RADIUS = 0.085  # of the tubes
HEIGHT = 0.1  # of a strand above or below the plane where it meets another one
BAND = (1.091, 3.633)  # parameters on the knot at which the band is attached
BAND_WIDTH = 0.26


class Spatial:
    """An alternating diagram lifted to space, with y pointing up. One unit is
    100 units of the diagram."""

    def __init__(self, knot):
        self.knot = knot
        self.passes = np.array(sorted(t for pair in knot.crossings() for t in pair))

    def point(self, t):
        x, y = self.knot.point(t)
        # Passes alternate, and the odd ones go under as in Knot.svg.
        wrapped = np.concatenate([self.passes[-1:] - math.tau, self.passes, self.passes[:1] + math.tau])
        phase = np.interp(t % math.tau, wrapped, np.arange(-1, len(self.passes) + 1))
        return np.array([x / 100, -y / 100, HEIGHT * math.cos(math.pi * phase)])

    def direction(self, t):
        u, v = self.knot.velocity(t)
        return np.array([u, -v, 0]) / math.hypot(u, v)

    def arc(self, start, end):
        return np.array([self.point(t) for t in np.linspace(start, end, math.ceil((end - start) / 0.01))])

    def band(self):
        """Grid of points on a straight band with a half twist."""
        a, b = (self.point(t) for t in BAND)
        left = np.array([a[1] - b[1], b[0] - a[0], 0])
        left *= np.sign(left @ self.direction(BAND[0])) / np.linalg.norm(left)
        s = np.linspace(0, 1, 81)[:, None]
        u = np.clip((s - 0.1) / 0.8, 0, 1)
        angle = math.pi * u * u * (3 - 2 * u)
        # The direction of the twist matters: the other one does not give an unlink.
        sign = np.sign(np.cross(b - a, left)[2])
        side = np.cos(angle) * left - sign * np.sin(angle) * [0, 0, 1]
        return [a + (b - a) * s + side * w for w in np.linspace(-BAND_WIDTH / 2, BAND_WIDTH / 2, 13)]

    def cut(self):
        """Replace the ends of the band, which lie on the knot, by its two sides."""
        s, t = BAND
        ds, dt = (BAND_WIDTH / 2 * 100 / math.hypot(*self.knot.velocity(p)) for p in BAND)
        band = self.band()
        inner, outer = band[-1][4:-4], band[0][4:-4]
        return [
            np.concatenate([self.arc(s + ds, t - dt), inner[::-1]]),
            np.concatenate([self.arc(t + dt, s - ds + math.tau), outer]),
        ]


def length(curve):
    return np.linalg.norm(np.roll(curve, -1, 0) - curve, axis=1).sum()


def resample(curve, n):
    closed = np.concatenate([curve, curve[:1]])
    steps = np.concatenate([[0], np.cumsum(np.linalg.norm(np.diff(closed, axis=0), axis=1))])
    at = np.linspace(0, steps[-1], n + 1)[:-1]
    return np.stack([np.interp(at, steps, closed[:, i]) for i in range(3)], axis=1)


def index_distance(n):
    d = np.abs(np.arange(n)[:, None] - np.arange(n))
    return np.minimum(d, n - d)


def clearance(curves, spacings):
    """Distance between points of different curves, or well apart on the same curve."""
    points = np.concatenate(curves)
    d = np.linalg.norm(points[:, None] - points, axis=-1)
    i = 0
    for curve, h in zip(curves, spacings):
        block = d[i : i + len(curve), i : i + len(curve)]
        block[index_distance(len(curve)) * h < 0.6] = np.inf
        i += len(curve)
    return d.min()


def untangle(curves, confine=0.3, flatten=1.0, bend=1.0, stretch=40.0):
    """Yield curves along a descent of a repulsive energy, until it converges.

    No point moves farther in one step than a fifth of the clearance, so the
    curves never pass through each other.
    """
    center = np.concatenate(curves).mean(0)
    curves = [resample(c - center, int(length(c) / 0.06)) for c in curves]
    spacings = [length(c) / len(c) for c in curves]
    weights = np.repeat(spacings, [len(c) for c in curves])
    mask = np.ones((len(weights), len(weights)))
    i = 0
    for curve in curves:
        mask[i : i + len(curve), i : i + len(curve)] = index_distance(len(curve)) > 5
        i += len(curve)
    mask *= np.outer(weights, weights)
    trap = np.array([confine, confine, confine + flatten])

    def evaluate(curves):
        x = np.concatenate(curves)
        d = x[:, None] - x
        r2 = (d**2).sum(-1)
        np.fill_diagonal(r2, 1)
        repulsion = mask / r2
        energy = repulsion.sum() + (weights[:, None] * trap * x**2).sum()
        total = -4 * (d * (repulsion / r2)[..., None]).sum(1) + 2 * weights[:, None] * trap * x
        gradients, i = [], 0
        for c, h in zip(curves, spacings):
            edges = np.roll(c, -1, 0) - c
            lengths = np.linalg.norm(edges, axis=1)
            pull = (2 * stretch / h * (1 - h / lengths))[:, None] * edges
            turn = np.roll(c, -1, 0) - 2 * c + np.roll(c, 1, 0)
            energy += stretch / h * ((lengths - h) ** 2).sum() + bend / h**3 * (turn**2).sum()
            gradients.append(
                total[i : i + len(c)] + np.roll(pull, 1, 0) - pull
                + 2 * bend / h**3 * (np.roll(turn, -1, 0) - 2 * turn + np.roll(turn, 1, 0))
            )
            i += len(c)
        return energy, gradients

    energy, gradients = evaluate(curves)
    yield curves
    rate, stalled = 1.0, 0
    while stalled < 20:
        # Divide by the stiffness of each Fourier mode, as in a semi-implicit method.
        moves = []
        for g, h in zip(gradients, spacings):
            s = 2 - 2 * np.cos(math.tau * np.arange(len(g)) / len(g))
            stiffness = 3 * h + 2 * stretch / h * s + 2 * bend / h**3 * s**2
            moves.append(np.fft.ifft(np.fft.fft(g, axis=0) / stiffness[:, None], axis=0).real)
        slope = sum((m * g).sum() for m, g in zip(moves, gradients))
        fastest = max(np.linalg.norm(m, axis=1).max() for m in moves)
        rate = min(1.6 * rate, 0.2 * clearance(curves, spacings) / fastest)
        while True:
            trial = [c - rate * m for c, m in zip(curves, moves)]
            trial_energy, trial_gradients = evaluate(trial)
            if trial_energy <= energy - 1e-4 * rate * slope or rate < 1e-9:
                break
            rate /= 2
        stalled = stalled + 1 if energy - trial_energy < 1e-7 * energy else 0
        curves, energy, gradients = trial, trial_energy, trial_gradients
        yield curves


def meetings(curves):
    """How often each pair of curves meets in the projection, as {(i, j): count}."""
    result = {}
    for i, a in enumerate(curves):
        for j, b in enumerate(curves[i:], i):
            p, q = a[:, None, :2], b[None, :, :2]
            u, v = np.roll(a, -1, 0)[:, None, :2] - p, np.roll(b, -1, 0)[None, :, :2] - q
            det = u[..., 0] * v[..., 1] - u[..., 1] * v[..., 0]
            w = q - p
            with np.errstate(divide="ignore", invalid="ignore"):
                s = (w[..., 0] * v[..., 1] - w[..., 1] * v[..., 0]) / det
                t = (w[..., 0] * u[..., 1] - w[..., 1] * u[..., 0]) / det
            hit = (s >= 0) & (s < 1) & (t >= 0) & (t < 1)
            if i == j:
                hit &= index_distance(len(a)) > 1
            result[i, j] = int(hit.sum()) // (2 if i == j else 1)
    return result


def fit(curves, size):
    """Scale to a given size, and interpolate by trigonometric polynomials."""
    points = np.concatenate(curves)
    low, high = points.min(0), points.max(0)
    scale = size / (high - low)[:2].max()
    result = []
    for curve in curves:
        modes = np.zeros((301, 3), complex)
        own = np.fft.rfft((curve - (low + high) / 2) * scale, axis=0)
        modes[: len(own)] = own
        result.append(np.fft.irfft(modes, 600, axis=0) * 600 / len(curve))
    return result


def circle(center, radius):
    t = np.linspace(0, math.tau, 400, endpoint=False)
    return np.stack([center[0] + radius * np.cos(t), center[1] + radius * np.sin(t), 0 * t], axis=1)


def cap(center, radius):
    """Grid of points on a slightly domed disk."""
    rim = circle(center, radius)
    rim = np.concatenate([rim, rim[:1]])
    middle = np.array([*center, 0])
    return [middle + (rim - middle) * r + [0, 0, 0.25 * (1 - r * r)] for r in np.linspace(0, 1, 25)]


def panels(knot, size):
    """The curves and the parts of the disk in each panel, as (curves, sheets)."""
    start = Spatial(knot)
    yield [start.arc(0, math.tau)[:-1]], [start.band()]
    states = list(untangle(start.cut()))
    counts = [meetings(state)[0, 1] for state in states]
    assert counts[0] == 6 and not any(meetings(states[-1]).values()), "the curves are not separated"
    spread = next(s for s in states if clearance(s, [length(c) / len(c) for c in s]) > 0.45)
    yield fit(spread, size), []
    yield fit(states[counts.index(2)], size), []
    # The curves are now round up to isotopy; draw them as circles.
    places = [((-0.8, -0.5), 0.58), ((0.64, 0.28), 0.8)]
    yield [circle(*p) for p in places], [cap(*p) for p in places]
