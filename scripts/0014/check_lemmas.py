#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Check the finite statements in Note 0014 (Asymptotic Gracious Labelings).

1. Lemma 2 (three cevians), in exact arithmetic: for the numbers of all small
   pieces, perturbed as in Lemma 3, and for random rational numbers.
2. Corollary 3, on small examples: glue some trees and graphs at a vertex, find
   a gracious labeling by a search, and check that the translates of the base
   copies are edge-disjoint in K_{2xN+1} and in K_{xN,xN}.
"""

from __future__ import annotations

import random
from fractions import Fraction as F


def cevians(a: F, b: F, e: F, s: F, t: F) -> tuple[F, F, F, F]:
    """The mixture (p1, p2, p3) and c in the proof of Lemma 2, with t = s'."""
    if e * e > s * t:
        a = e + s + t - b
        r = (a * e + b * t) / (b * e + a * s)
        p, q = r * s / e, t / (r * e)
        assert p < 1 and q < 1
        d = 1 - p * q
        return p * (1 - q) / d, q * (1 - p) / d, (1 - p) * (1 - q) / d, r / (1 + r)
    assert a + b <= s + t
    if b / s <= a / t:
        return F(1), F(0), F(0), e / (e + s)
    return F(0), F(1), F(0), t / (e + t)


def check_lemma2(a: F, b: F, e: F, s: F, t: F) -> None:
    m = e + s + t
    p1, p2, p3, c = cevians(a, b, e, s, t)
    assert min(p1, p2, p3) >= 0 and p1 + p2 + p3 == 1 and 0 < c < 1
    # (probability, X, Y) with X and Y as pairs (value at 0, value at 1).
    laws = [
        (p1, (F(0), F(1)), (c, F(1))),
        (p2, (F(0), c), (F(0), F(1))),
        (p3, (c, F(0)), (c, F(1))),
    ]

    def density(pick, z: F) -> F:
        total = F(0)
        for prob, x, y in laws:
            lo, hi = sorted(pick(x, y))
            total += prob / (hi - lo) if lo < z < hi else 0
        return total

    points = sorted({F(0), c, 1 - c, F(1)})
    for lo, hi in zip(points, points[1:]):
        z = (lo + hi) / 2
        f_x = density(lambda x, y: x, z)
        f_y = density(lambda x, y: y, z)
        f_len = density(lambda x, y: (y[0] - x[0], y[1] - x[1]), z)
        f_rev = density(lambda x, y: (1 - x[0], 1 - x[1]), z)
        assert a * f_x + b * f_y <= m
        assert e * f_len + s * f_y + t * f_rev == m


def lemma2() -> None:
    count = 0
    small, large = F(1, 10**6), F(2, 10**3)  # sigma and 2 sqrt(sigma)
    for e in range(9):
        for s in range(9):
            for t in range(9):
                m = e + s + t
                for a in range(e + 2):
                    for b in range(e + 2 - a):
                        # A piece with e >= 1 has vertices on both sides.
                        if s + t == 0 or a + b == 0 or (e > 0 and a * b == 0):
                            continue
                        # A single vertex has neighbors on one side only.
                        if e == 0 and s * t > 0:
                            continue
                        check_lemma2(
                            a + small * m, b + small * m, e + large * m,
                            s + small * m, t + small * m,
                        )  # fmt: skip
                        count += 1
    rng = random.Random(14)
    for _ in range(20000):
        e, s, t = (F(rng.randint(1, 99)) for _ in range(3))
        a = (e + s + t) * F(rng.randint(1, 99), 100)
        b = (e + s + t - a) * F(rng.randint(1, 100), 100)
        if e * e > s * t or a + b <= s + t:
            check_lemma2(a, b, e, s, t)
            count += 1
    print(f"Lemma 2: {count} choices of (a, b, e, s, s')")


Graph = list[tuple[str, str]]  # edges (x, y) with x in A and y in B


def path(k: int) -> Graph:
    return [(f"{i // 2 * 2}", f"{i // 2 * 2 + 1}") if i % 2 == 0
            else (f"{i + 1}", f"{i}") for i in range(k)]  # fmt: skip


def star(k: int) -> Graph:
    return [("0", f"l{i}") for i in range(k)]


def comet(k: int) -> Graph:
    return [e for i in range(k) for e in (("0", f"m{i}"), (f"l{i}", f"m{i}"))]


def cycle(k: int) -> Graph:
    return path(k - 1) + [("0", f"{k - 1}")]


def glue(graphs: list[Graph]) -> Graph:
    """Identify the vertices "0", which are in A."""
    def name(i: int, v: str) -> str:
        return "0" if v == "0" else f"{i}:{v}"

    return [(name(i, x), name(i, y)) for i, g in enumerate(graphs) for x, y in g]


def gracious(edges: Graph, top: int, rng: random.Random) -> dict[str, int] | None:
    """Search for a gracious labeling with range at most `top`, with f("0") = 0."""
    nbrs: dict[str, list[tuple[str, int]]] = {}
    for x, y in edges:
        nbrs.setdefault(x, []).append((y, 1))
        nbrs.setdefault(y, []).append((x, -1))
    order, seen = ["0"], {"0"}
    for v in order:
        for w, _ in nbrs[v]:
            if w not in seen:
                seen.add(w)
                order.append(w)
    f, used = {"0": 0}, set()
    steps = 0

    def extend(i: int) -> bool:
        nonlocal steps
        if i == len(order):
            return True
        v = order[i]
        labels = [z for z in range(top + 1) if z not in taken]
        rng.shuffle(labels)
        for z in labels:
            steps += 1
            if steps > 20000:
                return False
            new = [(f[w] - z) * sign for w, sign in nbrs[v] if w in f]
            if min(new) <= 0 or len(set(new)) < len(new) or used & set(new):
                continue
            f[v] = z
            taken.add(z)
            used.update(new)
            if extend(i + 1):
                return True
            del f[v]
            taken.discard(z)
            used.difference_update(new)
        return False

    taken = {0}
    return dict(f) if extend(1) else None


def corollary3() -> None:
    rng = random.Random(14)
    families = {
        "path, star, comet": [path(4), star(3), comet(3)],
        "three trees and a 4-cycle": [path(1), path(3), star(4), cycle(4)],
        "hexagon and paths": [cycle(6), path(2), path(5)],
    }
    for title, graphs in families.items():
        edges = glue(graphs)
        m = len(edges)
        f, big = None, m
        while f is None:
            for _ in range(60):
                f = gracious(edges, big, rng)
                if f is not None:
                    break
            else:
                big += 1
        for x in (1, 2, 3):
            for n in (big, big + 3):
                check_packing(graphs, edges, f, n, x)
        print(f"Corollary 3: {title}, m = {m}, range {big}")


def check_packing(
    graphs: list[Graph], edges: Graph, f: dict[str, int], n: int, x: int
) -> None:
    """Check both packings in Corollary 3, copy by copy."""
    parts, start = [], 0
    for g in graphs:
        parts.append(edges[start : start + len(g)])
        start += len(g)
    for modulus, bipartite in ((2 * x * n + 1, False), (x * n, True)):
        seen: set = set()
        for part in parts:
            lower = {u for u, _ in part}
            upper = {v for _, v in part}
            for j in range(x):
                for shift in range(modulus):
                    lo = {u: (f[u] + shift) % modulus for u in lower}
                    hi = {v: (f[v] + j * n + shift) % modulus for v in upper}
                    if bipartite:
                        assert len(set(lo.values())) == len(lo)
                        assert len(set(hi.values())) == len(hi)
                        copy = [(lo[u], hi[v]) for u, v in part]
                    else:
                        values = list(lo.values()) + list(hi.values())
                        assert len(set(values)) == len(values)
                        copy = [frozenset((lo[u], hi[v])) for u, v in part]
                    for edge in copy:
                        assert edge not in seen
                        seen.add(edge)
        assert len(seen) == x * modulus * len(edges)


if __name__ == "__main__":
    lemma2()
    corollary3()
