#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate a clean, smooth SVG diagram of the 12-crossing knot 12n846 for Note 0008.

Uses circle packing on the 50-vertex barycentric triangulation of the 12-crossing
PD code (the same principle used by SnapPy/KnotPlot) to guarantee well-spaced
crossings, plump bigons, and zero spurious intersections, then draws smooth
cubic Bezier arcs with transparent undercrossing gaps for light/dark GitHub themes.
"""

from __future__ import annotations

import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0008"

WIDTH = 800
BLUE = "#316DCA"

# Exact PD code of 12n846: [A, B, C, D] counterclockwise, A->C passes under B<->D.
PD: list[tuple[int, int, int, int]] = [
    (1, 7, 2, 6),
    (12, 4, 13, 3),
    (14, 5, 15, 6),
    (7, 16, 8, 17),
    (22, 10, 23, 9),
    (20, 12, 21, 11),
    (18, 13, 19, 14),
    (15, 24, 16, 1),
    (2, 17, 3, 18),
    (4, 20, 5, 19),
    (10, 22, 11, 21),
    (8, 24, 9, 23),
]


def angle_at(r: float, r1: float, r2: float) -> float:
    """Angle at circle of radius r in the triangle of mutually tangent circles (r, r1, r2)."""
    num = (r + r1) ** 2 + (r + r2) ** 2 - (r1 + r2) ** 2
    den = 2.0 * (r + r1) * (r + r2)
    return math.acos(max(-1.0, min(1.0, num / den)))


def circle_pack_diagram() -> tuple[list[tuple[float, float]], dict[int, tuple[float, float]]]:
    """Compute crossing and arc-midpoint positions via Thurston circle packing."""
    arc_ends: dict[int, list[tuple[int, int]]] = {a: [] for a in range(1, 25)}
    for ci, row in enumerate(PD):
        for slot, arc in enumerate(row):
            arc_ends[arc].append((ci, slot))

    def twin(dart: tuple[int, int]) -> tuple[int, int]:
        ci, slot = dart
        e0, e1 = arc_ends[PD[ci][slot]]
        return e1 if e0 == dart else e0

    # Find all 14 faces (CCW cyclic dart order around each face interior).
    visited: set[tuple[int, int]] = set()
    faces: list[list[tuple[int, int]]] = []
    dart_face: dict[tuple[int, int], int] = {}
    for ci in range(12):
        for slot in range(4):
            d = (ci, slot)
            if d in visited:
                continue
            fi = len(faces)
            face: list[tuple[int, int]] = []
            cur = d
            while cur not in visited:
                visited.add(cur)
                dart_face[cur] = fi
                face.append(cur)
                v_ci, v_slot = twin(cur)
                cur = (v_ci, (v_slot - 1) % 4)
            faces.append(face)
    assert len(faces) == 14

    # Vertex indexing for the 50-vertex barycentric triangulation:
    #   0..11   : crossings
    #   12..35  : arc midpoints (12 + (arc - 1))
    #   36..49  : faces (36 + fi)
    outer_fi = max(range(14), key=lambda i: len(faces[i]))
    outer_v = 36 + outer_fi

    # Build CCW cyclic neighbor list ("flower") for every vertex other than outer_v.
    # Actually build flowers for all 50 vertices first, then remove outer_v.
    flowers: dict[int, list[int]] = {}

    # Crossings: CCW around crossing ci are alternating arc_slot and face between slot and slot+1.
    # Note: dart (ci, slot) has face dart_face[(ci, slot)] on its LEFT (i.e. CCW from slot to slot+1).
    for ci, row in enumerate(PD):
        fl: list[int] = []
        for slot in range(4):
            arc = row[slot]
            fl.append(12 + (arc - 1))
            fl.append(36 + dart_face[(ci, slot)])
        flowers[ci] = fl

    # Arc midpoints: 4 neighbors in CCW order: c0, f_right_of_c0, c1, f_left_of_c0.
    for a in range(1, 25):
        (c0, s0), (c1, s1) = arc_ends[a]
        f_left = 36 + dart_face[(c0, s0)]
        f_right = 36 + dart_face[(c1, s1)]
        flowers[12 + (a - 1)] = [c0, f_right, c1, f_left]

    # Faces: walking CCW around face fi's interior visits (ci, slot) in reverse of boundary!
    # Check orientation: dart (ci, slot) goes from ci to c_next with face fi on its LEFT.
    # So around the interior of face fi in CCW order: ci -> mid(arc) -> c_next -> ...
    for fi, face in enumerate(faces):
        fl = []
        for ci, slot in face:
            arc = PD[ci][slot]
            fl.append(ci)
            fl.append(12 + (arc - 1))
        flowers[36 + fi] = fl

    # Interior vertices are all vertices not adjacent to outer_v (and not outer_v itself).
    boundary_set = set(flowers[outer_v])
    interior = [v for v in range(50) if v != outer_v and v not in boundary_set]

    # Thurston's iterative radius relaxation (fix boundary radii = 1.0).
    radii: dict[int, float] = {v: 1.0 for v in range(50) if v != outer_v}
    for _ in range(400):
        max_err = 0.0
        for v in interior:
            fl = flowers[v]
            k = len(fl)
            rv = radii[v]
            theta = sum(angle_at(rv, radii[fl[i]], radii[fl[(i + 1) % k]]) for i in range(k))
            max_err = max(max_err, abs(theta - 2 * math.pi))
            # Standard Thurston-Collins-Stephenson update.
            beta = math.sin(theta / (2 * k))
            delta = math.sin(math.pi / k)
            r_hat = rv * beta / (1.0 - beta)
            radii[v] = r_hat * (1.0 - delta) / delta
        if max_err < 1e-10:
            break

    # Lay out circle centers by sweeping oriented CCW triangles (u, v, w) not containing outer_v.
    tris: list[tuple[int, int, int]] = []
    for u in range(50):
        if u == outer_v:
            continue
        fl = flowers[u]
        k = len(fl)
        for i in range(k):
            v, w = fl[i], fl[(i + 1) % k]
            if v != outer_v and w != outer_v:
                tris.append((u, v, w))

    oriented_edges: list[tuple[int, int, int]] = []
    for u, v, w in tris:
        oriented_edges.extend([(u, v, w), (v, w, u), (w, u, v)])

    u0, v0, _ = tris[0]
    centers: dict[int, tuple[float, float]] = {
        u0: (0.0, 0.0),
        v0: (radii[u0] + radii[v0], 0.0),
    }
    progress = True
    while progress and len(centers) < 49:
        progress = False
        for a, b, c in oriented_edges:
            if a in centers and b in centers and c not in centers:
                pa, pb = centers[a], centers[b]
                ang_ab = math.atan2(pb[1] - pa[1], pb[0] - pa[0])
                ang_c = ang_ab + angle_at(radii[a], radii[b], radii[c])
                dist = radii[a] + radii[c]
                centers[c] = (pa[0] + dist * math.cos(ang_c), pa[1] + dist * math.sin(ang_c))
                progress = True

    assert len(centers) == 49
    crossing_pos = [centers[ci] for ci in range(12)]
    mid_pos = {a: centers[12 + (a - 1)] for a in range(1, 25)}
    return crossing_pos, mid_pos


def figure1() -> None:
    """Render 12n846 smoothly centered on an 800px canvas."""
    cpos, mpos = circle_pack_diagram()

    # Center and normalize all 36 knot points to fit comfortably inside [160..640] x [24..336].
    all_pts = cpos + list(mpos.values())
    min_x = min(p[0] for p in all_pts)
    max_x = max(p[0] for p in all_pts)
    min_y = min(p[1] for p in all_pts)
    max_y = max(p[1] for p in all_pts)
    height = 360
    pad = 28.0
    scale = min((480.0 - 2 * pad) / (max_x - min_x), (height - 2 * pad) / (max_y - min_y))
    mx = (min_x + max_x) / 2.0
    my = (min_y + max_y) / 2.0

    def to_svg(p: tuple[float, float]) -> tuple[float, float]:
        return (WIDTH / 2.0 + (p[0] - mx) * scale, height / 2.0 - (p[1] - my) * scale)

    c_svg = [to_svg(p) for p in cpos]
    m_svg = {a: to_svg(p) for a, p in mpos.items()}

    arc_ends: dict[int, list[tuple[int, int]]] = {a: [] for a in range(1, 25)}
    for ci, row in enumerate(PD):
        for slot, arc in enumerate(row):
            arc_ends[arc].append((ci, slot))

    def unit(dx: float, dy: float) -> tuple[float, float]:
        d = math.hypot(dx, dy)
        return (dx / d, dy / d) if d > 1e-9 else (1.0, 0.0)

    # Strand tangent at each crossing (straight across slot 0 <-> 2 and slot 1 <-> 3).
    out_dir: dict[tuple[int, int], tuple[float, float]] = {}
    for ci, row in enumerate(PD):
        for s_a, s_b in [(0, 2), (1, 3)]:
            ma, mb = m_svg[row[s_a]], m_svg[row[s_b]]
            ux, uy = unit(ma[0] - mb[0], ma[1] - mb[1])
            out_dir[(ci, s_a)] = (ux, uy)
            out_dir[(ci, s_b)] = (-ux, -uy)

    items: list[str] = []
    gap = 9.0

    for a in range(1, 25):
        (c0, s0), (c1, s1) = arc_ends[a]
        p0, p1 = c_svg[c0], c_svg[c1]
        mid = m_svg[a]
        d0, d1 = out_dir[(c0, s0)], out_dir[(c1, s1)]
        under0, under1 = s0 in (0, 2), s1 in (0, 2)

        q0 = (p0[0] + d0[0] * gap, p0[1] + d0[1] * gap) if under0 else p0
        q1 = (p1[0] + d1[0] * gap, p1[1] + d1[1] * gap) if under1 else p1

        # Smooth tangent at `mid` parallel to p1 - p0 (gives C^1 join through mid!).
        tm = unit(p1[0] - p0[0], p1[1] - p0[1])
        # Two cubic Bezier halves: q0 -> mid and mid -> q1, preserving crossing tangents AND
        # passing directly through the circle-packed arc midpoint `mid`!
        l0 = math.dist(q0, mid) * 0.42
        l1 = math.dist(mid, q1) * 0.42
        c0a = (q0[0] + d0[0] * l0, q0[1] + d0[1] * l0)
        c0b = (mid[0] - tm[0] * l0, mid[1] - tm[1] * l0)
        c1a = (mid[0] + tm[0] * l1, mid[1] + tm[1] * l1)
        c1b = (q1[0] + d1[0] * l1, q1[1] + d1[1] * l1)

        items.append(
            f'<path d="M {q0[0]:.1f} {q0[1]:.1f} '
            f'C {c0a[0]:.1f} {c0a[1]:.1f}, {c0b[0]:.1f} {c0b[1]:.1f}, {mid[0]:.1f} {mid[1]:.1f} '
            f'C {c1a[0]:.1f} {c1a[1]:.1f}, {c1b[0]:.1f} {c1b[1]:.1f}, {q1[0]:.1f} {q1[1]:.1f}" '
            f'fill="none" stroke="{BLUE}" stroke-width="4.2" stroke-linecap="round"/>'
        )

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    path = OUT_DIR / "figure1.svg"
    path.write_text(
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{height}" '
        f'viewBox="0 0 {WIDTH} {height}" text-anchor="middle" '
        f'font-family="Helvetica, Arial, sans-serif">\n' + "\n".join(items) + "\n</svg>\n",
        encoding="utf-8",
    )
    print(path)


if __name__ == "__main__":
    figure1()
