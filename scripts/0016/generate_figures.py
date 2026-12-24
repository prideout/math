#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the SVG figures for Note 0016 (Regular Hexagon with a Two-Sided Ruler).

Figure 1: The three fundamental two-sided ruler operations: Side Align,
          Cross Align, and Rhombus.
Figure 2: Regular hexagon construction, Steps 1-5 (rhombus PQRS, diagonal PR,
          points E and A, and both cross-alignments of A and E).
Figure 3: Regular hexagon construction, Steps 6-7 and the completed regular
          hexagon ABCDEF.
"""

from __future__ import annotations

import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0016"

# Repo color palette
INK = "#24292F"
GRAY = "#57606A"
MUTED = "#8C959F"
FAINT = "#C6CFD8"
BORDER = "#D8DEE4"
BLUE = "#316DCA"
ORANGE = "#D96B27"
BG_BLUE = "#EAF2FB"
BG_ORANGE = "#FDF0E6"
RULER_FILL = "#F5E6C8"
RULER_STROKE = "#A67C37"


def text(
    x: float,
    y: float,
    s: str,
    color: str = INK,
    size: int = 12,
    weight: int = 400,
    anchor: str = "middle",
    italic: bool = False,
) -> str:
    style = ' font-style="italic"' if italic else ""
    return (
        f'<text x="{x:.1f}" y="{y:.1f}" fill="{color}" font-size="{size}" '
        f'font-weight="{weight}" text-anchor="{anchor}"{style}>{s}</text>'
    )


def save(
    name: str,
    title: str,
    width: int,
    height: int,
    items: list[str],
    defs: list[str] | None = None,
) -> None:
    parts = [
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
        f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">',
        f"<title>{title}</title>",
    ]
    if defs:
        parts.append("<defs>")
        parts.extend(defs)
        parts.append("</defs>")
    parts.extend(items)
    parts.append("</svg>\n")
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_path = OUT_DIR / name
    out_path.write_text("\n".join(parts), encoding="utf-8")
    print(out_path)


class Canvas:
    """Coordinate mapper from world coordinates (y-up) into a clipped SVG panel."""

    def __init__(
        self,
        clip_id: str,
        px: float,
        py: float,
        pw: float,
        ph: float,
        xmin: float,
        xmax: float,
        ymin: float,
        ymax: float,
    ) -> None:
        self.clip_id = clip_id
        self.px = px
        self.py = py
        self.pw = pw
        self.ph = ph
        sx = pw / (xmax - xmin)
        sy = ph / (ymax - ymin)
        self.scale = min(sx, sy)
        self.cx_w = 0.5 * (xmin + xmax)
        self.cy_w = 0.5 * (ymin + ymax)
        self.cx_p = px + 0.5 * pw
        self.cy_p = py + 0.5 * ph

    def pt(self, x: float, y: float) -> tuple[float, float]:
        return (
            self.cx_p + (x - self.cx_w) * self.scale,
            self.cy_p - (y - self.cy_w) * self.scale,
        )

    def clip_def(self) -> str:
        return (
            f'  <clipPath id="{self.clip_id}">'
            f'<rect x="{self.px:.1f}" y="{self.py:.1f}" '
            f'width="{self.pw:.1f}" height="{self.ph:.1f}" rx="4"/></clipPath>'
        )

    def frame(self, bg: str = "#FFFFFF") -> str:
        return (
            f'<rect x="{self.px:.1f}" y="{self.py:.1f}" '
            f'width="{self.pw:.1f}" height="{self.ph:.1f}" rx="4" '
            f'fill="{bg}" stroke="{BORDER}" stroke-width="1"/>'
        )

    def line(
        self,
        p1: tuple[float, float],
        p2: tuple[float, float],
        color: str = GRAY,
        width: float = 1.5,
        dash: str | None = None,
        opacity: float = 1.0,
    ) -> str:
        x1, y1 = self.pt(*p1)
        x2, y2 = self.pt(*p2)
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        op = f' stroke-opacity="{opacity:.2f}"' if opacity < 1.0 else ""
        return (
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{color}" stroke-width="{width:.2f}" stroke-linecap="round"{extra}{op}/>'
        )

    def arrow_head(
        self,
        tip: tuple[float, float],
        angle_rad: float,
        color: str = BLUE,
        size_px: float = 7.5,
    ) -> str:
        tx, ty = self.pt(*tip)
        dx, dy = math.cos(angle_rad), -math.sin(angle_rad)
        nx, ny = -dy, dx
        back = size_px
        wing = 0.52 * size_px
        p1 = (tx - back * dx + wing * nx, ty - back * dy + wing * ny)
        p2 = (tx - back * dx - wing * nx, ty - back * dy - wing * ny)
        d = f"M {p1[0]:.1f},{p1[1]:.1f} L {tx:.1f},{ty:.1f} L {p2[0]:.1f},{p2[1]:.1f}"
        return (
            f'<path d="{d}" fill="none" stroke="{color}" stroke-width="2.0" '
            f'stroke-linecap="round" stroke-linejoin="round"/>'
        )

    def ray(
        self,
        p: tuple[float, float],
        angle_rad: float,
        t_neg: float,
        t_pos: float,
        color: str = BLUE,
        width: float = 2.3,
    ) -> list[str]:
        dx, dy = math.cos(angle_rad), math.sin(angle_rad)
        p1 = (p[0] - t_neg * dx, p[1] - t_neg * dy)
        p2 = (p[0] + t_pos * dx, p[1] + t_pos * dy)
        return [
            self.line(p1, p2, color=color, width=width),
            self.arrow_head(p2, angle_rad, color=color),
        ]

    def infinite_line(
        self,
        p: tuple[float, float],
        angle_rad: float,
        t_neg: float = 8.0,
        t_pos: float = 8.0,
        **kwargs,
    ) -> str:
        dx, dy = math.cos(angle_rad), math.sin(angle_rad)
        p1 = (p[0] - t_neg * dx, p[1] - t_neg * dy)
        p2 = (p[0] + t_pos * dx, p[1] + t_pos * dy)
        return self.line(p1, p2, **kwargs)

    def polygon(
        self,
        pts: list[tuple[float, float]],
        fill: str = "none",
        fill_opacity: float = 1.0,
        stroke: str = "none",
        stroke_width: float = 1.5,
    ) -> str:
        coords = " ".join(f"{self.pt(x, y)[0]:.1f},{self.pt(x, y)[1]:.1f}" for x, y in pts)
        return (
            f'<polygon points="{coords}" fill="{fill}" fill-opacity="{fill_opacity:.2f}" '
            f'stroke="{stroke}" stroke-width="{stroke_width:.2f}" stroke-linejoin="round"/>'
        )

    def ruler(
        self,
        p_on_edge: tuple[float, float],
        angle_rad: float,
        side: int = 1,
        width: float = 1.0,
        t_neg: float = 6.0,
        t_pos: float = 6.0,
        fill_opacity: float = 0.50,
    ) -> list[str]:
        """Draw a translucent two-sided ruler of width `width` in world units."""
        dx, dy = math.cos(angle_rad), math.sin(angle_rad)
        nx, ny = -dy * side * width, dx * side * width
        a = (p_on_edge[0] - t_neg * dx, p_on_edge[1] - t_neg * dy)
        b = (p_on_edge[0] + t_pos * dx, p_on_edge[1] + t_pos * dy)
        c = (b[0] + nx, b[1] + ny)
        d = (a[0] + nx, a[1] + ny)
        return [
            self.polygon([a, b, c, d], fill=RULER_FILL, fill_opacity=fill_opacity, stroke="none"),
            self.line(a, b, color=RULER_STROKE, width=1.1, opacity=0.85),
            self.line(d, c, color=RULER_STROKE, width=1.1, opacity=0.85),
        ]

    def dot(self, p: tuple[float, float], color: str = INK, r: float = 3.2) -> str:
        x, y = self.pt(*p)
        return f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r:.1f}" fill="{color}"/>'

    def label(
        self,
        p: tuple[float, float],
        s: str,
        dx_px: float = 0.0,
        dy_px: float = 0.0,
        color: str = INK,
        size: int = 12,
        weight: int = 700,
        italic: bool = True,
        halo: bool = True,
    ) -> str:
        x, y = self.pt(*p)
        x += dx_px
        y += dy_px
        style = ' font-style="italic"' if italic else ""
        if halo:
            bg = (
                f'<text x="{x:.1f}" y="{y:.1f}" fill="#FFFFFF" stroke="#FFFFFF" '
                f'stroke-width="3.5" stroke-linejoin="round" font-size="{size}" '
                f'font-weight="{weight}" text-anchor="middle"{style}>{s}</text>'
            )
            fg = (
                f'<text x="{x:.1f}" y="{y:.1f}" fill="{color}" font-size="{size}" '
                f'font-weight="{weight}" text-anchor="middle"{style}>{s}</text>'
            )
            return bg + "\n" + fg
        return text(x, y, s, color=color, size=size, weight=weight, italic=italic)

    def right_angle_mark(
        self,
        vertex: tuple[float, float],
        u: tuple[float, float],
        v: tuple[float, float],
        size_w: float = 0.14,
        color: str = GRAY,
    ) -> str:
        p1 = (vertex[0] + size_w * u[0], vertex[1] + size_w * u[1])
        p2 = (p1[0] + size_w * v[0], p1[1] + size_w * v[1])
        p3 = (vertex[0] + size_w * v[0], vertex[1] + size_w * v[1])
        pts = [self.pt(*p1), self.pt(*p2), self.pt(*p3)]
        d = (
            f"M {pts[0][0]:.1f},{pts[0][1]:.1f} "
            f"L {pts[1][0]:.1f},{pts[1][1]:.1f} "
            f"L {pts[2][0]:.1f},{pts[2][1]:.1f}"
        )
        return f'<path d="{d}" fill="none" stroke="{color}" stroke-width="1.2"/>'


# ---------------------------------------------------------------------------
# Exact regular hexagon construction geometry (unit ruler width = 1)
# ---------------------------------------------------------------------------

SQRT3 = math.sqrt(3.0)
ANG60 = math.radians(60.0)
BETA = math.radians(26.0)  # Arbitrary non-special rhombus half-angle (acute angle 52 deg)

# Rhombus PQRS centered at O = (0, 0), vertical diagonal PR, horizontal diagonal QS
O = (0.0, 0.0)
P = (0.0, 1.0 / (2.0 * math.cos(BETA)))
Q = (1.0 / (2.0 * math.sin(BETA)), 0.0)
R = (0.0, -1.0 / (2.0 * math.cos(BETA)))
S = (-1.0 / (2.0 * math.sin(BETA)), 0.0)

# Hexagon vertices in clockwise cyclic order A, B, C, D, E, F
A = (0.0, 1.0)
B = (2.0 / SQRT3, 1.0)
C = (SQRT3, 0.0)
D = (2.0 / SQRT3, -1.0)
E = (0.0, -1.0)
F = (-1.0 / SQRT3, 0.0)


def verify_geometry() -> None:
    """Assert exact regularity of hexagon ABCDEF and unit ruler widths."""
    verts = [A, B, C, D, E, F]
    expected_side = 2.0 / SQRT3
    for i in range(6):
        u = verts[i]
        v = verts[(i + 1) % 6]
        s = math.hypot(v[0] - u[0], v[1] - u[1])
        assert abs(s - expected_side) < 1e-12, f"Side {i} mismatch: {s}"
    for i in range(6):
        a = verts[(i - 1) % 6]
        b = verts[i]
        c = verts[(i + 1) % 6]
        u = (a[0] - b[0], a[1] - b[1])
        v = (c[0] - b[0], c[1] - b[1])
        cos_ang = (u[0] * v[0] + u[1] * v[1]) / (math.hypot(*u) * math.hypot(*v))
        ang = math.degrees(math.acos(cos_ang))
        assert abs(ang - 120.0) < 1e-10, f"Angle {i} mismatch: {ang}"
    # Check cross-alignment width for A and E at +/- 60 deg from horizontal (30 deg from AE)
    assert abs(math.hypot(A[0] - E[0], A[1] - E[1]) * math.sin(math.radians(30.0)) - 1.0) < 1e-12
    # Check perpendicular distance from AD (sqrt(3)*x + y - 1 = 0) to BC (sqrt(3)*x + y - 3 = 0)
    assert abs((SQRT3 * B[0] + B[1] - 1.0) / 2.0 - 1.0) < 1e-12
    assert abs((SQRT3 * C[0] + C[1] - 1.0) / 2.0 - 1.0) < 1e-12
    # Check perpendicular distance from EB (sqrt(3)*x - y - 1 = 0) to DC (sqrt(3)*x - y - 3 = 0)
    assert abs((SQRT3 * D[0] - D[1] - 1.0) / 2.0 - 1.0) < 1e-12
    assert abs((SQRT3 * C[0] - C[1] - 1.0) / 2.0 - 1.0) < 1e-12


# ---------------------------------------------------------------------------
# Figure 1: Fundamentals (Side Align, Cross Align, Rhombus)
# ---------------------------------------------------------------------------


def figure1() -> None:
    width, height = 780, 270
    pw, ph = 240.0, 215.0
    xs = [15.0, 270.0, 525.0]
    py = 14.0

    defs: list[str] = []
    items: list[str] = []

    # (a) Side Align
    c1 = Canvas("f1a", xs[0], py, pw, ph, -1.85, 1.85, -1.55, 1.55)
    defs.append(c1.clip_def())
    items.append(c1.frame())
    g1: list[str] = [f'<g clip-path="url(#{c1.clip_id})">']
    ang = math.radians(-14.0)
    p_ref = (0.0, 0.45)
    dx, dy = math.cos(ang), math.sin(ang)
    nx, ny = math.sin(ang), -math.cos(ang)
    g1 += c1.ruler(p_ref, ang, side=-1, width=1.0, t_neg=3.0, t_pos=3.0)
    a_pt = (p_ref[0] - 0.85 * dx, p_ref[1] - 0.85 * dy)
    b_pt = (p_ref[0] + 0.85 * dx, p_ref[1] + 0.85 * dy)
    g1.append(c1.infinite_line(p_ref, ang, t_neg=3.0, t_pos=3.0, color=GRAY, width=1.6))
    p_new = (p_ref[0] + nx, p_ref[1] + ny)
    g1.append(c1.infinite_line(p_new, ang, t_neg=3.0, t_pos=3.0, color=BLUE, width=2.3))
    w_top = (p_ref[0] + 0.12 * dx, p_ref[1] + 0.12 * dy)
    w_bot = (w_top[0] + nx, w_top[1] + ny)
    g1.append(c1.line(w_top, w_bot, color=RULER_STROKE, width=1.2, dash="3,3"))
    g1.append(c1.right_angle_mark(w_top, (dx, dy), (nx, ny), size_w=0.14, color=RULER_STROKE))
    w_mid = (0.5 * (w_top[0] + w_bot[0]), 0.5 * (w_top[1] + w_bot[1]))
    g1.append(c1.label(w_mid, "1", dx_px=11, dy_px=4, color=RULER_STROKE, size=11, weight=700, italic=False))
    g1.append(c1.dot(a_pt, color=INK, r=3.3))
    g1.append(c1.dot(b_pt, color=INK, r=3.3))
    g1.append(c1.label(a_pt, "A", dx_px=0, dy_px=-11, color=INK))
    g1.append(c1.label(b_pt, "B", dx_px=0, dy_px=-11, color=INK))
    g1.append("</g>")
    items.extend(g1)
    items.append(text(xs[0] + pw / 2, py + ph + 24, "(a) Side Align", color=INK, size=13, weight=600))

    # (b) Cross Align
    c2 = Canvas("f1b", xs[1], py, pw, ph, -1.85, 1.85, -1.55, 1.55)
    defs.append(c2.clip_def())
    items.append(c2.frame())
    g2: list[str] = [f'<g clip-path="url(#{c2.clip_id})">']
    d_ab = 2.15
    a2 = (-d_ab / 2.0, 0.0)
    b2 = (d_ab / 2.0, 0.0)
    phi_c = math.asin(1.0 / d_ab)
    g2.append(c2.infinite_line(a2, -phi_c, t_neg=3.0, t_pos=5.0, color=MUTED, width=1.2, dash="4,3"))
    g2.append(c2.infinite_line(b2, -phi_c, t_neg=5.0, t_pos=3.0, color=MUTED, width=1.2, dash="4,3"))
    g2 += c2.ruler(a2, phi_c, side=-1, width=1.0, t_neg=3.0, t_pos=5.0)
    g2.append(c2.line(a2, b2, color=GRAY, width=1.2, dash="3,3"))
    g2.append(c2.infinite_line(a2, phi_c, t_neg=3.0, t_pos=5.0, color=BLUE, width=2.2))
    g2.append(c2.infinite_line(b2, phi_c, t_neg=5.0, t_pos=3.0, color=BLUE, width=2.2))
    g2.append(c2.dot(a2, color=INK, r=3.3))
    g2.append(c2.dot(b2, color=INK, r=3.3))
    g2.append(c2.label(a2, "A", dx_px=-12, dy_px=4, color=INK))
    g2.append(c2.label(b2, "B", dx_px=12, dy_px=4, color=INK))
    g2.append("</g>")
    items.extend(g2)
    items.append(text(xs[1] + pw / 2, py + ph + 24, "(b) Cross Align", color=INK, size=13, weight=600))

    # (c) Rhombus
    c3 = Canvas("f1c", xs[2], py, pw, ph, -1.85, 1.85, -1.55, 1.55)
    defs.append(c3.clip_def())
    items.append(c3.frame())
    g3: list[str] = [f'<g clip-path="url(#{c3.clip_id})">']
    gam = math.radians(28.0)
    rx = 1.0 / (2.0 * math.sin(gam))
    ry = 1.0 / (2.0 * math.cos(gam))
    rp, rq, rr, rs = (rx, 0.0), (0.0, ry), (-rx, 0.0), (0.0, -ry)
    g3 += c3.ruler(rq, -gam, side=-1, width=1.0, t_neg=3.5, t_pos=3.5)
    g3.append(c3.polygon([rp, rq, rr, rs], fill=BG_BLUE, fill_opacity=0.65, stroke="none"))
    g3.append(c3.infinite_line(rq, gam, t_neg=3.5, t_pos=3.5, color=GRAY, width=1.6))
    g3.append(c3.infinite_line(rs, gam, t_neg=3.5, t_pos=3.5, color=GRAY, width=1.6))
    g3.append(c3.infinite_line(rq, -gam, t_neg=3.5, t_pos=3.5, color=BLUE, width=2.1))
    g3.append(c3.infinite_line(rs, -gam, t_neg=3.5, t_pos=3.5, color=BLUE, width=2.1))
    g3.append(c3.line(rr, rp, color=ORANGE, width=1.5, dash="4,3"))
    g3.append(c3.line(rs, rq, color=ORANGE, width=1.5, dash="4,3"))
    g3.append(c3.right_angle_mark((0.0, 0.0), (1.0, 0.0), (0.0, 1.0), size_w=0.18, color=ORANGE))
    for v in (rp, rq, rr, rs):
        g3.append(c3.dot(v, color=INK, r=2.8))
    g3.append("</g>")
    items.extend(g3)
    items.append(text(xs[2] + pw / 2, py + ph + 24, "(c) Rhombus", color=INK, size=13, weight=600))

    save(
        "figure1.svg",
        "Fundamental two-sided ruler operations: Side Align, Cross Align, and Rhombus",
        width,
        height,
        items,
        defs,
    )


# ---------------------------------------------------------------------------
# Shared background helpers for the hexagon construction
# ---------------------------------------------------------------------------


def draw_rhombus_pqrs(
    c: Canvas,
    line_color: str = FAINT,
    line_width: float = 1.15,
    fill: bool = False,
) -> list[str]:
    out: list[str] = []
    if fill:
        out.append(c.polygon([P, Q, R, S], fill=BG_BLUE, fill_opacity=0.45, stroke="none"))
    out.append(c.infinite_line(P, BETA, t_neg=1.65, t_pos=0.45, color=line_color, width=line_width))
    out.append(c.infinite_line(R, BETA, t_neg=0.45, t_pos=1.65, color=line_color, width=line_width))
    out.append(c.infinite_line(P, -BETA, t_neg=0.45, t_pos=1.65, color=line_color, width=line_width))
    out.append(c.infinite_line(R, -BETA, t_neg=1.65, t_pos=0.45, color=line_color, width=line_width))
    return out


# ---------------------------------------------------------------------------
# Figure 2: Steps 1-5 (2x2 grid)
# ---------------------------------------------------------------------------

HEX_BOX = (-1.50, 2.10, -1.38, 1.38)  # width 3.60, height 2.76


def figure2() -> None:
    width, height = 760, 506
    pw, ph = 356.0, 212.0
    xs = [16.0, 388.0]
    ys = [12.0, 262.0]

    defs: list[str] = []
    items: list[str] = []

    # (a) Steps 1-2: Rhombus PQRS and diagonal PR
    c = Canvas("f2a", xs[0], ys[0], pw, ph, *HEX_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g: list[str] = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_rhombus_pqrs(c, line_color=GRAY, line_width=1.5, fill=True)
    # Faint dashed undrawn diagonal QS to hint perpendicularity
    g.append(c.line(S, Q, color=FAINT, width=1.1, dash="3,3"))
    # Drawn vertical diagonal PR
    g.append(c.line((0.0, -1.25), (0.0, 1.25), color=BLUE, width=2.2))
    g.append(c.right_angle_mark(O, (1.0, 0.0), (0.0, 1.0), size_w=0.14, color=MUTED))
    for pt, lbl, dx, dy in [
        (P, "P", 11, -5),
        (Q, "Q", 4, -10),
        (R, "R", 11, 13),
        (S, "S", -4, -10),
    ]:
        g.append(c.dot(pt, color=INK, r=3.0))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[0] + pw / 2, ys[0] + ph + 20, "(a) Steps 1–2: Rhombus PQRS and diagonal PR", color=INK, size=12.5, weight=600))

    # (b) Step 3: Side-align Q and S (R side) -> long horizontal line through E
    c = Canvas("f2b", xs[1], ys[0], pw, ph, *HEX_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_rhombus_pqrs(c, line_color=FAINT, line_width=1.05)
    # Ruler side-aligned to Q and S on R side (y in [-1, 0])
    g += c.ruler(O, 0.0, side=-1, width=1.0, t_neg=3.0, t_pos=3.5)
    g.append(c.line(S, Q, color=RULER_STROKE, width=1.0, dash="3,3"))
    g.append(c.line((0.0, -1.25), (0.0, 1.25), color=GRAY, width=1.5))
    # New long horizontal ray y = -1 (locates E and carries bottom side ED)
    g += c.ray(E, 0.0, t_neg=0.55, t_pos=1.80, color=BLUE, width=2.3)
    for pt, lbl, dx, dy in [(Q, "Q", 4, -10), (S, "S", -4, -10)]:
        g.append(c.dot(pt, color=INK, r=3.0))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=11.5))
    g.append(c.dot(E, color=BLUE, r=3.6))
    g.append(c.label(E, "E", dx_px=-12, dy_px=15, color=BLUE))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[1] + pw / 2, ys[0] + ph + 20, "(b) Step 3: Side-align Q, S (locate E + bottom ray)", color=INK, size=12, weight=600))

    # (c) Step 4: Side-align Q and S (P side) -> long horizontal ray through A
    c = Canvas("f2c", xs[0], ys[1], pw, ph, *HEX_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_rhombus_pqrs(c, line_color=FAINT, line_width=1.05)
    # Ruler side-aligned to Q and S on P side (y in [0, 1])
    g += c.ruler(O, 0.0, side=1, width=1.0, t_neg=3.0, t_pos=3.5)
    g.append(c.line(S, Q, color=RULER_STROKE, width=1.0, dash="3,3"))
    g.append(c.line((0.0, -1.25), (0.0, 1.25), color=GRAY, width=1.5))
    g.append(c.line((-0.55, -1.0), (1.85, -1.0), color=GRAY, width=1.6))
    # New long horizontal ray y = +1 (locates A and carries top side AB)
    g += c.ray(A, 0.0, t_neg=0.55, t_pos=1.80, color=BLUE, width=2.3)
    for pt, lbl, dx, dy in [(Q, "Q", 4, 15), (S, "S", -4, 15)]:
        g.append(c.dot(pt, color=INK, r=3.0))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=11.5))
    g.append(c.dot(E, color=GRAY, r=3.0))
    g.append(c.label(E, "E", dx_px=-12, dy_px=15, color=GRAY, size=11))
    g.append(c.dot(A, color=BLUE, r=3.6))
    g.append(c.label(A, "A", dx_px=-12, dy_px=-8, color=BLUE))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[0] + pw / 2, ys[1] + ph + 20, "(c) Step 4: Side-align Q, S (locate A + top ray)", color=INK, size=12, weight=600))

    # (d) Step 5: Cross-align A and E in both directions -> locate F, B, D
    c = Canvas("f2d", xs[1], ys[1], pw, ph, *HEX_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_rhombus_pqrs(c, line_color="#DCE2E8", line_width=0.95)
    # Show translucent ruler in one cross-alignment (+60 deg: A on upper edge, E on lower edge)
    g += c.ruler(A, ANG60, side=-1, width=1.0, t_neg=3.5, t_pos=3.5)
    g.append(c.line((0.0, -1.25), (0.0, 1.25), color=GRAY, width=1.3))
    g.append(c.line((-0.55, -1.0), (1.85, -1.0), color=GRAY, width=1.55))
    g.append(c.line((-0.55, 1.0), (1.85, 1.0), color=GRAY, width=1.55))
    # Four new lines from both cross-alignments of A and E
    g.append(c.infinite_line(A, ANG60, t_neg=1.55, t_pos=0.35, color=BLUE, width=2.2))  # AF
    g.append(c.infinite_line(E, ANG60, t_neg=0.35, t_pos=2.65, color=BLUE, width=2.2))  # EB
    g.append(c.infinite_line(A, -ANG60, t_neg=0.35, t_pos=2.65, color=BLUE, width=2.2))  # AD
    g.append(c.infinite_line(E, -ANG60, t_neg=1.55, t_pos=0.35, color=BLUE, width=2.2))  # EF
    # Vertices A, E, F, B, D
    g.append(c.dot(A, color=INK, r=3.2))
    g.append(c.label(A, "A", dx_px=-15, dy_px=-6, color=INK, size=11.5))
    g.append(c.dot(E, color=INK, r=3.2))
    g.append(c.label(E, "E", dx_px=-15, dy_px=14, color=INK, size=11.5))
    g.append(c.dot(F, color=BLUE, r=3.6))
    g.append(c.label(F, "F", dx_px=-14, dy_px=4, color=BLUE, size=12))
    g.append(c.dot(B, color=BLUE, r=3.6))
    g.append(c.label(B, "B", dx_px=14, dy_px=-6, color=BLUE, size=12))
    g.append(c.dot(D, color=BLUE, r=3.6))
    g.append(c.label(D, "D", dx_px=14, dy_px=14, color=BLUE, size=12))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[1] + pw / 2, ys[1] + ph + 20, "(d) Step 5: Cross-align A, E (locate F, B, D + diagonals)", color=INK, size=12, weight=600))

    save(
        "figure2.svg",
        "Hexagon construction steps 1 to 5: rhombus PQRS, points E and A, and cross-alignments",
        width,
        height,
        items,
        defs,
    )


# ---------------------------------------------------------------------------
# Figure 3: Steps 6-7 and completed regular hexagon ABCDEF (3 panels)
# ---------------------------------------------------------------------------

STEP67_BOX = (-1.38, 2.08, -1.42, 1.42)  # width 3.46, height 2.84


def draw_steps1to5_bg(c: Canvas, faint: str = "#DCE2E8", line_col: str = "#B4BDC6") -> list[str]:
    out = draw_rhombus_pqrs(c, line_color=faint, line_width=0.9)
    out.append(c.line((0.0, -1.25), (0.0, 1.25), color=line_col, width=1.1))
    out.append(c.line((-0.45, -1.0), (1.75, -1.0), color=line_col, width=1.3))
    out.append(c.line((-0.45, 1.0), (1.75, 1.0), color=line_col, width=1.3))
    out.append(c.infinite_line(A, ANG60, t_neg=1.50, t_pos=0.30, color=line_col, width=1.3))
    out.append(c.infinite_line(E, ANG60, t_neg=0.30, t_pos=2.60, color=line_col, width=1.3))
    out.append(c.infinite_line(A, -ANG60, t_neg=0.30, t_pos=2.60, color=line_col, width=1.3))
    out.append(c.infinite_line(E, -ANG60, t_neg=1.50, t_pos=0.30, color=line_col, width=1.3))
    return out


def figure3() -> None:
    width, height = 780, 272
    pw, ph = 240.0, 218.0
    xs = [15.0, 270.0, 525.0]
    py = 12.0

    defs: list[str] = []
    items: list[str] = []

    # (a) Step 6: Side-align AD on B side -> draws BC
    c = Canvas("f3a", xs[0], py, pw, ph, *STEP67_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g: list[str] = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_steps1to5_bg(c)
    # Ruler side-aligned to AD (-60 deg) on upper-right side (side=+1)
    g += c.ruler(A, -ANG60, side=1, width=1.0, t_neg=2.0, t_pos=4.0)
    # Highlight reference diagonal AD slightly darker
    g.append(c.line(A, D, color=GRAY, width=1.6))
    # New line along opposite edge passing through B and C
    g.append(c.infinite_line(B, -ANG60, t_neg=0.35, t_pos=1.65, color=BLUE, width=2.3))
    for pt, lbl, dx, dy, col in [
        (A, "A", -10, -8, INK),
        (B, "B", 6, -9, BLUE),
        (D, "D", 4, 15, INK),
        (E, "E", -10, 14, GRAY),
        (F, "F", -12, 4, GRAY),
    ]:
        g.append(c.dot(pt, color=col, r=3.0 if col != BLUE else 3.4))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=col, size=11))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[0] + pw / 2, py + ph + 22, "(a) Step 6: Side-align AD (draw BC)", color=INK, size=12, weight=600))

    # (b) Step 7: Side-align EB on D side -> draws DC, locates C
    c = Canvas("f3b", xs[1], py, pw, ph, *STEP67_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_steps1to5_bg(c)
    # Line from Step 6
    g.append(c.infinite_line(B, -ANG60, t_neg=0.35, t_pos=1.65, color=GRAY, width=1.6))
    # Ruler side-aligned to EB (+60 deg) on lower-right side (side=-1)
    g += c.ruler(E, ANG60, side=-1, width=1.0, t_neg=2.0, t_pos=4.0)
    # Highlight reference diagonal EB
    g.append(c.line(E, B, color=GRAY, width=1.6))
    # New line along opposite edge passing through D and C
    g.append(c.infinite_line(D, ANG60, t_neg=0.35, t_pos=1.65, color=BLUE, width=2.3))
    for pt, lbl, dx, dy, col in [
        (A, "A", -10, -8, GRAY),
        (B, "B", 6, -9, INK),
        (D, "D", 5, 15, BLUE),
        (E, "E", -10, 14, INK),
        (F, "F", -12, 4, GRAY),
        (C, "C", 13, 4, BLUE),
    ]:
        g.append(c.dot(pt, color=col, r=3.5 if col == BLUE else 2.9))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=col, size=11))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[1] + pw / 2, py + ph + 22, "(b) Step 7: Side-align EB (draw DC, mark C)", color=INK, size=12, weight=600))

    # (c) Completed regular hexagon ABCDEF
    c = Canvas("f3c", xs[2], py, pw, ph, *STEP67_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_steps1to5_bg(c, faint="#E3E8ED", line_col="#CFD6DE")
    g.append(c.infinite_line(B, -ANG60, t_neg=0.30, t_pos=1.55, color="#CFD6DE", width=1.1))
    g.append(c.infinite_line(D, ANG60, t_neg=0.30, t_pos=1.55, color="#CFD6DE", width=1.1))
    # Completed hexagon ABCDEF
    g.append(c.polygon([A, B, C, D, E, F], fill=BG_ORANGE, fill_opacity=0.82, stroke="none"))
    g.append(c.polygon([A, B, C, D, E, F], fill="none", stroke=ORANGE, stroke_width=2.5))
    for pt, lbl, dx, dy in [
        (A, "A", -9, -9),
        (B, "B", 8, -9),
        (C, "C", 13, 4),
        (D, "D", 8, 16),
        (E, "E", -9, 16),
        (F, "F", -13, 4),
    ]:
        g.append(c.dot(pt, color=ORANGE, r=3.5))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=11.5))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[2] + pw / 2, py + ph + 22, "(c) Regular hexagon ABCDEF", color=INK, size=12.5, weight=600))

    save(
        "figure3.svg",
        "Hexagon construction steps 6 and 7 and the completed regular hexagon ABCDEF",
        width,
        height,
        items,
        defs,
    )


if __name__ == "__main__":
    verify_geometry()
    figure1()
    figure2()
    figure3()
