#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the SVG figures for Note 0015 (Regular Pentagon with a Two-Sided Ruler).

Figure 1: The three fundamental two-sided ruler operations: Side Align,
          Cross Align, and Rhombus.
Figure 2: Regular pentagon construction, Steps 1-5 (rhombus PQRS, diagonals,
          and points X, Y, Z).
Figure 3: Regular pentagon construction, Steps 6-7 (point J and rhombus YLJM).
Figure 4: Regular pentagon construction, Steps 8-10 (points K, N and the
          completed regular pentagon JKLMN).
"""

from __future__ import annotations

import math
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0015"

# Repo color palette
INK = "#24292F"
GRAY = "#57606A"
MUTED = "#8C959F"
FAINT = "#C6CFD8"
BORDER = "#D8DEE4"
BLUE = "#316DCA"
ORANGE = "#D96B27"
RED = "#CF222E"
GREEN = "#1A7F37"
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


def save(name: str, title: str, width: int, height: int, items: list[str], defs: list[str] | None = None) -> None:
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
        # Center world box in panel
        cx_w = 0.5 * (xmin + xmax)
        cy_w = 0.5 * (ymin + ymax)
        self.cx_p = px + 0.5 * pw
        self.cy_p = py + 0.5 * ph
        self.cx_w = cx_w
        self.cy_w = cy_w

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
        """Draw a translucent two-sided ruler of width `width` in world units.

        One edge passes through `p_on_edge` in direction `angle_rad`; the ruler
        body extends by `width` in the normal direction `side * (-sin, cos)`.
        """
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

    def dot(
        self,
        p: tuple[float, float],
        color: str = INK,
        r: float = 3.2,
        ring: bool = False,
    ) -> str:
        x, y = self.pt(*p)
        if ring:
            return (
                f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r:.1f}" '
                f'fill="#FFFFFF" stroke="{color}" stroke-width="1.8"/>'
            )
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
        d = f"M {pts[0][0]:.1f},{pts[0][1]:.1f} L {pts[1][0]:.1f},{pts[1][1]:.1f} L {pts[2][0]:.1f},{pts[2][1]:.1f}"
        return f'<path d="{d}" fill="none" stroke="{color}" stroke-width="1.2"/>'


# ---------------------------------------------------------------------------
# Exact pentagon construction geometry (unit ruler width = 1)
# ---------------------------------------------------------------------------

PHI = (1.0 + math.sqrt(5.0)) / 2.0
THETA = math.radians(18.0)
TAN18 = math.tan(THETA)
BETA = math.radians(22.0)  # Rhombus half-angle at P and R (acute angle 44 deg)

# Rhombus PQRS centered at O = (0, 0), diagonals horizontal (PR) & vertical (QS)
O = (0.0, 0.0)
P = (1.0 / (2.0 * math.sin(BETA)), 0.0)
R = (-1.0 / (2.0 * math.sin(BETA)), 0.0)
Q = (0.0, 1.0 / (2.0 * math.cos(BETA)))
S = (0.0, -1.0 / (2.0 * math.cos(BETA)))

# Steps 3-6 points
X = (-1.0, 0.0)
Y = (0.0, -1.0)
Z = (1.0, -1.0)
J = (1.0 + math.sqrt(5.0), -1.0)  # = (2 * PHI, -1)

# Step 7 rhombus YLJM
L = (PHI, -1.0 + PHI * TAN18)
M = (PHI, -1.0 - PHI * TAN18)

# Step 9 vertices K and N
K = (PHI + 1.0, -1.0 + (PHI + 1.0) * TAN18)
N = (PHI + 1.0, -1.0 - (PHI + 1.0) * TAN18)


def verify_geometry() -> None:
    """Assert exact regularity of pentagon JKLMN and unit ruler widths."""
    verts = [J, K, L, M, N]
    sides = [
        math.hypot(verts[(i + 1) % 5][0] - verts[i][0], verts[(i + 1) % 5][1] - verts[i][1])
        for i in range(5)
    ]
    expected = 1.0 / math.cos(THETA)
    for s in sides:
        assert abs(s - expected) < 1e-12, f"Side length mismatch: {s} vs {expected}"
    # Check interior angles = 108 deg
    for i in range(5):
        a = verts[(i - 1) % 5]
        b = verts[i]
        c = verts[(i + 1) % 5]
        u = (a[0] - b[0], a[1] - b[1])
        v = (c[0] - b[0], c[1] - b[1])
        cos_ang = (u[0] * v[0] + u[1] * v[1]) / (math.hypot(*u) * math.hypot(*v))
        ang = math.degrees(math.acos(cos_ang))
        assert abs(ang - 108.0) < 1e-10, f"Angle mismatch: {ang}"
    # Check ruler width between XZ and parallel line through J
    # Line XZ: x + 2y + 1 = 0 -> dist to J = |xJ + 2yJ + 1| / sqrt(5)
    d_xz_j = abs(J[0] + 2.0 * J[1] + 1.0) / math.sqrt(5.0)
    assert abs(d_xz_j - 1.0) < 1e-12, f"Step 6 width mismatch: {d_xz_j}"
    # Check cross-alignment width for Y and J at +/- 18 deg
    d_yj = math.hypot(J[0] - Y[0], J[1] - Y[1])
    assert abs(d_yj * math.sin(THETA) - 1.0) < 1e-12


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
    nx, ny = math.sin(ang), -math.cos(ang)  # downward unit normal (side=-1)
    # Ruler below the existing line
    g1 += c1.ruler(p_ref, ang, side=-1, width=1.0, t_neg=2.4, t_pos=2.4)
    # Existing line through A, B
    a_pt = (p_ref[0] - 0.85 * dx, p_ref[1] - 0.85 * dy)
    b_pt = (p_ref[0] + 0.85 * dx, p_ref[1] + 0.85 * dy)
    g1.append(c1.infinite_line(p_ref, ang, t_neg=2.3, t_pos=2.3, color=GRAY, width=1.6))
    # Newly drawn parallel line along opposite edge
    p_new = (p_ref[0] + nx, p_ref[1] + ny)
    g1.append(c1.infinite_line(p_new, ang, t_neg=2.3, t_pos=2.3, color=BLUE, width=2.3))
    # Ruler-width dimension indicator (perpendicular dashed segment labeled 1)
    w_top = (p_ref[0] + 0.12 * dx, p_ref[1] + 0.12 * dy)
    w_bot = (w_top[0] + nx, w_top[1] + ny)
    g1.append(c1.line(w_top, w_bot, color=RULER_STROKE, width=1.2, dash="3,3"))
    g1.append(c1.right_angle_mark(w_top, (dx, dy), (nx, ny), size_w=0.14, color=RULER_STROKE))
    w_mid = (0.5 * (w_top[0] + w_bot[0]), 0.5 * (w_top[1] + w_bot[1]))
    g1.append(c1.label(w_mid, "1", dx_px=11, dy_px=4, color=RULER_STROKE, size=11, weight=700, italic=False))
    # Dots and labels for A, B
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
    phi_c = math.asin(1.0 / d_ab)  # ~27.7 deg
    # Faint dashed mirrored cross-alignment (second direction)
    g2.append(c2.infinite_line(a2, -phi_c, t_neg=2.0, t_pos=3.2, color=MUTED, width=1.2, dash="4,3"))
    g2.append(c2.infinite_line(b2, -phi_c, t_neg=3.2, t_pos=2.0, color=MUTED, width=1.2, dash="4,3"))
    # Translucent ruler in primary cross-alignment: A on upper edge, B on lower edge
    g2 += c2.ruler(a2, phi_c, side=-1, width=1.0, t_neg=3.0, t_pos=5.0)
    # Dashed reference segment AB
    g2.append(c2.line(a2, b2, color=GRAY, width=1.2, dash="3,3"))
    # Newly drawn lines along both edges
    g2.append(c2.infinite_line(a2, phi_c, t_neg=3.0, t_pos=5.0, color=BLUE, width=2.2))
    g2.append(c2.infinite_line(b2, phi_c, t_neg=5.0, t_pos=3.0, color=BLUE, width=2.2))
    # Dots and labels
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
    # Rhombus vertices from two unit-width strips at +gam and -gam
    rx = 1.0 / (2.0 * math.sin(gam))
    ry = 1.0 / (2.0 * math.cos(gam))
    rp = (rx, 0.0)
    rq = (0.0, ry)
    rr = (-rx, 0.0)
    rs = (0.0, -ry)
    # Second strip shown as translucent ruler (angle -gam, passing through Q on upper edge)
    g3 += c3.ruler(rq, -gam, side=-1, width=1.0, t_neg=3.0, t_pos=3.0)
    # Shaded rhombus
    g3.append(c3.polygon([rp, rq, rr, rs], fill=BG_BLUE, fill_opacity=0.65, stroke="none"))
    # First pair of parallel lines (+gam)
    g3.append(c3.infinite_line(rq, gam, t_neg=3.0, t_pos=3.0, color=GRAY, width=1.6))
    g3.append(c3.infinite_line(rs, gam, t_neg=3.0, t_pos=3.0, color=GRAY, width=1.6))
    # Second pair of parallel lines (-gam)
    g3.append(c3.infinite_line(rq, -gam, t_neg=3.0, t_pos=3.0, color=BLUE, width=2.1))
    g3.append(c3.infinite_line(rs, -gam, t_neg=3.0, t_pos=3.0, color=BLUE, width=2.1))
    # Perpendicular diagonals
    g3.append(c3.line(rr, rp, color=ORANGE, width=1.5, dash="4,3"))
    g3.append(c3.line(rs, rq, color=ORANGE, width=1.5, dash="4,3"))
    g3.append(c3.right_angle_mark((0.0, 0.0), (1.0, 0.0), (0.0, 1.0), size_w=0.18, color=ORANGE))
    for v in (rp, rq, rr, rs):
        g3.append(c3.dot(v, color=INK, r=2.8))
    g3.append("</g>")
    items.extend(g3)
    items.append(text(xs[2] + pw / 2, py + ph + 24, "(c) Rhombus", color=INK, size=13, weight=600))

    save("figure1.svg", "Fundamental two-sided ruler operations: Side Align, Cross Align, and Rhombus", width, height, items, defs)


# ---------------------------------------------------------------------------
# Shared background helpers for the pentagon construction
# ---------------------------------------------------------------------------


def draw_rhombus_pqrs(c: Canvas, line_color: str = FAINT, line_width: float = 1.2, fill: bool = False) -> list[str]:
    out: list[str] = []
    if fill:
        out.append(c.polygon([P, Q, R, S], fill=BG_BLUE, fill_opacity=0.45, stroke="none"))
    # Four sides of rhombus extended slightly beyond vertices
    out.append(c.infinite_line(Q, BETA, t_neg=2.0, t_pos=0.55, color=line_color, width=line_width))
    out.append(c.infinite_line(S, BETA, t_neg=0.55, t_pos=2.0, color=line_color, width=line_width))
    out.append(c.infinite_line(Q, -BETA, t_neg=0.55, t_pos=2.0, color=line_color, width=line_width))
    out.append(c.infinite_line(S, -BETA, t_neg=2.0, t_pos=0.55, color=line_color, width=line_width))
    return out


# ---------------------------------------------------------------------------
# Figure 2: Steps 1-5 (2x2 grid)
# ---------------------------------------------------------------------------


def figure2() -> None:
    width, height = 760, 494
    pw, ph = 356.0, 206.0
    xs = [16.0, 388.0]
    ys = [12.0, 256.0]
    box = (-1.85, 1.85, -1.48, 0.92)  # width 3.70, height 2.40

    defs: list[str] = []
    items: list[str] = []

    # (a) Steps 1-2: Rhombus PQRS and diagonals
    c = Canvas("f2a", xs[0], ys[0], pw, ph, *box)
    defs.append(c.clip_def())
    items.append(c.frame())
    g: list[str] = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_rhombus_pqrs(c, line_color=GRAY, line_width=1.5, fill=True)
    # Diagonals PR and QS
    g.append(c.line((-1.75, 0.0), (1.75, 0.0), color=BLUE, width=2.2))
    g.append(c.line((0.0, -1.35), (0.0, 0.85), color=BLUE, width=2.2))
    g.append(c.right_angle_mark(O, (1.0, 0.0), (0.0, 1.0), size_w=0.14, color=BLUE))
    for pt, lbl, dx, dy in [
        (P, "P", 4, -10),
        (Q, "Q", 11, -5),
        (R, "R", -4, -10),
        (S, "S", 11, 13),
    ]:
        g.append(c.dot(pt, color=INK, r=3.0))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[0] + pw / 2, ys[0] + ph + 20, "(a) Steps 1–2: Rhombus PQRS and diagonals", color=INK, size=12.5, weight=600))

    # (b) Step 3: Side-align QS (R side) -> X on PR
    c = Canvas("f2b", xs[1], ys[0], pw, ph, *box)
    defs.append(c.clip_def())
    items.append(c.frame())
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_rhombus_pqrs(c, line_color=FAINT, line_width=1.1)
    # Ruler along QS on R side (x in [-1, 0])
    g += c.ruler((0.0, 0.0), math.pi / 2.0, side=1, width=1.0, t_neg=1.8, t_pos=1.2)
    # Diagonals
    g.append(c.line((-1.75, 0.0), (1.75, 0.0), color=GRAY, width=1.5))
    g.append(c.line((0.0, -1.35), (0.0, 0.85), color=GRAY, width=1.5))
    # New short vertical line at x = -1 locating X
    g.append(c.line((-1.0, -0.45), (-1.0, 0.45), color=BLUE, width=2.3))
    for pt, lbl, dx, dy in [(P, "P", 4, -10), (Q, "Q", 10, -4), (R, "R", -6, -10), (S, "S", 10, 12)]:
        g.append(c.dot(pt, color=MUTED, r=2.4))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=GRAY, size=11, weight=600))
    g.append(c.dot(X, color=BLUE, r=3.6))
    g.append(c.label(X, "X", dx_px=-12, dy_px=14, color=BLUE))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[1] + pw / 2, ys[0] + ph + 20, "(b) Step 3: Side-align QS to locate X", color=INK, size=12.5, weight=600))

    # (c) Step 4: Side-align PR (S side) -> long horizontal line through Y on QS
    c = Canvas("f2c", xs[0], ys[1], pw, ph, *box)
    defs.append(c.clip_def())
    items.append(c.frame())
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_rhombus_pqrs(c, line_color=FAINT, line_width=1.1)
    # Ruler along PR on S side (y in [-1, 0])
    g += c.ruler((0.0, 0.0), 0.0, side=-1, width=1.0, t_neg=3.0, t_pos=3.0)
    # Previous lines
    g.append(c.line((-1.75, 0.0), (1.75, 0.0), color=GRAY, width=1.5))
    g.append(c.line((0.0, -1.35), (0.0, 0.85), color=GRAY, width=1.5))
    g.append(c.line((-1.0, -0.45), (-1.0, 0.45), color=GRAY, width=1.4))
    # New long horizontal line y = -1
    g.append(c.line((-0.4, -1.0), (2.30, -1.0), color=BLUE, width=2.3))
    g.append(c.dot(X, color=GRAY, r=3.0))
    g.append(c.label(X, "X", dx_px=-12, dy_px=14, color=GRAY, size=11, weight=600))
    g.append(c.dot(Y, color=BLUE, r=3.6))
    g.append(c.label(Y, "Y", dx_px=-12, dy_px=15, color=BLUE))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[0] + pw / 2, ys[1] + ph + 20, "(c) Step 4: Side-align PR to locate Y", color=INK, size=12.5, weight=600))

    # (d) Step 5: Side-align QS (P side) -> Z on line through Y
    c = Canvas("f2d", xs[1], ys[1], pw, ph, *box)
    defs.append(c.clip_def())
    items.append(c.frame())
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_rhombus_pqrs(c, line_color=FAINT, line_width=1.1)
    # Ruler along QS on P side (x in [0, 1])
    g += c.ruler((0.0, 0.0), math.pi / 2.0, side=-1, width=1.0, t_neg=2.0, t_pos=2.0)
    # Previous lines
    g.append(c.line((-1.75, 0.0), (1.75, 0.0), color=GRAY, width=1.5))
    g.append(c.line((0.0, -1.35), (0.0, 0.85), color=GRAY, width=1.5))
    g.append(c.line((-1.0, -0.45), (-1.0, 0.45), color=GRAY, width=1.4))
    g.append(c.line((-0.4, -1.0), (2.30, -1.0), color=GRAY, width=1.6))
    # New short vertical line at x = 1 locating Z
    g.append(c.line((1.0, -1.35), (1.0, -0.60), color=BLUE, width=2.3))
    g.append(c.dot(X, color=GRAY, r=3.0))
    g.append(c.label(X, "X", dx_px=-12, dy_px=14, color=GRAY, size=11, weight=600))
    g.append(c.dot(Y, color=GRAY, r=3.0))
    g.append(c.label(Y, "Y", dx_px=-12, dy_px=15, color=GRAY, size=11, weight=600))
    g.append(c.dot(Z, color=BLUE, r=3.6))
    g.append(c.label(Z, "Z", dx_px=12, dy_px=15, color=BLUE))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[1] + pw / 2, ys[1] + ph + 20, "(d) Step 5: Side-align QS to locate Z", color=INK, size=12.5, weight=600))

    save("figure2.svg", "Pentagon construction steps 1 to 5: rhombus PQRS, diagonals, and points X, Y, Z", width, height, items, defs)


# ---------------------------------------------------------------------------
# Figure 3: Steps 6-7 (Side-by-side)
# ---------------------------------------------------------------------------

FULL_BOX = (-1.60, 3.65, -2.18, 0.88)  # width 5.25, height 3.06


def draw_steps1to5_bg(c: Canvas, color: str = FAINT, diag_color: str = "#B4BDC6") -> list[str]:
    out = draw_rhombus_pqrs(c, line_color=color, line_width=0.95)
    out.append(c.line((-1.55, 0.0), (1.55, 0.0), color=diag_color, width=1.15))
    out.append(c.line((0.0, -1.30), (0.0, 0.78), color=diag_color, width=1.15))
    out.append(c.line((-1.0, -0.35), (-1.0, 0.35), color=diag_color, width=1.1))
    out.append(c.line((-0.35, -1.0), (3.60, -1.0), color=diag_color, width=1.35))
    out.append(c.line((1.0, -1.28), (1.0, -0.68), color=diag_color, width=1.1))
    return out


def figure3() -> None:
    width, height = 780, 276
    pw, ph = 368.0, 224.0
    xs = [14.0, 398.0]
    py = 12.0

    defs: list[str] = []
    items: list[str] = []

    # (a) Step 6: Side-align X and Z (opposite Y) -> J on YZ
    c = Canvas("f3a", xs[0], py, pw, ph, *FULL_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g: list[str] = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_steps1to5_bg(c)
    # Ruler side-aligned to X(-1, 0) and Z(1, -1), on side opposite Y(0, -1)
    # Direction X -> Z is (2, -1); normal pointing to side opposite Y is (+1, +2)/sqrt(5) = side +1!
    ang_xz = math.atan2(Z[1] - X[1], Z[0] - X[0])
    g += c.ruler(X, ang_xz, side=1, width=1.0, t_neg=2.5, t_pos=7.0)
    # Faint guide along XZ to emphasize alignment of X and Z on ruler edge
    g.append(c.line(X, Z, color=RULER_STROKE, width=1.1, dash="3,3"))
    # Newly drawn short line along opposite edge meeting YZ at J
    g.append(c.infinite_line(J, ang_xz, t_neg=0.58, t_pos=0.55, color=BLUE, width=2.3))
    # Highlight X, Y, Z, J
    g.append(c.dot(X, color=INK, r=3.0))
    g.append(c.label(X, "X", dx_px=-10, dy_px=-9, color=INK, size=11.5))
    g.append(c.dot(Y, color=GRAY, r=2.8))
    g.append(c.label(Y, "Y", dx_px=-10, dy_px=13, color=GRAY, size=11))
    g.append(c.dot(Z, color=INK, r=3.0))
    g.append(c.label(Z, "Z", dx_px=0, dy_px=15, color=INK, size=11.5))
    g.append(c.dot(J, color=BLUE, r=3.6))
    g.append(c.label(J, "J", dx_px=12, dy_px=-9, color=BLUE, size=12))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[0] + pw / 2, py + ph + 22, "(a) Step 6: Side-align X and Z to locate J", color=INK, size=12.5, weight=600))

    # (b) Step 7: Cross-align Y and J in both directions -> rhombus YLJM (extend YL, YM)
    c = Canvas("f3b", xs[1], py, pw, ph, *FULL_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_steps1to5_bg(c)
    g.append(c.infinite_line(J, ang_xz, t_neg=0.45, t_pos=0.45, color=FAINT, width=1.1))
    # Show translucent ruler in one cross-alignment of Y and J (+18 deg: Y on top edge, J on bottom edge)
    g += c.ruler(Y, THETA, side=-1, width=1.0, t_neg=3.0, t_pos=5.5)
    # Subtle rhombus tint for YLJM
    g.append(c.polygon([Y, L, J, M], fill=BG_BLUE, fill_opacity=0.32, stroke="none"))
    # Four new lines from both cross-alignments:
    # Extended rays from Y through L and M (well past L and M so K and N lie on them!)
    g.append(c.infinite_line(Y, THETA, t_neg=0.25, t_pos=3.35, color=BLUE, width=2.2))
    g.append(c.infinite_line(Y, -THETA, t_neg=0.25, t_pos=3.35, color=BLUE, width=2.2))
    # Lines through J meeting them at L and M
    g.append(c.infinite_line(J, -THETA, t_neg=2.15, t_pos=0.35, color=BLUE, width=2.0))
    g.append(c.infinite_line(J, THETA, t_neg=2.15, t_pos=0.35, color=BLUE, width=2.0))
    # Points Y, J, L, M
    g.append(c.dot(Y, color=INK, r=3.0))
    g.append(c.label(Y, "Y", dx_px=-12, dy_px=14, color=INK, size=11.5))
    g.append(c.dot(J, color=INK, r=3.0))
    g.append(c.label(J, "J", dx_px=15, dy_px=4, color=INK, size=11.5))
    g.append(c.dot(L, color=BLUE, r=3.5))
    g.append(c.label(L, "L", dx_px=0, dy_px=-11, color=BLUE, size=12))
    g.append(c.dot(M, color=BLUE, r=3.5))
    g.append(c.label(M, "M", dx_px=0, dy_px=16, color=BLUE, size=12))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[1] + pw / 2, py + ph + 22, "(b) Step 7: Cross-align Y and J both ways", color=INK, size=12.5, weight=600))

    save("figure3.svg", "Pentagon construction steps 6 and 7: locating J and constructing rhombus YLJM", width, height, items, defs)


# ---------------------------------------------------------------------------
# Figure 4: Steps 8-10 (Side-by-side)
# ---------------------------------------------------------------------------


def figure4() -> None:
    width, height = 780, 276
    pw, ph = 368.0, 224.0
    xs = [14.0, 398.0]
    py = 12.0

    defs: list[str] = []
    items: list[str] = []
    ang_xz = math.atan2(Z[1] - X[1], Z[0] - X[0])

    # (a) Steps 8-9: Draw LM, side-align LM (J side) -> K on YL, N on YM
    c = Canvas("f4a", xs[0], py, pw, ph, *FULL_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g: list[str] = [f'<g clip-path="url(#{c.clip_id})">']
    g += draw_steps1to5_bg(c, color="#DCE2E8", diag_color="#CFD6DE")
    g.append(c.infinite_line(J, ang_xz, t_neg=0.45, t_pos=0.45, color="#DCE2E8", width=1.0))
    # Ruler side-aligned along LM on J side (x in [PHI, PHI + 1])
    g += c.ruler(L, math.pi / 2.0, side=-1, width=1.0, t_neg=3.0, t_pos=3.0)
    # Step 7 lines in gray
    g.append(c.infinite_line(Y, THETA, t_neg=0.25, t_pos=3.35, color=GRAY, width=1.45))
    g.append(c.infinite_line(Y, -THETA, t_neg=0.25, t_pos=3.35, color=GRAY, width=1.45))
    g.append(c.infinite_line(J, -THETA, t_neg=2.15, t_pos=0.30, color=MUTED, width=1.2))
    g.append(c.infinite_line(J, THETA, t_neg=2.15, t_pos=0.30, color=MUTED, width=1.2))
    # Step 8: line through L and M
    g.append(c.line((L[0], M[1] - 0.30), (L[0], L[1] + 0.30), color=BLUE, width=2.2))
    # Step 9: parallel line at x = PHI + 1 locating K and N
    g.append(c.line((K[0], N[1] - 0.25), (K[0], K[1] + 0.25), color=ORANGE, width=2.2))
    # Points
    for pt, lbl, dx, dy, col in [
        (Y, "Y", -12, 14, GRAY),
        (J, "J", 14, 4, INK),
        (L, "L", -10, -8, BLUE),
        (M, "M", -11, 15, BLUE),
        (K, "K", 11, -8, ORANGE),
        (N, "N", 12, 16, ORANGE),
    ]:
        r = 3.5 if col in (BLUE, ORANGE) else 2.8
        g.append(c.dot(pt, color=col, r=r))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=col, size=11.5))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[0] + pw / 2, py + ph + 22, "(a) Steps 8–9: Draw LM and side-align for K, N", color=INK, size=12.5, weight=600))

    # (b) Step 10: Draw JK and JN -> Regular pentagon JKLMN
    c = Canvas("f4b", xs[1], py, pw, ph, *FULL_BOX)
    defs.append(c.clip_def())
    items.append(c.frame())
    g = [f'<g clip-path="url(#{c.clip_id})">']
    # All construction lines faded neatly in background
    g += draw_steps1to5_bg(c, color="#E1E6EB", diag_color="#D3DAE1")
    g.append(c.infinite_line(J, ang_xz, t_neg=0.45, t_pos=0.45, color="#E1E6EB", width=1.0))
    g.append(c.infinite_line(Y, THETA, t_neg=0.25, t_pos=3.35, color="#C8D1DC", width=1.15))
    g.append(c.infinite_line(Y, -THETA, t_neg=0.25, t_pos=3.35, color="#C8D1DC", width=1.15))
    g.append(c.infinite_line(J, -THETA, t_neg=2.15, t_pos=0.25, color="#D3DAE1", width=1.05))
    g.append(c.infinite_line(J, THETA, t_neg=2.15, t_pos=0.25, color="#D3DAE1", width=1.05))
    g.append(c.line((L[0], M[1] - 0.25), (L[0], L[1] + 0.25), color="#C8D1DC", width=1.1))
    g.append(c.line((K[0], N[1] - 0.20), (K[0], K[1] + 0.20), color="#C8D1DC", width=1.1))
    # Completed regular pentagon JKLMN
    g.append(c.polygon([J, K, L, M, N], fill=BG_ORANGE, fill_opacity=0.82, stroke="none"))
    # Previously drawn sides KL, LM, MN in crisp orange, new sides JK, JN in bold blue (or uniform orange)
    # Using bold ORANGE for KL, LM, MN and bold BLUE for new segments JK, JN highlights Step 10 while showing the pentagon cleanly;
    # actually uniform bold ORANGE for the completed pentagon with dots makes its 5-fold regularity unmistakable.
    g.append(c.polygon([J, K, L, M, N], fill="none", stroke=ORANGE, stroke_width=2.5))
    for pt, lbl, dx, dy in [
        (J, "J", 13, 4),
        (K, "K", 4, -10),
        (L, "L", -10, -8),
        (M, "M", -11, 15),
        (N, "N", 4, 16),
    ]:
        g.append(c.dot(pt, color=ORANGE, r=3.6))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=12))
    g.append("</g>")
    items.extend(g)
    items.append(text(xs[1] + pw / 2, py + ph + 22, "(b) Step 10: Draw JK and JN to finish JKLMN", color=INK, size=12.5, weight=600))

    save("figure4.svg", "Pentagon construction steps 8 to 10: locating K and N and completing the regular pentagon JKLMN", width, height, items, defs)


if __name__ == "__main__":
    verify_geometry()
    figure1()
    figure2()
    figure3()
    figure4()
