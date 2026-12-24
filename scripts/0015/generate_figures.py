#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate all SVG figures for Note 0015 (Regular Polygons with a Two-Sided Ruler).

Figure 1: Fundamental operations — Side Align, Cross Align, and Rhombus.
Figure 2: Regular pentagon construction (2 x 5 grid, 10 steps).
Figure 3: Regular hexagon construction (2 x 4 grid, 8 steps).
Figure 4: Regular octagon construction (2 x 3 grid, 6 steps).

Three line lifetimes across Figures 2-4:
  1. Ephemeral tick (red): short pencil tick at a point only; line never drawn.
  2. Temporary line (dashed purple): drawn lightly for subsequent steps, then
     erased once no longer needed.
  3. Polygon side (solid blue / completed orange): permanent edge of the
     regular polygon.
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
PURPLE = "#7A4FD1"
RED = "#CF222E"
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


def legend_bar_3(cx: float, y: float) -> list[str]:
    """Centered three-item legend for the three line lifetimes."""
    items: list[str] = []
    x1 = cx - 320.0
    items.append(
        f'<line x1="{x1:.1f}" y1="{y:.1f}" x2="{x1 + 22:.1f}" y2="{y:.1f}" '
        f'stroke="{PURPLE}" stroke-width="1.3" stroke-dasharray="3,2" stroke-opacity="0.65"/>'
    )
    items.append(
        f'<line x1="{x1 + 8:.1f}" y1="{y - 6:.1f}" x2="{x1 + 14:.1f}" y2="{y + 6:.1f}" '
        f'stroke="{RED}" stroke-width="2.3" stroke-linecap="round"/>'
    )
    items.append(f'<circle cx="{x1 + 11:.1f}" cy="{y:.1f}" r="2.7" fill="{RED}"/>')
    items.append(
        text(x1 + 30, y + 4.0, "ephemeral tick (mark point only)", color=RED, size=11, weight=600, anchor="start")
    )

    x2 = cx - 72.0
    items.append(
        f'<line x1="{x2:.1f}" y1="{y:.1f}" x2="{x2 + 26:.1f}" y2="{y:.1f}" '
        f'stroke="{PURPLE}" stroke-width="1.9" stroke-dasharray="5,3" stroke-linecap="round"/>'
    )
    items.append(
        text(x2 + 34, y + 4.0, "temporary line (erase after)", color=PURPLE, size=11, weight=600, anchor="start")
    )

    x3 = cx + 174.0
    items.append(
        f'<line x1="{x3:.1f}" y1="{y:.1f}" x2="{x3 + 26:.1f}" y2="{y:.1f}" '
        f'stroke="{BLUE}" stroke-width="2.3" stroke-linecap="round"/>'
    )
    items.append(
        text(x3 + 34, y + 4.0, "polygon side (keep)", color=BLUE, size=11, weight=600, anchor="start")
    )
    return items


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

    def infinite_line(
        self,
        p: tuple[float, float],
        angle_rad: float,
        t_neg: float = 10.0,
        t_pos: float = 10.0,
        **kwargs,
    ) -> str:
        dx, dy = math.cos(angle_rad), math.sin(angle_rad)
        p1 = (p[0] - t_neg * dx, p[1] - t_neg * dy)
        p2 = (p[0] + t_pos * dx, p[1] + t_pos * dy)
        return self.line(p1, p2, **kwargs)

    def arrow_head(
        self,
        tip: tuple[float, float],
        angle_rad: float,
        color: str = PURPLE,
        size_px: float = 7.0,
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
            f'<path d="{d}" fill="none" stroke="{color}" stroke-width="1.9" '
            f'stroke-linecap="round" stroke-linejoin="round"/>'
        )

    def ray(
        self,
        p: tuple[float, float],
        angle_rad: float,
        t_neg: float,
        t_pos: float,
        color: str = PURPLE,
        width: float = 2.0,
        dash: str | None = "5,3",
    ) -> list[str]:
        dx, dy = math.cos(angle_rad), math.sin(angle_rad)
        p1 = (p[0] - t_neg * dx, p[1] - t_neg * dy)
        p2 = (p[0] + t_pos * dx, p[1] + t_pos * dy)
        return [
            self.line(p1, p2, color=color, width=width, dash=dash),
            self.arrow_head(p2, angle_rad, color=color),
        ]

    def tick_mark(
        self,
        p: tuple[float, float],
        angle_rad: float,
        half_len_px: float = 10.0,
        color: str = RED,
        width: float = 2.35,
        dot_r: float = 3.4,
    ) -> list[str]:
        cx, cy = self.pt(*p)
        dx, dy = math.cos(angle_rad), -math.sin(angle_rad)
        x1, y1 = cx - half_len_px * dx, cy - half_len_px * dy
        x2, y2 = cx + half_len_px * dx, cy + half_len_px * dy
        return [
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{color}" stroke-width="{width:.2f}" stroke-linecap="round"/>',
            f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{dot_r:.1f}" fill="{color}"/>',
        ]

    def polygon(
        self,
        pts: list[tuple[float, float]],
        fill: str = "none",
        fill_opacity: float = 1.0,
        stroke: str = "none",
        stroke_width: float = 1.5,
        dash: str | None = None,
    ) -> str:
        coords = " ".join(f"{self.pt(x, y)[0]:.1f},{self.pt(x, y)[1]:.1f}" for x, y in pts)
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        return (
            f'<polygon points="{coords}" fill="{fill}" fill-opacity="{fill_opacity:.2f}" '
            f'stroke="{stroke}" stroke-width="{stroke_width:.2f}" stroke-linejoin="round"{extra}/>'
        )

    def ruler(
        self,
        p_on_edge: tuple[float, float],
        angle_rad: float,
        side: int = 1,
        width: float = 1.0,
        t_neg: float = 8.0,
        t_pos: float = 8.0,
        fill_opacity: float = 0.48,
    ) -> list[str]:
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
# Figure 2: Regular Pentagon (2 x 5 grid, 10 captioned panels)
# ---------------------------------------------------------------------------


def figure2_pentagon() -> None:
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    theta = math.radians(18.0)
    tan18 = math.tan(theta)
    beta = math.radians(22.0)

    O = (0.0, 0.0)
    P = (1.0 / (2.0 * math.sin(beta)), 0.0)
    R = (-1.0 / (2.0 * math.sin(beta)), 0.0)
    Q = (0.0, 1.0 / (2.0 * math.cos(beta)))
    S = (0.0, -1.0 / (2.0 * math.cos(beta)))
    X = (-1.0, 0.0)
    Y = (0.0, -1.0)
    Z = (1.0, -1.0)
    J = (1.0 + math.sqrt(5.0), -1.0)
    L = (phi, -1.0 + phi * tan18)
    M = (phi, -1.0 - phi * tan18)
    K = (phi + 1.0, -1.0 + (phi + 1.0) * tan18)
    N = (phi + 1.0, -1.0 - (phi + 1.0) * tan18)
    ang_xz = math.atan2(Z[1] - X[1], Z[0] - X[0])

    # Verify pentagon regularity
    verts = [J, K, L, M, N]
    exp_s = 1.0 / math.cos(theta)
    for i in range(5):
        s = math.hypot(verts[(i + 1) % 5][0] - verts[i][0], verts[(i + 1) % 5][1] - verts[i][1])
        assert abs(s - exp_s) < 1e-12
    assert abs(abs(J[0] + 2.0 * J[1] + 1.0) / math.sqrt(5.0) - 1.0) < 1e-12

    width = 760
    pw, ph = 356.0, 196.0
    xs = [16.0, 388.0]
    row_stride = 236.0
    y0 = 36.0
    ys = [y0 + i * row_stride for i in range(5)]
    height = int(y0 + 5 * row_stride + 4)

    box_sm = (-1.85, 1.85, -1.42, 0.88)
    box_lg = (-1.55, 3.65, -2.14, 0.82)

    defs: list[str] = []
    items: list[str] = legend_bar_3(width / 2.0, 16.0)

    def add_panel(row: int, col: int, pid: str, box: tuple[float, float, float, float], cap: str):
        c = Canvas(pid, xs[col], ys[row], pw, ph, *box)
        defs.append(c.clip_def())
        items.append(c.frame())
        items.append(text(xs[col] + pw / 2, ys[row] + ph + 20, cap, color=INK, size=11.8, weight=600))
        return c

    # Panel 1: Mark rhombus vertices P, Q, R, S (temporary strip + ephemeral ticks)
    c = add_panel(0, 0, "p1", box_sm, "1. Draw temporary strip, rotate ruler, tick P, Q, R, S")
    g: list[str] = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(Q, -beta, side=-1, width=1.0, t_neg=4.0, t_pos=4.0)
    g.append(c.infinite_line(Q, beta, t_neg=2.0, t_pos=0.65, color=PURPLE, width=1.75, dash="5,3"))
    g.append(c.infinite_line(S, beta, t_neg=0.65, t_pos=2.0, color=PURPLE, width=1.75, dash="5,3"))
    for pt in (P, Q, R, S):
        g += c.tick_mark(pt, -beta, half_len_px=9.5, color=RED, width=2.3, dot_r=3.3)
    g.append(c.label(P, "P", dx_px=6, dy_px=-11, color=RED, size=11.5))
    g.append(c.label(Q, "Q", dx_px=0, dy_px=-11, color=RED, size=11.5))
    g.append(c.label(R, "R", dx_px=-6, dy_px=15, color=RED, size=11.5))
    g.append(c.label(S, "S", dx_px=0, dy_px=15, color=RED, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 2: Erase strip, draw temporary perpendicular diagonals PR and QS
    c = add_panel(0, 1, "p2", box_sm, "2. Erase strip; draw temporary diagonals PR and QS")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g.append(c.line((-1.75, 0.0), (1.75, 0.0), color=PURPLE, width=2.0, dash="5,3"))
    g.append(c.line((0.0, -1.32), (0.0, 0.80), color=PURPLE, width=2.0, dash="5,3"))
    g.append(c.right_angle_mark(O, (1.0, 0.0), (0.0, 1.0), size_w=0.14, color=PURPLE))
    for pt, lbl, dx, dy in [(P, "P", 0, -11), (Q, "Q", 11, -3), (R, "R", 0, -11), (S, "S", 11, 11)]:
        g.append(c.dot(pt, color=INK, r=3.0))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 3: Side-align QS (R side) -> ephemeral tick at X on PR
    c = add_panel(1, 0, "p3", box_sm, "3. Side-align QS (R side): tick X on PR")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(O, math.pi / 2.0, side=1, width=1.0, t_neg=2.0, t_pos=2.0)
    g.append(c.line((-1.75, 0.0), (1.75, 0.0), color=PURPLE, width=1.6, dash="5,3"))
    g.append(c.line((0.0, -1.32), (0.0, 0.80), color=PURPLE, width=1.6, dash="5,3"))
    g += c.tick_mark(X, math.pi / 2.0, half_len_px=10.5, color=RED, width=2.35, dot_r=3.4)
    for pt, lbl, dx, dy in [(P, "P", 0, -11), (Q, "Q", 11, -3), (R, "R", -6, -11), (S, "S", 11, 11)]:
        g.append(c.dot(pt, color=MUTED, r=2.3))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=GRAY, size=10.5))
    g.append(c.label(X, "X", dx_px=-12, dy_px=14, color=RED, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 4: Side-align PR (S side) -> mark Y on QS and draw temporary ray right
    c = add_panel(1, 1, "p4", box_sm, "4. Side-align PR (S side): mark Y + draw ray right")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(O, 0.0, side=-1, width=1.0, t_neg=3.0, t_pos=3.0)
    g.append(c.line((-1.75, 0.0), (1.75, 0.0), color=PURPLE, width=1.6, dash="5,3"))
    g.append(c.line((0.0, -1.32), (0.0, 0.80), color=PURPLE, width=1.6, dash="5,3"))
    g += c.ray(Y, 0.0, t_neg=0.35, t_pos=1.95, color=PURPLE, width=2.1, dash="5,3")
    g.append(c.dot(X, color=INK, r=3.0))
    g.append(c.label(X, "X", dx_px=-11, dy_px=-9, color=INK, size=11))
    g.append(c.dot(Y, color=PURPLE, r=3.5))
    g.append(c.label(Y, "Y", dx_px=-12, dy_px=15, color=PURPLE, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 5: Side-align QS (P side) -> ephemeral tick at Z on ray from Step 4
    c = add_panel(2, 0, "p5", box_sm, "5. Side-align QS (P side): tick Z on ray")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(O, math.pi / 2.0, side=-1, width=1.0, t_neg=2.0, t_pos=2.0)
    g.append(c.line((-1.75, 0.0), (1.75, 0.0), color=PURPLE, width=1.5, dash="5,3"))
    g.append(c.line((0.0, -1.32), (0.0, 0.80), color=PURPLE, width=1.5, dash="5,3"))
    g.append(c.line((-0.35, -1.0), (2.25, -1.0), color=PURPLE, width=1.7, dash="5,3"))
    g += c.tick_mark(Z, math.pi / 2.0, half_len_px=10.5, color=RED, width=2.35, dot_r=3.4)
    g.append(c.dot(X, color=INK, r=3.0))
    g.append(c.label(X, "X", dx_px=-11, dy_px=-9, color=INK, size=11))
    g.append(c.dot(Y, color=INK, r=3.0))
    g.append(c.label(Y, "Y", dx_px=-12, dy_px=15, color=INK, size=11))
    g.append(c.label(Z, "Z", dx_px=12, dy_px=15, color=RED, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 6: Side-align X, Z (opposite Y) -> ephemeral tick at J on ray YZ
    c = add_panel(2, 1, "p6", box_lg, "6. Side-align X, Z (opposite Y): tick J on ray")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(X, ang_xz, side=1, width=1.0, t_neg=2.5, t_pos=7.0)
    g.append(c.line((-1.45, 0.0), (1.45, 0.0), color=FAINT, width=1.0, dash="4,3"))
    g.append(c.line((0.0, -1.25), (0.0, 0.72), color=FAINT, width=1.0, dash="4,3"))
    g.append(c.line((-0.30, -1.0), (3.60, -1.0), color=PURPLE, width=1.6, dash="5,3"))
    g.append(c.line(X, Z, color=RULER_STROKE, width=1.0, dash="3,3"))
    g += c.tick_mark(J, ang_xz, half_len_px=10.5, color=RED, width=2.35, dot_r=3.5)
    g.append(c.dot(X, color=INK, r=3.0))
    g.append(c.label(X, "X", dx_px=-10, dy_px=-9, color=INK, size=11))
    g.append(c.dot(Y, color=GRAY, r=2.8))
    g.append(c.label(Y, "Y", dx_px=-10, dy_px=13, color=GRAY, size=11))
    g.append(c.dot(Z, color=INK, r=3.0))
    g.append(c.label(Z, "Z", dx_px=0, dy_px=15, color=INK, size=11))
    g.append(c.label(J, "J", dx_px=11, dy_px=-9, color=RED, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 7: Cross-align Y, J both ways -> extended purple rays YL, YM + locate L, M
    c = add_panel(3, 0, "p7", box_lg, "7. Cross-align Y, J both ways: extend rays, mark L, M")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    # Show ruler in 2nd cross-alignment (-18 deg: J on upper edge, Y on lower edge)
    g += c.ruler(Y, -theta, side=1, width=1.0, t_neg=3.0, t_pos=5.5)
    g.append(c.line((-0.30, -1.0), (3.55, -1.0), color=FAINT, width=1.0, dash="4,3"))
    # 1st cross-alignment (+18 deg): temporary extended ray YL + temporary segment JM
    g += c.ray(Y, theta, t_neg=0.20, t_pos=3.20, color=PURPLE, width=2.0, dash="5,3")
    g.append(c.infinite_line(J, theta, t_neg=2.05, t_pos=0.22, color=PURPLE, width=1.6, dash="5,3"))
    # 2nd cross-alignment (-18 deg): temporary extended ray YM (crosses JM at M) + ephemeral red tick at L!
    g += c.ray(Y, -theta, t_neg=0.20, t_pos=3.20, color=PURPLE, width=2.0, dash="5,3")
    g += c.tick_mark(L, -theta, half_len_px=10.5, color=RED, width=2.35, dot_r=3.5)
    g.append(c.dot(M, color=PURPLE, r=3.4))
    g.append(c.dot(Y, color=INK, r=3.0))
    g.append(c.label(Y, "Y", dx_px=-11, dy_px=13, color=INK, size=11))
    g.append(c.dot(J, color=INK, r=3.0))
    g.append(c.label(J, "J", dx_px=11, dy_px=-9, color=INK, size=11))
    g.append(c.label(L, "L", dx_px=0, dy_px=-11, color=RED, size=11.5))
    g.append(c.label(M, "M", dx_px=0, dy_px=16, color=PURPLE, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 8: Draw permanent blue pentagon side LM
    c = add_panel(3, 1, "p8", box_lg, "8. Draw permanent side LM")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g.append(c.infinite_line(Y, theta, t_neg=0.20, t_pos=3.25, color=PURPLE, width=1.55, dash="5,3"))
    g.append(c.infinite_line(Y, -theta, t_neg=0.20, t_pos=3.25, color=PURPLE, width=1.55, dash="5,3"))
    g.append(c.line(L, M, color=BLUE, width=2.45))
    g.append(c.dot(Y, color=GRAY, r=2.7))
    g.append(c.label(Y, "Y", dx_px=-11, dy_px=13, color=GRAY, size=10.5))
    g.append(c.dot(J, color=INK, r=3.0))
    g.append(c.label(J, "J", dx_px=11, dy_px=-9, color=INK, size=11))
    g.append(c.dot(L, color=BLUE, r=3.4))
    g.append(c.label(L, "L", dx_px=-10, dy_px=-8, color=BLUE, size=11.5))
    g.append(c.dot(M, color=BLUE, r=3.4))
    g.append(c.label(M, "M", dx_px=-10, dy_px=15, color=BLUE, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 9: Side-align LM (J side) -> ephemeral red ticks K and N on rays YL, YM
    c = add_panel(4, 0, "p9", box_lg, "9. Side-align LM (J side): tick K, N on rays")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(L, math.pi / 2.0, side=-1, width=1.0, t_neg=3.0, t_pos=3.0)
    g.append(c.infinite_line(Y, theta, t_neg=0.20, t_pos=3.25, color=PURPLE, width=1.55, dash="5,3"))
    g.append(c.infinite_line(Y, -theta, t_neg=0.20, t_pos=3.25, color=PURPLE, width=1.55, dash="5,3"))
    g.append(c.line(L, M, color=BLUE, width=2.3))
    g += c.tick_mark(K, math.pi / 2.0, half_len_px=10.0, color=RED, width=2.35, dot_r=3.5)
    g += c.tick_mark(N, math.pi / 2.0, half_len_px=10.0, color=RED, width=2.35, dot_r=3.5)
    g.append(c.dot(J, color=INK, r=3.0))
    g.append(c.label(J, "J", dx_px=11, dy_px=-9, color=INK, size=11))
    g.append(c.dot(L, color=BLUE, r=3.2))
    g.append(c.label(L, "L", dx_px=-10, dy_px=-8, color=BLUE, size=11))
    g.append(c.dot(M, color=BLUE, r=3.2))
    g.append(c.label(M, "M", dx_px=-10, dy_px=15, color=BLUE, size=11))
    g.append(c.label(K, "K", dx_px=12, dy_px=-8, color=RED, size=11.5))
    g.append(c.label(N, "N", dx_px=12, dy_px=15, color=RED, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 10: Draw JK, JN, trace KL, MN, erase temporary lines -> regular pentagon JKLMN
    c = add_panel(4, 1, "p10", box_lg, "10. Draw JK, JN; trace KL, MN; erase temporary")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g.append(c.infinite_line(Y, theta, t_neg=0.18, t_pos=3.20, color="#DCE2E8", width=1.0, dash="4,3"))
    g.append(c.infinite_line(Y, -theta, t_neg=0.18, t_pos=3.20, color="#DCE2E8", width=1.0, dash="4,3"))
    g.append(c.polygon(verts, fill=BG_ORANGE, fill_opacity=0.82, stroke="none"))
    g.append(c.polygon(verts, fill="none", stroke=ORANGE, stroke_width=2.5))
    for pt, lbl, dx, dy in [
        (J, "J", 13, 4),
        (K, "K", 4, -10),
        (L, "L", -10, -8),
        (M, "M", -11, 15),
        (N, "N", 4, 15),
    ]:
        g.append(c.dot(pt, color=ORANGE, r=3.5))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=11.5))
    g.append("</g>")
    items.extend(g)

    save(
        "figure2.svg",
        "Regular pentagon construction in 10 steps using a two-sided ruler",
        width,
        height,
        items,
        defs,
    )


# ---------------------------------------------------------------------------
# Figure 3: Regular Hexagon (2 x 4 grid, 8 captioned panels)
# ---------------------------------------------------------------------------


def figure3_hexagon() -> None:
    sqrt3 = math.sqrt(3.0)
    ang60 = math.radians(60.0)
    beta = math.radians(26.0)

    O = (0.0, 0.0)
    P = (0.0, 1.0 / (2.0 * math.cos(beta)))
    Q = (1.0 / (2.0 * math.sin(beta)), 0.0)
    R = (0.0, -1.0 / (2.0 * math.cos(beta)))
    S = (-1.0 / (2.0 * math.sin(beta)), 0.0)

    A = (0.0, 1.0)
    B = (2.0 / sqrt3, 1.0)
    C = (sqrt3, 0.0)
    D = (2.0 / sqrt3, -1.0)
    E = (0.0, -1.0)
    F = (-1.0 / sqrt3, 0.0)

    # Verify hexagon regularity
    verts = [A, B, C, D, E, F]
    exp_s = 2.0 / sqrt3
    for i in range(6):
        s = math.hypot(verts[(i + 1) % 6][0] - verts[i][0], verts[(i + 1) % 6][1] - verts[i][1])
        assert abs(s - exp_s) < 1e-12

    width = 760
    pw, ph = 356.0, 196.0
    xs = [16.0, 388.0]
    row_stride = 236.0
    y0 = 36.0
    ys = [y0 + i * row_stride for i in range(4)]
    height = int(y0 + 4 * row_stride + 4)

    box = (-1.50, 2.15, -1.36, 1.36)

    defs: list[str] = []
    items: list[str] = legend_bar_3(width / 2.0, 16.0)

    def add_panel(row: int, col: int, pid: str, cap: str):
        c = Canvas(pid, xs[col], ys[row], pw, ph, *box)
        defs.append(c.clip_def())
        items.append(c.frame())
        items.append(text(xs[col] + pw / 2, ys[row] + ph + 20, cap, color=INK, size=11.8, weight=600))
        return c

    # Panel 1: Mark rhombus vertices P, Q, R, S
    c = add_panel(0, 0, "h1", "1. Draw temporary strip, rotate ruler, tick P, Q, R, S")
    g: list[str] = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(P, -beta, side=-1, width=1.0, t_neg=4.0, t_pos=4.0)
    g.append(c.infinite_line(P, beta, t_neg=1.65, t_pos=0.55, color=PURPLE, width=1.75, dash="5,3"))
    g.append(c.infinite_line(R, beta, t_neg=0.55, t_pos=1.65, color=PURPLE, width=1.75, dash="5,3"))
    for pt in (P, Q, R, S):
        g += c.tick_mark(pt, -beta, half_len_px=9.5, color=RED, width=2.3, dot_r=3.3)
    g.append(c.label(P, "P", dx_px=0, dy_px=-11, color=RED, size=11.5))
    g.append(c.label(Q, "Q", dx_px=6, dy_px=-11, color=RED, size=11.5))
    g.append(c.label(R, "R", dx_px=0, dy_px=15, color=RED, size=11.5))
    g.append(c.label(S, "S", dx_px=-6, dy_px=15, color=RED, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 2: Erase strip, draw temporary diagonal PR
    c = add_panel(0, 1, "h2", "2. Erase strip; draw temporary diagonal PR")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g.append(c.line((0.0, -1.25), (0.0, 1.25), color=PURPLE, width=2.0, dash="5,3"))
    for pt, lbl, dx, dy in [(P, "P", 11, -3), (Q, "Q", 0, -11), (R, "R", 11, 11), (S, "S", 0, -11)]:
        g.append(c.dot(pt, color=INK, r=3.0))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 3: Side-align Q, S (R side) -> mark E + temporary bottom ray right
    c = add_panel(1, 0, "h3", "3. Side-align Q, S (R side): mark E + draw ray")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(O, 0.0, side=-1, width=1.0, t_neg=3.0, t_pos=3.5)
    g.append(c.line(S, Q, color=RULER_STROKE, width=1.0, dash="3,3"))
    g.append(c.line((0.0, -1.25), (0.0, 1.25), color=PURPLE, width=1.6, dash="5,3"))
    g += c.ray(E, 0.0, t_neg=0.45, t_pos=1.75, color=PURPLE, width=2.1, dash="5,3")
    for pt, lbl, dx, dy in [(Q, "Q", 4, -10), (S, "S", -4, -10)]:
        g.append(c.dot(pt, color=INK, r=3.0))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=11))
    g.append(c.dot(E, color=PURPLE, r=3.5))
    g.append(c.label(E, "E", dx_px=-12, dy_px=15, color=PURPLE, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 4: Side-align Q, S (P side) -> mark A + temporary top ray right
    c = add_panel(1, 1, "h4", "4. Side-align Q, S (P side): mark A + draw ray")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(O, 0.0, side=1, width=1.0, t_neg=3.0, t_pos=3.5)
    g.append(c.line(S, Q, color=RULER_STROKE, width=1.0, dash="3,3"))
    g.append(c.line((0.0, -1.25), (0.0, 1.25), color=PURPLE, width=1.6, dash="5,3"))
    g.append(c.line((-0.45, -1.0), (1.75, -1.0), color=PURPLE, width=1.6, dash="5,3"))
    g += c.ray(A, 0.0, t_neg=0.45, t_pos=1.75, color=PURPLE, width=2.1, dash="5,3")
    for pt, lbl, dx, dy in [(Q, "Q", 4, 15), (S, "S", -4, 15)]:
        g.append(c.dot(pt, color=INK, r=3.0))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=11))
    g.append(c.dot(E, color=INK, r=3.0))
    g.append(c.label(E, "E", dx_px=-12, dy_px=15, color=INK, size=11))
    g.append(c.dot(A, color=PURPLE, r=3.5))
    g.append(c.label(A, "A", dx_px=-12, dy_px=-8, color=PURPLE, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 5: Cross-align A, E both ways -> permanent sides AF, EF + temporary diagonals AD, EB
    c = add_panel(2, 0, "h5", "5. Cross-align A, E both ways: sides AF, EF + AD, EB")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(A, ang60, side=-1, width=1.0, t_neg=3.5, t_pos=3.5)
    g.append(c.line((0.0, -1.25), (0.0, 1.25), color=FAINT, width=1.0, dash="4,3"))
    g.append(c.line((-0.45, -1.0), (1.75, -1.0), color=PURPLE, width=1.55, dash="5,3"))
    g.append(c.line((-0.45, 1.0), (1.75, 1.0), color=PURPLE, width=1.55, dash="5,3"))
    # Permanent blue sides AF and EF
    g.append(c.line(A, F, color=BLUE, width=2.4))
    g.append(c.line(E, F, color=BLUE, width=2.4))
    # Temporary dashed purple alignment diagonals EB and AD
    g.append(c.infinite_line(E, ang60, t_neg=0.25, t_pos=2.55, color=PURPLE, width=1.95, dash="5,3"))
    g.append(c.infinite_line(A, -ang60, t_neg=0.25, t_pos=2.55, color=PURPLE, width=1.95, dash="5,3"))
    g.append(c.dot(A, color=INK, r=3.1))
    g.append(c.label(A, "A", dx_px=-14, dy_px=-6, color=INK, size=11))
    g.append(c.dot(E, color=INK, r=3.1))
    g.append(c.label(E, "E", dx_px=-14, dy_px=14, color=INK, size=11))
    g.append(c.dot(F, color=BLUE, r=3.5))
    g.append(c.label(F, "F", dx_px=-13, dy_px=4, color=BLUE, size=11.5))
    g.append(c.dot(B, color=PURPLE, r=3.4))
    g.append(c.label(B, "B", dx_px=13, dy_px=-6, color=PURPLE, size=11.5))
    g.append(c.dot(D, color=PURPLE, r=3.4))
    g.append(c.label(D, "D", dx_px=13, dy_px=14, color=PURPLE, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 6: Side-align AD (B side) -> draw permanent side BC
    c = add_panel(2, 1, "h6", "6. Side-align AD (B side): draw side BC")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(A, -ang60, side=1, width=1.0, t_neg=2.0, t_pos=4.0)
    g.append(c.line((-0.45, -1.0), (1.75, -1.0), color=PURPLE, width=1.45, dash="5,3"))
    g.append(c.line((-0.45, 1.0), (1.75, 1.0), color=PURPLE, width=1.45, dash="5,3"))
    g.append(c.line(A, F, color=BLUE, width=2.2))
    g.append(c.line(E, F, color=BLUE, width=2.2))
    g.append(c.line(E, B, color=PURPLE, width=1.45, dash="5,3"))
    g.append(c.line(A, D, color=PURPLE, width=1.8, dash="5,3"))
    # Permanent blue side ray BC
    g.append(c.infinite_line(B, -ang60, t_neg=0.15, t_pos=1.45, color=BLUE, width=2.45))
    for pt, lbl, dx, dy, col in [
        (A, "A", -12, -7, INK),
        (B, "B", 11, -7, BLUE),
        (D, "D", 11, 13, INK),
        (E, "E", -12, 14, GRAY),
        (F, "F", -12, 4, GRAY),
    ]:
        g.append(c.dot(pt, color=col, r=3.3 if col == BLUE else 2.9))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=col, size=11))
    g.append("</g>")
    items.extend(g)

    # Panel 7: Side-align EB (D side) -> draw permanent side DC, mark C
    c = add_panel(3, 0, "h7", "7. Side-align EB (D side): draw side DC, mark C")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(E, ang60, side=-1, width=1.0, t_neg=2.0, t_pos=4.0)
    g.append(c.line((-0.45, -1.0), (1.75, -1.0), color=PURPLE, width=1.45, dash="5,3"))
    g.append(c.line((-0.45, 1.0), (1.75, 1.0), color=PURPLE, width=1.45, dash="5,3"))
    g.append(c.line(A, F, color=BLUE, width=2.2))
    g.append(c.line(E, F, color=BLUE, width=2.2))
    g.append(c.line(B, C, color=BLUE, width=2.2))
    g.append(c.line(A, D, color=PURPLE, width=1.45, dash="5,3"))
    g.append(c.line(E, B, color=PURPLE, width=1.8, dash="5,3"))
    # Permanent blue side DC meeting BC at C
    g.append(c.line(D, C, color=BLUE, width=2.45))
    for pt, lbl, dx, dy, col in [
        (A, "A", -12, -7, GRAY),
        (B, "B", 9, -8, INK),
        (C, "C", 13, 4, BLUE),
        (D, "D", 10, 14, BLUE),
        (E, "E", -12, 14, INK),
        (F, "F", -12, 4, GRAY),
    ]:
        g.append(c.dot(pt, color=col, r=3.5 if col == BLUE else 2.8))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=col, size=11))
    g.append("</g>")
    items.extend(g)

    # Panel 8: Trace AB, ED and erase temporary lines -> regular hexagon ABCDEF
    c = add_panel(3, 1, "h8", "8. Trace AB, ED; erase temporary lines")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g.append(c.line(A, D, color="#DCE2E8", width=1.0, dash="4,3"))
    g.append(c.line(E, B, color="#DCE2E8", width=1.0, dash="4,3"))
    g.append(c.polygon(verts, fill=BG_ORANGE, fill_opacity=0.82, stroke="none"))
    g.append(c.polygon(verts, fill="none", stroke=ORANGE, stroke_width=2.5))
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

    save(
        "figure3.svg",
        "Regular hexagon construction in 8 steps using a two-sided ruler",
        width,
        height,
        items,
        defs,
    )


# ---------------------------------------------------------------------------
# Figure 4: Regular Octagon (2 x 3 grid, 6 captioned panels)
# ---------------------------------------------------------------------------


def figure4_octagon() -> None:
    sqrt2 = math.sqrt(2.0)
    k = sqrt2 - 1.0
    beta = math.radians(24.0)

    O = (0.0, 0.0)
    P = (1.0 / (2.0 * math.sin(beta)), 0.0)
    Q = (0.0, 1.0 / (2.0 * math.cos(beta)))
    R = (-1.0 / (2.0 * math.sin(beta)), 0.0)
    S = (0.0, -1.0 / (2.0 * math.cos(beta)))

    W, X, Y, Z = (1.0, 1.0), (1.0, -1.0), (-1.0, -1.0), (-1.0, 1.0)
    A, B = (-k, 1.0), (k, 1.0)
    C, D = (1.0, k), (1.0, -k)
    E, F = (k, -1.0), (-k, -1.0)
    G, H = (-1.0, -k), (-1.0, k)

    # Verify octagon regularity
    verts = [A, B, C, D, E, F, G, H]
    exp_s = 2.0 * k
    for i in range(8):
        s = math.hypot(verts[(i + 1) % 8][0] - verts[i][0], verts[(i + 1) % 8][1] - verts[i][1])
        assert abs(s - exp_s) < 1e-12

    width = 760
    pw, ph = 356.0, 196.0
    xs = [16.0, 388.0]
    row_stride = 236.0
    y0 = 36.0
    ys = [y0 + i * row_stride for i in range(3)]
    height = int(y0 + 3 * row_stride + 4)

    box_sq = (-1.75, 1.75, -1.32, 1.32)
    box_oct = (-1.65, 1.65, -1.28, 1.28)

    defs: list[str] = []
    items: list[str] = legend_bar_3(width / 2.0, 16.0)

    def add_panel(row: int, col: int, pid: str, box: tuple[float, float, float, float], cap: str):
        c = Canvas(pid, xs[col], ys[row], pw, ph, *box)
        defs.append(c.clip_def())
        items.append(c.frame())
        items.append(text(xs[col] + pw / 2, ys[row] + ph + 20, cap, color=INK, size=11.8, weight=600))
        return c

    # Panel 1: Mark rhombus vertices P, Q, R, S
    c = add_panel(0, 0, "o1", box_sq, "1. Draw temporary strip, rotate ruler, tick P, Q, R, S")
    g: list[str] = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(Q, -beta, side=-1, width=1.0, t_neg=4.0, t_pos=4.0)
    g.append(c.infinite_line(Q, beta, t_neg=1.9, t_pos=1.2, color=PURPLE, width=1.75, dash="5,3"))
    g.append(c.infinite_line(S, beta, t_neg=1.2, t_pos=1.9, color=PURPLE, width=1.75, dash="5,3"))
    for pt in (P, Q, R, S):
        g += c.tick_mark(pt, -beta, half_len_px=9.5, color=RED, width=2.3, dot_r=3.3)
    g.append(c.label(P, "P", dx_px=6, dy_px=-11, color=RED, size=11.5))
    g.append(c.label(Q, "Q", dx_px=0, dy_px=-11, color=RED, size=11.5))
    g.append(c.label(R, "R", dx_px=-6, dy_px=15, color=RED, size=11.5))
    g.append(c.label(S, "S", dx_px=0, dy_px=15, color=RED, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 2: Erase strip, side-align P, R both ways -> temporary horizontal lines
    c = add_panel(0, 1, "o2", box_sq, "2. Erase strip; side-align P, R both ways")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(O, 0.0, side=1, width=1.0, t_neg=4.0, t_pos=4.0)
    g.append(c.line(R, P, color=RULER_STROKE, width=1.0, dash="3,3"))
    g.append(c.line((-1.22, 1.0), (1.22, 1.0), color=PURPLE, width=1.95, dash="5,3"))
    g.append(c.line((-1.22, -1.0), (1.22, -1.0), color=PURPLE, width=1.95, dash="5,3"))
    for pt, lbl, dx, dy, col in [
        (P, "P", 6, 15, INK),
        (R, "R", -6, 15, INK),
        (Q, "Q", 0, -11, GRAY),
        (S, "S", 0, 15, GRAY),
    ]:
        g.append(c.dot(pt, color=col, r=3.1 if col == INK else 2.6))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=col, size=11))
    g.append("</g>")
    items.extend(g)

    # Panel 3: Side-align Q, S both ways -> temporary 2 x 2 square WXYZ
    c = add_panel(1, 0, "o3", box_sq, "3. Side-align Q, S both ways (square WXYZ)")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(O, math.pi / 2.0, side=-1, width=1.0, t_neg=4.0, t_pos=4.0)
    g.append(c.line(S, Q, color=RULER_STROKE, width=1.0, dash="3,3"))
    g.append(c.polygon([W, X, Y, Z], fill=BG_BLUE, fill_opacity=0.20, stroke="none"))
    g.append(c.line((-1.15, 1.0), (1.15, 1.0), color=PURPLE, width=1.7, dash="5,3"))
    g.append(c.line((-1.15, -1.0), (1.15, -1.0), color=PURPLE, width=1.7, dash="5,3"))
    g.append(c.line((-1.0, -1.15), (-1.0, 1.15), color=PURPLE, width=1.95, dash="5,3"))
    g.append(c.line((1.0, -1.15), (1.0, 1.15), color=PURPLE, width=1.95, dash="5,3"))
    for pt, lbl, dx, dy in [(Q, "Q", -11, -5), (S, "S", -11, 12)]:
        g.append(c.dot(pt, color=INK, r=3.0))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=11))
    for pt, lbl, dx, dy in [(W, "W", 12, -7), (X, "X", 12, 14), (Y, "Y", -12, 14), (Z, "Z", -12, -7)]:
        g.append(c.dot(pt, color=PURPLE, r=3.3))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=PURPLE, size=11.5))
    g.append("</g>")
    items.extend(g)

    # Panel 4: Side-align W, Y both ways -> permanent octagon sides HA and DE
    c = add_panel(1, 1, "o4", box_oct, "4. Side-align W, Y both ways (sides HA, DE)")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(O, math.radians(45.0), side=1, width=1.0, t_neg=3.0, t_pos=3.0)
    g.append(c.line(Y, W, color=RULER_STROKE, width=1.0, dash="3,3"))
    g.append(c.polygon([W, X, Y, Z], fill="none", stroke=PURPLE, stroke_width=1.6, dash="5,3"))
    g.append(c.line(H, A, color=BLUE, width=2.45))
    g.append(c.line(D, E, color=BLUE, width=2.45))
    for pt, lbl, dx, dy, col in [(W, "W", 12, -6, INK), (Y, "Y", -12, 13, INK), (X, "X", 12, 13, GRAY), (Z, "Z", -12, -6, GRAY)]:
        g.append(c.dot(pt, color=col, r=3.0 if col == INK else 2.5))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=col, size=11))
    for pt, lbl, dx, dy in [(A, "A", 0, -10), (H, "H", -12, 4), (D, "D", 12, 4), (E, "E", 0, 15)]:
        g.append(c.dot(pt, color=BLUE, r=3.3))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=BLUE, size=11))
    g.append("</g>")
    items.extend(g)

    # Panel 5: Side-align X, Z both ways -> permanent octagon sides BC and FG
    c = add_panel(2, 0, "o5", box_oct, "5. Side-align X, Z both ways (sides BC, FG)")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g += c.ruler(O, math.radians(-45.0), side=1, width=1.0, t_neg=3.0, t_pos=3.0)
    g.append(c.line(Z, X, color=RULER_STROKE, width=1.0, dash="3,3"))
    g.append(c.polygon([W, X, Y, Z], fill="none", stroke=PURPLE, stroke_width=1.6, dash="5,3"))
    g.append(c.line(H, A, color=BLUE, width=2.2))
    g.append(c.line(D, E, color=BLUE, width=2.2))
    g.append(c.line(B, C, color=BLUE, width=2.45))
    g.append(c.line(F, G, color=BLUE, width=2.45))
    for pt, lbl, dx, dy, col in [(X, "X", 12, 13, INK), (Z, "Z", -12, -6, INK), (W, "W", 12, -6, GRAY), (Y, "Y", -12, 13, GRAY)]:
        g.append(c.dot(pt, color=col, r=3.0 if col == INK else 2.5))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=col, size=11))
    for pt, lbl, dx, dy in [(B, "B", 0, -10), (C, "C", 12, 4), (F, "F", 0, 15), (G, "G", -12, 4)]:
        g.append(c.dot(pt, color=BLUE, r=3.3))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=BLUE, size=11))
    for pt in (A, H, D, E):
        g.append(c.dot(pt, color=BLUE, r=2.9))
    g.append("</g>")
    items.extend(g)

    # Panel 6: Trace AB, CD, EF, GH and erase temporary corners -> regular octagon ABCDEFGH
    c = add_panel(2, 1, "o6", box_oct, "6. Trace AB, CD, EF, GH; erase square corners")
    g = [f'<g clip-path="url(#{c.clip_id})">']
    g.append(c.polygon([W, X, Y, Z], fill="none", stroke="#D6DCE3", stroke_width=1.0, dash="4,3"))
    g.append(c.polygon(verts, fill=BG_ORANGE, fill_opacity=0.82, stroke="none"))
    g.append(c.polygon(verts, fill="none", stroke=ORANGE, stroke_width=2.5))
    for pt, lbl, dx, dy in [
        (A, "A", -4, -10),
        (B, "B", 4, -10),
        (C, "C", 12, -2),
        (D, "D", 12, 8),
        (E, "E", 4, 15),
        (F, "F", -4, 15),
        (G, "G", -13, 8),
        (H, "H", -13, -2),
    ]:
        g.append(c.dot(pt, color=ORANGE, r=3.4))
        g.append(c.label(pt, lbl, dx_px=dx, dy_px=dy, color=INK, size=11))
    g.append("</g>")
    items.extend(g)

    save(
        "figure4.svg",
        "Regular octagon construction in 6 steps using a two-sided ruler",
        width,
        height,
        items,
        defs,
    )


if __name__ == "__main__":
    figure1()
    figure2_pentagon()
    figure3_hexagon()
    figure4_octagon()
