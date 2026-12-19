#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate publication-quality figures for Note 0001 (Antimagic Graph Conjecture).

Every graph labeling rendered by this script is first verified mathematically
(bijection onto {1, ..., |E|} and pairwise distinct vertex sums, except for the
two intentional collision counterexamples K_2 and naive C_6). Figures are emitted
as vector-exact SVGs and rasterized at 2x Retina DPI via `rsvg-convert`.
"""

from __future__ import annotations

import math
import re
import subprocess
import tempfile
from pathlib import Path
from xml.sax.saxutils import escape

ROOT = Path(__file__).resolve().parents[2]
OUT_DIR = ROOT / "notes" / "0001"

FONT_SANS = "'Avenir Next', 'Helvetica Neue', Helvetica, Arial, sans-serif"

# Perceptual dark-luminance jewel palette (all stops guarantee high white-text contrast)
PALETTE_STOPS = [
    (0.00, (30, 58, 138)),   # #1E3A8A deep navy
    (0.25, (3, 105, 161)),   # #0369A1 ocean cobalt
    (0.50, (15, 118, 110)),  # #0F766E deep teal
    (0.78, (109, 40, 217)),  # #6D28D9 royal violet
    (1.00, (180, 83, 9)),    # #B45309 warm burnt amber
]

SUB_RE = re.compile(r"_\{([^}]+)\}")


def format_rich_runs(content: str, base_size: float) -> str:
    """Convert `_{sub}` markers into proper SVG <tspan> subscripts."""
    parts: list[str] = []
    last = 0
    sub_size = base_size * 0.74
    shift = base_size * 0.24
    pending_unshift = False
    for m in SUB_RE.finditer(content):
        before = content[last : m.start()]
        if before:
            if pending_unshift:
                parts.append(f'<tspan dy="{-shift:.2f}">{escape(before)}</tspan>')
                pending_unshift = False
            else:
                parts.append(escape(before))
        sub_txt = escape(m.group(1))
        dy = 0.0 if pending_unshift else shift
        parts.append(f'<tspan dy="{dy:.2f}" font-size="{sub_size:.1f}">{sub_txt}</tspan>')
        pending_unshift = True
        last = m.end()
    tail = content[last:]
    if tail:
        if pending_unshift:
            parts.append(f'<tspan dy="{-shift:.2f}">{escape(tail)}</tspan>')
        else:
            parts.append(escape(tail))
    return "".join(parts)


def lerp_color(t: float) -> str:
    t = max(0.0, min(1.0, t))
    for i in range(len(PALETTE_STOPS) - 1):
        t0, c0 = PALETTE_STOPS[i]
        t1, c1 = PALETTE_STOPS[i + 1]
        if t <= t1 + 1e-9:
            u = 0.0 if t1 == t0 else (t - t0) / (t1 - t0)
            r = round(c0[0] + u * (c1[0] - c0[0]))
            g = round(c0[1] + u * (c1[1] - c0[1]))
            b = round(c0[2] + u * (c1[2] - c0[2]))
            return f"#{r:02X}{g:02X}{b:02X}"
    r, g, b = PALETTE_STOPS[-1][1]
    return f"#{r:02X}{g:02X}{b:02X}"


def verify_labeling(
    num_vertices: int,
    edges: list[tuple[int, int]],
    labels: list[int],
    *,
    expect_antimagic: bool = True,
) -> list[int]:
    m = len(edges)
    assert len(labels) == m, f"Expected {m} labels, got {len(labels)}"
    assert sorted(labels) == list(range(1, m + 1)), f"Labels {labels} not a bijection onto 1..{m}"
    sums = [0] * num_vertices
    for (u, v), w in zip(edges, labels):
        assert 0 <= u < num_vertices and 0 <= v < num_vertices and u != v
        sums[u] += w
        sums[v] += w
    assert sum(sums) == m * (m + 1), "Handshaking identity violated"
    is_distinct = len(set(sums)) == num_vertices
    assert is_distinct == expect_antimagic, (
        f"Expected antimagic={expect_antimagic}, got sums={sums}"
    )
    return sums


class SvgBuilder:
    def __init__(self, width: int, height: int) -> None:
        self.width = width
        self.height = height
        self.defs: list[str] = [
            """<filter id="softShadow" x="-15%" y="-15%" width="130%" height="135%">
              <feDropShadow dx="0" dy="1.5" stdDeviation="2.0" flood-color="#0F172A" flood-opacity="0.10"/>
            </filter>"""
        ]
        self.items: list[str] = [
            f'<rect x="0" y="0" width="{width}" height="{height}" fill="#FFFFFF"/>'
        ]

    def add(self, raw: str) -> None:
        self.items.append(raw)

    def card(
        self,
        x: float,
        y: float,
        w: float,
        h: float,
        *,
        fill: str = "#F8FAFC",
        stroke: str = "#CBD5E1",
        rx: float = 14,
        stroke_dasharray: str | None = None,
    ) -> None:
        dash = f' stroke-dasharray="{stroke_dasharray}"' if stroke_dasharray else ""
        self.add(
            f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" '
            f'rx="{rx:.1f}" fill="{fill}" stroke="{stroke}" stroke-width="1.5"{dash}/>'
        )

    def text(
        self,
        x: float,
        y: float,
        content: str,
        *,
        size: float = 14,
        weight: int | str = 500,
        fill: str = "#0F172A",
        anchor: str = "middle",
        dominant_baseline: str = "alphabetic",
        italic: bool = False,
    ) -> None:
        style = " font-style='italic'" if italic else ""
        inner = format_rich_runs(content, size)
        self.add(
            f'<text xml:space="preserve" x="{x:.1f}" y="{y:.1f}" font-family="{FONT_SANS}" '
            f'font-size="{size:.1f}" font-weight="{weight}" fill="{fill}" '
            f'text-anchor="{anchor}" dominant-baseline="{dominant_baseline}"{style}>'
            f"{inner}</text>"
        )

    def line(
        self,
        x1: float,
        y1: float,
        x2: float,
        y2: float,
        *,
        stroke: str = "#64748B",
        width: float = 2.6,
        dash: str | None = None,
    ) -> None:
        d = f' stroke-dasharray="{dash}"' if dash else ""
        self.add(
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{stroke}" stroke-width="{width:.2f}" stroke-linecap="round"{d}/>'
        )

    def edge_badge(
        self,
        x: float,
        y: float,
        label: str,
        *,
        border: str = "#475569",
        fill: str = "#FFFFFF",
        text_color: str = "#0F172A",
        r: float = 11.5,
    ) -> None:
        w = max(2 * r, 15 + 6.5 * len(label))
        h = 2 * r
        rx = r
        self.add(
            f'<rect x="{x - w/2:.1f}" y="{y - h/2:.1f}" width="{w:.1f}" height="{h:.1f}" '
            f'rx="{rx:.1f}" fill="#FFFFFF" stroke="#FFFFFF" stroke-width="4.5"/>'
        )
        self.add(
            f'<rect x="{x - w/2:.1f}" y="{y - h/2:.1f}" width="{w:.1f}" height="{h:.1f}" '
            f'rx="{rx:.1f}" fill="{fill}" stroke="{border}" stroke-width="1.6"/>'
        )
        self.text(
            x,
            y + 0.5,
            label,
            size=12.0,
            weight=700,
            fill=text_color,
            anchor="middle",
            dominant_baseline="central",
        )

    def vertex_node(
        self,
        x: float,
        y: float,
        sum_val: int,
        *,
        color: str,
        r: float = 19.0,
        collision: bool = False,
    ) -> None:
        if collision:
            self.add(
                f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r + 6.5:.1f}" '
                f'fill="#FEE2E2" stroke="#EF4444" stroke-width="1.6" stroke-dasharray="3.5,2.5"/>'
            )
        self.add(
            f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r:.1f}" '
            f'fill="{color}" stroke="#FFFFFF" stroke-width="3.0" filter="url(#softShadow)"/>'
        )
        self.text(
            x,
            y + 0.5,
            str(sum_val),
            size=13.5 if r >= 18.5 else 12.2,
            weight=700,
            fill="#FFFFFF",
            anchor="middle",
            dominant_baseline="central",
        )

    def spectrum_strip(
        self,
        x: float,
        y: float,
        w: float,
        lo: int,
        hi: int,
        values: list[tuple[int, str]],
        *,
        collision_vals: set[int] | None = None,
        label: str = "Vertex sums s(v):",
    ) -> None:
        collision_vals = collision_vals or set()
        self.text(x, y, label, size=11.5, weight=600, fill="#475569", anchor="start", dominant_baseline="central")
        x0 = x + 112
        x1 = x + w - 10
        self.line(x0, y, x1, y, stroke="#CBD5E1", width=2.0)
        counts: dict[int, int] = {}
        for tick in range(lo, hi + 1):
            tx = x0 + (tick - lo) / max(1, hi - lo) * (x1 - x0)
            self.line(tx, y - 4, tx, y + 4, stroke="#94A3B8", width=1.2)
            self.text(tx, y + 14, str(tick), size=10.0, weight=500, fill="#64748B", dominant_baseline="central")
        for val, col in values:
            k = counts.get(val, 0)
            counts[val] = k + 1
            tx = x0 + (val - lo) / max(1, hi - lo) * (x1 - x0)
            ty = y - 8 * k if val in collision_vals else y
            c = "#DC2626" if val in collision_vals else col
            self.add(
                f'<circle cx="{tx:.1f}" cy="{ty:.1f}" r="5.5" fill="{c}" stroke="#FFFFFF" stroke-width="1.6"/>'
            )

    def render_png(self, out_path: Path) -> None:
        svg = (
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{self.width}" height="{self.height}" '
            f'viewBox="0 0 {self.width} {self.height}">\n'
            f"<defs>{''.join(self.defs)}</defs>\n"
            + "\n".join(self.items)
            + "\n</svg>\n"
        )
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile("w", suffix=".svg", delete=False) as fp:
            fp.write(svg)
            tmp_svg = Path(fp.name)
        try:
            subprocess.run(
                ["rsvg-convert", "-z", "2", "-o", str(out_path), str(tmp_svg)],
                check=True,
            )
        finally:
            tmp_svg.unlink(missing_ok=True)


# ---------------------------------------------------------------------------
# Figure 1: Small Graph Gallery & the K_2 Obstruction
# ---------------------------------------------------------------------------
def build_figure1() -> None:
    svg = SvgBuilder(960, 526)
    svg.text(
        480,
        28,
        "Antimagic Edge Labelings on Small Connected Graphs",
        size=18.5,
        weight=700,
        fill="#0F172A",
    )
    svg.text(
        480,
        49,
        "Edges carry a bijection ℓ : E → {1, …, m} (white pills); vertices show their incident sums s(v) = ∑ ℓ(e).",
        size=12.5,
        weight=500,
        fill="#475569",
    )

    # Panel A: K_2 (top-left)
    svg.card(18, 66, 454, 198, fill="#FFFBFB", stroke="#FECACA")
    svg.text(34, 90, "(a) Single edge K_{2} (m = 1) — Impossible", size=14.0, weight=700, fill="#991B1B", anchor="start")
    svg.text(456, 90, "Unique connected exception", size=11.5, weight=600, fill="#DC2626", anchor="end")
    k2_edges = [(0, 1)]
    k2_labels = [1]
    k2_sums = verify_labeling(2, k2_edges, k2_labels, expect_antimagic=False)
    k2_pts = [(165, 152), (325, 152)]
    svg.line(k2_pts[0][0], k2_pts[0][1], k2_pts[1][0], k2_pts[1][1], stroke="#EF4444", width=3.0)
    svg.edge_badge(245, 152, "1", border="#DC2626", text_color="#991B1B")
    for (px, py), s in zip(k2_pts, k2_sums):
        svg.vertex_node(px, py, s, color="#DC2626", collision=True)
    svg.text(245, 194, "Both endpoints share the sole edge: s(u) = s(v) = 1", size=11.5, weight=600, fill="#B91C1C")
    svg.spectrum_strip(34, 232, 422, 1, 4, [(1, "#DC2626"), (1, "#DC2626")], collision_vals={1})

    # Panel B: Path P_4 (top-right)
    svg.card(488, 66, 454, 198)
    svg.text(504, 90, "(b) Path P_{4} (m = 3) — Antimagic", size=14.0, weight=700, fill="#0F172A", anchor="start")
    svg.text(926, 90, "s(V) = {1, 2, 4, 5}", size=11.5, weight=600, fill="#0F766E", anchor="end")
    p4_edges = [(0, 1), (1, 2), (2, 3)]
    p4_labels = [1, 3, 2]
    p4_sums = verify_labeling(4, p4_edges, p4_labels)
    p4_pts = [(545, 154), (658, 154), (771, 154), (884, 154)]
    for (u, v), w in zip(p4_edges, p4_labels):
        svg.line(p4_pts[u][0], p4_pts[u][1], p4_pts[v][0], p4_pts[v][1])
        svg.edge_badge((p4_pts[u][0] + p4_pts[v][0]) / 2, p4_pts[u][1], str(w))
    p4_cols = [lerp_color((s - 1) / 4) for s in p4_sums]
    for (px, py), s, c in zip(p4_pts, p4_sums, p4_cols):
        svg.vertex_node(px, py, s, color=c)
    svg.spectrum_strip(504, 232, 422, 1, 6, list(zip(p4_sums, p4_cols)))

    # Panel C: Pentagon C_5 (bottom-left) — taller card with clear headroom below title!
    svg.card(18, 278, 454, 232)
    svg.text(34, 302, "(c) Odd cycle C_{5} (m = 5) — Antimagic", size=14.0, weight=700, fill="#0F172A", anchor="start")
    svg.text(456, 302, "s(V) = {3, 5, 6, 7, 9}", size=11.5, weight=600, fill="#0F766E", anchor="end")
    c5_edges = [(i, (i + 1) % 5) for i in range(5)]
    c5_labels = [1, 2, 3, 4, 5]
    c5_sums = verify_labeling(5, c5_edges, c5_labels)
    cx, cy, rad = 245, 389, 56
    c5_pts = [
        (cx + rad * math.cos(-math.pi / 2 + 2 * math.pi * i / 5), cy + rad * math.sin(-math.pi / 2 + 2 * math.pi * i / 5))
        for i in range(5)
    ]
    for u, v in c5_edges:
        svg.line(c5_pts[u][0], c5_pts[u][1], c5_pts[v][0], c5_pts[v][1])
    for (u, v), w in zip(c5_edges, c5_labels):
        mx = (c5_pts[u][0] + c5_pts[v][0]) / 2
        my = (c5_pts[u][1] + c5_pts[v][1]) / 2
        svg.edge_badge(mx, my, str(w), r=10.5)
    c5_cols = [lerp_color((s - 3) / 6) for s in c5_sums]
    for (px, py), s, c in zip(c5_pts, c5_sums, c5_cols):
        svg.vertex_node(px, py, s, color=c, r=16.5)
    svg.spectrum_strip(34, 480, 422, 2, 10, list(zip(c5_sums, c5_cols)))

    # Panel D: Planar K_4 (bottom-right)
    svg.card(488, 278, 454, 232)
    svg.text(504, 302, "(d) Complete graph K_{4} (m = 6) — Antimagic", size=14.0, weight=700, fill="#0F172A", anchor="start")
    svg.text(926, 302, "s(V) = {6, 10, 12, 14}", size=11.5, weight=600, fill="#0F766E", anchor="end")
    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    k4_labels = [1, 2, 3, 4, 5, 6]
    k4_sums = verify_labeling(4, k4_edges, k4_labels)
    k4_pts = [
        (715, 396),  # 0 center
        (715, 332),  # 1 top (well below title y=302)
        (606, 438),  # 2 bottom-left
        (824, 438),  # 3 bottom-right
    ]
    for u, v in k4_edges:
        svg.line(k4_pts[u][0], k4_pts[u][1], k4_pts[v][0], k4_pts[v][1])
    for (u, v), w in zip(k4_edges, k4_labels):
        t = 0.52 if u == 0 else 0.50
        mx = k4_pts[u][0] + t * (k4_pts[v][0] - k4_pts[u][0])
        my = k4_pts[u][1] + t * (k4_pts[v][1] - k4_pts[u][1])
        svg.edge_badge(mx, my, str(w), r=10.5)
    k4_cols = [lerp_color((s - 6) / 8) for s in k4_sums]
    for (px, py), s, c in zip(k4_pts, k4_sums, k4_cols):
        svg.vertex_node(px, py, s, color=c, r=16.5)
    svg.spectrum_strip(504, 480, 422, 5, 15, list(zip(k4_sums, k4_cols)))

    svg.render_png(OUT_DIR / "figure1.png")


# ---------------------------------------------------------------------------
# Figure 2: Hero Example — The Petersen Graph
# ---------------------------------------------------------------------------
def build_figure2() -> None:
    svg = SvgBuilder(960, 524)
    svg.text(
        480,
        28,
        "A Structured Antimagic Labeling of the Petersen Graph (n = 10, m = 15)",
        size=18.5,
        weight=700,
        fill="#0F172A",
    )
    svg.text(
        480,
        49,
        "Every vertex has degree 3, yet cyclic blocks {1..5}, {6..10}, {11..15} split the sums into {12..16} and {32..36}.",
        size=12.5,
        weight=500,
        fill="#475569",
    )

    svg.card(18, 66, 514, 440)
    svg.card(548, 66, 394, 440)

    edges = (
        [(i, (i + 1) % 5) for i in range(5)]
        + [(i, i + 5) for i in range(5)]
        + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    )
    labels = [1, 2, 3, 4, 5, 8, 9, 10, 6, 7, 11, 12, 13, 14, 15]
    sums = verify_labeling(10, edges, labels)

    cx, cy = 275, 296
    r_out, r_in = 180, 97
    pts: list[tuple[float, float]] = []
    for i in range(5):
        ang = -math.pi / 2 + 2 * math.pi * i / 5
        pts.append((cx + r_out * math.cos(ang), cy + r_out * math.sin(ang)))
    for i in range(5):
        ang = -math.pi / 2 + 2 * math.pi * i / 5
        pts.append((cx + r_in * math.cos(ang), cy + r_in * math.sin(ang)))

    svg.text(275, 90, "Outer rim: 1–5   •   Spokes: 6–10   •   Inner star: 11–15", size=12.5, weight=600, fill="#334155")

    tier_styles = [
        ("#3B82F6", "#EFF6FF", "#1D4ED8"),  # outer: blue
        ("#0D9488", "#F0FDFA", "#0F766E"),  # spokes: teal
        ("#7C3AED", "#F5F3FF", "#5B21B6"),  # inner: violet
    ]
    for idx, (u, v) in enumerate(edges):
        tier = idx // 5
        stroke_col = ["#64748B", "#0D9488", "#7C3AED"][tier]
        svg.line(pts[u][0], pts[u][1], pts[v][0], pts[v][1], stroke=stroke_col, width=2.6)

    for idx, ((u, v), w) in enumerate(zip(edges, labels)):
        tier = idx // 5
        border, fill, txt = tier_styles[tier]
        mx = (pts[u][0] + pts[v][0]) / 2
        my = (pts[u][1] + pts[v][1]) / 2
        svg.edge_badge(mx, my, str(w), border=border, fill=fill, text_color=txt, r=11.0)

    s_min, s_max = min(sums), max(sums)
    cols = [lerp_color((s - s_min) / (s_max - s_min)) for s in sums]
    for (px, py), s, c in zip(pts, sums, cols):
        svg.vertex_node(px, py, s, color=c, r=20.0)

    # Right card: Stacked horizontal decomposition
    svg.text(745, 92, "Vertex-Sum Decomposition", size=14.5, weight=700, fill="#0F172A")
    svg.text(745, 111, "Each vertex sum equals ℓ(e_{1}) + ℓ(e_{2}) + ℓ(e_{3})", size=11.5, weight=500, fill="#64748B")

    inc_labels: list[list[tuple[int, int]]] = [[] for _ in range(10)]
    for idx, ((u, v), w) in enumerate(zip(edges, labels)):
        tier = idx // 5
        inc_labels[u].append((w, tier))
        inc_labels[v].append((w, tier))

    order = sorted(range(10), key=lambda v: sums[v])
    bar_x0 = 602
    # Slightly pad narrow segments (+4.5 px base) while keeping total monotonic so "1" is crisp!
    svg.text(566, 138, "Outer pentagon vertices: s(v) ∈ {12, 13, 14, 15, 16}", size=11.5, weight=700, fill="#1E3A8A", anchor="start")
    for rank, v in enumerate(order):
        group_offset = 24 if rank >= 5 else 0
        if rank == 5:
            svg.text(
                566,
                148 + rank * 31 + 6,
                "Inner pentagram vertices: s(v) ∈ {32, 33, 34, 35, 36}",
                size=11.5,
                weight=700,
                fill="#7C2D12",
                anchor="start",
            )
        ry = 156 + rank * 30 + group_offset
        svg.add(f'<circle cx="578" cy="{ry:.1f}" r="11.5" fill="{cols[v]}"/>')
        svg.text(578, ry + 0.5, str(sums[v]), size=10.5, weight=700, fill="#FFFFFF", dominant_baseline="central")

        cur_x = bar_x0
        for w, tier in sorted(inc_labels[v]):
            seg_w = 5.5 + w * 6.8
            b_col, f_col, t_col = tier_styles[tier]
            svg.add(
                f'<rect x="{cur_x:.1f}" y="{ry - 9.5:.1f}" width="{seg_w - 1.5:.1f}" height="19" '
                f'rx="4" fill="{f_col}" stroke="{b_col}" stroke-width="1.3"/>'
            )
            svg.text(
                cur_x + (seg_w - 1.5) / 2,
                ry + 0.5,
                str(w),
                size=9.8,
                weight=700,
                fill=t_col,
                dominant_baseline="central",
            )
            cur_x += seg_w
        svg.text(
            cur_x + 6,
            ry + 0.5,
            f"= {sums[v]}",
            size=11.5,
            weight=700,
            fill="#0F172A",
            anchor="start",
            dominant_baseline="central",
        )

    svg.line(566, 468, 924, 468, stroke="#E2E8F0", width=1.5)
    svg.text(
        745,
        487,
        "Handshaking check: ∑ s(v) = 70 + 170 = 240 = 15 × 16",
        size=11.5,
        weight=600,
        fill="#334155",
    )

    svg.render_png(OUT_DIR / "figure2.png")


# ---------------------------------------------------------------------------
# Figure 3: Even-Cycle Parity Collision vs. Two-Strand Trail Interleaving
# ---------------------------------------------------------------------------
def build_figure3() -> None:
    svg = SvgBuilder(960, 446)
    svg.text(
        480,
        28,
        "Trail Labeling on Even Cycles: Parity Collision vs. Two-Strand Interleaving",
        size=18.5,
        weight=700,
        fill="#0F172A",
    )
    svg.text(
        480,
        49,
        "Sequential labels work on odd cycles, but collide on every even cycle C_{2k} unless odds and evens split across two arcs.",
        size=12.5,
        weight=500,
        fill="#475569",
    )

    c6_edges = [(i, (i + 1) % 6) for i in range(6)]

    # Left Card: Naive sequential labeling
    svg.card(18, 66, 454, 362, fill="#FFFBFB", stroke="#FECACA")
    svg.text(245, 92, "(a) Naive cyclic order on C_{6}: labels (1, 2, 3, 4, 5, 6)", size=14.0, weight=700, fill="#991B1B")
    naive_labels = [1, 2, 3, 4, 5, 6]
    naive_sums = verify_labeling(6, c6_edges, naive_labels, expect_antimagic=False)

    cx1, cy1, rad = 245, 224, 92
    pts1 = [
        (cx1 + rad * math.cos(-math.pi / 2 + 2 * math.pi * i / 6), cy1 + rad * math.sin(-math.pi / 2 + 2 * math.pi * i / 6))
        for i in range(6)
    ]
    for (u, v), _ in zip(c6_edges, naive_labels):
        is_col_edge = u in (2, 5)
        svg.line(
            pts1[u][0],
            pts1[u][1],
            pts1[v][0],
            pts1[v][1],
            stroke="#EF4444" if is_col_edge else "#64748B",
            width=3.0 if is_col_edge else 2.5,
        )
    for (u, v), w in zip(c6_edges, naive_labels):
        mx = (pts1[u][0] + pts1[v][0]) / 2
        my = (pts1[u][1] + pts1[v][1]) / 2
        svg.edge_badge(mx, my, str(w))

    svg.line(pts1[0][0], pts1[0][1], pts1[3][0], pts1[3][1], stroke="#EF4444", width=1.8, dash="5,4")
    svg.edge_badge(cx1, cy1, "7 = 7", border="#DC2626", fill="#FEF2F2", text_color="#991B1B", r=11.0)

    for (px, py), s in zip(pts1, naive_sums):
        coll = s == 7
        col = "#DC2626" if coll else "#475569"
        svg.vertex_node(px, py, s, color=col, r=19.0, collision=coll)

    svg.text(245, 360, "Top vertex: 6 + 1 = 7   •   Bottom vertex: 3 + 4 = 7", size=12.0, weight=700, fill="#B91C1C")
    svg.spectrum_strip(
        34,
        396,
        422,
        3,
        11,
        [(s, "#DC2626" if s == 7 else "#475569") for s in naive_sums],
        collision_vals={7},
    )

    # Right Card: Two-strand interleaved walk (1, 3, 5, 6, 4, 2)
    svg.card(488, 66, 454, 362)
    svg.text(715, 92, "(b) Two-strand interleaved walk: (1, 3, 5, 6, 4, 2)", size=14.0, weight=700, fill="#0F172A")
    good_labels = [1, 3, 5, 6, 4, 2]
    good_sums = verify_labeling(6, c6_edges, good_labels, expect_antimagic=True)

    cx2, cy2 = 715, 224
    pts2 = [
        (cx2 + rad * math.cos(-math.pi / 2 + 2 * math.pi * i / 6), cy2 + rad * math.sin(-math.pi / 2 + 2 * math.pi * i / 6))
        for i in range(6)
    ]
    for (u, v), w in zip(c6_edges, good_labels):
        odd_arc = w % 2 == 1
        svg.line(
            pts2[u][0],
            pts2[u][1],
            pts2[v][0],
            pts2[v][1],
            stroke="#0284C7" if odd_arc else "#7C3AED",
            width=2.8,
        )
    for (u, v), w in zip(c6_edges, good_labels):
        odd_arc = w % 2 == 1
        mx = (pts2[u][0] + pts2[v][0]) / 2
        my = (pts2[u][1] + pts2[v][1]) / 2
        svg.edge_badge(
            mx,
            my,
            str(w),
            border="#0284C7" if odd_arc else "#7C3AED",
            fill="#F0F9FF" if odd_arc else "#F5F3FF",
            text_color="#0369A1" if odd_arc else "#5B21B6",
        )

    svg.text(cx2 + 48, cy2, "odds", size=11.0, weight=700, fill="#0284C7")
    svg.text(cx2 - 48, cy2, "evens", size=11.0, weight=700, fill="#7C3AED")

    g_cols = [lerp_color((s - 3) / 8) for s in good_sums]
    for (px, py), s, c in zip(pts2, good_sums, g_cols):
        svg.vertex_node(px, py, s, color=c, r=19.0)

    svg.text(715, 360, "All 6 sums distinct: {3, 4, 6, 8, 10, 11}", size=12.0, weight=700, fill="#0F766E")
    svg.spectrum_strip(504, 396, 422, 3, 11, list(zip(good_sums, g_cols)))

    svg.render_png(OUT_DIR / "figure3.png")


# ---------------------------------------------------------------------------
# Figure 4: Why Trees Remain Open — Degree-2-Free Separation vs. Degree-2 Crowding
# ---------------------------------------------------------------------------
def build_figure4() -> None:
    svg = SvgBuilder(960, 506)
    svg.text(
        480,
        28,
        "Why Trees Remain Open: Degree-2-Free Separation vs. Degree-2 Crowding",
        size=18.5,
        weight=700,
        fill="#0F172A",
    )
    svg.text(
        480,
        49,
        "Both trees have n = 10 vertices and m = 9 edges, but chains of degree-2 vertices force leaf and internal sums to interleave.",
        size=12.2,
        weight=500,
        fill="#475569",
    )

    COL_LEAF = "#0284C7"   # cerulean (deg 1)
    COL_DEG2 = "#D97706"   # amber (deg 2)
    COL_HUB = "#4F46E5"    # indigo (deg >= 3)

    svg.add('<rect x="275" y="60" width="410" height="24" rx="12" fill="#F1F5F9" stroke="#CBD5E1" stroke-width="1"/>')
    svg.add(f'<circle cx="302" cy="72" r="6" fill="{COL_LEAF}"/>')
    svg.text(314, 72.5, "Leaf (deg 1)", size=11.0, weight=600, fill="#334155", anchor="start", dominant_baseline="central")
    svg.add(f'<circle cx="408" cy="72" r="6" fill="{COL_DEG2}"/>')
    svg.text(420, 72.5, "Path node (deg 2)", size=11.0, weight=600, fill="#334155", anchor="start", dominant_baseline="central")
    svg.add(f'<circle cx="546" cy="72" r="6" fill="{COL_HUB}"/>')
    svg.text(558, 72.5, "Branch hub (deg ≥ 3)", size=11.0, weight=600, fill="#334155", anchor="start", dominant_baseline="central")

    # Left Card: Degree-2-free tree
    svg.card(18, 94, 454, 396)
    svg.text(245, 118, "(a) No degree-2 vertices (Kaplan–Lev–Roditty 2009)", size=13.8, weight=700, fill="#0F172A")
    svg.text(245, 136, "Heavy internal edges push all branch sums cleanly above leaves", size=11.3, weight=500, fill="#64748B")

    t1_edges = [
        (0, 1), (1, 2),          # spine: labels 8, 9
        (0, 3), (0, 4),          # leaves on hub 0: labels 1, 2
        (1, 5), (1, 6),          # leaves on hub 1: labels 3, 4
        (2, 7), (2, 8), (2, 9),  # leaves on hub 2: labels 5, 6, 7
    ]
    t1_labels = [8, 9, 1, 2, 3, 4, 5, 6, 7]
    t1_sums = verify_labeling(10, t1_edges, t1_labels)

    t1_pts = [
        (134, 262),  # 0 left hub
        (232, 262),  # 1 mid hub
        (332, 262),  # 2 right hub
        (64, 188),   # 3 leaf
        (64, 336),   # 4 leaf
        (206, 174),  # 5 leaf
        (232, 350),  # 6 leaf
        (322, 172),  # 7 leaf
        (424, 262),  # 8 leaf (92px edge!)
        (366, 350),  # 9 leaf
    ]
    for (u, v), w in zip(t1_edges, t1_labels):
        is_spine = w >= 8
        svg.line(
            t1_pts[u][0],
            t1_pts[u][1],
            t1_pts[v][0],
            t1_pts[v][1],
            stroke="#4F46E5" if is_spine else "#64748B",
            width=3.2 if is_spine else 2.4,
        )
    for (px, py), s, c in zip(t1_pts, t1_sums, [COL_HUB] * 3 + [COL_LEAF] * 7):
        svg.vertex_node(px, py, s, color=c, r=17.0)
    for (u, v), w in zip(t1_edges, t1_labels):
        mx = (t1_pts[u][0] + t1_pts[v][0]) / 2
        my = (t1_pts[u][1] + t1_pts[v][1]) / 2
        svg.edge_badge(mx, my, str(w), r=10.0)

    t1_cols = [COL_HUB] * 3 + [COL_LEAF] * 7
    sx0, sx1, sy = 44, 448, 446
    svg.text(245, 410, "Clean gap separates leaves {1..7} from hubs {11, 24, 27}", size=11.5, weight=700, fill="#4338CA")
    svg.line(sx0, sy, sx1, sy, stroke="#CBD5E1", width=2.0)
    for tick in [1, 4, 7, 11, 15, 20, 24, 27]:
        tx = sx0 + (tick - 1) / 26 * (sx1 - sx0)
        svg.line(tx, sy - 4, tx, sy + 4, stroke="#94A3B8", width=1.2)
        svg.text(tx, sy + 15, str(tick), size=9.8, weight=500, fill="#64748B", dominant_baseline="central")
    for s, c in zip(t1_sums, t1_cols):
        tx = sx0 + (s - 1) / 26 * (sx1 - sx0)
        svg.add(f'<circle cx="{tx:.1f}" cy="{sy:.1f}" r="5.5" fill="{c}" stroke="#FFFFFF" stroke-width="1.5"/>')

    # Right Card: Subdivided Spider S_{3,3,3} with generous 66px edge spacing!
    svg.card(488, 94, 454, 396)
    svg.text(715, 118, "(b) Spider S_{3,3,3} with six degree-2 vertices", size=13.8, weight=700, fill="#0F172A")
    svg.text(715, 136, "Degree-1, degree-2, and degree-3 sums tightly interleave in [3, 17]", size=11.3, weight=500, fill="#64748B")

    t2_edges = [
        (0, 1), (1, 2), (2, 3),  # arm A (upper-left): 1, 2, 4
        (0, 4), (4, 5), (5, 6),  # arm B (right): 3, 5, 7
        (0, 7), (7, 8), (8, 9),  # arm C (lower-left): 6, 8, 9
    ]
    t2_labels = [1, 2, 4, 3, 5, 7, 6, 8, 9]
    t2_sums = verify_labeling(10, t2_edges, t2_labels)

    hx, hy = 690, 270
    t2_pts = [
        (hx, hy),
        # Upper-left arm (~65px per edge)
        (hx - 54, hy - 34),
        (hx - 108, hy - 68),
        (hx - 162, hy - 102),
        # Right horizontal arm (68px per edge)
        (hx + 68, hy),
        (hx + 136, hy),
        (hx + 204, hy),
        # Lower-left arm (~65px per edge)
        (hx - 54, hy + 34),
        (hx - 108, hy + 68),
        (hx - 162, hy + 102),
    ]

    for u, v in t2_edges:
        svg.line(t2_pts[u][0], t2_pts[u][1], t2_pts[v][0], t2_pts[v][1])

    t2_degs = [3, 2, 2, 1, 2, 2, 1, 2, 2, 1]
    t2_cols = [COL_HUB if d == 3 else (COL_DEG2 if d == 2 else COL_LEAF) for d in t2_degs]
    for (px, py), s, c in zip(t2_pts, t2_sums, t2_cols):
        svg.vertex_node(px, py, s, color=c, r=16.0)

    for (u, v), w in zip(t2_edges, t2_labels):
        mx = (t2_pts[u][0] + t2_pts[v][0]) / 2
        my = (t2_pts[u][1] + t2_pts[v][1]) / 2
        svg.edge_badge(mx, my, str(w), r=9.8)

    sx0, sx1, sy = 514, 918, 446
    svg.text(715, 410, "No degree gap: sums alternate deg 2, 1, 2, 1, 2, 1, 3, 2, 2, 2", size=11.5, weight=700, fill="#B45309")
    svg.line(sx0, sy, sx1, sy, stroke="#CBD5E1", width=2.0)
    for tick in range(2, 19, 2):
        tx = sx0 + (tick - 2) / 16 * (sx1 - sx0)
        svg.line(tx, sy - 4, tx, sy + 4, stroke="#94A3B8", width=1.2)
        svg.text(tx, sy + 15, str(tick), size=9.8, weight=500, fill="#64748B", dominant_baseline="central")
    for s, c in zip(t2_sums, t2_cols):
        tx = sx0 + (s - 2) / 16 * (sx1 - sx0)
        svg.add(f'<circle cx="{tx:.1f}" cy="{sy:.1f}" r="5.5" fill="{c}" stroke="#FFFFFF" stroke-width="1.5"/>')

    svg.render_png(OUT_DIR / "figure4.png")


# ---------------------------------------------------------------------------
# Figure 5: Landscape of Known Results & Open Frontier
# ---------------------------------------------------------------------------
def build_figure5() -> None:
    svg = SvgBuilder(960, 472)
    svg.text(
        480,
        28,
        "Status of the Hartsfield–Ringel Conjecture Across Graph Regimes",
        size=18.5,
        weight=700,
        fill="#0F172A",
    )
    svg.text(
        480,
        49,
        "Every graph above a constant average-degree threshold d_{0} is solved; the open frontier lies entirely in sparse irregular graphs.",
        size=12.3,
        weight=500,
        fill="#475569",
    )

    svg.card(18, 68, 924, 134, fill="#F8FAFC", stroke="#CBD5E1")
    svg.text(38, 91, "1. Global Density Thresholds (Arbitrary Graph Structure)", size=13.8, weight=700, fill="#0F172A", anchor="start")

    svg.add('<rect x="38" y="108" width="356" height="44" rx="8" fill="#FEF3C7" stroke="#F59E0B" stroke-width="1.5"/>')
    svg.text(216, 123, "Sparse Regime:  d_{avg}(G) < d_{0}", size=12.0, weight=700, fill="#92400E", dominant_baseline="central")
    svg.text(216, 141, "Solved for special families; OPEN in general", size=10.8, weight=600, fill="#B45309", dominant_baseline="central")

    svg.add('<rect x="404" y="108" width="260" height="44" rx="8" fill="#CCFBF1" stroke="#0D9488" stroke-width="1.5"/>')
    svg.text(534, 123, "Linear Size:  d_{avg}(G) ≥ d_{0}", size=12.0, weight=700, fill="#115E59", dominant_baseline="central")
    svg.text(534, 141, "PROVED — Eccles (2016)", size=10.8, weight=700, fill="#0F766E", dominant_baseline="central")

    svg.add('<rect x="670" y="108" width="252" height="44" rx="8" fill="#DBEAFE" stroke="#2563EB" stroke-width="1.5"/>')
    svg.text(796, 123, "Dense:  δ(G) ≥ c log n", size=12.0, weight=700, fill="#1E3A8A", dominant_baseline="central")
    svg.text(796, 141, "PROVED — Alon et al. (2004)", size=10.8, weight=700, fill="#1D4ED8", dominant_baseline="central")

    svg.line(38, 172, 922, 172, stroke="#64748B", width=1.8)
    for tx, lbl in [
        (46, "Trees (d_{avg} ≈ 2)"),
        (401, "Constant threshold d_{0}"),
        (667, "c log n"),
        (900, "Complete K_{n} (n − 1)"),
    ]:
        svg.line(tx, 167, tx, 177, stroke="#334155", width=1.8)
        anch = "start" if tx < 100 else ("end" if tx > 850 else "middle")
        svg.text(tx, 189, lbl, size=10.8, weight=600, fill="#475569", anchor=anch, dominant_baseline="central")

    svg.card(18, 216, 594, 238, fill="#F0FDF4", stroke="#86EFAC")
    svg.text(38, 240, "2. Solved Families Inside the Sparse Regime", size=14.0, weight=700, fill="#14532D", anchor="start")

    solved_cards = [
        (
            36,
            256,
            272,
            86,
            "All k-Regular Graphs (k ≥ 2)",
            "Odd k: Cranston–Liang–Zhu (2015)",
            "Even k: Bérczi et al. (2015); Chang et al. (2016)",
        ),
        (
            322,
            256,
            272,
            86,
            "Classical Structured Families",
            "Paths P_{n}, Cycles C_{n}, Wheels W_{n}, K_{n}",
            "Hartsfield & Ringel (1990)",
        ),
        (
            36,
            354,
            272,
            86,
            "Trees with ≤ 1 Degree-2 Vertex",
            "Kaplan–Lev–Roditty (2009);",
            "Liang–Wong–Zhu (2014)",
        ),
        (
            322,
            354,
            272,
            86,
            "All Caterpillars",
            "O(n log n) constructive labeling",
            "Lozano–Mora–Seara–Tey (2021)",
        ),
    ]
    for x, y, w, h, title, l1, l2 in solved_cards:
        svg.card(x, y, w, h, fill="#FFFFFF", stroke="#86EFAC", rx=10)
        svg.add(f'<circle cx="{x + 18}" cy="{y + 22}" r="6" fill="#16A34A"/>')
        svg.text(x + 31, y + 22.5, title, size=12.2, weight=700, fill="#14532D", anchor="start", dominant_baseline="central")
        svg.text(x + 18, y + 48, l1, size=11.0, weight=500, fill="#334155", anchor="start")
        svg.text(x + 18, y + 66, l2, size=11.0, weight=600, fill="#0F766E", anchor="start")

    svg.card(628, 216, 314, 238, fill="#FFFBEB", stroke="#F59E0B", stroke_dasharray="6,4")
    svg.text(648, 240, "3. The Open Frontier", size=14.0, weight=700, fill="#92400E", anchor="start")

    open_cards = [
        (
            646,
            256,
            278,
            86,
            "General Trees",
            "Trees with arbitrarily many vertices",
            "of degree 2 (spiders, lobsters, …)",
        ),
        (
            646,
            354,
            278,
            86,
            "Sparse Irregular Graphs",
            "Connected graphs with 2 ≤ d_{avg} < d_{0}",
            "lacking regularity or high-degree hubs",
        ),
    ]
    for x, y, w, h, title, l1, l2 in open_cards:
        svg.card(x, y, w, h, fill="#FFFFFF", stroke="#FCD34D", rx=10)
        svg.add(f'<circle cx="{x + 18}" cy="{y + 22}" r="6" fill="#D97706"/>')
        svg.text(x + 31, y + 22.5, title, size=12.2, weight=700, fill="#92400E", anchor="start", dominant_baseline="central")
        svg.text(x + 18, y + 48, l1, size=11.0, weight=500, fill="#475569", anchor="start")
        svg.text(x + 18, y + 66, l2, size=11.0, weight=500, fill="#475569", anchor="start")

    svg.render_png(OUT_DIR / "figure5.png")


def main() -> None:
    build_figure1()
    build_figure2()
    build_figure3()
    build_figure4()
    build_figure5()
    print(f"Generated figure1.png .. figure5.png in {OUT_DIR}")


if __name__ == "__main__":
    main()
