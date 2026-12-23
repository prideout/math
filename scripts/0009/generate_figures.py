#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Generate the SVG figures for Note 0009.

Figure 1: The Jones polynomials of the two opening examples near t = -1.
Figures 2–4 keep their original filenames (figure1.svg to figure3.svg).
They show three closed four-braids, the fold and the oriented skein triple.

All figures use transparent undercrossing gaps and colors legible on both light
and dark GitHub themes.
"""

from __future__ import annotations

from pathlib import Path

OUT_DIR = Path(__file__).resolve().parents[2] / "notes" / "0009"

WIDTH = 800
BLUE = "#316DCA"
ORANGE = "#D96B27"
GRAY = "#6E7781"
STROKE_W = 3.4


def make_derivatives() -> None:
    """Compare a double and a triple zero of V - 1 on the same scales."""
    items = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {WIDTH} 265" '
        f'width="{WIDTH}" height="265" fill="none" stroke-linecap="round" '
        f'font-family="Helvetica,Arial,sans-serif" font-size="17">',
        '<title>Jones polynomials near minus one</title>',
        '<desc>At minus one the three-strand polynomial touches the line at '
        'one from below. The four-strand polynomial crosses the same line '
        'with a horizontal tangent.</desc>',
    ]
    for left, name, color in [(66, "J", BLUE), (461, "K", ORANGE)]:
        def label(x, y, text, anchor="middle", ink=GRAY):
            items.append(f'<text x="{x}" y="{y}" fill="{ink}" '
                         f'text-anchor="{anchor}">{text}</text>')

        items.append(f'<path d="M{left} 17 V223 H{left+310}" stroke="{GRAY}" '
                     'stroke-width="1.3"/>')
        items.append(f'<path d="M{left} 120 h310 M{left+155} 17 V223" '
                     f'stroke="{GRAY}" stroke-dasharray="5 5" opacity=".75"/>')
        for level, y in [("1.3", 30), ("1", 120), ("0.7", 210)]:
            items.append(f'<path d="M{left-5} {y} h5" stroke="{GRAY}"/>')
            label(left-11, y+6, level, "end")
        for tick, x in [("−1.08", left), ("−1", left+155), ("−0.92", left+310)]:
            items.append(f'<path d="M{x} 223 v5" stroke="{GRAY}"/>')
            label(x, 249, tick)
        label(left+233, 248, '<tspan font-style="italic">t</tspan>')
        label(left+24, 53, f'<tspan font-size="22" font-style="italic">V'
              f'<tspan dy="5" font-size="15">{name}</tspan>'
              '<tspan dy="-5">(t)</tspan></tspan>', "start", color)
        coords = []
        for i in range(161):
            t = -1 + (i - 80) / 1000
            difference = -(t**4 - 1) * (t**6 - 1)
            if name == "K":
                difference *= -t**-6 * (t - 1) * (t*t - t + 1) * (t**4 - 1)
            coords.append(f"{left + 310*i/160:.2f},{120-300*difference:.2f}")
        items.append(f'<polyline points="{" ".join(coords)}" stroke="{color}" '
                     'stroke-width="3.6" stroke-linejoin="round"/>')
        items.append(f'<circle cx="{left+155}" cy="120" r="4.4" fill="{color}"/>')
    items.append("</svg>")
    path = OUT_DIR / "derivatives.svg"
    path.write_text("\n".join(items) + "\n", encoding="utf-8")
    print(path)


def split_cubic(
    p0: tuple[float, float],
    p1: tuple[float, float],
    p2: tuple[float, float],
    p3: tuple[float, float],
    t: float,
) -> tuple[
    tuple[tuple[float, float], tuple[float, float], tuple[float, float], tuple[float, float]],
    tuple[tuple[float, float], tuple[float, float], tuple[float, float], tuple[float, float]],
]:
    """Split a cubic Bezier at parameter t via de Casteljau's algorithm."""

    def lerp(a: tuple[float, float], b: tuple[float, float]) -> tuple[float, float]:
        return (a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t)

    q0, q1, q2 = lerp(p0, p1), lerp(p1, p2), lerp(p2, p3)
    r0, r1 = lerp(q0, q1), lerp(q1, q2)
    s0 = lerp(r0, r1)
    return (p0, q0, r0, s0), (s0, r1, q2, p3)


def cubic_path(
    pts: tuple[tuple[float, float], tuple[float, float], tuple[float, float], tuple[float, float]],
    color: str,
    width: float = STROKE_W,
) -> str:
    (x0, y0), (x1, y1), (x2, y2), (x3, y3) = pts
    return (
        f'<path d="M {x0:.2f} {y0:.2f} '
        f'C {x1:.2f} {y1:.2f} {x2:.2f} {y2:.2f} {x3:.2f} {y3:.2f}" '
        f'stroke="{color}" stroke-width="{width}"/>'
    )


def arrow_head(x: float, y: float, angle_deg: float, color: str, size: float = 4.6) -> str:
    """Small solid triangle arrowhead pointing in direction angle_deg (0 = +x, 90 = +y)."""
    return (
        f'<path transform="translate({x:.2f} {y:.2f}) rotate({angle_deg:.1f})" '
        f'd="M {size:.2f} 0 L {-size * 0.9:.2f} {-size * 0.72:.2f} '
        f'L {-size * 0.9:.2f} {size * 0.72:.2f} Z" fill="{color}" stroke="none"/>'
    )


def draw_closed_braid(
    n_strands: int,
    word: list[int],
    x_left: float,
    y_top: float,
    row_h: float,
    strand_dx: float = 26.0,
    arc_dx: float = 15.0,
    arc_dy: float = 12.0,
    total_braid_h: float | None = None,
    highlight_rows: set[int] | None = None,
    highlight_color: str = ORANGE,
    show_strand_nums: bool = False,
) -> tuple[list[str], float, float]:
    """Draw a closed vertical braid flowing downward inside, upward on right closure arcs.

    Positive generator +j (1-indexed): strand j+1 (right) passes OVER strand j (left),
    matching the right-hand rule for downward-oriented strands.
    Negative generator -j: strand j (left) passes OVER strand j+1 (right).

    Returns (svg_elements, center_x, bottom_y).
    """
    highlight_rows = highlight_rows or set()
    items: list[str] = []

    braid_h = len(word) * row_h
    if total_braid_h is None or total_braid_h < braid_h:
        total_braid_h = braid_h
    pad_y = (total_braid_h - braid_h) / 2.0
    y_word_start = y_top + pad_y
    y_word_end = y_word_start + braid_h
    y_bot = y_top + total_braid_h

    xs = [x_left + k * strand_dx for k in range(n_strands)]

    # Top and bottom vertical padding inside the braid box.
    if pad_y > 0.5:
        for x in xs:
            items.append(
                f'<path d="M {x:.2f} {y_top:.2f} V {y_word_start:.2f} '
                f'M {x:.2f} {y_word_end:.2f} V {y_bot:.2f}" '
                f'stroke="{BLUE}" stroke-width="{STROKE_W}"/>'
            )

    # Crossing rows.
    gap_t = 0.165
    for r, gen in enumerate(word):
        y0 = y_word_start + r * row_h
        y1 = y0 + row_h
        idx = abs(gen) - 1
        assert 0 <= idx < n_strands - 1
        row_color = highlight_color if r in highlight_rows else BLUE

        for k in range(n_strands):
            if k in (idx, idx + 1):
                continue
            items.append(
                f'<path d="M {xs[k]:.2f} {y0:.2f} V {y1:.2f}" '
                f'stroke="{BLUE}" stroke-width="{STROKE_W}"/>'
            )

        xl, xr = xs[idx], xs[idx + 1]
        ym0 = y0 + 0.52 * row_h
        ym1 = y1 - 0.52 * row_h

        # Left-to-right curve and right-to-left curve.
        l2r = ((xl, y0), (xl, ym0), (xr, ym1), (xr, y1))
        r2l = ((xr, y0), (xr, ym0), (xl, ym1), (xl, y1))

        # Positive crossing (downward flow): top-right to bottom-left passes OVER.
        over_curve, under_curve = (r2l, l2r) if gen > 0 else (l2r, r2l)

        # Split under-strand around t = 0.5 to create a clean transparent gap.
        under_first, _ = split_cubic(*under_curve, 0.5 - gap_t)
        _, under_second = split_cubic(*under_curve, 0.5 + gap_t)
        items.append(cubic_path(under_first, row_color))
        items.append(cubic_path(under_second, row_color))
        items.append(cubic_path(over_curve, row_color))

    # Nested closure arcs around the right side (strand n-1 innermost, strand 0 outermost).
    y_mid = 0.5 * (y_top + y_bot)
    for k in range(n_strands):
        depth = n_strands - 1 - k
        x_s = xs[k]
        x_r = xs[-1] + 20.0 + depth * arc_dx
        y_b = y_bot + 13.0 + depth * arc_dy
        y_t = y_top - 13.0 - depth * arc_dy
        rad = min(11.0, (x_r - x_s) * 0.45, y_b - y_bot)

        d = (
            f"M {x_s:.2f} {y_bot:.2f} "
            f"V {y_b - rad:.2f} "
            f"Q {x_s:.2f} {y_b:.2f} {x_s + rad:.2f} {y_b:.2f} "
            f"H {x_r - rad:.2f} "
            f"Q {x_r:.2f} {y_b:.2f} {x_r:.2f} {y_b - rad:.2f} "
            f"V {y_t + rad:.2f} "
            f"Q {x_r:.2f} {y_t:.2f} {x_r - rad:.2f} {y_t:.2f} "
            f"H {x_s + rad:.2f} "
            f"Q {x_s:.2f} {y_t:.2f} {x_s:.2f} {y_t + rad:.2f} "
            f"V {y_top:.2f}"
        )
        items.append(f'<path d="{d}" stroke="{BLUE}" stroke-width="{STROKE_W}"/>')
        # Upward arrowhead on the right closure leg.
        items.append(arrow_head(x_r, y_mid, -90.0, BLUE, size=5.8))

    if show_strand_nums:
        # Subtle strand indices 1..n tucked just above the braid box.
        for k, x in enumerate(xs):
            items.append(
                f'<text x="{x:.2f}" y="{y_top - 4:.2f}" fill="{GRAY}" '
                f'font-size="11" stroke="none">{k + 1}</text>'
            )

    x_outer = xs[-1] + 20.0 + (n_strands - 1) * arc_dx
    y_outer_bot = y_bot + 13.0 + (n_strands - 1) * arc_dy
    return items, 0.5 * (xs[0] + x_outer), y_outer_bot


def make_figure1() -> None:
    """Three closed four-braids: two unknots (w = 3, 1) and the trefoil (w = 5)."""
    height = 308
    row_h = 30.0
    total_braid_h = 5 * row_h  # 150 px
    y_top = 66.0

    panels = [
        ([1, 2, 3], '(a) Unknot, <tspan font-style="italic">w</tspan> = 3', 66.0),
        ([1, 2, -3], '(b) Unknot, <tspan font-style="italic">w</tspan> = 1', 328.0),
        ([1, 1, 1, 2, 3], '(c) Trefoil, <tspan font-style="italic">w</tspan> = 5', 590.0),
    ]

    items: list[str] = []
    for word, label, x_left in panels:
        elems, cx, y_outer_bot = draw_closed_braid(
            n_strands=4,
            word=word,
            x_left=x_left,
            y_top=y_top,
            row_h=row_h,
            strand_dx=26.0,
            arc_dx=15.0,
            arc_dy=12.0,
            total_braid_h=total_braid_h,
        )
        items.extend(elems)
        items.append(
            f'<text x="{cx:.2f}" y="{y_outer_bot + 26:.2f}" fill="{GRAY}" '
            f'font-size="15" stroke="none">{label}</text>'
        )

    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{height}" '
        f'viewBox="0 0 {WIDTH} {height}" fill="none" stroke-linecap="round" '
        f'stroke-linejoin="round" font-family="Helvetica, Arial, sans-serif" '
        f'text-anchor="middle">\n'
        "<title>Three closed four-braids: two unknots and a trefoil</title>\n"
        + "\n".join(items)
        + "\n</svg>\n"
    )
    path = OUT_DIR / "figure1.svg"
    path.write_text(svg, encoding="utf-8")
    print(path)


def make_figure2() -> None:
    """Folding the four-braid of the stevedore knot 6_1 onto three strands."""
    height = 342
    row_h = 28.0
    word4 = [1, 1, 2, -1, -3, 2, -3]
    word3 = [1, 1, 2, -1, -1, 2, -1]
    highlight = {4, 6}
    y_top = 64.0
    total_braid_h = len(word4) * row_h

    items: list[str] = []

    elems4, cx4, y_bot4 = draw_closed_braid(
        n_strands=4,
        word=word4,
        x_left=128.0,
        y_top=y_top,
        row_h=row_h,
        strand_dx=28.0,
        arc_dx=16.0,
        arc_dy=12.0,
        total_braid_h=total_braid_h,
        highlight_rows=highlight,
    )
    items.extend(elems4)

    elems3, cx3, _ = draw_closed_braid(
        n_strands=3,
        word=word3,
        x_left=524.0,
        y_top=y_top,
        row_h=row_h,
        strand_dx=28.0,
        arc_dx=16.0,
        arc_dy=12.0,
        total_braid_h=total_braid_h,
        highlight_rows=highlight,
    )
    items.extend(elems3)

    # Center arrow showing the folding homomorphism sigma_3 -> sigma_1.
    y_mid = y_top + 0.5 * total_braid_h
    items.append(
        f'<path d="M 358 {y_mid:.2f} H 448" stroke="{GRAY}" stroke-width="2.4"/>'
    )
    items.append(arrow_head(454.0, y_mid, 0.0, GRAY, size=6.2))
    items.append(
        f'<text x="382" y="{y_mid - 15:.2f}" fill="{ORANGE}" font-size="16" '
        f'stroke="none">σ<tspan dy="4" font-size="11">3</tspan></text>'
    )
    items.append(
        f'<text x="406" y="{y_mid - 15:.2f}" fill="{ORANGE}" font-size="16" '
        f'stroke="none">↦</text>'
    )
    items.append(
        f'<text x="430" y="{y_mid - 15:.2f}" fill="{ORANGE}" font-size="16" '
        f'stroke="none">σ<tspan dy="4" font-size="11">1</tspan></text>'
    )

    label_y = y_bot4 + 26.0
    items.append(
        f'<text x="{cx4:.2f}" y="{label_y:.2f}" fill="{GRAY}" font-size="15" '
        f'stroke="none">(a) Four-braid (stevedore knot 6'
        f'<tspan dy="4" font-size="11">1</tspan><tspan dy="-4">)</tspan></text>'
    )
    items.append(
        f'<text x="{cx3:.2f}" y="{label_y:.2f}" fill="{GRAY}" font-size="15" '
        f'stroke="none">(b) Folded three-braid</text>'
    )

    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{height}" '
        f'viewBox="0 0 {WIDTH} {height}" fill="none" stroke-linecap="round" '
        f'stroke-linejoin="round" font-family="Helvetica, Arial, sans-serif" '
        f'text-anchor="middle">\n'
        "<title>Folding a four-braid of the stevedore knot onto three strands</title>\n"
        + "\n".join(items)
        + "\n</svg>\n"
    )
    path = OUT_DIR / "figure2.svg"
    path.write_text(svg, encoding="utf-8")
    print(path)


def make_figure3() -> None:
    """The oriented skein triple: positive crossing L_+, negative L_-, smoothing L_0."""
    height = 148
    cy = 60.0
    rad = 44.0
    d_pt = 28.0  # diagonal offset inside the circle
    centers = [200.0, 400.0, 600.0]

    items: list[str] = []

    def patch_circle(cx: float) -> str:
        return (
            f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="{rad:.1f}" '
            f'stroke="{GRAY}" stroke-width="1.4" stroke-dasharray="4 4" opacity="0.65"/>'
        )

    def diag_arrow(x: float, y: float, angle_deg: float) -> str:
        return arrow_head(x, y, angle_deg, BLUE, size=5.2)

    # (1) L_+ : downward strands, top-right to bottom-left passes OVER.
    cx = centers[0]
    items.append(patch_circle(cx))
    # Under-strand: top-left to bottom-right, with gap at center.
    g = 8.0
    items.append(
        f'<path d="M {cx - d_pt:.1f} {cy - d_pt:.1f} L {cx - g:.1f} {cy - g:.1f} '
        f'M {cx + g:.1f} {cy + g:.1f} L {cx + d_pt - 3:.1f} {cy + d_pt - 3:.1f}" '
        f'stroke="{BLUE}" stroke-width="3.6"/>'
    )
    # Over-strand: top-right to bottom-left.
    items.append(
        f'<path d="M {cx + d_pt:.1f} {cy - d_pt:.1f} L {cx - d_pt + 3:.1f} {cy + d_pt - 3:.1f}" '
        f'stroke="{BLUE}" stroke-width="3.6"/>'
    )
    items.append(diag_arrow(cx - d_pt + 2, cy + d_pt - 2, 135.0))
    items.append(diag_arrow(cx + d_pt - 2, cy + d_pt - 2, 45.0))
    items.append(
        f'<text x="{cx:.1f}" y="132" fill="{GRAY}" font-size="16" stroke="none">'
        f'<tspan font-style="italic">L</tspan><tspan dy="4" font-size="12">+</tspan></text>'
    )

    # (2) L_- : downward strands, top-left to bottom-right passes OVER.
    cx = centers[1]
    items.append(patch_circle(cx))
    # Under-strand: top-right to bottom-left, with gap at center.
    items.append(
        f'<path d="M {cx + d_pt:.1f} {cy - d_pt:.1f} L {cx + g:.1f} {cy - g:.1f} '
        f'M {cx - g:.1f} {cy + g:.1f} L {cx - d_pt + 3:.1f} {cy + d_pt - 3:.1f}" '
        f'stroke="{BLUE}" stroke-width="3.6"/>'
    )
    # Over-strand: top-left to bottom-right.
    items.append(
        f'<path d="M {cx - d_pt:.1f} {cy - d_pt:.1f} L {cx + d_pt - 3:.1f} {cy + d_pt - 3:.1f}" '
        f'stroke="{BLUE}" stroke-width="3.6"/>'
    )
    items.append(diag_arrow(cx - d_pt + 2, cy + d_pt - 2, 135.0))
    items.append(diag_arrow(cx + d_pt - 2, cy + d_pt - 2, 45.0))
    items.append(
        f'<text x="{cx:.1f}" y="132" fill="{GRAY}" font-size="16" stroke="none">'
        f'<tspan font-style="italic">L</tspan><tspan dy="4" font-size="12">−</tspan></text>'
    )

    # (3) L_0 : oriented smoothing (two non-crossing downward arcs).
    cx = centers[2]
    items.append(patch_circle(cx))
    items.append(
        f'<path d="M {cx - d_pt:.1f} {cy - d_pt:.1f} '
        f'Q {cx - 6:.1f} {cy:.1f} {cx - d_pt + 2:.1f} {cy + d_pt - 3:.1f}" '
        f'stroke="{BLUE}" stroke-width="3.6"/>'
    )
    items.append(
        f'<path d="M {cx + d_pt:.1f} {cy - d_pt:.1f} '
        f'Q {cx + 6:.1f} {cy:.1f} {cx + d_pt - 2:.1f} {cy + d_pt - 3:.1f}" '
        f'stroke="{BLUE}" stroke-width="3.6"/>'
    )
    items.append(diag_arrow(cx - d_pt + 1.2, cy + d_pt - 1.8, 127.0))
    items.append(diag_arrow(cx + d_pt - 1.2, cy + d_pt - 1.8, 53.0))
    items.append(
        f'<text x="{cx:.1f}" y="132" fill="{GRAY}" font-size="16" stroke="none">'
        f'<tspan font-style="italic">L</tspan><tspan dy="4" font-size="12">0</tspan></text>'
    )

    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{WIDTH}" height="{height}" '
        f'viewBox="0 0 {WIDTH} {height}" fill="none" stroke-linecap="round" '
        f'stroke-linejoin="round" font-family="Helvetica, Arial, sans-serif" '
        f'text-anchor="middle">\n'
        "<title>Oriented skein triple: positive crossing, negative crossing, and smoothing</title>\n"
        + "\n".join(items)
        + "\n</svg>\n"
    )
    path = OUT_DIR / "figure3.svg"
    path.write_text(svg, encoding="utf-8")
    print(path)


if __name__ == "__main__":
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    make_derivatives()
    make_figure1()
    make_figure2()
    make_figure3()
