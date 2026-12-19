#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Draw the three closed diagrams in the clasp calculation of Note 0005."""

from pathlib import Path

GRAY = "#697785"
BLUE = "#306EC3"
FIGURE = Path(__file__).resolve().parents[2] / "notes" / "0005" / "figure1.svg"


def path(d: str, color: str = GRAY) -> str:
    return f'<path d="{d}" stroke="{color}"/>'


def arrow(x: int, y: int, color: str, *, up: bool) -> str:
    return (
        f'<path transform="translate({x} {y}) scale(1 {-1 if up else 1})" '
        f'd="M -5 -5 L 0 6 L 5 -5 Z" fill="{color}"/>'
    )


def crossing(x: int, y: int, color: str, *, switch: bool = False) -> str:
    """A half-twist. Break only the lower strand, so the gaps are transparent."""
    return (
        f'<g transform="translate({x} {y}) scale({-1 if switch else 1} 1)">'
        + path("M -16 -16 C -5 -16 5 16 16 16", color)
        + path("M -16 16 C -12 16 -8 11 -4 6 M 4 -6 C 8 -11 12 -16 16 -16", color)
        + "</g>"
    )


def panel(cx: int, label: str, *, reverse: bool, switch: bool) -> str:
    # The common exterior has the other two crossings of a positive trefoil.
    parts = [f'<g transform="translate({cx} 158)">']
    # Exchange the axes to make the two-strand braid run vertically.
    parts.append('<g transform="matrix(0 1 1 0 0 0)">')
    for y in [-114, -82]:
        parts.append(crossing(y, 0, GRAY))
    parts.append("</g>")
    for side in [-1, 1]:
        # Reflect one side of the closure in the vertical axis.
        parts.append(f'<g transform="scale({side} 1)">')
        parts.append(path(
            "M 16 -130 C 16 -161 111 -161 111 -104 V 46 "
            "C 111 79 72 79 72 46 V 32 "
            "M 72 -32 V -39 C 72 -59 16 -47 16 -66"
        ))
        parts.append(arrow(72, -39, GRAY, up=True))

        # The top and bottom passes of a clasp must alternate. The endpoint
        # drawn on p. 46 exchanges them and reverses both end arrows.
        gap = -16 if (side == -1) != reverse else 16
        parts.append(path(f"M 72 -32 V {gap - 7} M 72 {gap + 7} V 32"))
        parts.append(path(f"M 48 {gap} H 72", BLUE))
        parts.append(path(f"M 48 {-gap} H 65", BLUE))
        sign = gap // 16
        parts.append(path(
            f"M 72 {gap} C 92 {gap} 94 {-9 * sign} 79 {-15 * sign}", BLUE
        ))
        parts.append(arrow(89, 0, BLUE, up=reverse))
        parts.append("</g>")
    for x in [-32, 0, 32]:
        parts.append(crossing(x, 0, BLUE, switch=switch and x == -32))
    parts.append(f'<text y="99" fill="{GRAY}">({label})</text>')
    parts.append("</g>")
    return "\n".join(parts)


if __name__ == "__main__":
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="800" height="266" '
        'viewBox="0 0 800 266" fill="none" stroke-width="3.4" stroke-linecap="round" '
        'font-family="Helvetica, Arial, sans-serif" font-size="16" text-anchor="middle">',
        "<title>Three closures of a twisted loop clasping a Hopf link</title>",
        panel(132, "a", reverse=False, switch=False),
        panel(400, "b", reverse=True, switch=True),
        panel(668, "c", reverse=False, switch=True),
        "</svg>",
    ]
    FIGURE.write_text("\n".join(svg) + "\n", encoding="utf-8")
    print(FIGURE)
