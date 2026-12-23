#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Build or preview the GitHub Pages index from README.md.

Usage: build_pages.py [--out DIR] [--serve] [--port PORT]
"""

from __future__ import annotations

import argparse
import html
import http.server
import os
import re
import subprocess
import sys
import urllib.parse
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
README_PATH = ROOT / "README.md"
DEFAULT_OUT = ROOT / "build" / "pages"
DEFAULT_REPO = "https://github.com/prideout/math"


@dataclass
class NoteRow:
    number: str
    title: str
    href: str
    status: str


PAGE_TEMPLATE = """\
<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="utf-8">
    <title>Math Notes</title>
    <meta name="viewport" content="width=device-width,initial-scale=1">
    <meta name="description" content="A collection of mathematical notes and proofs on topics that interest me.">
    <meta name="author" content="Philip Rideout">
    <meta name="theme-color" content="#fffefa">
    <meta property="og:title" content="Math Notes">
    <meta property="og:type" content="website">
    <meta property="og:description" content="A collection of mathematical notes and proofs on topics that interest me.">
    <meta property="og:site_name" content="The Little Grasshopper">
    <link rel="icon" type="image/png" sizes="256x256" href="https://prideout.net/assets/favicon.png">
    <link rel="preconnect" href="https://fonts.googleapis.com">
    <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
    <link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Alegreya:ital,wght@0,700;1,400&display=swap">
    <style>
        :root {
            --page-bg: #eef0ea;
            --paper-bg: #fffefa;
            --ink: #333a34;
            --strong-ink: #2d332e;
            --heading-ink: #343a35;
            --muted-ink: #687066;
            --rule: #dfe4d9;
            --rule-strong: #c8d5bf;
            --paper-edge: #d8ddd2;
            --green: #4a7f3d;
            --green-dark: #284c2c;
            --green-wash: #f7faf4;
            --title-wash: #edf6e8;
            --blue: #1f5f9c;
            --shadow: rgba(76, 82, 72, 0.12);
        }

        body {
            margin: 0;
            font-size: 17px;
            line-height: 1.58;
            font-family: "Avenir Next", "HelveticaNeue", "Helvetica Neue",
                Helvetica, Arial, "Lucida Grande", sans-serif;
            text-rendering: optimizeLegibility;
            background-color: var(--page-bg);
            color: var(--ink);
        }

        main {
            box-sizing: border-box;
            display: flow-root;
            max-width: 900px;
            min-height: 100vh;
            margin: 0 auto;
            padding: 28px 44px 48px 44px;
            background-color: var(--paper-bg);
            border-left: solid 1px var(--paper-edge);
            border-right: solid 1px var(--paper-edge);
            box-shadow: 0 10px 32px var(--shadow);
        }

        p {
            margin: 0 0 1.08em 0;
        }

        a {
            color: var(--blue);
            font-weight: 560;
            text-decoration: none;
            text-underline-offset: 0.15em;
        }

        a:hover {
            text-decoration: underline;
        }

        .site-header {
            display: flex;
            flex-wrap: wrap;
            align-items: center;
            justify-content: space-between;
            gap: 16px 24px;
            margin: 0 0 26px 0;
        }

        .site-logo {
            display: block;
            width: 230px;
            height: auto;
        }

        .parts {
            display: flex;
            overflow: hidden;
            border: solid 1px var(--rule-strong);
            border-radius: 6px;
            font-size: 0.92rem;
            white-space: nowrap;
        }

        .parts > * {
            padding: 6px 16px;
            font-weight: 560;
        }

        .parts a:hover {
            background: var(--green-wash);
            text-decoration: none;
        }

        .parts a:focus-visible {
            outline: solid 2px var(--blue);
            outline-offset: -3px;
        }

        h1 {
            margin: 0 0 20px 0;
            font-family: "Alegreya", serif;
            color: var(--heading-ink);
            font-size: 2.85rem;
            font-weight: 700;
            line-height: 1.02;
        }

        .intro {
            margin: 0 0 28px 0;
        }

        .notes-table-wrap {
            margin: 0;
            overflow-x: auto;
        }

        .notes-table {
            width: 100%;
            border-collapse: collapse;
            font-size: 0.96rem;
            line-height: 1.45;
        }

        .notes-table thead th {
            padding: 9px 12px 9px 12px;
            border-top: solid 1px var(--rule);
            border-bottom: solid 1px var(--rule-strong);
            background: linear-gradient(90deg, var(--green-wash) 0%, var(--paper-bg) 85%);
            color: var(--green-dark);
            font-size: 0.78rem;
            font-weight: 640;
            letter-spacing: 0.04em;
            text-transform: uppercase;
            text-align: left;
        }

        .notes-table tbody td {
            padding: 11px 12px;
            border-bottom: solid 1px var(--rule);
            vertical-align: baseline;
        }

        .notes-table tbody tr:hover {
            background-color: var(--green-wash);
        }

        .notes-table th:first-child,
        .notes-table td:first-child {
            padding-left: 10px;
            width: 1%;
            white-space: nowrap;
        }

        .notes-table th:last-child,
        .notes-table td:last-child {
            padding-right: 10px;
        }

        .note-num {
            color: var(--muted-ink);
            font-weight: 600;
            font-variant-numeric: tabular-nums;
        }

        .note-title a {
            font-weight: 600;
        }

        .note-status {
            color: var(--muted-ink);
            white-space: nowrap;
        }

        .note-status.proven {
            color: var(--green-dark);
            font-weight: 560;
        }

        .table-footnote {
            margin: 16px 0 0 0;
            color: var(--muted-ink);
            font-size: 0.9rem;
            line-height: 1.48;
        }

        @media (max-width: 850px) {
            body {
                font-size: 16px;
                line-height: 1.56;
            }

            main {
                max-width: 100%;
                padding: 18px 20px 32px 20px;
                border: none;
                box-shadow: none;
            }

            .site-logo {
                width: 200px;
            }

            h1 {
                font-size: 2.42rem;
                line-height: 1.04;
            }

            .note-status {
                white-space: normal;
            }
        }

        @media (max-width: 480px) {
            main {
                padding: 14px 12px 24px 12px;
            }

            .site-logo {
                width: 170px;
            }

            h1 {
                font-size: 2.1rem;
            }

            .notes-table {
                font-size: 0.9rem;
            }

            .notes-table thead th,
            .notes-table tbody td {
                padding: 8px 6px;
            }
        }

        @media print {
            main {
                box-shadow: none;
                border: none;
            }
        }
    </style>
</head>
<body>
<main>
    <header class="site-header">
        <a class="site-home" href="https://prideout.net"><img class="site-logo"
            src="https://prideout.net/assets/PublishedLogo.svg" width="230" height="58"
            alt="The Little Grasshopper"></a>
        <nav class="parts" aria-label="Links">
            <a href="{{repo_url}}">GitHub</a>
        </nav>
    </header>

    <h1 id="title">Math Notes</h1>

    <p class="intro">{{intro_html}}</p>

    <div class="notes-table-wrap">
        <table class="notes-table">
            <thead>
                <tr>
                    <th scope="col">#</th>
                    <th scope="col">Note</th>
                    <th scope="col">Status</th>
                </tr>
            </thead>
            <tbody>
{{rows_html}}
            </tbody>
        </table>
    </div>
{{footnotes_html}}</main>
</body>
</html>
"""


def github_repo() -> str:
    """The HTTPS URL of this repository on GitHub."""
    if env_repo := os.environ.get("GITHUB_REPOSITORY"):
        server = os.environ.get("GITHUB_SERVER_URL", "https://github.com").rstrip("/")
        return f"{server}/{env_repo}"
    result = subprocess.run(
        ["git", "-C", str(ROOT), "remote", "get-url", "origin"],
        capture_output=True,
        text=True,
    )
    if result.returncode == 0:
        remote = re.fullmatch(
            r"(?:git@github\.com:|ssh://git@github\.com/|https://github\.com/)(.+?)(?:\.git)?/?",
            result.stdout.strip(),
        )
        if remote:
            return f"https://github.com/{remote[1]}"
    return DEFAULT_REPO


def default_branch() -> str:
    """The branch name for blob links, defaulting to main."""
    if env_branch := os.environ.get("GITHUB_REF_NAME"):
        return env_branch
    result = subprocess.run(
        ["git", "-C", str(ROOT), "symbolic-ref", "--quiet", "--short", "refs/remotes/origin/HEAD"],
        capture_output=True,
        text=True,
    )
    if result.returncode == 0:
        ref = result.stdout.strip()
        if ref.startswith("origin/"):
            return ref.removeprefix("origin/")
    return "main"


def resolve_href(target: str, repo_url: str, branch: str) -> str:
    """Turn a repo-relative path into a GitHub blob URL; leave external URLs alone."""
    if re.match(r"^(?:https?://|mailto:|#)", target):
        return target
    rel = target.lstrip("/")
    return f"{repo_url}/blob/{quote(branch)}/{quote(rel, safe='/')}"


def smart_quotes(text: str) -> str:
    """Convert ASCII apostrophes inside words to typographic right single quotes."""
    return re.sub(r"(?<=\w)'(?=\w)", "\u2019", text)


def unescape_markdown(text: str) -> str:
    """Remove Markdown backslash escapes before ASCII punctuation."""
    return re.sub(r"\\([\\`*_{}\[\]()#+\-.!|])", r"\1", text)


def render_inline_markdown(text: str, repo_url: str, branch: str) -> str:
    """Render a small subset of inline Markdown (links, bold, italic, code) to HTML."""
    placeholders: list[str] = []

    def stash(html_fragment: str) -> str:
        idx = len(placeholders)
        placeholders.append(html_fragment)
        return f"\ue000{idx}\ue001"

    def sub_code(m: re.Match[str]) -> str:
        return stash(f"<code>{html.escape(m.group(1))}</code>")

    def sub_link(m: re.Match[str]) -> str:
        label = render_inline_markdown(m.group(1), repo_url, branch)
        href = html.escape(resolve_href(m.group(2), repo_url, branch), quote=True)
        return stash(f'<a href="{href}">{label}</a>')

    def sub_strong(m: re.Match[str]) -> str:
        inner = render_inline_markdown(m.group(1), repo_url, branch)
        return stash(f"<strong>{inner}</strong>")

    def sub_em(m: re.Match[str]) -> str:
        inner = render_inline_markdown(m.group(1), repo_url, branch)
        return stash(f"<em>{inner}</em>")

    out = re.sub(r"`([^`]+)`", sub_code, text)
    out = re.sub(r"\[([^\]]+)\]\(([^)\s]+)\)", sub_link, out)
    out = re.sub(r"\*\*([^*]+)\*\*", sub_strong, out)
    out = re.sub(r"(?<!\\)\*([^*]+)(?<!\\)\*", sub_em, out)
    out = html.escape(smart_quotes(unescape_markdown(out)))
    return re.sub(r"\ue000(\d+)\ue001", lambda m: placeholders[int(m.group(1))], out)


def split_table_row(line: str) -> list[str]:
    """Split a Markdown pipe-table row into stripped cell strings."""
    stripped = line.strip()
    if stripped.startswith("|"):
        stripped = stripped[1:]
    if stripped.endswith("|"):
        stripped = stripped[:-1]
    return [cell.strip() for cell in re.split(r"(?<!\\)\|", stripped)]


def parse_note_cell(cell: str, repo_url: str, branch: str) -> tuple[str, str]:
    """Extract (title, href) from a README Note cell."""
    m = re.search(r"\*\*(.+?)\*\*\s*(?:\[\[md\]\]|\[md\])\(([^)\s]+)\)", cell)
    if m:
        title = smart_quotes(unescape_markdown(m.group(1).strip()))
        return title, resolve_href(m.group(2).strip(), repo_url, branch)

    m = re.search(r"\[([^\]]+)\]\(([^)\s]+)\)", cell)
    if m:
        title = smart_quotes(unescape_markdown(m.group(1).strip()))
        return title, resolve_href(m.group(2).strip(), repo_url, branch)

    sys.exit(f"Could not parse Note cell in README.md: {cell!r}")


def parse_readme(readme_text: str, repo_url: str, branch: str) -> tuple[str, list[NoteRow], list[str]]:
    """Parse intro paragraph, notes table, and footnotes from README.md."""
    top = re.split(r"^##\s+", readme_text, maxsplit=1, flags=re.MULTILINE)[0]
    lines = top.splitlines()

    table_start = None
    for i, line in enumerate(lines):
        if line.lstrip().startswith("|"):
            table_start = i
            break
    if table_start is None:
        sys.exit("No Markdown table found before the first ## heading in README.md.")

    table_end = table_start
    while table_end < len(lines) and lines[table_end].lstrip().startswith("|"):
        table_end += 1

    before_blocks = [
        block.strip()
        for block in re.split(r"\n\s*\n", "\n".join(lines[:table_start]).strip())
        if block.strip() and not block.lstrip().startswith("#")
    ]
    if not before_blocks:
        sys.exit("No introductory paragraph found before the table in README.md.")
    intro = " ".join(line.strip() for line in before_blocks[0].splitlines())

    table_lines = lines[table_start:table_end]
    if len(table_lines) < 3:
        sys.exit("Notes table in README.md has no data rows.")
    rows: list[NoteRow] = []
    for line in table_lines[2:]:
        cells = split_table_row(line)
        if len(cells) < 3:
            sys.exit(f"Expected 3 columns in README.md table row: {line!r}")
        number = unescape_markdown(cells[0])
        title, href = parse_note_cell(cells[1], repo_url, branch)
        status = smart_quotes(unescape_markdown(cells[2]))
        rows.append(NoteRow(number=number, title=title, href=href, status=status))

    after_text = "\n".join(lines[table_end:]).strip()
    footnotes = [
        " ".join(line.strip() for line in block.splitlines())
        for block in re.split(r"\n\s*\n", after_text)
        if block.strip()
    ]

    return intro, rows, footnotes


def build_html(readme_text: str, repo_url: str, branch: str) -> tuple[str, int]:
    """Generate index.html from README.md text and return (html, note_count)."""
    intro, rows, footnotes = parse_readme(readme_text, repo_url, branch)
    intro_html = render_inline_markdown(intro, repo_url, branch)

    row_blocks: list[str] = []
    for row in rows:
        status_cls = "note-status proven" if row.status.lower().startswith("proven here") else "note-status"
        row_blocks.append(
            "                <tr>\n"
            f'                    <td class="note-num">{html.escape(row.number)}</td>\n'
            f'                    <td class="note-title"><a href="{html.escape(row.href, quote=True)}">{html.escape(row.title)}</a></td>\n'
            f'                    <td class="{status_cls}">{html.escape(row.status)}</td>\n'
            "                </tr>"
        )
    rows_html = "\n".join(row_blocks)

    if footnotes:
        fn_paragraphs = "\n".join(
            f'    <p class="table-footnote">{render_inline_markdown(fn, repo_url, branch)}</p>'
            for fn in footnotes
        )
        footnotes_html = f"\n{fn_paragraphs}\n"
    else:
        footnotes_html = "\n"

    page = (
        PAGE_TEMPLATE.replace("{{repo_url}}", html.escape(repo_url, quote=True))
        .replace("{{intro_html}}", intro_html)
        .replace("{{rows_html}}", rows_html)
        .replace("{{footnotes_html}}", footnotes_html)
    )
    return page, len(rows)


def serve_live(port: int, repo_url: str, branch: str) -> None:
    """Serve the generated index.html live from README.md on every request."""

    class LivePagesHandler(http.server.BaseHTTPRequestHandler):
        def _render(self) -> bytes | None:
            path = urllib.parse.urlsplit(self.path).path
            if path not in ("/", "/index.html"):
                self.send_error(404)
                return None
            page, _ = build_html(README_PATH.read_text(encoding="utf-8"), repo_url, branch)
            return page.encode("utf-8")

        def do_HEAD(self) -> None:
            data = self._render()
            if data is None:
                return
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()

        def do_GET(self) -> None:
            data = self._render()
            if data is None:
                return
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(data)

    server = http.server.ThreadingHTTPServer(("127.0.0.1", port), LivePagesHandler)
    print(f"Serving live preview of README.md at http://127.0.0.1:{port}/", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print()


def main() -> None:
    parser = argparse.ArgumentParser(description="Build or preview the GitHub Pages index from README.md.")
    parser.add_argument(
        "--out",
        type=Path,
        default=DEFAULT_OUT,
        metavar="DIR",
        help=f"Output directory for index.html and .nojekyll (default: {DEFAULT_OUT.relative_to(ROOT)}).",
    )
    parser.add_argument("--serve", action="store_true", help="Serve a live preview directly from README.md.")
    parser.add_argument("--port", type=int, default=8000, help="Port for --serve (default: 8000).")
    args = parser.parse_args()

    if not README_PATH.is_file():
        sys.exit(f"README.md not found at {README_PATH}")

    repo_url = github_repo()
    branch = default_branch()

    if args.serve:
        serve_live(args.port, repo_url, branch)
        return

    page, count = build_html(README_PATH.read_text(encoding="utf-8"), repo_url, branch)
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "index.html").write_text(page, encoding="utf-8")
    (args.out / ".nojekyll").write_text("", encoding="utf-8")
    print(f"Built {args.out / 'index.html'} ({count} notes).")


if __name__ == "__main__":
    main()
