#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Build or preview the GitHub Pages index from README.md.

Usage: build_pages.py [--out DIR] [--site-url URL] [--serve] [--port PORT]
"""

from __future__ import annotations

import argparse
import html
import http.server
import json
import os
import re
import subprocess
import sys
import tomllib
import urllib.parse
from dataclasses import dataclass
from datetime import date, datetime, timezone
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parents[1]
README_PATH = ROOT / "README.md"
DEFAULT_OUT = ROOT / "build" / "pages"
DEFAULT_REPO = "https://github.com/prideout/math"
DEFAULT_SITE_URL = "https://prideout.github.io/math/"

SITE_TITLE = "Math Notes & Proofs — Philip Rideout"
SITE_NAME = "Math Notes & Proofs"
SITE_DESCRIPTION = (
    "Mathematical notes, open-problem surveys, and original proofs in graph theory, "
    "hypergraph labelings, and knot theory, with figures and Lean 4 formalizations."
)


@dataclass
class NoteRow:
    number: str
    title: str
    rel_path: str | None
    href: str
    status: str
    abstract_md: str | None = None
    date_published: str | None = None


PAGE_TEMPLATE = """\
<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="utf-8">
    <title>{{site_title}}</title>
    <meta name="viewport" content="width=device-width,initial-scale=1">
    <meta name="description" content="{{site_description}}">
    <meta name="author" content="Philip Rideout">
    <link rel="canonical" href="{{site_url}}">
    <meta name="theme-color" content="#fffefa">
    <meta property="og:title" content="{{site_title}}">
    <meta property="og:type" content="website">
    <meta property="og:description" content="{{site_description}}">
    <meta property="og:url" content="{{site_url}}">
    <meta property="og:site_name" content="The Little Grasshopper">
    <meta property="og:locale" content="en_US">
    <meta name="twitter:card" content="summary">
    <meta name="twitter:title" content="{{site_title}}">
    <meta name="twitter:description" content="{{site_description}}">
    <link rel="icon" type="image/png" sizes="256x256" href="https://prideout.net/assets/favicon.png">
    <link rel="preconnect" href="https://fonts.googleapis.com">
    <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
    <link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=Alegreya:ital,wght@0,700;1,400&display=swap">
    <script type="application/ld+json">
{{json_ld}}
    </script>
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
            vertical-align: top;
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

        .notes-table thead th:nth-child(2) {
            padding-left: 32px;
        }

        .note-cell {
            position: relative;
            padding-left: 20px;
        }

        .note-abstract {
            margin: 0;
        }

        .note-abstract summary {
            position: absolute;
            top: 0;
            left: -2px;
            width: 20px;
            height: 1.45em;
            border-radius: 4px;
            cursor: pointer;
            list-style: none;
            user-select: none;
        }

        .note-abstract summary::-webkit-details-marker {
            display: none;
        }

        .note-abstract summary::before {
            content: "";
            position: absolute;
            top: 50%;
            left: 50%;
            width: 0.36em;
            height: 0.36em;
            border-right: solid 1.6px var(--muted-ink);
            border-bottom: solid 1.6px var(--muted-ink);
            opacity: 0.7;
            transform: translate(-65%, -50%) rotate(-45deg);
            transition: transform 0.15s, border-color 0.15s, opacity 0.15s;
        }

        .note-abstract summary:hover {
            background: var(--title-wash);
        }

        .note-abstract summary:hover::before,
        .note-abstract[open] > summary::before {
            border-color: var(--green-dark);
            opacity: 1;
        }

        .note-abstract summary:focus-visible {
            outline: solid 2px var(--blue);
            outline-offset: 1px;
        }

        .note-abstract[open] > summary::before {
            transform: translate(-50%, -65%) rotate(45deg);
        }

        .note-abstract p {
            margin: 8px 0 4px 0;
            padding: 2px 0 2px 12px;
            border-left: solid 2px var(--rule-strong);
            color: var(--ink);
            font-size: 0.89rem;
            line-height: 1.56;
        }

        .math {
            font-family: Georgia, "Times New Roman", serif;
            white-space: nowrap;
        }

        .math i {
            font-style: italic;
        }

        .math sub,
        .math sup {
            font-size: 0.74em;
            line-height: 0;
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

            .notes-table thead th:nth-child(2) {
                padding-left: 26px;
            }
        }

        @media (prefers-reduced-motion: reduce) {
            .note-abstract summary::before {
                transition: none;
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

MATH_SYMBOLS: dict[str, str] = {
    "alpha": "\u03b1",
    "beta": "\u03b2",
    "gamma": "\u03b3",
    "delta": "\u03b4",
    "epsilon": "\u03b5",
    "varepsilon": "\u03b5",
    "zeta": "\u03b6",
    "eta": "\u03b7",
    "theta": "\u03b8",
    "vartheta": "\u03d1",
    "iota": "\u03b9",
    "kappa": "\u03ba",
    "lambda": "\u03bb",
    "mu": "\u03bc",
    "nu": "\u03bd",
    "xi": "\u03be",
    "pi": "\u03c0",
    "rho": "\u03c1",
    "sigma": "\u03c3",
    "tau": "\u03c4",
    "upsilon": "\u03c5",
    "phi": "\u03c6",
    "varphi": "\u03c6",
    "chi": "\u03c7",
    "psi": "\u03c8",
    "omega": "\u03c9",
    "Gamma": "\u0393",
    "Delta": "\u0394",
    "Theta": "\u0398",
    "Lambda": "\u039b",
    "Xi": "\u039e",
    "Pi": "\u03a0",
    "Sigma": "\u03a3",
    "Phi": "\u03a6",
    "Psi": "\u03a8",
    "Omega": "\u03a9",
    "ge": "\u2265",
    "geq": "\u2265",
    "le": "\u2264",
    "leq": "\u2264",
    "ne": "\u2260",
    "neq": "\u2260",
    "equiv": "\u2261",
    "approx": "\u2248",
    "sim": "\u223c",
    "pm": "\u00b1",
    "mp": "\u2213",
    "cdot": "\u00b7",
    "times": "\u00d7",
    "subset": "\u2282",
    "subseteq": "\u2286",
    "supset": "\u2283",
    "supseteq": "\u2287",
    "in": "\u2208",
    "notin": "\u2209",
    "cup": "\u222a",
    "cap": "\u2229",
    "emptyset": "\u2205",
    "dots": "\u2026",
    "ldots": "\u2026",
    "cdots": "\u22ef",
    "to": "\u2192",
    "rightarrow": "\u2192",
    "leftarrow": "\u2190",
    "mapsto": "\u21a6",
    "iff": "\u27fa",
    "implies": "\u27f9",
    "lceil": "\u2308",
    "rceil": "\u2309",
    "lfloor": "\u230a",
    "rfloor": "\u230b",
    "langle": "\u27e8",
    "rangle": "\u27e9",
    "infty": "\u221e",
    "mid": "\u2223",
    "setminus": "\u2216",
}

BLACKBOARD_BOLD: dict[str, str] = {
    "C": "\u2102",
    "F": "\U0001d53d",
    "N": "\u2115",
    "Q": "\u211a",
    "R": "\u211d",
    "Z": "\u2124",
}

MATH_PREFIX_OR_OPEN = {"pm", "mp", "lceil", "lfloor", "langle"}
MATH_CLOSE = {"rceil", "rfloor", "rangle"}
MATH_GREEK = {
    "alpha", "beta", "gamma", "delta", "epsilon", "varepsilon", "zeta", "eta",
    "theta", "vartheta", "iota", "kappa", "lambda", "mu", "nu", "xi", "pi",
    "rho", "sigma", "tau", "upsilon", "phi", "varphi", "chi", "psi", "omega",
}
MATH_OPERATORS = {
    "log", "ln", "exp", "sin", "cos", "tan", "max", "min",
    "sup", "inf", "lim", "deg", "dim", "gcd", "det", "mod",
}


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


def site_base_url(repo_url: str, override: str | None = None) -> str:
    """The canonical base URL of the GitHub Pages site (with trailing slash)."""
    if override:
        return override.rstrip("/") + "/"
    if env_url := os.environ.get("PAGES_BASE_URL"):
        return env_url.rstrip("/") + "/"
    m = re.fullmatch(r"https://github\.com/([^/]+)/([^/]+)", repo_url.rstrip("/"))
    if m:
        owner, repo = m.group(1), m.group(2)
        if repo.lower() == f"{owner.lower()}.github.io":
            return f"https://{owner}.github.io/"
        return f"https://{owner}.github.io/{repo}/"
    return DEFAULT_SITE_URL


def last_modified_date() -> str:
    """Latest commit date touching README.md or any abstract, falling back to today."""
    result = subprocess.run(
        ["git", "-C", str(ROOT), "log", "-1", "--format=%cs", "--", "README.md", "notes"],
        capture_output=True,
        text=True,
    )
    if result.returncode == 0 and re.fullmatch(r"\d{4}-\d{2}-\d{2}", result.stdout.strip()):
        return result.stdout.strip()
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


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


def _read_group(src: str, pos: int) -> tuple[str, int]:
    """Read a TeX braced group or a single token starting at pos."""
    n = len(src)
    while pos < n and src[pos].isspace():
        pos += 1
    if pos >= n:
        return "", pos
    if src[pos] == "{":
        depth = 0
        start = pos + 1
        while pos < n:
            if src[pos] == "\\" and pos + 1 < n:
                pos += 2
                continue
            if src[pos] == "{":
                depth += 1
            elif src[pos] == "}":
                depth -= 1
                if depth == 0:
                    return src[start:pos], pos + 1
            pos += 1
        return src[start:], n
    if src[pos] == "\\":
        m = re.match(r"\\(?:[A-Za-z]+|.)", src[pos:])
        assert m is not None
        return m.group(0), pos + len(m.group(0))
    return src[pos], pos + 1


def _render_tex_inner(tex: str, *, as_html: bool) -> str:
    """Convert simple inline TeX expressions into clean HTML or plain Unicode text."""
    out: list[str] = []
    i = 0
    n = len(tex)

    def emit_text(s: str) -> None:
        out.append(html.escape(s) if as_html else s)

    while i < n:
        ch = tex[i]
        if ch == "\\":
            m = re.match(r"\\([A-Za-z]+|.)", tex[i:])
            assert m is not None
            cmd = m.group(1)
            i += len(m.group(0))
            if cmd in ("text", "mathrm", "operatorname"):
                arg, i = _read_group(tex, i)
                emit_text(arg)
            elif cmd == "mathbb":
                arg, i = _read_group(tex, i)
                mapped = "".join(BLACKBOARD_BOLD.get(c, c) for c in arg)
                emit_text(mapped)
            elif cmd == "pmod":
                arg, i = _read_group(tex, i)
                inner = _render_tex_inner(arg, as_html=as_html)
                if out and not out[-1].endswith(" "):
                    out.append(" ")
                out.append(f"(mod {inner})")
            elif cmd in MATH_OPERATORS:
                if out and out[-1] and out[-1][-1].isalnum():
                    out.append(" ")
                emit_text(cmd)
            elif cmd in MATH_SYMBOLS:
                if cmd in MATH_CLOSE and out and out[-1] == " ":
                    out.pop()
                sym = MATH_SYMBOLS[cmd]
                if as_html and cmd in MATH_GREEK:
                    out.append(f"<i>{sym}</i>")
                else:
                    emit_text(sym)
                # Swallow TeX command-terminating spaces after prefix/open delimiters
                # and when a Greek variable directly precedes a letter (e.g. \eta m).
                if cmd in MATH_PREFIX_OR_OPEN:
                    while i < n and tex[i].isspace():
                        i += 1
                elif cmd in MATH_GREEK:
                    j = i
                    while j < n and tex[j].isspace():
                        j += 1
                    if j < n and tex[j].isalpha():
                        i = j
            elif cmd in ("{", "}", "|", "%", "$", "&", "#", "_"):
                emit_text(cmd)
            elif cmd in (",", ";", ":", " ", "quad", "qquad"):
                out.append(" ")
            elif cmd in ("left", "right", "!"):
                continue
            else:
                emit_text(cmd)
        elif ch in ("_", "^"):
            tag = "sub" if ch == "_" else "sup"
            arg, i = _read_group(tex, i + 1)
            inner = _render_tex_inner(arg, as_html=as_html)
            if as_html:
                out.append(f"<{tag}>{inner}</{tag}>")
            else:
                needs_parens = len(inner) > 1 and not inner.isalnum()
                out.append(f"{ch}({inner})" if needs_parens else f"{ch}{inner}")
        elif ch == "{":
            arg, i = _read_group(tex, i)
            out.append(_render_tex_inner(arg, as_html=as_html))
        elif ch == "-":
            emit_text("\u2212")
            i += 1
        elif ch.isalpha():
            j = i
            while j < n and tex[j].isalpha():
                j += 1
            word = tex[i:j]
            i = j
            if as_html:
                out.append(f"<i>{html.escape(word)}</i>")
            else:
                out.append(word)
        elif ch.isspace():
            if out and not out[-1].endswith(" "):
                out.append(" ")
            i += 1
        else:
            emit_text(ch)
            i += 1

    return "".join(out).strip()


def render_inline_markdown(text: str, repo_url: str, branch: str, *, as_html: bool = True) -> str:
    """Render inline Markdown (including GitHub inline math) to HTML or plain text."""
    placeholders: list[str] = []

    def stash(fragment: str) -> str:
        idx = len(placeholders)
        placeholders.append(fragment)
        return f"\ue000{idx}\ue001"

    def sub_math(m: re.Match[str]) -> str:
        tex = m.group(1) if m.group(1) is not None else m.group(2)
        rendered = _render_tex_inner(tex.strip(), as_html=as_html)
        return stash(f'<span class="math">{rendered}</span>' if as_html else rendered)

    def sub_code(m: re.Match[str]) -> str:
        return stash(f"<code>{html.escape(m.group(1))}</code>" if as_html else m.group(1))

    def sub_link(m: re.Match[str]) -> str:
        label = render_inline_markdown(m.group(1), repo_url, branch, as_html=as_html)
        if not as_html:
            return stash(label)
        href = html.escape(resolve_href(m.group(2), repo_url, branch), quote=True)
        return stash(f'<a href="{href}">{label}</a>')

    def sub_strong(m: re.Match[str]) -> str:
        inner = render_inline_markdown(m.group(1), repo_url, branch, as_html=as_html)
        return stash(f"<strong>{inner}</strong>" if as_html else inner)

    def sub_em(m: re.Match[str]) -> str:
        inner = render_inline_markdown(m.group(1), repo_url, branch, as_html=as_html)
        return stash(f"<em>{inner}</em>" if as_html else inner)

    # Match GitHub $`...`$ inline math first, then plain $...$ inline math.
    out = re.sub(r"\$`([^`]+)`\$|(?<!\\)\$(?!\s)([^$\n]+?)(?<!\s)\$", sub_math, text)
    out = re.sub(r"`([^`]+)`", sub_code, out)
    out = re.sub(r"\[([^\]]+)\]\(([^)\s]+)\)", sub_link, out)
    out = re.sub(r"\*\*([^*]+)\*\*", sub_strong, out)
    out = re.sub(r"(?<!\\)\*([^*]+)(?<!\\)\*", sub_em, out)
    cleaned = smart_quotes(unescape_markdown(out))
    out = html.escape(cleaned) if as_html else cleaned
    return re.sub(r"\ue000(\d+)\ue001", lambda m: placeholders[int(m.group(1))], out)


def split_table_row(line: str) -> list[str]:
    """Split a Markdown pipe-table row into stripped cell strings."""
    stripped = line.strip()
    if stripped.startswith("|"):
        stripped = stripped[1:]
    if stripped.endswith("|"):
        stripped = stripped[:-1]
    return [cell.strip() for cell in re.split(r"(?<!\\)\|", stripped)]


def parse_note_cell(cell: str, repo_url: str, branch: str) -> tuple[str, str | None, str]:
    """Extract (title, rel_path, href) from a README Note cell."""
    m = re.search(r"\*\*(.+?)\*\*\s*(?:\[\[md\]\]|\[md\])\(([^)\s]+)\)", cell)
    if not m:
        m = re.search(r"\[([^\]]+)\]\(([^)\s]+)\)", cell)
    if not m:
        sys.exit(f"Could not parse Note cell in README.md: {cell!r}")
    title = smart_quotes(unescape_markdown(m.group(1).strip()))
    target = m.group(2).strip()
    rel_path = None if re.match(r"^(?:https?://|mailto:|#)", target) else target.lstrip("/")
    return title, rel_path, resolve_href(target, repo_url, branch)


def read_note_extras(rel_path: str | None) -> tuple[str | None, str | None]:
    """Read (abstract_md, date_published) from sibling files next to a note."""
    if not rel_path:
        return None, None
    note_dir = (ROOT / rel_path).parent
    abstract_md: str | None = None
    abstract_path = note_dir / "abstract.md"
    if abstract_path.is_file():
        abstract_md = " ".join(
            line.strip() for line in abstract_path.read_text(encoding="utf-8").splitlines() if line.strip()
        )

    date_published: str | None = None
    meta_path = note_dir / "metadata.toml"
    if meta_path.is_file():
        meta = tomllib.loads(meta_path.read_text(encoding="utf-8"))
        raw_date = meta.get("date")
        if isinstance(raw_date, date):
            date_published = raw_date.isoformat()
        elif isinstance(raw_date, str):
            date_published = raw_date

    return abstract_md, date_published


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
        title, rel_path, href = parse_note_cell(cells[1], repo_url, branch)
        status = smart_quotes(unescape_markdown(cells[2]))
        abstract_md, date_published = read_note_extras(rel_path)
        rows.append(
            NoteRow(
                number=number,
                title=title,
                rel_path=rel_path,
                href=href,
                status=status,
                abstract_md=abstract_md,
                date_published=date_published,
            )
        )

    after_text = "\n".join(lines[table_end:]).strip()
    footnotes = [
        " ".join(line.strip() for line in block.splitlines())
        for block in re.split(r"\n\s*\n", after_text)
        if block.strip()
    ]

    return intro, rows, footnotes


def build_json_ld(rows: list[NoteRow], site_url: str, repo_url: str, branch: str) -> str:
    """Build indented JSON-LD structured data for the collection page."""
    items = []
    for position, row in enumerate(rows, start=1):
        article: dict[str, object] = {
            "@type": "ScholarlyArticle",
            "name": row.title,
            "url": row.href,
            "author": {"@type": "Person", "name": "Philip Rideout"},
        }
        if row.date_published:
            article["datePublished"] = row.date_published
        if row.abstract_md:
            article["abstract"] = render_inline_markdown(row.abstract_md, repo_url, branch, as_html=False)
        items.append({"@type": "ListItem", "position": position, "item": article})

    payload = {
        "@context": "https://schema.org",
        "@type": "CollectionPage",
        "name": SITE_NAME,
        "description": SITE_DESCRIPTION,
        "url": site_url,
        "author": {"@type": "Person", "name": "Philip Rideout", "url": "https://prideout.net"},
        "isPartOf": {"@type": "WebSite", "name": "The Little Grasshopper", "url": "https://prideout.net"},
        "mainEntity": {
            "@type": "ItemList",
            "numberOfItems": len(items),
            "itemListElement": items,
        },
    }
    encoded = json.dumps(payload, ensure_ascii=False, indent=2)
    # Prevent accidental </script> termination inside JSON-LD.
    encoded = encoded.replace("</", "<\\/")
    return "\n".join(f"    {line}" for line in encoded.splitlines())


def build_html(readme_text: str, repo_url: str, branch: str, site_url: str) -> tuple[str, int]:
    """Generate index.html from README.md text and return (html, note_count)."""
    intro, rows, footnotes = parse_readme(readme_text, repo_url, branch)
    intro_html = render_inline_markdown(intro, repo_url, branch)

    row_blocks: list[str] = []
    for row in rows:
        status_cls = "note-status proven" if row.status.lower().startswith("proven here") else "note-status"
        title_link = f'<a href="{html.escape(row.href, quote=True)}">{html.escape(row.title)}</a>'
        if row.abstract_md:
            abstract_html = render_inline_markdown(row.abstract_md, repo_url, branch)
            aria_label = html.escape(f"Abstract for {row.title}", quote=True)
            title_cell = (
                '<div class="note-cell">'
                f"{title_link}"
                '\n                            <details class="note-abstract">'
                f'<summary aria-label="{aria_label}" title="Show abstract"></summary>'
                f"<p>{abstract_html}</p>"
                "</details>"
                "</div>"
            )
        else:
            title_cell = f'<div class="note-cell">{title_link}</div>'
        row_blocks.append(
            "                <tr>\n"
            f'                    <td class="note-num">{html.escape(row.number)}</td>\n'
            f'                    <td class="note-title">{title_cell}</td>\n'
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

    json_ld = build_json_ld(rows, site_url, repo_url, branch)
    page = (
        PAGE_TEMPLATE.replace("{{site_title}}", html.escape(SITE_TITLE))
        .replace("{{site_description}}", html.escape(SITE_DESCRIPTION, quote=True))
        .replace("{{site_url}}", html.escape(site_url, quote=True))
        .replace("{{json_ld}}", json_ld)
        .replace("{{repo_url}}", html.escape(repo_url, quote=True))
        .replace("{{intro_html}}", intro_html)
        .replace("{{rows_html}}", rows_html)
        .replace("{{footnotes_html}}", footnotes_html)
    )
    return page, len(rows)


def build_robots(site_url: str) -> str:
    return f"User-agent: *\nAllow: /\n\nSitemap: {site_url}sitemap.xml\n"


def build_sitemap(site_url: str, lastmod: str) -> str:
    return (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        "  <url>\n"
        f"    <loc>{html.escape(site_url)}</loc>\n"
        f"    <lastmod>{html.escape(lastmod)}</lastmod>\n"
        "  </url>\n"
        "</urlset>\n"
    )


def serve_live(port: int, repo_url: str, branch: str, site_url: str) -> None:
    """Serve the generated site live from README.md on every request."""

    class LivePagesHandler(http.server.BaseHTTPRequestHandler):
        def _render(self) -> tuple[bytes, str] | None:
            path = urllib.parse.urlsplit(self.path).path
            if path in ("/", "/index.html"):
                page, _ = build_html(README_PATH.read_text(encoding="utf-8"), repo_url, branch, site_url)
                return page.encode("utf-8"), "text/html; charset=utf-8"
            if path == "/robots.txt":
                return build_robots(site_url).encode("utf-8"), "text/plain; charset=utf-8"
            if path == "/sitemap.xml":
                return build_sitemap(site_url, last_modified_date()).encode("utf-8"), "application/xml; charset=utf-8"
            self.send_error(404)
            return None

        def do_HEAD(self) -> None:
            rendered = self._render()
            if rendered is None:
                return
            data, content_type = rendered
            self.send_response(200)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()

        def do_GET(self) -> None:
            rendered = self._render()
            if rendered is None:
                return
            data, content_type = rendered
            self.send_response(200)
            self.send_header("Content-Type", content_type)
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
        help=f"Output directory for site files (default: {DEFAULT_OUT.relative_to(ROOT)}).",
    )
    parser.add_argument(
        "--site-url",
        default=None,
        help="Canonical base URL for the site (defaults to PAGES_BASE_URL or github.io URL).",
    )
    parser.add_argument("--serve", action="store_true", help="Serve a live preview directly from README.md.")
    parser.add_argument("--port", type=int, default=8000, help="Port for --serve (default: 8000).")
    args = parser.parse_args()

    if not README_PATH.is_file():
        sys.exit(f"README.md not found at {README_PATH}")

    repo_url = github_repo()
    branch = default_branch()
    site_url = site_base_url(repo_url, args.site_url)

    if args.serve:
        serve_live(args.port, repo_url, branch, site_url)
        return

    page, count = build_html(README_PATH.read_text(encoding="utf-8"), repo_url, branch, site_url)
    lastmod = last_modified_date()
    args.out.mkdir(parents=True, exist_ok=True)
    (args.out / "index.html").write_text(page, encoding="utf-8")
    (args.out / ".nojekyll").write_text("", encoding="utf-8")
    (args.out / "robots.txt").write_text(build_robots(site_url), encoding="utf-8")
    (args.out / "sitemap.xml").write_text(build_sitemap(site_url, lastmod), encoding="utf-8")
    print(f"Built {args.out / 'index.html'} ({count} notes, canonical {site_url}).")


if __name__ == "__main__":
    main()
