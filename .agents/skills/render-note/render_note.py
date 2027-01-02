#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyyaml"]
# ///
"""Render a note to HTML with GitHub's Markdown renderer and open it.

Usage: render_note.py [--no-open] NOTE

NOTE is a note number (1 or 0001), part of a note's filename, or a path.
"""

from __future__ import annotations

import argparse
import base64
import html
import json
import mimetypes
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from urllib.parse import unquote, urljoin, urlsplit

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "scripts"))

from front_matter import read_note  # noqa: E402

NOTES_DIR = ROOT / "notes"
OUT_DIR = Path(tempfile.gettempdir()) / "prideout-math"

# Private-use character that tags intentional line breaks; see mark_hard_breaks.
MARK = "\ue000"

PAGE = """\
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{{title}}</title>
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/github-markdown-css@5.9.0/github-markdown.min.css">
<style>
  :root { color-scheme: light dark; }
  body.markdown-body { box-sizing: border-box; max-width: 980px; margin: 0 auto; padding: 45px; }
  .sr-only { position: absolute; width: 1px; height: 1px; overflow: hidden; clip-path: inset(50%); }
</style>
<script>
  // Typeset only the elements that GitHub itself recognized as math.
  window.MathJax = {
    tex: { inlineMath: [['$', '$']], displayMath: [['$$', '$$']] },
    options: {
      ignoreHtmlClass: 'markdown-body',
      processHtmlClass: 'js-inline-math|js-display-math',
    },
  };
</script>
<script defer src="https://cdn.jsdelivr.net/npm/mathjax@3.2.2/es5/tex-chtml.js"></script>
{{mermaid}}</head>
<body class="markdown-body">
{{body}}
</body>
</html>
"""

MERMAID = """\
<script type="module">
  import mermaid from 'https://cdn.jsdelivr.net/npm/mermaid@11.17.2/dist/mermaid.esm.min.mjs';
  for (const block of document.querySelectorAll('.highlight-source-mermaid')) {
    const div = document.createElement('div');
    div.className = 'mermaid';
    div.textContent = block.textContent;
    block.replaceWith(div);
  }
  const dark = matchMedia('(prefers-color-scheme: dark)').matches;
  mermaid.initialize({ startOnLoad: false, theme: dark ? 'dark' : 'default' });
  await mermaid.run();
</script>
"""


def find_note(query: str | None) -> Path:
    """Resolve a path, note number, or filename fragment to one Markdown file."""
    if query and Path(query).is_file():
        return Path(query).resolve()
    notes = sorted(NOTES_DIR.glob("*/*.md"))
    if not query:
        matches, problem = [], "No note given."
    else:
        if query.isdecimal():
            matches = [n for n in notes if n.parent.name == query.zfill(4)]
        else:
            fragment = re.sub(r"[\s_]+", "-", query.strip().lower())
            matches = [n for n in notes if fragment in n.stem.lower()]
        problem = f"{'Several notes match' if matches else 'No note matches'} {query!r}."
    if len(matches) == 1:
        return matches[0]
    listing = "\n".join(f"  {n.relative_to(ROOT)}" for n in matches or notes)
    sys.exit(f"{problem} Choose one of:\n{listing}")


def mark_hard_breaks(markdown: str) -> str:
    """Tag the line breaks that the author asked for.

    GitHub's API only renders math in `gfm` mode, which is how it treats comments:
    every newline in a paragraph becomes a <br>. Files on github.com do not work
    that way, so fix_line_breaks removes those, except for the ones tagged here.
    """
    # Text, then a hard break (two spaces, a backslash, or a literal <br>), then a
    # line that continues the paragraph. Rows, fences, and link definitions may
    # also end in spaces, but are not paragraphs and would be altered by a tag.
    return re.sub(
        r"^(?!\s*(?:\||```|~~~|\[[^\]]+\]:))(.*[^\s\\|])"
        r"(?=(?: {2,}|\\|[ ]*<br\s*/?>[ ]*)\n[ \t>]*[^\s>])",
        rf"\1 {MARK}",
        markdown,
        flags=re.MULTILINE,
    )


def fix_line_breaks(body: str) -> str:
    body = re.sub(rf"(?<!{MARK})<br>\n", "\n", body)
    return body.replace(f" {MARK}", "").replace(MARK, "")


def fix_math(body: str) -> str:
    """Undo the extra escaping in inline math, as the scripts on github.com do.

    The API returns `c > 0` as `c &amp;gt; 0`, which MathJax would read as `c &gt; 0`
    and reject with "Misplaced &". Display math is escaped only once.
    """
    return re.sub(
        r'(<math-renderer class="js-inline-math"[^>]*>)(.*?)(?=</math-renderer>)',
        lambda m: m[1] + re.sub(r"&amp;(amp|lt|gt|quot|#39);", r"&\1;", m[2]),
        body,
        flags=re.DOTALL,
    )


def github_html(markdown: str) -> str:
    request = json.dumps({"mode": "gfm", "text": markdown})
    try:
        result = subprocess.run(
            ["gh", "api", "markdown", "--input", "-"],
            input=request, capture_output=True, text=True,
        )
    except FileNotFoundError:
        sys.exit("The GitHub CLI is required: brew install gh")
    if result.returncode != 0:
        sys.exit(f"GitHub could not render the note:\n{result.stderr or result.stdout}")
    return result.stdout


def plain_text(fragment: str) -> str:
    return html.unescape(re.sub(r"<[^>]+>", "", fragment)).strip()


def add_heading_ids(body: str) -> str:
    """Give headings the anchors they have on github.com, so #links work."""
    seen: dict[str, int] = {}

    def add_id(match: re.Match[str]) -> str:
        level, content = match.groups()
        slug = re.sub(r"[^\w\- ]", "", plain_text(content).lower()).replace(" ", "-")
        count = seen.get(slug, 0)
        seen[slug] = count + 1
        anchor = f"{slug}-{count}" if count else slug
        return f'<h{level} id="{html.escape(anchor)}">{content}</h{level}>'

    return re.sub(r"<h([1-6])>(.*?)</h\1>", add_id, body, flags=re.DOTALL)


def resolve_links(body: str, note: Path) -> str:
    """Embed local images, and point other relative links at this checkout.

    Safari does not let a local page load images from another folder, so they have
    to be part of the page. Links to an embedded image jump to it.
    """
    anchors: dict[str, str] = {}

    def absolute(url: str) -> str:
        if url.startswith("/") and not url.startswith("//"):
            return ROOT.as_uri() + url  # GitHub resolves these from the repo root.
        return urljoin(note.as_uri(), url)

    def embed(match: re.Match[str]) -> str:
        before, url, after = match.groups()
        uri = absolute(url)
        if not uri.startswith("file:"):
            return match[0]
        path = Path(unquote(urlsplit(html.unescape(uri)).path))
        if not path.is_file():
            print(f"warning: missing image {path}", file=sys.stderr)
            return match[0]
        anchors[uri] = html.escape(path.name)
        mime = mimetypes.guess_type(path.name)[0] or "application/octet-stream"
        data = base64.b64encode(path.read_bytes()).decode()
        return f'<img id="{anchors[uri]}"{before}data:{mime};base64,{data}{after}'

    def link(match: re.Match[str]) -> str:
        before, url, after = match.groups()
        if url.startswith("#"):
            return match[0]
        uri = absolute(url)
        if uri in anchors:
            return f'<a href="#{anchors[uri]}">'
        return f"<a{before}{uri}{after}"

    body = re.sub(r'<img\b([^>]*?\ssrc=")([^"]*)("[^>]*>)', embed, body)
    return re.sub(r'<a\b([^>]*?\shref=")([^"]*)("[^>]*>)', link, body)


def metadata_table(metadata: dict) -> str:
    """The table that GitHub shows for the metadata block, which its API does not render.

    The values are plain text, not Markdown, except that GitHub typesets the math in them.
    """
    rows = ""
    for key, value in metadata.items():
        text = str(value).lower() if isinstance(value, bool) else str(value)
        cell = re.sub(
            r"\$[^$]+\$", r'<span class="js-inline-math">\g<0></span>', html.escape(text, quote=False)
        )
        rows += f"<tr><th>{key}</th><td>{cell}</td></tr>\n"
    return f"<table>\n<tbody>\n{rows}</tbody>\n</table>\n" if rows else ""


def render(note: Path) -> str:
    metadata, markdown = read_note(note)
    body = github_html(mark_hard_breaks(markdown))
    body = add_heading_ids(fix_math(fix_line_breaks(body)))
    body = resolve_links(body, note)
    heading = re.search(r"<h1\b[^>]*>(.*?)</h1>", body, flags=re.DOTALL)
    title = plain_text(heading[1]) if heading else note.stem
    mermaid = MERMAID if "highlight-source-mermaid" in body else ""
    page = PAGE.replace("{{title}}", html.escape(title))
    return page.replace("{{mermaid}}", mermaid).replace("{{body}}", metadata_table(metadata) + body)


def main() -> None:
    parser = argparse.ArgumentParser(description="Render a note as GitHub would.")
    parser.add_argument("note", nargs="?", help="note number, name, or path")
    parser.add_argument("--no-open", action="store_true", help="only write the HTML")
    args = parser.parse_args()

    note = find_note(args.note)
    out = OUT_DIR / note.parent.name / f"{note.stem}.html"
    page = render(note)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(page, encoding="utf-8")
    print(out)
    if not args.no_open:
        subprocess.run(["open", out], check=True)


if __name__ == "__main__":
    main()
