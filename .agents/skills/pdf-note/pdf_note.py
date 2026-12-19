#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Typeset a note as a PDF with pandoc and LaTeX, and open it.

Usage: pdf_note.py [--no-open] NOTE

NOTE is a note number (1 or 0001), part of a note's filename, or a path.
"""

from __future__ import annotations

import argparse
import html
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit

SKILL_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SKILL_DIR.parent / "render-note"))

from render_note import ROOT, find_note  # noqa: E402

BUILD_DIR = ROOT / "build"
CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"

# Sections that are in the note on GitHub, but not in the PDF.
OMITTED_SECTIONS = {"lean-formalization"}

PANDOC_OPTIONS = [
    "--standalone",
    f"--include-in-header={SKILL_DIR / 'style.tex'}",
    "--variable=documentclass:article",
    "--variable=fontsize:11pt",
    "--variable=papersize:letter",
    "--variable=geometry:margin=1.15in",
    "--variable=colorlinks:true",
    "--variable=linkcolor:MidnightBlue",
    "--variable=urlcolor:MidnightBlue",
]

# List the sections only, but keep the subsections in the bookmarks.
CONTENTS = r"""{\hypersetup{linkcolor=black}\setcounter{tocdepth}{1}\tableofcontents}
\setcounter{tocdepth}{3}"""

MERMAID_PAGE = """\
<!DOCTYPE html>
<meta charset="utf-8">
<pre id="source">{{source}}</pre>
<div id="result"></div>
<script type="module">
  import mermaid from 'https://cdn.jsdelivr.net/npm/mermaid@11.17.2/dist/mermaid.esm.min.mjs';
  // HTML labels would be lost when the SVG is converted to PDF.
  mermaid.initialize({
    startOnLoad: false, theme: 'neutral', htmlLabels: false, flowchart: { htmlLabels: false },
  });
  const { svg } = await mermaid.render('diagram', document.getElementById('source').textContent);
  document.getElementById('result').innerHTML = svg;
</script>
"""


def run(command: list[str | Path], *, package: str, **options) -> str:
    """Run a command and return its output, or exit with its error message."""
    try:
        result = subprocess.run(command, capture_output=True, text=True, **options)
    except FileNotFoundError:
        sys.exit(f"{command[0]} is required: brew install {package}")
    except subprocess.TimeoutExpired:
        sys.exit(f"{command[0]} did not finish in time.")
    if result.returncode != 0:
        sys.exit(f"{command[0]} failed:\n{(result.stderr or result.stdout).strip()[-3000:]}")
    return result.stdout


def github_repo() -> str | None:
    """The page of this repo on GitHub."""
    result = subprocess.run(
        ["git", "-C", ROOT, "remote", "get-url", "origin"], capture_output=True, text=True
    )
    remote = re.fullmatch(
        r"(?:git@github\.com:|ssh://git@github\.com/|https://github\.com/)(.+?)(?:\.git)?/?",
        result.stdout.strip(),
    )
    return f"https://github.com/{remote[1]}" if remote else None


def github_url(path: Path) -> str | None:
    """The page of a file of this repo on GitHub, on the default branch."""
    repo = github_repo()
    if not repo or not path.is_relative_to(ROOT):
        return None
    return f"{repo}/blob/HEAD/{quote(str(path.relative_to(ROOT)))}"


def words(inlines: list[dict]) -> str:
    """The plain text of some inline elements, as far as captions need it."""
    return "".join(i["c"] if i["t"] == "Str" else " " for i in inlines)


class Document:
    """A note as a pandoc document, changed step by step into one for print."""

    def __init__(self, note: Path, work_dir: Path) -> None:
        self.note = note
        self.work_dir = work_dir
        self.figures: dict[Path, str] = {}  # The label of each figure, by its file.
        self.image_count = 0
        self.code = ""
        # The title is the only level 1 heading, so the sections move up by one level.
        self.ast = json.loads(
            run(
                ["pandoc", "--from=gfm+smart", "--to=json", "--shift-heading-level-by=-1", note],
                package="pandoc",
            )
        )
        self.ast["blocks"] = self.blocks(self.without_omitted(self.ast["blocks"]))
        self.inlines(self.ast["blocks"])

    def latex(self) -> str:
        symbols = sorted({ord(c) for c in self.code if ord(c) > 126})
        declarations = "".join(rf'\codesymbol{{"{symbol:X}}}' for symbol in symbols)
        header = self.work_dir / "symbols.tex"
        header.write_text(rf"\AtBeginDocument{{{declarations}}}" + "\n", encoding="utf-8")
        return run(
            ["pandoc", "--from=json", "--to=latex", *PANDOC_OPTIONS, f"--include-in-header={header}"],
            package="pandoc",
            input=json.dumps(self.ast),
        )

    def local_path(self, url: str) -> Path | None:
        """The file that a relative link points to, as GitHub resolves it."""
        parts = urlsplit(url)
        if parts.scheme or parts.netloc or not parts.path:
            return None
        path = unquote(parts.path)
        return (ROOT / path[1:] if path.startswith("/") else self.note.parent / path).resolve()

    # Blocks: sections, the table of contents, figures, and diagrams.

    @staticmethod
    def without_omitted(blocks: list[dict]) -> list[dict]:
        kept, omitting = [], False
        for block in blocks:
            if block["t"] == "Header" and block["c"][0] == 1:
                omitting = block["c"][1][0] in OMITTED_SECTIONS
            if not omitting:
                kept.append(block)
        return kept

    def blocks(self, blocks: list[dict]) -> list[dict]:
        result: list[dict] = []
        rest = list(blocks)
        while rest:
            block = rest.pop(0)
            kind, content = block["t"], block.get("c")
            if kind == "BulletList" and not self.has_heading(result) and self.is_contents(content):
                result.append({"t": "RawBlock", "c": ["latex", CONTENTS]})
            elif kind == "Para" and [i["t"] for i in content] == ["Image"]:
                caption = self.caption(rest[0]) if rest else None
                if caption:
                    rest.pop(0)
                result += self.figure(content[0], caption)
            elif self.is_display_math(block) and result and result[-1]["t"] == "Para":
                # Part of the sentence before it, so do not let a page break separate them.
                result[-1]["c"] += [{"t": "SoftBreak"}, *content]
            elif kind == "CodeBlock" and "mermaid" in content[0][1]:
                image = {"t": "Image", "c": [["", [], []], [], [self.diagram(content[1]), ""]]}
                result += [
                    {"t": "RawBlock", "c": ["latex", r"\begin{figure}\centering"]},
                    {"t": "Plain", "c": [image]},
                    {"t": "RawBlock", "c": ["latex", r"\end{figure}"]},
                ]
            elif kind == "BlockQuote":
                result.append({"t": kind, "c": self.blocks(content)})
            elif kind == "BulletList":
                result.append({"t": kind, "c": [self.blocks(item) for item in content]})
            elif kind == "OrderedList":
                result.append({"t": kind, "c": [content[0], [self.blocks(item) for item in content[1]]]})
            else:
                result.append(block)
        return result

    @staticmethod
    def has_heading(blocks: list[dict]) -> bool:
        return any(b["t"] == "Header" for b in blocks)

    @staticmethod
    def is_display_math(block: dict) -> bool:
        return (
            block["t"] == "Para"
            and [i["t"] for i in block["c"]] == ["Math"]
            and block["c"][0]["c"][0]["t"] == "DisplayMath"
        )

    @staticmethod
    def is_contents(items: list[list[dict]]) -> bool:
        """Whether a list has nothing but links to sections."""
        return all(
            len(item) == 1
            and [i["t"] for i in item[0].get("c", [])] == ["Link"]
            and item[0]["c"][0]["c"][2][0].startswith("#")
            for item in items
        )

    @staticmethod
    def caption(block: dict) -> tuple[int, list[dict]] | None:
        """The number and text of a caption such as `*Figure 2: A graph.*`."""
        if block["t"] != "Para" or [i["t"] for i in block["c"]] != ["Emph"]:
            return None
        inlines = block["c"][0]["c"]
        number = re.fullmatch(r"Figure (\d+)[:.] ", words(inlines[:4]) if len(inlines) > 4 else "")
        return (int(number[1]), inlines[4:]) if number else None

    def figure(self, image: dict, caption: tuple[int, list[dict]] | None) -> list[dict]:
        url = image["c"][2][0]
        path = self.local_path(url)
        if path is None or not path.is_file():
            sys.exit(f"Not an image in this repo: {url}")
        image["c"][2][0] = self.image(path)
        if not caption:
            return [{"t": "Para", "c": [image]}]
        number, text = caption
        self.figures[path] = label = f"fig:{path.stem}"
        return [
            {"t": "RawBlock", "c": ["latex", rf"\setcounter{{figure}}{{{number - 1}}}"]},
            {
                "t": "Figure",
                "c": [[label, [], []], [None, [{"t": "Plain", "c": text}]], [{"t": "Plain", "c": [image]}]],
            },
        ]

    def image(self, path: Path) -> str:
        """Copy an image to the work folder, in a format that LaTeX can include."""
        self.image_count += 1
        if path.suffix.lower() == ".svg":
            name = f"image{self.image_count}.pdf"
            run(["rsvg-convert", "--format=pdf", "--output", self.work_dir / name, path], package="librsvg")
        else:
            name = f"image{self.image_count}{path.suffix.lower()}"
            shutil.copy(path, self.work_dir / name)
        return name

    def diagram(self, source: str) -> str:
        """Draw a Mermaid diagram in headless Chrome, and return the image."""
        if not Path(CHROME).exists():
            sys.exit("Google Chrome is required for Mermaid diagrams: brew install --cask google-chrome")
        page = self.work_dir / "diagram.html"
        page.write_text(MERMAID_PAGE.replace("{{source}}", html.escape(source)), encoding="utf-8")
        dom = run(
            [
                CHROME, "--headless", f"--user-data-dir={self.work_dir / 'chrome'}",
                "--virtual-time-budget=60000", "--dump-dom", page.as_uri(),
            ],
            package="--cask google-chrome",
            timeout=120,
        )
        svg = re.search(r'<div id="result">(<svg.*?</svg>)</div>', dom, flags=re.DOTALL)
        if not svg:
            sys.exit("Mermaid could not draw a diagram. Check its syntax and the network connection.")
        path = self.work_dir / "diagram.svg"
        # Each word is an element of its own that starts with a space.
        path.write_text(svg[1].replace("<text ", '<text xml:space="preserve" '), encoding="utf-8")
        return self.image(path)

    # Inlines, at any depth: links, and the symbols used in code.

    def inlines(self, node: object) -> None:
        if isinstance(node, list):
            for child in node:
                self.inlines(child)
        elif isinstance(node, dict):
            kind, content = node.get("t"), node.get("c")
            if kind in ("Code", "CodeBlock"):
                self.code += content[1]
            elif kind == "Link":
                content[2][0] = self.link(content[2][0])
            self.inlines(content)

    def link(self, url: str) -> str:
        """Point a link within the repo at a figure in the PDF, or at GitHub."""
        path = self.local_path(url)
        if path is None:
            return url
        if path in self.figures:
            return f"#{self.figures[path]}"
        fragment = urlsplit(url).fragment
        target = github_url(path)
        if target is None:
            sys.exit(f"Cannot turn the link {url} into a GitHub URL.")
        return f"{target}#{fragment}" if fragment else target


def check_log(log: str) -> None:
    """Exit if characters are missing from the PDF, and warn about wide lines."""
    missing = sorted(set(re.findall(r"Missing character: There is no (\S+)", log)))
    if missing:
        sys.exit(f"The fonts lack these characters, so no PDF was written: {' '.join(missing)}")
    for width, where in re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide\) (.*)", log):
        if float(width) > 5:
            print(f"warning: {float(width):.0f}pt too wide: {where}", file=sys.stderr)


def typeset(note: Path) -> Path:
    """Write the PDF of a note to the build folder, and return its path."""
    with tempfile.TemporaryDirectory() as folder:
        work_dir = Path(folder)
        source = work_dir / "note.tex"
        source.write_text(Document(note, work_dir).latex(), encoding="utf-8")
        run(["tectonic", "-X", "compile", "--keep-logs", source.name], package="tectonic", cwd=work_dir)
        check_log((work_dir / "note.log").read_text(encoding="utf-8", errors="replace"))
        out = BUILD_DIR / note.parent.name / f"{note.stem}.pdf"
        out.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(work_dir / "note.pdf", out)
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Typeset a note as a PDF.")
    parser.add_argument("note", nargs="?", help="note number, name, or path")
    parser.add_argument("--no-open", action="store_true", help="only write the PDF")
    args = parser.parse_args()

    out = typeset(find_note(args.note))
    print(out)
    if not args.no_open:
        subprocess.run(["open", out], check=True)


if __name__ == "__main__":
    main()
