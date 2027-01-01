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
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from datetime import date, datetime, timezone
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit

SKILL_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(SKILL_DIR.parent / "render-note"))

from render_note import ROOT, find_note  # noqa: E402

BUILD_DIR = ROOT / "build"
CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"

# Sections that are unnumbered in the PDF.
UNNUMBERED_SECTIONS = {"references", "lean-formalization"}

# Single URL printed in full in every PDF's Lean formalization section.
LEAN_URL = "https://prideout.net/math/"

PANDOC_OPTIONS = [
    "--standalone",
    "--number-sections",
    "--metadata=author:Philip Rideout",
    f"--include-in-header={SKILL_DIR / 'style.tex'}",
    "--variable=documentclass:article",
    "--variable=fontsize:11pt",
    "--variable=papersize:letter",
    "--variable=geometry:margin=1.15in",
    "--variable=colorlinks:true",
    "--variable=linkcolor:MidnightBlue",
    "--variable=urlcolor:MidnightBlue",
]

# The notes cite their references as [1], so label the list in the same way.
REFERENCE_LABELS = r"\begingroup\renewcommand{\labelenumi}{[\arabic{enumi}]}"

# The bold text that begins a theorem, such as "Lemma 2." or "Permanent theorem", but not
# "Proof of Lemma 2."
STATEMENT = re.compile(
    r"(?!proof\b)(.* )?(theorem|lemma|proposition|corollary|conjecture|claim)( \d+)?\.?", flags=re.IGNORECASE
)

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


def read_metadata(note: Path) -> dict:
    """The settings in the metadata.toml next to a note. The file and each setting are optional."""
    path = note.with_name("metadata.toml")
    if note.name == "abstract.md" or not path.is_file():
        return {}
    try:
        settings = tomllib.loads(path.read_text(encoding="utf-8"))
    except tomllib.TOMLDecodeError as error:
        sys.exit(f"{path}: {error}")
    types = {"date": date, "paper": bool, "unlisted": bool}
    for key, value in settings.items():
        if type(value) is not types.get(key):
            sys.exit(
                f"{path}: `{key}` is not a setting like `date = 2026-01-31`, "
                "`paper = true`, or `unlisted = true`."
            )
    return settings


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
        self.ast = self.parse(note)
        self.ast["blocks"] = self.blocks(self.sections(self.ast["blocks"]))
        self.inlines(self.ast["blocks"])
        abstract = note.with_name("abstract.md")
        if abstract.is_file() and abstract != note:
            blocks = self.parse(abstract)["blocks"]
            self.inlines(blocks)
            self.ast["meta"]["abstract"] = {"t": "MetaBlocks", "c": blocks}

    @staticmethod
    def parse(path: Path) -> dict:
        # The title is the only level 1 heading, so the sections move up by one level.
        command = ["pandoc", "--from=gfm+smart", "--to=json", "--shift-heading-level-by=-1", path]
        return json.loads(run(command, package="pandoc"))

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

    # Blocks: sections, theorems, figures, and diagrams.

    def sections(self, blocks: list[dict]) -> list[dict]:
        """Arrange the sections as in a paper, and leave out the table of contents."""
        kept: list[dict] = []
        numbered: list[dict] = []
        lean_blocks: list[dict] = []
        section = None
        for block in blocks:
            kind, content = block["t"], block.get("c")
            if kind == "Header" and content[0] == 1:
                section, classes, _ = content[1]
                if section in UNNUMBERED_SECTIONS:
                    classes.append("unnumbered")
                else:
                    numbered.append(block)
            if section is None and kind == "BulletList" and self.is_contents(content):
                continue
            if section == "references" and kind == "OrderedList":
                default = [content[0][0], {"t": "DefaultStyle"}, {"t": "DefaultDelim"}]
                kept += [
                    {"t": "RawBlock", "c": ["latex", REFERENCE_LABELS]},
                    {"t": kind, "c": [default, content[1]]},
                    {"t": "RawBlock", "c": ["latex", r"\endgroup"]},
                ]
                continue
            if section == "lean-formalization":
                lean_blocks.append(block)
            kept.append(block)
        if lean_blocks:
            self.format_lean_section(kept, lean_blocks)
        if len(numbered) == 1:  # A heading is of no use if it covers the whole text.
            kept = [block for block in kept if block is not numbered[0]]
        return kept

    def format_lean_section(self, kept: list[dict], lean_blocks: list[dict]) -> None:
        """Replace relative file links in Lean formalization with one printed landing URL."""
        self.unwrap_local_links(lean_blocks)
        if LEAN_URL in json.dumps(lean_blocks):
            return
        url_link = {"t": "Link", "c": [["", [], []], [{"t": "Str", "c": LEAN_URL}], [LEAN_URL, ""]]}
        note_para = {
            "t": "Para",
            "c": [
                {"t": "Str", "c": "The"}, {"t": "Space"},
                {"t": "Str", "c": "Lean"}, {"t": "Space"},
                {"t": "Str", "c": "source"}, {"t": "Space"},
                {"t": "Str", "c": "is"}, {"t": "Space"},
                {"t": "Str", "c": "available"}, {"t": "Space"},
                {"t": "Str", "c": "at"}, {"t": "Space"},
                url_link, {"t": "Str", "c": "."},
            ],
        }
        insert_at = kept.index(lean_blocks[0]) + 1
        kept.insert(insert_at, note_para)

    def unwrap_local_links(self, node: object) -> None:
        """Turn relative links to files in the repo into plain text."""
        if isinstance(node, list):
            i = 0
            while i < len(node):
                child = node[i]
                if isinstance(child, dict) and child.get("t") == "Link":
                    url = child["c"][2][0]
                    if self.local_path(url) is not None:
                        inner = child["c"][1]
                        self.unwrap_local_links(inner)
                        node[i : i + 1] = inner
                        i += len(inner)
                        continue
                self.unwrap_local_links(child)
                i += 1
        elif isinstance(node, dict):
            self.unwrap_local_links(node.get("c"))

    def blocks(self, blocks: list[dict]) -> list[dict]:
        result: list[dict] = []
        rest = list(blocks)
        while rest:
            block = rest.pop(0)
            kind, content = block["t"], block.get("c")
            if kind == "Para" and [i["t"] for i in content] == ["Image"]:
                result += self.figure(content[0], self.take_caption(rest))
            elif self.is_display_math(block) and result and result[-1]["t"] == "Para":
                # Part of the sentence before it, so do not let a page break separate them.
                result[-1]["c"] += [{"t": "SoftBreak"}, *content]
            elif kind == "CodeBlock" and "mermaid" in content[0][1]:
                image = {"t": "Image", "c": [["", [], []], [], [self.diagram(content[1]), ""]]}
                caption = self.take_caption(rest)
                result += self.captioned(image, caption, f"fig:diagram{self.image_count}") if caption else [
                    {"t": "RawBlock", "c": ["latex", r"\begin{figure}\centering"]},
                    {"t": "Plain", "c": [image]},
                    {"t": "RawBlock", "c": ["latex", r"\end{figure}"]},
                ]
            elif kind == "BlockQuote" and self.is_statement(content[0]):
                rest[:0] = content  # The italics set it off from the text, as for other theorems.
            elif kind == "BlockQuote":
                result.append({"t": kind, "c": self.blocks(content)})
            elif kind == "BulletList":
                result.append({"t": kind, "c": [self.blocks(item) for item in content]})
            elif kind == "OrderedList":
                result.append({"t": kind, "c": [content[0], [self.blocks(item) for item in content[1]]]})
            else:
                result.append(block)
        return self.statements(result)

    @staticmethod
    def is_statement(block: dict) -> bool:
        if block["t"] != "Para" or block["c"][0]["t"] != "Strong":
            return False
        return STATEMENT.fullmatch(words(block["c"][0]["c"])) is not None

    def statements(self, blocks: list[dict]) -> list[dict]:
        """Set each theorem in italics, along with a list that comes right after it."""
        result: list[dict] = []
        rest = list(blocks)
        while rest:
            block = rest.pop(0)
            if not self.is_statement(block):
                result.append(block)
                continue
            text, in_italics = self.statement(block["c"])
            result += [
                {"t": "RawBlock", "c": ["latex", r"\begin{statement}"]},
                {"t": "Para", "c": text},
            ]
            while rest and rest[0]["t"] in ("BulletList", "OrderedList"):
                block = rest.pop(0)
                items = block["c"] if block["t"] == "BulletList" else block["c"][1]
                for part in (part for item in items for part in item):
                    if in_italics and part["t"] in ("Para", "Plain"):
                        part["c"] = self.without_italics(part["c"])
                result.append(block)
            result.append({"t": "RawBlock", "c": ["latex", r"\end{statement}"]})
        return result

    @staticmethod
    def without_italics(inlines: list[dict]) -> list[dict]:
        return [part for t in inlines for part in (t["c"] if t["t"] == "Emph" else [t])]

    @classmethod
    def statement(cls, inlines: list[dict]) -> tuple[list[dict], bool]:
        """Keep the source of a theorem, which is in parentheses after its name, upright.

        Also tell whether the theorem is already in italics in the note. If so, they are removed,
        since the PDF sets the whole theorem in italics, and italics within those are upright.
        """
        name, text = inlines[:1], inlines[1:]
        if words(text[:2]).startswith(" ("):
            end = next((i for i, t in enumerate(text, 1) if ")" in words([t])), 0)
            upright = [{"t": "RawInline", "c": ["latex", tex]} for tex in (r"{\upshape ", "}")]
            name += [text[0], upright[0], *text[1:end], upright[1]]
            text = text[end:]
        kinds = [t["t"] for t in text]
        in_italics = kinds[:2] == ["Space", "Emph"] and set(kinds) <= {
            "Space", "SoftBreak", "Emph", "Math", "RawInline"
        }  # Other than formulas, there is no text outside of the italics.
        return name + (cls.without_italics(text) if in_italics else text), in_italics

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

    def take_caption(self, rest: list[dict]) -> tuple[int, list[dict]] | None:
        """Remove the caption of a figure from the blocks that follow it, if it has one."""
        caption = self.caption(rest[0]) if rest else None
        if caption:
            rest.pop(0)
        return caption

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
        self.figures[path] = f"fig:{path.stem}"
        return self.captioned(image, caption, self.figures[path])

    @staticmethod
    def captioned(image: dict, caption: tuple[int, list[dict]], label: str) -> list[dict]:
        number, text = caption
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

    # Inlines, at any depth: links, formulas, and the symbols used in code.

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
            elif kind == "Math" and content[0]["t"] == "DisplayMath":
                content[1] = self.display_math(content[1])
            elif kind == "Math" and content[1].strip() in (r"\square", r"\blacksquare"):
                node.update(t="RawInline", c=["latex", rf"\proofend{{{content[1].strip()}}}"])
            self.inlines(content)

    @staticmethod
    def display_math(tex: str) -> str:
        """Move an equation number or the end of a proof to the right margin."""
        tex = re.sub(r"\\qquad\s*\((\d+)\)\s*$", r"\\tag{\1}", tex)
        return re.sub(r"\\qquad\s*(\\(?:black)?square)\s*$", r"\\tag*{$\1$}", tex)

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
    """Exit if characters are missing from the PDF, and warn about layout issues."""
    missing = sorted(set(re.findall(r"Missing character: There is no (\S+)", log)))
    if missing:
        sys.exit(f"The fonts lack these characters, so no PDF was written: {' '.join(missing)}")
    for width, where in re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide\) (.*)", log):
        if float(width) > 5:
            print(f"warning: {float(width):.0f}pt too wide: {where}", file=sys.stderr)
    if match := re.search(r"LASTPAGE_PT=([\d.]+)pt", log):
        height = float(match[1])
        if 0 < height < 130:
            print(
                f"warning: last page is nearly empty ({height:.0f}pt of text); "
                "avoid small trailing leaks",
                file=sys.stderr,
            )


def typeset(note: Path) -> list[Path]:
    """Write the PDF of a note to the build folder, and to paper.pdf if its metadata says so."""
    metadata = read_metadata(note)
    environment = dict(os.environ)
    with tempfile.TemporaryDirectory() as folder:
        work_dir = Path(folder)
        source = work_dir / "note.tex"
        document = Document(note, work_dir)
        if day := metadata.get("date"):
            text = f"{day:%B} {day.day}, {day.year}"
            document.ast["meta"]["date"] = {"t": "MetaInlines", "c": [{"t": "Str", "c": text}]}
            # Also use this date inside the file, so that the same note gives the same PDF.
            noon = datetime(day.year, day.month, day.day, 12, tzinfo=timezone.utc)
            environment["SOURCE_DATE_EPOCH"] = str(int(noon.timestamp()))
        source.write_text(document.latex(), encoding="utf-8")
        run(
            ["tectonic", "-X", "compile", "--keep-logs", source.name],
            package="tectonic", cwd=work_dir, env=environment,
        )
        check_log((work_dir / "note.log").read_text(encoding="utf-8", errors="replace"))
        paths = [BUILD_DIR / note.parent.name / f"{note.stem}.pdf"]
        if metadata.get("paper"):
            paths.append(note.with_name("paper.pdf"))
        for path in paths:
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(work_dir / "note.pdf", path)
    return paths


def main() -> None:
    parser = argparse.ArgumentParser(description="Typeset a note as a PDF.")
    parser.add_argument("note", nargs="?", help="note number, name, or path")
    parser.add_argument("--no-open", action="store_true", help="only write the PDF")
    args = parser.parse_args()

    paths = typeset(find_note(args.note))
    print(*paths, sep="\n")
    if not args.no_open:
        subprocess.run(["open", paths[0]], check=True)


if __name__ == "__main__":
    main()
