#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = []
# ///
"""Bundle a note's PDF and the Lean code that it needs into a zip file.

Usage: snapshot_note.py [--no-open] NOTE

NOTE is a note number (1 or 0001), part of a note's filename, or a path.
"""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import zipfile
from datetime import date
from pathlib import Path
from urllib.parse import unquote

SKILLS_DIR = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(SKILLS_DIR / "render-note"), str(SKILLS_DIR / "pdf-note")]

from pdf_note import BUILD_DIR, github_repo, typeset  # noqa: E402
from render_note import ROOT, find_note  # noqa: E402

LEAN_DIR = ROOT / "lean"
PROJECT_FILES = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "LICENSE"]


def lean_files(note: Path) -> list[Path]:
    """The Lean files that a note links to, and those that they import from this repo."""
    links = re.findall(r"\]\((?!\w+:)([^)\s#]+\.lean)(?:#[^)]*)?\)", note.read_text(encoding="utf-8"))
    pending = [
        (ROOT / unquote(link[1:]) if link.startswith("/") else note.parent / unquote(link)).resolve()
        for link in links
    ]
    found: set[Path] = set()
    while pending:
        path = pending.pop()
        if path in found:
            continue
        if not path.is_file() or not path.is_relative_to(LEAN_DIR):
            sys.exit(f"Not a Lean file of this repo: {path}")
        found.add(path)
        imports = re.findall(
            r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)",
            path.read_text(encoding="utf-8"),
            flags=re.MULTILINE,
        )
        files = [LEAN_DIR / (name.replace(".", "/") + ".lean") for name in imports]
        pending += [file for file in files if file.is_file()]
    return sorted(found)


def lake_config(files: list[Path]) -> str:
    """This repo's Lake configuration, with only the given files as modules."""
    modules = [".".join(f.relative_to(LEAN_DIR).with_suffix("").parts) for f in files]
    roots = "roots = [" + ", ".join(f'"{m}"' for m in modules) + "]"
    text = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    text = re.sub(r"^roots\s*=\s*\[[^\]]*\].*$", lambda _: roots, text, flags=re.MULTILINE)
    if [lib.get("roots") for lib in tomllib.loads(text).get("lean_lib", [])] != [modules]:
        sys.exit("Expected lakefile.toml to have one lean_lib, with a list of roots.")
    return text


def check_build(project: Path) -> None:
    """Build the bundled project, with the packages that this repo already has."""
    packages = LEAN_DIR / ".lake" / "packages"
    if not packages.is_dir():
        sys.exit("Build the Lean code once, so that the snapshot can be checked: (cd lean && lake build)")
    (project / ".lake").mkdir()
    (project / ".lake" / "packages").symlink_to(packages)
    try:
        result = subprocess.run(["lake", "build"], cwd=project, capture_output=True, text=True)
    except FileNotFoundError:
        sys.exit("lake is required: https://lean-lang.org/install/")
    output = (result.stdout + result.stderr).strip()
    if result.returncode != 0:
        sys.exit(f"The bundled Lean code does not build, so no zip was written:\n{output[-3000:]}")
    if "warning:" in output:
        print(output, file=sys.stderr)
    shutil.rmtree(project / ".lake")  # Removes the link to the packages, not the packages.


def git(*arguments: str | Path) -> str:
    return subprocess.run(["git", "-C", ROOT, *arguments], capture_output=True, text=True).stdout.strip()


def readme(note: Path, files: list[Path]) -> str:
    """Say what is in the zip, where it comes from, and how to check the code."""
    heading = re.search(r"^# (.+)$", note.read_text(encoding="utf-8"), flags=re.MULTILINE)
    changed = git("status", "--porcelain", "--", note.parent, *files, *(LEAN_DIR / c for c in PROJECT_FILES))
    source = "uncommitted changes to commit" if changed else "commit"
    text = f"""\
# {heading[1] if heading else note.stem}

Snapshot taken on {date.today()} from {source} {git("rev-parse", "HEAD")[:12]}
of {github_repo() or ROOT.name}.

- `{note.stem}.pdf`: the note.
"""
    if files:
        names = ", ".join(f"`{f.relative_to(LEAN_DIR)}`" for f in files)
        text += f"""\
- `lean`: the Lean code that accompanies it ({names}), under the Apache 2.0
  license. The license does not cover the note.

To check the Lean code, [install Lean](https://lean-lang.org/install/), then run
this in the `lean` folder. The first command downloads several GB of Mathlib.

```sh
lake exe cache get
lake build
```
"""
    return text


def snapshot(note: Path) -> Path:
    """Write the zip of a note to the build folder, and return its path."""
    files = lean_files(note)
    if not files:
        print("This note links to no Lean code, so the zip has only the PDF.", file=sys.stderr)
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp) / note.stem
        folder.mkdir()
        if files:
            project = folder / "lean"
            for path in [*files, *(LEAN_DIR / name for name in PROJECT_FILES)]:
                target = project / path.relative_to(LEAN_DIR)
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy(path, target)
            (project / "lakefile.toml").write_text(lake_config(files), encoding="utf-8")
            check_build(project)
        shutil.copy(typeset(note), folder)
        (folder / "README.md").write_text(readme(note, files), encoding="utf-8")

        out = BUILD_DIR / note.parent.name / f"{note.stem}-{date.today()}.zip"
        with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as archive:
            for path in sorted(folder.rglob("*")):
                if path.is_file():
                    archive.write(path, path.relative_to(temp))
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Bundle a note's PDF and Lean code.")
    parser.add_argument("note", nargs="?", help="note number, name, or path")
    parser.add_argument("--no-open", action="store_true", help="do not show the zip in Finder")
    args = parser.parse_args()

    out = snapshot(find_note(args.note))
    print(out)
    with zipfile.ZipFile(out) as archive:
        for entry in archive.infolist():
            print(f"  {entry.file_size:>8}  {entry.filename}")
    if not args.no_open:
        subprocess.run(["open", "-R", out], check=True)


if __name__ == "__main__":
    main()
