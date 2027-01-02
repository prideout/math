#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyyaml"]
# ///
"""Bundle the Lean code of a note into a zip file, as a project that builds on its own.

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

from pdf_note import BUILD_DIR, github_repo, github_url  # noqa: E402
from render_note import ROOT, find_note  # noqa: E402

LEAN_DIR = ROOT / "lean"
PROJECT_FILES = ["lakefile.toml", "lake-manifest.json", "lean-toolchain", "LICENSE"]
LIBRARY_FILES = ["LICENSE", "README.md"]  # Required in every subfolder by another author.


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


def folder_of(file: Path) -> Path:
    """The subfolder of the lean folder that a file is in, or the lean folder itself."""
    parts = file.relative_to(LEAN_DIR).parts
    return LEAN_DIR / parts[0] if len(parts) > 1 else LEAN_DIR


def is_by_other_author(folder: Path) -> bool:
    """A subfolder with a license of its own holds a library by another author.

    Other subfolders hold modules of this repo's notes, under this repo's license.
    """
    return folder != LEAN_DIR and (folder / "LICENSE").is_file()


def split_files(files: list[Path]) -> tuple[list[Path], list[Path]]:
    """This repo's own files, and the subfolders with code by other authors."""
    own = [f for f in files if not is_by_other_author(folder_of(f))]
    folders = sorted({folder_of(f) for f in files if is_by_other_author(folder_of(f))})
    return own, folders


def lake_config(files: list[Path]) -> str:
    """This repo's Lake configuration, with only the libraries and modules that the files need."""
    own, folders = split_files(files)
    modules = [f.stem for f in own if f.parent == LEAN_DIR]
    parts = sorted({folder_of(f).name for f in own if f.parent != LEAN_DIR})
    roots = "roots = [" + ", ".join(f'"{m}"' for m in modules) + "]"
    globs = "globs = [" + ", ".join(f'"{name}.*"' for name in parts) + "]"
    text = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    start, *libraries = re.split(r"^(?=\[\[lean_lib\]\])", text, flags=re.MULTILINE)
    kept = []
    for library in libraries:
        config = tomllib.loads(library)["lean_lib"][0]
        if "roots" in config:
            kept.append(re.sub(r"^roots\s*=\s*\[[^\]]*\].*$", lambda _: roots, library, flags=re.MULTILINE))
        elif LEAN_DIR / config["name"] in folders:
            kept.append(library)
        elif parts and not any(is_by_other_author(LEAN_DIR / g.split(".")[0]) for g in config["globs"]):
            kept.append(re.sub(r"^globs\s*=\s*\[[^\]]*\]", lambda _: globs, library, flags=re.MULTILINE))
    text = (start + "".join(kept)).rstrip() + "\n"
    result = tomllib.loads(text).get("lean_lib", [])
    expected = 1 + len(folders) + (1 if parts else 0)
    if [lib["roots"] for lib in result if "roots" in lib] != [modules] or len(result) != expected:
        sys.exit(
            "Expected lakefile.toml to have one lean_lib with a list of roots, one for each subfolder"
            " by another author, and one for the subfolders of the notes."
        )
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
    """Say what the code is, where it comes from, and how to check it."""
    heading = re.search(r"^# (.+)$", note.read_text(encoding="utf-8"), flags=re.MULTILINE)
    title = heading[1] if heading else note.stem
    url = github_url(note)
    own, folders = split_files(files)
    names = [f.relative_to(LEAN_DIR).as_posix() for f in own]
    changed = git("status", "--porcelain", "--", *files, *folders, *(LEAN_DIR / c for c in PROJECT_FILES))
    source = "uncommitted changes to commit" if changed else "commit"
    text = f"""\
# Lean code for a note

This code accompanies the note
{f"[{title}]({url})" if url else title}.

Snapshot taken on {date.today()} from {source} {git("rev-parse", "HEAD")[:12]}
of {github_repo() or ROOT.name}.

- {", ".join(f"`{name}`" for name in names)}: under the Apache 2.0 license in `LICENSE`.
"""
    for folder in folders:
        text += f"""\
- `{folder.name}`: code by another author that it uses, under its own license.
  See the `README.md` in this folder.
"""
    return text + """\

To check the code, [install Lean](https://lean-lang.org/install/), then run this
in the folder of this file. The first command downloads several GB of Mathlib.

```sh
lake exe cache get
lake build
```
"""


def snapshot(note: Path) -> Path:
    """Write the zip of a note to the build folder, and return its path."""
    files = lean_files(note)
    if not files:
        sys.exit("This note links to no Lean code, so there is nothing to snapshot.")
    with tempfile.TemporaryDirectory() as temp:
        project = Path(temp) / "lean"
        extras = [folder / name for folder in split_files(files)[1] for name in LIBRARY_FILES]
        for path in [*files, *extras, *(LEAN_DIR / name for name in PROJECT_FILES)]:
            target = project / path.relative_to(LEAN_DIR)
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(path, target)
        (project / "lakefile.toml").write_text(lake_config(files), encoding="utf-8")
        check_build(project)
        (project / "README.md").write_text(readme(note, files), encoding="utf-8")

        out = BUILD_DIR / note.parent.name / f"{note.stem}-lean.zip"
        out.parent.mkdir(parents=True, exist_ok=True)
        with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as archive:
            for path in sorted(project.rglob("*")):
                if path.is_file():
                    archive.write(path, path.relative_to(temp))
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="Bundle the Lean code of a note.")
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
