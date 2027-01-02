"""Read the metadata block at the top of a note.

It is YAML between two `---` lines, which both Hugo and GitHub understand.
Scripts that import this need `pyyaml`.
"""

from __future__ import annotations

import re
import sys
from datetime import date
from pathlib import Path

import yaml

TYPES = {"date": date, "pdf": bool, "unlisted": bool, "abstract": str}
BLOCK = re.compile(r"\A---\n(.*?)^---\n\n?", flags=re.MULTILINE | re.DOTALL)


def read_note(path: Path) -> tuple[dict, str]:
    """The metadata of a note, and the Markdown below it. The block and each key are optional."""
    text = path.read_text(encoding="utf-8")
    block = BLOCK.match(text)
    if not block:
        return {}, text
    try:
        metadata = yaml.safe_load(block[1])
    except yaml.YAMLError as error:
        sys.exit(f"{path}: {error}")
    if not isinstance(metadata, dict):
        sys.exit(f"{path}: the metadata block has no `key: value` lines.")
    for key, value in metadata.items():
        if type(value) is not TYPES.get(key):
            sys.exit(
                f"{path}: `{key}` is not metadata like `date: 2026-01-31`, "
                "`pdf: true`, `unlisted: true`, or `abstract: >-`."
            )
    return metadata, text[block.end() :]
