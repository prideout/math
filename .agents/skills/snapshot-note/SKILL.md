---
name: snapshot-note
description: Bundle the Lean code of one of this repo's math notes into a zip file, as a minimal Lean project that builds on its own. Use when the user asks to snapshot, bundle, package, or archive a note or its Lean code (e.g. "snapshot note 6", "zip up the Lean code of the antimagic note"). For a PDF, use pdf-note instead.
---

# Snapshot a note

Run this from the root of the repo:

```sh
uv run .agents/skills/snapshot-note/snapshot_note.py NOTE
```

`NOTE` is chosen as in the `pdf-note` skill. The script needs Lean, but none of the
tools for PDFs. If the note links to no Lean code, there is nothing to snapshot, and
the script says so.

The script writes `build/<number>/<name>-lean.zip`, prints its path and contents, and
shows it in Finder. It replaces the previous snapshot of the note. Pass `--no-open`
to skip Finder. Tell the user the path and what is inside.

## Contents

The zip has a single folder, `lean`, and no PDF. The folder has:

- The files in the repo's `lean` folder that the note links to, and the files of this
  repo that they import. A subfolder of `lean` with a `LICENSE` holds code by another
  author, which keeps its own `LICENSE` and `README.md`. Other subfolders hold modules
  of the notes, such as `lean/Tutte`, under the license of this repo.
- A `lakefile.toml` that lists only those, the pinned versions of Lean and Mathlib, and
  the license of the code. Mathlib is not included.
- `README.md`, with a link to the note, the date, the commit, and how to check the code.

The script builds this Lean project before it writes the zip, using the packages in
`lean/.lake`. If the build fails, there is no zip; report the error. If the packages
are missing, run `(cd lean && lake exe cache get && lake build)` first.
