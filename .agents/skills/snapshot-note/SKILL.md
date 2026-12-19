---
name: snapshot-note
description: Bundle one of this repo's math notes into a zip file with its PDF and a minimal Lean project that builds on its own. Use when the user asks to snapshot, bundle, package, archive, or share a note (e.g. "snapshot note 6", "zip up the antimagic note with its Lean code").
---

# Snapshot a note

Run this from the root of the repo:

```sh
uv run .agents/skills/snapshot-note/snapshot_note.py NOTE
```

`NOTE` is chosen as in the `pdf-note` skill, whose script makes the PDF, so this
skill has the same requirements.

The script writes `build/<number>/<name>-<date>.zip`, prints its path and contents,
and shows it in Finder. Another snapshot on the same day replaces it. Pass
`--no-open` to skip Finder. Tell the user the path and what is inside.

## Contents

- The PDF, made from the current state of the note.
- `README.md`, with the date, the commit, and how to check the Lean code.
- `lean`, if the note links to a file in the repo's `lean` folder. It has the linked
  files, the files of this repo that they import, a `lakefile.toml` that lists only
  those, the pinned versions of Lean and Mathlib, and the license of the code. Mathlib
  is not included.

The script builds this Lean project before it writes the zip, using the packages in
`lean/.lake`. If the build fails, there is no zip; report the error. If the packages
are missing, run `(cd lean && lake exe cache get && lake build)` first.
