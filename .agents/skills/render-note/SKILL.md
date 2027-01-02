---
name: render-note
description: Render one of this repo's math notes to HTML with GitHub's Markdown renderer and open it in the browser. Use when the user asks to render, preview, view, or open a note (e.g. "render note 1", "show me the antimagic note").
---

# Render a note

Run this from the root of the repo:

```sh
uv run .agents/skills/render-note/render_note.py NOTE
```

`NOTE` is a note number (`1` or `0001`), part of the note's filename
(`antimagic`), or a path to a Markdown file. If the user did not name a note,
use the one being worked on in this conversation. If that is unclear, run the
script without an argument to list the notes, then ask.

The script sends the Markdown to GitHub's API with `gh`, writes a styled page to
a fixed path in the temp directory, prints that path, and opens it with `open`.
After editing a note, run it again; the path is the same for a given note. Pass
`--no-open` to write the page without opening it.

Tell the user which note was opened and the path of the HTML file. If the script
fails, report its error; do not substitute another Markdown renderer, since the
point is to see what GitHub produces. If `gh` is not logged in, ask the user to
run `gh auth login`.

## What is and isn't GitHub's

GitHub's API does not read the metadata block at the top of a note, so the script
draws the table that github.com shows for it. The values in that table are plain
text apart from math, which has to be written as `$…$`.

The HTML comes from GitHub, so Markdown that mangles TeX shows up here just as it
does on github.com. The page around it is an approximation: the TeX is typeset by
stock MathJax, which may accept macros that GitHub blocks, and the styles and
Mermaid diagrams come from public packages. Loading the page needs a network
connection.

Figures are embedded when the page is written, so run the script again after
regenerating them. A link to a figure jumps to it within the page.
