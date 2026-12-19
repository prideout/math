---
name: pdf-note
description: Typeset one of this repo's math notes as a PDF that looks like a paper, using pandoc and LaTeX. Use when the user asks for a PDF, a printable version, or a paper version of a note (e.g. "make a PDF of note 6", "export the antimagic note").
---

# Make a PDF of a note

Run this from the root of the repo:

```sh
uv run .agents/skills/pdf-note/pdf_note.py NOTE
```

`NOTE` is a note number (`1` or `0001`), part of the note's filename
(`antimagic`), or a path to a Markdown file. If the user did not name a note,
use the one being worked on in this conversation. If that is unclear, run the
script without an argument to list the notes, then ask.

The script writes `build/<number>/<name>.pdf`, prints that path, and opens the
PDF. Git ignores the `build` folder. Pass `--no-open` to skip opening it. Tell the
user the path, and report any warnings about lines that are too wide.

It needs `brew install pandoc tectonic librsvg`, and Google Chrome for notes with
Mermaid diagrams. The first run downloads LaTeX packages. If a tool is missing,
ask the user before installing it.

## How the PDF differs from the note on GitHub

- The `Lean formalization` section is left out. Keep it in the Markdown.
- The list of links at the top becomes a table of contents with page numbers.
- A paragraph like `*Figure 2. A graph.*` right below an image becomes its caption.
  LaTeX may move a figure to the next page if it does not fit.
- Links to other files of the repo go to the default branch on GitHub.
- Pandoc reads the Markdown, not GitHub, so a formula can look right here and still
  be broken on GitHub. Use the `render-note` skill to check for that.

The page design is in `style.tex`. If the script reports characters that the fonts
lack, no PDF is written; choose another font there rather than editing the note.
