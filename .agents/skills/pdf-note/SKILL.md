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
user the path, and report any warnings about lines that are too wide or nearly
empty trailing pages.

If the metadata block at the top of the note has `pdf: true`, then the script also
writes the PDF to `paper.pdf` in the note's folder. That copy is checked in, so tell
the user if it changed.

It needs `brew install pandoc tectonic librsvg`, and Google Chrome for notes with
Mermaid diagrams. The first run downloads LaTeX packages. If a tool is missing,
ask the user before installing it.

## How the PDF differs from the note on GitHub

- The `Lean formalization` section is included (unnumbered), with relative
  file links turned into plain text and a single full URL
  `https://prideout.net/math/` printed out.
- Below the title are the author and a line that says "AI assisted".
  They are the same for every note; see `pdf_note.py` and `style.tex`.
- If the note's metadata block has a date, such as `date: 2026-01-31`, it is shown
  there too. It stays the same when the note changes; do not update it unless the user
  asks. The same note then always gives the same file, byte for byte.
- The `abstract` in the metadata block is set as an abstract.
- The list of links at the top is left out. The PDF has bookmarks instead.
- Sections are numbered, except for `References` and `Lean formalization`. If
  a note has only one other section, such as `Introduction`, then the heading
  of that section is left out.
- References are labeled `[1]` instead of `1.`, as they are cited in the text.
- A paragraph that begins with a name like `**Lemma 2.**` or `**Permanent theorem**`
  is set in italics, and so is a list right below it. Any other paragraph after it
  is not, so keep the statement of a theorem in one paragraph.
- Squares at the ends of proofs and equation numbers like `\qquad (1)` go to the
  right margin.
- A paragraph like `*Figure 2. A graph.*` right below an image or a Mermaid diagram
  becomes its caption.
  LaTeX may move a figure to the next page if it does not fit.
- Links to other files of the repo go to the default branch on GitHub.
- Pandoc reads the Markdown, not GitHub, so a formula can look right here and still
  be broken on GitHub. Use the `render-note` skill to check for that.

The page design is in `style.tex`. If the script reports characters that the fonts
lack, no PDF is written; choose another font there rather than editing the note.
