This repo is a collection of math notes (theorems, conjectures, and proofs)
written in Markdown that is wrapped to 80 columns and renders nicely with the
GitHub Markdown Renderer. It also has accompanying scripts and Lean code.

The README.md at the root has a table of the listed notes (omitting any marked
`unlisted: true`). Each note's title is plain text, followed by an `[[md]](…)`
link to its md file.

In general when writing code, it is acceptable to assume it is only invoked on
macOS (no need for cross platform considerations). However all Python scripts
should use `uv`, not system Python.

Agent skills live in `/.agents/skills/<name>`, where most agents look for them.
Claude Code only looks in `/.claude/skills`, so give each skill a symlink there:
`ln -s ../../.agents/skills/<name> .claude/skills/<name>`.

# Notes

Directly below its title, each note should have a table of contents: a bulleted
list that links to every `##` section, e.g. `- [Introduction](#introduction)`.
Keep it in sync when adding, renaming, or removing sections.

Notes should be independent of each other. Each one should define the terms it
uses and make sense on its own, without linking to other notes, relying on their
results, or mentioning their place in the collection (e.g. "the next note").

Each note starts with a Hugo-style YAML metadata block, above its title. It has
no comments:

```yaml
---
date: 2026-01-31
pdf: true
abstract: >-
  One paragraph, indented by two spaces.
---
```

Every note has an `abstract`, in the style of a typical academic paper: a single
paragraph of at most about 200 words, with no headings, links, figures, or
numbered citations. It should make sense without the note, say what is proved
and what is only surveyed, and name the main ideas of a proof. Keep it in sync
when the results of the note change.

The other keys are optional settings, for the note and for the PDF that the
`pdf-note` skill makes. Only add them, or change them, if the user asks:

- `date: 2026-01-31` is the date shown in the PDF. It is pinned: it does not
  change when the note does.
- `pdf: true` means that the PDF is checked in as `paper.pdf`, next to the
  note. Run the `pdf-note` skill again after changing such a note, so that the
  PDF stays in sync. Other notes have no PDF in the repo, except for note 0015.
- `unlisted: true` means that the note is omitted from `README.md` and the
  index HTML (while remaining in `notes/`).

The `paper.pdf` of note 0015 has only figures and captions, with one page per
polygon. Make it with `uv run scripts/0015/make_pdf.py`, not with the `pdf-note`
skill, and run that again after changing its figures. Do not give this note
`pdf: true`, since the skill would then overwrite the PDF.

Each note should first have an introduction section that makes the precise
top-level mathematical statement, then perhaps restates it less formally.
(although not "pop sci" informal, e.g. do NOT make silly analogies, or casually
replace terms like "graph" with "network" etc)

The introduction should break down the statement to explain it what it means,
give examples, and show figures if appropriate (figures are especially important
for graph theory notes). Figures should not be too busy and should be spare with
text. Figure captions should be very brief. Prefer SVG over PNG.

If the note is principally comprised of a proof, then the section after the
introduction should be a high-level `Proof sketch`. This possibly includes a
numbered list for the varous steps and lemmas, and maybe a DAG diagram of how
the lemmas fit together.

Proofs should not be as detailed as an ordinary academic whitepaper; this repo
has a Lean folder to provide rigour. Proofs can and should leverage established
theorems and lemmas without re-proving them on the way. 

The last two sections of the markdown document should be `References` and
`Lean formalization`; the latter should have only a snippet of lean
code, e.g. a formalization of the original statement, not the entire
proof. In Markdown it links to the corresponding code in `<root>/lean/...`.
In printed PDFs, `Lean formalization` is included and prints a single full
URL pointing to `https://prideout.net/math/` (which leads to the GitHub
repo), rather than multiple or file-specific URLs.

In the body of a note, avoid listing author names and publication years; use
simple linkable reference numbers that jump to `## References`, e.g.
`[[1]][ref]` (or `[[1, Theorem 1.2]][ref]`) with `[ref]: #references` defined
at the bottom of `References`. Keep full author names and bibliographic details
in `## References`. Standard eponyms that are the name of a mathematical
object, conjecture, or theorem (such as *Jones polynomial* or *Lovász local
lemma*) are fine.

# Workbook

A workbook that is too long to read at once is split by topic, so that you can
load just the part you are working on. For example,
`workbook/graceful-sliding.md` has the definitions, the shared terms, and a
table that says what each file in `workbook/graceful-sliding/` covers. Read it
first, then only the file of your topic, and follow its rules on where to put
new work.

# Research

Agents asked to do research should check latest results in various fields of
math to see if anything can help. For graph theory research (etc), do not limit
searches to combinatorics, because many graph theory problems can be framed in
terms of a polynomial. Some example sites in which to do searches:

https://github.com/anthropics/crypto-notes
https://github.com/openai/math
https://github.com/1337isnot1337/solved-conjectures
https://aixiv.online/
https://arxiv.org/
https://zenodo.org/
https://hexagonmath.org/

# Markdown math

GitHub renders `$…$`, `` $`…`$ ``, `$$…$$` and ```` ```math ```` blocks, but it
parses the Markdown before MathJax sees the TeX.

What goes wrong:

- Inside `$…$` and `$$…$$`, `\{` loses its backslash, `\\` becomes `\`, `\,`
  becomes `,`, and `_` or `*` can turn into emphasis. Any backslash before
  punctuation is affected.
- A line inside a `$$` block that starts with `- ` becomes a list item.
- A ```` ```math ```` block renders at the top level and in block quotes, but
  inside a list item it stays a code block.
- In a ```` ```math ```` block, `\\` at the end of a line becomes `\\\`.
- `\(…\)` and `\[…\]` are not math at all.
- `` $`…`$ `` is the only form whose content GitHub passes to MathJax
  untouched. It still stays raw text when it is the very last thing inside a
  link's text or inside `*…*` emphasis (the end of `**…**` is fine).

How to write math:

- The metadata block of a note is not parsed as Markdown, so write its math as
  plain `$…$`. GitHub would show the backticks of `` $`…`$ `` there.
- Inline: `` $`…`$ `` works everywhere except at the very end of a link's text
  or of `*…*` emphasis; reword so that some text or punctuation follows it
  there. Plain `$…$` is fine only when Markdown leaves the formula alone: no
  backslash before punctuation (`\{`, `\}`, `\,`, `\;`, `\!`, `\|`, `\\`), no
  `_`, `*`, `<` or `&`, no space just inside the dollars, and no letter or digit
  just outside them.
- Display math on lines of its own at the top level: a ```` ```math ````
  block. Give any line that ends in `\\` a trailing space (TeX ignores it). A
  one-line `$$…$$` is fine only if Markdown leaves its content alone.
- Display math inside a list item, or after text on the same line: one line of
  `` $`\displaystyle …`$ ``. Environments become their inline forms (`align`
  → `aligned`, `alignat` → `alignedat`, `gather` and `multline` →
  `gathered`); drop `\label` and `\nonumber`, and write `\tag{3}` as
  `\qquad(3)`.
- In a table cell, write `|` inside math as `\|`.
- On a line that has math, write a literal dollar sign as `\$`.
- Never use `\(…\)` or `\[…\]`.
- Never use `\operatorname`: GitHub shows an error instead of the formula. Write
  `\mathrm{tr}\,A`, `2\,\mathrm{Re}(z)`, with `\,` where the space should be.
  Also blocked are `\DeclareMathOperator`, `\phantom`, `\hphantom`,
  `\vphantom`, `\colorbox`, `\fcolorbox`, `\definecolor`, `\mathchoice`,
  `\unicode`, and a few rarer macros. This happens in the browser, so neither
  the check below nor the `render-note` skill reports it; use `grep`.
- Keep each inline formula on one line when wrapping to 80 columns; let the
  line run long rather than break inside a formula.

To check a file, render it with GitHub's renderer and read the TeX inside each
`<math-renderer>` element: `gh api markdown -f mode=gfm -F text=@FILE`. That
API does not know about metadata blocks, so check a note's block with the
`render-note` skill.

# Lean

Keep a note's Lean file in `lean/` (no symlinks in the note's folder) and link
to it directly from the Markdown, e.g. `../../lean/List123.lean`. Long Lean code
can be split into a top module, e.g. `lean/Tutte.lean`, which the note links to,
and modules in a subfolder of the same name, e.g. `lean/Tutte/Basic.lean`. Add
each such subfolder to the globs of the `NoteParts` library in
`lean/lakefile.toml`.

Use mathlib to the fullest extent possible; don't re-define things if they are
already in mathlib.
