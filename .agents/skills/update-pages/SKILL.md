---
name: update-pages
description: Update the gh-pages orphan branch's index.html from the latest README.md, formatted like the Little Grasshopper blog entries. Use when the user asks to update GitHub Pages, rebuild gh-pages, or sync the site index with README.md (e.g. "update github pages", "sync gh-pages with the README").
---

# Update GitHub Pages

Run this from the root of the repo:

```sh
uv run .agents/skills/update-pages/update_pages.py
```

The script reads `README.md`, extracts the opening paragraph, the notes table,
and any table footnote before the first `##` heading, and renders a standalone
`index.html` matching the blog styling. It writes `.nojekyll` and `index.html`
directly to the `gh-pages` orphan branch using git plumbing, without switching
branches or touching the working tree.

If `gh-pages` does not exist yet, it creates it as an orphan root commit. If it
already exists and the generated files are unchanged, no new commit is created.
It does not push to `origin` unless `--push` is passed; only pass `--push` when
the user explicitly asks to push.

Useful flags:

- `--write PATH` writes the generated `index.html` to `PATH` without modifying
  `gh-pages`.
- `--serve` starts a local HTTP preview server serving the `gh-pages` branch
  (default port `8000`, override with `--port PORT`).
- `--push` pushes `gh-pages` to `origin` after updating.

Note links in `index.html` point to the default branch on GitHub
(`https://github.com/prideout/math/blob/<branch>/...`), since `gh-pages` is an
orphan branch that does not contain `notes/`.
