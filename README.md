These are some math notes written in GitHub-friendly markdown, along with
figures, animations, and Lean formalizations. I generated and refined these
notes using a mix of frontier AI models.

| # | Note | Status |
| :- | :--- | :----- |
| 0001 | [The Antimagic Graph Conjecture](notes/0001/antimagic-graph-conjecture.md) | Open conjecture (Hartsfield–Ringel, 1990) |
| 0002 | [The 1-2-3 Theorem](notes/0002/1-2-3-theorem.md) | Theorem (Keusch, 2024) |
| 0003 | [A Proof of the List 1-2-3 Conjecture](notes/0003/list-1-2-3-conjecture.md) | Proven here using Wu–Yang (2026) |
| 0004 | [The Slice-Ribbon Conjecture](notes/0004/slice-ribbon-conjecture.md) | Open conjecture (Fox, 1962) |
| 0005 | [The Jones Unknot Conjecture](notes/0005/jones-unknot-conjecture.md) | Open conjecture (Jones, 2000) |
| 0006 | [Ringel's Conjecture for Large Trees](notes/0006/ringels-conjecture-for-large-trees.md) | Theorem (Montgomery–Pokrovskiy–Sudakov, 2021) |
| 0007 | [The Tutte Polynomial Detects a Cycle of Length at Least Six](notes/0007/tutte-polynomial-cycle-six.md) | Proven here (Goodall–de Mier–Noble–Noy, 2011) |
| 0008 | [The Topological Concordance Order of 12n846](notes/0008/concordance-order-12n846.md) | Proven here (Collins, 2012) |
| 0009 | [Closed Four-Braids with Jones Polynomial One](notes/0009/four-braid-reduction.md) | Draft proof of the four-braid reduction |

## Skills

Coding agents can use these skills. For example, ask for "a snapshot of note 6".

| Skill | Purpose |
| :---- | :------ |
| [`render-note`](.agents/skills/render-note/SKILL.md) | Open a note in the browser as GitHub renders it |
| [`pdf-note`](.agents/skills/pdf-note/SKILL.md) | Typeset a note as a PDF with LaTeX |
| [`snapshot-note`](.agents/skills/snapshot-note/SKILL.md) | Bundle the Lean code of a note into a zip that builds on its own |

## Tooling

- **Figures:** Regenerate figures for a note with `uv`, e.g.
  `uv run scripts/0001/generate_figures.py`. Note 0004 also needs Blender in
  `/Applications`, and its animations have their own scripts,
  `generate_animation.py` and `generate_critical_points.py`, which take ten
  minutes or more each.
- **Formalizations:** Build the Lean 4 library in [`lean/`](lean/) with
  `(cd lean && lake build)`.

## License

The code in [`lean/`](lean/LICENSE), [`scripts/`](scripts/LICENSE), and
[`.agents/`](.agents/LICENSE) is under the Apache 2.0 license, except for
[`lean/Saxton/`](lean/Saxton/README.md), which is by Cinna Davis and under the
MIT license. The licenses do not cover the notes or their figures.
