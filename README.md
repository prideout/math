A collection of mathematical notes and proofs on topics that interest me. Many
include figures, animations, and Lean formalizations. Every note is wrapped to
80 columns and formatted for GitHub's Markdown renderer. I generated and refined
the collection using a mix of frontier AI models.

| # | Note | Status |
| :- | :--- | :----- |
| 0001 | **The Antimagic Graph Conjecture** [[md]](notes/0001/antimagic-graph-conjecture.md) | Open conjecture (Hartsfield–Ringel, 1990) |
| 0002 | **The 1-2-3 Theorem** [[md]](notes/0002/1-2-3-theorem.md) | Theorem (Keusch, 2024) |
| 0003 | **A Proof of the List 1-2-3 Conjecture** [[md]](notes/0003/list-1-2-3-conjecture.md) | Proven here\* |
| 0004 | **The Slice-Ribbon Conjecture** [[md]](notes/0004/slice-ribbon-conjecture.md) | Open conjecture (Fox, 1962) |
| 0005 | **The Jones Unknot Conjecture** [[md]](notes/0005/jones-unknot-conjecture.md) | Open conjecture (Jones, 2000) |
| 0006 | **Ringel's Conjecture for Large Trees** [[md]](notes/0006/ringels-conjecture-for-large-trees.md) | Theorem (Montgomery et al, 2020) |
| 0007 | **The Tutte Polynomial Detects a Cycle of Length at Least Six** [[md]](notes/0007/tutte-polynomial-cycle-six.md) | Proven here |
| 0008 | **The Topological Concordance Order of 12n846** [[md]](notes/0008/concordance-order-12n846.md) | Proven here |
| 0009 | **The Jones and HOMFLY-PT Unknot Conjectures Coincide on Four-Braids** [[md]](notes/0009/four-braid-reduction.md) | Proven here |
| 0010 | **Weak List Weightings of Uniform Hypergraphs** [[md]](notes/0010/weak-hypergraph-weightings.md) | Proven here\* |
| 0011 | **Strong List Weightings of Hypergraphs and Intersecting Set Families** [[md]](notes/0011/strong-hypergraph-weightings.md) | Proven here\* |
| 0012 | **Two-Weight Weak Weightings for Twin-Free Hypergraphs** [[md]](notes/0012/two-weight-hypergraphs.md) | Proven here |
| 0013 | **Two Weights Suffice for Twin-Free Hypergraphs** [[md]](notes/0013/twin-free-two-weights.md) | Proven here |
| 0014 | **Asymptotic Gracious Labelings** [[md]](notes/0014/asymptotic-gracious-labelings.md) | Proven here |

\*Starred proofs lean heavily on Wu and Yang's weighted permanent theorem
(2026) and Alon's Combinatorial Nullstellensatz (1999).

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
- **GitHub Pages:** Preview the generated site index locally with
  `uv run scripts/build_pages.py --serve`.

## License

The code in [`lean/`](lean/LICENSE), [`scripts/`](scripts/LICENSE), and
[`.agents/`](.agents/LICENSE) is under the Apache 2.0 license, except for
[`lean/Saxton/`](lean/Saxton/README.md), which is by Cinna Davis and under the
MIT license. The licenses do not cover the notes or their figures.
