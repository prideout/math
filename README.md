# Math Notes

A collection of illustrated notes on theorems, conjectures, and proofs in
combinatorics, graph theory, and knot theory, accompanied by `uv` figure scripts
and Lean 4 formalizations using Mathlib.

| # | Note | Status |
| :- | :--- | :----- |
| 0001 | [The Antimagic Graph Conjecture](notes/0001/antimagic-graph-conjecture.md) | Open conjecture (Hartsfield–Ringel, 1990) |
| 0002 | [The 1-2-3 Theorem](notes/0002/1-2-3-theorem.md) | Theorem (Keusch, 2024) |
| 0003 | [The List 1-2-3 Conjecture](notes/0003/list-1-2-3-conjecture.md) | Open conjecture (Bartnicki–Grytczuk–Niwczyk, 2009) |
| 0004 | [The Slice-Ribbon Conjecture](notes/0004/slice-ribbon-conjecture.md) | Open conjecture (Fox, 1962) |
| 0005 | [The Jones Unknot Conjecture](notes/0005/jones-unknot-conjecture.md) | Open conjecture (Jones, 2000) |
| 0006 | [Ringel's Conjecture for Large Trees](notes/0006/ringels-conjecture-for-large-trees.md) | Theorem (Montgomery–Pokrovskiy–Sudakov, 2021) |

## Tooling

- **Figures:** Regenerate figures for a note with `uv`, e.g.
  `uv run scripts/0001/generate_figures.py`.
- **Formalizations:** Build the Lean 4 library in [`lean/`](lean/) with
  `(cd lean && lake build)`.
