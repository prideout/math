# Math Notes

A collection of illustrated notes on theorems, conjectures, and proofs in
combinatorics, graph theory, and knot theory, accompanied by `uv` figure scripts
and Lean 4 formalizations using Mathlib.

| # | Note | Status |
| :- | :--- | :----- |
| 0001 | [The Antimagic Graph Conjecture](notes/0001/antimagic-graph-conjecture.md) | Open conjecture (Hartsfield–Ringel, 1990) |
| 0002 | The 1-2-3 Theorem | Theorem (Keusch, 2024) |
| 0003 | The List 1-2-3 Conjecture | Open conjecture (Bartnicki–Grytczuk–Niwczyk, 2009) |
| 0004 | The Slice-Ribbon Conjecture | Open conjecture (Fox, 1962) |
| 0005 | The Jones Unknot Conjecture | Open conjecture (Jones, 2000) |

## Tooling

- **Figures:** Regenerate figures for a note with `uv`, e.g.
  `uv run scripts/0001/generate_figures.py`.
- **Formalizations:** Build the Lean 4 library in [`lean/`](lean/) with
  `(cd lean && lake build)`.
