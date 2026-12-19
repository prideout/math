# Math Notes

A collection of illustrated notes on theorems, conjectures, and proofs in
combinatorics and graph theory, accompanied by `uv` figure scripts and Lean 4
formalizations using Mathlib.

| # | Note | Status | Lean |
| :- | :--- | :----- | :--- |
| 0001 | [The Antimagic Graph Conjecture](notes/0001/antimagic-graph-conjecture.md) | Open conjecture (Hartsfield–Ringel, 1990) | [`Antimagic.lean`](lean/PrideoutMath/Antimagic.lean) |

## Tooling

- **Figures:** Regenerate figures for a note with `uv`, e.g.
  `uv run scripts/0001/generate_figures.py`.
- **Formalizations:** Build the Lean 4 library in [`lean/`](lean/) with
  `lake -d lean build`.
