# Lean formalizations

Lean 4 formalizations accompanying the notes in [`../notes`](../notes), built
on Mathlib.

Run this from the `lean` folder, where `elan` finds the right Lean version:

```sh
lake build
```

Each note has one module in this folder, listed under `roots` in `lakefile.toml`.
The folder [`Saxton`](Saxton/README.md) has code by Cinna Davis that `List123.lean`
uses, under its own license.

| Module | Note |
| :----- | :--- |
| [`Antimagic.lean`](Antimagic.lean) | [0001 — The Antimagic Graph Conjecture](../notes/0001/antimagic-graph-conjecture.md) |
| [`List123.lean`](List123.lean) | [0003 — A Proof of the List 1-2-3 Conjecture](../notes/0003/list-1-2-3-conjecture.md) |
| [`Jones.lean`](Jones.lean) | [0005 — The Jones Unknot Conjecture](../notes/0005/jones-unknot-conjecture.md) |
| [`Ringel.lean`](Ringel.lean) | [0006 — Ringel's Conjecture for Large Trees](../notes/0006/ringels-conjecture-for-large-trees.md) |
