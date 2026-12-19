# Lean formalizations

Lean 4 formalizations accompanying the notes in [`../notes`](../notes), built
on Mathlib.

Run this from the `lean` folder, where `elan` finds the right Lean version:

```sh
lake build
```

Each note has one module in this folder, listed under `roots` in `lakefile.toml`.

| Module | Note |
| :----- | :--- |
| [`Antimagic.lean`](Antimagic.lean) | [0001 — The Antimagic Graph Conjecture](../notes/0001/antimagic-graph-conjecture.md) |
| [`Ringel.lean`](Ringel.lean) | [0006 — Ringel's Conjecture for Large Trees](../notes/0006/ringels-conjecture-for-large-trees.md) |
