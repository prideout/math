# Lean formalizations

Lean 4 formalizations accompanying the notes in [`../notes`](../notes), built
on Mathlib.

Run this from the `lean` folder, where `elan` finds the right Lean version:

```sh
lake build
```

Each note has one module in this folder, listed under `roots` in `lakefile.toml`.
A long formalization keeps its other modules in a subfolder of the same name,
such as [`Tutte`](Tutte). [`Hypergraph123.lean`](Hypergraph123.lean) has the
code that notes 0010 to 0013 share. The folder [`Saxton`](Saxton/README.md) has
code by Cinna Davis that `Antimagic.lean` and `List123.lean` use, under its own
license.

| Module | Note |
| :----- | :--- |
| [`Antimagic.lean`](Antimagic.lean) | [0001 — The Antimagic Graph Conjecture](../notes/0001/antimagic-graph-conjecture.md) |
| [`List123.lean`](List123.lean) | [0003 — A Proof of the List 1-2-3 Conjecture](../notes/0003/list-1-2-3-conjecture.md) |
| [`Jones.lean`](Jones.lean) | [0005 — The Jones Unknot Conjecture](../notes/0005/jones-unknot-conjecture.md) |
| [`Ringel.lean`](Ringel.lean) | [0006 — Ringel's Conjecture for Large Trees](../notes/0006/ringels-conjecture-for-large-trees.md) |
| [`Tutte.lean`](Tutte.lean) | [0007 — The Tutte Polynomial Detects a Cycle of Length at Least Six](../notes/0007/tutte-polynomial-cycle-six.md) |
| [`Concordance.lean`](Concordance.lean) | [0008 — The Topological Concordance Order of 12n846](../notes/0008/concordance-order-12n846.md) |
| [`FourBraid.lean`](FourBraid.lean) | [0009 — How Many Jones Derivatives Detect the Unknot?](../notes/0009/four-braid-reduction.md) |
| [`WeakWeighting.lean`](WeakWeighting.lean) | [0010 — Weak List Weightings of Uniform Hypergraphs](../notes/0010/weak-hypergraph-weightings.md) |
| [`StrongWeighting.lean`](StrongWeighting.lean) | [0011 — Strong List Weightings of Hypergraphs and Intersecting Set Families](../notes/0011/strong-hypergraph-weightings.md) |
| [`TwoWeight.lean`](TwoWeight.lean) | [0012 — Two-Weight Weak Weightings for Twin-Free Hypergraphs](../notes/0012/two-weight-hypergraphs.md) |
| [`TwinFreeWeighting.lean`](TwinFreeWeighting.lean) | [0013 — Two Weights Suffice for Twin-Free Hypergraphs](../notes/0013/twin-free-two-weights.md) |
| [`Gracious.lean`](Gracious.lean) | [0014 — Asymptotic Gracious Labelings](../notes/0014/asymptotic-gracious-labelings.md) |
| [`TwoSidedRuler.lean`](TwoSidedRuler.lean) | [0015 — Constructing Regular Polygons with a Two-Sided Ruler](../notes/0015/regular-polygons-two-sided-ruler.md) |
| [`GracefulSliding.lean`](GracefulSliding.lean) | [0016 — A Disproof of the Graceful Sliding Conjecture](../notes/0016/graceful-sliding-conjecture.md) |
