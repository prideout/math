# Saxton–Yu permanent theorem

This folder is a part of Cinna Davis's Lean proof of the Saxton–Yu permanent
conjecture, from commit
[`4ac5c62`](https://github.com/1337isnot1337/solved-conjectures/commit/4ac5c62fe0e10d05029ec5fd2d95460cbaf655ba)
of [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures).
It is under the MIT license in [`LICENSE`](LICENSE), and not under the license
of the rest of the `lean` folder.

These are the 83 files that [`List123.lean`](../List123.lean) needs.
[`Antimagic.lean`](../Antimagic.lean) uses some of them too. They differ from the
original only as follows:

- `Conjectures/SaxtonCore.lean` is now `Saxton/Core.lean`, and similarly for the
  other files and their `import` lines.
- Five files have small changes for the version of Lean and Mathlib in this
  repo: `AllWalls`, `Exact`, `Existence`, `Induction`, and `Products`.

The main results that both of them use are `Saxton.Log.selection` in
[`Existence.lean`](Existence.lean) and `Saxton.squarefree_eq` in
[`Squarefree.lean`](Squarefree.lean).
