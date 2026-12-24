/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# The statement of Theorem 1

The oriented connected sum `#^m (12n846)` as a polygonal knot in `ℝ³ = ∂(ℝ⁴_+)`, locally flat
slice disks in the closed upper half-space of `ℝ⁴`, and the statement of Theorem 1 of Note 0008
(`InfiniteTopologicalOrder12n846`).
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

section TopologicalStatement

noncomputable section

abbrev E := Fin 4 → ℝ
abbrev HalfSpace := {p : E // 0 ≤ p 3}
abbrev Disk := {u : ℝ × ℝ // u.1 ^ 2 + u.2 ^ 2 ≤ 1}

/-- Embed a point of `ℝ³` into the boundary hyperplane `p 3 = 0` of `ℝ⁴_+`. -/
def point (x y z : ℝ) : E := ![x, y, z, 0]

/-- One polygonal copy of `12n846` shifted horizontally by `28 * i`. -/
def block (i : ℕ) : List E :=
  let v := fun (x y z : ℝ) ↦ point (28 * (i : ℝ) + x) y z
  [v 0 0 1, v 8 (-7) (-1), v 9 (-8) 1, v 13 (-12) (-1),
   v 15 (-9) 0, v 14 (-8) 1, v 14 (-7) 0, v 16 (-5) (-1),
   v 16 (-4) 0, v 10 (-3) 1, v 9 (-2) 1, v 3 (-1) (-1),
   v 0 0 (-1), v 13 (-13) 1, v 9 (-8) (-1), v 12 (-6) 1,
   v 3 (-1) 1, v 26 0 (-1), v 10 (-3) (-1), v 16 (-5) 1,
   v 14 (-8) (-1), v 13 (-12) 1, v 13 (-13) (-1), v 8 (-7) 1,
   v 12 (-6) (-1), v 9 (-2) (-1), v 26 0 1]

/-- Join `m` copies of `12n846` in series and close along the outside. -/
def vertices (m : ℕ) : List E :=
  (List.range m).flatMap block ++
    [point (28 * (m : ℝ) - 2) 1 1, point 0 1 1, point 0 0 1]

/-- Polygonal representative of `#^m (12n846)` in `∂(ℝ⁴_+)`. -/
def knot (m : ℕ) : Set E :=
  let vs := vertices m
  {p | ∃ e ∈ vs.zip vs.tail, p ∈ segment ℝ e.1 e.2}

/-- Local flatness of a properly embedded surface `S ⊆ ℝ⁴_+`. -/
def LocallyFlat (S : Set HalfSpace) : Prop :=
  ∀ p ∈ S, ∃ h : OpenPartialHomeomorph HalfSpace HalfSpace,
    p ∈ h.source ∧ ∀ q ∈ h.source,
      (q.val 3 = 0 ↔ (h q).val 3 = 0) ∧
      (q ∈ S ↔ (h q).val 1 = 0 ∧ (h q).val 2 = 0)

/-- A locally flat slice disk in the closed upper half-space of `ℝ⁴` bounding
the `m`-fold connected sum of `12n846`. -/
def SliceDisk (m : ℕ) (f : Disk → HalfSpace) : Prop :=
  Topology.IsEmbedding f ∧
  (∀ u : Disk, (f u).val 3 = 0 ↔ u.val.1 ^ 2 + u.val.2 ^ 2 = 1) ∧
  (∀ p : HalfSpace, p.val 3 = 0 → (p ∈ Set.range f ↔ p.val ∈ knot m)) ∧
  LocallyFlat (Set.range f)

/-- **Theorem 1:** No positive connected sum `#^m (12n846)` bounds a locally
flat slice disk in `B⁴`. -/
def InfiniteTopologicalOrder12n846 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ¬ ∃ f : Disk → HalfSpace, SliceDisk m f

end

end TopologicalStatement

end LittleGrasshopper.Concordance
