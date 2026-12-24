/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Polygon.Basic

/-!
# The two-sided ruler: definitions

A placement of the ruler (`Ruler`), the three operations (`sideAlign`, `CrossAlign`, `Rhombus`),
regular polygons (`IsRegular`), and the steps of the three constructions of Note 0015
(`PentagonSteps`, `HexagonSteps`, `OctagonSteps`). The fields of these structures are named after
the steps in the figures of the note, and only use placements of the ruler and lines through two
points.
-/

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace LittleGrasshopper.TwoSidedRuler

/-! ### The ruler -/

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A placement of the two-sided ruler, given by a unit vector orthogonal to its edges and the
position of the first edge along this vector. The second edge is at distance `1`. -/
@[ext]
structure Ruler where
  /-- A unit vector that points from the first edge to the second edge. -/
  normal : Plane
  norm_normal : ‖normal‖ = 1
  /-- The position of the first edge in the direction of `normal`. -/
  offset : ℝ

/-- The first edge of the ruler. -/
def Ruler.near (r : Ruler) : Set Plane := {x | ⟪r.normal, x⟫ = r.offset}

/-- The second edge of the ruler. -/
def Ruler.far (r : Ruler) : Set Plane := {x | ⟪r.normal, x⟫ = r.offset + 1}

/-- The two edges are at distance `1`. -/
theorem Ruler.infDist_far (r : Ruler) {x : Plane} (hx : x ∈ r.near) :
    Metric.infDist x r.far = 1 := by
  have hn : ⟪r.normal, r.normal⟫ = 1 := by simp [r.norm_normal]
  have hmem : x + r.normal ∈ r.far := by
    simp only [near, far, Set.mem_ofPred_eq, inner_add_right] at hx ⊢
    rw [hx, hn]
  apply le_antisymm
  · simpa [r.norm_normal] using Metric.infDist_le_dist_of_mem (x := x) hmem
  · refine (Metric.le_infDist ⟨_, hmem⟩).2 fun y hy ↦ ?_
    simp only [near, far, Set.mem_ofPred_eq] at hx hy
    have h := real_inner_le_norm r.normal (y - x)
    rw [inner_sub_right, hx, hy, r.norm_normal, ← dist_eq_norm, dist_comm] at h
    linarith

/-- **Side Align.** The line drawn when one edge of the ruler is placed along `A` and `B`, with the
ruler on the side of `U`. -/
def sideAlign (A B U : Plane) : Set Plane :=
  {X | ∃ r : Ruler, A ∈ r.near ∧ B ∈ r.near ∧ r.offset < ⟪r.normal, U⟫ ∧ X ∈ r.far}

/-- **Side Align**, with the ruler on the side opposite to `U`. -/
def sideAlignOpp (A B U : Plane) : Set Plane :=
  {X | ∃ r : Ruler, A ∈ r.near ∧ B ∈ r.near ∧ ⟪r.normal, U⟫ < r.offset ∧ X ∈ r.far}

/-- **Cross Align** both ways: `r₁` and `r₂` are the two placements of the ruler that have `A` on
the first edge and `B` on the second edge. -/
def CrossAlign (A B : Plane) (r₁ r₂ : Ruler) : Prop :=
  r₁ ≠ r₂ ∧ (A ∈ r₁.near ∧ B ∈ r₁.far) ∧ (A ∈ r₂.near ∧ B ∈ r₂.far)

/-- **Rhombus.** The points `P`, `Q`, `R`, `S` are, in this cyclic order, the corners of the region
that is common to two strips which are not parallel. -/
def Rhombus (P Q R S : Plane) : Prop :=
  ∃ r₁ r₂ : Ruler, LinearIndependent ℝ ![r₁.normal, r₂.normal] ∧
    P ∈ r₁.far ∩ r₂.near ∧ Q ∈ r₁.near ∩ r₂.near ∧ R ∈ r₁.near ∩ r₂.far ∧ S ∈ r₁.far ∩ r₂.far

/-! ### Regular polygons -/

/-- A regular polygon with side `s`: its vertices are evenly spaced, in order, on a circle with
center `c`, where `u` and `v` are orthogonal radii. -/
def IsRegular {n : ℕ} (p : Polygon Plane n) (s : ℝ) : Prop :=
  (∃ c u v : Plane, u ≠ 0 ∧ ‖u‖ = ‖v‖ ∧ ⟪u, v⟫ = 0 ∧
    ∀ i : Fin n, p i = c + cos (2 * π * i / n) • u + sin (2 * π * i / n) • v) ∧
  ∀ i : Fin n, dist (p i) (p (finRotate n i)) = s

/-! ### The constructions -/

/-- The steps of the construction of a regular pentagon. The lines `YL` and `JM` are the edges of
`r₁`, and `YM` and `JL` are the edges of `r₂`. If `r₁` and `r₂` are exchanged, the result is the
mirror image in `YJ`. Steps 2, 8 and 10 only join points. -/
structure PentagonSteps (P Q R S X Y Z J K L M N : Plane) (r₁ r₂ : Ruler) : Prop where
  /-- Draw temporary strip, rotate ruler, tick `P`, `Q`, `R`, `S`. -/
  step1 : Rhombus P Q R S
  /-- Side-align `QS` (`R` side): tick `X` on `PR`. -/
  step3 : X ∈ sideAlign Q S R ∧ X ∈ line[ℝ, P, R]
  /-- Side-align `PR` (`S` side): mark `Y` on `QS`. -/
  step4 : Y ∈ sideAlign P R S ∧ Y ∈ line[ℝ, Q, S]
  /-- Side-align `QS` (`P` side): tick `Z` on the line of Step 4. -/
  step5 : Z ∈ sideAlign Q S P ∧ Z ∈ sideAlign P R S
  /-- Side-align `X`, `Z` (opposite `Y`): tick `J` on the line of Step 4. -/
  step6 : J ∈ sideAlignOpp X Z Y ∧ J ∈ sideAlign P R S
  /-- Cross-align `Y`, `J` both ways: mark `L`, `M`. -/
  step7 : CrossAlign Y J r₁ r₂ ∧ L ∈ r₁.near ∩ r₂.far ∧ M ∈ r₁.far ∩ r₂.near
  /-- Side-align `LM` (`J` side): tick `K`, `N` on `YL`, `YM`. -/
  step9 : K ∈ sideAlign L M J ∩ r₁.near ∧ N ∈ sideAlign L M J ∩ r₂.near

/-- The steps of the construction of a regular hexagon. The lines `AF` and `EB` are the edges of
`r₁`, and `AD` and `EF` are the edges of `r₂`. If `r₁` and `r₂` are exchanged, the result is the
mirror image in `AE`. Steps 2 and 8 only join points. -/
structure HexagonSteps (P Q R S A B C D E F : Plane) (r₁ r₂ : Ruler) : Prop where
  /-- Draw temporary strip, rotate ruler, tick `P`, `Q`, `R`, `S`. -/
  step1 : Rhombus P Q R S
  /-- Side-align `Q`, `S` (`R` side): mark `E` on `PR`. -/
  step3 : E ∈ sideAlign Q S R ∧ E ∈ line[ℝ, P, R]
  /-- Side-align `Q`, `S` (`P` side): mark `A` on `PR`. -/
  step4 : A ∈ sideAlign Q S P ∧ A ∈ line[ℝ, P, R]
  /-- Cross-align `A`, `E` both ways: mark `F`, then `B` and `D` on the lines of Steps 4 and 3. -/
  step5 : CrossAlign A E r₁ r₂ ∧ F ∈ r₁.near ∩ r₂.far ∧
    B ∈ r₁.far ∩ sideAlign Q S P ∧ D ∈ r₂.near ∩ sideAlign Q S R
  /-- Side-align `AD` (`B` side): draw side `BC`. -/
  step6 : C ∈ sideAlign A D B
  /-- Side-align `EB` (`D` side): draw side `DC`, mark `C`. -/
  step7 : C ∈ sideAlign E B D

/-- The steps of the construction of a regular octagon. Step 6 only joins points. -/
structure OctagonSteps (P Q R S W X Y Z A B C D E F G H : Plane) : Prop where
  /-- Draw temporary strip, rotate ruler, tick `P`, `Q`, `R`, `S`. -/
  step1 : Rhombus P Q R S
  /-- Side-align `P`, `R` both ways: the lines `ZW` and `XY`. -/
  step2 : (W ∈ sideAlign P R Q ∧ Z ∈ sideAlign P R Q) ∧ (X ∈ sideAlign P R S ∧ Y ∈ sideAlign P R S)
  /-- Side-align `Q`, `S` both ways: the lines `WX` and `YZ`. -/
  step3 : (W ∈ sideAlign Q S P ∧ X ∈ sideAlign Q S P) ∧ (Y ∈ sideAlign Q S R ∧ Z ∈ sideAlign Q S R)
  /-- Side-align `W`, `Y` both ways: sides `HA` and `DE`, which end on the square `WXYZ`. -/
  step4 : (A ∈ sideAlign W Y Z ∩ line[ℝ, Z, W] ∧ H ∈ sideAlign W Y Z ∩ line[ℝ, Y, Z]) ∧
    (D ∈ sideAlign W Y X ∩ line[ℝ, W, X] ∧ E ∈ sideAlign W Y X ∩ line[ℝ, X, Y])
  /-- Side-align `X`, `Z` both ways: sides `BC` and `FG`, which end on the square `WXYZ`. -/
  step5 : (B ∈ sideAlign X Z W ∩ line[ℝ, Z, W] ∧ C ∈ sideAlign X Z W ∩ line[ℝ, W, X]) ∧
    (F ∈ sideAlign X Z Y ∩ line[ℝ, X, Y] ∧ G ∈ sideAlign X Z Y ∩ line[ℝ, Y, Z])

end LittleGrasshopper.TwoSidedRuler
