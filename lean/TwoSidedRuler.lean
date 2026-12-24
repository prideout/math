/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoSidedRuler.Hexagon
import TwoSidedRuler.Octagon
import TwoSidedRuler.Pentagon

/-!
# Constructing Regular Polygons with a Two-Sided Ruler

Theorem 1 of Note 0015: the constructions of a regular pentagon (`pentagon`), hexagon (`hexagon`)
and octagon (`octagon`) with a two-sided ruler are correct, whatever rhombus they start from.

- `TwoSidedRuler.Basic`: the ruler, its operations, regular polygons, and the steps of the
  constructions;
- `TwoSidedRuler.Coordinates`: the operations in coordinates, with Lemmas 1 and 2, and
  `exists_rhombus`, which says that Step 1 can always be carried out;
- `TwoSidedRuler.Pentagon`, `TwoSidedRuler.Hexagon`, `TwoSidedRuler.Octagon`: the three proofs.
-/

open Real
open scoped RealInnerProductSpace

namespace LittleGrasshopper.TwoSidedRuler

variable {P Q R S : Plane}

/-- **Theorem 1, pentagon.** From any rhombus, the steps can be carried out, and any points that
they give are the vertices of a regular pentagon with side `sec 18°`. -/
theorem pentagon (h : Rhombus P Q R S) :
    (∃ (X Y Z J K L M N : Plane) (r₁ r₂ : Ruler), PentagonSteps P Q R S X Y Z J K L M N r₁ r₂) ∧
    ∀ (X Y Z J K L M N : Plane) (r₁ r₂ : Ruler), PentagonSteps P Q R S X Y Z J K L M N r₁ r₂ →
      IsRegular ⟨![J, K, L, M, N]⟩ (1 / cos (π / 10)) :=
  ⟨exists_pentagonSteps h, fun _ _ _ _ _ _ _ _ _ _ h ↦ h.isRegular⟩

/-- **Theorem 1, hexagon.** From any rhombus, the steps can be carried out, and any points that
they give are the vertices of a regular hexagon with side `2 / √3`. -/
theorem hexagon (h : Rhombus P Q R S) :
    (∃ (A B C D E F : Plane) (r₁ r₂ : Ruler), HexagonSteps P Q R S A B C D E F r₁ r₂) ∧
    ∀ (A B C D E F : Plane) (r₁ r₂ : Ruler), HexagonSteps P Q R S A B C D E F r₁ r₂ →
      IsRegular ⟨![A, B, C, D, E, F]⟩ (2 / √3) :=
  ⟨exists_hexagonSteps h, fun _ _ _ _ _ _ _ _ h ↦ h.isRegular⟩

/-- **Theorem 1, octagon.** From any rhombus, the steps can be carried out, and any points that
they give are the vertices of a regular octagon with side `2 (√2 - 1)`. -/
theorem octagon (h : Rhombus P Q R S) :
    (∃ W X Y Z A B C D E F G H : Plane, OctagonSteps P Q R S W X Y Z A B C D E F G H) ∧
    ∀ W X Y Z A B C D E F G H : Plane, OctagonSteps P Q R S W X Y Z A B C D E F G H →
      IsRegular ⟨![A, B, C, D, E, F, G, H]⟩ (2 * (√2 - 1)) :=
  ⟨exists_octagonSteps h, fun _ _ _ _ _ _ _ _ _ _ _ _ h ↦ h.isRegular⟩

end LittleGrasshopper.TwoSidedRuler
