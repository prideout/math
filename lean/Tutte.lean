/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tutte.Basic
public import Tutte.Blocks

/-!
# The Tutte Polynomial Detects a Cycle of Length at Least Six

Theorem 1 of Note 0007: if two finite simple graphs have the same Tutte polynomial, then
either both or neither have a cycle of length at least `6` (`tutteDetectsCycleSix`).

The proof is spread over these modules:

- `Tutte.Basic`: the statement, and Lemma 5 on four-vertex weighted multigraphs;
- `Tutte.Matroid`: rank functions, Tutte polynomials, deletion and contraction, direct sums,
  connectivity and Crapo's beta invariant;
- `Tutte.Irreducible`: the Tutte polynomial of a connected matroid is irreducible
  (Merino, de Mier and Noy);
- `Tutte.Binary`: binary matroids, given by their even sets, and the rank-size table;
- `Tutte.Stats`: Lemma 1 (`c₆`) and Lemma 2 (`p`) for binary matroids without small circuits;
- `Tutte.Graphic`: the cycle matroid of a graph is such a matroid, with Tutte polynomial
  `tutte`;
- `Tutte.Cycles`: cycles are circuits, and the connectivity of cycle matroids;
- `Tutte.Necessity`: Lemma 3;
- `Tutte.Sufficiency`: Lemma 4 and the converse of Lemma 3;
- `Tutte.Blocks`: the connected case and the reduction to it.
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

open SimpleGraph

/-- **Theorem 1.** Equal Tutte polynomials imply equal existence of a cycle of length at
least `6`. -/
theorem tutteDetectsCycleSix : TutteDetectsCycleSix := by
  intro V W _ _ G H hGH
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  have key : ∀ {U : Type} [Fintype U] [DecidableEq U] (K : SimpleGraph U),
      tutte K = tp K.edgeFinset grank ∧
        (hasLongCycle K ↔ ∃ g, Irreducible g ∧ g ∣ tp K.edgeFinset grank ∧ Bad g) := by
    intro U _ _ K
    classical
    have hE : ((K.edgeFinset : Finset (Sym2 U)) : Set (Sym2 U)) = K.edgeSet := by simp
    have hl : NoLoops K.edgeFinset := fun e he ↦
      K.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 he)
    have hK : gr K.edgeFinset = K := by simp [gr]
    refine ⟨tutte_eq_tp K _ hE, ?_⟩
    conv_lhs => rw [← hK]
    exact hasLongCycle_iff_bad hl
  obtain ⟨hG1, hG2⟩ := key G
  obtain ⟨hH1, hH2⟩ := key H
  rw [hG2, hH2, ← hG1, ← hH1, hGH]

end LittleGrasshopper.Tutte
