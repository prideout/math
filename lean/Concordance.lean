/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.Basic
public import Concordance.Obstruction

/-!
# The Topological Concordance Order of 12n846

Formalization of note 0008. `InfiniteTopologicalOrder12n846` states Theorem 1: no connected sum
`#^m (12n846)` with `m ≥ 1`, realized as a polygonal knot in `ℝ³ = ∂(ℝ⁴_+)`, bounds a locally
flat disk in the closed upper half-space of `ℝ⁴`.

`infiniteTopologicalOrder12n846_of_kirkLivingston` proves Theorem 1 from `KirkLivingston`, which
bundles the cited twisted Alexander polynomial slice obstruction with Lemma 3. Everything else in
the note is proved:

* `Concordance.Parity`: the linear-algebraic heart (`no_orthogonal_coset_parity_pair`);
* `Concordance.Cover`: Lemma 2 (`lemma2`), the group `G_K = 𝔽₇₀₁²` with its deck shift `τ`
  and the eigencharacters `U₀`, `V₀`;
* `Concordance.NormTest`: Lemma 1 (`norm_test`), the norm test at `ker ρ`;
* `Concordance.Lemma4`: Lemma 4 (`lemma4U`, `lemma4V`), by a verified elimination run in the
  kernel (`Concordance.Elim`, `Concordance.Kernel`, `Concordance.ChecksU1`, …);
* `Concordance.Obstruction`: the proof of Theorem 1 from these (`obstruction`).
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

/-- **The Kirk–Livingston hypothesis for `#^m K`** (`K = 12n846`, `p = 5`, `q = 701`).

If `knot m` bounds a locally flat disk, then there are

* a symmetric, nonsingular, deck-invariant form `B : G_K × G_K → ℚ/ℤ`, and
* a deck-invariant subgroup `A ≤ G_Kᵐ` equal to its own orthogonal complement under the
  orthogonal sum `∑ᵢ B(xᵢ, yᵢ)` of `m` copies of `B`,

such that for every nonzero character `χ : G_Kᵐ → 𝔽₇₀₁` vanishing on `A` with
`P_χ = ∏ᵢ D(χᵢ) ≠ 0`, `P_χ` is a norm `c tʲ f f^*` up to units of `ℚ(ζ)[t^{±1}, (t - 1)^{-1}]`
(`IsNormUpToUnits`).

This bundles three inputs that are not formalized:

1. Fox calculus and Lemma 3 (topological part): `G_K`, the cokernel of the lifted Wirtinger
   relations, is `H₁(B₅(K); ℤ)` with deck generator `τ`; the five-fold branched cover of
   `knot m` has first homology `G_Kᵐ`, with `τ` acting diagonally and linking form the orthogonal
   sum of `m` copies of the linking form `B` of `B₅(K)`.
2. Lemma 3 (algebraic part, from the presentation): when `P_χ ≠ 0`, the twisted Alexander
   polynomial `Δ_χ` of the cover is associated to `P_χ` in `ℚ(ζ)[t^{±1}, (t - 1)^{-1}]`.
3. The twisted Alexander polynomial slice obstruction [Kirk–Livingston, Thm 6.2;
   Herald–Kirk–Livingston, Thm 8.1]: a slice knot has a deck-invariant metabolizer `A` such that
   `Δ_χ = λ tʲ f f^* (t - 1)^e` for every character `χ` vanishing on `A`.

The hypothesis is weaker than these inputs in that it only concerns nonzero `χ` with
`P_χ ≠ 0` and allows any power of `t - 1`. Here `ζ` is a fixed primitive `701`-st root of unity in
`ℚ(ζ)`; a Galois automorphism carries the statement for `e^{2πi/701}` to it, rescaling `χ`.

Since `obstruction` refutes the conclusion, `KirkLivingston m` is equivalent to Theorem 1 for
`m`: what is formalized is that the inputs above imply Theorem 1. -/
def KirkLivingston (m : ℕ) : Prop :=
  (∃ f : Disk → HalfSpace, SliceDisk m f) →
    ∃ (B : GK →+ GK →+ QZ) (A : AddSubgroup (Fin m → GK)),
      (∀ x y, B x y = B y x) ∧
      (∀ x, (∀ y, B x y = 0) → x = 0) ∧
      (∀ x y, B (τ x) (τ y) = B x y) ∧
      (∀ x ∈ A, (fun i ↦ τ (x i)) ∈ A) ∧
      (∀ x, x ∈ A ↔ ∀ y ∈ A, ∑ i, B (x i) (y i) = 0) ∧
      ∀ χ : (Fin m → GK) →+ ZMod 701, χ ≠ 0 → (∀ x ∈ A, χ x = 0) → Pchi χ ≠ 0 →
        IsNormUpToUnits ((Pchi χ).map (algebraMap O K))

/-- **Theorem 1**, from the Kirk–Livingston hypothesis: no positive connected sum
`#^m (12n846)` bounds a locally flat disk in `B⁴`. -/
theorem infiniteTopologicalOrder12n846_of_kirkLivingston
    (h : ∀ m, 1 ≤ m → KirkLivingston m) : InfiniteTopologicalOrder12n846 := by
  intro m hm hslice
  obtain ⟨B, A, hsymm, hnons, hτB, hτA, hA, hnorm⟩ := h m hm hslice
  exact obstruction hm B A hsymm hnons hτB hτA (fun x hx y hy ↦ (hA x).mp hx y hy) hnorm

end LittleGrasshopper.Concordance
