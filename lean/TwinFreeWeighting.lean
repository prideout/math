/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Two Weights Suffice for Twin-Free Hypergraphs

Partial formalization of Note 0013. The vertex sums are `Hypergraph123.color`, and the notions
`IsWeakWeighting`, `TwinFree` and `degree` are in `TwoWeight.Basic`.

* The three theorems are **stated** as `TwoWeights`, `BoundedLists` and `PolynomialDegrees`. Their
  proofs are not formalized, except that the second implies the first
  (`twoWeights_of_boundedLists`).
* Lemma 3, a rounding argument of Beck and Fiala, is proved as `exists_rounding`.
* Lemma 6, a sign argument of Bang, is proved as `exists_signs`.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight

/-! ### Statements -/

/-- **Theorem 1** (Conjecture 12 of Kalkowski, Karoński and Pfender). For all large enough `r`,
the labels `{1, 2}` suffice for a twin-free `r`-uniform hypergraph. -/
def TwoWeights : Prop :=
  ∃ R : ℕ, ∀ r ≥ R, ∀ (α : Type) [Fintype α] (H : Hypergraph α),
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e = 1 ∨ x e = 2) ∧ IsWeakWeighting H x

/-- **Theorem 2.** For all large enough `r`, depending on `C` and `δ`, any lists of two real
numbers in `[1, C]` at distance at least `δ` suffice for a twin-free `r`-uniform hypergraph. -/
def BoundedLists : Prop :=
  ∀ C δ : ℝ, 1 < C → 0 < δ → ∃ R : ℕ, ∀ r ≥ R, ∀ (α : Type) [Fintype α] (H : Hypergraph α),
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H →
    ∀ a b : H.edgeSet → ℝ, (∀ e, 1 ≤ a e ∧ a e + δ ≤ b e ∧ b e ≤ C) →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e = a e ∨ x e = b e) ∧ IsWeakWeighting H x

/-- **Theorem 3.** For all large enough `r`, depending on `D`, any lists of two real numbers and
any vertex offsets are fine for a twin-free `r`-uniform hypergraph of maximum degree at most
`r ^ D`. -/
def PolynomialDegrees : Prop :=
  ∀ D : ℕ, ∃ R : ℕ, ∀ r ≥ R, ∀ (α : Type) [Fintype α] (H : Hypergraph α),
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H → (∀ v, degree H v ≤ r ^ D) →
    ∀ (L : H.edgeSet → Finset ℝ) (b : α → ℝ), (∀ e, #(L e) = 2) →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
        ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, b u + color H x u ≠ b v + color H x v

/-- Theorem 1 is the case of the lists `{1, 2}` in Theorem 2. -/
theorem twoWeights_of_boundedLists (h : BoundedLists) : TwoWeights := by
  obtain ⟨R, hR⟩ := h 2 1 (by norm_num) one_pos
  refine ⟨R, fun r hr α _ H uniform twin ↦ ?_⟩
  exact hR r hr α H uniform twin (fun _ ↦ 1) (fun _ ↦ 2) fun _ ↦ by norm_num

/-! ### Rounding -/

section Rounding

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The coordinates of `z` other than `0` and `1`. -/
def frac (z : κ → ℝ) : Finset κ :=
  univ.filter fun f ↦ z f ≠ 0 ∧ z f ≠ 1

omit [DecidableEq κ] in
theorem mem_frac {z : κ → ℝ} {f : κ} : f ∈ frac z ↔ z f ≠ 0 ∧ z f ≠ 1 := by simp [frac]

omit [DecidableEq κ] in
/-- From a point of the unit cube, follow a line until one more coordinate is `0` or `1`. -/
theorem exists_step (z d : κ → ℝ) (hz : ∀ f, 0 ≤ z f ∧ z f ≤ 1) (hd : d ≠ 0)
    (hsupp : ∀ f, f ∉ frac z → d f = 0) :
    ∃ t : ℝ, (∀ f, 0 ≤ z f + t * d f ∧ z f + t * d f ≤ 1) ∧
      ∃ f ∈ frac z, f ∉ frac fun f ↦ z f + t * d f := by
  classical
  -- The time at which the coordinate `f` leaves the interval.
  let τ : κ → ℝ := fun f ↦ if 0 < d f then (1 - z f) / d f else -z f / d f
  obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp hd
  have hne : (univ.filter fun f ↦ d f ≠ 0).Nonempty := ⟨f₀, by simpa using hf₀⟩
  obtain ⟨g, hg, hmin⟩ := exists_min_image _ τ hne
  have hg0 : d g ≠ 0 := (mem_filter.mp hg).2
  have hτ : ∀ f, d f ≠ 0 → 0 ≤ τ f := fun f hf ↦ by
    simp only [τ]
    split_ifs with h
    · exact div_nonneg (by linarith [(hz f).2]) h.le
    · exact div_nonneg_of_nonpos (by linarith [(hz f).1]) (not_lt.mp h)
  refine ⟨τ g, fun f ↦ ?_, g, ?_, ?_⟩
  · by_cases hf : d f = 0
    · simpa [hf] using hz f
    have h0 := hτ g hg0
    have h1 : τ g ≤ τ f := hmin f (by simpa using hf)
    rcases lt_or_gt_of_ne hf with neg | pos
    · have : τ f * d f = -z f := by simp only [τ, ite_eq_right (not_lt.mpr neg.le)]; field_simp
      constructor
      · nlinarith
      · nlinarith [(hz f).2]
    · have : τ f * d f = 1 - z f := by simp only [τ, ite_eq_left pos]; field_simp
      constructor
      · nlinarith [(hz f).1]
      · nlinarith
  · by_contra h
    exact hg0 (hsupp g h)
  · rw [mem_frac, not_and_or, not_not, not_not]
    rcases lt_or_gt_of_ne hg0 with neg | pos
    · left
      have : τ g * d g = -z g := by simp only [τ, ite_eq_right (not_lt.mpr neg.le)]; field_simp
      linarith
    · right
      have : τ g * d g = 1 - z g := by simp only [τ, ite_eq_left pos]; field_simp
      linarith

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
/-- Fewer than `#F` linear conditions leave a nonzero direction that is supported on `F`. -/
theorem exists_direction [Finite κ] (S : ι → Finset κ) (ω : κ → ℝ) (F : Finset κ) (I : Finset ι)
    (h : #I < #F) :
    ∃ d : κ → ℝ, d ≠ 0 ∧ (∀ f, f ∉ F → d f = 0) ∧ ∀ i ∈ I, ∑ f ∈ S i, ω f * d f = 0 := by
  classical
  have := Fintype.ofFinite κ
  let T : (κ → ℝ) →ₗ[ℝ] (I ⊕ {f // f ∉ F}) → ℝ := LinearMap.pi
    (Sum.elim (fun i ↦ ∑ f ∈ S i, ω f • LinearMap.proj f) fun f ↦ LinearMap.proj f.val)
  have hT : T.ker ≠ ⊥ := T.ker_ne_bot_of_finrank_lt (by
    have := F.card_le_univ
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_subtype_compl]
    omega)
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).mp hT
  have hd' := LinearMap.mem_ker.mp hd
  refine ⟨d, hd0, fun f hf ↦ ?_, fun i hi ↦ ?_⟩
  · simpa [T] using congrFun hd' (Sum.inr ⟨f, hf⟩)
  · simpa [T] using congrFun hd' (Sum.inl ⟨i, hi⟩)

/-- **Lemma 3** (Beck and Fiala). If every point is in at most `Δ` of the sets, then we can round
a point of the unit cube to a vertex and change each weighted sum over a set by at most `Δ`. -/
theorem exists_rounding (S : ι → Finset κ) (ω : κ → ℝ) (hω : ∀ f, |ω f| ≤ 1) (Δ : ℕ)
    (hΔ : ∀ f, #{i | f ∈ S i} ≤ Δ) (z : κ → ℝ) (hz : ∀ f, 0 ≤ z f ∧ z f ≤ 1) :
    ∃ y : κ → ℝ, (∀ f, y f = 0 ∨ y f = 1) ∧ (∀ f, f ∉ frac z → y f = z f) ∧
      ∀ i, |∑ f ∈ S i, ω f * (y f - z f)| ≤ Δ := by
  classical
  induction hn : #(frac z) using Nat.strong_induction_on generalizing z with
  | _ n ih =>
  subst hn
  rcases (frac z).eq_empty_or_nonempty with h0 | hF
  · refine ⟨z, fun f ↦ ?_, fun _ _ ↦ rfl, fun i ↦ by simp⟩
    have : f ∉ frac z := by simp [h0]
    rw [mem_frac] at this
    tauto
  -- Fewer sets than fractional coordinates have more than `Δ` such coordinates.
  let I : Finset ι := univ.filter fun i ↦ Δ < #(S i ∩ frac z)
  have hI : #I < #(frac z) := by
    by_contra! h
    have count : ∑ i ∈ I, #(S i ∩ frac z) ≤ #(frac z) * Δ := by
      calc ∑ i ∈ I, #(S i ∩ frac z) ≤ ∑ i, #(S i ∩ frac z) :=
            sum_le_sum_of_subset (subset_univ _)
        _ = ∑ f ∈ frac z, #{i | f ∈ S i} := by
            simp_rw [card_filter, inter_comm (S _), ← filter_mem_eq_inter, card_filter]
            exact sum_comm
        _ ≤ #(frac z) * Δ := by
            simpa using sum_le_card_nsmul (frac z) _ Δ fun f _ ↦ hΔ f
    have big : #I * (Δ + 1) ≤ ∑ i ∈ I, #(S i ∩ frac z) := by
      simpa using card_nsmul_le_sum I _ (Δ + 1) fun i hi ↦ (mem_filter.mp hi).2
    have pos := hF.card_pos
    nlinarith
  -- Move in a direction that preserves the sums over these sets.
  obtain ⟨d, hd, hsupp, hker⟩ : ∃ d : κ → ℝ, d ≠ 0 ∧ (∀ f, f ∉ frac z → d f = 0) ∧
      ∀ i ∈ I, ∑ f ∈ S i, ω f * d f = 0 := exists_direction S ω _ I hI
  obtain ⟨t, hcube, g, hg, hg'⟩ := exists_step z d hz hd hsupp
  let z' : κ → ℝ := fun f ↦ z f + t * d f
  have keep : ∀ f, f ∉ frac z → z' f = z f := fun f hf ↦ by simp [z', hsupp f hf]
  have sub : frac z' ⊆ frac z := fun f hf ↦ by
    by_contra h
    rw [mem_frac, keep f h, ← mem_frac] at hf
    exact h hf
  obtain ⟨y, hy, agree, bound⟩ :=
    ih _ (card_lt_card ⟨sub, fun h ↦ hg' (h hg)⟩) z' hcube rfl
  have agree' : ∀ f, f ∉ frac z → y f = z f := fun f hf ↦
    (agree f fun h ↦ hf (sub h)).trans (keep f hf)
  refine ⟨y, hy, agree', fun i ↦ ?_⟩
  by_cases hi : i ∈ I
  · have : ∑ f ∈ S i, ω f * (y f - z f) = ∑ f ∈ S i, ω f * (y f - z' f) := by
      have := hker i hi
      rw [← sub_eq_zero, ← sum_sub_distrib]
      calc _ = t * ∑ f ∈ S i, ω f * d f := by
            rw [mul_sum]; exact sum_congr rfl fun f _ ↦ by simp only [z']; ring
        _ = 0 := by rw [this, mul_zero]
    rw [this]
    exact bound i
  · have few : #(S i ∩ frac z) ≤ Δ := by simpa [I] using hi
    calc |∑ f ∈ S i, ω f * (y f - z f)| = |∑ f ∈ S i ∩ frac z, ω f * (y f - z f)| := by
          congr 1
          refine (sum_subset inter_subset_left fun f hf hf' ↦ ?_).symm
          rw [agree' f fun h ↦ hf' (mem_inter.mpr ⟨hf, h⟩), sub_self, mul_zero]
      _ ≤ ∑ f ∈ S i ∩ frac z, |ω f * (y f - z f)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ f ∈ S i ∩ frac z, 1 := by
          refine sum_le_sum fun f _ ↦ ?_
          rw [abs_mul]
          rw [← one_mul (1 : ℝ)]
          refine mul_le_mul (hω f) (abs_le.mpr ?_) (abs_nonneg _) zero_le_one
          rcases hy f with h | h <;> rw [h] <;> constructor <;> linarith [(hz f).1, (hz f).2]
      _ ≤ Δ := by simpa using (Nat.cast_le (α := ℝ)).mpr few

end Rounding

/-! ### Signs -/

/-- The effect on a sum of flipping one of the arguments. -/
theorem sum_flip {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] (F : ι → Bool → M)
    (q : ι → Bool) (i : ι) :
    ∑ j, F j (Function.update q i (!q i) j) = ∑ j, F j (q j) + (F i (!q i) - F i (q i)) := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

open scoped RealInnerProductSpace in
/-- **Lemma 6** (Bang). Given nonzero vectors `u i`, reals `c i` and positive widths `w i`, some
signed combination `z` of the vectors `(w i / ‖u i‖²) • u i` has `|⟪u i, z⟫ - c i| ≥ w i` for all
`i`. -/
theorem exists_signs {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ι → E) (hu : ∀ i, u i ≠ 0) (c w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i, w i ≤ |⟪u i, ∑ j, (ε j * (w j / ‖u j‖ ^ 2)) • u j⟫ - c i| := by
  classical
  let l : ι → ℝ := fun i ↦ w i / ‖u i‖ ^ 2
  have hl : ∀ i, 0 < l i := fun i ↦ div_pos (hw i) (pow_pos (norm_pos_iff.mpr (hu i)) 2)
  have hlw : ∀ i, l i * ‖u i‖ ^ 2 = w i := fun i ↦
    div_mul_cancel₀ _ (pow_pos (norm_pos_iff.mpr (hu i)) 2).ne'
  let s : Bool → ℝ := fun q ↦ if q then 1 else -1
  let Z : (ι → Bool) → E := fun q ↦ ∑ j, (s (q j) * l j) • u j
  let Φ : (ι → Bool) → ℝ := fun q ↦ ‖Z q‖ ^ 2 - 2 * ∑ j, s (q j) * l j * c j
  obtain ⟨q, -, hq⟩ := exists_max_image univ Φ univ_nonempty
  refine ⟨fun i ↦ s (q i), fun i ↦ by cases h : q i <;> simp [s, h], fun i ↦ ?_⟩
  -- Compare with the choice that flips the sign `i`.
  let q' := Function.update q i (!q i)
  have hs : s (q i) * s (q i) = 1 := by cases q i <;> simp [s]
  have hflip : s (!q i) = -s (q i) := by cases q i <;> simp [s]
  have hZ : Z q' = Z q + (-(2 * (s (q i) * l i))) • u i := by
    simp only [Z, q']
    rw [sum_flip fun j b ↦ (s b * l j) • u j, hflip, ← sub_smul]
    congr 2
    ring
  have hc : ∑ j, s (q' j) * l j * c j = ∑ j, s (q j) * l j * c j - 2 * (s (q i) * l i) * c i := by
    simp only [q']
    rw [sum_flip fun j b ↦ s b * l j * c j, hflip]
    ring
  have key := hq q' (mem_univ _)
  have hnorm : ‖Z q'‖ ^ 2 = ‖Z q‖ ^ 2 - 4 * (s (q i) * l i) * ⟪u i, Z q⟫ + 4 * l i * w i := by
    rw [hZ, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm, ← hlw i]
    linear_combination (4 * l i ^ 2 * ‖u i‖ ^ 2) * hs
  simp only [Φ] at key
  rw [hnorm, hc] at key
  have main : w i ≤ s (q i) * (⟪u i, Z q⟫ - c i) := by
    have := hl i
    have : l i * w i ≤ l i * (s (q i) * (⟪u i, Z q⟫ - c i)) := by linarith
    exact le_of_mul_le_mul_left this (hl i)
  calc w i ≤ s (q i) * (⟪u i, Z q⟫ - c i) := main
    _ ≤ |s (q i) * (⟪u i, Z q⟫ - c i)| := le_abs_self _
    _ = |⟪u i, Z q⟫ - c i| := by
      rw [abs_mul]
      cases q i <;> simp [s]

end LittleGrasshopper.TwinFreeWeighting
