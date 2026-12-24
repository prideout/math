/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rounding and signs

* Lemma 3, a rounding argument of Beck and Fiala, is `exists_rounding`. With it, `exists_thin`
  makes a set of undecided edges sparser.
* Lemma 6, a sign argument of Bang, is `exists_signs`.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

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

/-! ### Thinning -/

/-- **Lemma 4, later sets.** A set that is evenly spread over the sets `X i` has a subset that is
sparser by a factor `N` and still evenly spread, with the same error. -/
theorem exists_thin {E τ : Type} [Finite E] [DecidableEq E] [Fintype τ] (R : Finset E)
    (X : τ → Finset E) (Δ P N : ℕ) (hN : 2 ≤ N) (hΔ : ∀ f, #{i | f ∈ X i} ≤ Δ)
    (h : ∀ i, Spread R (X i) P (8 * Δ)) :
    ∃ R' ⊆ R, ∀ i, Spread R' (X i) (P * N) (8 * Δ) := by
  classical
  have := Fintype.ofFinite E
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  let z : E → ℝ := fun f ↦ if f ∈ R then 1 / N else 0
  have hz : ∀ f, 0 ≤ z f ∧ z f ≤ 1 := fun f ↦ by
    simp only [z]
    split_ifs
    · exact ⟨by positivity, (div_le_one hN0).mpr hN1⟩
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨y, hy, agree, bound⟩ := exists_rounding X (fun _ ↦ 1) (by simp) Δ hΔ z hz
  have hy0 : ∀ f ∉ R, y f = 0 := fun f hf ↦ by
    rw [agree f (by simp [mem_frac, z, hf])]
    simp [z, hf]
  let R' := R.filter fun f ↦ y f = 1
  have hsum (X : Finset E) : ∑ f ∈ X, y f = #(X ∩ R') := by
    rw [card_eq_sum_ones, Nat.cast_sum, ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun f _ ↦ ?_
    by_cases hf : f ∈ R
    · rcases hy f with h | h <;> simp [R', hf, h]
    · simp [R', hf, hy0 f hf]
  have hsumz (X : Finset E) : ∑ f ∈ X, z f = #(X ∩ R) / N := by
    simp only [z]
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one_div]
  refine ⟨R', filter_subset _ _, fun i ↦ ?_⟩
  have hb := bound i
  simp only [one_mul, sum_sub_distrib, hsum, hsumz] at hb
  obtain ⟨h₁, h₂⟩ := abs_le.mp hb
  have e₁ : N * #(X i ∩ R') ≤ #(X i ∩ R) + N * Δ := by
    have : (N : ℝ) * #(X i ∩ R') ≤ #(X i ∩ R) + N * Δ := by
      have : (N : ℝ) * (#(X i ∩ R) / N) = #(X i ∩ R) := by field_simp
      nlinarith
    exact_mod_cast this
  have e₂ : #(X i ∩ R) ≤ N * #(X i ∩ R') + N * Δ := by
    have : (#(X i ∩ R) : ℝ) ≤ N * #(X i ∩ R') + N * Δ := by
      have : (N : ℝ) * (#(X i ∩ R) / N) = #(X i ∩ R) := by field_simp
      nlinarith
    exact_mod_cast this
  obtain ⟨g₁, g₂⟩ := h i
  have e₃ : P * Δ * 2 ≤ P * Δ * N := Nat.mul_le_mul_left _ hN
  constructor
  · nlinarith [Nat.mul_le_mul_left P e₁]
  · nlinarith [Nat.mul_le_mul_left P e₂]

end LittleGrasshopper.TwinFreeWeighting
