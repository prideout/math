/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.Basic
import TwoWeight.LargeBinom
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Anticoncentration

The probability that a random labeling fails a test, for some labeling of the undecided edges.
Labelings are taken from a product set, in which every edge has one or two allowed labels.

* `rank_anti`: tests with many independent columns.
* `block_anti`: tests with independent blocks of repeated columns, by the Littlewood–Offord
  inequality.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

/-! ### The Littlewood–Offord inequality -/

section LittlewoodOfford

variable {ι : Type*}

/-- By Sperner's theorem, few subsets have a sum in a half-open interval that is not longer than
the smallest term. -/
theorem card_sum_mem_Ico_le (s : Finset ι) {g : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i ∈ s, δ ≤ g i) (x : ℝ) :
    #(s.powerset.filter fun S ↦ x ≤ ∑ i ∈ S, g i ∧ ∑ i ∈ S, g i < x + δ) ≤
      (#s).choose (#s / 2) := by
  classical
  let e : Finset {i // i ∈ s} → Finset ι := fun S ↦ S.map (Function.Embedding.subtype _)
  let 𝒮 : Finset (Finset {i // i ∈ s}) :=
    univ.filter fun S ↦ x ≤ ∑ i ∈ S, g i ∧ ∑ i ∈ S, g i < x + δ
  have hanti : IsAntichain (· ⊆ ·) (𝒮 : Set (Finset {i // i ∈ s})) := by
    intro S hS T hT hne hST
    simp only [𝒮, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hS hT
    obtain ⟨i, hiT, hiS⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hST, hne⟩)
    have h1 : ∑ j ∈ insert i S, g j ≤ ∑ j ∈ T, g j :=
      sum_le_sum_of_subset_of_nonneg (insert_subset hiT hST) fun j _ _ ↦
        hδ.le.trans (hg j j.property)
    rw [sum_insert hiS] at h1
    linarith [hg i i.property]
  have h := hanti.sperner
  rw [Fintype.card_coe] at h
  refine le_trans ?_ h
  refine card_le_card_of_surjOn e fun S hS ↦ ?_
  obtain ⟨hSs, hS⟩ := mem_filter.mp (mem_coe.mp hS)
  rw [mem_powerset] at hSs
  have he : e (S.subtype (· ∈ s)) = S := subtype_map_of_mem fun i hi ↦ hSs hi
  refine ⟨S.subtype (· ∈ s), mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩), he⟩
  have : ∑ i ∈ S.subtype (· ∈ s), g i = ∑ i ∈ S, g i := by
    conv_rhs => rw [← he]
    simp [e]
  rwa [this]

/-- **The Littlewood–Offord inequality.** -/
theorem card_sum_mem_Icc_le (s : Finset ι) {g : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i ∈ s, δ ≤ g i) (x : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (#(s.powerset.filter fun S ↦ x ≤ ∑ i ∈ S, g i ∧ ∑ i ∈ S, g i ≤ x + w) : ℝ) ≤
      (1 + w / δ) * (#s).choose (#s / 2) := by
  classical
  set N := ⌊w / δ⌋₊
  have hcov : (s.powerset.filter fun S ↦ x ≤ ∑ i ∈ S, g i ∧ ∑ i ∈ S, g i ≤ x + w) ⊆
      (range (N + 1)).biUnion fun j ↦ s.powerset.filter fun S ↦
        x + j * δ ≤ ∑ i ∈ S, g i ∧ ∑ i ∈ S, g i < x + j * δ + δ := by
    intro S hS
    obtain ⟨hSs, h1, h2⟩ := mem_filter.mp hS
    set y := ∑ i ∈ S, g i
    have hy : 0 ≤ (y - x) / δ := div_nonneg (by linarith) hδ.le
    refine mem_biUnion.mpr ⟨⌊(y - x) / δ⌋₊, mem_range.mpr (Nat.lt_succ_of_le ?_),
      mem_filter.mpr ⟨hSs, ?_, ?_⟩⟩
    · exact Nat.floor_le_floor ((div_le_div_iff_of_pos_right hδ).mpr (by linarith))
    · have := (le_div_iff₀ hδ).mp (Nat.floor_le hy)
      linarith
    · have := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((y - x) / δ))
      linarith
  have h1 := (card_le_card hcov).trans card_biUnion_le
  have h2 : ∑ j ∈ range (N + 1), #(s.powerset.filter fun S ↦
      x + j * δ ≤ ∑ i ∈ S, g i ∧ ∑ i ∈ S, g i < x + j * δ + δ) ≤
        (N + 1) * (#s).choose (#s / 2) := by
    refine (sum_le_card_nsmul _ _ _ fun j _ ↦ card_sum_mem_Ico_le s hδ hg _).trans ?_
    simp
  have h3 : (N : ℝ) ≤ w / δ := Nat.floor_le (div_nonneg hw hδ.le)
  calc _ ≤ (((N + 1) * (#s).choose (#s / 2) : ℕ) : ℝ) := Nat.cast_le.mpr (h1.trans h2)
    _ = ((N : ℝ) + 1) * (#s).choose (#s / 2) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- The central binomial coefficient is at most `2 ^ h / √k` for `h ≥ k ≥ 1`. -/
theorem choose_half_le {h k : ℕ} (hk : 1 ≤ k) (hkh : k ≤ h) :
    ((h.choose (h / 2) : ℕ) : ℝ) ≤ 1 / √k * 2 ^ h := by
  have h1 : ((h.choose (h / 2) : ℕ) : ℝ) ^ 2 * h ≤ (2 ^ h) ^ 2 := by
    have := Large.choose_sq_mul_le h (h / 2)
    calc _ = (((h.choose (h / 2)) ^ 2 * h : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((4 ^ h : ℕ) : ℝ) := Nat.cast_le.mpr this
      _ = _ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : ((h.choose (h / 2) : ℕ) : ℝ) * √k ≤ 2 ^ h := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hk0.le]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h1
    exact_mod_cast hkh
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (Real.sqrt_pos.mpr hk0)]
  exact h2

end LittlewoodOfford

/-! ### Sums over blocks -/

section Blocks

variable {E : Type} [Fintype E] [DecidableEq E]

/-- On a fiber over the coordinates outside `B`, the sum of the labels in `B` lies in a short
interval with small probability, if `B` has at least `k` free labels. -/
theorem card_block_sum_le {a b : E → ℝ} {δ : ℝ} (hδ : 0 < δ) (hab : ∀ f, δ ≤ b f - a f)
    {𝒜 : E → Finset Bool} {B : Finset E} {ω : E → Bool} (hω : ω ∈ Fintype.piFinset 𝒜) {k : ℕ}
    (hk : 1 ≤ k) (hkB : k ≤ #(B.filter fun f ↦ 𝒜 f = univ)) (y : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    (#((Fintype.piFinset 𝒜 ∩ Large.fiber B ω).filter fun ω' ↦
      |∑ f ∈ B, lab a b ω' f - y| ≤ w * δ) : ℝ) ≤
        (1 + 2 * w) / √k * #(Fintype.piFinset 𝒜 ∩ Large.fiber B ω) := by
  classical
  rw [(Large.card_fiber_piFinset (B := B) hω).1]
  set Fr := B.filter fun f ↦ 𝒜 f = univ
  -- Outside `Fr` the labels are fixed.
  have hout : ∀ ω' ∈ Fintype.piFinset 𝒜 ∩ Large.fiber B ω, ∀ f ∉ Fr, ω' f = ω f := by
    intro ω' hω' f hf
    obtain ⟨h1, h2⟩ := mem_inter.mp hω'
    rw [Fintype.mem_piFinset] at h1 hω
    rw [Large.mem_fiber] at h2
    by_cases hfB : f ∈ B
    · by_contra hne
      refine hf (mem_filter.mpr ⟨hfB, eq_univ_iff_forall.mpr fun c ↦ ?_⟩)
      by_cases hc : c = ω f
      · exact hc ▸ hω f
      · have : c = ω' f := by cases c <;> cases h : ω f <;> cases h' : ω' f <;> simp_all
        exact this ▸ h1 f
    · exact h2 f hfB
  set c₀ := ∑ f ∈ B, lab a b (fun f ↦ if f ∈ Fr then false else ω f) f
  have hsum : ∀ ω' ∈ Fintype.piFinset 𝒜 ∩ Large.fiber B ω, ∑ f ∈ B, lab a b ω' f =
      c₀ + ∑ f ∈ Fr.filter (ω' · = true), (b f - a f) := by
    intro ω' hω'
    have h1 : ∑ f ∈ Fr.filter (ω' · = true), (b f - a f) =
        ∑ f ∈ B, if f ∈ Fr ∧ ω' f = true then b f - a f else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext f
      simp only [mem_filter]
      exact ⟨fun h ↦ ⟨(mem_filter.mp h.1).1, h⟩, fun h ↦ h.2⟩
    rw [h1, ← sum_add_distrib]
    refine sum_congr rfl fun f _ ↦ ?_
    by_cases hf : f ∈ Fr
    · cases h : ω' f <;> simp [lab, hf, h]
    · simp [lab, hf, hout ω' hω' f hf]
  have hinj : #((Fintype.piFinset 𝒜 ∩ Large.fiber B ω).filter fun ω' ↦
      |∑ f ∈ B, lab a b ω' f - y| ≤ w * δ) ≤ #(Fr.powerset.filter fun S ↦
        y - c₀ - w * δ ≤ ∑ f ∈ S, (b f - a f) ∧
          ∑ f ∈ S, (b f - a f) ≤ y - c₀ - w * δ + 2 * w * δ) := by
    refine card_le_card_of_injOn (fun ω' ↦ Fr.filter (ω' · = true)) ?_ ?_
    · intro ω' h
      obtain ⟨hω', h⟩ := mem_filter.mp (mem_coe.mp h)
      rw [hsum ω' hω', abs_le] at h
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_, ?_⟩) <;>
        linarith [h.1, h.2]
    · intro ω₁ h₁ ω₂ h₂ h
      have h₁ := (mem_filter.mp (mem_coe.mp h₁)).1
      have h₂ := (mem_filter.mp (mem_coe.mp h₂)).1
      funext f
      by_cases hf : f ∈ Fr
      · have := congrArg (f ∈ ·) h
        simp only [mem_filter, hf, true_and, eq_iff_iff] at this
        cases h : ω₁ f <;> cases h' : ω₂ f <;> simp_all
      · rw [hout ω₁ h₁ f hf, hout ω₂ h₂ f hf]
  have hLO := card_sum_mem_Icc_le Fr hδ (fun f _ ↦ hab f) (y - c₀ - w * δ)
    (w := 2 * w * δ) (by positivity)
  have hch := choose_half_le hk hkB
  calc _ ≤ _ := (Nat.cast_le (α := ℝ)).mpr hinj
    _ ≤ _ := hLO
    _ = (1 + 2 * w) * (#Fr).choose (#Fr / 2) := by rw [mul_div_assoc, div_self hδ.ne', mul_one]
    _ ≤ (1 + 2 * w) * (1 / √k * 2 ^ #Fr) := mul_le_mul_of_nonneg_left hch (by positivity)
    _ = _ := by push_cast; ring

open scoped Classical in
/-- Events with small probability on the fibers of disjoint blocks, each determined off the
other blocks, are almost independent. -/
theorem card_forall_le {μ : Type*} (Y : Finset (E → Bool)) (S : Finset μ)
    (B : μ → Finset E) (P : μ → (E → Bool) → Prop) {β : ℝ} (hβ : 0 ≤ β)
    (hdet : ∀ u ∈ S, ∀ m ∈ S, m ≠ u → ∀ ω ω' : E → Bool, (∀ f ∉ B u, ω f = ω' f) →
      (P m ω ↔ P m ω'))
    (hfib : ∀ u ∈ S, ∀ ω ∈ Y, (#((Y ∩ Large.fiber (B u) ω).filter (P u)) : ℝ) ≤
      β * #(Y ∩ Large.fiber (B u) ω))
    (Z : Finset (E → Bool)) (hZ : ∀ ω ∈ Z, ω ∈ Y ∧ ∀ m ∈ S, P m ω) :
    (#Z : ℝ) ≤ β ^ #S * #Y := by
  suffices H : (#(Y.filter fun ω ↦ ∀ m ∈ S, P m ω) : ℝ) ≤ β ^ #S * #Y from
    ((Nat.cast_le (α := ℝ)).mpr (card_le_card fun ω hω ↦ mem_filter.mpr (hZ ω hω))).trans H
  clear hZ
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    have h1 := ih (fun u hu m hm ↦ hdet u (mem_insert_of_mem hu) m (mem_insert_of_mem hm))
      fun u hu ↦ hfib u (mem_insert_of_mem hu)
    have hset : Y.filter (fun ω ↦ ∀ m ∈ insert u S, P m ω) =
        (Y.filter fun ω ↦ ∀ m ∈ S, P m ω).filter (P u) := by
      ext ω
      simp only [mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    rw [hset, card_insert_of_notMem hu, pow_succ']
    have h2 := Large.card_filter_le_of_fiber (Y := Y) (P := B u) (P u)
      (fun ω ↦ ∀ m ∈ S, P m ω) (c := β)
      (fun ω ω' h ↦ forall₂_congr fun m hm ↦ hdet u (mem_insert_self u S) m
        (mem_insert_of_mem hm) (fun h ↦ hu (h ▸ hm)) ω ω' h)
      (fun ω hω _ ↦ hfib u (mem_insert_self u S) ω hω)
    calc _ ≤ _ := h2
      _ ≤ β * (β ^ #S * #Y) := mul_le_mul_of_nonneg_left h1 hβ
      _ = _ := by ring

end Blocks

/-! ### Tests with independent columns -/

/-- If `P` is a set of independent columns whose labels are free, at most one undecided edge
matters, and all other labels are fixed, a random labeling fails with probability at most
`2 / 2 ^ #P`. -/
theorem rank_anti {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {F : E → Finset V}
    {a b : E → ℝ} (hab : ∀ f, a f < b f) (c : V → ℝ) {U : Finset V} {P D Q : Finset E}
    (hP : LinearIndepOn ℝ (col F U) (P : Set E)) (hPD : P ⊆ D) (_hDQ : Disjoint D Q)
    (hQ : #(sep F U ∩ Q) ≤ 1) (ω₀ : E → Bool) (𝒜 : E → Finset Bool)
    (hA : ∀ f ∈ P, 𝒜 f = univ) (hA' : ∀ f ∉ P, #(𝒜 f) = 1) :
    (#((Fintype.piFinset 𝒜).filter (· ∈ bad F a b c D Q ω₀ U)) : ℝ) ≤
      2 / 2 ^ #P * #(Fintype.piFinset 𝒜) := by
  classical
  have hcard : #(Fintype.piFinset 𝒜) = 2 ^ #P := by
    rw [Fintype.card_piFinset, ← prod_const, ← prod_subset (subset_univ P)
      fun f _ hf ↦ hA' f hf]
    exact prod_congr rfl fun f hf ↦ by simp [hA f hf]
  rw [hcard]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity)]
  -- Outside `P` the labels are fixed.
  have hfix : ∀ ω₁ ∈ Fintype.piFinset 𝒜, ∀ ω₂ ∈ Fintype.piFinset 𝒜, ∀ f ∉ P, ω₁ f = ω₂ f := by
    intro ω₁ h₁ ω₂ h₂ f hf
    obtain ⟨x, hx⟩ := card_eq_one.mp (hA' f hf)
    have h₁ := Fintype.mem_piFinset.mp h₁ f
    have h₂ := Fintype.mem_piFinset.mp h₂ f
    rw [hx, mem_singleton] at h₁ h₂
    rw [h₁, h₂]
  -- Every failing labeling extends to a labeling of `Q` with equal sums.
  have hex : ∀ ω : E → Bool, ∃ ω' : E → Bool, ω ∈ bad F a b c D Q ω₀ U → (∀ f ∈ D, ω' f = ω f) ∧
      (∀ f, f ∉ D → f ∉ Q → ω' f = ω₀ f) ∧ Mono F a b c U ω' := by
    intro ω
    by_cases h : ω ∈ bad F a b c D Q ω₀ U
    · obtain ⟨ω', h'⟩ := mem_bad.mp h
      exact ⟨ω', fun _ ↦ h'⟩
    · exact ⟨ω, fun h' ↦ absurd h' h⟩
  choose y hy using hex
  -- Two of them with the same label at the undecided edge of the support are equal.
  have key : ∀ ω₁ ∈ (Fintype.piFinset 𝒜).filter (· ∈ bad F a b c D Q ω₀ U),
      ∀ ω₂ ∈ (Fintype.piFinset 𝒜).filter (· ∈ bad F a b c D Q ω₀ U),
      (∀ f ∈ sep F U ∩ Q, y ω₁ f = y ω₂ f) → ω₁ = ω₂ := by
    intro ω₁ h₁ ω₂ h₂ hyy
    obtain ⟨hA₁, hb₁⟩ := mem_filter.mp h₁
    obtain ⟨hA₂, hb₂⟩ := mem_filter.mp h₂
    obtain ⟨hD₁, hF₁, hm₁⟩ := hy ω₁ hb₁
    obtain ⟨hD₂, hF₂, hm₂⟩ := hy ω₂ hb₂
    have hoff : ∀ f ∈ sep F U, f ∉ P → y ω₁ f = y ω₂ f := by
      intro f hf hfP
      by_cases hfD : f ∈ D
      · rw [hD₁ f hfD, hD₂ f hfD, hfix ω₁ hA₁ ω₂ hA₂ f hfP]
      · by_cases hfQ : f ∈ Q
        · exact hyy f (mem_inter.mpr ⟨hf, hfQ⟩)
        · rw [hF₁ f hfD hfQ, hF₂ f hfD hfQ]
    set g : E → ℝ := fun f ↦ lab a b (y ω₁) f - lab a b (y ω₂) f
    have hsum : ∑ f ∈ P, g f • col F U f = 0 := by
      rw [sum_subset (subset_univ P) fun f _ hf ↦ ?_]
      · funext p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        by_cases hp : p.1 ∈ U ∧ p.2 ∈ U
        · have e₁ := vsum_sub (F := F) a b c (y ω₁) hp.1 hp.2
          have e₂ := vsum_sub (F := F) a b c (y ω₂) hp.1 hp.2
          rw [hm₁ _ hp.1 _ hp.2, sub_self] at e₁
          rw [hm₂ _ hp.1 _ hp.2, sub_self] at e₂
          simp only [g, sub_mul, sum_sub_distrib]
          linarith
        · simp [col, hp]
      · by_cases hfs : f ∈ sep F U
        · simp [g, lab, hoff f hfs hf]
        · rw [col_eq_zero_of_notMem_sep hfs, smul_zero]
    have hg := linearIndepOn_finset_iff.mp hP g hsum
    funext f
    by_cases hf : f ∈ P
    · have := sub_eq_zero.mp (hg f hf)
      simp only [lab, hD₁ f (hPD hf), hD₂ f (hPD hf)] at this
      have hne := (hab f).ne
      cases h1 : ω₁ f <;> cases h2 : ω₂ f <;> simp only [h1, h2] at this <;>
        first | rfl | exact absurd this hne | exact absurd this hne.symm
    · exact hfix ω₁ hA₁ ω₂ hA₂ f hf
  have : #((Fintype.piFinset 𝒜).filter (· ∈ bad F a b c D Q ω₀ U)) ≤ 2 := by
    rcases (sep F U ∩ Q).eq_empty_or_nonempty with h0 | ⟨f₀, hf₀⟩
    · refine (card_le_one.mpr fun ω₁ h₁ ω₂ h₂ ↦ key ω₁ h₁ ω₂ h₂ ?_).trans one_le_two
      simp [h0]
    · calc _ ≤ #(univ : Finset Bool) :=
            card_le_card_of_injOn (fun ω ↦ y ω f₀) (fun _ _ ↦ mem_coe.mpr (mem_univ _))
              fun ω₁ h₁ ω₂ h₂ h ↦ key ω₁ (mem_coe.mp h₁) ω₂ (mem_coe.mp h₂) fun f hf ↦ by
                rw [card_le_one.mp hQ f hf f₀ hf₀]; exact h
        _ = 2 := by simp
  exact_mod_cast this

/-! ### Tests with independent blocks -/

/-- The entries of the adjugate of an integer matrix with entries in `{-1, 0, 1}` are bounded. -/
theorem abs_adjugate_le {M : ℕ} {A : Matrix (Fin M) (Fin M) ℤ} (hA : ∀ i j, |A i j| ≤ 1)
    (i j : Fin M) : |A.adjugate i j| ≤ M.factorial := by
  rw [Matrix.adjugate_apply]
  have h := Matrix.det_le (A := A.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs)
    (x := (1 : ℤ)) fun k l ↦ by
      rw [AbsoluteValue.abs_apply, Matrix.updateRow_apply]
      split_ifs with hk
      · by_cases hl : l = i
        · subst hl; simp
        · simp [Pi.single_eq_of_ne hl]
      · exact hA k l
  simpa using h

/-- If each of the `M` independent blocks has at least `k` free labels, and the undecided edges
change differences by at most `J δ`, where `δ` is the smallest gap between two labels of an edge,
a random labeling fails with probability at most `(κ (1 + J) / √k) ^ M`. -/
theorem block_anti (M : ℕ) : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {V E : Type} [DecidableEq V] [Fintype E]
    [DecidableEq E] {F : E → Finset V} {U : Finset V} {h₀ : ℕ} (T : BlockTest F U M h₀)
    (a b : E → ℝ) (c : V → ℝ) (D Q : Finset E) (ω₀ : E → Bool) (δ J : ℝ) (k : ℕ)
    (R : Fin M → Finset E) (𝒜 : E → Finset Bool),
    0 < δ → (∀ f, δ ≤ b f - a f) → 0 ≤ J → Disjoint D Q →
    (∀ u ∈ U, ∀ v ∈ U, ∑ f ∈ Q ∩ diff F u v, (b f - a f) ≤ J * δ) →
    (∀ m, R m ⊆ T.B m ∩ D) → 1 ≤ k → (∀ f, (𝒜 f).Nonempty) →
    (∀ m, k ≤ #((R m).filter fun f ↦ 𝒜 f = univ)) →
    (#((Fintype.piFinset 𝒜).filter (· ∈ bad F a b c D Q ω₀ U)) : ℝ) ≤
      (κ * (1 + J) / √k) ^ M * #(Fintype.piFinset 𝒜) := by
  set K : ℝ := M * M.factorial
  have hK : 0 ≤ K := by positivity
  refine ⟨1 + 2 * K, by linarith, ?_⟩
  intro V E _ _ _ F U h₀ T a b c D Q ω₀ δ J k R 𝒜 hδ hab hJ hDQ hQ hR hk hne hfair
  have hRB : ∀ m, R m ⊆ T.B m := fun m ↦ (hR m).trans inter_subset_left
  have hRD : ∀ m, R m ⊆ D := fun m ↦ (hR m).trans inter_subset_right
  have hdisj : ∀ i j, i ≠ j → Disjoint (R i) (R j) := fun i j hij ↦
    (T.disjoint hij).mono (hRB i) (hRB j)
  -- The entries of the block matrix.
  let e : Fin M → E → ℤ := fun i f ↦ (if T.v i ∈ F f then 1 else 0) - (if T.v₀ ∈ F f then 1 else 0)
  have he : ∀ i f, |e i f| ≤ 1 := fun i f ↦ by
    simp only [e]; split_ifs <;> simp
  have hent : ∀ i m, ∀ f ∈ R m, T.A i m = e i f := fun i m f hf ↦ T.entry i m f (hRB m hf)
  have hA1 : ∀ i m, |T.A i m| ≤ 1 := by
    intro i m
    obtain ⟨f, hf⟩ := card_pos.mp (lt_of_lt_of_le hk (hfair m))
    rw [hent i m f (mem_filter.mp hf).1]
    exact he i f
  -- The labeling in which the undecided edges have their smaller labels.
  let t : (E → Bool) → E → Bool := fun ω f ↦ if f ∈ D then ω f else if f ∈ Q then false else ω₀ f
  let ξ : Fin M → (E → Bool) → ℝ := fun m ω ↦ ∑ f ∈ R m, lab a b ω f
  let O : Finset E := univ.filter fun f ↦ ∀ m, f ∉ R m
  let g : Fin M → (E → Bool) → ℝ := fun i ω ↦
    c (T.v i) - c T.v₀ + ∑ f ∈ O, lab a b (t ω) f * e i f
  let d : Fin M → (E → Bool) → ℝ := fun i ω ↦ g i ω + ∑ m, T.A i m * ξ m ω
  -- `d` is the difference of the sums at `v i` and `v₀`.
  have hd : ∀ i ω, d i ω = c (T.v i) - c T.v₀ + ∑ f, lab a b (t ω) f * e i f := by
    intro i ω
    have h1 : ∑ m, (T.A i m : ℝ) * ξ m ω = ∑ f ∈ univ.biUnion R, lab a b (t ω) f * e i f := by
      rw [sum_biUnion fun m _ m' _ h ↦ hdisj m m' h]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun f hf ↦ ?_
      rw [hent i m f hf, mul_comm]
      simp [lab, t, hRD m hf]
    have h2 : O = (univ.biUnion R)ᶜ := by ext f; simp [O]
    simp only [d, g]
    rw [h1, h2, add_assoc, sum_compl_add_sum]
  -- If the test fails, all differences are small.
  have hsmall : ∀ ω ∈ bad F a b c D Q ω₀ U, ∀ i, |d i ω| ≤ J * δ := by
    intro ω hω i
    obtain ⟨ω', hD, hF, hm⟩ := mem_bad.mp hω
    have h0 := vsum_sub (F := F) a b c ω' (T.mem i) T.mem₀
    rw [hm _ (T.mem i) _ T.mem₀, sub_self] at h0
    have hcol : ∀ f, col F U f (T.v i, T.v₀) = e i f := fun f ↦ by
      simp [col, T.mem i, T.mem₀, e]
    simp only [hcol] at h0
    have h1 : d i ω = ∑ f, (lab a b (t ω) f - lab a b ω' f) * e i f := by
      rw [hd]
      simp only [sub_mul, sum_sub_distrib]
      linarith
    rw [h1]
    refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_ (hQ _ (T.mem i) _ T.mem₀))
    rw [← sum_subset (subset_univ (Q ∩ diff F (T.v i) T.v₀))]
    · refine sum_le_sum fun f hf ↦ ?_
      have hfQ := (mem_inter.mp hf).1
      have hfD : f ∉ D := fun h ↦ disjoint_left.mp hDQ h hfQ
      have hef : |(e i f : ℝ)| ≤ 1 := by exact_mod_cast he i f
      have hgap : 0 ≤ b f - a f := hδ.le.trans (hab f)
      have h3 : |lab a b (t ω) f - lab a b ω' f| ≤ b f - a f := by
        have : t ω f = false := by simp [t, hfD, hfQ]
        rw [lab, this, lab]
        cases ω' f
        · simp [hgap]
        · simp [abs_sub_comm (a f), abs_of_nonneg hgap]
      rw [abs_mul]
      nlinarith [abs_nonneg (lab a b (t ω) f - lab a b ω' f), abs_nonneg (e i f : ℝ)]
    · intro f _ hf
      by_cases hfQ : f ∈ Q
      · have : ¬ f ∈ diff F (T.v i) T.v₀ := fun h ↦ hf (mem_inter.mpr ⟨hfQ, h⟩)
        rw [mem_diff, not_not] at this
        have : e i f = 0 := by simp [e, this]
        simp [this]
      · have : t ω f = ω' f := by
          by_cases hfD : f ∈ D
          · simp [t, hfD, hD f hfD]
          · simp [t, hfD, hfQ, hF f hfD hfQ]
        simp [lab, this]
  -- Hence every block sum is close to a value determined off the blocks.
  have hdet : (1 : ℝ) ≤ |(T.A.det : ℝ)| := by exact_mod_cast Int.one_le_abs T.det_ne
  have hdet0 : (T.A.det : ℝ) ≠ 0 := by exact_mod_cast T.det_ne
  let y : Fin M → (E → Bool) → ℝ := fun m ω ↦ -(∑ i, T.A.adjugate m i * g i ω) / T.A.det
  have hξ : ∀ ω ∈ bad F a b c D Q ω₀ U, ∀ m, |ξ m ω - y m ω| ≤ K * J * δ := by
    intro ω hω m
    have h1 : ∑ i, (T.A.adjugate m i : ℝ) * d i ω =
        ∑ i, (T.A.adjugate m i : ℝ) * g i ω + T.A.det * ξ m ω := by
      simp only [d, mul_add, sum_add_distrib, add_right_inj, mul_sum]
      rw [sum_comm]
      have h2 : ∀ m', ∑ i, T.A.adjugate m i * T.A i m' = if m = m' then T.A.det else 0 := by
        intro m'
        have := congrFun (congrFun (Matrix.adjugate_mul T.A) m) m'
        rw [Matrix.mul_apply] at this
        rw [this]
        simp [Matrix.one_apply]
      calc _ = ∑ m', ((∑ i, T.A.adjugate m i * T.A i m' : ℤ) : ℝ) * ξ m' ω := by
            refine sum_congr rfl fun m' _ ↦ ?_
            push_cast
            rw [sum_mul]
            exact sum_congr rfl fun i _ ↦ by ring
        _ = _ := by simp [h2]
    have h3 : ξ m ω - y m ω = (∑ i, (T.A.adjugate m i : ℝ) * d i ω) / T.A.det := by
      rw [h1]; simp only [y]; field_simp; ring
    rw [h3, abs_div]
    have h4 : |∑ i, (T.A.adjugate m i : ℝ) * d i ω| ≤ K * J * δ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |(T.A.adjugate m i : ℝ) * d i ω| ≤ ∑ _i : Fin M, (M.factorial : ℝ) * (J * δ) := by
            refine sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul ?_ (hsmall ω hω i) (abs_nonneg _) (by positivity)
            exact_mod_cast abs_adjugate_le hA1 m i
        _ = K * J * δ := by simp [K]; ring
    exact (div_le_self (abs_nonneg _) hdet).trans h4
  -- Multiply over the blocks.
  have hg : ∀ m i, ∀ ω ω' : E → Bool, (∀ f ∉ R m, ω f = ω' f) → g i ω = g i ω' := by
    intro m i ω ω' h
    simp only [g]
    congr 1
    refine sum_congr rfl fun f hf ↦ ?_
    have : f ∉ R m := (mem_filter.mp hf).2 m
    simp [lab, t, h f this]
  have hyc : ∀ m m', ∀ ω ω' : E → Bool, (∀ f ∉ R m, ω f = ω' f) → y m' ω = y m' ω' := by
    intro m m' ω ω' h
    simp only [y]
    congr 2
    exact sum_congr rfl fun i _ ↦ by rw [hg m i ω ω' h]
  classical
  have hβ : 0 ≤ (1 + 2 * (K * J)) / √(k : ℝ) := by positivity
  have main := card_forall_le (Fintype.piFinset 𝒜) (univ : Finset (Fin M)) R
    (fun m ω ↦ |ξ m ω - y m ω| ≤ K * J * δ) hβ ?_ ?_
    ((Fintype.piFinset 𝒜).filter (· ∈ bad F a b c D Q ω₀ U))
    (fun ω hω ↦ ⟨(mem_filter.mp hω).1, fun m _ ↦ hξ ω (mem_filter.mp hω).2 m⟩)
  · rw [card_univ, Fintype.card_fin] at main
    refine main.trans ?_
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hβ ?_ M) (Nat.cast_nonneg _)
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    nlinarith
  · intro u _ m _ hmu ω ω' h
    have h1 : ξ m ω = ξ m ω' := sum_congr rfl fun f hf ↦ by
      simp only [lab, h f (disjoint_left.mp (hdisj m u hmu) hf)]
    rw [h1, hyc u m ω ω' h]
  · intro u _ ω hω
    have h1 := card_block_sum_le (a := a) (b := b) hδ hab hω hk (hfair u) (y u ω)
      (w := K * J) (by positivity)
    refine le_trans (le_of_eq ?_) h1
    refine congrArg _ (congrArg card (filter_congr fun ω' hω' ↦ ?_))
    rw [hyc u u ω' ω (Large.mem_fiber.mp (mem_inter.mp hω').2)]

end LittleGrasshopper.TwinFreeWeighting
