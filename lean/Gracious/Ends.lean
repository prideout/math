/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Basic

/-!
# Labels near the two ends

A greedy labeling of some vertices of a bipartite graph by small distances from the two ends of the
range. The labels are chosen one at a time. In each step, few values are excluded, and an average
over the others shows that few of the given linear forms in the labels get a small value.
-/

open Finset

namespace LittleGrasshopper.Gracious

/-- `f` labels the vertices of `S` by their distances from the two ends of the range (from `0` for
vertices in `A`, and from `N` for the others) so that the labels and the lengths of the edges in `S`
are distinct. -/
structure EndLabeling {V : Type*} (G : SimpleGraph V) (A : Set V) (S : Finset V) (f : V → ℕ) :
    Prop where
  injOn : ∀ u ∈ S, ∀ v ∈ S, (u ∈ A ↔ v ∈ A) → f u = f v → u = v
  sum_injOn : ∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, ∀ y' ∈ S, x ∈ A → x' ∈ A → G.Adj x y → G.Adj x' y' →
    f x + f y = f x' + f y' → x = x' ∧ y = y'

open Classical in
/-- Extend an end labeling to one more vertex `v` with the label `i`. -/
theorem EndLabeling.update {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {S : Finset V} {f : V → ℕ} {v : V} {i : ℕ}
    (hf : EndLabeling G A (S.erase v) f) (h₁ : ∀ u ∈ S.erase v, f u ≠ i)
    (h₂ : ∀ w ∈ S.erase v, G.Adj v w → ∀ x ∈ S.erase v, ∀ y ∈ S.erase v, G.Adj x y →
      i + f w ≠ f x + f y) :
    EndLabeling G A S (Function.update f v i) := by
  have hne : ∀ {x y}, G.Adj x y → x ≠ y := fun h ↦ h.ne
  constructor
  · intro u hu w hw hA h
    by_cases huv : u = v <;> by_cases hwv : w = v
    · rw [huv, hwv]
    · subst huv
      rw [Function.update_self, Function.update_of_ne hwv] at h
      exact absurd h.symm (h₁ w (mem_erase.2 ⟨hwv, hw⟩))
    · subst hwv
      rw [Function.update_self, Function.update_of_ne huv] at h
      exact absurd h (h₁ u (mem_erase.2 ⟨huv, hu⟩))
    · rw [Function.update_of_ne huv, Function.update_of_ne hwv] at h
      exact hf.injOn u (mem_erase.2 ⟨huv, hu⟩) w (mem_erase.2 ⟨hwv, hw⟩) hA h
  · -- two edges with the same sum: compare the positions of `v`
    have key : ∀ w ∈ S, ∀ x ∈ S, ∀ y ∈ S, G.Adj v w → G.Adj x y → x ≠ v → y ≠ v →
        i + f w ≠ f x + f y := fun w hw x hx y hy hvw hxy hxv hyv ↦
      h₂ w (mem_erase.2 ⟨(hne hvw).symm, hw⟩) hvw x (mem_erase.2 ⟨hxv, hx⟩) y
        (mem_erase.2 ⟨hyv, hy⟩) hxy
    have inj : ∀ y ∈ S, ∀ y' ∈ S, y ≠ v → y' ≠ v → (y ∈ A ↔ y' ∈ A) → f y = f y' → y = y' :=
      fun y hy y' hy' hyv hyv' ↦
        hf.injOn y (mem_erase.2 ⟨hyv, hy⟩) y' (mem_erase.2 ⟨hyv', hy'⟩)
    intro x hx y hy x' hx' y' hy' hxA hxA' hxy hxy' h
    have hyA : y ∉ A := (hG _ _ hxy).1 hxA
    have hyA' : y' ∉ A := (hG _ _ hxy').1 hxA'
    have hyy' : y ∈ A ↔ y' ∈ A := iff_of_false hyA hyA'
    have hxx' : x ∈ A ↔ x' ∈ A := iff_of_true hxA hxA'
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := (hne hxy).symm
      have hyv' : y' ≠ x := fun h ↦ hyA' (h ▸ hxA)
      rw [Function.update_self, Function.update_of_ne hyv, Function.update_of_ne hyv'] at h
      by_cases hxv' : x' = x
      · subst hxv'
        rw [Function.update_self] at h
        exact ⟨rfl, inj y hy y' hy' hyv hyv' hyy' (by omega)⟩
      · rw [Function.update_of_ne hxv'] at h
        exact absurd h (key y hy x' hx' y' hy' hxy hxy' hxv' hyv')
    · by_cases hyv : y = v
      · subst hyv
        have hxv' : x' ≠ y := fun h ↦ hyA (h ▸ hxA')
        rw [Function.update_self, Function.update_of_ne hxv, Function.update_of_ne hxv'] at h
        by_cases hyv' : y' = y
        · subst hyv'
          rw [Function.update_self] at h
          exact ⟨inj x hx x' hx' hxv hxv' hxx' (by omega), rfl⟩
        · rw [Function.update_of_ne hyv'] at h
          exact absurd (by omega) (key x hx x' hx' y' hy' hxy.symm hxy' hxv' hyv')
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv] at h
        by_cases hxv' : x' = v
        · subst hxv'
          rw [Function.update_self, Function.update_of_ne (hne hxy').symm] at h
          exact absurd h.symm (key y' hy' x hx y hy hxy' hxy hxv hyv)
        · by_cases hyv' : y' = v
          · subst hyv'
            rw [Function.update_self, Function.update_of_ne hxv'] at h
            exact absurd (by omega) (key x' hx' x hx y hy hxy'.symm hxy hxv hyv)
          · rw [Function.update_of_ne hxv', Function.update_of_ne hyv'] at h
            exact hf.sum_injOn x (mem_erase.2 ⟨hxv, hx⟩) y (mem_erase.2 ⟨hyv, hy⟩) x'
              (mem_erase.2 ⟨hxv', hx'⟩) y' (mem_erase.2 ⟨hyv', hy'⟩) hxA hxA' hxy hxy' h

/-- A linear form `k + d * i` with `d ≠ 0` is close to `0` for few values of `i`. -/
theorem card_close_le (s : Finset ℕ) (k d : ℤ) (hd : d ≠ 0) (ℓ : ℕ) :
    #{i ∈ s | |k + d * (i : ℕ)| < (ℓ : ℤ)} ≤ 2 * ℓ := by
  have h : #{i ∈ s | |k + d * (i : ℕ)| < (ℓ : ℤ)} ≤ #(Ioo (-(ℓ : ℤ)) ℓ) := by
    refine card_le_card_of_injOn (fun i ↦ k + d * (i : ℕ)) (fun i hi ↦ ?_) fun i _ j _ hij ↦ ?_
    · exact mem_coe.2 (mem_Ioo.2 (abs_lt.1 (mem_filter.1 hi).2))
    · simpa [hd] using hij
  rw [Int.card_Ioo] at h
  omega

open Classical in
/-- One step of the greedy labeling: the vertex `v` gets a label in `[lo, hi)` that keeps the labels
and lengths distinct, and for which few of the forms `c j` with `j ∈ I` are close to `0`. -/
theorem EndLabeling.exists_update {V J : Type*} [Fintype V] {G : SimpleGraph V}
    {A : Set V} (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {S : Finset V} {f : V → ℕ} {v : V}
    (hf : EndLabeling G A (S.erase v) f) {lo hi : ℕ} (ℓ : ℕ) (hlo : lo < hi)
    (hS : 2 * (#{w ∈ S | G.Adj v w} * #{p ∈ S ×ˢ S | G.Adj p.1 p.2} + #S) ≤ hi - lo)
    (I : Finset J) (c : J → V → ℤ) (hI : ∀ j ∈ I, c j v ≠ 0) :
    ∃ i, lo ≤ i ∧ i < hi ∧ EndLabeling G A S (Function.update f v i) ∧
      #{j ∈ I | |∑ u, c j u * Function.update f v i u| < ℓ} * (hi - lo) ≤ 4 * ℓ * #I := by
  set E₁ := (S.erase v).image f
  set E₂ := (({w ∈ S | G.Adj v w} : Finset V) ×ˢ
    ({p ∈ S ×ˢ S | G.Adj p.1 p.2} : Finset (V × V))).image fun q ↦ f q.2.1 + f q.2.2 - f q.1
  set R := Ico lo hi \ (E₁ ∪ E₂) with hR
  have hE₁ : #E₁ ≤ #S := card_image_le.trans (card_le_card (erase_subset _ _))
  have hE₂ : #E₂ ≤ #{w ∈ S | G.Adj v w} * #{p ∈ S ×ˢ S | G.Adj p.1 p.2} := by
    rw [← card_product]; exact card_image_le
  have hRc : hi - lo ≤ 2 * #R := by
    have h₁ := le_card_sdiff (E₁ ∪ E₂) (Ico lo hi)
    have h₂ := card_union_le E₁ E₂
    rw [Nat.card_Ico, ← hR] at h₁
    omega
  have hRne : R.Nonempty := card_pos.1 (by omega)
  have hform : ∀ j i, ∑ u, c j u * (Function.update f v i u : ℤ) =
      ∑ u ∈ univ.erase v, c j u * (f u : ℤ) + c j v * (i : ℕ) := by
    intro j i
    rw [← sum_erase_add _ _ (mem_univ v), Function.update_self]
    congr 1
    exact sum_congr rfl fun u hu ↦ by rw [Function.update_of_ne (mem_erase.1 hu).1]
  -- the average over the allowed labels
  have havg : ∑ i ∈ R, #{j ∈ I | |∑ u, c j u * Function.update f v i u| < ℓ} ≤ #I * (2 * ℓ) := by
    simp_rw [card_filter]
    rw [sum_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun j hj ↦ ?_
    rw [← card_filter]
    simp_rw [hform]
    exact card_close_le _ _ _ (hI j hj) ℓ
  obtain ⟨i, hiR, hi'⟩ : ∃ i ∈ R,
      #R * #{j ∈ I | |∑ u, c j u * Function.update f v i u| < ℓ} ≤ #I * (2 * ℓ) := by
    by_contra! h
    have h₁ := sum_lt_sum_of_nonempty hRne h
    rw [sum_const, smul_eq_mul, ← mul_sum] at h₁
    exact absurd (Nat.lt_of_mul_lt_mul_left h₁) (not_lt.2 havg)
  rw [hR, mem_sdiff, mem_Ico, notMem_union] at hiR
  obtain ⟨⟨hi₁, hi₂⟩, hi₃, hi₄⟩ := hiR
  refine ⟨i, hi₁, hi₂, hf.update hG (fun u hu h ↦ hi₃ (mem_image.2 ⟨u, hu, h⟩)) ?_, ?_⟩
  · intro w hw hvw x hx y hy hxy h
    refine hi₄ (mem_image.2 ⟨(w, (x, y)), ?_, by dsimp only; omega⟩)
    simp only [mem_product, mem_filter]
    exact ⟨⟨mem_of_mem_erase hw, hvw⟩, ⟨mem_of_mem_erase hx, mem_of_mem_erase hy⟩, hxy⟩
  · calc _ ≤ #{j ∈ I | |∑ u, c j u * Function.update f v i u| < ℓ} * (2 * #R) :=
          Nat.mul_le_mul_left _ hRc
      _ = 2 * (#R * #{j ∈ I | |∑ u, c j u * Function.update f v i u| < ℓ}) := by ring
      _ ≤ 2 * (#I * (2 * ℓ)) := Nat.mul_le_mul_left _ hi'
      _ = _ := by ring

open Classical in
/-- A labeling of `S₀` extends to a labeling of `T` with new labels in `[lo, hi)`, if every set
between them has a new vertex with few neighbors in the set. Moreover, few of the linear forms `c j`
in the new labels have an absolute value less than `ℓ`. -/
theorem exists_endLabeling {V J : Type} [Fintype V] [Fintype J] (G : SimpleGraph V) (A : Set V)
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (S₀ T : Finset V) (hST : S₀ ⊆ T) (f₀ : V → ℕ)
    (hf₀ : EndLabeling G A S₀ f₀) (lo hi ℓ : ℕ) (hlo : lo < hi)
    (step : ∀ S, S₀ ⊂ S → S ⊆ T → ∃ v ∈ S \ S₀,
      2 * (#{w ∈ S | G.Adj v w} * #{p ∈ S ×ˢ S | G.Adj p.1 p.2} + #S) ≤ hi - lo)
    (c : J → V → ℤ) (_hc : ∀ j v, |c j v| ≤ 1) (hc₀ : ∀ j v, c j v ≠ 0 → v ∈ T \ S₀)
    (hc₁ : ∀ j, ∃ v, c j v ≠ 0) :
    ∃ f : V → ℕ, (∀ v ∈ S₀, f v = f₀ v) ∧ (∀ v ∈ T \ S₀, lo ≤ f v ∧ f v < hi) ∧
      EndLabeling G A T f ∧
      #{j | |∑ v, c j v * f v| < ℓ} * (hi - lo) ≤ 4 * ℓ * Fintype.card J := by
  -- the claim for a set `S` between `S₀` and `T`, and the forms in the labels of `S`
  have claim : ∀ S : Finset V, S₀ ⊆ S → S ⊆ T → ∃ f : V → ℕ, (∀ v ∈ S₀, f v = f₀ v) ∧
      (∀ v ∈ S \ S₀, lo ≤ f v ∧ f v < hi) ∧ EndLabeling G A S f ∧
      #{j | (∀ v, c j v ≠ 0 → v ∈ S) ∧ |∑ v, c j v * f v| < ℓ} * (hi - lo) ≤
        4 * ℓ * #{j | ∀ v, c j v ≠ 0 → v ∈ S} := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
    intro hS₀ hT
    rcases hS₀.eq_or_ssubset with rfl | hss
    · refine ⟨f₀, fun _ _ ↦ rfl, by simp, hf₀, ?_⟩
      rw [filter_false_of_mem, card_empty, zero_mul]
      · exact Nat.zero_le _
      · rintro j - ⟨h, -⟩
        obtain ⟨v, hv⟩ := hc₁ j
        exact (mem_sdiff.1 (hc₀ j v hv)).2 (h v hv)
    obtain ⟨v, hv, hvS⟩ := step S hss hT
    rw [mem_sdiff] at hv
    obtain ⟨f, hf₁, hf₂, hf₃, hf₄⟩ := ih (S.erase v) (erase_ssubset hv.1)
      (subset_erase.2 ⟨hS₀, hv.2⟩) ((erase_subset _ _).trans hT)
    obtain ⟨i, hi₁, hi₂, hi₃, hi₄⟩ := hf₃.exists_update hG ℓ hlo hvS
      {j | (∀ u, c j u ≠ 0 → u ∈ S) ∧ c j v ≠ 0} c (by simp)
    refine ⟨Function.update f v i, fun u hu ↦ ?_, fun u hu ↦ ?_, hi₃, ?_⟩
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hu hv.2), hf₁ u hu]
    · rw [mem_sdiff] at hu
      by_cases huv : u = v
      · subst huv; rw [Function.update_self]; exact ⟨hi₁, hi₂⟩
      · rw [Function.update_of_ne huv]
        exact hf₂ u (mem_sdiff.2 ⟨mem_erase.2 ⟨huv, hu.1⟩, hu.2⟩)
    · -- split the forms by whether they contain the label of `v`
      have hiff : ∀ j, (∀ u, c j u ≠ 0 → u ∈ S.erase v) ↔
          (∀ u, c j u ≠ 0 → u ∈ S) ∧ ¬ c j v ≠ 0 := by
        refine fun j ↦ ⟨fun h ↦ ⟨fun u hu ↦ mem_of_mem_erase (h u hu),
          fun hj ↦ (mem_erase.1 (h v hj)).1 rfl⟩, fun h u hu ↦ mem_erase.2 ⟨?_, h.1 u hu⟩⟩
        rintro rfl
        exact h.2 hu
      have hcount : #{j | ∀ u, c j u ≠ 0 → u ∈ S} =
          #{j | (∀ u, c j u ≠ 0 → u ∈ S) ∧ c j v ≠ 0} +
            #{j | ∀ u, c j u ≠ 0 → u ∈ S.erase v} := by
        rw [← card_filter_add_card_filter_not (fun j ↦ c j v ≠ 0), filter_filter, filter_filter]
        simp_rw [hiff]
      have hclose : #{j | (∀ u, c j u ≠ 0 → u ∈ S) ∧
            |∑ u, c j u * Function.update f v i u| < ℓ} =
          #{j ∈ ({j | (∀ u, c j u ≠ 0 → u ∈ S) ∧ c j v ≠ 0} : Finset J) |
            |∑ u, c j u * Function.update f v i u| < ℓ} +
          #{j | (∀ u, c j u ≠ 0 → u ∈ S.erase v) ∧ |∑ u, c j u * f u| < ℓ} := by
        rw [← card_filter_add_card_filter_not (fun j ↦ c j v ≠ 0), filter_filter, filter_filter,
          filter_filter]
        congr 2
        · ext j; simp only [mem_filter, mem_univ, true_and]; tauto
        · ext j
          simp only [mem_filter, mem_univ, true_and, hiff]
          have : ¬ c j v ≠ 0 → ∑ u, c j u * (Function.update f v i u : ℤ) =
              ∑ u, c j u * (f u : ℤ) := by
            intro hj
            refine sum_congr rfl fun u _ ↦ ?_
            by_cases huv : u = v
            · subst huv; rw [not_not.1 hj, zero_mul, zero_mul]
            · rw [Function.update_of_ne huv]
          constructor
          · rintro ⟨⟨h₁, h₂⟩, h₃⟩; exact ⟨⟨h₁, h₃⟩, this h₃ ▸ h₂⟩
          · rintro ⟨⟨h₁, h₃⟩, h₂⟩; exact ⟨⟨h₁, (this h₃).symm ▸ h₂⟩, h₃⟩
      rw [hclose, hcount, add_mul, mul_add]
      exact add_le_add hi₄ hf₄
  obtain ⟨f, hf₁, hf₂, hf₃, hf₄⟩ := claim T hST subset_rfl
  refine ⟨f, hf₁, hf₂, hf₃, ?_⟩
  have hall : ∀ j, (∀ v, c j v ≠ 0 → v ∈ T) ↔ True :=
    fun j ↦ iff_true_intro fun v hv ↦ (mem_sdiff.1 (hc₀ j v hv)).1
  simpa only [hall, true_and, filter_true, card_univ] using hf₄

end LittleGrasshopper.Gracious
