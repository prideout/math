/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# A counting lemma

`A` is a set of lengths and `B` is a set of labels, both between `c` and `n`. If `A` is sparse below
each element of `B`, and `B` is sparse above each element of `A`, then `B` is much smaller than the
complement of `A`.
-/

open Finset

namespace LittleGrasshopper.Sliding

variable {c n q κ : ℕ} {A B : Finset ℕ}

/-- The hypotheses of the counting lemma. -/
structure Sparse (c n q κ : ℕ) (A B : Finset ℕ) : Prop where
  hA : A ⊆ Icc c n
  hB : B ⊆ Icc c n
  below : ∀ v ∈ B, #{f ∈ A | v ≤ f + q ∧ f ≤ v} ≤ 2 * κ
  above : ∀ f ∈ A, #{y ∈ B | f ≤ y ∧ y ≤ f + q} ≤ κ
  start : ∀ v ∈ B, c + q ≤ v + κ

namespace Sparse

/-- Elements of neither `A` nor `B`. -/
def free (c n : ℕ) (A B : Finset ℕ) (v : ℕ) : Finset ℕ :=
  {z ∈ Icc c n | z ∉ A ∧ z ∉ B ∧ z < v}

/-- If `B` has at most `κ` elements in a window below `v ∈ B`, then the window has many free
elements. -/
theorem card_window (h : Sparse c n q κ A B) {v u : ℕ} (hv : v ∈ B) (hu : u ≤ max c (v - q))
    (hB : #{y ∈ B | u ≤ y ∧ y < v} ≤ κ) :
    q ≤ #{z ∈ Icc c n | z ∉ A ∧ z ∉ B ∧ u ≤ z ∧ z < v} + 4 * κ := by
  have h1 : Ico (max c (v - q)) v ⊆ {z ∈ Icc c n | z ∉ A ∧ z ∉ B ∧ u ≤ z ∧ z < v} ∪
      ({f ∈ A | v ≤ f + q ∧ f ≤ v} ∪ {y ∈ B | u ≤ y ∧ y < v}) := by
    intro z hz
    rw [mem_Ico] at hz
    have hvn := mem_Icc.1 (h.hB hv)
    rw [mem_union, mem_union, mem_filter, mem_filter, mem_filter, mem_Icc]
    by_cases hzA : z ∈ A
    · exact .inr (.inl ⟨hzA, by omega, by omega⟩)
    by_cases hzB : z ∈ B
    · exact .inr (.inr ⟨hzB, by omega, by omega⟩)
    · exact .inl ⟨by omega, hzA, hzB, by omega, by omega⟩
  have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
    (add_le_add le_rfl (card_union_le _ _)))
  rw [Nat.card_Ico] at h2
  have h3 := h.below v hv
  have h4 := h.start v hv
  omega

theorem claim (h : Sparse c n q κ A B) (hq : 10 * κ + 2 ≤ q) (v : ℕ) (hv : v ∈ B) :
    2 * #{z ∈ A ∩ B | z + q < v} + (2 * κ + 2) ≤ #(free c n A B v) := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  rcases ({z ∈ A ∩ B | z + q < v} : Finset ℕ).eq_empty_or_nonempty with hemp | hne
  · -- the first element of `B`
    rw [hemp, card_empty]
    have hBne : B.Nonempty := ⟨v, hv⟩
    set v₀ := B.min' hBne with hv₀
    have h0 : v₀ ∈ B := min'_mem _ _
    have h0v : v₀ ≤ v := min'_le _ _ hv
    have h1 := h.card_window (u := 0) h0 (Nat.zero_le _) (by
      rw [card_eq_zero.2]
      · exact Nat.zero_le _
      · rw [filter_eq_empty_iff]
        intro y hy; have := min'_le B y hy; omega)
    have h2 : ({z ∈ Icc c n | z ∉ A ∧ z ∉ B ∧ 0 ≤ z ∧ z < v₀} : Finset ℕ) ⊆
        free c n A B v := by
      intro z hz
      obtain ⟨h3, h4, h5, -, h6⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨h3, h4, h5, by omega⟩
    have h3 := card_le_card h2
    omega
  · set f := ({z ∈ A ∩ B | z + q < v} : Finset ℕ).max' hne with hf
    obtain ⟨hfAB, hfv⟩ := mem_filter.1 (max'_mem _ hne)
    rw [← hf] at hfAB hfv
    rw [mem_inter] at hfAB
    have h1 := ih f (by omega) hfAB.2
    -- the next element of `B`
    have hne' : ({y ∈ B | f + q < y} : Finset ℕ).Nonempty := ⟨v, mem_filter.2 ⟨hv, hfv⟩⟩
    set v₁ := ({y ∈ B | f + q < y} : Finset ℕ).min' hne' with hv₁
    obtain ⟨hv₁B, hv₁f⟩ := mem_filter.1 (min'_mem _ hne')
    rw [← hv₁] at hv₁B hv₁f
    have hv₁v : v₁ ≤ v := min'_le _ _ (mem_filter.2 ⟨hv, hfv⟩)
    have h2 := h.card_window (u := f) hv₁B (by omega) (by
      refine (card_le_card fun y hy ↦ ?_).trans (h.above f hfAB.1)
      obtain ⟨h3, h4, h5⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨h3, h4, ?_⟩
      by_contra h6
      have : v₁ ≤ y := min'_le _ _ (mem_filter.2 ⟨h3, by omega⟩)
      omega)
    -- the elements of `A ∩ B`
    have h3 : ({z ∈ A ∩ B | z + q < v} : Finset ℕ) ⊆
        {z ∈ A ∩ B | z + q < f} ∪ {z ∈ A | f ≤ z + q ∧ z ≤ f} := by
      intro z hz
      have h4 : z ≤ f := le_max' _ _ hz
      obtain ⟨h5, -⟩ := mem_filter.1 hz
      rw [mem_union, mem_filter, mem_filter]
      by_cases h6 : z + q < f
      · exact .inl ⟨h5, h6⟩
      · exact .inr ⟨(mem_inter.1 h5).1, by omega, h4⟩
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    have h5 := h.below f hfAB.2
    have h6 : free c n A B f ∪ {z ∈ Icc c n | z ∉ A ∧ z ∉ B ∧ f ≤ z ∧ z < v₁} ⊆
        free c n A B v := by
      intro z hz
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨a1, a2, a3, a4⟩ := mem_filter.1 hz
        exact mem_filter.2 ⟨a1, a2, a3, by omega⟩
      · obtain ⟨a1, a2, a3, -, a4⟩ := mem_filter.1 hz
        exact mem_filter.2 ⟨a1, a2, a3, by omega⟩
    have h7 := card_le_card h6
    rw [card_union_of_disjoint (by
      rw [Finset.disjoint_left]
      intro z hz hz'
      have a := (mem_filter.1 hz).2.2.2
      have b := (mem_filter.1 hz').2.2.2.1
      omega)] at h7
    omega

/-- **The counting lemma.** -/
theorem card_lt (h : Sparse c n q κ A B) (hq : 10 * κ + 2 ≤ q) (hB : B.Nonempty) :
    #B + 2 ≤ #(Icc c n \ A) := by
  set v := B.max' hB with hv
  have hvB : v ∈ B := max'_mem _ _
  have h1 := h.claim hq v hvB
  have h2 := h.below v hvB
  have h3 : A ∩ B ⊆ {z ∈ A ∩ B | z + q < v} ∪ {f ∈ A | v ≤ f + q ∧ f ≤ v} := by
    intro z hz
    have h4 : z ≤ v := le_max' _ _ (mem_inter.1 hz).2
    rw [mem_union, mem_filter, mem_filter]
    by_cases h5 : z + q < v
    · exact .inl ⟨hz, h5⟩
    · exact .inr ⟨(mem_inter.1 hz).1, by omega, h4⟩
  have h4 := (card_le_card h3).trans (card_union_le _ _)
  have h5 : B \ A ∪ free c n A B v ⊆ Icc c n \ A := by
    intro z hz
    rcases mem_union.1 hz with hz | hz
    · rw [mem_sdiff] at hz ⊢; exact ⟨h.hB hz.1, hz.2⟩
    · obtain ⟨a1, a2, -, -⟩ := mem_filter.1 hz
      exact mem_sdiff.2 ⟨a1, a2⟩
  have h6 := card_le_card h5
  rw [card_union_of_disjoint (by
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact (mem_filter.1 hz').2.2.1 (mem_sdiff.1 hz).1)] at h6
  have h7 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h7
  omega

end Sparse

end LittleGrasshopper.Sliding
