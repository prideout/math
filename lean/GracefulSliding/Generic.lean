/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Forest

/-!
# Almost all labels in `[0, c]` are alone in their trees
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

variable {c N b : ℕ} {D : Finset ℕ} {p : ℕ → ℕ}

/-- No other label in `[0, c]` lies in the tree of `a`. -/
def Alone (c : ℕ) (D : Finset ℕ) (p : ℕ → ℕ) (a : ℕ) : Prop :=
  ∀ w ≤ c, Join (Sp D p) w a → w = a

/-- Different representatives lie in different trees. -/
theorem not_join_reps {R : Finset ℕ} (hc : #D + #R ≤ N + 1)
    (ht : ∀ x ≤ N, δ x ∈ Sp D p ⊔ Lab (R : Set ℕ)) {r r' : ℕ} (hr : r ∈ R) (hr' : r' ∈ R)
    (h : Join (Sp D p) r r') : r = r' := by
  classical
  by_contra hne
  have hi := indep_of_card hc ht
  have he : Sum.inl '' (D : Set ℕ) ∪ Sum.inr '' (R : Set ℕ) =
      insert (Sum.inr r) (Sum.inl '' (D : Set ℕ) ∪ Sum.inr '' (R.erase r : Set ℕ)) := by
    ext y
    rcases y with y | y
    · simp
    · by_cases hy : y = r <;> simp [hy, hr]
  rw [he, linearIndepOn_insert (by simp), span_fam] at hi
  exact hi.2 (mem_of_join (mem_coe.2 (mem_erase.2 ⟨Ne.symm hne, hr'⟩)) h)

theorem card_le_of_short (hD : D ⊆ Icc 2 N) (hb : #{e ∈ D | e < c} ≤ b) :
    #D ≤ N + 1 - c + b := by
  have h : D ⊆ Icc c N ∪ {e ∈ D | e < c} := by
    intro e he
    have := mem_Icc.1 (hD he)
    by_cases hec : e < c
    · exact mem_union_right _ (mem_filter.2 ⟨he, hec⟩)
    · exact mem_union_left _ (mem_Icc.2 ⟨by omega, this.2⟩)
  have := (card_le_card h).trans (card_union_le _ _)
  rw [Nat.card_Icc] at this
  omega

open scoped Classical in
theorem card_not_alone (hcN : c ≤ N) (h : Rooted N (Set.Iic c) D p) (hD : D ⊆ Icc 2 N)
    (hb : #{e ∈ D | e < c} ≤ b) : #{a ∈ Iic c | ¬ Alone c D p a} ≤ 2 * b + 2 := by
  obtain ⟨R, hRc, hc, ht⟩ := h.exists_reps fun w hw ↦ by rw [Set.mem_Iic] at hw; omega
  have hrep : ∀ x ≤ N, ∃ r ∈ R, Join (Sp D p) x r := fun x hx ↦ by
    obtain ⟨w, hw, h'⟩ := exists_join_of_mem (graphic_Sp _ _) (ht x hx)
    exact ⟨w, by simpa using hw, h'⟩
  choose! f hf hf' using hrep
  have hDc := card_le_of_short hD hb
  set W := Iic c \ R with hW
  have hWc : #W ≤ b + 1 := by
    have h1 : R ⊆ Iic c := fun r hr ↦ by simpa using hRc hr
    rw [hW, card_sdiff_of_subset h1, Nat.card_Iic]; omega
  have hcov : ({a ∈ Iic c | ¬ Alone c D p a} : Finset ℕ) ⊆ W ∪ W.image f := by
    intro x hx
    rw [mem_filter, mem_Iic] at hx
    by_cases hxR : x ∈ R
    · obtain ⟨hxc, h1⟩ := hx
      unfold Alone at h1
      push Not at h1
      obtain ⟨w, hw, hwx, hne⟩ := h1
      have hwN : w ≤ N := by omega
      refine mem_union_right _ (mem_image.2 ⟨w, mem_sdiff.2 ⟨by simpa using hw, fun hwR ↦
        hne ?_⟩, ?_⟩)
      · exact not_join_reps hc.le ht hwR hxR hwx
      · exact not_join_reps hc.le ht (hf w hwN) hxR ((hf' w hwN).symm.trans hwx)
    · exact mem_union_left _ (mem_sdiff.2 ⟨by simpa using hx.1, hxR⟩)
  have h1 := card_le_card hcov
  have h2 := card_union_le W (W.image f)
  have h3 := card_image_le (s := W) (f := f)
  omega

/-- A generic label. -/
theorem exists_generic (hcN : c ≤ N) (h : Rooted N (Set.Iic c) D p) (hD : D ⊆ Icc 2 N)
    (hb : #{e ∈ D | e < c} ≤ b) (X B A : Finset ℕ) (hA : A ⊆ Iic c)
    (hc : 2 * b + 2 + #X + #B < #A) :
    ∃ a ∈ A, a ∉ B ∧ Alone c D p a ∧ ∀ x ∈ X, ¬ Join (Sp D p) a x := by
  classical
  by_contra! hcon
  have h1 := card_not_alone hcN h hD hb
  set P : Finset ℕ := {a ∈ Iic c | Alone c D p a ∧ ∃ x ∈ X, Join (Sp D p) a x} with hP
  have h2 : #P ≤ #X := by
    have : ∀ a ∈ P, ∃ x ∈ X, Join (Sp D p) a x := fun a ha ↦ (mem_filter.1 ha).2.2
    choose! f hf hf' using this
    refine card_le_card_of_injOn f hf fun a ha a' ha' he ↦ ?_
    have h3 := mem_filter.1 (mem_coe.1 ha')
    refine h3.2.1 a (by simpa using (mem_filter.1 (mem_coe.1 ha)).1) ?_
    exact (hf' a ha).trans (he ▸ (hf' a' ha').symm)
  have h3 : A ⊆ B ∪ ({a ∈ Iic c | ¬ Alone c D p a} ∪ P) := by
    intro a ha
    by_cases haB : a ∈ B
    · exact mem_union_left _ haB
    refine mem_union_right _ ?_
    by_cases hal : Alone c D p a
    · exact mem_union_right _ (mem_filter.2 ⟨hA ha, hal, hcon a ha haB hal⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hA ha, hal⟩)
  have h4 := card_le_card h3
  have h5 := card_union_le B ({a ∈ Iic c | ¬ Alone c D p a} ∪ P)
  have h6 := card_union_le ({a ∈ Iic c | ¬ Alone c D p a} : Finset ℕ) P
  omega

end LittleGrasshopper.Sliding
