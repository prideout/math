/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Unique
import GracefulSliding.Generic

/-!
# Completions exist

A forest with few short edges, in which every tree has a label in `[0, c]`, extends to a tree in
which almost all short lengths are spokes.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

variable {c N : ℕ} {D : Finset ℕ} {p : ℕ → ℕ}

/-- Insert the missing lengths, one at a time. -/
theorem exists_insert (n : ℕ) : ∀ R, ∃ M, ∀ c ≥ M, ∀ N ≥ 2 * c, 1 ≤ N →
    ∀ (D D' E : Finset ℕ) (p H : ℕ → ℕ), #E ≤ R → Base c N D E p → D ⊆ D' → D' ⊆ Icc 2 N →
      Forest N D' H → (∀ e ∈ D, H e = p e) → Spokes c D' E H → #(Icc 2 N \ D') ≤ n →
      ∃ E' T, E ⊆ E' ∧ #E' ≤ R + 3 * n ∧ Compl c N D E' p T := by
  induction n with
  | zero =>
    refine fun R ↦ ⟨0, fun c _ N _ hN D D' E p H hE hB hDD hD' hf ha hs hn ↦ ?_⟩
    have : D' = Icc 2 N := by
      refine Subset.antisymm hD' ?_
      rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]; omega
    subst this
    obtain ⟨T, t, h⟩ := hf.exists_unit hN
    exact ⟨E, T, Subset.rfl, by omega, t, fun e he ↦ (h e (hB.sub he)).trans (ha e he),
      fun j h2 hc hj ↦ ⟨(hs j h2 hc hj).1, (h j (hs j h2 hc hj).1).trans (hs j h2 hc hj).2⟩⟩
  | succ n ih =>
    intro R
    obtain ⟨M₁, h₁⟩ := ih (R + 3)
    obtain ⟨M₂, h₂⟩ := exists_isolate R
    refine ⟨max M₁ M₂, fun c hc N hcN hN D D' E p H hE hB hDD hD' hf ha hs hn ↦ ?_⟩
    rcases (Icc 2 N \ D').eq_empty_or_nonempty with hemp | ⟨d, hd⟩
    · obtain ⟨E', T, a1, a2, a3⟩ := h₁ c (by omega) N hcN hN D D' E p H (by omega) hB hDD hD' hf ha
        hs (by rw [hemp]; simp)
      exact ⟨E', T, a1, by omega, a3⟩
    rw [mem_sdiff, mem_Icc] at hd
    have hdD : d ∉ D := fun h ↦ hd.2 (hDD h)
    have hdc : d < c := by
      by_contra hdc
      exact hdD (hB.long (by rw [mem_Icc]; omega))
    have hdE : d ∈ E := by
      by_contra hdE
      exact hd.2 (hs d hd.1.1 hdc hdE).1
    have hD'c : #D' < N := by
      have h := card_le_card hD'
      rw [Nat.card_Icc] at h; omega
    have hle : Sp D p ≤ Sp D' H := by
      rw [Sp_congr fun e he ↦ (ha e he).symm]; exact Sp_mono (by exact_mod_cast hDD)
    obtain ⟨x₀, -, hx₀, hx₀'⟩ := exists_not_join (D := D') (p := H) (N := N) hD'c
    obtain ⟨z, hz, hxz⟩ := hB.root x₀ hx₀
    have hz0 : ¬ Join (Sp D' H) z 0 := fun h0 ↦ hx₀' ((hxz.mono hle).trans h0)
    obtain ⟨i, j, q, s, x, hm, hxN, hx⟩ := h₂ c (by omega) N hcN D' E H z d hE hf hs hz hz0 hd.1.1
      hdc
    have := hm.j2; have := hm.jc; have := hm.jic; have := hm.i2; have := hm.sc
    have hf₁ := (hm.first hs hf hcN hz hz0).1
    have hiD : i ∈ D' := (hs i hm.i2 (by omega) hm.iE).1
    have hf₂ := hf₁.move hiD (by omega) (hm.second hs hf hcN hz hz0)
    have hf₃ := Rooted.insert hf₂ hd.2 (by omega) hxN hx
    set H₃ := Function.update (Function.update (Function.update H j q) i j) d x with hH₃
    have hne : ∀ e, e ≠ d → e ≠ i → e ≠ j → H₃ e = H e := by
      intro e h1 h2 h3
      rw [hH₃, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    set E₃ := insert d (insert i (insert j E)) with hE₃
    have hEE : E ⊆ E₃ :=
      (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))
    have hE₃c : #E₃ ≤ R + 3 := by
      have h1 : #E₃ ≤ #(insert i (insert j E)) + 1 := card_insert_le _ _
      have h2 := card_insert_le i (insert j E)
      have h3 := card_insert_le j E
      omega
    have ha₃ : ∀ e ∈ D, H₃ e = p e := by
      intro e he
      rw [hne e (by rintro rfl; exact hdD he)
        (by rintro rfl; exact hm.iE (hB.short _ he (by omega)))
        (by rintro rfl; exact hm.jE (hB.short _ he (by omega)))]
      exact ha e he
    have hs₃ : Spokes c (insert d D') E₃ H₃ := by
      intro k h2 hkc hk
      rw [hE₃, mem_insert, mem_insert, mem_insert, not_or, not_or, not_or] at hk
      obtain ⟨h1, h3⟩ := hs k h2 hkc hk.2.2.2
      exact ⟨mem_insert_of_mem h1, by rw [hne k hk.1 hk.2.1 hk.2.2.1]; exact h3⟩
    have hn₃ : #(Icc 2 N \ insert d D') ≤ n := by
      have h1 : Icc 2 N \ insert d D' ⊆ (Icc 2 N \ D').erase d := by
        intro e he
        rw [mem_sdiff, mem_insert, not_or] at he
        exact mem_erase.2 ⟨he.2.1, mem_sdiff.2 ⟨he.1, he.2.2⟩⟩
      have h2 := card_le_card h1
      rw [card_erase_of_mem (by rw [mem_sdiff, mem_Icc]; exact hd)] at h2
      omega
    obtain ⟨E', T, a1, a2, a3⟩ := h₁ c (by omega) N hcN hN D (insert d D') E₃ p H₃ hE₃c
      (hB.mono hEE) (hDD.trans (subset_insert _ _))
      (insert_subset (by rw [mem_Icc]; exact hd.1) hD') hf₃ ha₃ hs₃ hn₃
    exact ⟨E', T, hEE.trans a1, by omega, a3⟩

/-- Add the spokes to all labels that are alone in their trees. -/
theorem exists_start {b : ℕ} (hcN : 2 * c ≤ N) (h : Rooted N (Set.Iic c) D p) (hl : Icc c N ⊆ D)
    (hD : D ⊆ Icc 2 N) (hb : #{e ∈ D | e < c} ≤ b) :
    ∃ D' E H, #E ≤ 3 * b + 2 ∧ Base c N D E p ∧ D ⊆ D' ∧ D' ⊆ Icc 2 N ∧ Forest N D' H ∧
      (∀ e ∈ D, H e = p e) ∧ Spokes c D' E H ∧ Icc 2 N \ D' ⊆ E := by
  classical
  obtain ⟨R, hRc, hc, ht⟩ := h.exists_reps fun w hw ↦ by rw [Set.mem_Iic] at hw; omega
  set U : Finset ℕ := {i ∈ R | 2 ≤ i ∧ i < c ∧ i ∉ D ∧ ∀ w ≤ c, Join (Sp D p) w i → w = i} with hU
  have hUR : U ⊆ R := filter_subset _ _
  have hUD : Disjoint D U := Finset.disjoint_right.2 fun i hi ↦ (mem_filter.1 hi).2.2.2.1
  have hrep : ∀ x ≤ N, ∃ r ∈ R, Join (Sp D p) x r := fun x hx ↦ by
    obtain ⟨w, hw, h'⟩ := exists_join_of_mem (graphic_Sp _ _) (ht x hx)
    exact ⟨w, by simpa using hw, h'⟩
  set H := ov U 0 p with hH
  have hHD : ∀ e ∈ D, H e = p e := fun e he ↦ ov_notMem (Finset.disjoint_left.1 hUD he)
  have hHU : ∀ e ∈ U, H e = 0 := fun e he ↦ by rw [hH, ov_mem he]; rfl
  have hle : Sp D p ≤ Sp (D ∪ U : Finset ℕ) H := by
    rw [Sp_congr fun e he ↦ (hHD e he).symm]; exact Sp_mono (by simp)
  have hrt : Rooted N (Set.Iic c) (D ∪ U) H := by
    refine rooted_of_card (R := R \ U) (fun d hd ↦ ?_) ?_ ?_ fun x hx ↦ ?_
    · rcases mem_union.1 hd with hd | hd
      · rw [hHD d hd]; exact h.bound d hd
      · rw [hHU d hd]; have := (mem_filter.1 hd).2; omega
    · exact fun x hx ↦ hRc (mem_sdiff.1 (mem_coe.1 hx)).1
    · rw [card_union_of_disjoint hUD, card_sdiff_of_subset hUR]
      have := card_le_card hUR; omega
    · have h0 : δ 0 ∈ Sp (D ∪ U : Finset ℕ) H ⊔ Lab (R \ U : Finset ℕ) := by
        obtain ⟨r, hr, h0r⟩ := hrep 0 (Nat.zero_le _)
        refine mem_of_join (w := r) ?_ (h0r.mono hle)
        rw [mem_coe, mem_sdiff]
        refine ⟨hr, fun hrU ↦ ?_⟩
        have h1 := (mem_filter.1 hrU).2
        have := h1.2.2.2 0 (Nat.zero_le _) h0r
        omega
      refine sup_le (hle.trans le_sup_left) (Lab_le fun r hr ↦ ?_) (ht x hx)
      by_cases hrU : r ∈ U
      · have h1 : Join (Sp (D ∪ U : Finset ℕ) H) r 0 :=
          join_spoke (by simp [hrU]) (hHU r hrU)
        rw [← sub_add_cancel (δ r) (δ 0)]
        exact add_mem (mem_sup_left h1) h0
      · exact mem_sup_right (δ_mem_Lab (by simpa using ⟨hr, hrU⟩))
  refine ⟨D ∪ U, Ico 2 c \ U, H, ?_, ⟨hl, hD, fun e he hec ↦ ?_, fun x hx ↦ ?_⟩, subset_union_left,
    union_subset hD fun i hi ↦ ?_, hrt.forest, hHD, fun j h2 hjc hj ↦ ?_, fun e he ↦ ?_⟩
  · -- count the exceptions
    have hDc : #D ≤ #(Icc c N) + b := by
      have : D ⊆ Icc c N ∪ {e ∈ D | e < c} := by
        intro e he
        have := mem_Icc.1 (hD he)
        by_cases hec : e < c
        · exact mem_union_right _ (mem_filter.2 ⟨he, hec⟩)
        · exact mem_union_left _ (mem_Icc.2 ⟨by omega, this.2⟩)
      exact (card_le_card this).trans ((card_union_le _ _).trans (by omega))
    rw [Nat.card_Icc] at hDc
    set W := Iic c \ R with hW
    have hWc : #W ≤ b + 1 := by
      have h1 : R ⊆ Iic c := fun r hr ↦ by simpa using hRc hr
      rw [hW, card_sdiff_of_subset h1, Nat.card_Iic]; omega
    choose! f hf hf' using hrep
    have hcov : Ico 2 c \ U ⊆ {e ∈ D | e < c} ∪ (W ∪ W.image f) := by
      intro x hx
      rw [mem_sdiff, mem_Ico] at hx
      by_cases hxD : x ∈ D
      · exact mem_union_left _ (mem_filter.2 ⟨hxD, hx.1.2⟩)
      refine mem_union_right _ ?_
      by_cases hxR : x ∈ R
      · refine mem_union_right _ ?_
        have h1 : ∃ w ≤ c, Join (Sp D p) w x ∧ w ≠ x := by
          by_contra! hcon
          exact hx.2 (mem_filter.2 ⟨hxR, hx.1.1, hx.1.2, hxD, hcon⟩)
        obtain ⟨w, hw, hwx, hne⟩ := h1
        have hwN : w ≤ N := by omega
        refine mem_image.2 ⟨w, mem_sdiff.2 ⟨by simpa using hw, fun hwR ↦ hne ?_⟩, ?_⟩
        · exact not_join_reps hc.le ht hwR hxR hwx
        · exact not_join_reps hc.le ht (hf w hwN) hxR ((hf' w hwN).symm.trans hwx)
      · exact mem_union_left _ (mem_sdiff.2 ⟨by simp; omega, hxR⟩)
    have h1 := card_le_card hcov
    have h2 := card_union_le {e ∈ D | e < c} (W ∪ W.image f)
    have h3 := card_union_le W (W.image f)
    have h4 := card_image_le (s := W) (f := f)
    omega
  · rw [mem_sdiff, mem_Ico]
    exact ⟨⟨(mem_Icc.1 (hD he)).1, hec⟩, Finset.disjoint_left.1 hUD he⟩
  · obtain ⟨w, hw, h'⟩ := h.exists_root hx
    exact ⟨w, hw, h'⟩
  · have := (mem_filter.1 hi).2
    rw [mem_Icc]; omega
  · have hjU : j ∈ U := by
      by_contra hjU
      exact hj (mem_sdiff.2 ⟨mem_Ico.2 ⟨h2, hjc⟩, hjU⟩)
    exact ⟨mem_union_right _ hjU, hHU j hjU⟩
  · rw [mem_sdiff, mem_union, not_or, mem_Icc] at he
    refine mem_sdiff.2 ⟨mem_Ico.2 ⟨he.1.1, ?_⟩, he.2.2⟩
    by_contra hec
    exact he.2.1 (hl (by rw [mem_Icc]; omega))

/-- **Existence of completions.** -/
theorem exists_compl (b : ℕ) : ∃ M, ∀ c ≥ M, ∀ N ≥ 2 * c, ∀ (D : Finset ℕ) (p : ℕ → ℕ),
    Rooted N (Set.Iic c) D p → Icc c N ⊆ D → D ⊆ Icc 2 N → #{e ∈ D | e < c} ≤ b →
      ∃ E T, #E ≤ 12 * b + 8 ∧ Base c N D E p ∧ Compl c N D E p T := by
  obtain ⟨M, hM⟩ := exists_insert (3 * b + 2) (3 * b + 2)
  refine ⟨M + 1, fun c hc N hN D p h hl hD hb ↦ ?_⟩
  obtain ⟨D', E, H, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_start hN h hl hD hb
  obtain ⟨E', T, a1, a2, a3⟩ := hM c (by omega) N hN (by omega) D D' E p H h1 h2 h3 h4 h5 h6 h7
    ((card_le_card h8).trans h1)
  exact ⟨E', T, by omega, h2.mono a1, a3⟩

end LittleGrasshopper.Sliding
