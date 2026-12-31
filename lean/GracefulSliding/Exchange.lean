/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Lift

/-!
# Exchanging one edge of a tree that is almost a star
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

/-- Attach two consecutive labels to two different targets, in either order. -/
theorem exists_two_attached' (R : ℕ) : ∃ M, ∀ C ≥ M, ∀ X : Finset ℕ, #X ≤ R → ∀ z₁ z₂,
    z₁ ≠ z₂ → z₁ ≤ C → z₂ ≤ C → ∃ p G₁ q₁ G₂ q₂, Disjoint G₁ G₂ ∧
      (∀ g ∈ G₁ ∪ G₂, g ∉ X ∧ 1 ≤ g ∧ g < C) ∧
      ReflTransGen (PStep C G₁ z₁) 0 q₁ ∧ ReflTransGen (PStep C G₂ z₂) 0 q₂ ∧ p + 1 ≤ C ∧
      ((Join (Sp G₁ q₁) p z₁ ∧ Join (Sp G₂ q₂) (p + 1) z₂) ∨
        (Join (Sp G₁ q₁) (p + 1) z₁ ∧ Join (Sp G₂ q₂) p z₂)) := by
  obtain ⟨M, hM⟩ := exists_two_attached R
  refine ⟨M, fun C hC X hX z₁ z₂ hne h1 h2 ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · by_cases h' : z₁ + 1 = z₂
    · subst h'
      exact ⟨z₁, ∅, 0, ∅, 0, by simp, by simp, .refl, .refl, h2, .inl ⟨.refl _, .refl _⟩⟩
    · obtain ⟨p, G₁, q₁, G₂, q₂, a1, a2, a3, a4, a5, a6, a7⟩ :=
        hM C hC X hX z₁ z₂ (by omega) h2
      exact ⟨p, G₁, q₁, G₂, q₂, a1, a2, a3, a5, a7, .inl ⟨a4, a6⟩⟩
  · by_cases h' : z₂ + 1 = z₁
    · subst h'
      exact ⟨z₂, ∅, 0, ∅, 0, by simp, by simp, .refl, .refl, h1, .inr ⟨.refl _, .refl _⟩⟩
    · obtain ⟨p, G₁, q₁, G₂, q₂, a1, a2, a3, a4, a5, a6, a7⟩ :=
        hM C hC X hX z₂ z₁ (by omega) h1
      exact ⟨p, G₂, q₂, G₁, q₁, a1.symm, by rwa [union_comm], a5, a3, a7, .inr ⟨a6, a4⟩⟩

variable {N C d : ℕ} {T T' : ℕ → ℕ}

/-- The case where a common unit edge exists. -/
theorem linked_of_parallel (hd2 : 2 ≤ d) (hdN : d ≤ N) (hT : Tree N T) (hT' : Tree N T')
    (hTT : ∀ e ∈ Icc 2 N, e ≠ d → T e = T' e)
    (hp : Join (Sp ((Icc 2 N).erase d : Finset ℕ) T ⊔ span ℚ {δ (T d + d) - δ (T d)})
      (T' d + d) (T' d)) : Linked N T T' := by
  set K := Sp ((Icc 2 N).erase d : Finset ℕ) T with hK
  have hKT' : K = Sp ((Icc 2 N).erase d : Finset ℕ) T' :=
    Sp_congr fun e he ↦ hTT e (by simp at he ⊢; omega) (by simp at he; omega)
  have hsub : (((Icc 2 N).erase d : Finset ℕ) : Set ℕ) ⊆ ((Icc 1 N).erase d : Finset ℕ) := by
    intro x hx; simp at hx ⊢; omega
  have hn : ¬ Join K (T' d + d) (T' d) := fun h ↦
    hT'.not_mem_erase (d := d) (by simp; omega) (h.mono (hKT' ▸ Sp_mono hsub))
  have hrev : Join (K ⊔ span ℚ {δ (T' d + d) - δ (T' d)}) (T d + d) (T d) := by
    have h' : Join (K ⊔ span ℚ {δ (T' d + d) - δ (T' d)}) (T' d + d) (T' d) :=
      mem_sup_right (mem_span_singleton_self _)
    rcases join_sup_pair (graphic_Sp _ _) hp with h | h | h
    · exact absurd h hn
    · exact (h.1.symm.mono le_sup_left).trans (h'.trans (h.2.symm.mono le_sup_left))
    · exact (h.2.mono le_sup_left).trans (h'.symm.trans (h.1.mono le_sup_left))
  set M := Function.update T' 1 (T 1) with hM
  have hMne : ∀ e, e ≠ 1 → M e = T' e := fun e he ↦ Function.update_of_ne he _ _
  have hM1 : M 1 = T 1 := Function.update_self _ _ _
  have hKM : K ≤ Sp (Icc 1 N : Finset ℕ) M := by
    rw [hKT', Sp_congr (p' := M) fun e he ↦ (hMne e (by simp at he; omega)).symm]
    exact Sp_mono (hsub.trans (by simp))
  have hMd : Join (Sp (Icc 1 N : Finset ℕ) M) (T' d + d) (T' d) := by
    rw [← hMne d (by omega)]; exact vec_mem_Sp (by simp; omega)
  have t : Tree N M := by
    refine tree_of_le hT (fun e h1 he ↦ ?_) (Sp_Icc_le (d := d) hKM ?_ ?_)
    · by_cases he1 : e = 1
      · subst he1; rw [hM1]; exact hT.bound' le_rfl he
      · rw [hMne e he1]; exact hT'.bound' h1 he
    · refine hrev.mono (sup_le hKM ?_)
      rw [span_le, Set.singleton_subset_iff]; exact hMd
    · rw [← hM1]; exact vec_mem_Sp (by simp; omega)
  refine (ReflTransGen.single (r := SStep N) ⟨hT, t, d, fun e he hed ↦ ?_⟩).tail
    ⟨t, hT', 1, fun e _ he ↦ hMne e he⟩
  by_cases he1 : e = 1
  · subst he1; exact hM1.symm
  · rw [hMne e he1]; exact hTT e (by rw [mem_Icc] at he ⊢; omega) hed

theorem Sp_ov₂ {G₁ G₂ D : Finset ℕ} {q₁ q₂ : ℕ → ℕ} (hd : Disjoint G₁ G₂)
    (h : G₁ ∪ G₂ ⊆ D) : Sp (D \ (G₁ ∪ G₂) : Finset ℕ) T ≤ Sp D (ov G₂ q₂ (ov G₁ q₁ T)) ∧
      Sp G₁ q₁ ≤ Sp D (ov G₂ q₂ (ov G₁ q₁ T)) ∧ Sp G₂ q₂ ≤ Sp D (ov G₂ q₂ (ov G₁ q₁ T)) := by
  refine ⟨?_, ?_, Sp_ov_le' (subset_union_right.trans h)⟩
  · rw [Sp_congr (p' := ov G₂ q₂ (ov G₁ q₁ T)) fun g hg ↦ ?_]
    · exact Sp_mono (by simp)
    · have h' := (mem_sdiff.1 (mem_coe.1 hg)).2
      rw [mem_union, not_or] at h'
      rw [ov_notMem h'.2, ov_notMem h'.1]
  · rw [Sp_congr (p' := ov G₂ q₂ (ov G₁ q₁ T)) fun g hg ↦ ?_]
    · exact Sp_mono (by exact_mod_cast subset_union_left.trans h)
    · rw [ov_notMem (Finset.disjoint_left.1 hd hg), ov_mem (mem_coe.1 hg)]

/-- A label for a tree, equal to 0 if possible. -/
theorem exists_target {K : Submodule ℚ V} {x : ℕ} (h : ∃ w ≤ C, Join K x w) :
    ∃ w ≤ C, Join K w x ∧ (Join K x 0 → w = 0) := by
  by_cases h0 : Join K x 0
  · exact ⟨0, by omega, h0.symm, fun _ ↦ rfl⟩
  · obtain ⟨w, hw, h⟩ := h
    exact ⟨w, hw, h.symm, fun h ↦ absurd h h0⟩

/-- **Exchange theorem.** -/
theorem exists_swap (R : ℕ) : ∃ M, ∀ C ≥ M, ∀ N ≥ C, ∀ T T' : ℕ → ℕ, ∀ d, Tree N T → Tree N T' →
    2 ≤ d → d ≤ N → (∀ e ∈ Icc 2 N, e ≠ d → T e = T' e) → #{j ∈ Ico 2 C | T j ≠ 0} ≤ R →
    (∀ x ≤ N, ∃ w ≤ C, Join (Sp ((Icc 2 N).erase d : Finset ℕ) T) x w) → Linked N T T' := by
  classical
  obtain ⟨M, hM⟩ := exists_two_attached' (R + 12)
  refine ⟨M, fun C hC N hN T T' d hT hT' hd2 hdN hTT hR hW ↦ ?_⟩
  set D := (Icc 2 N).erase d with hD
  set K := Sp D T with hK
  have hKT' : K = Sp D T' :=
    Sp_congr fun e he ↦ hTT e (by simp [hD] at he ⊢; omega) (by simp [hD] at he; omega)
  by_cases hp : Join (K ⊔ span ℚ {δ (T d + d) - δ (T d)}) (T' d + d) (T' d)
  · exact linked_of_parallel hd2 hdN hT hT' hTT hp
  have hDsub : (D : Set ℕ) ⊆ (Icc 1 N : Finset ℕ) := by intro x hx; simp [hD] at hx ⊢; omega
  have hDsub' : (D : Set ℕ) ⊆ ((Icc 1 N).erase d : Finset ℕ) := by
    intro x hx; simp [hD] at hx ⊢; omega
  have hn : ¬ Join K (T d + d) (T d) := fun h ↦
    hT.not_mem_erase (d := d) (by simp; omega) (h.mono (Sp_mono hDsub'))
  have hKg : Graphic K := graphic_Sp _ _
  -- the two edges together with `K` connect everything
  have hall : ∀ x ≤ N, Join (K ⊔ span ℚ {δ (T d + d) - δ (T d)} ⊔
      span ℚ {δ (T' d + d) - δ (T' d)}) x 0 := by
    have hle : Sp (Icc 1 N : Finset ℕ) T ≤
        K ⊔ span ℚ {δ (T d + d) - δ (T d)} ⊔ span ℚ {δ (T 1 + 1) - δ (T 1)} :=
      Sp_Icc_le (d := d) (le_sup_left.trans le_sup_left)
        (mem_sup_left (mem_sup_right (mem_span_singleton_self _)))
        (mem_sup_right (mem_span_singleton_self _))
    set K₂ := K ⊔ span ℚ {δ (T d + d) - δ (T d)} with hK₂
    have h1 : Join (K₂ ⊔ span ℚ {δ (T 1 + 1) - δ (T 1)}) (T' d + d) (T' d) := by
      have hb := hT'.bound' (d := d) (by omega) hdN
      exact ((hT.join hb).trans (hT.join (x := T' d) (by omega)).symm).mono hle
    have h' : Join (K₂ ⊔ span ℚ {δ (T' d + d) - δ (T' d)}) (T' d + d) (T' d) :=
      mem_sup_right (mem_span_singleton_self _)
    have h2 : Join (K₂ ⊔ span ℚ {δ (T' d + d) - δ (T' d)}) (T 1 + 1) (T 1) := by
      rcases join_sup_pair (hKg.sup (graphic_pair _ _)) h1 with h | h | h
      · exact absurd h hp
      · exact (h.1.symm.mono le_sup_left).trans (h'.trans (h.2.symm.mono le_sup_left))
      · exact (h.2.mono le_sup_left).trans (h'.symm.trans (h.1.mono le_sup_left))
    intro x hx
    refine ((hT.join hx).mono hle).mono (sup_le le_sup_left ?_)
    rw [span_le, Set.singleton_subset_iff]; exact h2
  have hbT := hT.bound' (d := d) (by omega) hdN
  have hbT' := hT'.bound' (d := d) (by omega) hdN
  obtain ⟨a, h, h', c, hah, hhc, hhh, hac, ha, hc⟩ := exists_hub hKg
    ((hall _ hbT).trans (hall _ hbT').symm) hn hp
  have haN : a ≤ N := by rcases ha with rfl | rfl <;> omega
  have hcN : c ≤ N := by rcases hc with rfl | rfl <;> omega
  have hle : ∀ {L : Submodule ℚ V} {x y : ℕ}, Join L x y → span ℚ {δ x - δ y} ≤ L := by
    intro L x y h; rw [span_le, Set.singleton_subset_iff]; exact h
  have hall' : ∀ x ≤ N, Join (K ⊔ span ℚ {δ a - δ h} ⊔ span ℚ {δ h' - δ c}) x 0 := by
    intro x hx
    refine (hall x hx).mono (sup_le (sup_le (le_sup_left.trans le_sup_left) (hle ?_)) (hle ?_))
    · exact (hah _).1 (mem_sup_left (mem_sup_right (mem_span_singleton_self _)))
    · exact (hhc _).1 (mem_sup_right (mem_span_singleton_self _))
  obtain ⟨za, hzaC, hza, hza0⟩ := exists_target (hW a haN)
  obtain ⟨zc, hzcC, hzc, hzc0⟩ := exists_target (hW c hcN)
  have hzz : za ≠ zc := by rintro rfl; exact hac (hza.symm.trans hzc)
  choose i hi using exists_protect D T
  choose j hj using exists_protect (Icc 1 N) T
  choose j' hj' using exists_protect (Icc 1 N) T'
  set X : Finset ℕ := {j ∈ Ico 2 C | T j ≠ 0} ∪
    {1, d, i za, i zc, i a, i h, i c, i h', j za, j zc, j' za, j' zc} with hX
  have hXc : #X ≤ R + 12 := (card_union_le _ _).trans (add_le_add hR (by
    repeat refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp))
  obtain ⟨p, G₁, q₁, G₂, q₂, hdis, hG, hq₁, hq₂, hpC, hatt⟩ :=
    hM C hC X hXc za zc hzz hzaC hzcC
  set G := G₁ ∪ G₂ with hGdef
  have hGX : ∀ x ∈ ({1, d, i za, i zc, i a, i h, i c, i h', j za, j zc, j' za, j' zc} : Finset ℕ),
      x ∉ G := fun x hx hxG ↦ (hG x hxG).1 (mem_union_right _ hx)
  have hG1 : 1 ∉ G := hGX _ (by simp)
  have hGd : d ∉ G := hGX _ (by simp)
  have hGC : ∀ g ∈ G, 1 ≤ g ∧ g < C := fun g hg ↦ (hG g hg).2
  have hG2 : ∀ g ∈ G, 2 ≤ g := by
    intro g hg
    have := (hGC g hg).1
    have : g ≠ 1 := by rintro rfl; exact hG1 hg
    omega
  have hG0 : ∀ g ∈ G, T g = 0 := by
    intro g hg
    by_contra h0
    exact (hG g hg).1 (mem_union_left _ (mem_filter.2 ⟨mem_Ico.2 ⟨hG2 g hg, (hGC g hg).2⟩, h0⟩))
  have hGne : ∀ g ∈ G, g ≠ d := by rintro g hg rfl; exact hGd hg
  have hGD : G ⊆ D := fun g hg ↦ by
    have := hG2 g hg; have := hGC g hg
    rw [hD, mem_erase, mem_Icc]; exact ⟨hGne g hg, by omega, by omega⟩
  have hG0' : ∀ g ∈ G, T' g = 0 := by
    intro g hg
    rw [← hTT g (mem_of_mem_erase (hGD hg)) (hGne g hg)]; exact hG0 g hg
  obtain ⟨l, t⟩ := transfer₂ hT hN hdis hGC hG0
    (hj za G (hGX _ (by simp)) hG0 (hT.join (hzaC.trans hN)))
    (hj zc G (hGX _ (by simp)) hG0 (hT.join (hzcC.trans hN))) hq₁ hq₂
  obtain ⟨l', t'⟩ := transfer₂ hT' hN hdis hGC hG0'
    (hj' za G (hGX _ (by simp)) hG0' (hT'.join (hzaC.trans hN)))
    (hj' zc G (hGX _ (by simp)) hG0' (hT'.join (hzcC.trans hN))) hq₁ hq₂
  refine l.trans (Linked.trans ?_ l'.symm)
  obtain ⟨s0, s1, s2⟩ := Sp_ov₂ (T := T) (q₁ := q₁) (q₂ := q₂) hdis hGD
  rw [hGdef, mem_union, not_or] at hGd
  have hSd : ov G₂ q₂ (ov G₁ q₁ T) d = T d := by rw [ov_notMem hGd.2, ov_notMem hGd.1]
  have hSd' : ov G₂ q₂ (ov G₁ q₁ T') d = T' d := by rw [ov_notMem hGd.2, ov_notMem hGd.1]
  have hu : Join (span ℚ {δ (p + 1) - δ p}) (p + 1) p := mem_span_singleton_self _
  refine linked_of_common (K := K) (Km := Sp (D \ G : Finset ℕ) T) (G := G) (a := a) (h := h)
    (h' := h') (c := c) (za := za) (zc := zc) (p := p) hd2 hdN t t' (fun e he hed ↦ ?_)
    (hpC.trans hN) (by rw [hSd]; exact hah) (by rw [hSd']; exact hhc) hall' hhh hza hzc s0
    (Sp_le_tie hG0) (fun g hg ↦ ?_) ?_ ?_
  · simp only [ov, hTT e he hed]
  · rcases mem_union.1 hg with hg | hg
    · refine ((good_of_path (fun g hg ↦ hGC g (mem_union_left _ hg)) hq₁).join g hg).mono
        (sup_le_sup s1 (span_mono (Set.image_mono (by simp))))
    · refine ((good_of_path (fun g hg ↦ hGC g (mem_union_right _ hg)) hq₂).join g hg).mono
        (sup_le_sup s2 (span_mono (Set.image_mono (by simp))))
  · rcases hatt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (h1.symm.mono (s1.trans le_sup_left)).trans
        ((hu.symm.mono le_sup_right).trans (h2.mono (s2.trans le_sup_left)))
    · exact (h1.symm.mono (s1.trans le_sup_left)).trans
        ((hu.mono le_sup_right).trans (h2.mono (s2.trans le_sup_left)))
  · by_cases ha0 : Join K a 0
    · exact .inl (hza0 ha0)
    by_cases hc0 : Join K c 0
    · exact .inr (.inl (hzc0 hc0))
    have hhN : Join (K ⊔ span ℚ {δ a - δ h} ⊔ span ℚ {δ h' - δ c}) h 0 := by
      have : Join (K ⊔ span ℚ {δ a - δ h} ⊔ span ℚ {δ h' - δ c}) a h :=
        mem_sup_left (mem_sup_right (mem_span_singleton_self _))
      exact this.symm.trans (hall' a haN)
    have hh0 := hub_zero hKg hhN hhh ha0 hc0
    refine .inr (.inr ⟨?_, ?_, ?_, ?_⟩)
    · exact (join_sdiff hGD hG0 ha0 hza.symm).symm
    · exact hi h G (hGX _ (by simp)) hG0 hh0
    · exact (join_sdiff hGD hG0 hc0 hzc.symm).symm
    · exact hi h' G (hGX _ (by simp)) hG0 (hhh.symm.trans hh0)

end LittleGrasshopper.Sliding
