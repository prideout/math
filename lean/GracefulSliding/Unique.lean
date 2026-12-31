/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Exchange
import GracefulSliding.Near

/-!
# Completions that are almost stars are connected by slides
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

/-- A forest with edge lengths `D`, containing all long lengths, in which every tree has a label in
`[0, c]`. The set `E` contains its short lengths. -/
structure Base (c N : ℕ) (D E : Finset ℕ) (p : ℕ → ℕ) : Prop where
  long : Icc c N ⊆ D
  sub : D ⊆ Icc 2 N
  short : ∀ e ∈ D, e < c → e ∈ E
  root : ∀ x ≤ N, ∃ w ≤ c, Join (Sp D p) x w

/-- A tree that extends the forest, in which all short lengths outside `E` are spokes. -/
structure Compl (c N : ℕ) (D E : Finset ℕ) (p T : ℕ → ℕ) : Prop where
  tree : Tree N T
  agree : ∀ e ∈ D, T e = p e
  spokes : Spokes c (Icc 2 N) E T

variable {c N d q : ℕ} {D E E' : Finset ℕ} {p T T' T₁ : ℕ → ℕ}

theorem Spokes.mono (h : Spokes c D E p) (hE : E ⊆ E') : Spokes c D E' p :=
  fun j h2 hc hj ↦ h j h2 hc fun h' ↦ hj (hE h')

theorem Base.mono (h : Base c N D E p) (hE : E ⊆ E') : Base c N D E' p :=
  ⟨h.long, h.sub, fun e he hc ↦ hE (h.short e he hc), h.root⟩

theorem Compl.mono (h : Compl c N D E p T) (hE : E ⊆ E') : Compl c N D E' p T :=
  ⟨h.tree, h.agree, h.spokes.mono hE⟩

theorem Compl.forest (h : Compl c N D E p T) : Forest N (Icc 2 N) T :=
  (Rooted.forest h.tree).subset (Icc_subset_Icc (by omega) le_rfl)

theorem Compl.Sp_le (h : Compl c N D E p T) {D' : Finset ℕ} (hD : D ⊆ D') : Sp D p ≤ Sp D' T := by
  rw [Sp_congr fun e he ↦ (h.agree e he).symm]
  exact Sp_mono (by exact_mod_cast hD)

/-- A single exchange can be done by slides. -/
def SwapBound (R c N : ℕ) : Prop := ∀ T T' : ℕ → ℕ, ∀ d, Tree N T → Tree N T' →
    2 ≤ d → d ≤ N → (∀ e ∈ Icc 2 N, e ≠ d → T e = T' e) → #{j ∈ Ico 2 c | T j ≠ 0} ≤ R →
    (∀ x ≤ N, ∃ w ≤ c, Join (Sp ((Icc 2 N).erase d : Finset ℕ) T) x w) → Linked N T T'

theorem Compl.exists_move {R : ℕ} (hs : SwapBound R c N) (hB : Base c N D E p) (hE : #E ≤ R)
    (h : Compl c N D E p T) (h2 : 2 ≤ d) (hd : d ∉ D) (hq : q + d ≤ N)
    (hn : ¬ Join (Sp ((Icc 2 N).erase d : Finset ℕ) T) (q + d) q) :
    ∃ T₁, Compl c N D (insert d E) p T₁ ∧ T₁ d = q ∧ (∀ e ∈ Icc 2 N, e ≠ d → T₁ e = T e) ∧
      Linked N T T₁ := by
  classical
  obtain ⟨T₁, t, h1, h3⟩ := h.tree.exists_move h2 hq hn
  refine ⟨T₁, ⟨t, fun e he ↦ ?_, fun j hj hjc hjE ↦ ?_⟩, h1, h3, ?_⟩
  · rw [h3 e (hB.sub he) (by rintro rfl; exact hd he)]; exact h.agree e he
  · rw [mem_insert, not_or] at hjE
    obtain ⟨h4, h5⟩ := h.spokes j hj hjc hjE.2
    exact ⟨h4, by rw [h3 j h4 hjE.1]; exact h5⟩
  · refine hs T T₁ d h.tree t h2 (by omega) (fun e he hed ↦ (h3 e he hed).symm)
      ((card_le_card fun j hj ↦ ?_).trans hE) fun x hx ↦ ?_
    · obtain ⟨h4, h5⟩ := mem_filter.1 hj
      rw [mem_Ico] at h4
      by_contra hjE
      exact h5 (h.spokes j h4.1 h4.2 hjE).2
    · obtain ⟨w, hw, hxw⟩ := hB.root x hx
      refine ⟨w, hw, hxw.mono (h.Sp_le fun e he ↦ ?_)⟩
      exact mem_erase.2 ⟨by rintro rfl; exact hd he, hB.sub he⟩

/-- Move the two spokes of the isolation lemma. -/
theorem Compl.exists_isolated {R z i j s : ℕ} (hs : SwapBound (R + 1) c N) (hB : Base c N D E p)
    (hE : #E ≤ R) (h : Compl c N D E p T) (hc : 2 * c ≤ N) (hm : Movable c E z i j q s) (hz : z ≤ c)
    (hz0 : ¬ Join (Sp (Icc 2 N : Finset ℕ) T) z 0) :
    ∃ T₂, Compl c N D (insert i (insert j E)) p T₂ ∧ Linked N T T₂ ∧
      ∀ e ∈ Icc 2 N, T₂ e = Function.update (Function.update T j q) i j e := by
  have := hm.j2; have := hm.jc; have := hm.jic; have := hm.i2; have := hm.sc; have := hm.hq
  have hjD : j ∉ D := fun h' ↦ hm.jE (hB.short j h' hm.jc)
  have hiD : i ∉ D := fun h' ↦ hm.iE (hB.short i h' (by omega))
  have hjI : j ∈ Icc 2 N := by rw [mem_Icc]; omega
  have hiI : i ∈ Icc 2 N := by rw [mem_Icc]; omega
  have h1 := (hm.first h.spokes h.forest hc hz hz0).1
  have h1' : ¬ Join (Sp ((Icc 2 N).erase j : Finset ℕ) T) (q + j) q := by
    have h3 := h1.not_mem_erase hjI
    rw [Function.update_self, Sp_congr (p' := T) fun e he ↦ ?_] at h3
    · exact h3
    · exact Function.update_of_ne (mem_erase.1 (mem_coe.1 he)).1 _ _
  obtain ⟨T₁, t₁, a1, a2, a3⟩ := h.exists_move hs hB (by omega) hm.j2 hjD (by omega) h1'
  have e1 : ∀ e ∈ Icc 2 N, T₁ e = Function.update T j q e := by
    intro e he
    by_cases hej : e = j
    · subst hej; rw [a1, Function.update_self]
    · rw [a2 e he hej, Function.update_of_ne hej]
  have h2 := hm.second h.spokes h.forest hc hz hz0
  rw [Sp_congr (p' := T₁) fun e he ↦ (e1 e (mem_of_mem_erase (mem_coe.1 he))).symm] at h2
  obtain ⟨T₂, t₂, b1, b2, b3⟩ := t₁.exists_move hs (hB.mono (subset_insert _ _))
    ((card_insert_le _ _).trans (by omega)) hm.i2 hiD (by omega) h2
  refine ⟨T₂, t₂, a3.trans b3, fun e he ↦ ?_⟩
  by_cases hei : e = i
  · subst hei; rw [b1, Function.update_self]
  · rw [b2 e he hei, e1 e he, Function.update_of_ne hei]

theorem linked_of_eq (h : Tree N T) (h' : Tree N T') (he : ∀ e ∈ Icc 2 N, T e = T' e) :
    Linked N T T' :=
  .single ⟨h, h', 1, fun e h1 hne ↦ he e (by rw [mem_Icc] at h1 ⊢; omega)⟩

/-- The lengths at which two trees differ. -/
def diffs (N : ℕ) (T T' : ℕ → ℕ) : Finset ℕ := {e ∈ Icc 2 N | T e ≠ T' e}

theorem Compl.diff_lt (hB : Base c N D E p) (h : Compl c N D E p T) (h' : Compl c N D E p T')
    (hd : d ∈ diffs N T T') : 2 ≤ d ∧ d < c ∧ d ∈ E ∧ d ∉ D := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hd
  have hdD : d ∉ D := fun hD ↦ h2 ((h.agree d hD).trans (h'.agree d hD).symm)
  have hdc : d < c := by
    by_contra hdc
    exact hdD (hB.long (by rw [mem_Icc] at h1 ⊢; omega))
  have h3 := (mem_Icc.1 h1).1
  refine ⟨h3, hdc, ?_, hdD⟩
  by_contra hE
  exact h2 ((h.spokes d h3 hdc hE).2.trans (h'.spokes d h3 hdc hE).2.symm)

theorem card_diffs_lt {n : ℕ} {T₁ T₁' : ℕ → ℕ} (hd : d ∈ diffs N T T')
    (hn : #(diffs N T T') ≤ n + 1) (h1 : T₁ d = T₁' d)
    (h2 : ∀ e ∈ Icc 2 N, e ≠ d → T e = T' e → T₁ e = T₁' e) : #(diffs N T₁ T₁') ≤ n := by
  have : diffs N T₁ T₁' ⊆ (diffs N T T').erase d := by
    intro e he
    obtain ⟨h3, h4⟩ := mem_filter.1 he
    have hed : e ≠ d := by rintro rfl; exact h4 h1
    exact mem_erase.2 ⟨hed, mem_filter.2 ⟨h3, fun h ↦ h4 (h2 e h3 hed h)⟩⟩
  have h3 := card_le_card this
  rw [card_erase_of_mem hd] at h3
  omega

/-- **Uniqueness of completions.** -/
theorem exists_unique (n : ℕ) : ∀ R, ∃ M, ∀ c ≥ M, ∀ N ≥ 2 * c, ∀ (D E : Finset ℕ) (p : ℕ → ℕ),
    #E ≤ R → Base c N D E p → ∀ T T', Compl c N D E p T → Compl c N D E p T' →
      #(diffs N T T') ≤ n → Linked N T T' := by
  induction n with
  | zero =>
    refine fun R ↦ ⟨0, fun c _ N _ D E p _ _ T T' h h' hd ↦ linked_of_eq h.tree h'.tree ?_⟩
    intro e he
    by_contra hne
    have h1 : e ∈ diffs N T T' := mem_filter.2 ⟨he, hne⟩
    rw [card_eq_zero.1 (Nat.le_zero.1 hd)] at h1
    exact absurd h1 (notMem_empty e)
  | succ n ih =>
    intro R
    obtain ⟨M₁, h₁⟩ := ih (R + 3)
    obtain ⟨M₂, h₂⟩ := exists_swap (R + 3)
    obtain ⟨M₃, h₃⟩ := exists_isolate R
    refine ⟨max M₁ (max M₂ M₃), fun c hc N hN D E p hE hB T T' h h' hd ↦ ?_⟩
    have hs : SwapBound (R + 3) c N := fun T T' d ↦
      h₂ c (by omega) N (by omega) T T' d
    -- first case: the edge of `T'` can be used in `T`
    have case1 : ∀ E' : Finset ℕ, #E' ≤ R + 2 → Base c N D E' p → ∀ T T', Compl c N D E' p T →
        Compl c N D E' p T' → #(diffs N T T') ≤ n + 1 → ∀ d ∈ Icc 2 N,
        ¬ Join (Sp (Icc 2 N : Finset ℕ) T) (T' d + d) (T' d) → Linked N T T' := by
      intro E' hE' hB' T T' h h' hd d hdI hn
      have hdd : d ∈ diffs N T T' := mem_filter.2 ⟨hdI, fun he ↦ hn (he ▸ vec_mem_Sp hdI)⟩
      obtain ⟨d2, dc, -, dD⟩ := h.diff_lt hB' h' hdd
      obtain ⟨T₁, t₁, a1, a2, a3⟩ := h.exists_move (q := T' d) hs hB' (by omega) d2 dD
        (h'.tree.bound' (by omega) (by omega)) (fun hj ↦ hn (hj.mono (Sp_mono (by simp))))
      refine a3.trans (h₁ c (by omega) N hN D (insert d E') p
        ((card_insert_le _ _).trans (by omega)) (hB'.mono (subset_insert _ _)) T₁ T' t₁
        (h'.mono (subset_insert _ _)) ?_)
      exact card_diffs_lt hdd hd a1 fun e he hed h ↦ (a2 e he hed).trans h
    by_cases hcase : ∃ d ∈ Icc 2 N, ¬ Join (Sp (Icc 2 N : Finset ℕ) T) (T' d + d) (T' d)
    · obtain ⟨d, hdI, hn⟩ := hcase
      exact case1 E (by omega) hB T T' h h' hd d hdI hn
    push Not at hcase
    have hle : Sp (Icc 2 N : Finset ℕ) T' ≤ Sp (Icc 2 N : Finset ℕ) T := Sliding.Sp_le hcase
    rcases (diffs N T T').eq_empty_or_nonempty with hemp | ⟨d, hdd⟩
    · refine linked_of_eq h.tree h'.tree fun e he ↦ ?_
      by_contra hne
      have : e ∈ diffs N T T' := mem_filter.2 ⟨he, hne⟩
      simp [hemp] at this
    obtain ⟨d2, dc, dE, dD⟩ := h.diff_lt hB h' hdd
    -- a label `z` in the other half
    obtain ⟨x₀, -, hx₀, hx₀'⟩ := exists_not_join (D := Icc 2 N) (p := T) (N := N)
      (by rw [Nat.card_Icc]; omega)
    obtain ⟨z, hz, hxz⟩ := hB.root x₀ hx₀
    have hz0 : ¬ Join (Sp (Icc 2 N : Finset ℕ) T) z 0 := fun h0 ↦
      hx₀' ((hxz.mono (h.Sp_le hB.sub)).trans h0)
    obtain ⟨i, j, q, s, x, hm, hxN, hx⟩ := h₃ c (by omega) N hN (Icc 2 N) E T z d hE h.forest
      h.spokes hz hz0 d2 dc
    have hs1 : SwapBound (R + 1) c N := fun T T' d a b e f g i ↦ hs T T' d a b e f g (by omega)
    obtain ⟨T₂, t₂, l, e₂⟩ := h.exists_isolated hs1 hB hE hN hm hz hz0
    obtain ⟨T₂', t₂', l', e₂'⟩ := h'.exists_isolated hs1 hB hE hN hm hz fun h0 ↦ hz0 (h0.mono hle)
    refine l.trans (Linked.trans ?_ l'.symm)
    set E₂ := insert i (insert j E) with hE₂
    have hEE₂ : E ⊆ E₂ := (subset_insert _ _).trans (subset_insert _ _)
    have hE₂c : #E₂ ≤ R + 2 :=
      (card_insert_le _ _).trans ((Nat.succ_le_succ (card_insert_le _ _)).trans (by omega))
    have hB₂ := hB.mono hEE₂
    have hsame : ∀ e ∈ Icc 2 N, T e = T' e → T₂ e = T₂' e := by
      intro e he heq
      rw [e₂ e he, e₂' e he]
      by_cases hei : e = i
      · subst hei; simp only [Function.update_self]
      · rw [Function.update_of_ne hei, Function.update_of_ne hei]
        by_cases hej : e = j
        · subst hej; simp only [Function.update_self]
        · rw [Function.update_of_ne hej, Function.update_of_ne hej, heq]
    have hd₂ : #(diffs N T₂ T₂') ≤ n + 1 := by
      refine (card_le_card fun e he ↦ ?_).trans hd
      obtain ⟨h4, h5⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨h4, fun h ↦ h5 (hsame e h4 h)⟩
    by_cases hcase₂ : ∃ d ∈ Icc 2 N, ¬ Join (Sp (Icc 2 N : Finset ℕ) T₂) (T₂' d + d) (T₂' d)
    · obtain ⟨d', hdI, hn⟩ := hcase₂
      exact case1 E₂ hE₂c hB₂ T₂ T₂' t₂ t₂' hd₂ d' hdI hn
    push Not at hcase₂
    have hle₂ : Sp (Icc 2 N : Finset ℕ) T₂' ≤ Sp (Icc 2 N : Finset ℕ) T₂ := Sliding.Sp_le hcase₂
    rw [Sp_congr (p' := T₂) fun e he ↦ (e₂ e (mem_coe.1 he)).symm] at hx
    have her : Sp ((Icc 2 N).erase d : Finset ℕ) T₂ ≤ Sp (Icc 2 N : Finset ℕ) T₂ :=
      Sp_mono (by simp)
    have her' : Sp ((Icc 2 N).erase d : Finset ℕ) T₂' ≤ Sp (Icc 2 N : Finset ℕ) T₂' :=
      Sp_mono (by simp)
    obtain ⟨T₃, t₃, a1, a2, a3⟩ := t₂.exists_move hs hB₂ (by omega) d2 dD hxN
      fun h ↦ hx (h.mono her)
    obtain ⟨T₃', t₃', b1, b2, b3⟩ := t₂'.exists_move hs hB₂ (by omega) d2 dD hxN
      fun h ↦ hx (h.mono (her'.trans hle₂))
    refine a3.trans (Linked.trans ?_ b3.symm)
    refine h₁ c (by omega) N hN D (insert d E₂) p ((card_insert_le _ _).trans (by omega))
      (hB₂.mono (subset_insert _ _)) T₃ T₃' t₃ t₃' ?_
    exact card_diffs_lt hdd hd (a1.trans b1.symm) fun e he hed heq ↦
      (a2 e he hed).trans ((hsame e he heq).trans (b2 e he hed).symm)

end LittleGrasshopper.Sliding
