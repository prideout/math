/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Exist

/-!
# The value of a forest

A state is a forest with few short edges and few missing long lengths, in which every tree has a
label in `[0, c]`. We assign to each state a slide class of graceful trees, such that states that
differ at a single length have the same value. This file treats states without missing long lengths:
the value is the class of a completion that is almost a star.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

/-- Lengths and lower endpoints of the edges of a forest. -/
abbrev Pos : Type := Finset ℕ × (ℕ → ℕ)

/-- A state, with at most `k` missing long lengths and at most `b` short edges. -/
structure St (c N k b : ℕ) (F : Pos) : Prop where
  sub : F.1 ⊆ Icc 2 N
  rooted : Rooted N (Set.Iic c) F.1 F.2
  miss : #(Icc c N \ F.1) ≤ k
  short : #{e ∈ F.1 | e < c} ≤ b
  frozen : ∀ e, N - c < e → e ≤ N → e ∈ F.1 ∧ F.2 e = 0

/-- Two states that differ at most at one length. -/
def Adj (F F' : Pos) : Prop :=
  ∃ d, F.1.erase d = F'.1.erase d ∧ ∀ e ∈ F.1.erase d, F.2 e = F'.2 e

/-- The slide classes. -/
def Cls (N : ℕ) : Type := Quot (Linked N)

/-- A value: a slide class for each state, equal for adjacent states. -/
structure Val (c N k b : ℕ) (v : Pos → Cls N) : Prop where
  adj : ∀ F F', St c N k b F → St c N k b F' → Adj F F' → v F = v F'
  star : ∀ T, Tree N T → (∀ j, 1 ≤ j → j < c → T j = 0) → v (Icc c N, T) = Quot.mk _ T

variable {c N k b k' b' : ℕ} {D D' : Finset ℕ} {p p' : ℕ → ℕ} {F F' : Pos}

theorem Adj.symm (h : Adj F F') : Adj F' F := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨d, h1.symm, fun e he ↦ (h2 e (h1 ▸ he)).symm⟩

theorem St.mono (h : St c N k b F) (hk : k ≤ k') (hb : b ≤ b') : St c N k' b' F :=
  ⟨h.sub, h.rooted, h.miss.trans hk, h.short.trans hb, h.frozen⟩

theorem Val.mono {v : Pos → Cls N} (h : Val c N k b v) (hk : k' ≤ k) (hb : b' ≤ b) :
    Val c N k' b' v :=
  ⟨fun F F' hF hF' ↦ h.adj F F' (hF.mono hk hb) (hF'.mono hk hb), h.star⟩

theorem adj_insert {d q : ℕ} : Adj (D, p) (insert d D, Function.update p d q) := by
  refine ⟨d, ?_, fun e he ↦ ?_⟩
  · simp [erase_insert_eq_erase]
  · exact (Function.update_of_ne (mem_erase.1 he).1 _ _).symm

theorem adj_update {d q : ℕ} : Adj (D, p) (D, Function.update p d q) :=
  ⟨d, rfl, fun _ he ↦ (Function.update_of_ne (mem_erase.1 he).1 _ _).symm⟩

theorem adj_congr (h : ∀ e ∈ D, p e = p' e) : Adj (D, p) (D, p') :=
  ⟨0, rfl, fun e he ↦ h e (mem_of_mem_erase he)⟩

theorem linked_equivalence : Equivalence (Linked N) :=
  ⟨fun _ ↦ .refl, fun h ↦ h.symm, fun h h' ↦ h.trans h'⟩

theorem linked_of_mk_eq {T T' : ℕ → ℕ} (h : (Quot.mk _ T : Cls N) = Quot.mk _ T') :
    Linked N T T' :=
  (linked_equivalence.eqvGen_iff).1 (Quot.eqvGen_exact h)

/-! ### Edges between two given labels -/

/-- The length of the edge between two labels. -/
def len (x y : ℕ) : ℕ := max x y - min x y

theorem join_len {L : Submodule ℚ V} {x y : ℕ} :
    Join L (min x y + len x y) (min x y) ↔ Join L x y := by
  unfold len
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h, Nat.add_sub_cancel' h]; exact join_comm
  · rw [min_eq_right h, max_eq_left h, Nat.add_sub_cancel' h]

/-- Add a short edge to a state. -/
theorem St.insert_short (h : St c N k b (D, p)) {d q : ℕ} (h2 : 2 ≤ d) (hd : d ∉ D) (hdc : d < c)
    (hq : q + d ≤ N) (hn : ¬ Join (Sp D p) (q + d) q) :
    St c N k (b + 1) (insert d D, Function.update p d q) := by
  classical
  refine ⟨insert_subset (by rw [mem_Icc]; omega) h.sub, h.rooted.insert hd (by omega) hq hn, ?_, ?_,
    fun e h1 he ↦ ?_⟩
  · exact (card_le_card (sdiff_subset_sdiff subset_rfl (subset_insert _ _))).trans h.miss
  · have : ({e ∈ insert d D | e < c} : Finset ℕ) ⊆ insert d {e ∈ D | e < c} := by
      intro e he
      rw [mem_filter, mem_insert] at he
      rw [mem_insert, mem_filter]; tauto
    exact (card_le_card this).trans ((card_insert_le _ _).trans (Nat.succ_le_succ h.short))
  · obtain ⟨h3, h4⟩ := h.frozen e h1 he
    refine ⟨mem_insert_of_mem h3, ?_⟩
    have : e ≠ d := by rintro rfl; exact hd h3
    exact (Function.update_of_ne this _ _).trans h4

/-! ### States without missing long lengths -/

theorem St.long (h : St c N 0 b F) : Icc c N ⊆ F.1 := by
  rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]; exact Nat.le_zero.1 h.miss

/-- The value is the class `x` for all completions with at most `B` exceptions. -/
def HasClass (c N B : ℕ) (F : Pos) (x : Cls N) : Prop :=
  ∃ E T, #E ≤ B ∧ Base c N F.1 E F.2 ∧ Compl c N F.1 E F.2 T ∧ x = Quot.mk _ T

/-- Uniqueness, in terms of classes. -/
def ClassUnique (c N B : ℕ) : Prop := ∀ F x y, HasClass c N B F x → HasClass c N B F y → x = y

theorem exists_classUnique (B : ℕ) : ∃ M, ∀ c ≥ M, ∀ N ≥ 2 * c, ClassUnique c N B := by
  obtain ⟨M, hM⟩ := exists_unique (2 * B) (2 * B)
  refine ⟨M, fun c hc N hN F x y ⟨E, T, h1, h2, h3, h4⟩ ⟨E', T', h1', h2', h3', h4'⟩ ↦ ?_⟩
  subst h4 h4'
  have hE : #(E ∪ E') ≤ 2 * B := (card_union_le _ _).trans (by omega)
  have hB := h2.mono (E' := E ∪ E') subset_union_left
  have t := h3.mono (E' := E ∪ E') subset_union_left
  have t' := h3'.mono (E' := E ∪ E') subset_union_right
  refine Quot.sound (hM c hc N hN F.1 (E ∪ E') F.2 hE hB T T' t t' ?_)
  exact (card_le_card fun d hd ↦ (t.diff_lt hB t' hd).2.2.1).trans hE

/-- Forget an edge. -/
theorem HasClass.anti {B : ℕ} {x : Cls N} (h : HasClass c N B F x) (hF' : St c N 0 b F')
    (hs : F'.1 ⊆ F.1) (he : ∀ e ∈ F'.1, F'.2 e = F.2 e) : HasClass c N B F' x := by
  obtain ⟨E, T, h1, h2, h3, h4⟩ := h
  refine ⟨E, T, h1, ⟨hF'.long, hF'.sub, fun e h ↦ h2.short e (hs h), fun x hx ↦ ?_⟩,
    ⟨h3.tree, fun e h ↦ (h3.agree e (hs h)).trans (he e h).symm, h3.spokes⟩, h4⟩
  obtain ⟨w, hw, h⟩ := hF'.rooted.exists_root hx
  exact ⟨w, hw, h⟩

/-- Exchange parallel edges. -/
theorem HasClass.parallel {B d : ℕ} {x : Cls N} (h : HasClass c N B (D, p) x)
    (hF : St c N 0 b (D, p)) (hF' : St c N 0 b (D, p')) (hd : d ∈ D)
    (he : ∀ e ∈ D, e ≠ d → p e = p' e) (hp : Join (Sp D p) (p' d + d) (p' d)) :
    HasClass c N (B + 1) (D, p') x := by
  obtain ⟨E, T, h1, h2, h3, rfl⟩ := h
  have hdN := mem_Icc.1 (hF.sub hd)
  have hne : ∀ e, e ≠ d → Function.update T d (p' d) e = T e := fun e he ↦
    Function.update_of_ne he _ _
  have hself : Function.update T d (p' d) d = p' d := Function.update_self _ _ _
  have hb' := (hF'.rooted.bound d hd).2
  -- the old edge is spanned by the new one
  have hold : Join (Sp (D.erase d : Finset ℕ) p ⊔ span ℚ {δ (p' d + d) - δ (p' d)})
      (p d + d) (p d) := by
    have h5 : Join (Sp (D.erase d : Finset ℕ) p ⊔ span ℚ {δ (p d + d) - δ (p d)})
        (p' d + d) (p' d) := by
      refine hp.mono (Sliding.Sp_le fun e he ↦ ?_)
      by_cases hed : e = d
      · subst hed; exact mem_sup_right (mem_span_singleton_self _)
      · exact mem_sup_left (vec_mem_Sp (by simpa [hed] using he))
    have h6 : ¬ Join (Sp (D.erase d : Finset ℕ) p) (p' d + d) (p' d) := by
      rw [Sp_congr fun e h ↦ he e (mem_of_mem_erase (mem_coe.1 h)) (mem_erase.1 (mem_coe.1 h)).1]
      exact hF'.rooted.not_mem_erase hd
    have h' : Join (Sp (D.erase d : Finset ℕ) p ⊔ span ℚ {δ (p' d + d) - δ (p' d)})
        (p' d + d) (p' d) := mem_sup_right (mem_span_singleton_self _)
    rcases join_sup_pair (graphic_Sp _ _) h5 with h | h | h
    · exact absurd h h6
    · exact (h.1.symm.mono le_sup_left).trans (h'.trans (h.2.symm.mono le_sup_left))
    · exact (h.2.mono le_sup_left).trans (h'.symm.trans (h.1.mono le_sup_left))
  have t : Tree N (Function.update T d (p' d)) := by
    refine tree_of_le h3.tree (fun e h1 he ↦ ?_) (Sliding.Sp_le fun e he ↦ ?_)
    · by_cases hed : e = d
      · subst hed; rw [hself]; exact hb'
      · rw [hne e hed]; exact h3.tree.bound' h1 he
    · by_cases hed : e = d
      · subst hed
        rw [h3.agree e hd]
        refine hold.mono (sup_le (Sliding.Sp_le fun f hf ↦ ?_) ?_)
        · have hf' := mem_erase.1 (mem_coe.1 hf)
          have := mem_Icc.1 (hF.sub hf'.2)
          have h7 := vec_mem_Sp (p := Function.update T e (p' e)) (D := (Icc 1 N : Finset ℕ))
            (d := f) (by simp; omega)
          rwa [hne f hf'.1, h3.agree f hf'.2] at h7
        · rw [span_le, Set.singleton_subset_iff]
          have h7 := vec_mem_Sp (p := Function.update T e (p' e)) (D := (Icc 1 N : Finset ℕ))
            (d := e) (by simp; omega)
          rwa [hself] at h7
      · have h7 := vec_mem_Sp (p := Function.update T d (p' d)) he
        rwa [hne e hed] at h7
  refine ⟨insert d E, _, (card_insert_le _ _).trans (by omega), ⟨hF'.long, hF'.sub,
    fun e h hc ↦ mem_insert_of_mem (h2.short e h hc), fun x hx ↦ ?_⟩, ⟨t, fun e h ↦ ?_,
    fun j h4 hc hj ↦ ?_⟩, Quot.sound (.single ⟨h3.tree, t, d, fun e _ hed ↦ (hne e hed).symm⟩)⟩
  · obtain ⟨w, hw, h⟩ := hF'.rooted.exists_root hx
    exact ⟨w, hw, h⟩
  · by_cases hed : e = d
    · subst hed; exact hself
    · rw [hne e hed, h3.agree e h]; exact he e h hed
  · rw [mem_insert, not_or] at hj
    obtain ⟨h5, h6⟩ := h3.spokes j h4 hc hj.2
    exact ⟨h5, by rw [hne j hj.1]; exact h6⟩

end LittleGrasshopper.Sliding
