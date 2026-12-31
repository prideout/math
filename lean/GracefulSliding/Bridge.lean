/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Basic
import GracefulSliding.Value

/-!
# Trees as graphs and as position vectors

A gracefully labeled tree is determined by the lower endpoints `p 1, …, p N` of its edges. We
translate between the two descriptions.
-/

noncomputable section

open Finset Submodule Relation SimpleGraph

namespace LittleGrasshopper.Sliding

variable {N : ℕ} {p p' : ℕ → ℕ}

theorem length_mk' (i j : Fin (N + 1)) : length s(i, j) = len i j := by
  rw [length_mk]; unfold len; omega

/-- The graph with the lower endpoints `p`. -/
def gr (N : ℕ) (p : ℕ → ℕ) : SimpleGraph (Fin (N + 1)) where
  Adj i j := i ≠ j ∧ min (i : ℕ) j = p (len i j)
  symm := ⟨fun i j h ↦ ⟨h.1.symm, by
    have h1 : len (j : ℕ) i = len (i : ℕ) j := by unfold len; omega
    rw [min_comm, h1]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem gr_adj {i j : Fin (N + 1)} : (gr N p).Adj i j ↔ i ≠ j ∧ min (i : ℕ) j = p (len i j) :=
  Iff.rfl

/-- The edge of length `d`. -/
theorem mem_gr {d : ℕ} (hd : 1 ≤ d) (hb : p d + d ≤ N) (e : Sym2 (Fin (N + 1))) :
    e ∈ (gr N p).edgeSet ∧ length e = d ↔
      e = s(⟨p d, by omega⟩, ⟨p d + d, by omega⟩) := by
  induction e with
  | _ i j =>
    rw [mem_edgeSet, gr_adj, length_mk', Sym2.eq_iff, Ne, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff,
      Fin.ext_iff, Fin.ext_iff]
    dsimp only
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [h3] at h2; unfold len at h3; omega
    · intro h
      have h3 : len (i : ℕ) j = d := by unfold len; omega
      rw [h3]; omega

/-- The graph of a position vector of a tree is a gracefully labeled tree. -/
theorem Tree.isGraceful (h : Tree N p) : IsGraceful (gr N p) := by
  have hb : ∀ d, 1 ≤ d → d ≤ N → p d + d ≤ N := fun d ↦ h.bound'
  have hu : ∀ d, 1 ≤ d → d ≤ N → ∃! e, e ∈ (gr N p).edgeSet ∧ length e = d := by
    intro d h1 h2
    exact ⟨_, (mem_gr h1 (hb d h1 h2) _).2 rfl, fun e he ↦ (mem_gr h1 (hb d h1 h2) e).1 he⟩
  refine ⟨?_, hu⟩
  rw [isTree_iff_connected_and_card]
  constructor
  · have reach : ∀ x : Fin (N + 1), (gr N p).Reachable x 0 := by
      intro x
      by_contra hx
      refine not_join_of_ind (L := Sp (Icc 1 N : Finset ℕ) p)
        (P := fun z ↦ ∃ hz : z < N + 1, (gr N p).Reachable ⟨z, hz⟩ 0) ?_ (x := 0) (y := x)
        ⟨by omega, .refl _⟩ (fun ⟨_, h'⟩ ↦ hx h') (h.join (by omega)).symm
      refine Sp_le fun d hd ↦ pair_le_ker ?_ (mem_span_singleton_self _)
      obtain ⟨h1, h2⟩ := mem_Icc.1 (mem_coe.1 hd)
      have h3 := hb d h1 h2
      have h4 : (gr N p).Adj ⟨p d, by omega⟩ ⟨p d + d, by omega⟩ :=
        ((mem_gr h1 h3 _).2 rfl).1
      exact ⟨fun ⟨_, h5⟩ ↦ ⟨by omega, h4.reachable.trans h5⟩,
        fun ⟨_, h5⟩ ↦ ⟨by omega, h4.symm.reachable.trans h5⟩⟩
    exact ⟨fun x y ↦ (reach x).trans (reach y).symm⟩
  · have h1 : length '' (gr N p).edgeSet = (Icc 1 N : Finset ℕ) := by
      ext d
      rw [mem_coe, mem_Icc]
      constructor
      · rintro ⟨e, he, rfl⟩; exact length_mem he
      · rintro ⟨h1, h2⟩; obtain ⟨e, he, -⟩ := hu d h1 h2; exact ⟨e, he⟩
    have h2 : Set.InjOn length (gr N p).edgeSet := by
      intro e he e' he' hee
      obtain ⟨h1, h2⟩ := length_mem he
      exact (hu _ h1 h2).unique ⟨he, rfl⟩ ⟨he', hee.symm⟩
    have h3 := h2.ncard_image
    rw [h1, Set.ncard_coe_finset, Nat.card_Icc] at h3
    rw [Nat.card_coe_set_eq, ← h3, Nat.card_fin]; omega

/-- Every gracefully labeled tree is given by a position vector. -/
theorem IsGraceful.exists_tree {T : SimpleGraph (Fin (N + 1))} (h : IsGraceful T) :
    ∃ p, Tree N p ∧ gr N p = T := by
  have h1 : ∀ d, ∃ q, 1 ≤ d → d ≤ N → ∃ i j : Fin (N + 1), T.Adj i j ∧ (i : ℕ) = q ∧
      (j : ℕ) = q + d := by
    intro d
    by_cases hd : 1 ≤ d ∧ d ≤ N
    · obtain ⟨e, ⟨he, hl⟩, -⟩ := h.existsUnique_length d hd.1 hd.2
      induction e with
      | _ i j =>
        rw [length_mk'] at hl
        unfold len at hl
        rcases le_total (i : ℕ) j with h2 | h2
        · exact ⟨i, fun _ _ ↦ ⟨i, j, he, rfl, by omega⟩⟩
        · exact ⟨j, fun _ _ ↦ ⟨j, i, (T.mem_edgeSet.1 he).symm, rfl, by omega⟩⟩
    · exact ⟨0, fun h2 h3 ↦ absurd ⟨h2, h3⟩ hd⟩
  choose p hp using h1
  -- the edges of `T`
  have key : ∀ i j : Fin (N + 1), T.Adj i j → min (i : ℕ) j = p (len i j) := by
    intro i j hij
    have hl := length_mem (T.mem_edgeSet.2 hij)
    rw [length_mk'] at hl
    obtain ⟨a, b, hab, ha, hb⟩ := hp _ hl.1 hl.2
    have h2 := (h.existsUnique_length _ hl.1 hl.2).unique
      ⟨T.mem_edgeSet.2 hij, length_mk' i j⟩ ⟨T.mem_edgeSet.2 hab, by
        rw [length_mk']; unfold len at ha hb hl ⊢; omega⟩
    rcases Sym2.eq_iff.1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  refine ⟨p, tree_of_join (fun d h1 h2 ↦ ?_) fun x hx ↦ ?_, ?_⟩
  · obtain ⟨a, b, -, ha, hb⟩ := hp d h1 h2; omega
  · obtain ⟨W⟩ := h.isTree.connected.preconnected ⟨x, by omega⟩ 0
    have walk : ∀ {i j : Fin (N + 1)}, T.Walk i j →
        Join (Sp (Icc 1 N : Finset ℕ) p) i j := by
      intro i j W
      induction W with
      | nil => exact .refl _
      | @cons i j k hij _ ih =>
        refine Join.trans ?_ ih
        have hl := length_mem (T.mem_edgeSet.2 hij)
        rw [length_mk'] at hl
        have h3 := vec_mem_Sp (p := p) (D := (Icc 1 N : Finset ℕ)) (d := len i j)
          (by simpa using hl)
        rw [← key i j hij] at h3
        exact join_len.1 h3
    exact walk W
  · ext i j
    rw [gr_adj]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h1 ↦ ⟨h1.ne, key i j h1⟩⟩
    have h3 : (i : ℕ) ≠ j := fun h ↦ h1 (Fin.ext h)
    obtain ⟨a, b, hab, ha, hb⟩ := hp (len i j) (by unfold len; omega) (by unfold len; omega)
    rw [← h2] at ha hb
    unfold len at hb
    rcases le_total (i : ℕ) j with h4 | h4
    · have e1 : a = i := Fin.ext (by omega)
      have e2 : b = j := Fin.ext (by omega)
      rwa [e1, e2] at hab
    · have e1 : a = j := Fin.ext (by omega)
      have e2 : b = i := Fin.ext (by omega)
      rw [e1, e2] at hab; exact hab.symm

/-- One step is a slide or changes nothing. -/
theorem SStep.slide (h : SStep N p p') : gr N p = gr N p' ∨ Slide (gr N p) (gr N p') := by
  obtain ⟨h1, h2, d, hd⟩ := h
  have hE : ∀ e : Sym2 (Fin (N + 1)), length e ≠ d →
      (e ∈ (gr N p).edgeSet ↔ e ∈ (gr N p').edgeSet) := by
    intro e he
    induction e with
    | _ i j =>
      rw [mem_edgeSet, mem_edgeSet, gr_adj, gr_adj]
      refine and_congr_right fun hij ↦ ?_
      rw [length_mk'] at he
      have h3 : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
      rw [hd _ (mem_Icc.2 (by unfold len; omega)) he]
  by_cases hdN : 1 ≤ d ∧ d ≤ N ∧ p d ≠ p' d
  · right
    obtain ⟨d1, d2, d3⟩ := hdN
    have m := mem_gr d1 (h1.bound' d1 d2)
    have m' := mem_gr d1 (h2.bound' d1 d2)
    have a := (m _).2 rfl
    have a' := (m' _).2 rfl
    refine ⟨h2.isGraceful.isTree, _, a.1, _, fun h3 ↦ ?_, a'.2.trans a.2.symm, ?_⟩
    · rw [Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff] at h3
      dsimp only at h3; omega
    · ext e
      rw [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, ← m' e, ← m e]
      by_cases he : length e = d
      · tauto
      · have := hE e he; tauto
  · left
    ext i j
    rw [gr_adj, gr_adj]
    refine and_congr_right fun hij ↦ ?_
    have h3 : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
    have h4 : 1 ≤ len (i : ℕ) j ∧ len (i : ℕ) j ≤ N := by unfold len; omega
    by_cases h5 : len (i : ℕ) j = d
    · have h6 : p d = p' d := by
        by_contra h6; exact hdN ⟨h5 ▸ h4.1, h5 ▸ h4.2, h6⟩
      rw [h5, h6]
    · rw [hd _ (mem_Icc.2 h4) h5]

theorem Linked.reachable (h : Linked N p p') (hp : Tree N p) (hp' : Tree N p') :
    (slideGraph N).Reachable ⟨gr N p, hp.isGraceful⟩ ⟨gr N p', hp'.isGraceful⟩ := by
  induction h with
  | refl => exact .refl _
  | @tail b c _ h ih =>
    refine (ih h.1).trans ?_
    rcases h.slide with h1 | h1
    · have : (⟨gr N b, h.1.isGraceful⟩ : {T : SimpleGraph (Fin (N + 1)) // IsGraceful T}) =
        ⟨gr N c, hp'.isGraceful⟩ := Subtype.ext h1
      rw [this]
    · by_cases h2 : gr N b = gr N c
      · have : (⟨gr N b, h.1.isGraceful⟩ : {T : SimpleGraph (Fin (N + 1)) // IsGraceful T}) =
          ⟨gr N c, hp'.isGraceful⟩ := Subtype.ext h2
        rw [this]
      · refine Adj.reachable ?_
        rw [slideGraph, fromRel_adj]
        exact ⟨fun h3 ↦ h2 (congrArg Subtype.val h3), .inl h1⟩

theorem gr_zero : gr N 0 = starGraph 0 := by
  ext i j
  rw [gr_adj, starGraph_adj, Fin.ext_iff, Fin.ext_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Pi.zero_apply, Fin.val_zero]; omega

theorem tree_zero : Tree N 0 := by
  refine tree_of_join (fun d _ h ↦ by simpa using h) fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0; exact .refl _
  · have h := vec_mem_Sp (p := 0) (D := (Icc 1 N : Finset ℕ)) (d := x) (by simp; omega)
    rw [Pi.zero_apply, vec_mem_iff, zero_add] at h
    exact h

end LittleGrasshopper.Sliding
