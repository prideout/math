/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Linear

/-!
# Growing branches from spokes

We only slide edges `{0, g}` with `g` in a finite set `G`. A state is given by the lower endpoints
`q`, with `q g = 0` for a spoke. The aim is to attach a given label `p` to a given target `z`, with
every label of `G` joined to 0 or `z` at all times, while avoiding a set `X` of labels.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

/-- Every label of `G` is joined to `0` or `z` by the edges of lengths in `G`. -/
structure Good (C : ℕ) (G : Finset ℕ) (z : ℕ) (q : ℕ → ℕ) : Prop where
  off : ∀ g ∉ G, q g = 0
  bound : ∀ g ∈ G, q g + g ≤ C
  join : ∀ g ∈ G, Join (Sp G q ⊔ tie {z}) g 0

/-- One slide of an edge with length in `G`. -/
def PStep (C : ℕ) (G : Finset ℕ) (z : ℕ) (q q' : ℕ → ℕ) : Prop :=
  Good C G z q ∧ Good C G z q' ∧ ∃ d ∈ G, ∀ e ≠ d, q e = q' e

variable {C z : ℕ} {G G' B B' : Finset ℕ} {q q' : ℕ → ℕ} {X : Set ℕ} {x x' y : ℕ}

theorem join_spoke {D : Set ℕ} {p : ℕ → ℕ} {g : ℕ} (hg : g ∈ D) (h0 : p g = 0) :
    Join (Sp D p) g 0 := by
  have := vec_mem_Sp (p := p) hg
  rw [h0] at this
  simpa [vec, Join] using this

theorem join_edge {D : Set ℕ} {p : ℕ → ℕ} {g u v : ℕ} (hg : g ∈ D) (hu : p g = u)
    (hv : u + g = v) : Join (Sp D p) u v := by
  have := vec_mem_Sp (p := p) hg
  rw [hu, vec, hv] at this
  exact Join.symm this

theorem Good.extend (h : Good C G z q) (hG : G ⊆ G') (hC : ∀ g ∈ G', g ≤ C) :
    Good C G' z q := by
  refine ⟨fun g hg ↦ h.off g fun h' ↦ hg (hG h'), fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · by_cases hg' : g ∈ G
    · exact h.bound g hg'
    · simpa [h.off g hg'] using hC g hg
  · by_cases hg' : g ∈ G
    · exact (h.join g hg').mono (sup_le_sup (Sp_mono (by exact_mod_cast hG)) le_rfl)
    · exact (join_spoke (by exact_mod_cast hg) (h.off g hg')).mono le_sup_left

theorem tie_zero : tie {0} = ⊥ := by simp [tie]

theorem Good.target (h : Good C G 0 q) (z : ℕ) : Good C G z q := by
  refine ⟨h.off, h.bound, fun g hg ↦ (h.join g hg).mono ?_⟩
  rw [tie_zero, sup_bot_eq]; exact le_sup_left

theorem PStep.extend (h : PStep C G z q q') (hG : G ⊆ G') (hC : ∀ g ∈ G', g ≤ C) :
    PStep C G' z q q' :=
  ⟨h.1.extend hG hC, h.2.1.extend hG hC, h.2.2.imp fun _ hd ↦ ⟨hG hd.1, hd.2⟩⟩

theorem path_extend (h : ReflTransGen (PStep C G 0) q q') (hG : G ⊆ G') (hC : ∀ g ∈ G', g ≤ C)
    (z : ℕ) : ReflTransGen (PStep C G' z) q q' :=
  ReflTransGen.mono (fun _ _ h' ↦ let h'' := h'.extend hG hC
    ⟨h''.1.target z, h''.2.1.target z, h''.2.2⟩) _ _ h

/-- A branch at `x`: the edges of lengths in `B` other than `x` join all of `B`, and `x` is still
attached to 0 by its spoke. -/
structure Branch (C : ℕ) (X : Set ℕ) (B : Finset ℕ) (x : ℕ) (q : ℕ → ℕ) : Prop where
  mem : x ∈ B
  avoid : ∀ y ∈ B, y ∉ X
  pos : ∀ y ∈ B, 1 ≤ y ∧ y ≤ x
  le : x ≤ C
  off : ∀ g ∉ B.erase x, q g = 0
  bound : ∀ g ∈ B, q g + g ≤ C
  join : ∀ y ∈ B, Join (Sp (B.erase x : Finset ℕ) q) y x
  path : ReflTransGen (PStep C B 0) 0 q

namespace Branch

theorem self (h : Branch C X B x q) : q x = 0 := h.off x (by simp)

theorem good (h : Branch C X B x q) : Good C B 0 q := by
  refine ⟨fun g hg ↦ h.off g fun h' ↦ hg (mem_of_mem_erase h'), h.bound, fun g hg ↦ ?_⟩
  refine Join.mono le_sup_left ?_
  exact ((h.join g hg).mono (Sp_mono (by simp))).trans
    (join_spoke (by exact_mod_cast h.mem) h.self)

theorem single (hx : x ∉ X) (h1 : 1 ≤ x) (hC : x ≤ C) : Branch C X {x} x 0 where
  mem := by simp
  avoid := by simpa
  pos := by simpa
  le := hC
  off := by simp
  bound := by simpa
  join := by simp [Join.refl]
  path := .refl

/-- Slide the edge at the attachment to `{y, x + y}`. -/
theorem grow (h : Branch C X B x q) (hy : y ∈ B) (hX : x + y ∉ X) (hC : x + y ≤ C) :
    Branch C X (insert (x + y) B) (x + y) (Function.update q x y) := by
  have hy1 := (h.pos y hy).1
  have hf : x + y ∉ B := fun h' ↦ by have := (h.pos _ h').2; omega
  have he : (insert (x + y) B).erase (x + y) = B := erase_insert hf
  have hxy : x + y ≠ x := by omega
  have hle : ∀ g ∈ insert (x + y) B, g ≤ C := by
    intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · exact hC
    · exact (h.pos g hg).2.trans h.le
  have hoff : ∀ g ∉ B, Function.update q x y g = 0 := fun g hg ↦ by
    rw [Function.update_of_ne (by rintro rfl; exact hg h.mem)]
    exact h.off g fun h' ↦ hg (mem_of_mem_erase h')
  have hbound : ∀ g ∈ insert (x + y) B, Function.update q x y g + g ≤ C := by
    intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · rw [hoff _ hf]; omega
    · by_cases hgx : g = x
      · subst hgx; rw [Function.update_self]; omega
      · rw [Function.update_of_ne hgx]; exact h.bound g hg
  have hsp : Sp (B.erase x : Finset ℕ) q ≤ Sp B (Function.update q x y) := by
    rw [Sp_congr (p' := Function.update q x y)
      (fun d hd ↦ by rw [Function.update_of_ne]; rintro rfl; simp at hd)]
    exact Sp_mono (by simp)
  have hxy' : Join (Sp B (Function.update q x y)) y (x + y) :=
    join_edge (g := x) (by exact_mod_cast h.mem) (by simp) (by omega)
  have hjoin : ∀ g ∈ insert (x + y) B, Join (Sp B (Function.update q x y)) g (x + y) := by
    intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · exact Join.refl _
    · exact ((h.join g hg).mono hsp).trans (((h.join y hy).mono hsp).symm.trans hxy')
  refine ⟨mem_insert_self _ _, ?_, ?_, hC, by rwa [he], hbound, by rwa [he], ?_⟩
  · intro g hg
    rcases mem_insert.1 hg with rfl | hg
    exacts [hX, h.avoid g hg]
  · intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · omega
    · have := h.pos g hg; omega
  · refine (path_extend h.path (subset_insert _ _) hle 0).tail
      ⟨h.good.extend (subset_insert _ _) hle, ⟨?_, hbound, ?_⟩, x,
        mem_insert_of_mem h.mem, fun e he ↦ (Function.update_of_ne he _ _).symm⟩
    · exact fun g hg ↦ hoff g fun h' ↦ hg (mem_insert_of_mem h')
    · intro g hg
      refine Join.mono le_sup_left ?_
      exact ((hjoin g hg).mono (Sp_mono (by simp))).trans
        (join_spoke (by simp) (hoff _ hf))

/-- Attach one branch to another. -/
theorem merge {q₂ : ℕ → ℕ} {x₂ : ℕ} (h : Branch C X B x q) (h₂ : Branch C X B' x₂ q₂)
    (hd : Disjoint B B') (hy : y ∈ B) (hxy : x + y ∈ B') :
    ∃ q', Branch C X (B ∪ B') x₂ q' := by
  classical
  have hB' : ∀ g ∈ B', g ∉ B := fun g hg hg' ↦ Finset.disjoint_left.1 hd hg' hg
  have hy1 := (h.pos y hy).1
  have hxx := (h₂.pos _ hxy).2
  have hle : ∀ g ∈ B ∪ B', g ≤ C := by
    intro g hg
    rcases mem_union.1 hg with hg | hg
    · exact (h.pos g hg).2.trans h.le
    · exact (h₂.pos g hg).2.trans h₂.le
  -- overlay of a state on `B'` over the final state on `B`
  let ov : (ℕ → ℕ) → ℕ → ℕ := fun r g ↦ if g ∈ B then q g else r g
  have ovB : ∀ r, ∀ g ∈ B, ov r g = q g := fun r g hg ↦ ite_eq_left hg
  have ovB' : ∀ r, ∀ g ∈ B', ov r g = r g := fun r g hg ↦ ite_eq_right (hB' g hg)
  have hgood : ∀ r, Good C B' 0 r → Good C (B ∪ B') 0 (ov r) := by
    intro r hr
    refine ⟨fun g hg ↦ ?_, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
    · rw [mem_union, not_or] at hg
      simp only [ov, ite_eq_right hg.1, hr.off g hg.2]
    · rcases mem_union.1 hg with hg | hg
      · rw [ovB r g hg]; exact h.bound g hg
      · rw [ovB' r g hg]; exact hr.bound g hg
    · rcases mem_union.1 hg with hg | hg
      · refine (h.good.join g hg).mono (sup_le_sup ?_ le_rfl)
        rw [Sp_congr (p' := ov r) fun d hd ↦ (ovB r d hd).symm]
        exact Sp_mono (by simp)
      · refine (hr.join g hg).mono (sup_le_sup ?_ le_rfl)
        rw [Sp_congr (p' := ov r) fun d hd ↦ (ovB' r d hd).symm]
        exact Sp_mono (by simp)
  have h0 : ov 0 = q := by
    funext g
    by_cases hg : g ∈ B
    · exact ovB _ g hg
    · simp only [ov, ite_eq_right hg, Pi.zero_apply]
      exact (h.good.off g hg).symm
  have hpath : ReflTransGen (PStep C (B ∪ B') 0) 0 (ov q₂) := by
    refine (path_extend h.path subset_union_left hle 0).trans ?_
    rw [← h0]
    refine ReflTransGen.lift ov (fun r r' hr ↦ ⟨hgood r hr.1, hgood r' hr.2.1, ?_⟩) _ _ h₂.path
    obtain ⟨d, hd, he⟩ := hr.2.2
    refine ⟨d, mem_union_right _ hd, fun e hed ↦ ?_⟩
    simp only [ov, he e hed]
  set q' := Function.update (ov q₂) x y with hq'
  have hxB' : x ∉ B' := fun h' ↦ hB' x h' h.mem
  have hxx₂ : x ≠ x₂ := by omega
  have hx₂B : x₂ ∉ B := hB' _ h₂.mem
  have hoff : ∀ g ∉ (B ∪ B').erase x₂, q' g = 0 := by
    intro g hg
    have hgx : g ≠ x := by
      rintro rfl; exact hg (mem_erase.2 ⟨hxx₂, mem_union_left _ h.mem⟩)
    rw [hq', Function.update_of_ne hgx]
    by_cases hg2 : g = x₂
    · subst hg2; rw [ovB' _ _ h₂.mem]; exact h₂.self
    · have hg' : g ∉ B ∪ B' := fun h' ↦ hg (mem_erase.2 ⟨hg2, h'⟩)
      exact (hgood _ h₂.good).off g hg'
  have hbound : ∀ g ∈ B ∪ B', q' g + g ≤ C := by
    intro g hg
    by_cases hgx : g = x
    · subst hgx
      have := h₂.le
      rw [hq', Function.update_self]; omega
    · rw [hq', Function.update_of_ne hgx]; exact (hgood _ h₂.good).bound g hg
  have hs1 : Sp (B.erase x : Finset ℕ) q ≤ Sp ((B ∪ B').erase x₂ : Finset ℕ) q' := by
    rw [Sp_congr (p' := q') fun d hd ↦ ?_]
    · refine Sp_mono fun d hd ↦ ?_
      simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff, mem_union] at hd ⊢
      exact ⟨Or.inl hd.1, by rintro rfl; exact hx₂B hd.1⟩
    · simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hd
      rw [hq', Function.update_of_ne hd.2, ovB _ _ hd.1]
  have hs2 : Sp (B'.erase x₂ : Finset ℕ) q₂ ≤ Sp ((B ∪ B').erase x₂ : Finset ℕ) q' := by
    rw [Sp_congr (p' := q') fun d hd ↦ ?_]
    · refine Sp_mono fun d hd ↦ ?_
      simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff, mem_union] at hd ⊢
      exact ⟨Or.inr hd.1, hd.2⟩
    · simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hd
      rw [hq', Function.update_of_ne (by rintro rfl; exact hxB' hd.1), ovB' _ _ hd.1]
  have hyx : Join (Sp ((B ∪ B').erase x₂ : Finset ℕ) q') y (x + y) :=
    join_edge (g := x) (by simp [h.mem, hxx₂]) (by simp [hq']) (by omega)
  have hjoin : ∀ g ∈ B ∪ B', Join (Sp ((B ∪ B').erase x₂ : Finset ℕ) q') g x₂ := by
    intro g hg
    rcases mem_union.1 hg with hg | hg
    · exact ((h.join g hg).mono hs1).trans (((h.join y hy).mono hs1).symm.trans
        (hyx.trans ((h₂.join _ hxy).mono hs2)))
    · exact (h₂.join g hg).mono hs2
  refine ⟨q', mem_union_right _ h₂.mem, ?_, ?_, h₂.le, hoff, hbound, hjoin, ?_⟩
  · intro g hg
    rcases mem_union.1 hg with hg | hg
    exacts [h.avoid g hg, h₂.avoid g hg]
  · intro g hg
    rcases mem_union.1 hg with hg | hg
    · have := h.pos g hg; omega
    · exact h₂.pos g hg
  · refine hpath.tail ⟨hgood _ h₂.good, ⟨?_, hbound, ?_⟩, x, mem_union_left _ h.mem,
      fun e he ↦ (Function.update_of_ne he _ _).symm⟩
    · exact fun g hg ↦ hoff g fun h' ↦ hg (mem_of_mem_erase h')
    · intro g hg
      refine Join.mono le_sup_left ?_
      refine ((hjoin g hg).mono (Sp_mono (by simp))).trans (join_spoke (by simp [h₂.mem]) ?_)
      exact hoff _ (by simp)

end Branch

end LittleGrasshopper.Sliding
