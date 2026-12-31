/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Forest
import GracefulSliding.Targets

/-!
# Lifting an exchange to slides

Two graceful trees that agree except at the lengths 1 and `d`, and that contain almost all the short
spokes, are connected by slides.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

/-- A gracefully labeled tree on `[0, N]`, given by the lower endpoints of its edges. -/
def Tree (N : ℕ) (T : ℕ → ℕ) : Prop := Rooted N {0} (Icc 1 N) T

/-- One slide, or a change outside the lengths `1, …, N`. -/
def SStep (N : ℕ) (T T' : ℕ → ℕ) : Prop :=
  Tree N T ∧ Tree N T' ∧ ∃ d, ∀ e ∈ Icc 1 N, e ≠ d → T e = T' e

/-- Connected by slides. -/
def Linked (N : ℕ) : (ℕ → ℕ) → (ℕ → ℕ) → Prop := ReflTransGen (SStep N)

variable {N : ℕ} {T T' : ℕ → ℕ}

theorem SStep.symm (h : SStep N T T') : SStep N T' T :=
  ⟨h.2.1, h.1, h.2.2.imp fun _ hd e he hne ↦ (hd e he hne).symm⟩

theorem Linked.symm (h : Linked N T T') : Linked N T' T := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ReflTransGen.head h.symm ih

theorem Linked.trans {T'' : ℕ → ℕ} (h : Linked N T T') (h' : Linked N T' T'') : Linked N T T'' :=
  ReflTransGen.trans h h'

theorem tree_of_join (hb : ∀ d, 1 ≤ d → d ≤ N → T d + d ≤ N)
    (h : ∀ x ≤ N, Join (Sp (Icc 1 N : Finset ℕ) T) x 0) : Tree N T := by
  refine rooted_of_card (R := {0}) (fun d hd ↦ ?_) (by simp) (by simp) fun x hx ↦ ?_
  · rw [mem_Icc] at hd; exact ⟨hd.1, hb d hd.1 hd.2⟩
  · exact mem_of_join (by simp) (h x hx)

theorem Tree.join (h : Tree N T) {x : ℕ} (hx : x ≤ N) :
    Join (Sp (Icc 1 N : Finset ℕ) T) x 0 := by
  obtain ⟨w, hw, h'⟩ := h.exists_root hx
  rwa [Set.mem_singleton_iff.1 hw] at h'

theorem Tree.bound' (h : Tree N T) {d : ℕ} (h1 : 1 ≤ d) (hd : d ≤ N) : T d + d ≤ N :=
  (h.bound d (by simp; omega)).2

/-- `q` on `G` and `T` elsewhere. -/
def ov (G : Finset ℕ) (q T : ℕ → ℕ) : ℕ → ℕ := fun g ↦ if g ∈ G then q g else T g

theorem ov_mem {G : Finset ℕ} {q T : ℕ → ℕ} {g : ℕ} (h : g ∈ G) : ov G q T g = q g :=
  ite_eq_left h

theorem ov_notMem {G : Finset ℕ} {q T : ℕ → ℕ} {g : ℕ} (h : g ∉ G) : ov G q T g = T g :=
  ite_eq_right h

theorem Sp_ov_le {G D : Finset ℕ} {q T : ℕ → ℕ} :
    Sp (D \ G : Finset ℕ) T ≤ Sp D (ov G q T) := by
  rw [Sp_congr (p' := ov G q T) fun d hd ↦ (ov_notMem (by simpa using (mem_sdiff.1 hd).2)).symm]
  exact Sp_mono (by simp)

theorem Sp_ov_le' {G D : Finset ℕ} {q T : ℕ → ℕ} (h : G ⊆ D) : Sp G q ≤ Sp D (ov G q T) := by
  rw [Sp_congr (p' := ov G q T) fun d hd ↦ (ov_mem hd).symm]
  exact Sp_mono (by exact_mod_cast h)

/-- A forest containing the spokes `G` is spanned by its other edges and these spokes. -/
theorem Sp_le_tie {G D : Finset ℕ} {T : ℕ → ℕ} (h0 : ∀ g ∈ G, T g = 0) :
    Sp D T ≤ Sp (D \ G : Finset ℕ) T ⊔ tie G := by
  refine Sp_le fun d hd ↦ ?_
  by_cases hg : d ∈ G
  · refine mem_sup_right ?_
    rw [h0 d hg, vec_mem_iff, zero_add]
    exact join_tie (by exact_mod_cast hg)
  · exact mem_sup_left (vec_mem_Sp (by simpa using ⟨hd, hg⟩))

theorem tree_ov {C z : ℕ} {G : Finset ℕ} {q : ℕ → ℕ} (hT : Tree N T)
    (hG : ∀ g ∈ G, 1 ≤ g ∧ g < C) (hC : C ≤ N) (h0 : ∀ g ∈ G, T g = 0)
    (hz : Join (Sp (Icc 1 N \ G : Finset ℕ) T) z 0) (hq : Good C G z q) : Tree N (ov G q T) := by
  have hGN : G ⊆ Icc 1 N := fun g hg ↦ by have := hG g hg; rw [mem_Icc]; omega
  refine tree_of_join (fun d h1 hd ↦ ?_) fun x hx ↦ (hT.join hx).mono ?_
  · by_cases hg : d ∈ G
    · rw [ov_mem hg]; exact (hq.bound d hg).trans hC
    · rw [ov_notMem hg]; exact hT.bound' h1 hd
  · refine (Sp_le_tie h0).trans (sup_le Sp_ov_le (tie_le fun g hg ↦ (hq.join g hg).mono ?_))
    refine sup_le (Sp_ov_le' hGN) (tie_le fun y hy ↦ ?_)
    rw [Set.mem_singleton_iff.1 hy]
    exact hz.mono Sp_ov_le

/-- Carry the preparation out in a tree. -/
theorem transfer {C z : ℕ} {G : Finset ℕ} {q : ℕ → ℕ} (hT : Tree N T)
    (hG : ∀ g ∈ G, 1 ≤ g ∧ g < C) (hC : C ≤ N) (h0 : ∀ g ∈ G, T g = 0)
    (hz : Join (Sp (Icc 1 N \ G : Finset ℕ) T) z 0) (hq : ReflTransGen (PStep C G z) 0 q) :
    Linked N T (ov G q T) := by
  have h : Linked N (ov G 0 T) (ov G q T) := by
    refine ReflTransGen.lift (fun q ↦ ov G q T) (fun r r' hr ↦ ?_) _ _ hq
    refine ⟨tree_ov hT hG hC h0 hz hr.1, tree_ov hT hG hC h0 hz hr.2.1, ?_⟩
    obtain ⟨d, -, hd⟩ := hr.2.2
    refine ⟨d, fun e _ he ↦ ?_⟩
    simp only [ov, hd e he]
  have he : ov G 0 T = T := by
    funext g
    by_cases hg : g ∈ G
    · rw [ov_mem hg, h0 g hg]; rfl
    · exact ov_notMem hg
  rwa [he] at h

theorem good_of_path {C z : ℕ} {G : Finset ℕ} {q : ℕ → ℕ} (hG : ∀ g ∈ G, 1 ≤ g ∧ g < C)
    (h : ReflTransGen (PStep C G z) 0 q) : Good C G z q := by
  rcases ReflTransGen.cases_tail h with h | ⟨r, -, hr⟩
  · subst h
    exact ⟨by simp, fun g hg ↦ by have := hG g hg; simp; omega,
      fun g hg ↦ (join_spoke (by exact_mod_cast hg) rfl).mono le_sup_left⟩
  · exact hr.2.1

/-- The path from `v` to 0 uses at most one spoke, so a single label needs protection. -/
theorem exists_protect (D : Finset ℕ) (p : ℕ → ℕ) (v : ℕ) :
    ∃ i, ∀ G : Finset ℕ, i ∉ G → (∀ g ∈ G, p g = 0) → Join (Sp D p) v 0 →
      Join (Sp (D \ G : Finset ℕ) p) v 0 := by
  classical
  by_cases hv : Join (Sp D p) v 0
  swap
  · exact ⟨0, fun _ _ _ h ↦ absurd h hv⟩
  set S := D.filter (p · = 0) with hS
  have h1 : Join (Sp (D \ S : Finset ℕ) p ⊔ tie S) v 0 :=
    hv.mono (Sp_le_tie fun g hg ↦ (mem_filter.1 hg).2)
  have h2 : Join (Sp (D \ S : Finset ℕ) p) v 0 ∨
      ∃ i ∈ S, Join (Sp (D \ S : Finset ℕ) p) v i := by
    by_contra! hc
    exact hc.1 (join_sup_tie (graphic_Sp _ _) hc.1 (fun z hz ↦ hc.2 z (by exact_mod_cast hz)) h1)
  have hsub : ∀ G : Finset ℕ, (∀ g ∈ G, p g = 0) → D \ S ⊆ D \ G := by
    intro G hG x hx
    rw [mem_sdiff] at hx ⊢
    exact ⟨hx.1, fun hxG ↦ hx.2 (mem_filter.2 ⟨hx.1, hG x hxG⟩)⟩
  rcases h2 with h2 | ⟨i, hi, h2⟩
  · exact ⟨0, fun G _ hG _ ↦ h2.mono (Sp_mono (by exact_mod_cast hsub G hG))⟩
  · refine ⟨i, fun G hiG hG _ ↦ (h2.mono (Sp_mono (by exact_mod_cast hsub G hG))).trans ?_⟩
    have hi' := mem_filter.1 hi
    exact join_spoke (by simpa using ⟨hi'.1, hiG⟩) hi'.2

/-- Away from the tree of 0, the spokes are not used. -/
theorem join_sdiff {D G : Finset ℕ} {p : ℕ → ℕ} {v w : ℕ} (hG : G ⊆ D) (h0 : ∀ g ∈ G, p g = 0)
    (hv : ¬ Join (Sp D p) v 0) (h : Join (Sp D p) v w) :
    Join (Sp (D \ G : Finset ℕ) p) v w := by
  have hle : Sp (D \ G : Finset ℕ) p ≤ Sp D p := Sp_mono (by simp)
  refine join_sup_tie (X := G) (graphic_Sp _ _) (fun h' ↦ hv (h'.mono hle)) (fun z hz h' ↦ hv ?_)
    (h.mono (Sp_le_tie h0))
  exact (h'.mono hle).trans (join_spoke (by exact_mod_cast hG hz) (h0 z hz))

/-- The final position is a tree. We write `K` for the common edges, `Km` for those among them that
are not moved, and `{a, h}` for the edge that changes. -/
theorem final_join {L K Km : Submodule ℚ V} {G : Finset ℕ} {a h za zc : ℕ} (hKm : Km ≤ L)
    (hK : K ≤ Km ⊔ tie G) (hG : ∀ g ∈ G, Join (L ⊔ tie {za, zc}) g 0) (hzz : Join L za zc)
    (hah : Join L a h) (hc : za = 0 ∨ zc = 0 ∨ (Join Km za a ∧ Join Km h 0)) :
    K ≤ L ∧ Join L za 0 ∧ Join L zc 0 := by
  have h1 : Join L za 0 := by
    rcases hc with rfl | rfl | ⟨h1, h2⟩
    · exact Join.refl 0
    · exact hzz
    · exact (h1.mono hKm).trans (hah.trans (h2.mono hKm))
  have h2 : Join L zc 0 := hzz.symm.trans h1
  refine ⟨hK.trans (sup_le hKm (tie_le fun g hg ↦ ?_)), h1, h2⟩
  have h3 := hG g hg
  rwa [sup_eq_left.2 (tie_le (by rintro z (rfl | rfl) <;> assumption))] at h3

end LittleGrasshopper.Sliding
