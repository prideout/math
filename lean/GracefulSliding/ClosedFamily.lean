/-
Copyright (c) 2027 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Bridge

/-!
# Certifying a closed family in the slide graph

A box specifies a list of allowed positions at each length. To rule out a slide of length
`d`, it suffices to follow paths from the two proposed endpoints to a common vertex without
using `d`. We use the parent length at each label as a hint for finding such paths.
No enumeration of the trees in a box is needed.
-/

open Finset SimpleGraph

namespace LittleGrasshopper.Sliding

variable {N : ℕ} {p q : ℕ → ℕ}

/-- On any length other than the exchanged one, a slide preserves the lower endpoint. -/
theorem Slide.positions (hp : Tree N p) (hq : Tree N q) (hs : Slide (gr N p) (gr N q)) :
    ∃ d ∈ Icc 1 N, ∀ e ∈ Icc 1 N, e ≠ d → p e = q e := by
  obtain ⟨_, a, ha, _, _, _, h⟩ := hs
  refine ⟨length a, mem_Icc.mpr (length_mem ha), fun e he hne ↦ ?_⟩
  obtain ⟨he1, heN⟩ := mem_Icc.mp he
  have hedge := (mem_gr he1 (hp.bound' he1 heN) _).2 rfl
  have hsame : ∀ g ∈ (gr N p).edgeSet, length g = e → g ∈ (gr N q).edgeSet := by
    intro g hg hlen
    rw [h]
    exact .inr ⟨hg, fun heq ↦ hne (hlen.symm.trans (congrArg length heq))⟩
  have hpair := (mem_gr he1 (hq.bound' he1 heN) _).1
    ⟨hsame _ hedge.1 hedge.2, hedge.2⟩
  rw [Sym2.eq_iff] at hpair
  simp only [Fin.ext_iff] at hpair
  omega

/-- Two distinct trees given by position vectors are adjacent only if the vectors
differ on at most one of the lengths. -/
theorem positions_of_adj (hp : Tree N p) (hq : Tree N q)
    (ha : (slideGraph N).Adj ⟨gr N p, hp.isGraceful⟩ ⟨gr N q, hq.isGraceful⟩) :
    ∃ d ∈ Icc 1 N, ∀ e ∈ Icc 1 N, e ≠ d → p e = q e := by
  rw [slideGraph, fromRel_adj] at ha
  rcases ha.2 with h | h
  · exact Slide.positions hp hq h
  · obtain ⟨d, hd, he⟩ := Slide.positions hq hp h
    exact ⟨d, hd, fun e h1 h2 ↦ (he e h1 h2).symm⟩

namespace ClosedFamily

/-- Only `places` defines the box. The other two fields are proof hints. -/
structure Box where
  places : ℕ → List ℕ
  token : ℕ → ℕ
  child : ℕ → ℕ

def Fits (N : ℕ) (A : Box) (p : ℕ → ℕ) : Prop :=
  ∀ d ∈ Icc 1 N, p d ∈ A.places d

def InFamily (N : ℕ) (F : List Box) (p : ℕ → ℕ) : Prop :=
  ∃ A ∈ F, Fits N A p

variable {A : Box} {F : List Box} {d v t fuel : ℕ}

/-- Follow at most `fuel` edges to `t`, checking every choice of parent. Never
use the forbidden length `d`. Setting `d = 0` allows every length. -/
def reaches (N : ℕ) (A : Box) (d t : ℕ) : ℕ → ℕ → Bool
  | 0, v => v == t
  | k + 1, v =>
    v == t ||
    let e := A.token v
    decide (1 ≤ e ∧ e ≤ N ∧ e ≠ d) && (A.places e).all fun i ↦
      if v == i then reaches N A d t k (i + e)
      else v == i + e && reaches N A d t k i

theorem reaches_sound (h : Fits N A p) (hr : reaches N A d t fuel v = true) :
    Join (Sp ((Icc 1 N).erase d : Finset ℕ) p) v t := by
  induction fuel generalizing v with
  | zero =>
    simp only [reaches, beq_iff_eq] at hr
    exact hr ▸ Join.refl v
  | succ k ih =>
    rw [reaches, Bool.or_eq_true, beq_iff_eq] at hr
    rcases hr with rfl | hr
    · exact .refl _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hr
    have hd : A.token v ∈ Icc 1 N := mem_Icc.mpr ⟨h1, h2⟩
    have edge := vec_mem_iff.mp (vec_mem_Sp (p := p) (D := ((Icc 1 N).erase d : Finset ℕ))
      (mem_coe.mpr (mem_erase.mpr ⟨h3, hd⟩)))
    specialize h4 _ (h _ hd)
    split at h4
    · rename_i hv
      rw [beq_iff_eq] at hv
      rw [hv]
      exact edge.symm.trans (ih h4)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h4
      obtain ⟨hv, h5⟩ := h4
      rw [hv]
      exact edge.trans (ih h5)

def sameSide (N fuel : ℕ) (A : Box) (d i : ℕ) : Bool :=
  let both := fun t ↦ reaches N A d t fuel i && reaches N A d t fuel (i + d)
  both 0 || both (A.child d)

/-- The new endpoints would already be joined after cutting the edge. -/
theorem cannot_slide (hp : Fits N A p) (hq : Tree N q) (hd : d ∈ Icc 1 N)
    (he : ∀ e ∈ Icc 1 N, e ≠ d → p e = q e) :
    sameSide N fuel A d (q d) ≠ true := by
  intro hs
  apply hq.not_mem_erase hd
  rw [← Sp_congr (p := p) (p' := q) (D := ((Icc 1 N).erase d : Finset ℕ))
    (fun e h ↦ he e (mem_of_mem_erase (mem_coe.mp h)) (mem_erase.mp (mem_coe.mp h)).1)]
  simp only [sameSide, Bool.or_eq_true, Bool.and_eq_true] at hs
  rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    exact (reaches_sound hp h₂).trans (reaches_sound hp h₁).symm

def lengths (N : ℕ) := (List.range N).map Nat.succ

theorem mem_lengths {e : ℕ} : e ∈ lengths N ↔ e ∈ Icc 1 N := by
  simp only [lengths, List.mem_map, List.mem_range, mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · exact fun _ ↦ ⟨e - 1, by omega, by omega⟩

/-- This box, or another box allowing all choices outside `d`, accepts position `i`. -/
def accepts (N : ℕ) (F : List Box) (A : Box) (d i : ℕ) : Bool :=
  (A.places d).contains i || F.any fun B ↦
    (B.places d).contains i && (lengths N).all fun e ↦
      e == d || (A.places e).all (B.places e).contains

def closed (N fuel : ℕ) (F : List Box) : Bool :=
  F.all fun A ↦ (lengths N).all fun d ↦ (List.range (N + 1 - d)).all fun i ↦
    sameSide N fuel A d i || accepts N F A d i

theorem stays (hc : closed N fuel F = true) (hp : InFamily N F p) (hq : Tree N q)
    (hd : d ∈ Icc 1 N) (he : ∀ e ∈ Icc 1 N, e ≠ d → p e = q e) :
    InFamily N F q := by
  obtain ⟨A, hA, h⟩ := hp
  simp only [closed, List.all_eq_true, mem_lengths, List.mem_range, Bool.or_eq_true] at hc
  have hb := hq.bound' (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have ha := (hc A hA d hd (q d) (by omega)).resolve_left (cannot_slide h hq hd he)
  simp only [accepts, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true,
    List.all_eq_true, mem_lengths, beq_iff_eq] at ha
  rcases ha with ha | ⟨B, hB, h₁, h₂⟩
  · refine ⟨A, hA, fun e hmem ↦ ?_⟩
    by_cases hed : e = d
    · rwa [hed]
    · rw [← he e hmem hed]; exact h e hmem
  · refine ⟨B, hB, fun e hmem ↦ ?_⟩
    by_cases hed : e = d
    · rwa [hed]
    · rw [← he e hmem hed]; exact (h₂ e hmem |>.resolve_left hed) _ (h _ hmem)

def first (A : Box) (d : ℕ) : ℕ := (A.places d).headD 0

def starts (N fuel : ℕ) (A : Box) : Bool :=
  ((lengths N).all fun d ↦
    (A.places d).contains (first A d) && decide (first A d + d ≤ N)) &&
  (List.range (N + 1)).all (reaches N A 0 0 fuel)

theorem starts_sound (h : starts N fuel A = true) : Fits N A (first A) ∧ Tree N (first A) := by
  simp only [starts, Bool.and_eq_true, List.all_eq_true, mem_lengths, List.contains_iff_mem,
    decide_eq_true_eq, List.mem_range] at h
  have hf : Fits N A (first A) := fun d hd ↦ (h.1 d hd).1
  refine ⟨hf, tree_of_join (fun d h₁ h₂ ↦ (h.1 d (mem_Icc.mpr ⟨h₁, h₂⟩)).2) fun x hx ↦ ?_⟩
  exact (reaches_sound hf (h.2 x (by omega))).mono (Sp_mono (by simp))

/-- A certificate of disconnection. -/
theorem disconnected (hc : closed N fuel F = true) (hA : A ∈ F) (hs : starts N fuel A = true)
    (hN : 1 ≤ N) (h0 : ∀ B ∈ F, 0 ∉ B.places 1) : ¬ (slideGraph N).Connected := by
  intro hcon
  obtain ⟨hf, ht⟩ := starts_sound hs
  have walk : ∀ (S T : {G : SimpleGraph (Fin (N + 1)) // IsGraceful G}),
      (slideGraph N).Walk S T → ∀ p q, Tree N p → Tree N q → gr N p = S.val →
        gr N q = T.val → InFamily N F p → InFamily N F q := by
    intro S T W
    induction W with
    | @nil S =>
      intro p q hp hq hpS hqS h
      obtain ⟨B, hB, hb⟩ := h
      refine ⟨B, hB, fun d hd ↦ ?_⟩
      obtain ⟨h1, h2⟩ := mem_Icc.mp hd
      have hedge := (mem_gr h1 (hp.bound' h1 h2) _).2 rfl
      rw [hpS, ← hqS] at hedge
      have hpair := (mem_gr h1 (hq.bound' h1 h2) _).1 hedge
      rw [Sym2.eq_iff] at hpair
      simp only [Fin.ext_iff] at hpair
      have : q d = p d := by omega
      rw [this]; exact hb d hd
    | @cons S U T h _ ih =>
      intro p q hp hq hpS hqT hF
      obtain ⟨u, hu, huU⟩ := U.property.exists_tree
      have hp' : (⟨gr N p, hp.isGraceful⟩ : {G // IsGraceful G}) = S := Subtype.ext hpS
      have hu' : (⟨gr N u, hu.isGraceful⟩ : {G // IsGraceful G}) = U := Subtype.ext huU
      have hadj := positions_of_adj hp hu (by rwa [hp', hu'])
      obtain ⟨d, hd, he⟩ := hadj
      exact ih u q hu hq huU hqT (stays hc hF hu hd he)
  obtain ⟨W⟩ := hcon.preconnected ⟨gr N (first A), ht.isGraceful⟩ ⟨gr N 0, tree_zero.isGraceful⟩
  obtain ⟨B, hB, hb⟩ := walk _ _ W _ _ ht tree_zero rfl rfl ⟨A, hA, hf⟩
  exact h0 B hB (hb 1 (mem_Icc.mpr ⟨le_rfl, hN⟩))

end ClosedFamily
end LittleGrasshopper.Sliding
