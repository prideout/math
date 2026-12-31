/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Linear

/-!
# Rooted forests

`Rooted N W D p` says that the edges of the lengths in `D` at the positions `p` form a forest on
`[0, N]` in which every tree meets `W`. A forest can be recognized by counting its edges together
with labels representing all its trees (`rooted_of_card`).
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

/-- An acyclic choice of edges of the lengths `D` such that every tree meets `W`. -/
structure Rooted (N : ℕ) (W : Set ℕ) (D : Finset ℕ) (p : ℕ → ℕ) : Prop where
  bound : ∀ d ∈ D, 1 ≤ d ∧ p d + d ≤ N
  indep : LinearIndepOn ℚ (fun d ↦ vec d (p d)) (D : Set ℕ)
  top : ∀ x ≤ N, δ x ∈ Sp D p ⊔ Lab W

variable {N : ℕ} {W : Set ℕ} {D : Finset ℕ} {p : ℕ → ℕ}

theorem linearIndependent_δ : LinearIndependent ℚ δ := by
  have := (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)).linearIndependent
  rwa [Finsupp.coe_basisSingleOne] at this

theorem finrank_Lab (R : Finset ℕ) : Module.finrank ℚ (Lab (R : Set ℕ)) = #R := by
  classical
  have h : LinearIndependent ℚ fun r : R ↦ δ r :=
    linearIndependent_δ.comp _ Subtype.val_injective
  have := finrank_span_eq_card h
  rw [Fintype.card_coe] at this
  rw [← this, Lab]
  have he : Set.range (fun r : R ↦ δ r) = δ '' (R : Set ℕ) := by ext v; simp
  rw [he]

/-- Edges and labels in one family. -/
def fam (p : ℕ → ℕ) : ℕ ⊕ ℕ → V := Sum.elim (fun d ↦ vec d (p d)) δ

theorem span_fam (D W : Set ℕ) (p : ℕ → ℕ) :
    span ℚ (fam p '' (Sum.inl '' D ∪ Sum.inr '' W)) = Sp D p ⊔ Lab W := by
  rw [Set.image_union, span_union, Set.image_image, Set.image_image]; rfl

theorem vec_mem_Lab {d q : ℕ} (h : q + d ≤ N) : vec d q ∈ Lab (Set.Iic N) :=
  sub_mem (δ_mem_Lab h) (δ_mem_Lab (by simp; omega))

theorem Sp_le_Lab (h : ∀ d ∈ D, 1 ≤ d ∧ p d + d ≤ N) : Sp D p ≤ Lab (Set.Iic N) :=
  Sp_le fun d hd ↦ vec_mem_Lab (h d hd).2

theorem finrank_Lab_Iic : Module.finrank ℚ (Lab (Set.Iic N)) = N + 1 := by
  have := finrank_Lab (Finset.Iic N)
  rwa [Finset.coe_Iic, Nat.card_Iic] at this

/-- The basic counting argument, for edges and labels together. -/
theorem indep_of_card {R : Finset ℕ} (hc : #D + #R ≤ N + 1)
    (ht : ∀ x ≤ N, δ x ∈ Sp D p ⊔ Lab (R : Set ℕ)) :
    LinearIndepOn ℚ (fam p) (Sum.inl '' (D : Set ℕ) ∪ Sum.inr '' (R : Set ℕ)) := by
  classical
  set S : Finset (ℕ ⊕ ℕ) := D.image Sum.inl ∪ R.image Sum.inr with hS
  have hSc : (S : Set (ℕ ⊕ ℕ)) = Sum.inl '' (D : Set ℕ) ∪ Sum.inr '' (R : Set ℕ) := by simp [hS]
  have hcard : #S = #D + #R := by
    rw [hS, card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective]
    simp [Finset.disjoint_left]
  rw [← hSc]
  change LinearIndependent ℚ fun i : S ↦ fam p i
  rw [linearIndependent_iff_card_le_finrank_span, Fintype.card_coe, hcard]
  refine hc.trans ?_
  have hr : Set.range (fun i : S ↦ fam p i) = fam p '' S := by ext; simp
  rw [Set.finrank, hr, hSc, span_fam, ← finrank_Lab_Iic]
  have : FiniteDimensional ℚ ↥(Sp D p ⊔ Lab (R : Set ℕ)) := by
    rw [← span_fam, ← hSc]
    exact FiniteDimensional.span_of_finite ℚ ((finite_toSet S).image _)
  exact Submodule.finrank_mono (Lab_le ht)

theorem rooted_of_card {R : Finset ℕ} (hb : ∀ d ∈ D, 1 ≤ d ∧ p d + d ≤ N) (hR : ↑R ⊆ W)
    (hc : #D + #R ≤ N + 1) (ht : ∀ x ≤ N, δ x ∈ Sp D p ⊔ Lab (R : Set ℕ)) :
    Rooted N W D p := by
  refine ⟨hb, ?_, fun x hx ↦ sup_le_sup le_rfl (Lab_mono hR) (ht x hx)⟩
  have h := (indep_of_card hc ht).mono Set.subset_union_left
  exact LinearIndepOn.comp_of_image (v := fam p) (f := Sum.inl) h Sum.inl_injective.injOn

namespace Rooted

theorem congr {p' : ℕ → ℕ} (h : Rooted N W D p) (hp : ∀ d ∈ D, p d = p' d) : Rooted N W D p' := by
  refine ⟨fun d hd ↦ hp d hd ▸ h.bound d hd, ?_, fun x hx ↦ ?_⟩
  · exact h.indep.congr fun d hd ↦ by simp only [hp d hd]
  · rw [← Sp_congr (p := p) (by simpa using hp)]; exact h.top x hx

theorem mono {W' : Set ℕ} (h : Rooted N W D p) (hW : W ⊆ W') : Rooted N W' D p :=
  ⟨h.bound, h.indep, fun x hx ↦ sup_le_sup le_rfl (Lab_mono hW) (h.top x hx)⟩

theorem exists_root (h : Rooted N W D p) {x : ℕ} (hx : x ≤ N) : ∃ w ∈ W, Join (Sp D p) x w :=
  exists_join_of_mem (graphic_Sp _ _) (h.top x hx)

theorem insert {d q : ℕ} (h : Rooted N W D p) (hd : d ∉ D) (h1 : 1 ≤ d) (hq : q + d ≤ N)
    (hn : ¬ Join (Sp D p) (q + d) q) : Rooted N W (insert d D) (Function.update p d q) := by
  have hp : ∀ e ∈ D, p e = Function.update p d q e := fun e he ↦ by
    rw [Function.update_of_ne]; rintro rfl; exact hd he
  have h' := h.congr hp
  refine ⟨fun e he ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rcases mem_insert.1 he with rfl | he
    · simp [h1, hq]
    · exact h'.bound e he
  · rw [coe_insert, linearIndepOn_insert (by simpa using hd)]
    refine ⟨h'.indep, ?_⟩
    rw [Function.update_self]
    rwa [Sp_congr (p' := Function.update p d q) (by simpa using hp)] at hn
  · exact sup_le_sup (Sp_mono (by simp)) le_rfl (h'.top x hx)

theorem erase {d : ℕ} (h : Rooted N W D p) (hd : d ∈ D)
    (hm : vec d (p d) ∈ Sp (D.erase d) p ⊔ Lab W) : Rooted N W (D.erase d) p := by
  refine ⟨fun e he ↦ h.bound e (mem_of_mem_erase he), h.indep.mono (by simp), fun x hx ↦ ?_⟩
  refine sup_le (Sp_le fun e he ↦ ?_) le_sup_right (h.top x hx)
  by_cases hed : e = d
  · subst hed; exact hm
  · exact mem_sup_left (vec_mem_Sp (by simpa [hed] using he))

theorem not_mem_erase {d : ℕ} (h : Rooted N W D p) (hd : d ∈ D) :
    ¬ Join (Sp (D.erase d) p) (p d + d) (p d) := by
  have h' := h.indep
  rw [← insert_erase hd, coe_insert, linearIndepOn_insert (by simp)] at h'
  exact h'.2

/-- Representatives of the trees, all in `W`. -/
theorem exists_reps (h : Rooted N W D p) (hW : ∀ w ∈ W, w ≤ N) :
    ∃ R : Finset ℕ, ↑R ⊆ W ∧ #D + #R = N + 1 ∧ (∀ x ≤ N, δ x ∈ Sp D p ⊔ Lab (R : Set ℕ)) := by
  classical
  have h1 : LinearIndepOn ℚ (fam p) (Sum.inl '' (D : Set ℕ)) :=
    LinearIndepOn.image_of_comp Sum.inl (fam p) h.indep
  obtain ⟨b, hb, hDb, hs, hi⟩ := exists_linearIndepOn_extension h1
    (Set.subset_union_left (t := Sum.inr '' W))
  have hbf : b.Finite := by
    refine Set.Finite.subset ((D.finite_toSet.image _).union (((Set.finite_Iic N).subset
      fun w hw ↦ hW w hw).image _)) hb
  set R : Finset ℕ := hbf.toFinset.preimage Sum.inr Sum.inr_injective.injOn with hR
  have hRW : (R : Set ℕ) ⊆ W := by
    intro r hr
    have : Sum.inr r ∈ b := by simpa [hR] using hr
    simpa using hb this
  have hbe : b = Sum.inl '' (D : Set ℕ) ∪ Sum.inr '' (R : Set ℕ) := by
    ext x
    constructor
    · intro hx
      rcases hb hx with h' | ⟨r, -, rfl⟩
      · exact Or.inl h'
      · exact Or.inr ⟨r, by simpa [hR] using hx, rfl⟩
    · rintro (hx | ⟨r, hr, rfl⟩)
      · exact hDb hx
      · simpa [hR] using hr
  have ht : ∀ x ≤ N, δ x ∈ Sp D p ⊔ Lab (R : Set ℕ) := by
    intro x hx
    have h2 := h.top x hx
    rw [← span_fam] at h2 ⊢
    rw [← hbe]
    exact span_le.2 hs h2
  refine ⟨R, hRW, ?_, ht⟩
  have hsp : span ℚ (fam p '' b) = Lab (Set.Iic N) := by
    rw [hbe, span_fam]
    exact le_antisymm (sup_le (Sp_le_Lab h.bound) (Lab_mono fun r hr ↦ hW r (hRW hr)))
      (Lab_le ht)
  have hcard : hbf.toFinset.card = #D + #R := by
    have : hbf.toFinset = D.image Sum.inl ∪ R.image Sum.inr := by
      apply Finset.coe_injective; simp [hbe]
    rw [this, card_union_of_disjoint, card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ Sum.inr_injective]
    simp [Finset.disjoint_left]
  have hfin := finrank_span_eq_card (R := ℚ) (b := fun i : hbf.toFinset ↦ fam p i)
    (by simpa [LinearIndepOn] using (show LinearIndepOn ℚ (fam p) (hbf.toFinset : Set _) by
      simpa using hi))
  have he : Set.range (fun i : hbf.toFinset ↦ fam p i) = fam p '' b := by ext v; simp
  rw [he, hsp, finrank_Lab_Iic, Fintype.card_coe] at hfin
  omega

end Rooted

/-- A vector in the span of an independent family that needs no index of `T` one at a time also
does without all of `T`. -/
theorem mem_span_sdiff {ι : Type*} {f : ι → V} {S T : Set ι} (hS : LinearIndepOn ℚ f S) {v : V}
    (hv : v ∈ span ℚ (f '' S)) (hT : ∀ i ∈ T, v ∈ span ℚ (f '' (S \ {i}))) :
    v ∈ span ℚ (f '' (S \ T)) := by
  rw [Finsupp.mem_span_image_iff_linearCombination ℚ] at hv ⊢
  obtain ⟨l, hl, rfl⟩ := hv
  refine ⟨l, ?_, rfl⟩
  rw [Finsupp.mem_supported] at hl ⊢
  refine fun i hi ↦ ⟨hl hi, fun hiT ↦ ?_⟩
  obtain ⟨l', hl', he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 (hT i hiT)
  have : l' = l := linearIndepOn_iffₛ.1 hS l'
    (Finsupp.supported_mono Set.sdiff_subset hl') l ((Finsupp.mem_supported _ _).2 hl) he
  subst this
  exact ((Finsupp.mem_supported _ _).1 hl' hi).2 rfl

end LittleGrasshopper.Sliding
