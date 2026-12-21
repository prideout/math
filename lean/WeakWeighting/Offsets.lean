/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import WeakWeighting.Disjoint

/-!
# Weak weightings with vertex offsets

Theorem 2 of Note 0010. With arbitrary real offsets on the vertices, lists of more than `r`
reals always suffice (`offsets_family`): by Lemma 2 a minimal failing family is pairwise
disjoint, so an edge meeting one of its members meets at most `r` of them and can be labeled
last. Lists of `r` reals can fail (`offsets_sharp`): a star of `r + 1` edges, with offsets that
make the pendant edge picked out by the label of the central edge monochromatic.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.WeakWeighting

open Hypergraph123

section Family

variable {V E : Type} [DecidableEq V] [Fintype E] {F : E → Finset V}

/-- **Theorem 2**, upper bound, for an indexed family. -/
theorem offsets_family {r : ℕ} (inj : Function.Injective F) (hr : 2 ≤ r)
    (size : ∀ e, #(F e) = r) (notIso : ∀ e, ∃ f, Inc F e f) (b : V → ℝ) (L : E → Finset ℝ)
    (hL : ∀ e, r < #(L e)) : Feas (fun e x ↦ Good F b x e) L univ := by
  classical
  by_contra fail
  obtain ⟨R, -, fail, hmin⟩ := exists_minimal fail
  have disj := pairwise_disjoint_of_minimal inj (by omega) size b L
    (fun e ↦ by have := hL e; omega) fail hmin
  obtain ⟨e, he⟩ : R.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    apply fail
    choose x hx using fun e ↦ card_pos.mp (by have := hL e; omega : 0 < #(L e))
    exact ⟨x, hx, by simp⟩
  obtain ⟨f, hf⟩ := notIso e
  apply fail
  refine label_last (good_dependsOn F b) (good_oneBad_of_inc F inj size b) f ?_ ?_
  · calc #{e' ∈ R | f ∈ vars F e'} ≤ #{e' ∈ R | (F e' ∩ F f).Nonempty} := by
          refine card_le_card fun e' he' ↦ ?_
          simp only [mem_filter, mem_vars] at he' ⊢
          exact ⟨he'.1, he'.2.2⟩
      _ ≤ #(F f) := card_meet_le F R disj f
      _ = r := size f
      _ < #(L f) := hL f
  · exact hmin _ (filter_ssubset.mpr ⟨e, he, by simpa using hf⟩)

end Family

section Star

variable (r : ℕ)

/-- The vertices of the star: `inl i` on the central edge, `inr (i, k)` fresh. -/
abbrev StarVertex := Fin r ⊕ (Fin r × Fin (r - 1))

/-- The central edge (`none`) and the pendant edges (`some i`). -/
def star : Option (Fin r) → Finset (StarVertex r)
  | none => univ.image Sum.inl
  | some i => insert (Sum.inl i) (univ.image fun k ↦ Sum.inr (i, k))

variable {r}

theorem card_star (hr : 1 ≤ r) (o : Option (Fin r)) : #(star r o) = r := by
  cases o with
  | none => simp [star, card_image_of_injective _ Sum.inl_injective]
  | some i =>
    rw [star, card_insert_of_notMem (by simp), card_image_of_injective _
      (fun k k' h ↦ by simpa using h), card_univ, Fintype.card_fin]
    omega

theorem star_injective (hr : 2 ≤ r) : Function.Injective (star r) := by
  have key (i : Fin r) : star r none ≠ star r (some i) := by
    obtain ⟨j, hj⟩ : ∃ j : Fin r, j ≠ i := by
      by_cases h : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h' ↦ by simp [Fin.ext_iff] at h'; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h' ↦ h (by simp [Fin.ext_iff] at h'; omega)⟩
    intro h
    have : Sum.inl j ∈ star r (some i) := h ▸ by simp [star]
    simp [star, hj] at this
  rintro (_ | i) (_ | i') h
  · rfl
  · exact absurd h (key i')
  · exact absurd h.symm (key i)
  · have : Sum.inl i ∈ star r (some i') := h ▸ by simp [star]
    simp only [star, mem_insert, Sum.inl.injEq, mem_image, mem_univ, true_and, reduceCtorEq,
      exists_false, or_false] at this
    rw [this]

theorem inc_star (hr : 1 ≤ r) (o : Option (Fin r)) : ∃ o', Inc (star r) o o' := by
  cases o with
  | none => exact ⟨some ⟨0, hr⟩, by simp, Sum.inl ⟨0, hr⟩, by simp [star]⟩
  | some i => exact ⟨none, by simp, Sum.inl i, by simp [star]⟩

theorem incidentSum_star_inl (y : Option (Fin r) → ℝ) (j : Fin r) :
    incidentSum (star r) y (Sum.inl j) = y none + y (some j) := by
  rw [incidentSum, Fintype.sum_option]
  simp [star]

theorem incidentSum_star_inr (y : Option (Fin r) → ℝ) (j : Fin r) (k : Fin (r - 1)) :
    incidentSum (star r) y (Sum.inr (j, k)) = y (some j) := by
  rw [incidentSum, Fintype.sum_option]
  simp [star]

/-- The offsets of the star: `0` on the central edge, `i + 1` on the fresh vertices of the
`i`-th pendant edge. -/
def starOffset : StarVertex r → ℝ
  | Sum.inl _ => 0
  | Sum.inr (i, _) => (i : ℝ) + 1

/-- The common list `{1, …, r}`. -/
def starList (r : ℕ) : Finset ℝ := univ.image fun i : Fin r ↦ (i : ℝ) + 1

theorem card_starList : #(starList r) = r := by
  rw [starList, card_image_of_injective _ fun i j h ↦ by simpa [Fin.ext_iff] using h, card_univ,
    Fintype.card_fin]

/-- Whatever the label `j + 1` of the central edge, the `j`-th pendant edge is monochromatic. -/
theorem star_fails (y : Option (Fin r) → ℝ) (hy : ∀ o, y o ∈ starList r) :
    ∃ o, ¬ Good (star r) starOffset y o := by
  obtain ⟨j, -, hj⟩ := mem_image.mp (hy none)
  refine ⟨some j, ?_⟩
  have key : ∀ v ∈ star r (some j),
      starOffset v + incidentSum (star r) y v = y none + y (some j) := by
    intro v hv
    simp only [star, mem_insert, mem_image, mem_univ, true_and] at hv
    rcases hv with rfl | ⟨k, rfl⟩
    · simp [starOffset, incidentSum_star_inl]
    · simp [starOffset, incidentSum_star_inr, ← hj]
  rintro ⟨u, hu, v, hv, huv⟩
  exact huv ((key u hu).trans (key v hv).symm)

/-- **Theorem 2**, lower bound: with vertex offsets, lists of `r` reals can fail. -/
theorem offsets_sharp (hr : 2 ≤ r) :
    ∃ (α : Type) (_ : Fintype α) (H : Hypergraph α), (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) ∧
      ∃ (b : α → ℝ) (L : H.edgeSet → Finset ℝ), (∀ e, #(L e) = r) ∧
        ¬ ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
          ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, b u + color H x u ≠ b v + color H x v :=
  ⟨StarVertex r, inferInstance, ofFamily (star r), uniform_ofFamily _ (card_star (by omega)),
    notIsolated_ofFamily _ (star_injective hr) (inc_star (by omega)), starOffset,
    fun _ ↦ starList r, fun _ ↦ card_starList,
    fails_ofFamily _ (star_injective hr) starOffset (fun _ ↦ starList r) star_fails⟩

end Star

end LittleGrasshopper.WeakWeighting
