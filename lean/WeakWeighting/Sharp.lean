/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import WeakWeighting.Basic

/-!
# The twin 6-cycle

Theorem 1 of Note 0010 is sharp: for every `r ≥ 2` there is an `r`-uniform hypergraph with no
isolated edge that has no weak weighting with all labels from a common set of at most two reals
(`twinCycle_sharp`).

Take a 6-cycle and replace three alternate vertices by `r - 1` twins each. The edge `(i, true)`
holds the twins `W i` and the vertex `inl (i + 1)`; it is monochromatic as soon as the edges
`(i, false)` and `(i + 1, false)` get the same label. So the three edges `(i, false)` need three
distinct labels.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.WeakWeighting

open Hypergraph123

variable {r : ℕ}

/-- The vertices: `inl i` are the remaining cycle vertices, `inr (i, k)` the twins `W i`. -/
abbrev TwinVertex (r : ℕ) := Fin 3 ⊕ (Fin 3 × Fin (r - 1))

/-- The twins `W i`. -/
def twins (r : ℕ) (i : Fin 3) : Finset (TwinVertex r) := univ.image fun k ↦ Sum.inr (i, k)

/-- The edges: `(i, false)` is `{inl i} ∪ W i` and `(i, true)` is `W i ∪ {inl (i + 1)}`. -/
def twinCycle (r : ℕ) : Fin 3 × Bool → Finset (TwinVertex r)
  | (i, false) => insert (Sum.inl i) (twins r i)
  | (i, true) => insert (Sum.inl (i + 1)) (twins r i)

@[simp] theorem inl_mem_twinCycle (j : Fin 3) (e : Fin 3 × Bool) :
    Sum.inl j ∈ twinCycle r e ↔ j = if e.2 then e.1 + 1 else e.1 := by
  obtain ⟨i, _ | _⟩ := e <;> simp [twinCycle, twins]

@[simp] theorem inr_mem_twinCycle (j : Fin 3) (k : Fin (r - 1)) (e : Fin 3 × Bool) :
    Sum.inr (j, k) ∈ twinCycle r e ↔ j = e.1 := by
  obtain ⟨i, _ | _⟩ := e <;> simp [twinCycle, twins, eq_comm]

theorem card_twinCycle (hr : 1 ≤ r) (e : Fin 3 × Bool) : #(twinCycle r e) = r := by
  have h (j : Fin 3) (i : Fin 3) : #(insert (Sum.inl j) (twins r i)) = r := by
    rw [card_insert_of_notMem (by simp [twins]), twins, card_image_of_injective _
      (fun k k' h ↦ by simpa using h), card_univ, Fintype.card_fin]
    omega
  obtain ⟨i, _ | _⟩ := e
  · exact h _ _
  · exact h _ _

theorem twinCycle_injective (hr : 2 ≤ r) : Function.Injective (twinCycle r) := by
  have succ_ne : ∀ i : Fin 3, i + 1 ≠ i := by decide
  intro e e' h
  have h1 : e.1 = e'.1 := by
    have : Sum.inr (e.1, ⟨0, by omega⟩) ∈ twinCycle r e' := h ▸ by simp
    simpa [eq_comm] using this
  have h2 : e.2 = e'.2 := by
    obtain ⟨i, b⟩ := e
    obtain ⟨i', b'⟩ := e'
    simp only at h1
    subst h1
    have : Sum.inl (if b then i + 1 else i) ∈ twinCycle r (i, b') := h ▸ by simp
    cases b <;> cases b' <;> simp only [inl_mem_twinCycle, ite_true, ite_false,
      Bool.false_eq_true] at this
    · rfl
    · exact absurd this (succ_ne i).symm
    · exact absurd this (succ_ne i)
    · rfl
  exact Prod.ext h1 h2

theorem inc_twinCycle (hr : 2 ≤ r) (e : Fin 3 × Bool) : ∃ e', Inc (twinCycle r) e e' :=
  ⟨(e.1, !e.2), by obtain ⟨i, _ | _⟩ := e <;> simp,
    Sum.inr (e.1, ⟨0, by omega⟩), by simp⟩

theorem incidentSum_twin (y : Fin 3 × Bool → ℝ) (i : Fin 3) (k : Fin (r - 1)) :
    incidentSum (twinCycle r) y (Sum.inr (i, k)) = y (i, false) + y (i, true) := by
  rw [incidentSum, Fintype.sum_prod_type]
  simp [add_comm]

theorem incidentSum_succ (y : Fin 3 × Bool → ℝ) (i : Fin 3) :
    incidentSum (twinCycle r) y (Sum.inl (i + 1)) = y (i + 1, false) + y (i, true) := by
  rw [incidentSum, Fintype.sum_prod_type]
  simp [sum_add_distrib, add_comm]

/-- The edge `(i, true)` separates its vertices only if `(i, false)` and `(i + 1, false)` have
different labels. -/
theorem ne_of_good (y : Fin 3 × Bool → ℝ) (i : Fin 3)
    (h : Good (twinCycle r) (fun _ ↦ 0) y (i, true)) : y (i, false) ≠ y (i + 1, false) := by
  intro heq
  obtain ⟨u, hu, v, hv, huv⟩ := h
  have key : ∀ w ∈ twinCycle r (i, true),
      incidentSum (twinCycle r) y w = y (i, false) + y (i, true) := by
    intro w hw
    simp only [twinCycle, twins, mem_insert, mem_image, mem_univ, true_and] at hw
    rcases hw with rfl | ⟨k, rfl⟩
    · rw [incidentSum_succ, heq]
    · exact incidentSum_twin y i k
  simp only [zero_add] at huv
  exact huv ((key u hu).trans (key v hv).symm)

/-- No common set of at most two reals gives a weak weighting of the twin 6-cycle. -/
theorem twinCycle_fails (T : Finset ℝ) (hT : #T ≤ 2) (y : Fin 3 × Bool → ℝ)
    (hy : ∀ e, y e ∈ T) : ∃ e, ¬ Good (twinCycle r) (fun _ ↦ 0) y e := by
  by_contra! h
  have h0 : y (0, false) ≠ y (1, false) := ne_of_good y 0 (h _)
  have h1 : y (1, false) ≠ y (2, false) := ne_of_good y 1 (h _)
  have h2 : y (2, false) ≠ y (0, false) := ne_of_good y 2 (h _)
  have sub : ({y (0, false), y (1, false), y (2, false)} : Finset ℝ) ⊆ T := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact hy _
  have card : #({y (0, false), y (1, false), y (2, false)} : Finset ℝ) = 3 := by
    rw [card_insert_of_notMem, card_pair h1]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨h0, Ne.symm h2⟩
  have := card_le_card sub
  omega

/-- **Theorem 1 is sharp.** For every `r ≥ 2` there is an `r`-uniform hypergraph with no
isolated edge that has no weak weighting from any common set of at most two reals. -/
theorem twinCycle_sharp (hr : 2 ≤ r) :
    ∃ (α : Type) (_ : Fintype α) (H : Hypergraph α), (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) ∧
      ∀ T : Finset ℝ, #T ≤ 2 → ¬ ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ T) ∧
        ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v := by
  refine ⟨TwinVertex r, inferInstance, ofFamily (twinCycle r),
    uniform_ofFamily _ (card_twinCycle (by omega)),
    notIsolated_ofFamily _ (twinCycle_injective hr) (inc_twinCycle hr), ?_⟩
  rintro T hT ⟨x, hx, hg⟩
  refine fails_ofFamily _ (twinCycle_injective hr) (fun _ ↦ 0) (fun _ ↦ T)
    (twinCycle_fails T hT) ⟨x, hx, fun e he ↦ ?_⟩
  simpa using hg e he

end LittleGrasshopper.WeakWeighting
