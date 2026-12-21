/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import WeakWeighting.Basic

/-!
# A four-uniform obstruction

Theorem 3 of Note 0010, lower bound: for every `r ≥ 4` there is an `r`-uniform hypergraph with
no isolated edge and lists of three reals with no weak weighting from them (`signed_sharp`).

The variable edges `A, B, C, D` (`inl 0, …, inl 3`) have the lists `{0, 1, 2}` and
`{0, -1, -2}`. There is a vertex for each of the nine words `A, B, C, D, AD, BD, BC, ABC, ACD`,
and the variable edge of a letter consists of the four words that contain it. The test edge of a
word (`inr w`) consists of the word and three fresh vertices, with the list `{1, 2, 3}`; it is
monochromatic exactly when the labels of the letters of the word sum to `0`. Every edge is padded
with `r - 4` fresh vertices.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.WeakWeighting

open Hypergraph123

/-- The letters of the nine words `A, B, C, D, AD, BD, BC, ABC, ACD`. -/
def letters : Fin 9 → Finset (Fin 4)
  | 0 => {0}
  | 1 => {1}
  | 2 => {2}
  | 3 => {3}
  | 4 => {0, 3}
  | 5 => {1, 3}
  | 6 => {1, 2}
  | 7 => {0, 1, 2}
  | 8 => {0, 2, 3}

/-- The variable edges `inl X` and the test edges `inr w`. -/
abbrev GadgetEdge := Fin 4 ⊕ Fin 9

variable {r : ℕ}

/-- The vertices: words, three fresh vertices per test edge, and `r - 4` padding vertices per
edge. -/
abbrev GadgetVertex (r : ℕ) := Fin 9 ⊕ ((Fin 9 × Fin 3) ⊕ (GadgetEdge × Fin (r - 4)))

/-- The padding vertices of edge `e`. -/
def pad (r : ℕ) (e : GadgetEdge) : Finset (GadgetVertex r) :=
  univ.image fun k ↦ Sum.inr (Sum.inr (e, k))

/-- The edges of the gadget. -/
def gadget (r : ℕ) : GadgetEdge → Finset (GadgetVertex r)
  | Sum.inl X => (univ.filter (X ∈ letters ·)).image Sum.inl ∪ pad r (Sum.inl X)
  | Sum.inr w =>
    insert (Sum.inl w) ((univ.image fun k ↦ Sum.inr (Sum.inl (w, k))) ∪ pad r (Sum.inr w))

@[simp] theorem word_mem_gadget (w : Fin 9) (e : GadgetEdge) :
    (Sum.inl w : GadgetVertex r) ∈ gadget r e ↔ e = Sum.inr w ∨ ∃ X ∈ letters w, e = Sum.inl X := by
  cases e <;> simp [gadget, pad, eq_comm]

@[simp] theorem fresh_mem_gadget (w : Fin 9) (k : Fin 3) (e : GadgetEdge) :
    (Sum.inr (Sum.inl (w, k)) : GadgetVertex r) ∈ gadget r e ↔ e = Sum.inr w := by
  cases e <;> simp [gadget, pad, eq_comm]

@[simp] theorem pad_mem_gadget (e' : GadgetEdge) (k : Fin (r - 4)) (e : GadgetEdge) :
    (Sum.inr (Sum.inr (e', k)) : GadgetVertex r) ∈ gadget r e ↔ e = e' := by
  cases e <;> simp [gadget, pad, eq_comm]

theorem card_pad (e : GadgetEdge) : #(pad r e) = r - 4 := by
  rw [pad, card_image_of_injective _ fun k k' h ↦ by simpa using h, card_univ, Fintype.card_fin]

theorem card_gadget (hr : 4 ≤ r) (e : GadgetEdge) : #(gadget r e) = r := by
  cases e with
  | inl X =>
    have h4 : ∀ X : Fin 4, #(univ.filter (X ∈ letters ·)) = 4 := by decide
    rw [gadget, card_union_of_disjoint (by simp [pad, disjoint_left]),
      card_image_of_injective _ Sum.inl_injective, h4, card_pad]
    omega
  | inr w =>
    rw [gadget, card_insert_of_notMem (by simp [pad]),
      card_union_of_disjoint (by simp [pad, disjoint_left]),
      card_image_of_injective _ fun k k' h ↦ by simpa using h, card_univ, Fintype.card_fin,
      card_pad]
    omega

theorem gadget_injective : Function.Injective (gadget r) := by
  have single : ∀ X : Fin 4, letters (Fin.castLE (by norm_num) X) = {X} := by decide
  intro e e' h
  cases e with
  | inr w =>
    have : (Sum.inr (Sum.inl (w, 0)) : GadgetVertex r) ∈ gadget r e' := h ▸ by simp
    exact ((fresh_mem_gadget w 0 e').mp this).symm
  | inl X =>
    cases e' with
    | inr w' =>
      have : (Sum.inr (Sum.inl (w', 0)) : GadgetVertex r) ∈ gadget r (Sum.inl X) := h ▸ by simp
      simp at this
    | inl Y =>
      have : (Sum.inl (Fin.castLE (by norm_num) X) : GadgetVertex r) ∈ gadget r (Sum.inl Y) :=
        h ▸ by simp [single]
      have hYX : Y = X := by simpa [single] using this
      rw [hYX]

theorem inc_gadget (e : GadgetEdge) : ∃ e', Inc (gadget r) e e' := by
  have single : ∀ X : Fin 4, letters (Fin.castLE (by norm_num) X) = {X} := by decide
  have some : ∀ w : Fin 9, ∃ X, X ∈ letters w := by decide
  cases e with
  | inl X =>
    exact ⟨Sum.inr (Fin.castLE (by norm_num) X), by simp,
      Sum.inl (Fin.castLE (by norm_num) X), by simp [single]⟩
  | inr w =>
    obtain ⟨X, hX⟩ := some w
    exact ⟨Sum.inl X, by simp, Sum.inl w, by simp [hX]⟩

theorem incidentSum_word (y : GadgetEdge → ℝ) (w : Fin 9) :
    incidentSum (gadget r) y (Sum.inl w) = (∑ X ∈ letters w, y (Sum.inl X)) + y (Sum.inr w) := by
  rw [incidentSum, Fintype.sum_sum_type]
  simp

theorem incidentSum_single (y : GadgetEdge → ℝ) (e : GadgetEdge) (v : GadgetVertex r)
    (h : ∀ e', v ∈ gadget r e' ↔ e' = e) : incidentSum (gadget r) y v = y e := by
  rw [incidentSum, sum_eq_single e]
  · simp [h]
  · intro e' _ he'
    simp [h, he']
  · simp

/-- A test edge separates its vertices only if the labels of its letters do not sum to `0`. -/
theorem sum_ne_zero_of_good (y : GadgetEdge → ℝ) (w : Fin 9)
    (h : Good (gadget r) (fun _ ↦ 0) y (Sum.inr w)) : ∑ X ∈ letters w, y (Sum.inl X) ≠ 0 := by
  intro hz
  obtain ⟨u, hu, v, hv, huv⟩ := h
  have key : ∀ t ∈ gadget r (Sum.inr w), incidentSum (gadget r) y t = y (Sum.inr w) := by
    intro t ht
    simp only [gadget, pad, mem_insert, mem_union, mem_image, mem_univ, true_and] at ht
    rcases ht with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [incidentSum_word, hz, zero_add]
    · exact incidentSum_single y _ _ fun e' ↦ by simp
    · exact incidentSum_single y _ _ fun e' ↦ by simp
  simp only [zero_add] at huv
  exact huv ((key u hu).trans (key v hv).symm)

/-- The lists: `{0, 1, 2}` on `A, B`, `{0, -1, -2}` on `C, D` and `{1, 2, 3}` on test edges. -/
def gadgetList : GadgetEdge → Finset ℝ
  | Sum.inl X => if X.val < 2 then {0, 1, 2} else {0, -1, -2}
  | Sum.inr _ => {1, 2, 3}

theorem card_gadgetList (e : GadgetEdge) : #(gadgetList e) = 3 := by
  rcases e with X | w
  · simp only [gadgetList]
    split <;> norm_num
  · simp only [gadgetList]
    norm_num

/-- All `81` labelings of `A, B, C, D` fail some test edge. -/
theorem gadget_fails (y : GadgetEdge → ℝ) (hy : ∀ e, y e ∈ gadgetList e) :
    ∃ e, ¬ Good (gadget r) (fun _ ↦ 0) y e := by
  by_contra! h
  have t := fun w ↦ sum_ne_zero_of_good y w (h (Sum.inr w))
  have t0 := t 0
  have t1 := t 1
  have t2 := t 2
  have t3 := t 3
  have t4 := t 4
  have t5 := t 5
  have t6 := t 6
  have t7 := t 7
  have t8 := t 8
  simp only [letters] at t0 t1 t2 t3 t4 t5 t6 t7 t8
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  have ha := hy (Sum.inl 0)
  have hb := hy (Sum.inl 1)
  have hc := hy (Sum.inl 2)
  have hd := hy (Sum.inl 3)
  simp only [gadgetList] at ha hb hc hd
  norm_num at ha hb hc hd
  clear t h hy
  generalize y (Sum.inl 0) = a at *
  generalize y (Sum.inl 1) = b at *
  generalize y (Sum.inl 2) = c at *
  generalize y (Sum.inl 3) = d at *
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    norm_num at *

/-- **Theorem 3**, lower bound: for every `r ≥ 4`, lists of three reals can fail. -/
theorem signed_sharp (hr : 4 ≤ r) :
    ∃ (α : Type) (_ : Fintype α) (H : Hypergraph α), (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) ∧
      ∃ L : H.edgeSet → Finset ℝ, (∀ e, #(L e) = 3) ∧
        ¬ ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
          ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v := by
  refine ⟨GadgetVertex r, inferInstance, ofFamily (gadget r),
    uniform_ofFamily _ (card_gadget hr), notIsolated_ofFamily _ gadget_injective inc_gadget,
    fun e ↦ gadgetList ((Equiv.ofBijective _ (toEdge_bijective _ gadget_injective)).symm e),
    fun e ↦ card_gadgetList _, ?_⟩
  rintro ⟨x, hx, hg⟩
  refine fails_ofFamily _ gadget_injective (fun _ ↦ 0) gadgetList gadget_fails
    ⟨x, hx, fun e he ↦ ?_⟩
  simpa using hg e he

end LittleGrasshopper.WeakWeighting
