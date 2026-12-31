/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# Forests as independent sets of vectors

A label `x` is the basis vector `δ x` and an edge of length `d` with lower endpoint `q` is
`vec d q = δ (q + d) - δ q`. Two labels are in one tree of a forest exactly when the difference of
their vectors is in the span of the edges.
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

/-- The space of rational combinations of labels. -/
abbrev V := ℕ →₀ ℚ

/-- The basis vector of a label. -/
def δ (x : ℕ) : V := Finsupp.single x 1

/-- The edge of length `d` with lower endpoint `q`. -/
def vec (d q : ℕ) : V := δ (q + d) - δ q

/-- The span of the edges with lengths in `D` at the positions `p`. -/
def Sp (D : Set ℕ) (p : ℕ → ℕ) : Submodule ℚ V := span ℚ ((fun d ↦ vec d (p d)) '' D)

/-- Two labels are joined modulo a subspace. -/
def Join (L : Submodule ℚ V) (x y : ℕ) : Prop := δ x - δ y ∈ L

theorem Join.refl {L : Submodule ℚ V} (x : ℕ) : Join L x x := by simp [Join]

theorem Join.symm {L : Submodule ℚ V} {x y : ℕ} (h : Join L x y) : Join L y x := by
  unfold Join at *; rw [← neg_sub]; exact L.neg_mem h

theorem join_comm {L : Submodule ℚ V} {x y : ℕ} : Join L x y ↔ Join L y x := ⟨.symm, .symm⟩

theorem Join.trans {L : Submodule ℚ V} {x y z : ℕ} (h : Join L x y) (h' : Join L y z) :
    Join L x z := by
  unfold Join at *; rw [← sub_add_sub_cancel _ (δ y)]; exact L.add_mem h h'

theorem Join.mono {L L' : Submodule ℚ V} (hL : L ≤ L') {x y : ℕ} (h : Join L x y) : Join L' x y :=
  hL h

theorem vec_mem_iff {L : Submodule ℚ V} {d q : ℕ} : vec d q ∈ L ↔ Join L (q + d) q := Iff.rfl

theorem vec_mem_Sp {D : Set ℕ} {p : ℕ → ℕ} {d : ℕ} (hd : d ∈ D) : vec d (p d) ∈ Sp D p :=
  subset_span ⟨d, hd, rfl⟩

theorem Sp_le {D : Set ℕ} {p : ℕ → ℕ} {L : Submodule ℚ V} (h : ∀ d ∈ D, vec d (p d) ∈ L) :
    Sp D p ≤ L := by
  rw [Sp, span_le]; rintro _ ⟨d, hd, rfl⟩; exact h d hd

theorem Sp_mono {D D' : Set ℕ} {p : ℕ → ℕ} (h : D ⊆ D') : Sp D p ≤ Sp D' p :=
  span_mono (Set.image_mono h)

theorem Sp_congr {D : Set ℕ} {p p' : ℕ → ℕ} (h : ∀ d ∈ D, p d = p' d) : Sp D p = Sp D p' := by
  unfold Sp; congr 1; exact Set.image_congr fun d hd ↦ by simp only [h d hd]

theorem Sp_insert {D : Set ℕ} {p : ℕ → ℕ} {d : ℕ} :
    Sp (insert d D) p = Sp D p ⊔ span ℚ {vec d (p d)} := by
  rw [Sp, Set.image_insert_eq, span_insert, sup_comm, Sp]

theorem Sp_union {D D' : Set ℕ} {p : ℕ → ℕ} : Sp (D ∪ D') p = Sp D p ⊔ Sp D' p := by
  rw [Sp, Set.image_union, span_union, Sp, Sp]

theorem Sp_empty {p : ℕ → ℕ} : Sp ∅ p = ⊥ := by simp [Sp]

/-! ### Subspaces spanned by differences -/

/-- A subspace spanned by differences of labels. -/
def Graphic (L : Submodule ℚ V) : Prop :=
  ∃ S : Set (ℕ × ℕ), L = span ℚ ((fun e ↦ δ e.1 - δ e.2) '' S)

theorem graphic_bot : Graphic ⊥ := ⟨∅, by simp⟩

theorem graphic_Sp (D : Set ℕ) (p : ℕ → ℕ) : Graphic (Sp D p) :=
  ⟨(fun d ↦ (p d + d, p d)) '' D, by rw [Set.image_image]; rfl⟩

theorem graphic_pair (x y : ℕ) : Graphic (span ℚ {δ x - δ y}) := ⟨{(x, y)}, by simp⟩

theorem Graphic.sup {L L' : Submodule ℚ V} (h : Graphic L) (h' : Graphic L') :
    Graphic (L ⊔ L') := by
  obtain ⟨S, rfl⟩ := h
  obtain ⟨S', rfl⟩ := h'
  exact ⟨S ∪ S', by rw [Set.image_union, span_union]⟩

/-- Labels `z ∈ X` all joined to 0. -/
def tie (X : Set ℕ) : Submodule ℚ V := span ℚ ((fun z ↦ δ z - δ 0) '' X)

theorem graphic_tie (X : Set ℕ) : Graphic (tie X) :=
  ⟨(fun z ↦ (z, 0)) '' X, by rw [Set.image_image]; rfl⟩

theorem join_tie {X : Set ℕ} {z : ℕ} (hz : z ∈ X) : Join (tie X) z 0 := subset_span ⟨z, hz, rfl⟩

theorem tie_le {X : Set ℕ} {L : Submodule ℚ V} (h : ∀ z ∈ X, Join L z 0) : tie X ≤ L := by
  rw [tie, span_le]; rintro _ ⟨z, hz, rfl⟩; exact h z hz

/-- A functional constant on the vertices satisfying a predicate. -/
def ind (P : ℕ → Prop) : V →ₗ[ℚ] ℚ :=
  open scoped Classical in Finsupp.lsum ℚ fun y ↦ if P y then LinearMap.id else 0

open scoped Classical in
@[simp] theorem ind_δ (P : ℕ → Prop) (y : ℕ) : ind P (δ y) = if P y then 1 else 0 := by
  unfold ind δ
  rw [Finsupp.lsum_single]
  split_ifs <;> simp

/-- The indicator of a union of classes vanishes on the subspace. -/
theorem ind_eq_zero {L : Submodule ℚ V} (hL : Graphic L) {P : ℕ → Prop}
    (hP : ∀ x y, Join L x y → P x → P y) {v : V} (hv : v ∈ L) : ind P v = 0 := by
  classical
  obtain ⟨S, rfl⟩ := hL
  suffices h : span ℚ ((fun e : ℕ × ℕ ↦ δ e.1 - δ e.2) '' S) ≤ LinearMap.ker (ind P) from h hv
  rw [span_le]
  rintro _ ⟨e, he, rfl⟩
  have hj : Join (span ℚ ((fun e : ℕ × ℕ ↦ δ e.1 - δ e.2) '' S)) e.1 e.2 :=
    subset_span ⟨e, he, rfl⟩
  have : P e.1 ↔ P e.2 := ⟨hP _ _ hj, hP _ _ hj.symm⟩
  simp [this]

/-- If a set of labels is closed under `L` and under the ends of the generators of `L'`, then it is
closed under `L ⊔ L'`. -/
theorem closed_of_join {L : Submodule ℚ V} (hL : Graphic L) {P : ℕ → Prop}
    (hP : ∀ S : Set (ℕ × ℕ), L = span ℚ ((fun e ↦ δ e.1 - δ e.2) '' S) →
      ∀ e ∈ S, P e.1 ↔ P e.2) {x y : ℕ} (h : Join L x y) (hx : P x) : P y := by
  classical
  obtain ⟨S, hS⟩ := hL
  have : L ≤ LinearMap.ker (ind P) := by
    rw [hS, span_le]; rintro _ ⟨e, he, rfl⟩; simp [hP S hS e he]
  have h0 : ind P (δ x - δ y) = 0 := this h
  by_contra hy
  simp [hx, hy] at h0

/-- Separation by a functional. -/
theorem not_join_of_ind {L : Submodule ℚ V} {P : ℕ → Prop} (h : L ≤ LinearMap.ker (ind P))
    {x y : ℕ} (hx : P x) (hy : ¬ P y) : ¬ Join L x y := by
  classical
  intro hj
  have h0 : ind P (δ x - δ y) = 0 := h hj
  simp [hx, hy] at h0

theorem le_ker_ind {L : Submodule ℚ V} (hL : Graphic L) (x : ℕ) :
    L ≤ LinearMap.ker (ind (Join L x)) := fun _ hv ↦
  ind_eq_zero hL (fun _ _ h h' ↦ h'.trans h) hv

theorem pair_le_ker {P : ℕ → Prop} {a b : ℕ} (h : P a ↔ P b) :
    span ℚ {δ a - δ b} ≤ LinearMap.ker (ind P) := by
  classical
  rw [span_le, Set.singleton_subset_iff]
  simp [h]

/-- The classes after adding one pair. -/
theorem join_sup_pair {L : Submodule ℚ V} (hL : Graphic L) {a b x y : ℕ}
    (h : Join (L ⊔ span ℚ {δ a - δ b}) x y) :
    Join L x y ∨ (Join L x a ∧ Join L b y) ∨ (Join L x b ∧ Join L a y) := by
  by_contra! hc
  obtain ⟨h1, h2, h3⟩ := hc
  by_cases ha : Join L x a
  · by_cases hb : Join L x b
    · exact not_join_of_ind (sup_le (le_ker_ind hL x) (pair_le_ker (by simp [ha, hb])))
        (Join.refl x) h1 h
    · refine not_join_of_ind (P := fun v ↦ Join L x v ∨ Join L b v) (sup_le ?_ (pair_le_ker ?_))
        (Or.inl (Join.refl x)) (not_or.2 ⟨h1, h2 ha⟩) h
      · exact fun v hv ↦ ind_eq_zero hL (fun u w huw ↦ Or.imp (·.trans huw) (·.trans huw)) hv
      · simp [ha, Join.refl]
  · by_cases hb : Join L x b
    · refine not_join_of_ind (P := fun v ↦ Join L x v ∨ Join L a v) (sup_le ?_ (pair_le_ker ?_))
        (Or.inl (Join.refl x)) (not_or.2 ⟨h1, h3 hb⟩) h
      · exact fun v hv ↦ ind_eq_zero hL (fun u w huw ↦ Or.imp (·.trans huw) (·.trans huw)) hv
      · simp [hb, Join.refl]
    · exact not_join_of_ind (sup_le (le_ker_ind hL x) (pair_le_ker (by simp [ha, hb])))
        (Join.refl x) h1 h

/-- If the class of `x` contains no label of `X` and not 0, then tying `X` to 0 does not change
it. -/
theorem join_sup_tie {L : Submodule ℚ V} (hL : Graphic L) {X : Set ℕ} {x y : ℕ}
    (h0 : ¬ Join L x 0) (hX : ∀ z ∈ X, ¬ Join L x z) (h : Join (L ⊔ tie X) x y) : Join L x y := by
  classical
  by_contra hy
  refine not_join_of_ind (sup_le (le_ker_ind hL x) ?_) (Join.refl x) hy h
  rw [tie, span_le]
  rintro _ ⟨z, hz, rfl⟩
  simp [h0, hX z hz]

/-- The span of the vectors of a set of labels. -/
def Lab (W : Set ℕ) : Submodule ℚ V := span ℚ (δ '' W)

theorem δ_mem_Lab {W : Set ℕ} {x : ℕ} (h : x ∈ W) : δ x ∈ Lab W := subset_span ⟨x, h, rfl⟩

theorem Lab_le {W : Set ℕ} {L : Submodule ℚ V} (h : ∀ x ∈ W, δ x ∈ L) : Lab W ≤ L := by
  rw [Lab, span_le]; rintro _ ⟨x, hx, rfl⟩; exact h x hx

theorem Lab_mono {W W' : Set ℕ} (h : W ⊆ W') : Lab W ≤ Lab W' := span_mono (Set.image_mono h)

/-- A label in the span of a graph and some labels is joined to one of them. -/
theorem exists_join_of_mem {L : Submodule ℚ V} (hL : Graphic L) {W : Set ℕ} {x : ℕ}
    (h : δ x ∈ L ⊔ Lab W) : ∃ w ∈ W, Join L x w := by
  classical
  by_contra! hc
  have : L ⊔ Lab W ≤ LinearMap.ker (ind (Join L x)) := by
    refine sup_le (le_ker_ind hL x) ?_
    rw [Lab, span_le]
    rintro _ ⟨w, hw, rfl⟩
    simp [hc w hw]
  have h0 : ind (Join L x) (δ x) = 0 := this h
  simp [Join.refl] at h0

theorem mem_of_join {L : Submodule ℚ V} {W : Set ℕ} {x w : ℕ} (hw : w ∈ W) (h : Join L x w) :
    δ x ∈ L ⊔ Lab W := by
  rw [← sub_add_cancel (δ x) (δ w)]
  exact add_mem (mem_sup_left h) (mem_sup_right (δ_mem_Lab hw))

end LittleGrasshopper.Sliding
