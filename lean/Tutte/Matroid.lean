/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rank functions and their Tutte polynomials

A matroid on a finite ground set `E ⊆ α` is described here by a rank function
`r : Finset α → ℕ` (`IsRank`), and its Tutte polynomial is `tp E r`. This file proves:

- the deletion–contraction identities (`tp_insert_loop`, `tp_insert_coloop`,
  `tp_insert_delcon`) and the nonnegativity of the coefficients (`tp_nonneg`);
- multiplicativity over a direct sum (`tp_union`);
- Tutte's lemma that a connected matroid stays connected after deleting or contracting any
  element (`conn_del_or_con`);
- positivity of Crapo's beta invariant, the coefficient of `x`, for connected matroids
  (`beta_pos`).
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

open MvPolynomial Finset

variable {α : Type*} [DecidableEq α]

/-- A matroid rank function on the finite subsets of `α`. -/
structure IsRank (r : Finset α → ℕ) : Prop where
  empty : r ∅ = 0
  mono : ∀ ⦃A B : Finset α⦄, A ⊆ B → r A ≤ r B
  insert_le : ∀ (A : Finset α) (e : α), r (insert e A) ≤ r A + 1
  submod : ∀ A B : Finset α, r (A ∪ B) + r (A ∩ B) ≤ r A + r B

/-- The Tutte polynomial of the matroid with ground set `E` and rank function `r`, with
variables `0` and `1` representing `x` and `y`. -/
noncomputable def tp (E : Finset α) (r : Finset α → ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ E.powerset, (X 0 - 1) ^ (r E - r A) * (X 1 - 1) ^ (A.card - r A)

/-- The rank function of the contraction by `e`. -/
def con (r : Finset α → ℕ) (e : α) (A : Finset α) : ℕ := r (insert e A) - r {e}

/-- A matroid is connected if no nonempty proper subset `A` of the ground set splits it
as a direct sum, i.e. `r A + r (E \ A) > r E`. -/
def Conn (E : Finset α) (r : Finset α → ℕ) : Prop :=
  ∀ A ⊆ E, A.Nonempty → A ≠ E → r E < r A + r (E \ A)

/-- Crapo's beta invariant: the coefficient of `x` in the Tutte polynomial. -/
noncomputable def beta (E : Finset α) (r : Finset α → ℕ) : ℤ :=
  (tp E r).coeff (Finsupp.single 0 1)

/-- A polynomial with nonnegative coefficients. -/
def Nonneg (P : MvPolynomial (Fin 2) ℤ) : Prop := ∀ s, 0 ≤ P.coeff s

omit [DecidableEq α] in
theorem tp_empty (r : Finset α → ℕ) : tp ∅ r = 1 := by
  simp [tp]

namespace IsRank

variable {r : Finset α → ℕ}

theorem le_card (hr : IsRank r) (A : Finset α) : r A ≤ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [hr.empty]
  | insert e A he ih => rw [card_insert_of_notMem he]; linarith [hr.insert_le A e]

theorem singleton_le (hr : IsRank r) (e : α) : r {e} ≤ 1 := by
  simpa using hr.le_card {e}

theorem insert_of_loop (hr : IsRank r) {e : α} (h : r {e} = 0) (A : Finset α) :
    r (insert e A) = r A := by
  have h1 := hr.submod A {e}
  have h2 := hr.mono (subset_insert e A)
  rw [union_singleton] at h1
  omega

theorem le_add_compl (hr : IsRank r) {E A : Finset α} (h : A ⊆ E) :
    r E ≤ r A + r (E \ A) := by
  have h1 := hr.submod A (E \ A)
  rw [union_sdiff_of_subset h, inter_sdiff_self, hr.empty] at h1
  omega

theorem insert_eq_or (hr : IsRank r) (A : Finset α) (e : α) :
    r (insert e A) = r A ∨ r (insert e A) = r A + 1 := by
  have := hr.mono (subset_insert e A)
  have := hr.insert_le A e
  omega

/-- If adding `e` to `E` raises the rank, then it raises the rank of every subset of `E`. -/
theorem insert_of_coloop (hr : IsRank r) {E : Finset α} {e : α} (he : e ∉ E)
    (h : r (insert e E) = r E + 1) {A : Finset α} (hA : A ⊆ E) :
    r (insert e A) = r A + 1 := by
  have h1 := hr.submod E (insert e A)
  rw [union_insert, union_eq_left.2 hA, inter_insert_of_notMem he, inter_eq_right.2 hA] at h1
  have := hr.insert_le A e
  omega

theorem isRank_con (hr : IsRank r) (e : α) : IsRank (con r e) where
  empty := by simp [con]
  mono A B h := by
    unfold con
    have := hr.mono (insert_subset_insert e h)
    omega
  insert_le A f := by
    unfold con
    have h1 := hr.insert_le (insert e A) f
    rw [insert_comm] at h1
    have h2 := hr.mono (singleton_subset_iff.2 (mem_insert_self e A))
    omega
  submod A B := by
    unfold con
    have h1 := hr.submod (insert e A) (insert e B)
    rw [← insert_union_distrib, ← insert_inter_distrib] at h1
    have h2 := hr.mono (singleton_subset_iff.2 (mem_insert_self e (A ∩ B)))
    have h3 := hr.mono (singleton_subset_iff.2 (mem_insert_self e (A ∪ B)))
    omega

/-! ### Deletion and contraction -/

theorem tp_insert_loop (hr : IsRank r) {E : Finset α} {e : α} (he : e ∉ E)
    (h : r {e} = 0) : tp (insert e E) r = X 1 * tp E r := by
  have hE : r (insert e E) = r E := hr.insert_of_loop h E
  have key : ∀ A ∈ E.powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (r (insert e E) - r (insert e A)) *
          (X 1 - 1) ^ ((insert e A).card - r (insert e A)) =
        (X 1 - 1) * ((X 0 - 1) ^ (r E - r A) * (X 1 - 1) ^ (A.card - r A)) := by
    intro A hA
    have heA : e ∉ A := fun h' ↦ he (mem_powerset.1 hA h')
    rw [hE, hr.insert_of_loop h, card_insert_of_notMem heA, Nat.sub_add_comm (hr.le_card A),
      pow_succ]
    ring
  unfold tp
  rw [sum_powerset_insert he, sum_congr rfl key, ← mul_sum, hE]
  ring

theorem tp_insert_coloop (hr : IsRank r) {E : Finset α} {e : α} (he : e ∉ E)
    (h : r (insert e E) = r E + 1) : tp (insert e E) r = X 0 * tp E r := by
  have key1 : ∀ A ∈ E.powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (r (insert e E) - r A) *
          (X 1 - 1) ^ (A.card - r A) =
        (X 0 - 1) * ((X 0 - 1) ^ (r E - r A) * (X 1 - 1) ^ (A.card - r A)) := by
    intro A hA
    rw [h, Nat.sub_add_comm (hr.mono (mem_powerset.1 hA)), pow_succ]
    ring
  have key2 : ∀ A ∈ E.powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (r (insert e E) - r (insert e A)) *
          (X 1 - 1) ^ ((insert e A).card - r (insert e A)) =
        (X 0 - 1) ^ (r E - r A) * (X 1 - 1) ^ (A.card - r A) := by
    intro A hA
    have heA : e ∉ A := fun h' ↦ he (mem_powerset.1 hA h')
    rw [h, hr.insert_of_coloop he h (mem_powerset.1 hA), card_insert_of_notMem heA]
    simp
  unfold tp
  rw [sum_powerset_insert he, sum_congr rfl key1, sum_congr rfl key2, ← mul_sum]
  ring

theorem tp_insert_delcon (hr : IsRank r) {E : Finset α} {e : α} (he : e ∉ E)
    (h1 : r {e} = 1) (h2 : r (insert e E) = r E) :
    tp (insert e E) r = tp E r + tp E (con r e) := by
  have key : ∀ A ∈ E.powerset,
      (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ^ (r (insert e E) - r (insert e A)) *
          (X 1 - 1) ^ ((insert e A).card - r (insert e A)) =
        (X 0 - 1) ^ (con r e E - con r e A) * (X 1 - 1) ^ (A.card - con r e A) := by
    intro A hA
    have heA : e ∉ A := fun h' ↦ he (mem_powerset.1 hA h')
    have hA1 := hr.mono (singleton_subset_iff.2 (mem_insert_self e A))
    have hA2 := hr.le_card (insert e A)
    have hE1 := hr.mono (singleton_subset_iff.2 (mem_insert_self e E))
    rw [card_insert_of_notMem heA] at hA2 ⊢
    unfold con
    congr 2 <;> omega
  unfold tp
  rw [sum_powerset_insert he, sum_congr rfl key, h2]

theorem tp_nonneg (hr : IsRank r) (E : Finset α) : Nonneg (tp E r) := by
  induction E using Finset.induction_on generalizing r with
  | empty => intro s; rw [tp_empty, coeff_one]; split_ifs <;> simp
  | insert e E he ih =>
    have hX : ∀ (i : Fin 2) (P : MvPolynomial (Fin 2) ℤ), Nonneg P → Nonneg (X i * P) := by
      intro i P hP s
      rw [coeff_X_mul']
      split_ifs
      · exact hP _
      · exact le_rfl
    rcases Nat.lt_or_ge (r {e}) 1 with h0 | h1
    · rw [tp_insert_loop hr he (by omega)]
      exact hX 1 _ (ih hr)
    have h1' : r {e} = 1 := le_antisymm (hr.singleton_le e) h1
    rcases hr.insert_eq_or E e with h2 | h2
    · rw [tp_insert_delcon hr he h1' h2]
      intro s
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact add_nonneg (ih hr s) (ih (hr.isRank_con e) s)
    · rw [tp_insert_coloop hr he h2]
      exact hX 0 _ (ih hr)

/-! ### Direct sums -/

theorem rank_union_of_sep (hr : IsRank r) {A B : Finset α} (hAB : Disjoint A B)
    (hsep : r A + r B ≤ r (A ∪ B)) {X Y : Finset α} (hX : X ⊆ A) (hY : Y ⊆ B) :
    r (X ∪ Y) = r X + r Y := by
  have e1 : X ∪ B ∪ A = A ∪ B := by
    ext x; simp only [mem_union]; have : x ∈ X → x ∈ A := fun h ↦ hX h; tauto
  have e2 : (X ∪ B) ∩ A = X := by
    ext x
    simp only [mem_union, mem_inter]
    have : x ∈ X → x ∈ A := fun h ↦ hX h
    have : x ∈ A → x ∉ B := fun h ↦ disjoint_left.1 hAB h
    tauto
  have e3 : X ∪ Y ∪ B = X ∪ B := by
    ext x; simp only [mem_union]; have : x ∈ Y → x ∈ B := fun h ↦ hY h; tauto
  have e4 : (X ∪ Y) ∩ B = Y := by
    ext x
    simp only [mem_union, mem_inter]
    have : x ∈ X → x ∈ A := fun h ↦ hX h
    have : x ∈ Y → x ∈ B := fun h ↦ hY h
    have : x ∈ A → x ∉ B := fun h ↦ disjoint_left.1 hAB h
    tauto
  have e5 : X ∩ Y = ∅ := by
    ext x
    simp only [mem_inter, notMem_empty, iff_false, not_and]
    exact fun hx hy ↦ disjoint_left.1 hAB (hX hx) (hY hy)
  have s1 := hr.submod (X ∪ B) A
  have s2 := hr.submod (X ∪ Y) B
  have s3 := hr.submod X Y
  rw [e1, e2] at s1
  rw [e3, e4] at s2
  rw [e5, hr.empty] at s3
  omega

theorem tp_union (hr : IsRank r) {A B : Finset α} (hAB : Disjoint A B)
    (hsep : r A + r B ≤ r (A ∪ B)) : tp (A ∪ B) r = tp A r * tp B r := by
  have hAB' : r (A ∪ B) = r A + r B := by
    have := hr.submod A B
    rw [disjoint_iff_inter_eq_empty.1 hAB, hr.empty] at this
    omega
  unfold tp
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun Z ↦ (Z ∩ A, Z ∩ B)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product, mem_powerset] at hp ⊢
    exact union_subset_union hp.1 hp.2
  · intro Z hZ
    simp only [mem_product, mem_powerset]
    exact ⟨inter_subset_right, inter_subset_right⟩
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    have h1 : (p.1 ∪ p.2) ∩ A = p.1 := by
      ext x
      simp only [mem_union, mem_inter]
      have : x ∈ p.1 → x ∈ A := fun h ↦ hp.1 h
      have : x ∈ p.2 → x ∈ B := fun h ↦ hp.2 h
      have : x ∈ A → x ∉ B := fun h ↦ disjoint_left.1 hAB h
      tauto
    have h2 : (p.1 ∪ p.2) ∩ B = p.2 := by
      ext x
      simp only [mem_union, mem_inter]
      have : x ∈ p.1 → x ∈ A := fun h ↦ hp.1 h
      have : x ∈ p.2 → x ∈ B := fun h ↦ hp.2 h
      have : x ∈ A → x ∉ B := fun h ↦ disjoint_left.1 hAB h
      tauto
    rw [h1, h2]
  · intro Z hZ
    rw [mem_powerset] at hZ
    rw [← inter_union_distrib_left, inter_eq_left.2 hZ]
  · intro p hp
    simp only [mem_product, mem_powerset] at hp
    have hd : Disjoint p.1 p.2 := disjoint_of_subset_left hp.1 (disjoint_of_subset_right hp.2 hAB)
    rw [card_union_of_disjoint hd, hAB', rank_union_of_sep hr hAB hsep hp.1 hp.2]
    have h1 := hr.mono hp.1
    have h2 := hr.mono hp.2
    have h3 := hr.le_card p.1
    have h4 := hr.le_card p.2
    rw [show r A + r B - (r p.1 + r p.2) = (r A - r p.1) + (r B - r p.2) by omega,
      show p.1.card + p.2.card - (r p.1 + r p.2) = (p.1.card - r p.1) + (p.2.card - r p.2)
        by omega, pow_add, pow_add]
    ring

/-! ### Connectivity -/

theorem conn_singleton_eq_one (hr : IsRank r) {E : Finset α} (hc : Conn E r) {e : α}
    (he : e ∈ E) (h2 : 2 ≤ E.card) : r {e} = 1 := by
  have hne : ({e} : Finset α) ≠ E := by
    intro h; rw [← h, card_singleton] at h2; omega
  have h1 := hc {e} (singleton_subset_iff.2 he) (singleton_nonempty e) hne
  have h3 := hr.mono (sdiff_subset (s := E) (t := {e}))
  have h4 := hr.singleton_le e
  omega

theorem conn_not_coloop (hr : IsRank r) {E : Finset α} {e : α} (hc : Conn (insert e E) r)
    (he : e ∉ E) (hE : E.Nonempty) : r (insert e E) = r E := by
  have h2 : 2 ≤ (insert e E).card := by
    rw [card_insert_of_notMem he]; have := hE.card_pos; omega
  have hne : ({e} : Finset α) ≠ insert e E := by
    intro h; rw [← h, card_singleton] at h2; omega
  have h1 := hc {e} (singleton_subset_iff.2 (mem_insert_self e E)) (singleton_nonempty e) hne
  rw [insert_sdiff_of_mem _ (mem_singleton_self e), sdiff_singleton_eq_erase,
    erase_eq_of_notMem he] at h1
  have h3 := hr.singleton_le e
  have h4 := hr.mono (subset_insert e E)
  omega

theorem one_le_of_conn (hr : IsRank r) {E : Finset α} (hc : Conn E r) (h2 : 2 ≤ E.card) :
    1 ≤ r E := by
  obtain ⟨e, he⟩ : E.Nonempty := card_pos.1 (by omega)
  have := conn_singleton_eq_one hr hc he h2
  have := hr.mono (singleton_subset_iff.2 he)
  omega

theorem union_insert_eq_sdiff {E X Y : Finset α} {e : α} (he : e ∉ E) (hX : X ⊆ E)
    (hY : Y ⊆ E) : X ∪ insert e Y = insert e E \ ((E \ X) ∩ (E \ Y)) := by
  ext x
  simp only [mem_union, mem_insert, mem_sdiff, mem_inter]
  by_cases hx : x = e
  · subst hx
    have h1 : x ∉ X := fun h ↦ he (hX h)
    tauto
  · have h1 : x ∈ X → x ∈ E := fun h ↦ hX h
    have h2 : x ∈ Y → x ∈ E := fun h ↦ hY h
    tauto

/-- **Tutte's lemma.** If `M` is connected, then so is `M \ e` or `M / e`. -/
theorem conn_del_or_con (hr : IsRank r) {E : Finset α} {e : α} (he : e ∉ E)
    (hE : E.Nonempty) (hc : Conn (insert e E) r) : Conn E r ∨ Conn E (con r e) := by
  have h2 : 2 ≤ (insert e E).card := by
    rw [card_insert_of_notMem he]; have := hE.card_pos; omega
  have hl : r {e} = 1 := conn_singleton_eq_one hr hc (mem_insert_self e E) h2
  have hcl : r (insert e E) = r E := conn_not_coloop hr hc he hE
  by_contra hne
  rw [not_or] at hne
  obtain ⟨h1, h2⟩ := hne
  simp only [Conn, not_forall, not_lt] at h1 h2
  obtain ⟨X₁, hX₁, hX₁n, hX₁E, h1⟩ := h1
  obtain ⟨X₂, hX₂, hX₂n, hX₂E, h2⟩ := h2
  unfold con at h2
  -- the bound `L` on the connectivity function of the whole matroid
  have L : ∀ P ⊆ E, r (insert e E) + (if P.Nonempty then 1 else 0) ≤ r P + r (insert e E \ P) := by
    intro P hP
    split_ifs with hPn
    · have hPE : P ≠ insert e E := by
        intro h; exact he (hP (h ▸ mem_insert_self e E))
      have := hc P (hP.trans (subset_insert e E)) hPn hPE
      omega
    · have := hr.le_add_compl (hP.trans (subset_insert e E))
      omega
  have heX₁ : e ∉ X₁ := fun h ↦ he (hX₁ h)
  have heX₂ : e ∉ X₂ := fun h ↦ he (hX₂ h)
  have heY₁ : e ∉ E \ X₁ := fun h ↦ he (sdiff_subset h)
  have heY₂ : e ∉ E \ X₂ := fun h ↦ he (sdiff_subset h)
  -- the four submodular inequalities
  have s1 := hr.submod X₁ (insert e X₂)
  have s2 := hr.submod (E \ X₁) (insert e (E \ X₂))
  have s3 := hr.submod X₁ (insert e (E \ X₂))
  have s4 := hr.submod (E \ X₁) (insert e X₂)
  have i1 : X₁ ∩ insert e X₂ = X₁ ∩ X₂ := inter_insert_of_notMem heX₁
  have i2 : (E \ X₁) ∩ insert e (E \ X₂) = (E \ X₁) ∩ (E \ X₂) := inter_insert_of_notMem heY₁
  have i3 : X₁ ∩ insert e (E \ X₂) = X₁ ∩ (E \ X₂) := inter_insert_of_notMem heX₁
  have i4 : (E \ X₁) ∩ insert e X₂ = (E \ X₁) ∩ X₂ := inter_insert_of_notMem heY₁
  have u1 : X₁ ∪ insert e X₂ = insert e E \ ((E \ X₁) ∩ (E \ X₂)) :=
    union_insert_eq_sdiff he hX₁ hX₂
  have u2 : (E \ X₁) ∪ insert e (E \ X₂) = insert e E \ (X₁ ∩ X₂) := by
    rw [union_insert_eq_sdiff he sdiff_subset sdiff_subset, Finset.sdiff_sdiff_eq_self hX₁,
      Finset.sdiff_sdiff_eq_self hX₂]
  have u3 : X₁ ∪ insert e (E \ X₂) = insert e E \ ((E \ X₁) ∩ X₂) := by
    rw [union_insert_eq_sdiff he hX₁ sdiff_subset, Finset.sdiff_sdiff_eq_self hX₂]
  have u4 : (E \ X₁) ∪ insert e X₂ = insert e E \ (X₁ ∩ (E \ X₂)) := by
    rw [union_insert_eq_sdiff he sdiff_subset hX₂, Finset.sdiff_sdiff_eq_self hX₁]
  rw [i1, u1] at s1
  rw [i2, u2] at s2
  rw [i3, u3] at s3
  rw [i4, u4] at s4
  have L1 := L (X₁ ∩ X₂) (inter_subset_left.trans hX₁)
  have L2 := L ((E \ X₁) ∩ (E \ X₂)) (inter_subset_left.trans sdiff_subset)
  have L3 := L (X₁ ∩ (E \ X₂)) (inter_subset_left.trans hX₁)
  have L4 := L ((E \ X₁) ∩ X₂) (inter_subset_left.trans sdiff_subset)
  have hins1 := hr.mono (singleton_subset_iff.2 (mem_insert_self e X₂))
  have hins2 := hr.mono (singleton_subset_iff.2 (mem_insert_self e (E \ X₂)))
  have hEE : r E ≤ r (insert e E) := hr.mono (subset_insert e E)
  have hins0 := hr.mono (singleton_subset_iff.2 (mem_insert_self e E))
  -- at most one of each opposite pair is nonempty
  have A12 : ¬ ((X₁ ∩ X₂).Nonempty ∧ ((E \ X₁) ∩ (E \ X₂)).Nonempty) := by
    rintro ⟨n1, n2⟩
    simp only [n1, n2, ↓reduceIte] at L1 L2
    omega
  have A34 : ¬ ((X₁ ∩ (E \ X₂)).Nonempty ∧ ((E \ X₁) ∩ X₂).Nonempty) := by
    rintro ⟨n3, n4⟩
    simp only [n3, n4, ↓reduceIte] at L3 L4
    omega
  -- each of the four parts is covered by two of the intersections
  have c1 : (X₁ ∩ X₂).Nonempty ∨ (X₁ ∩ (E \ X₂)).Nonempty := by
    obtain ⟨x, hx⟩ := hX₁n
    by_cases h : x ∈ X₂
    · exact Or.inl ⟨x, mem_inter.2 ⟨hx, h⟩⟩
    · exact Or.inr ⟨x, mem_inter.2 ⟨hx, mem_sdiff.2 ⟨hX₁ hx, h⟩⟩⟩
  have c2 : (X₁ ∩ X₂).Nonempty ∨ ((E \ X₁) ∩ X₂).Nonempty := by
    obtain ⟨x, hx⟩ := hX₂n
    by_cases h : x ∈ X₁
    · exact Or.inl ⟨x, mem_inter.2 ⟨h, hx⟩⟩
    · exact Or.inr ⟨x, mem_inter.2 ⟨mem_sdiff.2 ⟨hX₂ hx, h⟩, hx⟩⟩
  have c3 : ((E \ X₁) ∩ (E \ X₂)).Nonempty ∨ ((E \ X₁) ∩ X₂).Nonempty := by
    obtain ⟨x, hx⟩ : (E \ X₁).Nonempty := by
      rw [sdiff_nonempty]; exact fun h ↦ hX₁E (subset_antisymm hX₁ h)
    by_cases h : x ∈ X₂
    · exact Or.inr ⟨x, mem_inter.2 ⟨hx, h⟩⟩
    · exact Or.inl ⟨x, mem_inter.2 ⟨hx, mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, h⟩⟩⟩
  have c4 : ((E \ X₁) ∩ (E \ X₂)).Nonempty ∨ (X₁ ∩ (E \ X₂)).Nonempty := by
    obtain ⟨x, hx⟩ : (E \ X₂).Nonempty := by
      rw [sdiff_nonempty]; exact fun h ↦ hX₂E (subset_antisymm hX₂ h)
    by_cases h : x ∈ X₁
    · exact Or.inr ⟨x, mem_inter.2 ⟨h, hx⟩⟩
    · exact Or.inl ⟨x, mem_inter.2 ⟨mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, h⟩, hx⟩⟩
  rcases c1 with n1 | n3
  · rcases c3 with n2 | n4
    · exact A12 ⟨n1, n2⟩
    · rcases c4 with n2 | n3
      · exact A12 ⟨n1, n2⟩
      · exact A34 ⟨n3, n4⟩
  · rcases c2 with n1 | n4
    · rcases c3 with n2 | n4
      · exact A12 ⟨n1, n2⟩
      · exact A34 ⟨n3, n4⟩
    · exact A34 ⟨n3, n4⟩

/-! ### The beta invariant -/

theorem tp_singleton (hr : IsRank r) {e : α} (h : r {e} = 1) : tp {e} r = X 0 := by
  have := tp_insert_coloop hr (notMem_empty e) (by rw [hr.empty]; simpa using h)
  rw [insert_empty] at this
  rw [this, tp_empty, mul_one]

theorem beta_nonneg (hr : IsRank r) (E : Finset α) : 0 ≤ beta E r :=
  tp_nonneg hr E _

/-- **Crapo.** The beta invariant of a connected matroid of positive rank is positive. -/
theorem beta_pos : ∀ (n : ℕ) (E : Finset α) (r : Finset α → ℕ), E.card = n → IsRank r →
    Conn E r → 1 ≤ r E → 0 < beta E r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E r hn hr hc h1
  rcases Nat.lt_or_ge E.card 2 with hlt | hge
  · -- a single coloop
    interval_cases hcard : E.card
    · rw [card_eq_zero.1 hcard, hr.empty] at h1; omega
    · obtain ⟨e, rfl⟩ := card_eq_one.1 hcard
      have he : r {e} = 1 := le_antisymm (hr.singleton_le e) h1
      rw [beta, tp_singleton hr he]
      simp
  obtain ⟨e, he⟩ : E.Nonempty := card_pos.1 (by omega)
  set E' := E.erase e with hE'
  have heE' : e ∉ E' := notMem_erase e E
  have hEE : E = insert e E' := (insert_erase he).symm
  have hcard : E'.card + 1 = E.card := card_erase_add_one he
  have hE'n : E'.Nonempty := card_pos.1 (by omega)
  rw [hEE] at hc h1 ⊢
  have hl : r {e} = 1 := conn_singleton_eq_one hr hc (mem_insert_self e E') (by rw [← hEE]; omega)
  have hcl : r (insert e E') = r E' := conn_not_coloop hr hc heE' hE'n
  have hsplit : beta (insert e E') r = beta E' r + beta E' (con r e) := by
    rw [beta, tp_insert_delcon hr heE' hl hcl, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; rfl
  rw [hsplit]
  have n1 := beta_nonneg hr E'
  have n2 := beta_nonneg (hr.isRank_con e) E'
  rcases Nat.lt_or_ge E'.card 2 with hlt | hge'
  · -- `E'` is a single element, a coloop of `M \ e`
    obtain ⟨f, hf⟩ := card_eq_one.1 (by have := hE'n.card_pos; omega : E'.card = 1)
    have hfE : f ∈ insert e E' := mem_insert_of_mem (hf ▸ mem_singleton_self f)
    have hrf : r {f} = 1 := conn_singleton_eq_one hr hc hfE (by rw [← hEE]; omega)
    have : beta E' r = 1 := by
      rw [beta, hf, tp_singleton hr hrf]; simp
    omega
  rcases conn_del_or_con hr heE' hE'n hc with hd | hd
  · have := ih E'.card (by omega) E' r rfl hr hd (one_le_of_conn hr hd hge')
    omega
  · have := ih E'.card (by omega) E' (con r e) rfl (hr.isRank_con e) hd
      (one_le_of_conn (hr.isRank_con e) hd hge')
    omega

end IsRank

end LittleGrasshopper.Tutte
