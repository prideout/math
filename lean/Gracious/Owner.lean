/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Link

/-!
# Labels that are reserved for big hubs

Every block has a random state in `Fin D`. In every cell, a big hub `x` owns the labels for the
states in `O x Q`. If `x ∈ A`, then the edges at `x` have lengths in the same cell; otherwise, they
have lengths in the opposite cell. These lengths are *taken*. The sets `O x Q` are so large that
the neighbors of `x` fit into the labels that `x` owns, and so small that there is room for
everything else.
-/

open Finset Function

set_option linter.style.openClassical false -- all sets of vertices are arbitrary
open scoped Classical

namespace LittleGrasshopper.Gracious

/-- Disjoint sets of given sizes in an initial segment. -/
private theorem exists_disjoint_sets {V : Type*} (S : Finset V) (n : V → ℕ) :
    ∃ O : V → Finset ℕ, (∀ x ∈ S, #(O x) = n x) ∧ (∀ x ∈ S, O x ⊆ range (∑ y ∈ S, n y)) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (O x) (O y) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ ∅, by simp⟩
  | insert a S ha ih =>
    obtain ⟨O, h₁, h₂, h₃⟩ := ih
    have hne : ∀ x ∈ S, x ≠ a := fun x hx e ↦ ha (e ▸ hx)
    have hd : ∀ x ∈ S, Disjoint (O x) (Ico (∑ y ∈ S, n y) (n a + ∑ y ∈ S, n y)) := fun x hx ↦ by
      rw [disjoint_left]
      intro i hi hi'
      have := mem_range.1 (h₂ x hx hi)
      have := (mem_Ico.1 hi').1
      omega
    refine ⟨update O a (Ico (∑ y ∈ S, n y) (n a + ∑ y ∈ S, n y)), ?_, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · simp
      · rw [update_of_ne (hne x hx), h₁ x hx]
    · intro x hx
      rw [sum_insert ha]
      rcases mem_insert.1 hx with rfl | hx
      · rw [update_self]
        exact fun i hi ↦ mem_range.2 (mem_Ico.1 hi).2
      · rw [update_of_ne (hne x hx)]
        exact (h₂ x hx).trans (range_subset_range.2 (Nat.le_add_left _ _))
    · intro x hx y hy hxy
      by_cases hxa : x = a
      · have hya : y ≠ a := fun e ↦ hxy (hxa.trans e.symm)
        rw [hxa, update_self, update_of_ne hya]
        exact (hd y ((mem_insert.1 hy).resolve_left hya)).symm
      · have hx := (mem_insert.1 hx).resolve_left hxa
        by_cases hya : y = a
        · rw [hya, update_self, update_of_ne hxa]
          exact hd x hx
        · rw [update_of_ne hxa, update_of_ne hya]
          exact h₃ x hx y ((mem_insert.1 hy).resolve_left hya) hxy

private theorem card_low {D t : ℕ} {S : Finset ℕ} (hS : S ⊆ range t) (ht : t ≤ D) :
    #{i : Fin D | (i : ℕ) ∈ S} = #S := by
  refine card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ (mem_filter.1 hi).2)
    (fun i _ j _ h ↦ Fin.ext h) fun i hi ↦ ?_
  have := mem_range.1 (hS hi)
  exact ⟨⟨i, by omega⟩, by simpa using hi, rfl⟩

private theorem card_high {D t : ℕ} {S : Finset ℕ} (hS : S ⊆ range t) (ht : t ≤ D) :
    #{i : Fin D | D - 1 - (i : ℕ) ∈ S} = #S := by
  refine card_bij (fun i _ ↦ D - 1 - (i : ℕ)) (fun i hi ↦ (mem_filter.1 hi).2)
    (fun i _ j _ h ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega)) fun i hi ↦ ?_
  have := mem_range.1 (hS hi)
  refine ⟨⟨D - 1 - i, by omega⟩, ?_, by simp only; omega⟩
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  simp only
  rwa [show D - 1 - (D - 1 - i) = i by omega]

/-- Disjoint sets of given sizes in `Fin D`, for the big hubs on both sides. The sets for hubs in
`A` are at the bottom, and the others at the top. -/
theorem exists_owners {V : Type*} (L : Finset V) (A : Set V) {D : ℕ} (n : V → Bool → ℕ)
    (h : ∀ s s', ∑ x ∈ L with x ∈ A, n x s + ∑ x ∈ L with x ∉ A, n x s' ≤ D) :
    ∃ O : V → Bool → Finset (Fin D), (∀ x ∈ L, ∀ s, #(O x s) = n x s) ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → (x ∈ A ↔ y ∈ A) → ∀ s, Disjoint (O x s) (O y s)) ∧
      ∀ x ∈ L, ∀ y ∈ L, x ∈ A → y ∉ A → ∀ s s', Disjoint (O x s) (O y s') := by
  choose O₁ h₁ h₂ h₃ using fun s ↦ exists_disjoint_sets {x ∈ L | x ∈ A} (n · s)
  choose O₂ k₁ k₂ k₃ using fun s ↦ exists_disjoint_sets {x ∈ L | x ∉ A} (n · s)
  let O : V → Bool → Finset (Fin D) := fun x s ↦ if x ∈ A
    then univ.filter fun i ↦ (i : ℕ) ∈ O₁ s x else univ.filter fun i ↦ D - 1 - (i : ℕ) ∈ O₂ s x
  have hO : ∀ x ∈ A, ∀ s i, i ∈ O x s ↔ (i : ℕ) ∈ O₁ s x := fun x hx s i ↦ by simp [O, hx]
  have hO' : ∀ x ∉ A, ∀ s i, i ∈ O x s ↔ D - 1 - (i : ℕ) ∈ O₂ s x := fun x hx s i ↦ by
    simp [O, hx]
  refine ⟨O, ?_, ?_, ?_⟩
  · intro x hx s
    have hD := h s s
    by_cases hA : x ∈ A
    · have hx' : x ∈ ({x ∈ L | x ∈ A} : Finset V) := mem_filter.2 ⟨hx, hA⟩
      simp only [O, hA, ite_true]
      rw [card_low (h₂ s x hx') ((Nat.le_add_right _ _).trans hD), h₁ s x hx']
    · have hx' : x ∈ ({x ∈ L | x ∉ A} : Finset V) := mem_filter.2 ⟨hx, hA⟩
      simp only [O, hA, ite_false]
      rw [card_high (k₂ s x hx') ((Nat.le_add_left _ _).trans hD), k₁ s x hx']
  · intro x hx y hy hxy hxyA s
    rw [disjoint_left]
    intro i hi hi'
    by_cases hA : x ∈ A
    · have hA' := hxyA.1 hA
      exact disjoint_left.1 (h₃ s x (mem_filter.2 ⟨hx, hA⟩) y (mem_filter.2 ⟨hy, hA'⟩) hxy)
        ((hO x hA s i).1 hi) ((hO y hA' s i).1 hi')
    · have hA' := fun h ↦ hA (hxyA.2 h)
      exact disjoint_left.1 (k₃ s x (mem_filter.2 ⟨hx, hA⟩) y (mem_filter.2 ⟨hy, hA'⟩) hxy)
        ((hO' x hA s i).1 hi) ((hO' y hA' s i).1 hi')
  · intro x hx y hy hA hA' s s'
    rw [disjoint_left]
    intro i hi hi'
    have := mem_range.1 (h₂ s x (mem_filter.2 ⟨hx, hA⟩) ((hO x hA s i).1 hi))
    have := mem_range.1 (k₂ s' y (mem_filter.2 ⟨hy, hA'⟩) ((hO' y hA' s' i).1 hi'))
    have := h s s'
    omega

namespace Frame

variable {V Pc Ω : Type} [Fintype V] [Fintype Pc] [Fintype Ω]

/-- The factor between a density bound and a probability. -/
noncomputable def fac (F : Frame V Pc Ω) : ℝ := F.φ * F.U ^ 2 / (F.s₀ ^ 2 * F.N)

/-- A bound for the weight with which `w` has a given label in the cell `Q`. -/
noncomputable def β (F : Frame V Pc Ω) (w : V) (Q : Bool × ℕ) : ℝ :=
  F.fac * F.gV w (rep F.N F.ℓ Q)

/-- A bound for the weight with which the edge `e` has a given length in the cell `Q`. -/
noncomputable def γ (F : Frame V Pc Ω) (e : V × V) (Q : Bool × ℕ) : ℝ :=
  F.fac * F.gE e (rep F.N F.ℓ Q)

/-- A bound for the weight of the neighbors of `x` with a given label in the cell `Q`. -/
noncomputable def α (F : Frame V Pc Ω) (x : V) (Q : Bool × ℕ) : ℝ :=
  ∑ w with w ∉ F.H ∧ F.G.Adj w x, F.β w Q

/-- The edges at the pieces, with the end in `A` first. -/
noncomputable def edges (F : Frame V Pc Ω) : Finset (V × V) :=
  univ.filter fun e ↦ e.1 ∈ F.A ∧ F.G.Adj e.1 e.2 ∧ ¬ (e.1 ∈ F.H ∧ e.2 ∈ F.H)

/-- The cell of the lengths of the edges at `x`, if the labels of the neighbors are in `Q`, and
conversely. -/
noncomputable def turn (F : Frame V Pc Ω) (x : V) (Q : Bool × ℕ) : Bool × ℕ :=
  if x ∈ F.A then Q else opp Q

/-- The reserved labels. -/
structure Owners (F : Frame V Pc Ω) (D : ℕ) where
  /-- the states for which `x` owns the labels in `Q` -/
  O : V → Bool × ℕ → Finset (Fin D)
  le_card : ∀ x ∈ F.L, ∀ Q, D * F.α x Q ≤ #(O x Q)
  card_pos : ∀ x ∈ F.L, ∀ Q, 0 < #(O x Q)
  card_le : ∀ x ∈ F.L, ∀ Q, (#(O x Q) : ℝ) ≤ D * F.α x Q + 1
  disj : ∀ x ∈ F.L, ∀ y ∈ F.L, x ≠ y → (x ∈ F.A ↔ y ∈ F.A) → ∀ Q, Disjoint (O x Q) (O y Q)
  disj' : ∀ x ∈ F.L, ∀ y ∈ F.L, x ∈ F.A → y ∉ F.A → ∀ Q Q', Q.2 = Q'.2 →
    Disjoint (O x Q) (O y Q')

variable {F : Frame V Pc Ω}

theorem N_pos : 0 < F.N := by have := F.N_ge; have := F.ℓ_le; have := F.ℓ_pos; omega

theorem fac_nonneg : 0 ≤ F.fac := div_nonneg (mul_nonneg F.φ_nonneg (by positivity)) (by positivity)

theorem β_nonneg (w : V) (Q : Bool × ℕ) : 0 ≤ F.β w Q := mul_nonneg fac_nonneg (gV_nonneg _ _)

theorem γ_nonneg (e : V × V) (Q : Bool × ℕ) : 0 ≤ F.γ e Q := mul_nonneg fac_nonneg (gE_nonneg _ _)

theorem α_nonneg (x : V) (Q : Bool × ℕ) : 0 ≤ F.α x Q := sum_nonneg fun w _ ↦ β_nonneg w Q

theorem turn_turn (x : V) (Q : Bool × ℕ) : F.turn x (F.turn x Q) = Q := by
  unfold turn; split_ifs <;> simp

private theorem le_fac {x g : ℝ} (h : F.N * (F.s₀ ^ 2 * x) ≤ F.U ^ 2 * g) :
    F.φ * x ≤ F.fac * g := by
  have hs := F.s₀_cast_pos
  have hN : (0 : ℝ) < F.N := by exact_mod_cast F.N_pos
  have h' : x ≤ F.U ^ 2 * g / (F.s₀ ^ 2 * F.N) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc F.φ * x ≤ F.φ * (F.U ^ 2 * g / (F.s₀ ^ 2 * F.N)) := mul_le_mul_of_nonneg_left h' F.φ_nonneg
    _ = F.fac * g := by unfold fac; ring

private theorem near_rep {z : ℕ} (hz : z ≤ F.N) :
    |(z : ℤ) - rep F.N F.ℓ (cell F.N F.ℓ z)| ≤ F.U := by
  have := abs_sub_rep_lt F.ℓ_pos hz
  have h : (F.ℓ : ℤ) ≤ F.U := by exact_mod_cast F.ℓ_le
  omega

theorem pr_label_le_β {w : V} (hw : w ∉ F.H) (z : Fin (F.N + 1)) :
    F.φ * F.pr (F.pc w) (fun _ p ↦ p w = z) ≤ F.β w (cell F.N F.ℓ z) :=
  le_fac (pr_label_le hw z ((near_rep (Nat.lt_succ_iff.1 z.isLt)).trans (by omega)))

theorem pr_length_le_γ {P : Pc} {e : V × V} (he : .inr e ∈ F.roles P) (d : Fin (F.N + 1)) :
    F.φ * F.pr P (fun _ p ↦ F.val p (.inr e) = (false, d)) ≤ F.γ e (cell F.N F.ℓ d) :=
  le_fac (pr_length_le he d ((near_rep (Nat.lt_succ_iff.1 d.isLt)).trans (by omega)))

theorem γ_of_left {x w : V} (hx : x ∈ F.H) (hA : w ∉ F.A) (Q : Bool × ℕ) :
    F.γ (x, w) Q = F.β w Q := by simp [γ, β, gE, gV, hx, hA]

theorem γ_of_right {x w : V} (hx : x ∈ F.H) (hw : w ∉ F.H) (hA : w ∈ F.A) (Q : Bool × ℕ) :
    F.γ (w, x) Q = F.β w (opp Q) := by simp [γ, β, gE, gV, hx, hw, hA, rep_opp]

/-- The weight that the neighbors of `x` need is the weight of the edges at `x`. -/
theorem α_turn {x : V} (hx : x ∈ F.L) (Q : Bool × ℕ) :
    F.α x (F.turn x Q) = ∑ e ∈ F.edges with e.1 = x ∨ e.2 = x, F.γ e Q := by
  have hxH := F.L_sub hx
  by_cases hA : x ∈ F.A
  · rw [turn, ite_eq_left hA, α]
    refine sum_bij (fun w _ ↦ (x, w)) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and, edges] at hw ⊢
      exact ⟨⟨hA, hw.2.symm, fun h ↦ hw.1 h.2⟩, by simp⟩
    · intro w _ w' _ h
      exact (Prod.mk.inj h).2
    · rintro ⟨y, w⟩ he
      simp only [mem_filter, mem_univ, true_and, edges] at he
      obtain ⟨⟨hy, hyw, hH⟩, rfl | rfl⟩ := he
      · exact ⟨w, by simpa using ⟨fun h ↦ hH ⟨hxH, h⟩, hyw.symm⟩, rfl⟩
      · exact absurd hA ((F.bip _ _ hyw).1 hy)
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      exact (γ_of_left hxH ((F.bip _ _ hw.2.symm).1 hA) Q).symm
  · rw [turn, ite_eq_right hA, α]
    refine sum_bij (fun w _ ↦ (w, x)) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and, edges] at hw ⊢
      exact ⟨⟨(F.bip _ _ hw.2).2 hA, hw.2, fun h ↦ hw.1 h.1⟩, by simp⟩
    · intro w _ w' _ h
      exact (Prod.mk.inj h).1
    · rintro ⟨w, y⟩ he
      simp only [mem_filter, mem_univ, true_and, edges] at he
      obtain ⟨⟨hy, hyw, hH⟩, rfl | rfl⟩ := he
      · exact absurd hy hA
      · exact ⟨w, by simpa using ⟨fun h ↦ hH ⟨h, hxH⟩, hyw⟩, rfl⟩
    · intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      exact (γ_of_right hxH hw.1 ((F.bip _ _ hw.2).2 hA) Q).symm

/-- The total weight at the labels of a cell. -/
theorem sum_label_le (Q : Bool × ℕ) :
    ∑ x ∈ F.L, F.α x Q + ∑ w with w ∉ F.H ∧ ∀ x ∈ F.L, ¬ F.G.Adj w x, F.β w Q ≤
      ∑ w with w ∉ F.H, F.β w Q := by
  have h₁ : ∑ x ∈ F.L, F.α x Q =
      ∑ w with w ∉ F.H, ∑ x ∈ F.L with F.G.Adj w x, F.β w Q := by
    simp only [α, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w ∈ F.H <;> simp [hw]
  have h₂ : ∑ w with w ∉ F.H ∧ ∀ x ∈ F.L, ¬ F.G.Adj w x, F.β w Q =
      ∑ w with w ∉ F.H, if ∀ x ∈ F.L, ¬ F.G.Adj w x then F.β w Q else 0 := by
    rw [← sum_filter, filter_filter]
  rw [h₁, h₂, ← sum_add_distrib]
  refine sum_le_sum fun w hw ↦ ?_
  have hw := (mem_filter.1 hw).2
  split_ifs with h
  · rw [filter_eq_empty_iff.2 fun x hx ↦ h x hx]; simp
  · rw [add_zero, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (β_nonneg w Q) ?_
    exact_mod_cast card_le_one.2 fun x hx y hy ↦ by
      rw [mem_filter] at hx hy
      exact F.one_big w hw x hx.1 y hy.1 hx.2 hy.2

/-- The total weight at the lengths of a cell. -/
theorem sum_length_le (Q : Bool × ℕ) :
    ∑ x ∈ F.L, F.α x (F.turn x Q) + ∑ e ∈ F.edges with e.1 ∉ F.L ∧ e.2 ∉ F.L, F.γ e Q ≤
      ∑ e ∈ F.edges, F.γ e Q := by
  rw [sum_congr rfl fun x hx ↦ α_turn hx Q]
  have h₁ : ∑ x ∈ F.L, ∑ e ∈ F.edges with e.1 = x ∨ e.2 = x, F.γ e Q =
      ∑ e ∈ F.edges, ∑ x ∈ F.L with e.1 = x ∨ e.2 = x, F.γ e Q := by
    simp only [sum_filter]
    exact sum_comm
  rw [h₁, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun e he ↦ ?_
  have hH : ¬ (e.1 ∈ F.H ∧ e.2 ∈ F.H) := by
    simp only [edges, mem_filter] at he; exact he.2.2.2
  split_ifs with h
  · rw [filter_eq_empty_iff.2 fun x hx h' ↦ ?_]
    · simp
    · rcases h' with rfl | rfl
      · exact h.1 hx
      · exact h.2 hx
  · rw [add_zero, sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (γ_nonneg e Q) ?_
    exact_mod_cast card_le_one.2 fun x hx y hy ↦ by
      rw [mem_filter] at hx hy
      obtain ⟨hx, rfl | rfl⟩ := hx <;> obtain ⟨hy, rfl | rfl⟩ := hy
      · rfl
      · exact absurd ⟨F.L_sub hx, F.L_sub hy⟩ hH
      · exact absurd ⟨F.L_sub hy, F.L_sub hx⟩ hH
      · rfl

/-- The reserved labels exist, if there is some room in every cell. -/
theorem exists_owners' {D : ℕ} {ρ : ℝ} (hL : (#F.L : ℝ) ≤ ρ * D)
    (h₁ : ∀ Q, ∑ w with w ∉ F.H, F.β w Q ≤ 1 - ρ) (h₂ : ∀ Q, ∑ e ∈ F.edges, F.γ e Q ≤ 1 - ρ) :
    Nonempty (F.Owners D) := by
  have key : ∀ (j : ℕ) (s s' : Bool),
      ∑ x ∈ F.L with x ∈ F.A, (⌊D * F.α x (s, j)⌋₊ + 1) +
        ∑ x ∈ F.L with x ∉ F.A, (⌊D * F.α x (s', j)⌋₊ + 1) ≤ D := by
    intro j s s'
    have hα : ∑ x ∈ F.L with x ∈ F.A, F.α x (s, j) + ∑ x ∈ F.L with x ∉ F.A, F.α x (s', j) ≤
        1 - ρ := by
      by_cases hs : s = s'
      · subst hs
        rw [sum_filter_add_sum_filter_not]
        refine le_trans ?_ (h₁ (s, j))
        exact le_trans (le_add_of_nonneg_right (sum_nonneg fun w _ ↦ β_nonneg w _))
          (sum_label_le (s, j))
      · refine le_trans (le_of_eq ?_) (le_trans (le_trans (le_add_of_nonneg_right
          (sum_nonneg fun e _ ↦ γ_nonneg e _)) (sum_length_le (s, j))) (h₂ (s, j)))
        rw [← sum_filter_add_sum_filter_not F.L (· ∈ F.A)]
        have : opp (s, j) = (s', j) := by
          cases s <;> cases s' <;> simp_all [opp]
        congr 1
        · exact sum_congr rfl fun x hx ↦ by rw [turn, ite_eq_left (mem_filter.1 hx).2]
        · exact sum_congr rfl fun x hx ↦ by rw [turn, ite_eq_right (mem_filter.1 hx).2, this]
    have hfl : ∀ x Q, ((⌊D * F.α x Q⌋₊ + 1 : ℕ) : ℝ) ≤ D * F.α x Q + 1 := fun x Q ↦ by
      push_cast
      have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (α_nonneg (F := F) x Q))
      linarith
    have : ((∑ x ∈ F.L with x ∈ F.A, (⌊D * F.α x (s, j)⌋₊ + 1) +
        ∑ x ∈ F.L with x ∉ F.A, (⌊D * F.α x (s', j)⌋₊ + 1) : ℕ) : ℝ) ≤ D := by
      rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
      calc _ ≤ ∑ x ∈ F.L with x ∈ F.A, (D * F.α x (s, j) + 1) +
            ∑ x ∈ F.L with x ∉ F.A, (D * F.α x (s', j) + 1) :=
            add_le_add (sum_le_sum fun x _ ↦ hfl x _) (sum_le_sum fun x _ ↦ hfl x _)
        _ = D * (∑ x ∈ F.L with x ∈ F.A, F.α x (s, j) + ∑ x ∈ F.L with x ∉ F.A, F.α x (s', j)) +
            #F.L := by
            have hc : (#F.L : ℝ) = #{x ∈ F.L | x ∈ F.A} + #{x ∈ F.L | x ∉ F.A} := by
              exact_mod_cast (card_filter_add_card_filter_not (s := F.L) (· ∈ F.A)).symm
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, sum_const, hc]
            simp only [nsmul_eq_mul, mul_one]
            ring
        _ ≤ D * (1 - ρ) + ρ * D := by gcongr
        _ = D := by ring
    exact_mod_cast this
  choose O k₁ k₂ k₃ using fun j ↦ exists_owners F.L F.A (fun x s ↦ ⌊D * F.α x (s, j)⌋₊ + 1) (key j)
  exact ⟨{
    O := fun x Q ↦ O Q.2 x Q.1
    le_card := fun x hx Q ↦ by
      rw [k₁ Q.2 x hx Q.1]; push_cast; exact (Nat.lt_floor_add_one _).le
    card_pos := fun x hx Q ↦ by rw [k₁ Q.2 x hx Q.1]; exact Nat.succ_pos _
    card_le := fun x hx Q ↦ by
      rw [k₁ Q.2 x hx Q.1]
      push_cast
      have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (α_nonneg (F := F) x Q))
      linarith
    disj := fun x hx y hy hxy hA Q ↦ k₂ Q.2 x hx y hy hxy hA Q.1
    disj' := fun x hx y hy hA hA' Q Q' hQ ↦ by
      rw [← hQ]; exact k₃ Q.2 x hx y hy hA hA' Q.1 Q'.1 }⟩

end Frame

end LittleGrasshopper.Gracious
