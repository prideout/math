/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# Independent uniform labels

`mass S p` is the probability of the outcome `p : V → α` if the values `p v` are independent, and
`p v` is uniform on the finite set `S v`. The main tool is `card_mul_sum_mass`, which chooses one
value again.
-/

open Finset Function

namespace LittleGrasshopper.Gracious

variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- The probability of `p` for independent uniform values `p v ∈ S v`. -/
noncomputable def mass (S : V → Finset α) (p : V → α) : ℝ :=
  ∏ v, if p v ∈ S v then (#(S v) : ℝ)⁻¹ else 0

variable (S : V → Finset α)

theorem mass_nonneg (p : V → α) : 0 ≤ mass S p :=
  prod_nonneg fun v _ ↦ by split_ifs <;> positivity

theorem mem_of_mass_ne_zero {p : V → α} (h : mass S p ≠ 0) (v : V) : p v ∈ S v := by
  by_contra hv
  exact h (prod_eq_zero (mem_univ v) (ite_eq_right hv))

variable [DecidableEq V]

private theorem mass_update (w : V) (p : V → α) (z : α) :
    (if z ∈ S w then mass S p else 0) =
      if p w ∈ S w then mass S (update p w z) else 0 := by
  have key : ∀ p : V → α, mass S p =
      (if p w ∈ S w then (#(S w) : ℝ)⁻¹ else 0) *
        ∏ v ∈ univ.erase w, if p v ∈ S v then (#(S v) : ℝ)⁻¹ else 0 := fun p ↦
    (mul_prod_erase univ _ (mem_univ w)).symm
  have rest : ∏ v ∈ univ.erase w, (if update p w z v ∈ S v then (#(S v) : ℝ)⁻¹ else 0) =
      ∏ v ∈ univ.erase w, if p v ∈ S v then (#(S v) : ℝ)⁻¹ else 0 :=
    prod_congr rfl fun v hv ↦ by rw [update_of_ne (ne_of_mem_erase hv)]
  rw [key p, key (update p w z), rest, update_self]
  split_ifs <;> simp

variable [Fintype α]

theorem sum_mass (hS : ∀ v, (S v).Nonempty) : ∑ p, mass S p = 1 := by
  have h := Finset.prod_univ_sum (fun _ : V ↦ (univ : Finset α))
    (fun v z ↦ if z ∈ S v then (#(S v) : ℝ)⁻¹ else 0)
  rw [Fintype.piFinset_univ] at h
  simp only [mass]
  rw [← h]
  refine prod_eq_one fun v _ ↦ ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (hS v).card_pos.ne')

theorem sum_mass_le : ∑ p, mass S p ≤ 1 := by
  by_cases hS : ∀ v, (S v).Nonempty
  · exact (sum_mass S hS).le
  · push Not at hS
    obtain ⟨v, hv⟩ := hS
    refine (sum_nonpos fun p _ ↦ ?_).trans zero_le_one
    refine (prod_eq_zero (mem_univ v) ?_).le
    simp [hv]

/-- Choose the value at `w` again. -/
theorem card_mul_sum_mass (w : V) (f : (V → α) → ℝ) :
    #(S w) * ∑ p, mass S p * f p = ∑ p, mass S p * ∑ z ∈ S w, f (update p w z) := by
  let e : (V → α) × α ≃ (V → α) × α :=
    { toFun := fun x ↦ (update x.1 w x.2, x.1 w)
      invFun := fun x ↦ (update x.1 w x.2, x.1 w)
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  have h₁ : ∑ p, mass S p * ∑ z ∈ S w, f (update p w z) =
      ∑ x : (V → α) × α, (if x.2 ∈ S w then mass S x.1 else 0) * f (update x.1 w x.2) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum, ← sum_subset (subset_univ (S w)) fun z _ hz ↦ by simp [hz]]
    exact sum_congr rfl fun z hz ↦ by simp [hz]
  have h₂ : #(S w) * ∑ p, mass S p * f p =
      ∑ x : (V → α) × α, (if x.2 ∈ S w then mass S x.1 else 0) * f x.1 := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only
    rw [← sum_mul, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_assoc]
  rw [h₁, h₂, ← e.sum_comp]
  refine sum_congr rfl fun x _ ↦ ?_
  change _ * f (update x.1 w x.2) = _
  congr 1
  exact (mass_update S w x.1 x.2).symm

/-- If an event happens for at most `M` values at `w`, whatever the other values are, then its
probability is at most `M / #(S w)`. -/
theorem sum_mass_le_of_card_le (w : V) (T : (V → α) → Prop) {_ : DecidablePred T} {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ p, #{z ∈ S w | T (update p w z)} ≤ M) :
    #(S w) * ∑ p with T p, mass S p ≤ M := by
  have h := card_mul_sum_mass S w (fun p ↦ if T p then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h
  rw [h]
  calc ∑ p, mass S p * ∑ z ∈ S w with T (update p w z), (1 : ℝ)
      ≤ ∑ p, mass S p * M := sum_le_sum fun p _ ↦
        mul_le_mul_of_nonneg_left (by simpa using hM p) (mass_nonneg S p)
    _ = (∑ p, mass S p) * M := (sum_mul ..).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right (sum_mass_le S) hM₀
    _ = M := one_mul M

/-- If an event happens for at most `M` pairs of values at `v` and `w`, whatever the other values
are, then its probability is at most `M / (#(S v) * #(S w))`. -/
theorem sum_mass_le_of_card_le₂ (v w : V) (T : (V → α) → Prop) {_ : DecidablePred T} {M : ℝ}
    (hM₀ : 0 ≤ M)
    (hM : ∀ p, #{z ∈ S v ×ˢ S w | T (update (update p v z.1) w z.2)} ≤ M) :
    #(S v) * (#(S w) * ∑ p with T p, mass S p) ≤ M := by
  have h := card_mul_sum_mass S w (fun p ↦ if T p then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at h
  rw [h, card_mul_sum_mass S v]
  calc ∑ p, mass S p * ∑ z ∈ S v, ∑ z' ∈ S w with T (update (update p v z) w z'), (1 : ℝ)
      ≤ ∑ p, mass S p * M := sum_le_sum fun p _ ↦ by
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (hM p)) (mass_nonneg S p)
        rw [card_eq_sum_ones, sum_filter, sum_product]
        push_cast
        exact sum_congr rfl fun z _ ↦ by rw [sum_filter]
    _ = (∑ p, mass S p) * M := (sum_mul ..).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right (sum_mass_le S) hM₀
    _ = M := one_mul M

/-- To bound the probability of an event, only the outcomes with `p v ∈ S v` matter. -/
theorem sum_mass_mono (T T' : (V → α) → Prop) {_ : DecidablePred T} {_ : DecidablePred T'}
    (h : ∀ p, (∀ v, p v ∈ S v) → T p → T' p) :
    ∑ p with T p, mass S p ≤ ∑ p with T' p, mass S p := by
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun p _ ↦ ?_
  by_cases hp : mass S p = 0
  · simp [hp]
  · have := h p (mem_of_mass_ne_zero S hp)
    split_ifs with h₁ h₂ <;>
      first | exact le_rfl | exact mass_nonneg S p | exact absurd (this h₁) h₂

end LittleGrasshopper.Gracious
