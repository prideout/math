/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# Cells and blocks

The range `0, …, N` is divided into cells of `ℓ` consecutive integers, starting from both ends.
A cell is given by its side (`true` for the lower half) and by its number, counted from its end.
The two cells with the same number form a block.
-/

open Finset

namespace LittleGrasshopper.Gracious

/-- The number of the block of `z`. -/
def blk (N ℓ z : ℕ) : ℕ := min z (N - z) / ℓ

/-- The cell of `z`. -/
def cell (N ℓ z : ℕ) : Bool × ℕ := (decide (2 * z ≤ N), blk N ℓ z)

/-- The opposite cell in the same block. -/
def opp (Q : Bool × ℕ) : Bool × ℕ := (!Q.1, Q.2)

/-- The end of a cell. -/
def rep (N ℓ : ℕ) (Q : Bool × ℕ) : ℤ := if Q.1 then (Q.2 * ℓ : ℕ) else N - (Q.2 * ℓ : ℕ)

@[simp] theorem opp_opp (Q : Bool × ℕ) : opp (opp Q) = Q := by simp [opp]

theorem rep_opp (N ℓ : ℕ) (Q : Bool × ℕ) : rep N ℓ (opp Q) = N - rep N ℓ Q := by
  rcases Q with ⟨_ | _, j⟩ <;> simp [rep, opp]

variable {N ℓ : ℕ}

theorem abs_sub_rep_lt (hℓ : 0 < ℓ) {z : ℕ} (hz : z ≤ N) :
    |(z : ℤ) - rep N ℓ (cell N ℓ z)| < ℓ := by
  have h₁ := Nat.div_add_mod (min z (N - z)) ℓ
  have h₂ := Nat.mod_lt (min z (N - z)) hℓ
  rw [mul_comm] at h₁
  unfold cell rep blk
  by_cases h : 2 * z ≤ N
  · simp only [h, decide_true, ite_true]
    generalize min z (N - z) / ℓ * ℓ = t at *
    rw [abs_lt]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    generalize min z (N - z) / ℓ * ℓ = t at *
    rw [abs_lt]; omega

theorem close_of_blk_eq (hℓ : 0 < ℓ) {z z' : ℕ} (hz : z ≤ N) (hz' : z' ≤ N)
    (h : blk N ℓ z = blk N ℓ z') : |(z : ℤ) - z'| < ℓ ∨ |(z : ℤ) + z' - N| < ℓ := by
  have h₁ := Nat.div_add_mod (min z (N - z)) ℓ
  have h₂ := Nat.mod_lt (min z (N - z)) hℓ
  have h₃ := Nat.div_add_mod (min z' (N - z')) ℓ
  have h₄ := Nat.mod_lt (min z' (N - z')) hℓ
  unfold blk at h
  rw [h] at h₁
  generalize ℓ * (min z' (N - z') / ℓ) = t at *
  rw [abs_lt, abs_lt]; omega

theorem card_blk_le (hℓ : 0 < ℓ) (j : ℕ) : #{z : Fin (N + 1) | blk N ℓ z = j} ≤ 2 * ℓ := by
  have h : #{z : Fin (N + 1) | blk N ℓ z = j} ≤ #((univ : Finset Bool) ×ˢ range ℓ) := by
    refine card_le_card_of_injOn (fun z ↦ (decide (2 * (z : ℕ) ≤ N), min (z : ℕ) (N - z) % ℓ))
      (fun z _ ↦ mem_coe.2 (mem_product.2 ⟨mem_univ _, mem_range.2 (Nat.mod_lt _ hℓ)⟩)) ?_
    intro z hz z' hz' h
    have hz := (mem_filter.1 (mem_coe.1 hz)).2
    have hz' := (mem_filter.1 (mem_coe.1 hz')).2
    unfold blk at hz hz'
    simp only [Prod.mk.injEq, decide_eq_decide] at h
    have h₁ := Nat.div_add_mod (min (z : ℕ) (N - z)) ℓ
    have h₂ := Nat.div_add_mod (min (z' : ℕ) (N - z')) ℓ
    rw [hz, h.2] at h₁
    rw [hz'] at h₂
    have := z.isLt; have := z'.isLt; have := h.1
    ext; omega
  simpa using h

/-- Small shifts of `z` and of `N - z` towards the ends of the range do not leave the cells. -/
def Central (N ℓ q z : ℕ) : Prop :=
  ∀ s < q, s ≤ z ∧ s + z ≤ N ∧ cell N ℓ (z - s) = cell N ℓ z ∧
    cell N ℓ (N - z - s) = opp (cell N ℓ z)

theorem central_of {q z : ℕ} (hq : q ≤ z) (hq' : q + z ≤ N)
    (h₁ : q ≤ min z (N - z) % ℓ) (h₂ : min z (N - z) % ℓ + q ≤ ℓ)
    (h₃ : 2 * min z (N - z) + 2 * q < N) : Central N ℓ q z := by
  intro s hs
  have hd := Nat.div_add_mod (min z (N - z)) ℓ
  have hℓ : 0 < ℓ := by omega
  refine ⟨by omega, by omega, ?_⟩
  have up : (min z (N - z) + s) / ℓ = min z (N - z) / ℓ := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [mul_comm]; omega
    · rw [Nat.succ_mul, mul_comm]; omega
  have down : (min z (N - z) - s) / ℓ = min z (N - z) / ℓ := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [mul_comm]; omega
    · rw [Nat.succ_mul, mul_comm]; omega
  unfold cell opp blk
  by_cases h : 2 * z ≤ N
  · have e₁ : min (z - s) (N - (z - s)) = min z (N - z) - s := by omega
    have e₂ : min (N - z - s) (N - (N - z - s)) = min z (N - z) + s := by omega
    rw [e₁, e₂, up, down]
    have h₄ : 2 * (z - s) ≤ N := by omega
    have h₅ : ¬ 2 * (N - z - s) ≤ N := by omega
    simp [h, h₄, h₅]
  · have e₁ : min (z - s) (N - (z - s)) = min z (N - z) + s := by omega
    have e₂ : min (N - z - s) (N - (N - z - s)) = min z (N - z) - s := by omega
    rw [e₁, e₂, up, down]
    have h₄ : ¬ 2 * (z - s) ≤ N := by omega
    have h₅ : 2 * (N - z - s) ≤ N := by omega
    simp [h, h₄, h₅]

private theorem card_mod_le (hℓ : 0 < ℓ) (x U : ℕ) (R : Finset ℕ) :
    #{z ∈ Ico x (x + U) | z % ℓ ∈ R} ≤ #R * (U / ℓ + 1) := by
  have h : #{z ∈ Ico x (x + U) | z % ℓ ∈ R} ≤ #(R ×ˢ range (U / ℓ + 1)) := by
    refine card_le_card_of_injOn (fun z ↦ (z % ℓ, (z - x) / ℓ)) ?_ ?_
    · intro z hz
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hz
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range]
      exact ⟨hz.2, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
    · intro z hz z' hz' h
      simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hz hz'
      simp only [Prod.mk.injEq] at h
      have h₁ := Nat.div_add_mod (z - x) ℓ
      have h₂ := Nat.div_add_mod (z' - x) ℓ
      have h₃ := Nat.mod_lt (z - x) hℓ
      have h₄ := Nat.mod_lt (z' - x) hℓ
      have h₅ : z - x ≡ z' - x [MOD ℓ] := by
        have : z - x + x ≡ z' - x + x [MOD ℓ] := by
          rw [Nat.sub_add_cancel hz.1.1, Nat.sub_add_cancel hz'.1.1]; exact h.1
        exact Nat.ModEq.add_right_cancel' x this
      unfold Nat.ModEq at h₅
      rw [h.2, h₅] at h₁
      omega
  simpa using h

/-- Most integers in a long interval are central. -/
theorem card_not_central_le {q : ℕ} (hℓ : 0 < ℓ) {x U : ℕ} (hx : q ≤ x)
    (hU : x + U + q ≤ N) [DecidablePred (Central N ℓ q)] :
    #{z ∈ Ico x (x + U) | ¬ Central N ℓ q z} ≤ 4 * q * (U / ℓ + 1) + (2 * q + 1) := by
  let R : Finset ℕ := range q ∪ Ico (ℓ - q) ℓ
  let R' : Finset ℕ := R.image fun r ↦ (N + ℓ * N - r) % ℓ
  have hR : #R ≤ 2 * q := by
    refine (card_union_le _ _).trans ?_
    rw [card_range, Nat.card_Ico]; omega
  have hsub : ({z ∈ Ico x (x + U) | ¬ Central N ℓ q z} : Finset ℕ) ⊆
      ({z ∈ Ico x (x + U) | z % ℓ ∈ R} ∪ {z ∈ Ico x (x + U) | z % ℓ ∈ R'}) ∪
        Ico (N / 2 - q) (N / 2 + q + 1) := by
    intro z hz
    simp only [mem_filter, mem_Ico] at hz
    obtain ⟨hz, hc⟩ := hz
    simp only [mem_union, mem_filter, mem_Ico]
    by_contra hcon
    push Not at hcon
    refine hc (central_of (by omega) (by omega) ?_ ?_ (by omega))
    all_goals
      have hl := Nat.mod_lt z hℓ
      have hl' := Nat.mod_lt (N - z) hℓ
      have h₁ := hcon.1.1 hz
      have h₂ := hcon.1.2 hz
      by_cases h : z ≤ N - z
      · rw [min_eq_left h]
        simp only [R, mem_union, mem_range, mem_Ico, not_or] at h₁
        omega
      · rw [min_eq_right (by omega)]
        have h₃ : (N - z) % ℓ ∉ R := by
          intro h₄
          refine h₂ (mem_image.2 ⟨_, h₄, ?_⟩)
          have h₅ := Nat.div_add_mod (N - z) ℓ
          have h₆ : N + ℓ * N - (N - z) % ℓ = z + ℓ * (N + (N - z) / ℓ) := by
            rw [Nat.mul_add]; omega
          rw [h₆, Nat.add_mul_mod_self_left]
        simp only [R, mem_union, mem_range, mem_Ico, not_or] at h₃
        omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h₁ := card_mod_le hℓ x U R
  have h₂ := card_mod_le hℓ x U R'
  have h₃ : #R' ≤ 2 * q := card_image_le.trans hR
  have h₄ := card_union_le ({z ∈ Ico x (x + U) | z % ℓ ∈ R}) ({z ∈ Ico x (x + U) | z % ℓ ∈ R'})
  have h₅ : #(Ico (N / 2 - q) (N / 2 + q + 1)) ≤ 2 * q + 1 := by rw [Nat.card_Ico]; omega
  have h₆ := Nat.mul_le_mul_right (U / ℓ + 1) hR
  have h₇ := Nat.mul_le_mul_right (U / ℓ + 1) h₃
  have h₈ : 4 * q * (U / ℓ + 1) = 2 * q * (U / ℓ + 1) + 2 * q * (U / ℓ + 1) := by ring
  omega

end LittleGrasshopper.Gracious
