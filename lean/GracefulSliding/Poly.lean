/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-! # Functions bounded by a polynomial are eventually below powers of two -/

namespace LittleGrasshopper.Sliding

/-- Bounded by a polynomial. -/
def PolyBdd (f : ℕ → ℕ) : Prop := ∃ A e, ∀ l ≥ 1, f l ≤ A * l ^ e

namespace PolyBdd

variable {f g : ℕ → ℕ}

theorem const (A : ℕ) : PolyBdd fun _ ↦ A := ⟨A, 0, by simp⟩

theorem id : PolyBdd fun l ↦ l := ⟨1, 1, by simp⟩

theorem add (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun l ↦ f l + g l := by
  obtain ⟨A, e, h⟩ := hf
  obtain ⟨A', e', h'⟩ := hg
  refine ⟨A + A', e + e', fun l hl ↦ ?_⟩
  have h1 : l ^ e ≤ l ^ (e + e') := Nat.pow_le_pow_right hl (by omega)
  have h2 : l ^ e' ≤ l ^ (e + e') := Nat.pow_le_pow_right hl (by omega)
  rw [add_mul]
  exact add_le_add ((h l hl).trans (by gcongr)) ((h' l hl).trans (by gcongr))

theorem mul (hf : PolyBdd f) (hg : PolyBdd g) : PolyBdd fun l ↦ f l * g l := by
  obtain ⟨A, e, h⟩ := hf
  obtain ⟨A', e', h'⟩ := hg
  refine ⟨A * A', e + e', fun l hl ↦ (Nat.mul_le_mul (h l hl) (h' l hl)).trans_eq (by ring)⟩

theorem pow (hf : PolyBdd f) (n : ℕ) : PolyBdd fun l ↦ f l ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem eventually_le (hf : PolyBdd f) : ∃ M, ∀ l ≥ M, f l ≤ 2 ^ l := by
  obtain ⟨A, e, h⟩ := hf
  have ht := tendsto_pow_const_div_const_pow_of_one_lt e (r := (2 : ℝ)) (by norm_num)
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (A + 1) by positivity))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max M 1, fun l hl ↦ (h l (le_of_max_le_right hl)).trans ?_⟩
  have h1 := hM l (le_of_max_le_left hl)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
  have h2 : (A : ℝ) * (l : ℝ) ^ e ≤ 2 ^ l := by
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) l) e]
  exact_mod_cast h2

end PolyBdd

end LittleGrasshopper.Sliding
