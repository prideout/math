/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-! # Small primes avoiding a list of numbers -/

open Finset

namespace LittleGrasshopper.Sliding

theorem two_pow_card_primeFactors_le {n : ℕ} (hn : n ≠ 0) : 2 ^ #n.primeFactors ≤ n := by
  calc 2 ^ #n.primeFactors ≤ ∏ p ∈ n.primeFactors, p :=
        pow_card_le_prod _ _ _ fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

open Real in
theorem le_primeCounting_cube {n : ℕ} (hn : 5 ≤ n) : n ≤ Nat.primeCounting (n ^ 3) := by
  have h := Chebyshev.pi_ge (n ^ 3)
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < log ((n ^ 3 : ℕ) : ℝ) := by
    apply log_pos; push_cast; nlinarith [pow_pos (show (0 : ℝ) < n by linarith) 2]
  have key : (n : ℝ) * log ((n ^ 3 : ℕ) : ℝ) ≤
      ((n ^ 3 : ℕ) : ℝ) * log 2 - log (((n ^ 3 : ℕ) : ℝ) + 1) := by
    have h1 : log (n : ℝ) ≤ n - 1 := log_le_sub_one_of_pos (by linarith)
    have h2 : log (((n ^ 3 : ℕ) : ℝ) + 1) ≤ 3 * n := by
      have : (((n ^ 3 : ℕ) : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 3 := by push_cast; nlinarith
      calc log (((n ^ 3 : ℕ) : ℝ) + 1) ≤ log (((n : ℝ) + 1) ^ 3) :=
            log_le_log (by positivity) this
        _ = 3 * log ((n : ℝ) + 1) := by rw [log_pow]; norm_num
        _ ≤ 3 * n := by
          have := log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by linarith)
          linarith
    have h3 : (0.69 : ℝ) < log 2 := by linarith [log_two_gt_d9]
    push_cast at *
    rw [log_pow]
    push_cast
    have : (n : ℝ) ^ 3 * 0.69 ≤ n ^ 3 * log 2 := by gcongr
    nlinarith [sq_nonneg (n : ℝ), mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 3 * n by linarith),
      mul_nonneg (sq_nonneg (n : ℝ)) (show (0 : ℝ) ≤ n - 5 by linarith)]
  have : (n : ℝ) ≤ Nat.primeCounting (n ^ 3) := by
    refine le_trans ?_ h
    rwa [le_div_iff₀ hlog]
  exact_mod_cast this

/-- A prime below a small bound that divides none of the given numbers. -/
theorem exists_prime_not_dvd (L : Finset ℕ) {k n : ℕ} (hL : ∀ x ∈ L, x ≠ 0 ∧ x < 2 ^ k)
    (hn : 5 ≤ n) (hkn : #L * k < n) : ∃ b ≤ n ^ 3, b.Prime ∧ ∀ x ∈ L, ¬ b ∣ x := by
  classical
  by_contra! hc
  have h1 : Nat.primesLE (n ^ 3) ⊆ L.biUnion Nat.primeFactors := by
    intro b hb
    rw [Nat.mem_primesLE] at hb
    obtain ⟨x, hx, hbx⟩ := hc b hb.1 hb.2
    exact mem_biUnion.2 ⟨x, hx, Nat.mem_primeFactors.2 ⟨hb.2, hbx, (hL x hx).1⟩⟩
  have h2 := card_le_card h1
  rw [Nat.primesLE_card_eq_primeCounting] at h2
  have h3 : #(L.biUnion Nat.primeFactors) ≤ #L * k := by
    refine card_biUnion_le_card_mul _ _ _ fun x hx ↦ ?_
    have := (two_pow_card_primeFactors_le (hL x hx).1).trans_lt (hL x hx).2
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this |>.le
  have := le_primeCounting_cube hn
  omega

end LittleGrasshopper.Sliding
