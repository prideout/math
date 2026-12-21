/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.LargeNumeric

/-!
# Numerical estimates for hypergraphs with small intersections

Here `s ^ 4 ≤ r < (s + 1) ^ 4`, candidates of size at most `s` are small, `K = O(log r)` bounds the
number of undecided labels of a small candidate, and `h = root16 t` labels are reserved at each of
the `512` chosen vertices of a large candidate of size `t > s`. The estimates hold for
`s ≥ 2 ^ 256`, that is, for `r ≥ 2 ^ 1024`.
-/

namespace LittleGrasshopper.TwoWeight.Large

/-- The largest `h` with `h ^ 16 ≤ t`. -/
def root16 (t : ℕ) : ℕ := Nat.sqrt (root8 t)

theorem root16_sq_le (t : ℕ) : root16 t ^ 2 ≤ root8 t := Nat.sqrt_le' _

theorem root16_le (t : ℕ) : root16 t ≤ root8 t := Nat.sqrt_le_self _

theorem lt_root16_succ_pow (t : ℕ) : t < (root16 t + 1) ^ 16 := by
  calc t < (root8 t + 1) ^ 8 := lt_root8_succ_pow t
    _ ≤ ((root16 t + 1) ^ 2) ^ 8 := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' _) 8
    _ = (root16 t + 1) ^ 16 := by ring

/-- The parameters `s` and `K` for a given large `r`. -/
theorem exists_params {r : ℕ} (hr : (2 ^ 256) ^ 4 ≤ r) : ∃ s K : ℕ, 2 ^ 256 ≤ s ∧ s ^ 4 ≤ r ∧
    r < (s + 1) ^ 4 ∧ 1 ≤ K ∧ r ^ 3 ≤ 2 ^ K ∧ 2 ^ 34 * K ^ 2 ≤ s := by
  set s := Nat.sqrt (Nat.sqrt r)
  have h1 : s ^ 4 ≤ r := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ Nat.sqrt r ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) 2
      _ ≤ r := Nat.sqrt_le' _
  have h2 : r < (s + 1) ^ 4 := by
    calc r < (Nat.sqrt r + 1) ^ 2 := Nat.lt_succ_sqrt' _
      _ ≤ ((s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (Nat.lt_succ_sqrt' _) 2
      _ = (s + 1) ^ 4 := by ring
  have hs : 2 ^ 256 ≤ s := by
    have : (2 ^ 256) ^ 4 < (s + 1) ^ 4 := hr.trans_lt h2
    exact Nat.lt_succ_iff.mp (lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) this)
  set l := Nat.log 2 (s + 1)
  have hl : 256 ≤ l := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hl1 : 2 ^ l ≤ s + 1 := Nat.pow_log_le_self 2 (by omega)
  have hl2 : s + 1 < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨s, 12 * (l + 1), hs, h1, h2, by omega, ?_, ?_⟩
  · calc r ^ 3 ≤ ((s + 1) ^ 4) ^ 3 := Nat.pow_le_pow_left h2.le 3
      _ = (s + 1) ^ 12 := by ring
      _ ≤ (2 ^ (l + 1)) ^ 12 := Nat.pow_le_pow_left hl2.le 12
      _ = 2 ^ (12 * (l + 1)) := by rw [← pow_mul, mul_comm]
  · have key : ∀ l : ℕ, 256 ≤ l → 2 ^ 34 * (12 * (l + 1)) ^ 2 + 1 ≤ 2 ^ l := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => norm_num
      | succ l hl ih =>
        have : 2 ^ 34 * (12 * (l + 1 + 1)) ^ 2 + 1 ≤ 2 * (2 ^ 34 * (12 * (l + 1)) ^ 2 + 1) := by
          nlinarith
        calc _ ≤ 2 * (2 ^ 34 * (12 * (l + 1)) ^ 2 + 1) := this
          _ ≤ 2 * 2 ^ l := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (l + 1) := by rw [pow_succ]; ring
    have := key l hl
    omega

/-- The total weight of the constraints at any edge. -/
noncomputable def smallRho (r s K : ℕ) : ℝ := 44 * K * s / r

theorem smallRho_nonneg (r s K : ℕ) : 0 ≤ smallRho r s K := by unfold smallRho; positivity

section

variable {r s K : ℕ} (hs : 2 ^ 256 ≤ s) (hsr : s ^ 4 ≤ r) (hKs : 2 ^ 34 * K ^ 2 ≤ s)

include hs hsr hKs

theorem mul_smallRho_le : (K : ℝ) * smallRho r s K ≤ 1 / 2 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hsr
  have h1 : 88 * K ^ 2 * s ≤ r := by
    calc 88 * K ^ 2 * s ≤ 2 ^ 34 * K ^ 2 * s := by gcongr; norm_num
      _ ≤ s * s := Nat.mul_le_mul_right s hKs
      _ = s ^ 2 := by ring
      _ ≤ s ^ 4 := Nat.pow_le_pow_right hs0 (by norm_num)
      _ ≤ r := hsr
  have h1' : (88 : ℝ) * K ^ 2 * s ≤ r := by exact_mod_cast h1
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  unfold smallRho
  rw [mul_div_assoc', div_le_div_iff₀ hr0' two_pos]
  linarith

theorem four_smallRho_le : 4 * smallRho r s K ≤ 1 / 2 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hsr
  have h1 : 352 * K * s ≤ r := by
    calc 352 * K * s ≤ 2 ^ 34 * K ^ 2 * s := by
          gcongr
          · norm_num
          · exact Nat.le_self_pow (by norm_num) K
      _ ≤ s * s := Nat.mul_le_mul_right s hKs
      _ = s ^ 2 := by ring
      _ ≤ s ^ 4 := Nat.pow_le_pow_right hs0 (by norm_num)
      _ ≤ r := hsr
  have h1' : (352 : ℝ) * K * s ≤ r := by exact_mod_cast h1
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  unfold smallRho
  rw [mul_div_assoc', div_le_div_iff₀ hr0' two_pos]
  linarith

/-- The dropped weight, if the size `t` of the large candidate is below `(4 r s) ^ 8`. -/
theorem reserved_smallRho_le {h : ℕ} (hh : h ^ 2 ≤ 4 * r * s) :
    (512 * h : ℝ) * smallRho r s K ≤ 1 / 2 := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hsr
  have h1 : 45056 * h * K * s ≤ r := by
    refine (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).mp ?_
    calc (45056 * h * K * s) ^ 2 = 45056 ^ 2 * K ^ 2 * s ^ 2 * h ^ 2 := by ring
      _ ≤ 45056 ^ 2 * K ^ 2 * s ^ 2 * (4 * r * s) := Nat.mul_le_mul_left _ hh
      _ = (4 * 45056 ^ 2) * K ^ 2 * (s ^ 3 * r) := by ring
      _ ≤ 2 ^ 34 * K ^ 2 * (s ^ 3 * r) := by gcongr; norm_num
      _ ≤ s * (s ^ 3 * r) := Nat.mul_le_mul_right _ hKs
      _ = s ^ 4 * r := by ring
      _ ≤ r * r := Nat.mul_le_mul_right _ hsr
      _ = r ^ 2 := by ring
  have h1' : (45056 : ℝ) * h * K * s ≤ r := by exact_mod_cast h1
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  unfold smallRho
  rw [mul_div_assoc', div_le_div_iff₀ hr0' two_pos]
  linarith

end

theorem linear_le_two_pow {l : ℕ} (hl : 15 ≤ l) : 11 + 224 * (l + 2) ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    rw [pow_succ]
    linarith

theorem pow_le_two_pow {m : ℕ} (hm : 2 ^ 15 ≤ m) : 2 ^ 11 * (2 * m) ^ 224 ≤ 2 ^ m := by
  set l := Nat.log 2 m
  have hl : 15 ≤ l := Nat.le_log_of_pow_le (by norm_num) hm
  have hl1 : 2 ^ l ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hl2 : m < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h1 : 2 * m ≤ 2 ^ (l + 2) := by
    rw [pow_succ]; omega
  have h2 : (2 * m) ^ 224 ≤ 2 ^ ((l + 2) * 224) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h1 224
  have h3 := Nat.mul_le_mul_left (2 ^ 11) h2
  rw [← pow_add] at h3
  exact h3.trans (Nat.pow_le_pow_right two_pos (by have := linear_le_two_pow hl; linarith))

/-- **The two cases of the conditional bound** for a large candidate. -/
theorem large_numeric {r s t : ℕ} {ρ : ℝ} (hs : 2 ^ 256 ≤ s) (hr0 : 1 ≤ r)
    (hrs : r < (s + 1) ^ 4) (hst : s < t) (hρ0 : 0 ≤ ρ) (hρ : 4 * ρ ≤ 1 / 2) :
    2 * (pointBound ((root16 t + 1) / 2) ^ (512 - 1) + (512 : ℕ) *
      ((root16 t).choose (root16 t + 1 - (root16 t + 1) / 2) : ℝ) *
        ρ ^ (root16 t + 1 - (root16 t + 1) / 2)) ≤ 1 / ((r : ℝ) ^ 3 * (t : ℝ) ^ 2) := by
  have hlt := lt_root16_succ_pow t
  generalize root16 t = h at *
  have hh : 2 ^ 16 ≤ h := by
    have : (2 ^ 16) ^ 16 < (h + 1) ^ 16 := by
      rw [← pow_mul]; exact (hs.trans_lt hst).trans hlt
    exact Nat.lt_succ_iff.mp (lt_of_pow_lt_pow_left₀ 16 (Nat.zero_le _) this)
  have hbound : r ^ 3 * t ^ 2 ≤ (h + 1) ^ 224 := by
    calc r ^ 3 * t ^ 2 ≤ (t ^ 4) ^ 3 * t ^ 2 := by
          gcongr; exact hrs.le.trans (Nat.pow_le_pow_left hst 4)
      _ = t ^ 14 := by ring
      _ ≤ ((h + 1) ^ 16) ^ 14 := Nat.pow_le_pow_left hlt.le 14
      _ = (h + 1) ^ 224 := by rw [← pow_mul]
  have ht0 : 0 < t := by omega
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have ht0' : (0 : ℝ) < t := by exact_mod_cast ht0
  have hq : (1 : ℝ) / (h + 1) ^ 224 ≤ 1 / ((r : ℝ) ^ 3 * (t : ℝ) ^ 2) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast hbound
  refine le_trans ?_ hq
  -- Enough fair labels.
  have h1 : 4 * pointBound ((h + 1) / 2) ^ (512 - 1) ≤ (1 : ℝ) / (h + 1) ^ 224 := by
    obtain ⟨k, hk⟩ : ∃ k, k = (h + 1) / 2 := ⟨_, rfl⟩
    have hk15 : 2 ^ 15 ≤ k := by omega
    have hk3 : h + 1 ≤ 3 * k := by omega
    rw [← hk]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h2 : pointBound k ^ (512 - 1) ≤ (1 / k : ℝ) ^ 255 := by
      calc pointBound k ^ (512 - 1) = (pointBound k ^ 2) ^ 255 * pointBound k := by
            rw [← pow_mul, ← pow_succ]
        _ ≤ (1 / k : ℝ) ^ 255 * 1 :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (pointBound_sq_le (by omega)) _)
              ((pointBound_le_half k).trans (by norm_num)) (pointBound_nonneg k) (by positivity)
        _ = (1 / k : ℝ) ^ 255 := mul_one _
    have h3 : 4 * (h + 1) ^ 224 ≤ k ^ 255 := by
      calc 4 * (h + 1) ^ 224 ≤ 4 * (3 * k) ^ 224 := by gcongr
        _ = (4 * 3 ^ 224) * k ^ 224 := by rw [mul_pow, mul_assoc]
        _ ≤ (2 ^ 15) ^ 31 * k ^ 224 := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ k ^ 31 * k ^ 224 := by gcongr
        _ = k ^ 255 := by rw [← pow_add]
    have h3' : (4 : ℝ) * (h + 1) ^ 224 ≤ k ^ 255 := by exact_mod_cast h3
    calc 4 * pointBound k ^ (512 - 1) ≤ 4 * (1 / k : ℝ) ^ 255 :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 4 / (k : ℝ) ^ 255 := by rw [one_div_pow, mul_one_div]
      _ ≤ 1 / ((h : ℝ) + 1) ^ 224 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact h3'
  -- Many forced labels.
  have h2 : 4 * (((512 : ℕ) : ℝ) * (h.choose (h + 1 - (h + 1) / 2) : ℝ) *
      ρ ^ (h + 1 - (h + 1) / 2)) ≤ (1 : ℝ) / (h + 1) ^ 224 := by
    obtain ⟨m, hm⟩ : ∃ m, m = h + 1 - (h + 1) / 2 := ⟨_, rfl⟩
    have hm15 : 2 ^ 15 ≤ m := by omega
    have hhm : h + 1 ≤ 2 * m := by omega
    rw [← hm]
    have h3 : (h.choose m : ℝ) ≤ 4 ^ m := by
      have : h.choose m ≤ 4 ^ m := by
        calc h.choose m ≤ 2 ^ h := Nat.choose_le_two_pow h m
          _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 ^ m := by rw [pow_mul]; norm_num
      exact_mod_cast this
    have h4 : (2 : ℝ) ^ 11 * (h + 1) ^ 224 ≤ 2 ^ m := by
      have : 2 ^ 11 * (h + 1) ^ 224 ≤ 2 ^ m :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhm 224)).trans (pow_le_two_pow hm15)
      exact_mod_cast this
    calc 4 * (((512 : ℕ) : ℝ) * (h.choose m : ℝ) * ρ ^ m)
        ≤ 4 * (((512 : ℕ) : ℝ) * 4 ^ m * ρ ^ m) := by gcongr
      _ = 2 ^ 11 * (4 * ρ) ^ m := by rw [mul_pow]; push_cast; ring
      _ ≤ 2 ^ 11 * (1 / 2 : ℝ) ^ m := by gcongr
      _ = 2 ^ 11 / (2 : ℝ) ^ m := by rw [one_div_pow, mul_one_div]
      _ ≤ 1 / ((h : ℝ) + 1) ^ 224 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact h4
  linarith

end LittleGrasshopper.TwoWeight.Large
