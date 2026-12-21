/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# Numerical estimates for large candidates

Here `r ≥ 256` is the uniformity, `M = ⌈20 log₂ r⌉` is the number of chosen vertices, `t` is the
size of a candidate, and `h = root8 t` is the largest `h` with `h ^ 8 ≤ t`.
-/

namespace LittleGrasshopper.TwoWeight.Large

/-- The largest `h` with `h ^ 8 ≤ t`. -/
def root8 (t : ℕ) : ℕ := Nat.findGreatest (fun h ↦ h ^ 8 ≤ t) t

theorem root8_pow_le (t : ℕ) : root8 t ^ 8 ≤ t := by
  have := Nat.findGreatest_spec (P := fun h ↦ h ^ 8 ≤ t) (Nat.zero_le t) (by simp)
  exact this

theorem lt_root8_succ_pow (t : ℕ) : t < (root8 t + 1) ^ 8 := by
  by_contra h
  push Not at h
  have h1 : root8 t + 1 ≤ t := (Nat.le_self_pow (by norm_num) _).trans h
  have h2 := Nat.le_findGreatest (P := fun h ↦ h ^ 8 ≤ t) h1 h
  change root8 t + 1 ≤ root8 t at h2
  omega

theorem one_le_root8 {t : ℕ} (ht : 1 ≤ t) : 1 ≤ root8 t :=
  Nat.le_findGreatest (P := fun h ↦ h ^ 8 ≤ t) ht (by simpa using ht)

/-! ### The number of chosen vertices -/

theorem pow_twenty_le {r : ℕ} (hr : 256 ≤ r) : r ^ 20 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have h1 : 256 * (r + 1) ≤ 257 * r := by omega
    have h2 : (r + 1) ^ 20 ≤ 2 * r ^ 20 := by
      have h3 := Nat.pow_le_pow_left h1 20
      rw [mul_pow, mul_pow] at h3
      have h4 : 257 ^ 20 ≤ 2 * 256 ^ 20 := by norm_num
      have h5 : 256 ^ 20 * (r + 1) ^ 20 ≤ 256 ^ 20 * (2 * r ^ 20) := by
        calc 256 ^ 20 * (r + 1) ^ 20 ≤ 257 ^ 20 * r ^ 20 := h3
          _ ≤ (2 * 256 ^ 20) * r ^ 20 := Nat.mul_le_mul_right _ h4
          _ = _ := by ring
      exact Nat.le_of_mul_le_mul_left h5 (by norm_num)
    calc (r + 1) ^ 20 ≤ 2 * r ^ 20 := h2
      _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (r + 1) := by rw [pow_succ]; ring

theorem sampleCount_facts {r : ℕ} (hr : 256 ≤ r) :
    r ^ 20 ≤ 2 ^ ⌈20 * Real.logb 2 r⌉₊ ∧ ⌈20 * Real.logb 2 r⌉₊ ≤ r ∧
      160 ≤ ⌈20 * Real.logb 2 r⌉₊ := by
  set M := ⌈20 * Real.logb 2 r⌉₊
  have hr0 : (0 : ℝ) < r := by positivity
  have hle : 20 * Real.logb 2 r ≤ M := Nat.le_ceil _
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (r : ℝ) ^ 20 = 2 ^ (20 * Real.logb 2 r) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hr0]
      norm_num
    have h2 : (r : ℝ) ^ 20 ≤ 2 ^ (M : ℝ) := by
      rw [h1]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    rw [Real.rpow_natCast] at h2
    exact_mod_cast h2
  · rw [Nat.ceil_le]
    have h1 : 20 * Real.logb 2 r = Real.logb 2 (r ^ 20) := by
      rw [Real.logb_pow]; norm_num
    rw [h1, Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast pow_twenty_le hr
  · have h8 : (8 : ℝ) ≤ Real.logb 2 r := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hr0]
      have : (2 : ℝ) ^ (8 : ℝ) = 256 := by norm_num
      rw [this]; exact_mod_cast hr
    have : (160 : ℝ) ≤ M := by linarith
    exact_mod_cast this

/-! ### The two cases of the conditional bound -/

/-- The point probability of a sum of fair labels in a block. -/
noncomputable def pointBound (k : ℕ) : ℝ := min (1 / 2) (1 / √(k : ℝ))

theorem pointBound_nonneg (k : ℕ) : 0 ≤ pointBound k := by
  unfold pointBound; exact le_min (by norm_num) (by positivity)

theorem pointBound_le_half (k : ℕ) : pointBound k ≤ 1 / 2 := min_le_left _ _

theorem pointBound_sq_le {k : ℕ} (hk : 1 ≤ k) : pointBound k ^ 2 ≤ 1 / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : pointBound k ≤ 1 / √(k : ℝ) := min_le_right _ _
  have h2 : pointBound k ^ 2 ≤ (1 / √(k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (pointBound_nonneg k) h1 2
  rwa [div_pow, Real.sq_sqrt hk'.le, one_pow] at h2

/-- **Enough free labels.** -/
theorem fair_numeric {r M t h k : ℕ} (hr : 256 ≤ r) (hrM : r ^ 20 ≤ 2 ^ M) (hM : 34 ≤ M)
    (ht : 1 ≤ t) (hth : t < (h + 1) ^ 8) (hhk : h ≤ 2 * k) (hk : 1 ≤ k) :
    4 * pointBound k ^ (M - 1) ≤ 1 / ((r : ℝ) ^ 5 * (t : ℝ) ^ 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr' : (0 : ℝ) < r := by positivity
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 : pointBound k ^ (M - 1) ≤ (1 / k) ^ 16 * (1 / 2) ^ (M - 33) := by
    have : M - 1 = 2 * 16 + (M - 33) := by omega
    rw [this, pow_add, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (pointBound_sq_le hk) 16)
      (pow_le_pow_left₀ (pointBound_nonneg k) (pointBound_le_half k) _)
      (pow_nonneg (pointBound_nonneg k) _) (by positivity)
  have h2 : 4 * r ^ 5 * t ^ 2 ≤ k ^ 16 * 2 ^ (M - 33) := by
    have h3 : t ^ 2 ≤ 3 ^ 16 * k ^ 16 := by
      calc t ^ 2 ≤ ((h + 1) ^ 8) ^ 2 := Nat.pow_le_pow_left hth.le 2
        _ ≤ ((3 * k) ^ 8) ^ 2 := by gcongr; omega
        _ = 3 ^ 16 * k ^ 16 := by ring
    have h4 : 4 * r ^ 5 * 3 ^ 16 ≤ 2 ^ (M - 33) := by
      have h5 : 2 ^ 33 * (4 * r ^ 5 * 3 ^ 16) ≤ 2 ^ 33 * 2 ^ (M - 33) := by
        have h6 : 2 ^ 35 * 3 ^ 16 ≤ r ^ 15 :=
          (by norm_num : 2 ^ 35 * 3 ^ 16 ≤ 256 ^ 15).trans (Nat.pow_le_pow_left hr 15)
        calc 2 ^ 33 * (4 * r ^ 5 * 3 ^ 16) = (2 ^ 35 * 3 ^ 16) * r ^ 5 := by ring
          _ ≤ r ^ 15 * r ^ 5 := Nat.mul_le_mul_right _ h6
          _ = r ^ 20 := by ring
          _ ≤ 2 ^ M := hrM
          _ = 2 ^ 33 * 2 ^ (M - 33) := by rw [← pow_add]; congr 1; omega
      exact Nat.le_of_mul_le_mul_left h5 (by positivity)
    calc 4 * r ^ 5 * t ^ 2 ≤ 4 * r ^ 5 * (3 ^ 16 * k ^ 16) := Nat.mul_le_mul_left _ h3
      _ = k ^ 16 * (4 * r ^ 5 * 3 ^ 16) := by ring
      _ ≤ k ^ 16 * 2 ^ (M - 33) := Nat.mul_le_mul_left _ h4
  have h2' : (4 : ℝ) * r ^ 5 * t ^ 2 ≤ k ^ 16 * 2 ^ (M - 33) := by exact_mod_cast h2
  calc 4 * pointBound k ^ (M - 1) ≤ 4 * ((1 / k) ^ 16 * (1 / 2) ^ (M - 33)) := by gcongr
    _ = 4 / (k ^ 16 * 2 ^ (M - 33)) := by
        rw [one_div_pow, one_div_pow]; field_simp
    _ ≤ 4 / (4 * r ^ 5 * t ^ 2) := by gcongr
    _ = 1 / ((r : ℝ) ^ 5 * (t : ℝ) ^ 2) := by field_simp

/-- **Many forced labels.** -/
theorem forced_numeric {r M t h m : ℕ} (hr : 256 ≤ r) (hMr : M ≤ r) (ht : 1 ≤ t)
    (hth : t < (h + 1) ^ 8) (h4r : (4 * r) ^ 8 ≤ t) (hm : h + 1 ≤ 2 * m) :
    4 * M * (h.choose m : ℝ) * (4 / (r : ℝ) ^ 4) ^ m ≤ 1 / ((r : ℝ) ^ 5 * (t : ℝ) ^ 2) := by
  have hr' : (0 : ℝ) < r := by positivity
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h4rh : 4 * r < h + 1 := lt_of_pow_lt_pow_left₀ 8 (by omega) (h4r.trans_lt hth)
  have hm513 : 513 ≤ m := by omega
  have hch : h.choose m ≤ 4 ^ m := by
    calc h.choose m ≤ 2 ^ h := Nat.choose_le_two_pow h m
      _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 ^ m := by rw [pow_mul]; norm_num
  have hpow : 2 * m ≤ 2 ^ m := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have := (Nat.lt_two_pow_self (n := m'))
    rw [pow_succ]; omega
  have hkey : 4 * r ^ 6 * t ^ 2 * 4 ^ m * 4 ^ m ≤ (r ^ 4) ^ m := by
    have h1 : t ^ 2 ≤ 2 ^ (16 * m) := by
      calc t ^ 2 ≤ ((h + 1) ^ 8) ^ 2 := Nat.pow_le_pow_left hth.le 2
        _ ≤ ((2 ^ m) ^ 8) ^ 2 := by gcongr; omega
        _ = 2 ^ (16 * m) := by rw [← pow_mul, ← pow_mul]; ring_nf
    have h2 : (4 : ℕ) ^ m * 4 ^ m = 2 ^ (4 * m) := by
      rw [← mul_pow, pow_mul]
      norm_num
    obtain ⟨m', hm'⟩ : ∃ m', 4 * m = m' + 6 := ⟨4 * m - 6, by omega⟩
    calc 4 * r ^ 6 * t ^ 2 * 4 ^ m * 4 ^ m = r ^ 6 * (4 * t ^ 2 * (4 ^ m * 4 ^ m)) := by ring
      _ ≤ r ^ 6 * (4 * 2 ^ (16 * m) * 2 ^ (4 * m)) := by rw [h2]; gcongr
      _ = r ^ 6 * 2 ^ (20 * m + 2) := by
          rw [show 20 * m + 2 = 2 + (16 * m + 4 * m) by ring, pow_add 2 2, pow_add]; ring
      _ ≤ r ^ 6 * 2 ^ (8 * m') :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = r ^ 6 * 256 ^ m' := by rw [pow_mul]; norm_num
      _ ≤ r ^ 6 * r ^ m' := by gcongr
      _ = (r ^ 4) ^ m := by rw [← pow_mul, hm', pow_add]; ring
  have hkey' : (4 : ℝ) * r ^ 6 * t ^ 2 * 4 ^ m * 4 ^ m ≤ (r ^ 4) ^ m := by exact_mod_cast hkey
  have hch' : (h.choose m : ℝ) ≤ 4 ^ m := by exact_mod_cast hch
  have hMr' : (M : ℝ) ≤ r := by exact_mod_cast hMr
  rw [div_pow, le_div_iff₀ (by positivity)]
  have hR : (0 : ℝ) < (r ^ 4) ^ m := by positivity
  rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one hR]
  calc 4 * (M : ℝ) * (h.choose m : ℝ) * 4 ^ m * ((r : ℝ) ^ 5 * (t : ℝ) ^ 2)
      ≤ 4 * (r : ℝ) * 4 ^ m * 4 ^ m * ((r : ℝ) ^ 5 * (t : ℝ) ^ 2) := by gcongr
    _ = 4 * (r : ℝ) ^ 6 * (t : ℝ) ^ 2 * 4 ^ m * 4 ^ m := by ring
    _ ≤ ((r : ℝ) ^ 4) ^ m := hkey'

/-! ### Sizes of witnesses and the greedy choice -/

/-- The witnesses replacing a candidate have a smaller total size. -/
theorem witness_size_lt {r t h m τ : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hh : h ^ 8 ≤ t)
    (hm : m ≤ h) (hτ : (4 * r * τ) ^ 8 ≤ t) : m * τ < t := by
  by_contra hle
  push Not at hle
  have h1 : (4 * r) ^ 8 * (m * τ) ^ 8 ≤ t ^ 2 := by
    calc (4 * r) ^ 8 * (m * τ) ^ 8 = m ^ 8 * (4 * r * τ) ^ 8 := by ring
      _ ≤ h ^ 8 * t := Nat.mul_le_mul (Nat.pow_le_pow_left hm 8) hτ
      _ ≤ t * t := Nat.mul_le_mul_right t hh
      _ = t ^ 2 := by ring
  have h2 : (4 * r) ^ 8 * t ^ 8 ≤ t ^ 2 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 8)).trans h1
  have h3 : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right ht (by norm_num)
  have h4 : 2 * t ^ 8 ≤ (4 * r) ^ 8 * t ^ 8 := by
    refine Nat.mul_le_mul_right _ ?_
    calc 2 ≤ (4 * 1) ^ 8 := by norm_num
      _ ≤ (4 * r) ^ 8 := by gcongr
  have h5 : 0 < t ^ 8 := by positivity
  omega

/-- The greedy choice of reserved labels succeeds. -/
theorem greedy_numeric {r M t h c : ℕ} (hr : 1 ≤ r) (hMr : M ≤ r) (hh : h ^ 8 ≤ t)
    (hc : c ^ 3 ≤ t) (h4r : (4 * r) ^ 8 ≤ t) : 2 * (M * h * (c * c)) ≤ t := by
  have h1 : (2 * (M * h * (c * c))) ^ 24 ≤ t ^ 24 := by
    calc (2 * (M * h * (c * c))) ^ 24 = 2 ^ 24 * M ^ 24 * (h ^ 8) ^ 3 * (c ^ 3) ^ 16 := by ring
      _ ≤ 2 ^ 24 * r ^ 24 * t ^ 3 * t ^ 16 := by gcongr
      _ = (2 ^ 24 * r ^ 24) * t ^ 19 := by ring
      _ ≤ ((4 * r) ^ 8) ^ 5 * t ^ 19 := by
          refine Nat.mul_le_mul_right _ ?_
          calc 2 ^ 24 * r ^ 24 ≤ 2 ^ 80 * r ^ 40 := by
                refine Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hr (by norm_num))
            _ = ((4 * r) ^ 8) ^ 5 := by ring
      _ ≤ t ^ 5 * t ^ 19 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h4r 5)
      _ = t ^ 24 := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1

end LittleGrasshopper.TwoWeight.Large
