/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Build

/-!
# Inequalities between the constants

Elementary estimates for the choice of the constants. Here `m` is the number of edges, `U` the
length of a window, `s` the number of central labels in a window, and `W = U - 2 ℓ`.
-/

open Finset Filter

namespace LittleGrasshopper.Gracious

theorem eventually_le_mul (a : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ m : ℕ in atTop, a ≤ c * m :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop a

theorem sub_le_cast_sub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  have : a ≤ (a - b) + b := by omega
  have : (a : ℝ) ≤ ((a - b : ℕ) : ℝ) + b := by exact_mod_cast this
  linarith

/-- Nearly all labels in a window are central. -/
theorem le_central {U ℓ q : ℕ} {ε : ℝ} (hε : 0 < ε) (hq : 0 < q) (h₁ : 64 * q ≤ ε * ℓ)
    (h₂ : 16 * (6 * q + 1) ≤ ε * U) : (1 - ε / 8) * U ≤ central U ℓ q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hℓ : (0 : ℝ) < ℓ := by
    by_contra h
    have : (ℓ : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this] at h₁
    linarith
  have h₃ : 64 * q * ((U / ℓ : ℕ) : ℝ) ≤ ε * U := by
    have h : ((U / ℓ : ℕ) : ℝ) * ℓ ≤ U := by exact_mod_cast Nat.div_mul_le_self U ℓ
    calc 64 * q * ((U / ℓ : ℕ) : ℝ) ≤ ε * ℓ * ((U / ℓ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)
      _ = ε * (((U / ℓ : ℕ) : ℝ) * ℓ) := by ring
      _ ≤ ε * U := mul_le_mul_of_nonneg_left h hε.le
  refine le_trans ?_ (sub_le_cast_sub _ _)
  push_cast
  linarith

/-- The total density is less than one. -/
theorem density_le {φ ε ε₁ m N s U : ℝ} (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 8) (hε : 8 * ε₁ ≤ ε)
    (hφ : 0 ≤ φ) (hm : 0 < m) (hN : 0 < N) (hU : 0 < U) (hs : (1 - ε₁ / 8) * U ≤ s)
    (h : (1 + ε) * φ * m ≤ N) :
    φ * U ^ 2 / (s ^ 2 * N) * ((1 + ε₁) * m) ≤ 1 - ε₁ / 2 := by
  have hs₀ : 0 < s := lt_of_lt_of_le (by nlinarith) hs
  have hUs : U ^ 2 ≤ (1 + ε₁) * s ^ 2 := by
    have h₁ : ((1 - ε₁ / 8) * U) ^ 2 ≤ s ^ 2 := by gcongr; nlinarith
    have h₂ : 1 ≤ (1 + ε₁) * (1 - ε₁ / 8) ^ 2 := by nlinarith [mul_pos hε₁ hε₁]
    nlinarith [sq_nonneg U, mul_le_mul_of_nonneg_right h₂ (sq_nonneg U)]
  have hφm : 0 ≤ φ * m := mul_nonneg hφ hm.le
  have h₁ : (1 + 8 * ε₁) * (φ * m) ≤ N := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc φ * U ^ 2 * ((1 + ε₁) * m) = U ^ 2 * ((1 + ε₁) * (φ * m)) := by ring
    _ ≤ (1 + ε₁) * s ^ 2 * ((1 + ε₁) * (φ * m)) := by gcongr
    _ = s ^ 2 * ((1 + ε₁) ^ 2 * (φ * m)) := by ring
    _ ≤ s ^ 2 * ((1 - ε₁ / 2) * ((1 + 8 * ε₁) * (φ * m))) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
        have h₂ : (1 + ε₁) ^ 2 ≤ (1 - ε₁ / 2) * (1 + 8 * ε₁) := by nlinarith
        exact (mul_le_mul_of_nonneg_right h₂ hφm).trans_eq (by ring)
    _ ≤ s ^ 2 * ((1 - ε₁ / 2) * N) := by gcongr; linarith
    _ = _ := by ring

/-- The number of near-coincidences at one vertex. -/
theorem bad_le {m b W ℓ C n : ℕ} {lam : ℝ} (hlam : 0 < lam) (hm : 0 < m) (hn : n ≤ 2 * m)
    (hW : lam / 4 * m ≤ W)
    (h : m * b * W ≤ 4 * ℓ * (m * ((2 * C + 1) ^ 2 * n) + 2 * ((2 * C + 1) ^ 2 * n) ^ 2)) :
    (b : ℝ) ≤ 16 * ℓ * (2 * (2 * C + 1) ^ 2 + 2 * (2 * (2 * C + 1) ^ 2) ^ 2) / lam := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h₁ : (m * b * W : ℝ) ≤
      4 * ℓ * (m * ((2 * C + 1) ^ 2 * (2 * m)) + 2 * ((2 * C + 1) ^ 2 * (2 * m)) ^ 2) := by
    have h' := Nat.cast_le (α := ℝ) |>.2 h
    push_cast at h'
    refine h'.trans ?_
    have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
    gcongr
  have h₂ : (m : ℝ) * b * (lam / 4 * m) ≤ m * b * W := by gcongr
  rw [le_div_iff₀ hlam]
  have h₃ := h₂.trans h₁
  have h₄ : (m : ℝ) ^ 2 * (b * lam) ≤
      m ^ 2 * (16 * ℓ * (2 * (2 * C + 1) ^ 2 + 2 * (2 * (2 * C + 1) ^ 2) ^ 2)) := by
    nlinarith
  exact le_of_mul_le_mul_left h₄ (by positivity)

/-- The number of near-coincidences between two vertices. -/
theorem close_le' {m b W ℓ C n d : ℕ} {lam θ : ℝ} (hlam : 0 < lam) (hm : 0 < m)
    (hn : n ≤ 2 * m) (hd : (d : ℝ) ≤ θ * m) (hW : lam / 4 * m ≤ W)
    (h : b * W ≤ 4 * ℓ * (m * ((2 * C + 1) ^ 2 * n) + 2 * ((2 * C + 1) ^ 2 * n) ^ 2) +
      W * ((2 * C + 1) ^ 4 * (d * (2 * C * n)))) :
    (b : ℝ) ≤ 16 * ℓ * (2 * (2 * C + 1) ^ 2 + 2 * (2 * (2 * C + 1) ^ 2) ^ 2) / lam * m +
      (2 * C + 1) ^ 4 * (4 * C) * θ * m ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
  have hW₀ : (0 : ℝ) < W := lt_of_lt_of_le (by positivity) hW
  have hθ : 0 ≤ θ * m := (Nat.cast_nonneg d).trans hd
  set c : ℝ := 2 * (2 * C + 1) ^ 2 + 2 * (2 * (2 * C + 1) ^ 2) ^ 2 with hc
  have h₁ : (b * W : ℝ) ≤ 4 * ℓ * (c * m ^ 2) +
      W * ((2 * C + 1) ^ 4 * (4 * C) * θ * m ^ 2) := by
    have h' := Nat.cast_le (α := ℝ) |>.2 h
    push_cast at h'
    refine h'.trans ?_
    calc _ ≤ 4 * ℓ * (m * ((2 * C + 1) ^ 2 * (2 * m)) + 2 * ((2 * C + 1) ^ 2 * (2 * m)) ^ 2) +
          W * ((2 * C + 1) ^ 4 * (θ * m * (2 * C * (2 * m)))) := by gcongr
      _ = _ := by rw [hc]; ring
  have h₂ : 4 * ℓ * (c * m ^ 2) ≤ W * (16 * ℓ * c / lam * m) := by
    calc 4 * ℓ * (c * m ^ 2) = lam / 4 * m * (16 * ℓ * c / lam * m) := by field_simp; ring
      _ ≤ _ := by gcongr
  refine le_of_mul_le_mul_right ?_ hW₀
  linarith

/-- The three final estimates. -/
theorem final_le {m k ℓ s c B δ ζ lam : ℝ} (hm : 0 < m) (hk : 0 < k) (hℓ : 0 ≤ ℓ) (hc : 0 ≤ c)
    (hB : 0 ≤ B) (hδ : 0 < δ) (hlam : 0 < lam) (hs : lam / 4 * m ≤ s)
    (n₁ : 576 * k ^ 2 * ℓ / lam ^ 2 + 8 * B / lam ≤ δ * m) (n₂ : 24 * k * ℓ / lam ≤ δ * m)
    (n₃ : k * (24 * k * ℓ / lam + B) ≤ ζ * lam / 2 * m) :
    (3 * k * m) ^ 2 * (4 * ℓ / s ^ 2) + (B * m + c * (δ * lam / (8 * (c + 1))) * m ^ 2) * (2 / s) ≤
        δ * (2 * m) ∧
      k * (3 * m) * (2 * ℓ / s) ≤ δ * (2 * m) ∧
      k * (3 * k * m * (2 * ℓ / s) + B + ζ * lam / (16 * k) * (8 * m)) ≤ ζ * lam * m := by
  have hs₀ : 0 < lam / 4 * m := by positivity
  have hs₁ : 0 < s := hs₀.trans_le hs
  have hinv : 1 / s ≤ 4 / (lam * m) := by
    rw [div_le_div_iff₀ hs₁ (by positivity)]; linarith
  have h₂ : 3 * k * m * (2 * ℓ / s) ≤ 24 * k * ℓ / lam := by
    calc 3 * k * m * (2 * ℓ / s) = 6 * k * m * ℓ * (1 / s) := by ring
      _ ≤ 6 * k * m * ℓ * (4 / (lam * m)) := by gcongr
      _ = _ := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have h₃ : (3 * k * m) ^ 2 * (4 * ℓ / s ^ 2) ≤ 576 * k ^ 2 * ℓ / lam ^ 2 := by
      calc (3 * k * m) ^ 2 * (4 * ℓ / s ^ 2) = 36 * k ^ 2 * m ^ 2 * ℓ * (1 / s) ^ 2 := by
            field_simp; ring
        _ ≤ 36 * k ^ 2 * m ^ 2 * ℓ * (4 / (lam * m)) ^ 2 := by gcongr
        _ = _ := by field_simp; ring
    have h₄ : (B * m + c * (δ * lam / (8 * (c + 1))) * m ^ 2) * (2 / s) ≤
        8 * B / lam + δ * m := by
      calc (B * m + c * (δ * lam / (8 * (c + 1))) * m ^ 2) * (2 / s) =
            2 * (B * m + c * (δ * lam / (8 * (c + 1))) * m ^ 2) * (1 / s) := by ring
        _ ≤ 2 * (B * m + c * (δ * lam / (8 * (c + 1))) * m ^ 2) * (4 / (lam * m)) := by gcongr
        _ = 8 * B / lam + δ * m * (c / (c + 1)) := by field_simp; ring
        _ ≤ 8 * B / lam + δ * m * 1 := by
            gcongr
            exact (div_le_one (by positivity)).2 (by linarith)
        _ = _ := by ring
    linarith
  · have h₃ : k * (3 * m) * (2 * ℓ / s) = 3 * k * m * (2 * ℓ / s) := by ring
    have : 0 < δ * m := by positivity
    linarith
  · have h₃ : ζ * lam / (16 * k) * (8 * m) = ζ * lam / 2 * m / k := by field_simp; ring
    calc _ ≤ k * (24 * k * ℓ / lam + B + ζ * lam / 2 * m / k) := by rw [h₃]; gcongr
      _ = k * (24 * k * ℓ / lam + B) + ζ * lam / 2 * m := by field_simp
      _ ≤ _ := by linarith

end LittleGrasshopper.Gracious
