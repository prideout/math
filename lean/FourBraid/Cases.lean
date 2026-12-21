/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Eigen

/-!
# Theorem 2

At `x` with `x²` a primitive tenth root of unity, the Jones trace formula of a four-braid knot
with `V(x) = 1` becomes the identity (5) in `𝒪 = ℤ[q]`. Replacing the braid by its inverse
conjugates the identity, so it suffices to rule out writhes `5, 7, 9` modulo `20`. For each of
these, the identity gives the trace `a` of `M` from the trace `b` of `N`, which takes one of
nine values. Twenty of the twenty-seven cases fail the quartic test; the other seven are ruled
out by the local arguments at `ρ`.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

namespace Cyclo

open Matrix LaurentPolynomial

/-! ### The identity in `𝒪` -/

/-- `t = -q` as a unit. -/
noncomputable def tU : 𝒪ˣ := -qU

@[simp] theorem tU_val : (tU : 𝒪) = t := by simp [tU, t]

theorem tU_pow_ten : tU ^ 10 = 1 :=
  Units.ext (by simp [t, show (-q) ^ 10 = (q ^ 5) ^ 2 by ring, q_pow_five])

theorem tU_zpow_emod (k : ℤ) : tU ^ k = tU ^ (k % 10) := by
  have h : tU ^ (10 : ℤ) = 1 := by rw [zpow_ofNat, tU_pow_ten]
  conv_lhs => rw [show k = k % 10 + 10 * (k / 10) by omega, _root_.zpow_add, _root_.zpow_mul, h,
    _root_.one_zpow, mul_one]

theorem emb_unit_zpow {y : ℂ} (hy : IsPrimitiveRoot y 5) (u : 𝒪ˣ) (n : ℤ) :
    emb hy ((u ^ n : 𝒪ˣ) : 𝒪) = emb hy u ^ n := by
  have h := Units.val_zpow_eq_zpow_val (Units.map (emb hy).toMonoidHom u) n
  rw [← map_zpow, Units.coe_map, Units.coe_map] at h
  exact h

/-- The Jones trace formula at `x`, when `V(x) = 1`, as an identity in `𝒪`. -/
theorem word_identity {V : Braid → LaurentPolynomial ℤ} (hV : IsJones V) {x : ℂˣ}
    (hx : IsPrimitiveRoot ((x : ℂ) ^ 2) 10) {w : List (Fin 3 × Bool)}
    (h1 : eval₂ (Int.castRingHom ℂ) x (V ⟨3, w⟩) = 1) {k : ℤ} (hk : wr w = 2 * k + 1) :
    (1 - s) * (word (burauA t) w).trace + (word (burauB t) w).trace =
      2 * s + ((tU ^ (-k) : 𝒪ˣ) : 𝒪) + ((tU ^ (-k - 1) : 𝒪ˣ) : 𝒪) := by
  set X : ℂ := (x : ℂ) with hXdef
  have hX : X ≠ 0 := x.ne_zero
  have hu : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have h5 : (X ^ 2) ^ 5 = -1 :=
    (hx.pow_of_dvd (p := 5) (by norm_num) (by norm_num)).eq_neg_one_of_two_right
  have hy : IsPrimitiveRoot (-X ^ 2) 5 := by
    have := (hx.pow_of_dvd (p := 2) (by norm_num) (by norm_num)).pow_of_coprime 3 (by norm_num)
    convert this using 1
    linear_combination (-X ^ 2) * h5
  have hft : emb hy t = X ^ 2 := by simp [t]
  have hz : X - X⁻¹ ≠ 0 := by
    intro h0
    refine hx.pow_ne_one_of_pos_of_lt (l := 1) one_ne_zero (by norm_num) ?_
    have : X * (X - X⁻¹) = 0 := by rw [h0, mul_zero]
    rw [mul_sub, mul_inv_cancel₀ hX] at this
    linear_combination this
  have htr := jones_trace x hz (hV.eval x) w
  simp only [traceSum] at htr
  change -((X + X⁻¹) * eval₂ (Int.castRingHom ℂ) x (V ⟨3, w⟩)) * (-X)⁻¹ ^ wr w = _ at htr
  rw [h1, mul_one, hk, ← hXdef] at htr
  have hA : (wordMatrix (burauA (X ^ 2)) (X ^ 2) w).trace = emb hy (word (burauA t) w).trace := by
    rw [← trace_map, map_word, hft]
    congr 2
    funext i
    rw [map_burauA, hft]
  have hB : (wordMatrix (burauB (X ^ 2)) (X ^ 2) w).trace = emb hy (word (burauB t) w).trace := by
    rw [← trace_map, map_word, hft]
    congr 2
    funext i
    rw [map_burauB, hft]
  rw [hA, hB] at htr
  apply emb_injective hy
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, emb_unit_zpow, tU_val, hft]
  have hs : emb hy s = (X ^ 2) ^ 4 - X ^ 2 := by simp [s]; ring
  have hinv : (X ^ 2)⁻¹ = -(X ^ 2) ^ 4 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -h5)
  have hXi : X⁻¹ ^ 2 = -(X ^ 2) ^ 4 := by rw [inv_pow, hinv]
  have hpow : (-X)⁻¹ ^ (2 * k + 1) = (X ^ 2) ^ (-k) * (-X)⁻¹ := by
    rw [zpow_add_one₀ (inv_ne_zero (neg_ne_zero.mpr hX)), _root_.zpow_mul, _root_.zpow_neg,
      ← _root_.inv_zpow]
    congr 2
    rw [zpow_ofNat, inv_pow, neg_sq]
  have hpow' : (X ^ 2) ^ (-k - 1) = (X ^ 2) ^ (-k) * (X ^ 2)⁻¹ := zpow_sub_one₀ hu _
  have hfs := congrArg (emb hy) s_sq
  rw [map_pow, map_sub, map_one, hs] at hfs
  rw [hpow, inv_neg] at htr
  rw [hpow', hinv, hs]
  set P := (X ^ 2) ^ (-k)
  have hXX : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  have hd : (X + X⁻¹) ^ 2 = 2 - ((X ^ 2) ^ 4 - X ^ 2) := by
    linear_combination 2 * hXX + hXi
  linear_combination -htr - (emb hy (word (burauA t) w).trace + (X + X⁻¹) ^ 2 - 1 -
    ((X ^ 2) ^ 4 - X ^ 2)) * hd - hfs + P * hXX + P * hXi

/-- **Identity (5).** For a word with writhe `2k + 1`, `a = tr M` and `b = tr N`:
`(1 - s) q^{2w} a + q^{-2w} b = 2 s + t^{-k} + t^{-k-1}`. -/
def Id5 (w : List (Fin 3 × Bool)) (k : ℤ) : Prop :=
  (1 - s) * ((qU ^ (2 * wr w) : 𝒪ˣ) : 𝒪) * (Mw w).trace +
      ((qU ^ (-2 * wr w) : 𝒪ˣ) : 𝒪) * (Nw w).trace =
    2 * s + ((tU ^ (-k) : 𝒪ˣ) : 𝒪) + ((tU ^ (-k - 1) : 𝒪ˣ) : 𝒪)

theorem id5 {V : Braid → LaurentPolynomial ℤ} (hV : IsJones V) {x : ℂˣ}
    (hx : IsPrimitiveRoot ((x : ℂ) ^ 2) 10) {w : List (Fin 3 × Bool)}
    (h1 : eval₂ (Int.castRingHom ℂ) x (V ⟨3, w⟩) = 1) {k : ℤ} (hk : wr w = 2 * k + 1) :
    Id5 w k := by
  have h := word_identity hV hx h1 hk
  have e : ((qU ^ (2 * wr w) : 𝒪ˣ) : 𝒪) * ((qU ^ (-2 * wr w) : 𝒪ˣ) : 𝒪) = 1 := by
    rw [← Units.val_mul, ← _root_.zpow_add, show 2 * wr w + -2 * wr w = 0 by ring, zpow_zero,
      Units.val_one]
  rw [Id5, ← h, Mw, Nw, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  linear_combination ((1 - s) * (word (burauA t) w).trace + (word (burauB t) w).trace) * e

/-! ### The inverse word -/

theorem trace_Mw_winv (w : List (Fin 3 × Bool)) : (Mw (winv w)).trace = conj (Mw w).trace := by
  have : Mw (winv w) = adjugate (Mw w) :=
    calc Mw (winv w) = adjugate (Mw w) * Mw w * Mw (winv w) := by
          rw [adjugate_mul, det_Mw, one_smul, Matrix.one_mul]
      _ = adjugate (Mw w) := by rw [Matrix.mul_assoc, Mw_mul_winv, Matrix.mul_one]
  rw [this, trace_adjugate_Mw]

theorem trace_Nw_winv (w : List (Fin 3 × Bool)) : (Nw (winv w)).trace = (Nw w).trace := by
  have : Nw (winv w) = adjugate (Nw w) :=
    calc Nw (winv w) = adjugate (Nw w) * Nw w * Nw (winv w) := by
          rw [adjugate_mul, det_Nw, one_smul, Matrix.one_mul]
      _ = adjugate (Nw w) := by rw [Matrix.mul_assoc, Nw_mul_winv, Matrix.mul_one]
  rw [this, adjugate_fin_two, trace_fin_two, trace_fin_two]
  simp [add_comm]

theorem conj_unit_zpow {u : 𝒪ˣ} (hu : conj (u : 𝒪) * u = 1) (n : ℤ) :
    conj ((u ^ n : 𝒪ˣ) : 𝒪) = ((u ^ (-n) : 𝒪ˣ) : 𝒪) := by
  have hu' : Units.map conj.toMonoidHom u = u⁻¹ :=
    eq_inv_of_mul_eq_one_left (Units.ext (by simpa using hu))
  have h := congrArg (fun v : 𝒪ˣ ↦ ((v ^ n : 𝒪ˣ) : 𝒪)) hu'
  rw [← map_zpow, Units.coe_map, _root_.inv_zpow'] at h
  exact h

theorem conj_qU_mul : conj (qU : 𝒪) * qU = 1 := by
  simp only [qU_val, conj_q]; linear_combination q_pow_five

theorem conj_tU_mul : conj (tU : 𝒪) * tU = 1 := by
  simp only [tU_val, t, map_neg, conj_q]; linear_combination q_pow_five

/-- The inverse word satisfies the conjugate identity. -/
theorem id5_winv {w : List (Fin 3 × Bool)} {k : ℤ} (h : Id5 w k) : Id5 (winv w) (-k - 1) := by
  have h' := congrArg conj h
  simp only [map_add, map_mul, map_sub, map_one, map_ofNat, conj_s,
    conj_unit_zpow conj_qU_mul, conj_unit_zpow conj_tU_mul] at h'
  rw [Id5, wr_winv, trace_Mw_winv, trace_Nw_winv, ← conj_trace_Nw,
    show 2 * -wr w = -(2 * wr w) by ring, show -2 * -wr w = -(-2 * wr w) by ring,
    show -(-k - 1) = k + 1 by ring, show k + 1 - 1 = k by ring]
  rw [show -(-k) = k by ring, show -(-k - 1) = k + 1 by ring] at h'
  linear_combination h'

/-! ### Reduction modulo `20` -/

theorem id5_reduce {w : List (Fin 3 × Bool)} {k : ℤ} (h : Id5 w k) {i j m n : ℕ}
    (hi : 2 * wr w % 5 = i) (hj : -2 * wr w % 5 = j) (hm : -k % 10 = m) (hn : (-k - 1) % 10 = n) :
    (1 - s) * q ^ i * (Mw w).trace + q ^ j * (Nw w).trace = 2 * s + (-q) ^ m + (-q) ^ n := by
  rw [Id5, qU_zpow_emod (2 * wr w), qU_zpow_emod (-2 * wr w), tU_zpow_emod (-k),
    tU_zpow_emod (-k - 1), hi, hj, hm, hn] at h
  simpa [t] using h


/-! ### The twenty-seven cases -/

/-- Prove an identity between explicit elements of `𝒪`. -/
macro "cx" : tactic => `(tactic| ((try simp only [Dq, s, ρ, map_add, map_sub, map_mul, map_neg,
  map_pow, map_one, map_ofNat, conj_q, Int.cast_ofNat, Int.cast_neg, Int.cast_one]) <;> cyc))

/-- Decide that the reduction of an explicit element of `𝒪` modulo `ρ` has a given value. -/
macro "red_dec" : tactic => `(tactic| ((try simp only [map_add, map_sub, map_mul, map_neg, map_pow,
  map_ofNat, map_one, red_q, one_pow, mul_one, ne_eq]) <;> decide))

/-- The quartic test, for an explicit trace `P`. -/
theorem elim {w : List (Fin 3 × Bool)} (P : 𝒪) (ha : (Mw w).trace = P) (D₀ D₁ : ℤ)
    (hD : Dq P = D₀ + D₁ * s) (hpos : 0 < (D₀ : ℝ) + D₁ * s₁) : False :=
  quartic (by rw [ha]; exact hD) hpos

theorem ne_zero_of_red {x : 𝒪} (h : red x ≠ 0) : x ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])

/-- Writhe `5` modulo `20`. -/
theorem core5 {w : List (Fin 3 × Bool)}
    (h : (1 - s) * (Mw w).trace + (Nw w).trace = 2 * s + q ^ 3 - q ^ 2) : False := by
  obtain ⟨⟨j, k⟩, hjk, hb⟩ := nine_values w
  simp only [nine, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hjk
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at hb
  · -- b = 0
    refine elim (w := w) (-2 * q ^ 3 - 4 * q ^ 2 - 2 * q - 1) ?_ 868 528 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * h - (2 + s) * hb
  · -- b = 1
    refine elim (w := w) (-q ^ 3 - 3 * q ^ 2 - 2 * q - 2) ?_ 294 149 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * h - (2 + s) * hb
  · -- b = -1
    have ha : (Mw w).trace = -3 * q ^ 3 - 5 * q ^ 2 - 2 * q := by
      linear_combination (norm := (simp only [s]; cyc)) (2 + s) * h - (2 + s) * hb
    exact false_of_b_neg_one (ℓ := q) (h := q ^ 3 - 4 * q - 4) (A := 41) (B := 24)
      (ja := 32) (ka := 19) (by linear_combination hb) (by cx) (by simp) (by rw [ha]; cx)
      (by rw [ha]; cx) (ne_zero_of_red (by red_dec)) (by cx) (by norm_num)
      (by rw [ha]; cx) (by push_cast; linarith [s₀_bounds.1, s₀_bounds.2])
  · -- b = 2
    refine elim (w := w) (-2 * q ^ 2 - 2 * q - 3) ?_ 36 (-48) (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * h - (2 + s) * hb
  · -- b = -2
    have ha : (Mw w).trace = -4 * q ^ 3 - 6 * q ^ 2 - 2 * q + 1 := by
      linear_combination (norm := (simp only [s]; cyc)) (2 + s) * h - (2 + s) * hb
    have hY : Dq (Mw w).trace = ρ ^ 2 * (1016 * q ^ 3 + 2668 * q ^ 2 + 2668 * q + 1016) := by
      rw [ha]; cx
    refine not_dvd_of_red_ne_zero 2 (x := 1016 * q ^ 3 + 2668 * q ^ 2 + 2668 * q + 1016)
      (by red_dec) ((pow_dvd_pow ρ (by norm_num : 3 ≤ 4)).trans ?_)
    rw [← hY]
    exact rho_four_dvd_Dq (by linear_combination hb)
  · -- b = s
    have ha : (Mw w).trace = -q ^ 3 - 3 * q ^ 2 - 2 * q - 1 := by
      linear_combination (norm := (simp only [s]; cyc)) (2 + s) * h - (2 + s) * hb
    exact false_of_b_s (by linear_combination hb) (κ := 2 * q ^ 3 + 4 * q ^ 2 + 2 * q)
      (by rw [ha]; cx) (by red_dec)
  · -- b = -s
    refine elim (w := w) (-3 * q ^ 3 - 5 * q ^ 2 - 2 * q - 1) ?_ 1361 787 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * h - (2 + s) * hb
  · -- b = 1 + s
    have ha : (Mw w).trace = -2 * q ^ 2 - 2 * q - 2 := by
      linear_combination (norm := (simp only [s]; cyc)) (2 + s) * h - (2 + s) * hb
    exact false_of_b_phi (h := -2 * q ^ 2 - 2 * q - 1) (h' := -q ^ 3 - 2 * q ^ 2 - q)
      (A := 7) (B := 4) (ja := 8) (ka := 4) (by linear_combination hb) (by rw [ha]; cx)
      (by rw [ha]; cx) (by cx) (by red_dec) (by cx) (by norm_num)
      (by rw [ha]; cx) (by push_cast; linarith [s₀_bounds.1, s₀_bounds.2])
  · -- b = -1 - s
    refine elim (w := w) (-4 * q ^ 3 - 6 * q ^ 2 - 2 * q) ?_ 2741 1672 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * h - (2 + s) * hb

/-- Writhe `7` modulo `20`. -/
theorem core7 {w : List (Fin 3 × Bool)}
    (h : (1 - s) * q ^ 4 * (Mw w).trace + q * (Nw w).trace = 2 * s - q ^ 2 + q) : False := by
  obtain ⟨⟨j, k⟩, hjk, hb⟩ := nine_values w
  simp only [nine, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hjk
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at hb
  · -- b = 0
    refine elim (w := w) (4 * q ^ 2 + 4 * q + 3) ?_ 2256 1344 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q * h - (2 + s) * q ^ 2 * hb
  · -- b = 1
    refine elim (w := w) (-q ^ 3 + 2 * q ^ 2 + 3 * q + 3) ?_ 2069 1259 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q * h - (2 + s) * q ^ 2 * hb
  · -- b = -1
    refine elim (w := w) (q ^ 3 + 6 * q ^ 2 + 5 * q + 3) ?_ 2313 1335 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q * h - (2 + s) * q ^ 2 * hb
  · -- b = 2
    refine elim (w := w) (-2 * q ^ 3 + 2 * q + 3) ?_ 1476 912 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q * h - (2 + s) * q ^ 2 * hb
  · -- b = -2
    refine elim (w := w) (2 * q ^ 3 + 8 * q ^ 2 + 6 * q + 3) ?_ 3332 1904 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q * h - (2 + s) * q ^ 2 * hb
  · -- b = s
    refine elim (w := w) (-q ^ 3 + 3 * q ^ 2 + 3 * q + 3) ?_ 2236 1252 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q * h - (2 + s) * q ^ 2 * hb
  · -- b = -s
    refine elim (w := w) (q ^ 3 + 5 * q ^ 2 + 5 * q + 3) ?_ 2224 1368 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q * h - (2 + s) * q ^ 2 * hb
  · -- b = 1 + s
    refine elim (w := w) (-2 * q ^ 3 + q ^ 2 + 2 * q + 3) ?_ 1765 1015 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q * h - (2 + s) * q ^ 2 * hb
  · -- b = -1 - s
    refine elim (w := w) (2 * q ^ 3 + 7 * q ^ 2 + 6 * q + 3) ?_ 2681 1627 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q * h - (2 + s) * q ^ 2 * hb

/-- Writhe `9` modulo `20`. -/
theorem core9 {w : List (Fin 3 × Bool)}
    (h : (1 - s) * q ^ 3 * (Mw w).trace + q ^ 2 * (Nw w).trace = 2 * s + q - 1) : False := by
  obtain ⟨⟨j, k⟩, hjk, hb⟩ := nine_values w
  simp only [nine, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hjk
  rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at hb
  · -- b = 0
    refine elim (w := w) (2 * q ^ 3 - 1) ?_ 184 100 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q ^ 2 * h - (2 + s) * q ^ 4 * hb
  · -- b = 1
    refine elim (w := w) (3 * q ^ 3 + 2 * q ^ 2 + 2 * q) ?_ 436 228 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q ^ 2 * h - (2 + s) * q ^ 4 * hb
  · -- b = -1
    have ha : (Mw w).trace = q ^ 3 - 2 * q ^ 2 - 2 * q - 2 := by
      linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q ^ 2 * h - (2 + s) * q ^ 4 * hb
    exact false_of_b_neg_one (ℓ := q ^ 3) (h := -q ^ 2 - q) (A := 2) (B := 1)
      (ja := 13) (ka := 6) (by linear_combination hb) (by cx) (by simp) (by rw [ha]; cx)
      (by rw [ha]; cx) (ne_zero_of_red (by red_dec)) (by cx) (by norm_num)
      (by rw [ha]; cx) (by push_cast; linarith [s₀_bounds.1, s₀_bounds.2])
  · -- b = 2
    refine elim (w := w) (4 * q ^ 3 + 4 * q ^ 2 + 4 * q + 1) ?_ 576 272 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q ^ 2 * h - (2 + s) * q ^ 4 * hb
  · -- b = -2
    have ha : (Mw w).trace = -4 * q ^ 2 - 4 * q - 3 := by
      linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q ^ 2 * h - (2 + s) * q ^ 4 * hb
    have hY : Dq (Mw w).trace = ρ ^ 2 * (256 * q ^ 3 + 672 * q ^ 2 + 672 * q + 256) := by
      rw [ha]; cx
    refine not_dvd_of_red_ne_zero 2 (x := 256 * q ^ 3 + 672 * q ^ 2 + 672 * q + 256)
      (by red_dec) ((pow_dvd_pow ρ (by norm_num : 3 ≤ 4)).trans ?_)
    rw [← hY]
    exact rho_four_dvd_Dq (by linear_combination hb)
  · -- b = s
    have ha : (Mw w).trace = 2 * q ^ 3 + q ^ 2 + q - 1 := by
      linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q ^ 2 * h - (2 + s) * q ^ 4 * hb
    exact false_of_b_s (by linear_combination hb) (κ := -q ^ 3 - q)
      (by rw [ha]; cx) (by red_dec)
  · -- b = -s
    refine elim (w := w) (2 * q ^ 3 - q ^ 2 - q - 1) ?_ 50 (-35) (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q ^ 2 * h - (2 + s) * q ^ 4 * hb
  · -- b = 1 + s
    refine elim (w := w) (3 * q ^ 3 + 3 * q ^ 2 + 3 * q) ?_ 486 297 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q ^ 2 * h - (2 + s) * q ^ 4 * hb
  · -- b = -1 - s
    refine elim (w := w) (q ^ 3 - 3 * q ^ 2 - 3 * q - 2) ?_ 366 197 (by cx)
      (by push_cast; linarith [s₁_bounds.1, s₁_bounds.2])
    linear_combination (norm := (simp only [s]; cyc)) (2 + s) * q ^ 2 * h - (2 + s) * q ^ 4 * hb

/-- Identity (5) rules out writhes `5, 7, 9` modulo `20`. -/
theorem not_mod_twenty {w : List (Fin 3 × Bool)} {k : ℤ} (hk : wr w = 2 * k + 1) (h : Id5 w k) :
    wr w % 20 ≠ 5 ∧ wr w % 20 ≠ 7 ∧ wr w % 20 ≠ 9 := by
  refine ⟨fun hr ↦ core5 (w := w) ?_, fun hr ↦ core7 (w := w) ?_, fun hr ↦ core9 (w := w) ?_⟩
  · linear_combination (norm := cyc) id5_reduce h (i := 0) (j := 0) (m := 8) (n := 7)
      (by omega) (by omega) (by omega) (by omega)
  · linear_combination (norm := cyc) id5_reduce h (i := 4) (j := 1) (m := 7) (n := 6)
      (by omega) (by omega) (by omega) (by omega)
  · linear_combination (norm := cyc) id5_reduce h (i := 3) (j := 2) (m := 6) (n := 5)
      (by omega) (by omega) (by omega) (by omega)

end Cyclo

end LittleGrasshopper.FourBraid
