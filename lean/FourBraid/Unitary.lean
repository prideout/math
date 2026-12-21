/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Integral

/-!
# Unitarity and reduction modulo `ρ`

For every four-braid word, the folded trace `b = tr N` is one of nine elements of `ℤ[s]`, and
reduction modulo `ρ` is injective on the folded matrices. A conjugation of the word puts the
reduction of a unipotent `±N` into the normal form `±T^n`. We also record the quartic test: at
the embedding `σ₁` the discriminant of the characteristic polynomial of `M` is nonpositive.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

namespace Cyclo

open Matrix

/-! ### Hermitian forms over `𝒪` -/

/-- The sesquilinear form `x* H y` on `𝒪ⁿ`. -/
noncomputable def herm {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝒪) (x y : Fin n → 𝒪) : 𝒪 :=
  (fun i ↦ conj (x i)) ⬝ᵥ (H *ᵥ y)

theorem conj_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝒪) (x : Fin n → 𝒪) :
    (fun i ↦ conj ((M *ᵥ x) i)) = (fun i ↦ conj (x i)) ᵥ* dag M := by
  ext i
  simp [mulVec, vecMul, dotProduct, dag, map_sum, mul_comm]

theorem herm_mulVec {n : ℕ} {M H : Matrix (Fin n) (Fin n) 𝒪} (hM : dag M * H * M = H)
    (x y : Fin n → 𝒪) : herm H (M *ᵥ x) (M *ᵥ y) = herm H x y := by
  rw [herm, conj_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hM, herm]

theorem herm_add_left {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝒪) (x x' y : Fin n → 𝒪) :
    herm H (x + x') y = herm H x y + herm H x' y := by
  simp only [herm, Pi.add_apply, map_add]
  rw [← add_dotProduct]; rfl

theorem herm_add_right {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝒪) (x y y' : Fin n → 𝒪) :
    herm H x (y + y') = herm H x y + herm H x y' := by
  simp only [herm, mulVec_add, dotProduct_add]

theorem herm_smul_left {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝒪) (c : 𝒪) (x y : Fin n → 𝒪) :
    herm H (c • x) y = conj c * herm H x y := by
  simp only [herm, dotProduct, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem herm_smul_right {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝒪) (c : 𝒪) (x y : Fin n → 𝒪) :
    herm H x (c • y) = c * herm H x y := by
  simp only [herm, mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem red_herm {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝒪) (x y : Fin n → 𝒪) :
    red (herm H x y) = (fun i ↦ red (x i)) ⬝ᵥ (red.mapMatrix H *ᵥ fun i ↦ red (y i)) := by
  simp [herm, dotProduct, mulVec, map_sum, red_conj]

/-- If `M` preserves `H` and `M x ≡ ε x`, `M y ≡ ε y` modulo `ρ`, then the first order terms
satisfy `x* H k ≡ g* H y` modulo `ρ`. -/
theorem red_herm_symm {n : ℕ} {M H : Matrix (Fin n) (Fin n) 𝒪} (hM : dag M * H * M = H)
    {ε : 𝒪} (hε : ε * ε = 1) (hεc : conj ε = ε) {x y g k : Fin n → 𝒪}
    (hx : M *ᵥ x = ε • x + ρ • g) (hy : M *ᵥ y = ε • y + ρ • k) :
    red (herm H x k) = red (herm H g y) := by
  have h := herm_mulVec hM x y
  rw [hx, hy] at h
  simp only [herm_add_left, herm_add_right, herm_smul_left, herm_smul_right, hεc] at h
  have hρ : conj ρ = -q ^ 4 * ρ := conj_ρ
  rw [hρ] at h
  have h2 : ρ * (ε * herm H x k - q ^ 4 * ε * herm H g y - q ^ 4 * ρ * herm H g k) = ρ * 0 := by
    linear_combination h - herm H x y * hε
  have h3 := congrArg red (eq_of_ρ_mul h2)
  have he : red ε * red ε = 1 := by rw [← map_mul, hε, map_one]
  simp only [map_sub, map_mul, map_pow, red_q, red_ρ, map_zero, one_pow, one_mul, zero_mul,
    sub_zero] at h3
  have : red ε * (red (herm H x k) - red (herm H g y)) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp this with h4 | h4
  · rw [h4, zero_mul] at he; exact absurd he zero_ne_one
  · exact sub_eq_zero.mp h4

/-! ### Determinants and adjugates of `3 × 3` and `2 × 2` matrices -/

theorem det_smul_one_sub₃ {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (x : R) :
    (x • 1 - M).det = x ^ 3 - M.trace * x ^ 2 + (adjugate M).trace * x - M.det := by
  simp [det_fin_three, trace_fin_three, adjugate_fin_three, ]; ring

theorem trace_adj_smul_one_sub₃ {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) (x : R) :
    (adjugate (x • 1 - M)).trace = 3 * x ^ 2 - 2 * M.trace * x + (adjugate M).trace := by
  simp [trace_fin_three, adjugate_fin_three, ]; ring

theorem det_smul_one_sub₂ {R : Type*} [CommRing R] (N : Matrix (Fin 2) (Fin 2) R) (x : R) :
    (x • 1 - N).det = x ^ 2 - N.trace * x + N.det := by
  simp [det_fin_two, trace_fin_two, ]; ring

/-- Cayley–Hamilton in the form `adj B = B² - tr(B) B + tr(adj B)` for `3 × 3` matrices. -/
theorem adjugate_eq₃ {R : Type*} [CommRing R] (B : Matrix (Fin 3) (Fin 3) R) :
    adjugate B = B * B - B.trace • B + (adjugate B).trace • 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_three, trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
      ] <;> ring

/-- Cayley–Hamilton for `2 × 2` matrices. -/
theorem sq_eq₂ {R : Type*} [CommRing R] (N : Matrix (Fin 2) (Fin 2) R) :
    N * N = N.trace • N - N.det • 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [det_fin_two, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

theorem det_S : S.det = ρ * (s * q) := by
  simp only [S, det_fin_three, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two,
    cons_val_fin_one, head_cons, tail_cons, empty_val', head_fin_const, ρ, s]
  cyc

theorem det_S_ne_zero : S.det ≠ 0 := by
  rw [det_S]
  refine mul_ne_zero ρ_ne_zero (mul_ne_zero ?_ ?_) <;> intro h <;>
    have := congrArg red h <;> simp only [red_s, map_zero, red_q,
        one_ne_zero] at this; exact absurd this (by decide)

theorem det_S₂_ne_zero : S₂.det ≠ 0 := by
  intro h
  have := congrArg red h
  simp [S₂, det_fin_two, ρ] at this

theorem trace_dag {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝒪) : (dag M).trace = conj M.trace := by
  simp [dag, trace, map_sum]

/-- For `M` of determinant `1` preserving a nondegenerate form, `tr(adj M) = conj (tr M)`. -/
theorem trace_adjugate_eq {n : ℕ} {M H : Matrix (Fin n) (Fin n) 𝒪} (hM : dag M * H * M = H)
    (hdet : M.det = 1) (hH : H.det ≠ 0) : (adjugate M).trace = conj M.trace := by
  have h1 : H * adjugate M = dag M * H := by
    conv_lhs => rw [← hM]
    rw [Matrix.mul_assoc, mul_adjugate, hdet, one_smul, Matrix.mul_one]
  have h2 : H.det • adjugate M = adjugate H * dag M * H := by
    rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc,
      Matrix.one_mul]
  have h3 := congrArg trace h2
  rw [trace_smul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, mul_adjugate,
    Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_dag, smul_eq_mul, smul_eq_mul] at h3
  exact mul_left_cancel₀ hH h3

theorem trace_adjugate_Mw (w : List (Fin 3 × Bool)) :
    (adjugate (Mw w)).trace = conj (Mw w).trace :=
  trace_adjugate_eq (Mw_preserves w) (det_Mw w) det_S_ne_zero

theorem conj_trace_Nw (w : List (Fin 3 × Bool)) : conj (Nw w).trace = (Nw w).trace := by
  rw [← trace_adjugate_eq (Nw_preserves w) (det_Nw w) det_S₂_ne_zero]
  simp [adjugate_fin_two, trace_fin_two, add_comm]

/-! ### The nine folded traces -/

/-- At any embedding, the folded trace has absolute value at most `2`. -/
theorem norm_emb_trace_Nw_le {y : ℂ} (hy : IsPrimitiveRoot y 5)
    (hpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (squier₂ (emb hy t) *ᵥ v)).re)
    (w : List (Fin 3 × Bool)) : ‖emb hy (Nw w).trace‖ ≤ 2 := by
  have hp := preserves_map hy (Nw_preserves w) (map_S₂ hy)
  obtain ⟨r, r', hr, hr', hsum, -⟩ := spectrum_two hp hpos
  rw [RingHom.mapMatrix_apply] at hsum
  rw [AddMonoidHom.map_trace, ← hsum]
  calc ‖r + r'‖ ≤ ‖r‖ + ‖r'‖ := norm_add_le _ _
    _ = 2 := by rw [hr, hr']; norm_num

/-- The nine possible folded traces `0, ±1, ±2, ±s, ±(1 + s)`. -/
def nine : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (-1, 0), (2, 0), (-2, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

theorem nine_values (w : List (Fin 3 × Bool)) :
    ∃ jk ∈ nine, (Nw w).trace = (jk.1 : 𝒪) + (jk.2 : 𝒪) * s := by
  obtain ⟨j, k, hjk⟩ := exists_real_coord (conj_trace_Nw w)
  have h0 := norm_emb_trace_Nw_le ω_prim pos₂_σ₀ w
  have h1 := norm_emb_trace_Nw_le ω2_prim pos₂_σ₁ w
  rw [hjk, σ₀_real, Complex.norm_real, Real.norm_eq_abs, abs_le] at h0
  rw [hjk, σ₁_real, Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
  obtain ⟨a0, a1⟩ := s₀_bounds
  obtain ⟨b0, b1⟩ := s₁_bounds
  have hk1 : (k : ℝ) < 2 := by nlinarith
  have hk2 : (-2 : ℝ) < k := by nlinarith
  have hk1' : k < 2 := by exact_mod_cast hk1
  have hk2' : -2 < k := by exact_mod_cast hk2
  refine ⟨(j, k), ?_, hjk⟩
  interval_cases k <;> push_cast at h0 h1
  · have hj1 : (j : ℝ) < 1 := by nlinarith
    have hj2 : (-2 : ℝ) < j := by nlinarith
    have hj1' : j < 1 := by exact_mod_cast hj1
    have hj2' : -2 < j := by exact_mod_cast hj2
    interval_cases j <;> decide
  · have hj1 : (j : ℝ) < 3 := by nlinarith
    have hj2 : (-3 : ℝ) < j := by nlinarith
    have hj1' : j < 3 := by exact_mod_cast hj1
    have hj2' : -3 < j := by exact_mod_cast hj2
    interval_cases j <;> decide
  · have hj1 : (j : ℝ) < 2 := by nlinarith
    have hj2 : (-1 : ℝ) < j := by nlinarith
    have hj1' : j < 2 := by exact_mod_cast hj1
    have hj2' : -1 < j := by exact_mod_cast hj2
    interval_cases j <;> decide

/-! ### Complex Hermitian forms -/

/-- The sesquilinear form `x* H y` on `ℂⁿ`. -/
def cinner {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) : ℂ := star x ⬝ᵥ (H *ᵥ y)

theorem cinner_mulVec {n : ℕ} {N H : Matrix (Fin n) (Fin n) ℂ} (hN : Nᴴ * H * N = H)
    (x y : Fin n → ℂ) : cinner H (N *ᵥ x) (N *ᵥ y) = cinner H x y := by
  rw [cinner, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hN, cinner]

theorem cinner_add_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x x' y : Fin n → ℂ) :
    cinner H (x + x') y = cinner H x y + cinner H x' y := by
  simp [cinner, add_dotProduct]

theorem cinner_add_right {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x y y' : Fin n → ℂ) :
    cinner H x (y + y') = cinner H x y + cinner H x y' := by
  simp [cinner, mulVec_add, dotProduct_add]

theorem cinner_sub_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x x' y : Fin n → ℂ) :
    cinner H (x - x') y = cinner H x y - cinner H x' y := by
  simp [cinner, sub_dotProduct]

theorem cinner_sub_right {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (x y y' : Fin n → ℂ) :
    cinner H x (y - y') = cinner H x y - cinner H x y' := by
  simp [cinner, mulVec_sub, dotProduct_sub]

theorem cinner_smul_left {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x y : Fin n → ℂ) :
    cinner H (c • x) y = starRingEnd ℂ c * cinner H x y := by
  simp [cinner, star_smul, smul_dotProduct]

theorem cinner_smul_right {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x y : Fin n → ℂ) :
    cinner H x (c • y) = c * cinner H x y := by
  simp [cinner, mulVec_smul, dotProduct_smul]

theorem eq_zero_of_mulVec {n : ℕ} {K : Matrix (Fin n) (Fin n) ℂ} (h : ∀ v, K *ᵥ v = 0) :
    K = 0 := by
  ext i j : 1
  have := congrFun (h (Pi.single j 1)) i
  simpa [mulVec, dotProduct, Pi.single_apply] using this

/-! ### Unipotent folded matrices -/

/-- A unipotent matrix up to sign that preserves a positive definite form is `±1`. -/
theorem eq_of_unipotent {N H : Matrix (Fin 2) (Fin 2) ℂ} (hN : Nᴴ * H * N = H)
    (hpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (cinner H v v).re) {ε : ℤ}
    (hε : ε * ε = 1) (hK : (N - (ε : ℂ) • 1) * (N - (ε : ℂ) • 1) = 0) : N = (ε : ℂ) • 1 := by
  set K := N - (ε : ℂ) • 1 with hKdef
  suffices K = 0 by rw [← sub_eq_zero]; exact this
  refine eq_zero_of_mulVec fun v ↦ ?_
  set u := K *ᵥ v
  have hNu : N *ᵥ u = (ε : ℂ) • u := by
    have : N = K + (ε : ℂ) • 1 := by rw [hKdef]; abel
    rw [this, add_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec, hK, zero_mulVec, zero_add]
  have hNv : N *ᵥ v = u + (ε : ℂ) • v := by
    have : N = K + (ε : ℂ) • 1 := by rw [hKdef]; abel
    rw [this, add_mulVec, smul_mulVec, one_mulVec]
  have h := cinner_mulVec hN v u
  rw [hNu, hNv, cinner_smul_right, cinner_add_left, cinner_smul_left, map_intCast] at h
  have hε' : (ε : ℂ) * ε = 1 := by exact_mod_cast hε
  have h2 : (ε : ℂ) * cinner H u u = 0 := by linear_combination h - cinner H v u * hε'
  have hε0 : (ε : ℂ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hε'; exact zero_ne_one hε'
  have h3 : cinner H u u = 0 := (mul_eq_zero.mp h2).resolve_left hε0
  by_contra hu
  have := hpos u hu
  rw [h3, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- The reduction of a folded matrix is `±1` only if the matrix is. -/
theorem Nw_eq_of_trace {w : List (Fin 3 × Bool)} {ε : ℤ} (hε : ε * ε = 1)
    (htr : (Nw w).trace = 2 * ε) : Nw w = (ε : 𝒪) • 1 := by
  set N := Nw w
  have hK : (N - (ε : 𝒪) • 1) * (N - (ε : 𝒪) • 1) = 0 := by
    have e := sq_eq₂ N
    rw [htr, det_Nw] at e
    have hε' : (ε : 𝒪) * ε = 1 := by exact_mod_cast hε
    rw [sub_mul, mul_sub, mul_sub, e]
    simp only [smul_mul_assoc, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hε',
      one_smul]
    module
  have hp := preserves_map ω_prim (Nw_preserves w) (map_S₂ ω_prim)
  have hmap : σ₀.mapMatrix ((ε : 𝒪) • (1 : Matrix (Fin 2) (Fin 2) 𝒪)) = (ε : ℂ) • 1 := by
    ext i j : 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  have hc := eq_of_unipotent (ε := ε) hp (fun v hv ↦ pos₂_σ₀ v hv) hε (by
    have := congrArg σ₀.mapMatrix hK
    rwa [map_mul, map_sub, hmap, map_zero] at this)
  ext i j : 1
  have := congrFun (congrFun hc i) j
  apply emb_injective ω_prim
  simpa [RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite] using this

/-! ### Injectivity of reduction modulo `ρ` on folded matrices -/

theorem red_S₂ : red.mapMatrix S₂ = !![0, -1; 1, 0] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [S₂, ρ]

/-- An entrywise lift of a matrix congruent to `X₀` modulo `ρ`. -/
theorem exists_lift {n : ℕ} {N X₀ : Matrix (Fin n) (Fin n) 𝒪}
    (h : red.mapMatrix N = red.mapMatrix X₀) : ∃ E : Matrix (Fin n) (Fin n) 𝒪, N = X₀ + ρ • E := by
  have : ∀ i j, ∃ e, N i j = X₀ i j + ρ * e := fun i j ↦ by
    have hij := congrFun (congrFun h i) j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hij
    obtain ⟨e, he⟩ := dvd_of_red_eq_zero (x := N i j - X₀ i j) (by rw [map_sub, hij, sub_self])
    exact ⟨e, by linear_combination he⟩
  choose E hE using this
  exact ⟨Matrix.of E, by ext i j : 1; simp [hE]⟩

theorem mulVec_single_of_eq {n : ℕ} {N X₀ E : Matrix (Fin n) (Fin n) 𝒪} (h : N = X₀ + ρ • E)
    (j : Fin n) : N *ᵥ Pi.single j 1 = X₀ *ᵥ Pi.single j 1 + ρ • (E *ᵥ Pi.single j 1) := by
  rw [h, add_mulVec, smul_mulVec]

theorem red_eq_zero_of_two_mul {x : ZMod 5} (h : 2 * x = 0) : x = 0 := by
  revert h; revert x; decide

theorem not_dvd_four_of_red {x : 𝒪} (hx : red x ≠ 0) : ¬ ρ ^ 4 ∣ x := fun h ↦
  hx (red_eq_zero_of_dvd ((dvd_pow_self ρ (by norm_num)).trans h))

theorem not_dvd_four_of_sq {u : 𝒪} (hu : red u ≠ 0) : ¬ ρ ^ 4 ∣ ρ ^ 2 * u := fun h ↦
  not_dvd_of_red_ne_zero 2 hu ((pow_dvd_pow ρ (by norm_num : 3 ≤ 4)).trans h)

theorem red_E_scalar₂ {w : List (Fin 3 × Bool)} {E : Matrix (Fin 2) (Fin 2) 𝒪} {ε : ℤ}
    (hε : ε * ε = 1) (h : Nw w = (ε : 𝒪) • 1 + ρ • E) :
    red (E 1 0) = 0 ∧ red (E 0 1) = 0 ∧ red (E 0 0) = red (E 1 1) := by
  have hcol : ∀ j, Nw w *ᵥ Pi.single j 1 = (ε : 𝒪) • Pi.single j 1 + ρ • (E *ᵥ Pi.single j 1) :=
    fun j ↦ by rw [mulVec_single_of_eq h, smul_mulVec, one_mulVec]
  have hε' : (ε : 𝒪) * ε = 1 := by exact_mod_cast hε
  have key := fun i j ↦ red_herm_symm (Nw_preserves w) hε' (map_intCast conj ε) (hcol i) (hcol j)
  have k00 := key 0 0
  have k01 := key 0 1
  have k11 := key 1 1
  simp only [red_herm, red_S₂] at k00 k01 k11
  simp only [dotProduct, Fin.isValue, Pi.single_apply, MonoidWithZeroHom.map_ite_one_zero, mulVec,
      of_apply, cons_val', cons_val_fin_one, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fin.sum_univ_two, cons_val_zero, cons_val_one, ite_mul, one_mul,
      zero_mul, neg_mul, zero_add, mul_neg, add_zero, neg_inj] at k00 k01 k11
  refine ⟨red_eq_zero_of_two_mul (by linear_combination -k00), red_eq_zero_of_two_mul
    (by linear_combination k11), by linear_combination -k01⟩

/-- Reduction modulo `ρ` is injective on folded matrices. -/
theorem Nw_eq_one_of_red {w : List (Fin 3 × Bool)} (h : red.mapMatrix (Nw w) = 1) :
    Nw w = 1 := by
  obtain ⟨E, hE⟩ := exists_lift (N := Nw w) (X₀ := 1) (by rw [h, map_one])
  have hE' : Nw w = ((1 : ℤ) : 𝒪) • 1 + ρ • E := by simpa using hE
  obtain ⟨h10, h01, h00⟩ := red_E_scalar₂ (by norm_num) hE'
  have hdet := det_Nw w
  rw [hE, det_fin_two] at hdet
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add] at hdet
  have h2 : ρ * (E 0 0 + E 1 1 + ρ * (E 0 0 * E 1 1 - E 0 1 * E 1 0)) = ρ * 0 := by
    linear_combination hdet
  have h3 := congrArg red (eq_of_ρ_mul h2)
  simp only [map_add, map_mul, map_sub, red_ρ, zero_mul, add_zero, map_zero] at h3
  have h00' : red (E 0 0) = 0 := red_eq_zero_of_two_mul (by linear_combination h3 + h00)
  have h11' : red (E 1 1) = 0 := by rw [← h00, h00']
  obtain ⟨F, hF⟩ := exists_lift (N := E) (X₀ := 0) (by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [h00', h01, h10, h11'])
  rw [zero_add] at hF
  -- `2 - b = det (1 - N) = ρ⁴ det F`
  have hb : 2 - (Nw w).trace = ρ ^ 4 * F.det := by
    have e := det_smul_one_sub₂ (Nw w) 1
    rw [det_Nw, one_smul] at e
    rw [hE, hF] at e ⊢
    simp only [det_fin_two, trace_fin_two, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at e ⊢
    linear_combination -e
  have hdvd : ρ ^ 4 ∣ 2 - (Nw w).trace := ⟨F.det, hb⟩
  obtain ⟨⟨j, k⟩, hjk, htr⟩ := nine_values w
  have h2b : (Nw w).trace = 2 := by
    simp only [nine, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hjk
    rw [htr] at hdvd ⊢
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at hdvd ⊢
    · exact absurd hdvd (not_dvd_four_of_red (by
        simp only [zero_mul, add_zero, sub_zero, map_ofNat, ne_eq]; decide))
    · exact absurd hdvd (not_dvd_four_of_red (by
        simp only [zero_mul, add_zero, map_sub, map_ofNat, map_one, ne_eq]; decide))
    · exact absurd hdvd (not_dvd_four_of_red (by
        simp only [zero_mul, add_zero, sub_neg_eq_add, map_add, map_ofNat, map_one, ne_eq]; decide))
    · ring
    · exact absurd hdvd (not_dvd_four_of_red (by
        simp only [zero_mul, add_zero, sub_neg_eq_add, map_add, map_ofNat, ne_eq]; decide))
    · exfalso
      refine not_dvd_four_of_sq (u := -q ^ 4) (by simp) ?_
      convert hdvd using 1
      rw [ρ, s]; cyc
    · exact absurd hdvd (not_dvd_four_of_red (by
        simp only [s, neg_mul, one_mul, neg_add_rev, zero_add, map_sub, map_ofNat, map_add,
          map_neg, map_pow, red_q, one_pow, ne_eq]; decide))
    · exact absurd hdvd (not_dvd_four_of_red (by
        simp only [s, one_mul, map_sub, map_ofNat, map_add, map_one, red_q, map_pow, one_pow,
          ne_eq]; decide))
    · exfalso
      refine not_dvd_four_of_sq (u := ρ ^ 2 * ((1 + q) * (1 + q + q ^ 2) *
        (1 + q + q ^ 2 + q ^ 3)) + q ^ 4) (by simp) ?_
      convert hdvd using 1
      rw [ρ, s]; cyc
  exact (Nw_eq_of_trace (ε := 1) (by norm_num) (by rw [h2b]; norm_num)).trans (by simp)

/-! ### Coordinates in `ℤ[s]` -/

theorem real_coord_inj {j k j' k' : ℤ} (h : (j : 𝒪) + k * s = j' + k' * s) : j = j' ∧ k = k' := by
  have h0 := congrArg σ₀ h
  have h1 := congrArg σ₁ h
  rw [σ₀_real, σ₀_real] at h0
  rw [σ₁_real, σ₁_real] at h1
  have h0' := Complex.ofReal_injective h0
  have h1' := Complex.ofReal_injective h1
  have hk : ((k - k' : ℤ) : ℝ) * (s₀ - s₁) = 0 := by push_cast; linear_combination h0' - h1'
  have hs : s₀ - s₁ ≠ 0 := by linarith [s₀_pos, s₁_neg]
  have hk' : k = k' := by
    have := (mul_eq_zero.mp hk).resolve_right hs
    exact_mod_cast sub_eq_zero.mp (by exact_mod_cast this)
  subst hk'
  refine ⟨?_, rfl⟩
  exact_mod_cast (by linarith : (j : ℝ) = j')

/-! ### Normal forms modulo `ρ` -/

/-- The word `σ₁`. -/
def uw : List (Fin 3 × Bool) := [(0, true)]

/-- The word `σ₂`. -/
def lw : List (Fin 3 × Bool) := [(1, true)]

/-- The `k`-th power of a word. -/
def wpow (w : List (Fin 3 × Bool)) (k : ℕ) : List (Fin 3 × Bool) := (List.replicate k w).flatten

theorem Nw_wpow (w : List (Fin 3 × Bool)) (k : ℕ) : Nw (wpow w k) = Nw w ^ k := by
  induction k with
  | zero => simp [wpow]
  | succ k ih => rw [wpow, List.replicate_succ, List.flatten_cons, Nw_append, ← wpow, ih, pow_succ']

/-- The shear `T^n` modulo `ρ`. -/
def T5 (n : ZMod 5) : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, n; 0, 1]

/-- The lower shear modulo `ρ`. -/
def L5 (n : ZMod 5) : Matrix (Fin 2) (Fin 2) (ZMod 5) := !![1, 0; -n, 1]

theorem T5_mul (a b : ZMod 5) : T5 a * T5 b = T5 (a + b) := by
  ext i j : 1; fin_cases i <;> fin_cases j <;> simp [T5, Matrix.mul_apply, Fin.sum_univ_two,
      add_comm]

theorem L5_mul (a b : ZMod 5) : L5 a * L5 b = L5 (a + b) := by
  ext i j : 1; fin_cases i <;> fin_cases j <;> simp [L5, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem T5_pow (k : ℕ) : T5 1 ^ k = T5 k := by
  induction k with
  | zero => ext i j : 1; fin_cases i <;> fin_cases j <;> simp [T5]
  | succ k ih => rw [pow_succ, ih, T5_mul]; push_cast; rfl

theorem L5_pow (k : ℕ) : L5 1 ^ k = L5 k := by
  induction k with
  | zero => ext i j : 1; fin_cases i <;> fin_cases j <;> simp [L5]
  | succ k ih => rw [pow_succ, ih, L5_mul]; push_cast; rfl

theorem wr_uw : wr uw = 1 := rfl

theorem wr_lw : wr lw = 1 := rfl

theorem Nw_uw : Nw uw = !![q ^ 3, q ^ 2; 0, q ^ 2] := by
  rw [Nw, wr_uw]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [uw, word, gen, burauB, t, qU]
  ring

theorem Nw_lw : Nw lw = !![q ^ 2, 0; -q ^ 3, q ^ 3] := by
  rw [Nw, wr_lw]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [lw, word, gen, burauB, t, qU]
  all_goals ring

theorem red_Nw_wpow_uw (k : ℕ) : red.mapMatrix (Nw (wpow uw k)) = T5 k := by
  rw [Nw_wpow, map_pow, ← T5_pow, Nw_uw]
  congr 1
  ext i j : 1; fin_cases i <;> fin_cases j <;> simp [T5]

theorem red_Nw_wpow_lw (k : ℕ) : red.mapMatrix (Nw (wpow lw k)) = L5 k := by
  rw [Nw_wpow, map_pow, ← L5_pow, Nw_lw]
  congr 1
  ext i j : 1; fin_cases i <;> fin_cases j <;> simp [L5]

theorem U_pow_five : Nw uw ^ 5 = 1 := by
  rw [Nw_uw]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp only [pow_succ, pow_zero, one_mul, Fin.zero_eta,
      Fin.isValue, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, smul_cons,
      smul_eq_mul, smul_empty, tail_cons, mul_zero, empty_vecMul, add_zero, add_cons,
      empty_add_empty, Matrix.symm_of, zero_smul, zero_add, empty_mul, coe_rowEquiv, row_of,
      Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_two,
      cons_val_one, one_apply_eq, Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
      zero_mul, one_ne_zero] <;> cyc

theorem trace_U_pow : (Nw uw ^ 1).trace = -1 - s ∧ (Nw uw ^ 2).trace = s ∧
    (Nw uw ^ 3).trace = s ∧ (Nw uw ^ 4).trace = -1 - s ∧ (Nw uw ^ 5).trace = 2 := by
  rw [U_pow_five, Nw_uw]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [pow_succ, pow_zero, one_mul, trace_fin_two, Fin.isValue, of_apply, cons_val',
        cons_val_zero, cons_val_fin_one, cons_val_one, s, cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, vecMul_cons, head_cons, smul_cons, smul_eq_mul, smul_empty, tail_cons,
        mul_zero, empty_vecMul, add_zero, add_cons, empty_add_empty, Matrix.symm_of, zero_smul,
        zero_add, empty_mul, coe_rowEquiv, row_of, trace_one, Fintype.card_fin,
        Nat.cast_ofNat] <;> cyc

/-- `(σ₁ σ₂)³` has folded matrix `-1`. -/
def ul3 : List (Fin 3 × Bool) := wpow (uw ++ lw) 3

theorem Nw_uw_lw : Nw (uw ++ lw) = !![0, 1; -1, 1] := by
  rw [Nw_append, Nw_uw, Nw_lw]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply,
      cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_two, cons_val_one, mul_neg,
      Fin.mk_one, mul_zero, zero_add, zero_mul, neg_inj] <;> cyc

theorem Nw_ul3 : Nw ul3 = -1 := by
  rw [ul3, Nw_wpow, Nw_uw_lw]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- Every nonzero vector of `𝔽₅²` is the image of `e₁` under a braid word. -/
theorem exists_word_mulVec {x : Fin 2 → ZMod 5} (hx : x ≠ 0) :
    ∃ δ, red.mapMatrix (Nw δ) *ᵥ Pi.single 0 1 = x := by
  by_cases h1 : x 1 = 0
  · have h0 : x 0 ≠ 0 := by
      intro h0; apply hx; ext i; fin_cases i <;> simp [h0, h1]
    refine ⟨wpow lw (-(x 0)⁻¹).val ++ wpow uw (1 - x 0).val ++ wpow lw 1, ?_⟩
    rw [Nw_append, Nw_append, map_mul, map_mul, red_Nw_wpow_lw, red_Nw_wpow_uw, red_Nw_wpow_lw]
    simp only [ZMod.natCast_val, ZMod.cast_id', id, Nat.cast_one]
    ext i
    fin_cases i
    · simp [T5, L5, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [T5, L5, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, h1]
      field_simp
      ring
  · refine ⟨wpow uw ((x 0 - 1) * (x 1)⁻¹).val ++ wpow lw (-x 1).val, ?_⟩
    rw [Nw_append, map_mul, red_Nw_wpow_uw, red_Nw_wpow_lw]
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    ext i
    fin_cases i
    · simp [T5, L5, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp
      ring
    · simp [T5, L5, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]


theorem red_det_Nw (w : List (Fin 3 × Bool)) : (red.mapMatrix (Nw w)).det = 1 := by
  rw [← RingHom.map_det, det_Nw, map_one]

/-- Conjugating by a braid word puts a reduced folded matrix with eigenvalue `ε` into the form
`[[ε, n], [0, ε]]`. -/
theorem normal_form (w : List (Fin 3 × Bool)) {ε : ZMod 5} (hε : ε * ε = 1)
    {x : Fin 2 → ZMod 5} (hx : x ≠ 0) (hNx : red.mapMatrix (Nw w) *ᵥ x = ε • x) :
    ∃ γ : List (Fin 3 × Bool), ∃ n : ZMod 5,
      red.mapMatrix (Nw (winv γ ++ w ++ γ)) = !![ε, n; 0, ε] := by
  obtain ⟨δ, hδ⟩ := exists_word_mulVec hx
  refine ⟨δ, ?_⟩
  set P := red.mapMatrix (Nw δ)
  set Q := red.mapMatrix (Nw (winv δ))
  have hQP : Q * P = 1 := by
    rw [← map_mul, ← map_one red.mapMatrix]
    congr 1
    simpa [winv_winv] using Nw_mul_winv (winv δ)
  set N' := red.mapMatrix (Nw (winv δ ++ w ++ δ))
  have hN' : N' = Q * red.mapMatrix (Nw w) * P := by
    simp only [N', Nw_append, map_mul, Q, P]
  have hcol : N' *ᵥ Pi.single 0 1 = ε • Pi.single 0 1 := by
    rw [hN', ← mulVec_mulVec, hδ, ← mulVec_mulVec, hNx, mulVec_smul, ← hδ, mulVec_mulVec, hQP,
      one_mulVec]
  have h00 : N' 0 0 = ε := by simpa [mulVec, dotProduct, Pi.single_apply] using congrFun hcol 0
  have h10 : N' 1 0 = 0 := by simpa [mulVec, dotProduct, Pi.single_apply] using congrFun hcol 1
  have hdet := red_det_Nw (winv δ ++ w ++ δ)
  rw [det_fin_two] at hdet
  change N' 0 0 * N' 1 1 - N' 0 1 * N' 1 0 = 1 at hdet
  rw [h00, h10, mul_zero, sub_zero] at hdet
  have h11 : N' 1 1 = ε := by linear_combination ε * hdet - N' 1 1 * hε
  refine ⟨N' 0 1, ?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]

theorem T5_zero : T5 0 = 1 := by
  ext i j : 1; fin_cases i <;> fin_cases j <;> simp [T5]

theorem red_trace_Nw (w : List (Fin 3 × Bool)) :
    (red.mapMatrix (Nw w)).trace = red (Nw w).trace := by
  rw [RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace]

/-- An eigenvector of the reduced folded matrix for the eigenvalue `ε = ±1` of trace `2ε`. -/
theorem exists_eigen {w : List (Fin 3 × Bool)} {ε : ZMod 5} (hε : ε * ε = 1)
    (htr : red (Nw w).trace = 2 * ε) :
    ∃ x : Fin 2 → ZMod 5, x ≠ 0 ∧ red.mapMatrix (Nw w) *ᵥ x = ε • x := by
  have hdet : (ε • (1 : Matrix (Fin 2) (Fin 2) (ZMod 5)) - red.mapMatrix (Nw w)).det = 0 := by
    rw [det_smul_one_sub₂, red_det_Nw, red_trace_Nw, htr]
    linear_combination (-1 : ZMod 5) * hε
  obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨x, hx, ?_⟩
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hx0
  exact hx0.symm

theorem s_ne_neg_one_sub : s ≠ -1 - s := fun h ↦ by
  have := real_coord_inj (j := 0) (k := 1) (j' := -1) (k' := -1)
    (by push_cast; linear_combination h)
  omega

theorem s_ne_two : s ≠ 2 := fun h ↦ by
  have := real_coord_inj (j := 0) (k := 1) (j' := 2) (k' := 0) (by push_cast; linear_combination h)
  omega

/-- For `b = s`, a conjugate word has reduced folded matrix `T^n` with `n` a nonsquare. -/
theorem normal_form_s {w : List (Fin 3 × Bool)} (hb : (Nw w).trace = s) :
    ∃ w', (Mw w').trace = (Mw w).trace ∧ ∃ n : ZMod 5, (n = 2 ∨ n = 3) ∧
      red.mapMatrix (Nw w') = T5 n := by
  obtain ⟨x, hx, hNx⟩ := exists_eigen (w := w) (ε := 1) (by norm_num)
    (by rw [hb, red_s]; norm_num)
  obtain ⟨γ, n, hn⟩ := normal_form w (by norm_num) hx hNx
  set w' := winv γ ++ w ++ γ
  have hn' : red.mapMatrix (Nw w') = T5 n := hn
  refine ⟨w', trace_Mw_conj γ w, n, ?_, hn'⟩
  have htr : (Nw w').trace = s := by rw [trace_Nw_conj, hb]
  obtain ⟨k, hk5, hnk⟩ : ∃ k : ℕ, k < 5 ∧ n = -(k : ZMod 5) :=
    ⟨(-n).val, ZMod.val_lt _, by simp⟩
  have hk : red.mapMatrix (Nw (w' ++ wpow uw k)) = 1 := by
    rw [Nw_append, map_mul, hn', red_Nw_wpow_uw, T5_mul, hnk, neg_add_cancel, T5_zero]
  have h1 := Nw_eq_one_of_red hk
  rw [Nw_append, Nw_wpow] at h1
  have hN' : Nw w' = Nw uw ^ (5 - k) := by
    calc Nw w' = Nw w' * (Nw uw ^ k * Nw uw ^ (5 - k)) := by
          rw [← pow_add, Nat.add_sub_cancel' hk5.le, U_pow_five, Matrix.mul_one]
      _ = Nw uw ^ (5 - k) := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [hN'] at htr
  obtain ⟨t1, t2, t3, t4, t5⟩ := trace_U_pow
  interval_cases k
  · rw [t5] at htr; exact absurd htr.symm s_ne_two
  · rw [t4] at htr; exact absurd htr.symm s_ne_neg_one_sub
  · right; rw [hnk]; decide
  · left; rw [hnk]; decide
  · rw [t1] at htr; exact absurd htr.symm s_ne_neg_one_sub

theorem s_ne_neg_two : 1 + s ≠ -2 := fun h ↦ by
  have := real_coord_inj (j := 1) (k := 1) (j' := -2) (k' := 0) (by push_cast; linear_combination h)
  omega

theorem phi_ne_neg_s : 1 + s ≠ -s := fun h ↦ by
  have := real_coord_inj (j := 1) (k := 1) (j' := 0) (k' := -1) (by push_cast; linear_combination h)
  omega

/-- For `b = 1 + s`, a conjugate word has reduced folded matrix `-T^n` with `n = ±1`. -/
theorem normal_form_phi {w : List (Fin 3 × Bool)} (hb : (Nw w).trace = 1 + s) :
    ∃ w', (Mw w').trace = (Mw w).trace ∧ ∃ n : ZMod 5, (n = 1 ∨ n = 4) ∧
      red.mapMatrix (Nw w') = -T5 n := by
  obtain ⟨x, hx, hNx⟩ := exists_eigen (w := w) (ε := -1) (by norm_num)
    (by rw [hb, map_add, map_one, red_s]; decide)
  obtain ⟨γ, n', hn⟩ := normal_form w (by norm_num) hx hNx
  set w' := winv γ ++ w ++ γ
  obtain ⟨k, hk5, hnk⟩ : ∃ k : ℕ, k < 5 ∧ n' = (k : ZMod 5) := ⟨n'.val, ZMod.val_lt _, by simp⟩
  have hn' : red.mapMatrix (Nw w') = -T5 (-(k : ZMod 5)) := by
    rw [hn, hnk]; ext i j : 1; fin_cases i <;> fin_cases j <;> simp [T5]
  refine ⟨w', trace_Mw_conj γ w, -(k : ZMod 5), ?_, hn'⟩
  have htr : (Nw w').trace = 1 + s := by rw [trace_Nw_conj, hb]
  have hk : red.mapMatrix (Nw (w' ++ ul3 ++ wpow uw k)) = 1 := by
    rw [Nw_append, Nw_append, map_mul, map_mul, hn', Nw_ul3, red_Nw_wpow_uw, map_neg, map_one,
      neg_mul_neg, Matrix.mul_one, T5_mul, neg_add_cancel, T5_zero]
  have h1 := Nw_eq_one_of_red hk
  rw [Nw_append, Nw_append, Nw_wpow, Nw_ul3] at h1
  have hN' : Nw w' = -Nw uw ^ (5 - k) := by
    calc Nw w' = Nw w' * ((-1 * Nw uw ^ k) * (-1 * Nw uw ^ (5 - k))) := by
          rw [neg_one_mul, neg_one_mul, neg_mul_neg, ← pow_add, Nat.add_sub_cancel' hk5.le,
            U_pow_five, Matrix.mul_one]
      _ = -Nw uw ^ (5 - k) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (Nw w'), h1, Matrix.one_mul, neg_one_mul]
  rw [hN', trace_neg] at htr
  obtain ⟨t1, t2, t3, t4, t5⟩ := trace_U_pow
  interval_cases k
  · rw [t5] at htr; exact absurd htr.symm s_ne_neg_two
  · right; decide
  · rw [t3] at htr; exact absurd htr.symm phi_ne_neg_s
  · rw [t2] at htr; exact absurd htr.symm phi_ne_neg_s
  · left; decide

/-! ### The quartic test -/

/-- The discriminant `D(a, 1)` of `X³ - a X² + ā X - 1`. -/
noncomputable def Dq (a : 𝒪) : 𝒪 :=
  (a * conj a) ^ 2 - 4 * (a ^ 3 + conj a ^ 3) + 18 * (a * conj a) - 27

theorem disc_emb {y : ℂ} (hy : IsPrimitiveRoot y 5) (a : 𝒪) :
    disc (emb hy a) 1 = (emb hy (Dq a)).re := by
  simp only [Dq, map_sub, map_add, map_mul, map_pow, emb_conj, map_ofNat]
  have hc : ((starRingEnd ℂ) (emb hy a) ^ 3).re = ((emb hy a) ^ 3).re := by
    rw [← map_pow, Complex.conj_re]
  have h2 : ((‖emb hy a‖ : ℂ) ^ 2).re = ‖emb hy a‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [Complex.mul_conj']
  simp only [disc, map_one, one_mul, Complex.sub_re, Complex.add_re, ← Complex.ofReal_pow,
    Complex.ofReal_re]
  norm_num
  rw [hc, h2]
  ring

theorem disc_Mw_nonpos (w : List (Fin 3 × Bool)) : disc (σ₁ (Mw w).trace) 1 ≤ 0 := by
  have hp := preserves_map ω2_prim (Mw_preserves w) (map_S ω2_prim)
  obtain ⟨a, b, c, ha, hb, hc, hsum, hprod⟩ := spectrum_three hp pos_σ₁
  have h := disc_nonpos ha hb hc
  rw [hsum, hprod, ← RingHom.map_det, det_Mw, map_one, RingHom.mapMatrix_apply,
    ← AddMonoidHom.map_trace] at h
  exact h

/-- The quartic test: `σ₁(D(a, 1)) ≤ 0`. -/
theorem quartic {w : List (Fin 3 × Bool)} {D₀ D₁ : ℤ} (hD : Dq (Mw w).trace = D₀ + D₁ * s)
    (hpos : 0 < (D₀ : ℝ) + D₁ * s₁) : False := by
  have h := disc_Mw_nonpos w
  rw [disc_emb, hD, σ₁_real, Complex.ofReal_re] at h
  linarith

end Cyclo

end LittleGrasshopper.FourBraid
