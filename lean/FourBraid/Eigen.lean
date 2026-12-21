/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Local

/-!
# The norm of an eigenvector

Let `λ` be a root of the characteristic polynomial `p` of `M` with `λ λ̄ = 1` and
`h = p'(λ) ≠ 0`. A primitive eigenvector `v ∈ 𝒪³` for `λ` satisfies
`(v* S v) adj(λ - M) = h v v* S`. Writing `v* S v = ρ m`, the element `m` is real, positive at
both real places, and divides `h`. When the field norm of `h` is `1`, `5` or `121`, it follows
that `m² ≡ 1` modulo `ρ`. In the cases `b = -1` and `b = 1 + s` that survive the quartic test,
reducing the eigenvector modulo `ρ` shows instead that `m ≡ ±2c²`, which is not a square root
of `1` in `𝔽₅`.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

namespace Cyclo

open Matrix

/-! ### The rank one adjugate -/

/-- The row vector `v* H`. -/
noncomputable def hrow {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝒪) (v : Fin n → 𝒪) : Fin n → 𝒪 :=
  (fun i ↦ conj (v i)) ᵥ* H

theorem herm_self_eq {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝒪) (v : Fin n → 𝒪) :
    herm H v v = hrow H v ⬝ᵥ v := by
  rw [herm, hrow, dotProduct_mulVec]

/-- The `2 × 2` minors of the adjugate of a singular `3 × 3` matrix vanish. -/
theorem adj_minor {B : Matrix (Fin 3) (Fin 3) 𝒪} (hB : B.det = 0) (i j l : Fin 3) :
    adjugate B i j * adjugate B j l = adjugate B i l * adjugate B j j := by
  set Y := adjugate B
  have hY : adjugate Y = 0 := by
    rw [adjugate_adjugate B (by simp), hB]; simp
  have e : ∀ a b, adjugate Y a b = 0 := fun a b ↦ by rw [hY]; rfl
  have e00 : Y 1 1 * Y 2 2 - Y 1 2 * Y 2 1 = 0 := by simpa [adjugate_fin_three] using e 0 0
  have e01 : -(Y 0 1 * Y 2 2) + Y 0 2 * Y 2 1 = 0 := by simpa [adjugate_fin_three] using e 0 1
  have e02 : Y 0 1 * Y 1 2 - Y 0 2 * Y 1 1 = 0 := by simpa [adjugate_fin_three] using e 0 2
  have e10 : -(Y 1 0 * Y 2 2) + Y 1 2 * Y 2 0 = 0 := by simpa [adjugate_fin_three] using e 1 0
  have e11 : Y 0 0 * Y 2 2 - Y 0 2 * Y 2 0 = 0 := by simpa [adjugate_fin_three] using e 1 1
  have e12 : -(Y 0 0 * Y 1 2) + Y 0 2 * Y 1 0 = 0 := by simpa [adjugate_fin_three] using e 1 2
  have e20 : Y 1 0 * Y 2 1 - Y 1 1 * Y 2 0 = 0 := by simpa [adjugate_fin_three] using e 2 0
  have e21 : -(Y 0 0 * Y 2 1) + Y 0 1 * Y 2 0 = 0 := by simpa [adjugate_fin_three] using e 2 1
  have e22 : Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0 = 0 := by simpa [adjugate_fin_three] using e 2 2
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  all_goals first
      | ring1
      | linear_combination e00
      | linear_combination -e00
      | linear_combination e01
      | linear_combination -e01
      | linear_combination e02
      | linear_combination -e02
      | linear_combination e10
      | linear_combination -e10
      | linear_combination e11
      | linear_combination -e11
      | linear_combination e12
      | linear_combination -e12
      | linear_combination e20
      | linear_combination -e20
      | linear_combination e21
      | linear_combination -e21
      | linear_combination e22
      | linear_combination -e22

/-- A primitive eigenvector `v` for a simple root `ℓ` of `p`, with
`(v* H v) adj(ℓ - M) = p'(ℓ) v v* H`. -/
theorem eigen_formula {M H : Matrix (Fin 3) (Fin 3) 𝒪} (hM : dag M * H * M = H) {ℓ : 𝒪}
    (hℓ : ℓ * conj ℓ = 1) (hp : (ℓ • 1 - M).det = 0)
    (hh : (adjugate (ℓ • 1 - M)).trace ≠ 0) :
    ∃ v : Fin 3 → 𝒪, (∃ c : Fin 3 → 𝒪, ∑ i, c i * v i = 1) ∧ M *ᵥ v = ℓ • v ∧
      ∀ i l, herm H v v * adjugate (ℓ • 1 - M) i l =
        (adjugate (ℓ • 1 - M)).trace * v i * hrow H v l := by
  set B := ℓ • 1 - M
  set Y := adjugate B
  set h := Y.trace
  obtain ⟨j0, hj0⟩ : ∃ j, Y j j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hh (by simp [h, trace_fin_three, hcon])
  -- the primitive part `v` of the column `j0` of `Y`
  set I := Ideal.span (Set.range fun i ↦ Y i j0)
  set g := Submodule.IsPrincipal.generator I
  have hv : ∀ i, ∃ vi, vi * g = Y i j0 := fun i ↦ by
    have : Y i j0 ∈ Ideal.span {g} := by
      rw [Ideal.span, Submodule.IsPrincipal.span_singleton_generator]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact Ideal.mem_span_singleton'.mp this
  choose v hv using hv
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (Submodule.IsPrincipal.generator_mem I)
  have hg : g ≠ 0 := by
    intro h0; apply hj0; rw [← hv j0, h0, mul_zero]
  have hprim : ∑ i, c i * v i = 1 := by
    apply mul_right_cancel₀ hg
    calc (∑ i, c i * v i) * g = ∑ i, c i * (v i * g) := by
          rw [Finset.sum_mul]; simp only [mul_assoc]
      _ = 1 * g := by simp only [hv, one_mul]; exact hc
  have hMv : M *ᵥ v = ℓ • v := by
    have hBY : B * Y = 0 := by rw [mul_adjugate, hp, zero_smul]
    have hBv : g • (B *ᵥ v) = 0 := by
      funext i
      have := congrFun (congrFun hBY i) j0
      simp only [Matrix.mul_apply, Matrix.zero_apply, ← hv] at this
      simp only [Pi.smul_apply, mulVec, dotProduct, smul_eq_mul, Finset.mul_sum, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hBv' := (smul_eq_zero.mp hBv).resolve_left hg
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hBv'
    exact hBv'.symm
  refine ⟨v, ⟨c, hprim⟩, hMv, ?_⟩
  · -- the rank one formula
    set wr := hrow H v
    -- `v* H` is a left eigenvector: `v* H M = ℓ v* H`
    have hwM : wr ᵥ* M = ℓ • wr := by
      have h1 : conj ℓ • (fun i ↦ conj (v i)) = (fun i ↦ conj (v i)) ᵥ* dag M := by
        rw [← conj_mulVec, hMv]; funext i; simp
      have h2 : conj ℓ • (wr ᵥ* M) = wr := by
        simp only [wr, hrow]
        rw [← smul_vecMul, ← smul_vecMul, h1, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc,
          hM]
      calc wr ᵥ* M = (ℓ * conj ℓ) • (wr ᵥ* M) := by rw [hℓ, one_smul]
        _ = ℓ • wr := by rw [mul_smul, h2]
    have hwB : wr ᵥ* B = 0 := by
      rw [vecMul_sub, vecMul_smul, vecMul_one, hwM, sub_self]
    have hwY : wr ᵥ* Y = h • wr := by
      rw [show Y = B * B - B.trace • B + h • 1 from adjugate_eq₃ B, vecMul_add, vecMul_sub,
        ← vecMul_vecMul, vecMul_smul, vecMul_smul, hwB, vecMul_one]
      simp
    have hrowY : ∀ l, wr 0 * Y 0 l + wr 1 * Y 1 l + wr 2 * Y 2 l = h * wr l := fun l ↦ by
      have := congrFun hwY l
      simpa [vecMul, dotProduct, Fin.sum_univ_three] using this
    have hm : herm H v v = wr 0 * v 0 + wr 1 * v 1 + wr 2 * v 2 := by
      rw [herm_self_eq, dotProduct, Fin.sum_univ_three]
    have hstar : ∀ l, h * wr l * Y j0 j0 = g * herm H v v * Y j0 l := fun l ↦ by
      rw [hm]
      linear_combination -(Y j0 j0) * hrowY l - wr 0 * adj_minor hp 0 j0 l -
        wr 1 * adj_minor hp 1 j0 l - wr 2 * adj_minor hp 2 j0 l - wr 0 * Y j0 l * hv 0 -
        wr 1 * Y j0 l * hv 1 - wr 2 * Y j0 l * hv 2
    intro i l
    apply mul_right_cancel₀ hj0
    linear_combination -(herm H v v) * adj_minor hp i j0 l - herm H v v * Y j0 l * hv i -
      v i * hstar l

/-! ### The real element `m` -/

theorem q_ne_zero : q ≠ 0 := fun h0 ↦ by
  have := q_pow_five; rw [h0] at this; norm_num at this

theorem herm_S_expand (v : Fin 3 → 𝒪) : herm S v v = conj (v 0) * (ρ * v 0 - v 1) +
    conj (v 1) * (q * v 0 + ρ * v 1 - v 2) + conj (v 2) * (q * v 1 + ρ * v 2) := by
  simp [herm, S, dotProduct, mulVec, Fin.sum_univ_three]; ring

theorem conj_herm_S (v : Fin 3 → 𝒪) : conj (herm S v v) = -q ^ 4 * herm S v v := by
  rw [herm_S_expand]
  simp only [map_add, map_mul, map_sub, map_one, conj_conj, conj_q, ρ]
  cyc

theorem red_herm_S (v : Fin 3 → 𝒪) : red (herm S v v) = 0 := by
  rw [red_herm, red_S]; simp [dotProduct, mulVec, Fin.sum_univ_three]; ring

/-- `v* S v = ρ m` with `m` real. -/
theorem exists_herm_S (v : Fin 3 → 𝒪) : ∃ m, herm S v v = ρ * m ∧ conj m = m := by
  obtain ⟨m, hm⟩ := dvd_of_red_eq_zero (red_herm_S v)
  refine ⟨m, hm, ?_⟩
  have h := conj_herm_S v
  rw [hm, map_mul, conj_ρ] at h
  have hq4 : -q ^ 4 * ρ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 q_ne_zero)) ρ_ne_zero
  exact mul_left_cancel₀ hq4 (by linear_combination h)

/-! ### Positivity at the two real places -/

theorem emb_herm {y : ℂ} (hy : IsPrimitiveRoot y 5) {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝒪)
    (x z : Fin n → 𝒪) :
    emb hy (herm H x z) =
      cinner ((emb hy).mapMatrix H) (fun i ↦ emb hy (x i)) (fun i ↦ emb hy (z i)) := by
  simp [herm, cinner, dotProduct, mulVec, map_sum, emb_conj]

theorem cinner_smul_mat {n : ℕ} (c : ℂ) (H : Matrix (Fin n) (Fin n) ℂ) (x z : Fin n → ℂ) :
    cinner (c • H) x z = c * cinner H x z := by
  simp [cinner, smul_mulVec, dotProduct_smul]

/-- `σ(m) = ⟨σ v, σ v⟩` for Squier's form at `σ t`. -/
theorem emb_m {y : ℂ} (hy : IsPrimitiveRoot y 5) {v : Fin 3 → 𝒪} {m : 𝒪}
    (hm : herm S v v = ρ * m) :
    emb hy m = cinner (squier (emb hy t)) (fun i ↦ emb hy (v i)) (fun i ↦ emb hy (v i)) := by
  have h := emb_herm hy S v v
  rw [map_S, cinner_smul_mat, hm, map_mul] at h
  exact mul_left_cancel₀ (emb_ρ_ne_zero hy) h

theorem emb_vec_ne_zero {y : ℂ} (hy : IsPrimitiveRoot y 5) {v : Fin 3 → 𝒪} (hv : v ≠ 0) :
    (fun i ↦ emb hy (v i)) ≠ 0 := fun h0 ↦ hv (funext fun i ↦ emb_injective hy (by
  simpa using congrFun h0 i))

theorem pos_m_σ₁ {v : Fin 3 → 𝒪} (hv : v ≠ 0) {m : 𝒪} (hm : herm S v v = ρ * m) :
    0 < (σ₁ m).re := by
  rw [emb_m ω2_prim hm]
  exact pos_σ₁ _ (emb_vec_ne_zero ω2_prim hv)

theorem cinner_squier_two {t : ℂ} (x : Fin 3 → ℂ) (hx : x 2 = 0) :
    cinner (squier t) x x = star ![x 0, x 1] ⬝ᵥ (squier₂ t *ᵥ ![x 0, x 1]) := by
  simp [cinner, squier, squier₂, dotProduct, mulVec, Fin.sum_univ_three, Fin.sum_univ_two, hx]

/-- If `M` preserves a form of signature `(2, 1)` that is positive definite on the first two
coordinates, `λ` is a unimodular eigenvalue with eigenvector `v` and `|tr M| > 3`, then
`v` has positive norm: the other two eigenvectors span a hyperbolic plane orthogonal to `v`. -/
theorem pos_of_eigen {M' : Matrix (Fin 3) (Fin 3) ℂ} {t : ℂ}
    (hM : M'ᴴ * squier t * M' = squier t)
    (hpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (squier₂ t *ᵥ v)).re)
    {A ℓ : ℂ} (htr : M'.trace = A) (hadj : (adjugate M').trace = starRingEnd ℂ A)
    (hdet : M'.det = 1) (hℓ : ℓ * starRingEnd ℂ ℓ = 1)
    (hp : ℓ ^ 3 - A * ℓ ^ 2 + starRingEnd ℂ A * ℓ - 1 = 0) (hA : 9 < ‖A‖ ^ 2)
    {v : Fin 3 → ℂ} (hv : v ≠ 0) (hMv : M' *ᵥ v = ℓ • v) :
    0 < (cinner (squier t) v v).re := by
  set H := squier t
  have hℓn : ‖ℓ‖ = 1 := by
    rw [Complex.mul_conj'] at hℓ
    have : ‖ℓ‖ ^ 2 = 1 := by exact_mod_cast hℓ
    nlinarith [norm_nonneg ℓ]
  -- a root `μ` of `X² - (A - ℓ) X + ℓ̄`, which has `|μ| ≠ 1`
  obtain ⟨μ, hμ⟩ : ∃ μ, 1 * (μ * μ) + (-(A - ℓ)) * μ + starRingEnd ℂ ℓ = 0 :=
    exists_quadratic_eq_zero one_ne_zero (IsAlgClosed.isSquare _)
  have hμn : ‖μ‖ ≠ 1 := by
    intro h1
    have hprod : μ * (A - ℓ - μ) = starRingEnd ℂ ℓ := by linear_combination -hμ
    have hμ' : ‖A - ℓ - μ‖ = 1 := by
      have := congrArg norm hprod
      rwa [norm_mul, Complex.norm_conj, hℓn, h1, one_mul] at this
    have : ‖A‖ ≤ 3 := by
      calc ‖A‖ = ‖ℓ + μ + (A - ℓ - μ)‖ := by congr 1; ring
        _ ≤ ‖ℓ‖ + ‖μ‖ + ‖A - ℓ - μ‖ := norm_add₃_le
        _ = 3 := by rw [hℓn, h1, hμ']; norm_num
    nlinarith [norm_nonneg A]
  -- an eigenvector `u` for `μ`
  have hdetμ : (μ • 1 - M').det = 0 := by
    rw [det_smul_one_sub₃, htr, hadj, hdet]
    linear_combination (μ - ℓ) * hμ + μ * starRingEnd ℂ ℓ * hp +
      (1 - μ * (ℓ ^ 2 - A * ℓ + starRingEnd ℂ A)) * hℓ
  obtain ⟨u, hu, hu0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetμ
  have hMu : M' *ᵥ u = μ • u := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hu0; exact hu0.symm
  have key : ∀ (x z : Fin 3 → ℂ) (α β : ℂ), M' *ᵥ x = α • x → M' *ᵥ z = β • z →
      (starRingEnd ℂ α * β - 1) * cinner H x z = 0 := fun x z α β hx hz ↦ by
    have := cinner_mulVec hM x z
    rw [hx, hz, cinner_smul_left, cinner_smul_right] at this
    linear_combination this
  have hne : ∀ α β : ℂ, ‖α‖ = 1 → ‖β‖ ≠ 1 → starRingEnd ℂ α * β - 1 ≠ 0 ∧
      starRingEnd ℂ β * α - 1 ≠ 0 := fun α β hα hβ ↦ by
    constructor <;> intro h0 <;> apply hβ
    · have := congrArg norm (sub_eq_zero.mp h0)
      rwa [norm_mul, Complex.norm_conj, hα, one_mul, norm_one] at this
    · have := congrArg norm (sub_eq_zero.mp h0)
      rwa [norm_mul, Complex.norm_conj, hα, mul_one, norm_one] at this
  have huu : cinner H u u = 0 := by
    have hμμ : starRingEnd ℂ μ * μ - 1 ≠ 0 := by
      rw [mul_comm, Complex.mul_conj']
      intro h0
      apply hμn
      have : ‖μ‖ ^ 2 = 1 := by exact_mod_cast sub_eq_zero.mp h0
      nlinarith [norm_nonneg μ]
    exact (mul_eq_zero.mp (key u u μ μ hMu hMu)).resolve_left hμμ
  have huv : cinner H u v = 0 :=
    (mul_eq_zero.mp (key u v μ ℓ hMu hMv)).resolve_left (hne ℓ μ hℓn hμn).2
  have hvu : cinner H v u = 0 :=
    (mul_eq_zero.mp (key v u ℓ μ hMv hMu)).resolve_left (hne ℓ μ hℓn hμn).1
  -- `u₂ ≠ 0`, since `H` is positive definite on the first two coordinates
  have hu2 : u 2 ≠ 0 := by
    intro h2
    have hne' : ![u 0, u 1] ≠ 0 := by
      intro h0
      apply hu
      funext i
      fin_cases i
      · simpa using congrFun h0 0
      · simpa using congrFun h0 1
      · simpa using h2
    have := hpos _ hne'
    rw [← cinner_squier_two u h2, huu, Complex.zero_re] at this
    exact lt_irrefl _ this
  -- `x = v₂ u - u₂ v` lies in the positive plane
  set x := v 2 • u - u 2 • v
  have hx2 : x 2 = 0 := by simp [x]; ring
  have hxx : cinner H x x = starRingEnd ℂ (u 2) * u 2 * cinner H v v := by
    simp only [x, cinner_sub_left, cinner_sub_right, cinner_smul_left, cinner_smul_right, huu,
      huv, hvu]
    ring
  have hx0 : ![x 0, x 1] ≠ 0 := by
    intro h0
    have hx : x = 0 := by
      funext i
      fin_cases i
      · simpa using congrFun h0 0
      · simpa using congrFun h0 1
      · simpa using hx2
    -- then `v` is a multiple of `u`, so `ℓ = μ`
    have hvu' : v = (v 2 / u 2) • u := by
      funext i
      have := congrFun hx i
      simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination -this
    have h1 : ℓ • v = μ • v := by
      rw [← hMv, hvu', mulVec_smul, hMu, smul_comm]
    have h2 : (ℓ - μ) • v = 0 := by rw [sub_smul, h1, sub_self]
    have h3 := (smul_eq_zero.mp h2).resolve_right hv
    apply hμn
    rw [← sub_eq_zero.mp h3, hℓn]
  have := hpos _ hx0
  rw [← cinner_squier_two x hx2, hxx, mul_comm (starRingEnd ℂ (u 2)), Complex.mul_conj'] at this
  have hu2' : 0 < ‖u 2‖ ^ 2 := by positivity
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul] at this
  exact pos_of_mul_pos_right this hu2'.le

/-! ### The norm lemma -/

theorem trace_map {n : ℕ} (f : 𝒪 →+* ℂ) (X : Matrix (Fin n) (Fin n) 𝒪) :
    (f.mapMatrix X).trace = f X.trace := by
  rw [RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace]

/-- If the positive integer `n` has `n² ∣ N` with `N ∈ {1, 5, 121}`, then `n ≡ 1 (mod 5)`. -/
theorem emod_five_of_sq_dvd {n N : ℤ} (hn : 0 < n) (hd : n ^ 2 ∣ N)
    (hN : N = 1 ∨ N = 5 ∨ N = 121) : n % 5 = 1 := by
  have hNpos : 0 < N := by omega
  have hle : n ^ 2 ≤ N := Int.le_of_dvd hNpos hd
  have h121 : N ≤ 121 := by omega
  have h11 : n ≤ 11 := by nlinarith
  rcases hN with rfl | rfl | rfl <;> interval_cases n <;> revert hd <;> norm_num

/-- **The norm lemma.** Let `ℓ` be a unimodular root of `p` with `h = p'(ℓ) ≠ 0`, where
`h h̄ = A + B s` has norm `A² - AB - B² ∈ {1, 5, 121}`, and suppose `σ₀(a ā) > 9`. Then a primitive
eigenvector `v` for `ℓ` has `v* S v = ρ m` with `m² ≡ 1` modulo `ρ`, and
`ρ m adj(ℓ - M) = h v v* S`. -/
theorem norm_lemma (w : List (Fin 3 × Bool)) {ℓ h : 𝒪} (hℓ : ℓ * conj ℓ = 1)
    (hp : ℓ ^ 3 - (Mw w).trace * ℓ ^ 2 + conj (Mw w).trace * ℓ - 1 = 0)
    (hh : h = 3 * ℓ ^ 2 - 2 * (Mw w).trace * ℓ + conj (Mw w).trace) (hh0 : h ≠ 0)
    {A B : ℤ} (hhh : h * conj h = A + B * s)
    (hN : A ^ 2 - A * B - B ^ 2 = 1 ∨ A ^ 2 - A * B - B ^ 2 = 5 ∨ A ^ 2 - A * B - B ^ 2 = 121)
    {ja ka : ℤ} (haa : (Mw w).trace * conj (Mw w).trace = ja + ka * s) (h9 : 9 < ja + ka * s₀) :
    ∃ v : Fin 3 → 𝒪, (∃ c : Fin 3 → 𝒪, ∑ i, c i * v i = 1) ∧ Mw w *ᵥ v = ℓ • v ∧
      ∃ m : 𝒪, herm S v v = ρ * m ∧ red m ^ 2 = 1 ∧
        ∀ i l, ρ * m * adjugate (ℓ • 1 - Mw w) i l = h * v i * hrow S v l := by
  set a := (Mw w).trace
  have hdet : (ℓ • 1 - Mw w).det = 0 := by
    rw [det_smul_one_sub₃, trace_adjugate_Mw, det_Mw]; exact hp
  have htr : (adjugate (ℓ • 1 - Mw w)).trace = h := by
    rw [trace_adj_smul_one_sub₃, trace_adjugate_Mw, hh]
  obtain ⟨v, ⟨c, hc⟩, hMv, hform⟩ :=
    eigen_formula (Mw_preserves w) hℓ hdet (by rw [htr]; exact hh0)
  rw [htr] at hform
  obtain ⟨m, hm, hmr⟩ := exists_herm_S v
  have hv : v ≠ 0 := by
    rintro rfl; simp at hc
  refine ⟨v, ⟨c, hc⟩, hMv, m, hm, ?_, fun i l ↦ by rw [← hm]; exact hform i l⟩
  -- positivity at both real places
  obtain ⟨jm, km, hmjk⟩ := exists_real_coord hmr
  have hpos₁ : 0 < (jm : ℝ) + km * s₁ := by
    have := pos_m_σ₁ hv hm
    rwa [hmjk, σ₁_real, Complex.ofReal_re] at this
  have hpos₀ : 0 < (jm : ℝ) + km * s₀ := by
    have hp₀ := pos_of_eigen (M' := σ₀.mapMatrix (Mw w)) (A := σ₀ a) (ℓ := σ₀ ℓ)
      (preserves_map ω_prim (Mw_preserves w) (map_S ω_prim)) pos₂_σ₀ (trace_map _ _)
      (by rw [← RingHom.map_adjugate, trace_map, trace_adjugate_Mw, emb_conj])
      (by rw [← RingHom.map_det, det_Mw, map_one])
      (by rw [← emb_conj, ← map_mul, hℓ, map_one])
      (by have := congrArg σ₀ hp; simpa [emb_conj] using this)
      (by
        have e : (σ₀ a * starRingEnd ℂ (σ₀ a)).re = ‖σ₀ a‖ ^ 2 := by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [← e, ← emb_conj, ← map_mul, haa, σ₀_real, Complex.ofReal_re]
        exact_mod_cast h9)
      (emb_vec_ne_zero ω_prim hv)
      (by
        funext i
        have e := RingHom.map_mulVec σ₀ (Mw w) v i
        rw [hMv] at e
        simp only [RingHom.mapMatrix_apply, Pi.smul_apply, smul_eq_mul, map_mul] at e ⊢
        exact e.symm)
    rwa [← emb_m ω_prim hm, hmjk, σ₀_real, Complex.ofReal_re] at hp₀
  -- `m ∣ h`
  have hwS : ∀ n, ∑ l, hrow S v l * adjugate S l n = ρ * (s * q) * conj (v n) := fun n ↦ by
    have e : hrow S v ᵥ* adjugate S = S.det • (fun i ↦ conj (v i)) := by
      rw [hrow, vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one]
    have := congrFun e n
    rw [det_S] at this
    simpa [vecMul, dotProduct] using this
  set Y := adjugate (ℓ • 1 - Mw w)
  have hX : ∀ i n, m * (Y * adjugate S) i n = h * (s * q) * v i * conj (v n) := fun i n ↦ by
    apply eq_of_ρ_mul
    calc ρ * (m * (Y * adjugate S) i n) = ∑ l, ρ * m * Y i l * adjugate S i l * 0 +
          ∑ l, (ρ * m * Y i l) * adjugate S l n := by
          rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]; simp only [mul_zero,
            Finset.sum_const_zero, zero_add]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ l, h * v i * (hrow S v l * adjugate S l n) := by
          simp only [mul_zero, Finset.sum_const_zero, zero_add]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [← hm, hform i l]; ring
      _ = ρ * (h * (s * q) * v i * conj (v n)) := by rw [← Finset.mul_sum, hwS n]; ring
  have hc' : ∑ n, conj (c n) * conj (v n) = 1 := by
    simpa [map_sum] using congrArg conj hc
  have hdvd : m ∣ h * (s * q) := by
    have h1 : h * (s * q) = ∑ i, ∑ n, c i * conj (c n) * (h * (s * q) * v i * conj (v n)) := by
      calc h * (s * q) = h * (s * q) * ((∑ i, c i * v i) * (∑ n, conj (c n) * conj (v n))) := by
            rw [hc, hc']; ring
        _ = _ := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [h1]
    exact Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun n _ ↦
      dvd_mul_of_dvd_right ⟨_, (hX i n).symm⟩ _
  obtain ⟨x, hx⟩ : m ∣ h := by
    have e : h = h * (s * q) * (q ^ 4 * (1 + s)) := by
      linear_combination -h * q ^ 5 * s_mul_phi - h * q_pow_five
    rw [e]; exact dvd_mul_of_dvd_left hdvd _
  -- norms
  obtain ⟨jx, kx, hxjk⟩ := exists_real_coord (x := x * conj x) (by rw [map_mul, conj_conj,
      mul_comm])
  have hcoord : (A : 𝒪) + B * s = ((((jm ^ 2 + km ^ 2) * jx + (2 * jm * km - km ^ 2) * kx : ℤ)) :
      𝒪) +
      (((jm ^ 2 + km ^ 2) * kx + (2 * jm * km - km ^ 2) * jx - (2 * jm * km - km ^ 2) * kx : ℤ) : 𝒪)
        * s := by
    rw [← hhh, hx, map_mul, hmr, show m * x * (m * conj x) = m ^ 2 * (x * conj x) by ring, hxjk,
      hmjk]
    push_cast
    linear_combination ((2 * jm * km * kx + km ^ 2 * jx : 𝒪) + (km ^ 2 * kx : 𝒪) * (s - 1)) * s_sq
  obtain ⟨hA, hB⟩ := real_coord_inj hcoord
  have hNm : 0 < jm ^ 2 - jm * km - km ^ 2 := by
    have : ((jm ^ 2 - jm * km - km ^ 2 : ℤ) : ℝ) = (jm + km * s₀) * (jm + km * s₁) := by
      push_cast; linear_combination (-(jm : ℝ) * km) * s₀_add_s₁ - (km : ℝ) ^ 2 * s₀_mul_s₁
    exact_mod_cast (this ▸ mul_pos hpos₀ hpos₁ : (0 : ℝ) < ((jm ^ 2 - jm * km - km ^ 2 : ℤ) : ℝ))
  have hn5 := emod_five_of_sq_dvd hNm ⟨jx ^ 2 - jx * kx - kx ^ 2, by rw [hA, hB]; ring⟩ hN
  have hz : ((jm ^ 2 - jm * km - km ^ 2 : ℤ) : ZMod 5) = 1 := by
    rw [← ZMod.intCast_mod, Nat.cast_ofNat, hn5]; rfl
  rw [hmjk]
  simp only [map_add, map_mul, map_intCast, red_s]
  push_cast at hz
  linear_combination hz + five_zmod ((jm : ZMod 5) * km + km ^ 2)

/-! ### A nonsquare modulo `ρ` -/

/-- The inverse of `Cm`. -/
def Cmi : Matrix (Fin 3) (Fin 3) (ZMod 5) := !![1, 0, -1; 0, 1, 0; 0, 0, 1]

theorem Cm_mul_Cmi : Cm * Cmi = 1 := by decide

theorem Cmi_mul_Cm : Cmi * Cm = 1 := by decide

/-- An eigenvector of `M` modulo `ρ`, in the basis `e₁, e₂, r`. -/
theorem extM_mulVec {w : List (Fin 3 × Bool)} {z : Fin 2 → ZMod 5}
    (hz : red.mapMatrix (Mw w) * Cm = Cm * extM (red.mapMatrix (Nw w)) z) {ε : ZMod 5}
    {v : Fin 3 → ZMod 5} (hv : red.mapMatrix (Mw w) *ᵥ v = ε • v) :
    extM (red.mapMatrix (Nw w)) z *ᵥ (Cmi *ᵥ v) = ε • (Cmi *ᵥ v) := by
  have hX : extM (red.mapMatrix (Nw w)) z = Cmi * red.mapMatrix (Mw w) * Cm := by
    rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc, Cmi_mul_Cm, Matrix.one_mul]
  rw [hX, mulVec_mulVec, Matrix.mul_assoc, Cm_mul_Cmi, Matrix.mul_one, ← mulVec_mulVec, hv,
    mulVec_smul]

theorem red_eigen {w : List (Fin 3 × Bool)} {ℓ : 𝒪} {v : Fin 3 → 𝒪} (hMv : Mw w *ᵥ v = ℓ • v) :
    red.mapMatrix (Mw w) *ᵥ (fun i ↦ red (v i)) = red ℓ • fun i ↦ red (v i) := by
  funext i
  have e := RingHom.map_mulVec red (Mw w) v i
  rw [hMv] at e
  simpa [RingHom.mapMatrix_apply, Function.comp_def] using e.symm

theorem nonsquare (c : ZMod 5) : (2 * c ^ 2) ^ 2 ≠ 1 := by revert c; decide

/-- **The case `b = -1`.** A primitive eigenvector for an eigenvalue `ℓ ≡ 1` reduces to a
multiple `c r` of `r = e₁ + e₃`, so that `m ≡ 2c²`, which is not `±1`. -/
theorem false_of_b_neg_one {w : List (Fin 3 × Bool)} (hb : (Nw w).trace = -1) {ℓ h : 𝒪}
    (hℓ : ℓ * conj ℓ = 1) (hℓ1 : red ℓ = 1)
    (hp : ℓ ^ 3 - (Mw w).trace * ℓ ^ 2 + conj (Mw w).trace * ℓ - 1 = 0)
    (hh : h = 3 * ℓ ^ 2 - 2 * (Mw w).trace * ℓ + conj (Mw w).trace) (hh0 : h ≠ 0)
    {A B : ℤ} (hhh : h * conj h = A + B * s)
    (hN : A ^ 2 - A * B - B ^ 2 = 1 ∨ A ^ 2 - A * B - B ^ 2 = 5 ∨ A ^ 2 - A * B - B ^ 2 = 121)
    {ja ka : ℤ} (haa : (Mw w).trace * conj (Mw w).trace = ja + ka * s)
    (h9 : 9 < ja + ka * s₀) : False := by
  obtain ⟨v, -, hMv, m, hm, hm2, -⟩ := norm_lemma w hℓ hp hh hh0 hhh hN haa h9
  obtain ⟨z, hz⟩ := adapted_word w
  have hXu := extM_mulVec hz (red_eigen hMv)
  rw [hℓ1, one_smul] at hXu
  set N := red.mapMatrix (Nw w)
  have htr : N 0 0 + N 1 1 = -1 := by
    have := red_trace_Nw w
    rw [hb, trace_fin_two, map_neg, map_one] at this
    exact this
  have hdet : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by
    have := red_det_Nw w; rwa [det_fin_two] at this
  have e0 : N 0 0 * (red (v 0) - red (v 2)) + N 0 1 * red (v 1) = red (v 0) - red (v 2) := by
    simpa [extM, Cmi, mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using
      congrFun hXu 0
  have e1 : N 1 0 * (red (v 0) - red (v 2)) + N 1 1 * red (v 1) = red (v 1) := by
    simpa [extM, Cmi, mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using
      congrFun hXu 1
  have h0 : red (v 0) - red (v 2) = 0 := by
    have h3 : 3 * (red (v 0) - red (v 2)) = 0 := by
      linear_combination (N 1 1 - 1) * e0 - N 0 1 * e1 - (red (v 0) - red (v 2)) * hdet +
        (red (v 0) - red (v 2)) * htr
    linear_combination 2 * h3 - five_zmod (red (v 0) - red (v 2))
  have h1 : red (v 1) = 0 := by
    have h3 : 3 * red (v 1) = 0 := by
      linear_combination -N 1 0 * e0 + (N 0 0 - 1) * e1 - red (v 1) * hdet + red (v 1) * htr
    linear_combination 2 * h3 - five_zmod (red (v 1))
  obtain ⟨g0, hg0⟩ := dvd_of_red_eq_zero (x := v 0 - v 2) (by rw [map_sub]; exact h0)
  obtain ⟨g1, hg1⟩ := dvd_of_red_eq_zero h1
  have hv0 : v 0 = v 2 + ρ * g0 := by linear_combination hg0
  -- `v* S v = ρ Φ` with `Φ ≡ 2 v₂²`
  have hΦ : herm S v v = ρ * ((conj (v 2) - q ^ 4 * ρ * conj g0) * (v 2 + ρ * g0 - g1) -
      q ^ 4 * ρ * conj g1 * (-v 2 + q * g0 + ρ * g1) + conj (v 2) * (q * g1 + v 2)) := by
    rw [herm_S_expand, hv0, hg1]
    simp only [map_add, map_mul, conj_ρ]
    rw [ρ]
    ring
  rw [hm] at hΦ
  have hred := congrArg red (eq_of_ρ_mul hΦ)
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, red_conj, red_ρ, red_q] at hred
  rw [hred] at hm2
  exact nonsquare (red (v 2)) (by linear_combination hm2)

theorem red_hrow {n : ℕ} (H : Matrix (Fin n) (Fin n) 𝒪) (v : Fin n → 𝒪) (l : Fin n) :
    red (hrow H v l) = ((fun i ↦ red (v i)) ᵥ* red.mapMatrix H) l := by
  rw [hrow, RingHom.map_vecMul]
  simp [Function.comp_def, red_conj, RingHom.mapMatrix_apply]

/-- **The case `b = φ`.** Here `λ = -1` and `h = ρ h'` with `h' ≡ 1`. Reducing
`m adj(-1 - M) = h' v v* S` modulo `ρ` in the normal form `N ≡ -Tⁿ` gives `2 m n ≡ -c²`, which is
impossible when `m² ≡ n² ≡ 1`. -/
theorem false_of_b_phi {w : List (Fin 3 × Bool)} (hb : (Nw w).trace = 1 + s) {h h' : 𝒪}
    (hp : -2 - (Mw w).trace - conj (Mw w).trace = 0)
    (hh : h = 3 + 2 * (Mw w).trace + conj (Mw w).trace) (hh' : h = ρ * h') (hred' : red h' = 1)
    {A B : ℤ} (hhh : h * conj h = A + B * s)
    (hN : A ^ 2 - A * B - B ^ 2 = 1 ∨ A ^ 2 - A * B - B ^ 2 = 5 ∨ A ^ 2 - A * B - B ^ 2 = 121)
    {ja ka : ℤ} (haa : (Mw w).trace * conj (Mw w).trace = ja + ka * s)
    (h9 : 9 < ja + ka * s₀) : False := by
  obtain ⟨w', htr, n, hn, hN'⟩ := normal_form_phi hb
  have hh0 : h ≠ 0 := by
    rw [hh']
    refine mul_ne_zero ρ_ne_zero fun h0 ↦ ?_
    rw [h0, map_zero] at hred'
    exact zero_ne_one hred'
  obtain ⟨v, -, -, m, hm, hm2, hform⟩ := norm_lemma w' (ℓ := -1) (by simp)
    (by rw [htr]; linear_combination hp) (by rw [htr, hh]; ring) hh0 hhh hN
    (by rw [htr]; exact haa) h9
  obtain ⟨z, hz⟩ := adapted_word w'
  rw [hN'] at hz
  have hM : red.mapMatrix (Mw w') = Cm * extM (-T5 n) z * Cmi := by
    rw [← hz, Matrix.mul_assoc, Cm_mul_Cmi, Matrix.mul_one]
  -- reduce `m adj(-1 - M) = h' v v* S` modulo `ρ`
  have hneg : ((-1 : 𝒪) • (1 : Matrix (Fin 3) (Fin 3) 𝒪)) = -1 := by simp
  have key : ∀ i l, red m * adjugate (-1 - red.mapMatrix (Mw w')) i l =
      red (v i) * ((fun i ↦ red (v i)) ᵥ* red.mapMatrix S) l := fun i l ↦ by
    have e := hform i l
    rw [hh', mul_assoc, mul_assoc, mul_assoc, hneg] at e
    have e2 := congrArg red (eq_of_ρ_mul e)
    have hY : red (adjugate (-1 - Mw w') i l) = adjugate (-1 - red.mapMatrix (Mw w')) i l := by
      rw [← map_one red.mapMatrix, ← map_neg, ← map_sub, ← RingHom.map_adjugate]; rfl
    rw [map_mul, map_mul, map_mul, hred', one_mul, red_hrow, hY] at e2
    exact e2
  have eA := key 0 1
  have eB := key 2 1
  rw [hM, red_S] at eA eB
  simp only [Cm, extM, T5, Fin.isValue, Matrix.neg_apply, of_apply, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, neg_zero, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd,
      vecMul_cons, head_cons, one_smul, tail_cons, zero_smul, empty_vecMul, add_zero, zero_add,
      add_cons, empty_add_empty, Matrix.symm_of, empty_mul, coe_rowEquiv, row_of, Cmi, smul_cons,
      smul_eq_mul, mul_one, mul_zero, mul_neg, neg_add_rev, neg_neg, smul_empty, neg_smul,
      neg_cons, neg_empty, adjugate_fin_three, Matrix.sub_apply, one_apply_eq, sub_self, cons_val,
      zero_mul, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne, zero_sub, zero_ne_one,
      one_ne_zero, sub_add_cancel_left, neg_mul, sub_neg_eq_add, vecMul, dotProduct,
      Fin.sum_univ_three] at eA eB
  have hmn : red m * n = 2 * (red (v 0) - red (v 2)) ^ 2 := by
    linear_combination 3 * eA - 3 * eB - five_zmod (red m * n + (red (v 0) - red (v 2)) ^ 2)
  have hn2 : n ^ 2 = 1 := by rcases hn with rfl | rfl <;> decide
  apply nonsquare (red (v 0) - red (v 2))
  rw [← hmn]
  linear_combination n ^ 2 * hm2 + hn2

end Cyclo

end LittleGrasshopper.FourBraid
