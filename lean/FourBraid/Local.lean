/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Unitary

/-!
# Two local arguments at `ρ`

Two of the cases that survive the quartic test are ruled out by expanding the braid action
modulo `ρ²`: the case `b = -2`, where the discriminant of the characteristic polynomial turns
out to be divisible by `ρ⁴`, and the case `b = s`, where `p(1) = ā - a` is computed modulo `ρ²`
in two ways.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

namespace Cyclo

open Matrix

/-! ### Change of basis -/

section Conj

variable {P P' : Matrix (Fin 3) (Fin 3) 𝒪}

theorem conj_trace (h : P * P' = 1) (X : Matrix (Fin 3) (Fin 3) 𝒪) :
    (P' * X * P).trace = X.trace := by
  rw [trace_mul_cycle, h, Matrix.one_mul]

theorem conj_det (h' : P' * P = 1) (X : Matrix (Fin 3) (Fin 3) 𝒪) :
    (P' * X * P).det = X.det := by
  have e := congrArg det h'
  rw [det_mul, det_one] at e
  rw [det_mul, det_mul]
  linear_combination X.det * e

theorem conj_trace_adj (h : P * P' = 1) (X : Matrix (Fin 3) (Fin 3) 𝒪) :
    (adjugate (P' * X * P)).trace = (adjugate X).trace := by
  rw [adjugate_mul_distrib, adjugate_mul_distrib, trace_mul_comm, Matrix.mul_assoc,
    ← adjugate_mul_distrib, h, adjugate_one, Matrix.mul_one]

theorem conj_preserves (h : P * P' = 1) {X H : Matrix (Fin 3) (Fin 3) 𝒪}
    (hX : dag X * H * X = H) :
    dag (P' * X * P) * (dag P * H * P) * (P' * X * P) = dag P * H * P := by
  have e : dag P' * dag P = 1 := by rw [← dag_mul, h, dag_one]
  calc dag (P' * X * P) * (dag P * H * P) * (P' * X * P)
      = dag P * (dag X * (dag P' * dag P) * H * (P * P') * X) * P := by
        simp only [dag_mul, Matrix.mul_assoc]
    _ = dag P * H * P := by rw [e, h, Matrix.mul_one, Matrix.mul_one, hX]

/-- The characteristic polynomial `p(x) = x³ - a x² + ā x - 1` of a conjugate of `M` and the
trace `p'(x)` of the adjugate of `x - M`. -/
theorem charpoly_conj (h : P * P' = 1) (h' : P' * P = 1) (w : List (Fin 3 × Bool)) (x : 𝒪) :
    (x • 1 - P' * Mw w * P).det =
        x ^ 3 - (Mw w).trace * x ^ 2 + conj (Mw w).trace * x - 1 ∧
      (adjugate (x • 1 - P' * Mw w * P)).trace =
        3 * x ^ 2 - 2 * (Mw w).trace * x + conj (Mw w).trace := by
  rw [det_smul_one_sub₃, trace_adj_smul_one_sub₃, conj_trace h, conj_det h', conj_trace_adj h,
    trace_adjugate_Mw, det_Mw]
  exact ⟨rfl, rfl⟩

end Conj

theorem red_dag {n : ℕ} (X : Matrix (Fin n) (Fin n) 𝒪) :
    red.mapMatrix (dag X) = (red.mapMatrix X)ᵀ := by
  ext i j : 1
  simp [dag, red_conj]

/-- If `M` preserves `H`, `M x = x' + ρ g`, `M y = y' + ρ k` and `x'* H y' = x* H y + ρ c`, then
`c + x'* H k - g* H y' ≡ 0` modulo `ρ`. -/
theorem red_herm_cross {n : ℕ} {M H : Matrix (Fin n) (Fin n) 𝒪} (hM : dag M * H * M = H)
    {x y x' y' g k : Fin n → 𝒪} {c : 𝒪} (hx : M *ᵥ x = x' + ρ • g)
    (hy : M *ᵥ y = y' + ρ • k) (hc : herm H x' y' = herm H x y + ρ * c) :
    red c + red (herm H x' k) - red (herm H g y') = 0 := by
  have h := herm_mulVec hM x y
  rw [hx, hy] at h
  simp only [herm_add_left, herm_add_right, herm_smul_left, herm_smul_right, conj_ρ, hc] at h
  have h2 : ρ * (c + herm H x' k - q ^ 4 * herm H g y' - q ^ 4 * ρ * herm H g k) = ρ * 0 := by
    linear_combination h
  have h3 := congrArg red (eq_of_ρ_mul h2)
  simpa using h3

/-- Translating the variable preserves the discriminant: with `A = 3h - a`, `B = p'(h)` and
`C = p(h)`, `D = A² B² - 4 B³ - 4 A³ C + 18 A B C - 27 C²`. -/
theorem Dq_translate (a h : 𝒪) :
    Dq a = (3 * h - a) ^ 2 * (3 * h ^ 2 - 2 * a * h + conj a) ^ 2
      - 4 * (3 * h ^ 2 - 2 * a * h + conj a) ^ 3
      - 4 * (3 * h - a) ^ 3 * (h ^ 3 - a * h ^ 2 + conj a * h - 1)
      + 18 * (3 * h - a) * (3 * h ^ 2 - 2 * a * h + conj a) * (h ^ 3 - a * h ^ 2 + conj a * h - 1)
      - 27 * (h ^ 3 - a * h ^ 2 + conj a * h - 1) ^ 2 := by
  rw [Dq]; ring

/-! ### The case `b = -2` -/

theorem red_S : red.mapMatrix S = !![0, -1, 0; 1, 0, -1; 0, 1, 0] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [S, ρ]

theorem five_zmod (x : ZMod 5) : 5 * x = 0 := by
  rw [show (5 : ZMod 5) = 0 from rfl, zero_mul]

/-- If `b = -2`, then `ρ⁴` divides the discriminant `D(a, 1)`. -/
theorem rho_four_dvd_Dq {w : List (Fin 3 × Bool)} (hb : (Nw w).trace = -2) :
    ρ ^ 4 ∣ Dq (Mw w).trace := by
  have hN : Nw w = ((-1 : ℤ) : 𝒪) • 1 :=
    Nw_eq_of_trace (by norm_num) (by rw [hb]; push_cast; ring)
  obtain ⟨z, hz⟩ := adapted_word w
  have hredN : red.mapMatrix (Nw w) = -1 := by
    rw [hN]; ext i j : 1; fin_cases i <;> fin_cases j <;> simp
  rw [hredN] at hz
  set a := (Mw w).trace
  set y0 := lift5 (2 * z 0)
  set y1 := lift5 (2 * z 1)
  set P : Matrix (Fin 3) (Fin 3) 𝒪 := !![1 + y0, y1, 1; 0, 1, 0; y0, y1, 1] with hP
  set P' : Matrix (Fin 3) (Fin 3) 𝒪 := !![1, 0, -1; 0, 1, 0; -y0, -y1, 1 + y0] with hP'
  have hPP' : P * P' = 1 := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> simp [hP, hP', Matrix.mul_apply,
        Fin.sum_univ_three]
  have hP'P : P' * P = 1 := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> simp [hP, hP', Matrix.mul_apply,
        Fin.sum_univ_three] <;> ring
  set M₁ := P' * Mw w * P
  set S₁ := dag P * S * P
  have hM₁ : dag M₁ * S₁ * M₁ = S₁ := conj_preserves hPP' (Mw_preserves w)
  -- `M₁ ≡ diag(-1, -1, 1)` modulo `ρ`
  set Q : Matrix (Fin 3) (Fin 3) (ZMod 5) := !![1, 0, 0; 0, 1, 0; 2 * z 0, 2 * z 1, 1] with hQ
  have hrP : red.mapMatrix P = Cm * Q := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> simp [hP, hQ, Cm, Matrix.mul_apply,
        Fin.sum_univ_three, y0, y1]
  have hrP' : red.mapMatrix P' * Cm = !![1, 0, 0; 0, 1, 0; -(2 * z 0), -(2 * z 1), 1] := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> simp [hP', Cm, Matrix.mul_apply,
        Fin.sum_univ_three, y0, y1]
  have hrM₁ : red.mapMatrix M₁ = red.mapMatrix (!![-1, 0, 0; 0, -1, 0; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) 𝒪) := by
    simp only [M₁, map_mul]
    rw [hrP, ← Matrix.mul_assoc, Matrix.mul_assoc (red.mapMatrix P'), hz, ← Matrix.mul_assoc,
      hrP']
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [extM, hQ, Matrix.mul_apply, Fin.sum_univ_three]
    all_goals linear_combination five_zmod _
  obtain ⟨E, hE⟩ := exists_lift hrM₁
  -- `S₁ ≡ J ⊕ 0` modulo `ρ`
  have hrS₁ : red.mapMatrix S₁ = !![0, -1, 0; 1, 0, 0; 0, 0, 0] := by
    simp only [S₁, map_mul, red_dag, hrP, red_S]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Cm, hQ, Matrix.mul_apply, Fin.sum_univ_three]
  have hcol : ∀ j : Fin 3, j ≠ 2 → M₁ *ᵥ Pi.single j 1 =
      (-1 : 𝒪) • Pi.single j 1 + ρ • (E *ᵥ Pi.single j 1) := fun j hj ↦ by
    rw [mulVec_single_of_eq hE]
    congr 1
    ext i
    fin_cases j <;> fin_cases i <;> simp_all
  have key := fun i j (hi : i ≠ 2) (hj : j ≠ 2) ↦
    red_herm_symm hM₁ (by norm_num) (by simp) (hcol i hi) (hcol j hj)
  have k00 := key 0 0 (by decide) (by decide)
  have k01 := key 0 1 (by decide) (by decide)
  have k11 := key 1 1 (by decide) (by decide)
  simp only [red_herm, hrS₁] at k00 k01 k11
  simp only [dotProduct, Fin.isValue, Pi.single_apply, MonoidWithZeroHom.map_ite_one_zero, mulVec,
      of_apply, cons_val', cons_val_fin_one, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val,
      ite_mul, one_mul, zero_mul, neg_mul, zero_add, add_zero, mul_neg, neg_inj] at k00 k01 k11
  have h10 : red (E 1 0) = 0 := red_eq_zero_of_two_mul (by linear_combination -k00)
  have h01 : red (E 0 1) = 0 := red_eq_zero_of_two_mul (by linear_combination k11)
  obtain ⟨f,
      hf⟩ := dvd_of_red_eq_zero (x := E 0 0 - E 1 1) (by rw [map_sub]; linear_combination -k01)
  obtain ⟨g, hg⟩ := dvd_of_red_eq_zero h01
  obtain ⟨k, hk⟩ := dvd_of_red_eq_zero h10
  -- `hI - M₁ = Dρ A Dρ` with `h = -1 + ρ E₀₀`
  set h := -1 + ρ * E 0 0
  set A : Matrix (Fin 3) (Fin 3) 𝒪 :=
    !![0, -g, -E 0 2; -k, f, -E 1 2; -E 2 0, -E 2 1, h - 1 - ρ * E 2 2] with hA
  set Dρ : Matrix (Fin 3) (Fin 3) 𝒪 := !![ρ, 0, 0; 0, ρ, 0; 0, 0, 1] with hDρ
  have hfac : h • 1 - M₁ = Dρ * A * Dρ := by
    rw [hE]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Matrix.sub_apply,
        Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Matrix.add_apply, of_apply,
        cons_val', cons_val_zero, cons_val_fin_one, sub_self, hDρ, hA, cons_mul,
        Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, smul_cons, mul_zero, mul_neg,
        smul_empty, tail_cons, zero_smul, empty_vecMul, add_zero, Matrix.symm_of, zero_add,
        one_smul, empty_mul, coe_rowEquiv, row_of, Matrix.mul_apply, Fin.sum_univ_three, zero_mul,
        cons_val_one, cons_val, h, Fin.mk_one, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne,
        zero_sub, neg_mul, neg_inj, Fin.reduceFinMk, Fin.reduceEq, one_ne_zero,
        add_sub_add_left_eq_sub]
    all_goals first
      | ring1
      | linear_combination ρ * hf
      | linear_combination -ρ * hf
      | linear_combination ρ * hg
      | linear_combination -ρ * hg
      | linear_combination ρ * hk
  obtain ⟨hC, hB⟩ := charpoly_conj hPP' hP'P w h
  have hC4 : ρ ^ 4 ∣ (h • 1 - M₁).det :=
    ⟨A.det, by rw [hfac, det_mul, det_mul, hDρ, det_fin_three]; simp; ring⟩
  have hB2 : ρ ^ 2 ∣ (adjugate (h • 1 - M₁)).trace := by
    refine ⟨A 1 1 * A 2 2 - A 1 2 * A 2 1 + A 0 0 * A 2 2 - A 0 2 * A 2 0 +
      ρ ^ 2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0), ?_⟩
    rw [hfac, hDρ, trace_fin_three]
    simp only [adjugate_fin_three]
    simp [Matrix.mul_apply, Fin.sum_univ_three, vecMul, dotProduct]
    ring
  obtain ⟨C', hC'⟩ := hC4
  obtain ⟨B', hB'⟩ := hB2
  rw [hC] at hC'
  rw [hB] at hB'
  refine ⟨(3 * h - a) ^ 2 * B' ^ 2 - 4 * ρ ^ 2 * B' ^ 3 - 4 * (3 * h - a) ^ 3 * C' +
    18 * (3 * h - a) * ρ ^ 2 * B' * C' - 27 * ρ ^ 4 * C' ^ 2, ?_⟩
  rw [Dq_translate a h, hC', hB']
  ring

/-! ### The case `b = s` -/

/-- The basis change `e₁, e₂, r` with `r = e₁ + e₃`. -/
noncomputable def Co : Matrix (Fin 3) (Fin 3) 𝒪 := !![1, 0, 1; 0, 1, 0; 0, 0, 1]

/-- The inverse of `Co`. -/
noncomputable def Co' : Matrix (Fin 3) (Fin 3) 𝒪 := !![1, 0, -1; 0, 1, 0; 0, 0, 1]

theorem Co_mul : Co * Co' = 1 := by
  ext i j : 1; fin_cases i <;> fin_cases j <;> simp [Co, Co', Matrix.mul_apply, Fin.sum_univ_three]

theorem Co'_mul : Co' * Co = 1 := by
  ext i j : 1; fin_cases i <;> fin_cases j <;> simp [Co, Co', Matrix.mul_apply, Fin.sum_univ_three]

theorem red_Co : red.mapMatrix Co = Cm := by
  ext i j : 1; fin_cases i <;> fin_cases j <;> simp [Co, Cm]

theorem red_Co' : red.mapMatrix Co' * Cm = 1 := by
  ext i j : 1; fin_cases i <;> fin_cases j <;> simp [Co', Cm, Matrix.mul_apply, Fin.sum_univ_three]

/-- Squier's form in the basis `e₁, e₂, r`. -/
theorem S_Co : dag Co * S * Co = !![ρ, -1, ρ; q, ρ, -ρ; ρ, -ρ, 2 * ρ] := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [dag, Co, S, Matrix.mul_apply, Fin.sum_univ_three,
      ρ] <;> ring

theorem red_S_Co : red.mapMatrix (dag Co * S * Co) = !![0, -1, 0; 1, 0, 0; 0, 0, 0] := by
  rw [S_Co]; ext i j : 1; fin_cases i <;> fin_cases j <;> simp [ρ]

/-- If `b = s`, then `ā - a ≢ 3ρ` modulo `ρ²`. -/
theorem false_of_b_s {w : List (Fin 3 × Bool)} (hb : (Nw w).trace = s) {κ : 𝒪}
    (hκ : conj (Mw w).trace - (Mw w).trace = ρ * κ) (hκ3 : red κ = 3) : False := by
  obtain ⟨w', htr, n, hn, hN⟩ := normal_form_s hb
  obtain ⟨z, hz⟩ := adapted_word w'
  rw [hN] at hz
  set M₁ := Co' * Mw w' * Co
  have hrM₁ : red.mapMatrix M₁ = red.mapMatrix (!![1, lift5 n, 0; 0, 1, 0;
      lift5 (z 0), lift5 (z 1), 1] : Matrix (Fin 3) (Fin 3) 𝒪) := by
    simp only [M₁, map_mul, red_Co]
    rw [Matrix.mul_assoc, hz, ← Matrix.mul_assoc, red_Co', Matrix.one_mul]
    ext i j : 1; fin_cases i <;> fin_cases j <;> simp [extM, T5]
  obtain ⟨K, hK⟩ := exists_lift hrM₁
  have hM₁ := conj_preserves Co_mul (Mw_preserves w')
  -- first order terms of `⟨M e₁, M r⟩ = ⟨e₁, r⟩`
  have hx : M₁ *ᵥ Pi.single 0 1 = ![1, 0, lift5 (z 0)] + ρ • (K *ᵥ Pi.single 0 1) := by
    rw [mulVec_single_of_eq hK]; congr 1; ext i; fin_cases i <;> simp
  have hy : M₁ *ᵥ Pi.single 2 1 = Pi.single 2 1 + ρ • (K *ᵥ Pi.single 2 1) := by
    rw [mulVec_single_of_eq hK]; congr 1; ext i; fin_cases i <;> simp
  have hc : herm (dag Co * S * Co) ![1, 0, lift5 (z 0)] (Pi.single 2 1) =
      herm (dag Co * S * Co) (Pi.single 0 1) (Pi.single 2 1) + ρ * (2 * lift5 (z 0)) := by
    rw [S_Co]; simp [herm, dotProduct, mulVec, Fin.sum_univ_three, Pi.single_apply]; ring
  have key := red_herm_cross hM₁ hx hy hc
  simp only [red_herm, red_S_Co] at key
  simp only [Fin.isValue, map_mul, red_lift5, dotProduct, Nat.succ_eq_add_one, Nat.reduceAdd,
      mulVec, of_apply, cons_val', cons_val_fin_one, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three, cons_val_zero,
      cons_val_one, cons_val, map_one, zero_mul, neg_mul, one_mul, zero_add, add_zero, mul_neg,
      map_zero, MonoidWithZeroHom.map_ite_one_zero, sub_zero] at key
  -- `p(1) = ā - a` expanded along the middle row
  set A' : Matrix (Fin 3) (Fin 3) 𝒪 :=
    !![-(ρ * K 0 0), -lift5 n - ρ * K 0 1, -(ρ * K 0 2); -K 1 0, -K 1 1, -K 1 2;
      -lift5 (z 0) - ρ * K 2 0, -lift5 (z 1) - ρ * K 2 1, -(ρ * K 2 2)] with hA'
  have hdet : ((1 : 𝒪) • 1 - M₁).det = ρ * A'.det := by
    rw [hK, hA']; simp [det_fin_three]; ring
  have hκ' : κ = A'.det := by
    apply eq_of_ρ_mul
    rw [← hκ, ← hdet, (charpoly_conj Co_mul Co'_mul w' 1).1, htr]; ring
  have hred := congrArg red hκ'
  rw [hκ3, RingHom.map_det] at hred
  simp only [hA', Fin.isValue, RingHom.mapMatrix_apply, det_fin_three, map_apply, of_apply,
      cons_val', cons_val_zero, cons_val_fin_one, map_neg, map_mul, red_ρ, zero_mul, neg_zero,
      cons_val_one, mul_neg, cons_val, mul_zero, map_sub, red_lift5, sub_zero, sub_self, neg_mul,
      neg_neg, zero_add, add_zero] at hred
  have hk : red (K 1 2) = 2 * z 0 := by rw [map_ofNat] at key; linear_combination -key
  rw [hk] at hred
  have : ∀ n c : ZMod 5, n = 2 ∨ n = 3 → 3 ≠ -(n * (2 * c) * c) := by decide
  exact this n (z 0) hn hred

end Cyclo

end LittleGrasshopper.FourBraid
