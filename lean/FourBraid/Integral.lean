/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Cyclo

/-!
# The Burau matrices over `ℤ[q]`

At `t = -q`, the Burau matrices of a four-braid word have entries in `𝒪 = ℤ[q]`. We
normalize them to determinant `1` (`Mw` and `Nw`), show that they preserve Squier's integral
forms `S = ρ H` and `S₂`, and that modulo `ρ` the action of `Mw` on the quotient by the radical
`r = e₁ + e₃` of `S` is the action of `Nw`. Finally, we fix the two complex embeddings `σ₀` and
`σ₁` of `𝒪` up to conjugation, at which Squier's form has signature `(2, 1)` and `(3, 0)`.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

namespace Cyclo

open Matrix

/-! ### Elements of `𝒪` -/

/-- `s = q + q⁻¹`. -/
noncomputable def s : 𝒪 := q + q ^ 4

/-- `ρ = 1 - q`. -/
noncomputable def ρ : 𝒪 := 1 - q

/-- The Burau parameter `t = -q`. -/
noncomputable def t : 𝒪 := -q

/-- Its inverse `t⁻¹ = -q⁴`. -/
noncomputable def tinv : 𝒪 := -q ^ 4

theorem q_pow_sub_five (n : ℕ) (h : 5 ≤ n) : q ^ n = q ^ (n - 5) := by
  conv_lhs => rw [← Nat.sub_add_cancel h, pow_add, q_pow_five, mul_one]

theorem q_pow_four' : q ^ 4 = -1 - q - q ^ 2 - q ^ 3 := by linear_combination hq

/-- Prove a polynomial identity in `q` (and other atoms) modulo `1 + q + q² + q³ + q⁴`, by
normalizing, reducing exponents modulo `5`, eliminating `q⁴` and normalizing again. -/
macro "cyc" : tactic => `(tactic| (ring_nf <;>
  (try simp only [q_pow_sub_five, Nat.reduceSub, Nat.reduceLeDiff, q_pow_four']) <;> ring_nf))

/-- Evaluate the entries of explicit matrices over `𝒪`. -/
macro "entries" : tactic => `(tactic| simp only [Matrix.mul_apply, Matrix.transpose_apply,
  Matrix.map_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
  Matrix.cons_val, Matrix.cons_val_fin_one, Fin.sum_univ_three, Fin.sum_univ_two, Fin.isValue,
  Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, map_add, map_mul, map_pow, map_sub, map_one,
  map_neg, map_zero, conj_q, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul,
  Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq, not_false_eq_true])

theorem t_mul_tinv : t * tinv = 1 := by
  rw [t, tinv]; linear_combination q_pow_five

theorem s_sq : s ^ 2 = 1 - s := by
  rw [s]; linear_combination (q ^ 4 - q ^ 3 + 2 * q - 1) * hq

/-- `q` as a unit. -/
noncomputable def qU : 𝒪ˣ := ⟨q, q ^ 4, by linear_combination q_pow_five,
  by linear_combination q_pow_five⟩

@[simp] theorem qU_val : (qU : 𝒪) = q := rfl

theorem qU_pow_five : qU ^ 5 = 1 := Units.ext (by simp [q_pow_five])

theorem qU_zpow_emod (k : ℤ) : qU ^ k = qU ^ (k % 5) := by
  have h : qU ^ (5 : ℤ) = 1 := by rw [zpow_ofNat, qU_pow_five]
  conv_lhs => rw [show k = k % 5 + 5 * (k / 5) by omega, _root_.zpow_add, _root_.zpow_mul, h,
    _root_.one_zpow, mul_one]

@[simp] theorem conj_s : conj s = s := by
  simp only [s, map_add, map_pow, conj_q]
  linear_combination (q ^ 12 - q ^ 11 + q ^ 7 - q ^ 6 + q ^ 2 - q) * hq

theorem conj_ρ : conj ρ = -q ^ 4 * ρ := by
  simp only [ρ, map_sub, map_one, conj_q]
  linear_combination -q_pow_five

theorem conj_qU_zpow (k : ℤ) : conj ((qU ^ k : 𝒪ˣ) : 𝒪) * ((qU ^ k : 𝒪ˣ) : 𝒪) = 1 := by
  have h : conj (qU : 𝒪) * qU = 1 := by
    simp only [qU_val, conj_q]; linear_combination q_pow_five
  have hu : (Units.map conj.toMonoidHom qU) * qU = 1 := Units.ext (by simpa using h)
  have := congrArg (fun u : 𝒪ˣ ↦ ((u ^ k : 𝒪ˣ) : 𝒪)) hu
  simp only [mul_zpow, Units.val_mul, _root_.one_zpow, Units.val_one] at this
  rw [← this, ← map_zpow]
  rfl

@[simp] theorem red_s : red s = 2 := by simp [s]; rfl

@[simp] theorem red_ρ : red ρ = 0 := by simp [ρ]

@[simp] theorem red_t : red t = -1 := by simp [t]

@[simp] theorem red_tinv : red tinv = -1 := by simp [tinv]

@[simp] theorem red_qU_zpow (k : ℤ) : red ((qU ^ k : 𝒪ˣ) : 𝒪) = 1 := by
  have : Units.map red.toMonoidHom qU = 1 := Units.ext (by simp)
  have h := congrArg (fun u : (ZMod 5)ˣ ↦ ((u ^ k : (ZMod 5)ˣ) : ZMod 5)) this
  simp only [_root_.one_zpow, Units.val_one] at h
  rw [← h, ← map_zpow]
  rfl

/-! ### Matrices -/

/-- Conjugate transpose over `𝒪`. -/
noncomputable def dag {m n : Type*} (X : Matrix m n 𝒪) : Matrix n m 𝒪 := (X.map conj)ᵀ

theorem dag_mul {m n p : Type*} [Fintype n] (X : Matrix m n 𝒪) (Y : Matrix n p 𝒪) :
    dag (X * Y) = dag Y * dag X := by
  ext i j
  simp [dag, Matrix.mul_apply, map_sum, mul_comm]

theorem dag_one {n : Type*} [DecidableEq n] : dag (1 : Matrix n n 𝒪) = 1 := by
  ext i j : 1
  by_cases h : i = j
  · subst h; simp [dag]
  · simp [dag, h, Ne.symm h]

theorem dag_smul {m n : Type*} (c : 𝒪) (X : Matrix m n 𝒪) : dag (c • X) = conj c • dag X := by
  ext i j; simp [dag]

/-- A generator or the inverse of a generator, over `𝒪`. -/
noncomputable def gen {n : ℕ} (X : Matrix (Fin n) (Fin n) 𝒪) (b : Bool) :
    Matrix (Fin n) (Fin n) 𝒪 :=
  if b then X else tinv • (X - (1 - t) • 1)

/-- The matrix of a braid word over `𝒪`. -/
noncomputable def word {n : ℕ} (X : Fin 3 → Matrix (Fin n) (Fin n) 𝒪)
    (w : List (Fin 3 × Bool)) : Matrix (Fin n) (Fin n) 𝒪 :=
  (w.map fun g ↦ gen (X g.1) g.2).prod

theorem word_append {n : ℕ} (X : Fin 3 → Matrix (Fin n) (Fin n) 𝒪)
    (w₁ w₂ : List (Fin 3 × Bool)) : word X (w₁ ++ w₂) = word X w₁ * word X w₂ := by
  simp [word, List.map_append, List.prod_append]

@[simp] theorem word_nil {n : ℕ} (X : Fin 3 → Matrix (Fin n) (Fin n) 𝒪) : word X [] = 1 := rfl

theorem word_cons {n : ℕ} (X : Fin 3 → Matrix (Fin n) (Fin n) 𝒪) (g : Fin 3 × Bool)
    (w : List (Fin 3 × Bool)) : word X (g :: w) = gen (X g.1) g.2 * word X w := rfl

/-- Over a field, the matrix of a braid word maps to `wordMatrix`. -/
theorem map_word {F : Type*} [Field F] (f : 𝒪 →+* F) {n : ℕ}
    (X : Fin 3 → Matrix (Fin n) (Fin n) 𝒪) (w : List (Fin 3 × Bool)) :
    f.mapMatrix (word X w) = wordMatrix (fun i ↦ f.mapMatrix (X i)) (f t) w := by
  have hinv : f tinv = (f t)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, mul_comm, t_mul_tinv, map_one]
  induction w with
  | nil => simp [word, wordMatrix]
  | cons g w ih =>
    rw [word_cons, map_mul, ih]
    simp only [wordMatrix, List.map_cons, List.prod_cons]
    congr 1
    cases g.2
    · ext i j
      simp [gen, heckeGen, hinv, Matrix.one_apply, apply_ite f]
    · rfl

theorem map_burauA {B : Type*} [CommRing B] (f : 𝒪 →+* B) (i : Fin 3) :
    f.mapMatrix (burauA t i) = burauA (f t) i := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [burauA]

theorem map_burauB {B : Type*} [CommRing B] (f : 𝒪 →+* B) (i : Fin 3) :
    f.mapMatrix (burauB t i) = burauB (f t) i := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;> simp [burauB]

/-- The writhe of a four-braid word. -/
def wr (w : List (Fin 3 × Bool)) : ℤ := writhe ⟨3, w⟩

theorem wr_append (w₁ w₂ : List (Fin 3 × Bool)) : wr (w₁ ++ w₂) = wr w₁ + wr w₂ :=
  writhe_append w₁ w₂

/-- The normalized three-dimensional Burau matrix `M = q^{-2w} A`, of determinant `1`. -/
noncomputable def Mw (w : List (Fin 3 × Bool)) : Matrix (Fin 3) (Fin 3) 𝒪 :=
  ((qU ^ (-2 * wr w) : 𝒪ˣ) : 𝒪) • word (burauA t) w

/-- The normalized fold `N = q^{2w} B`, of determinant `1`. -/
noncomputable def Nw (w : List (Fin 3 × Bool)) : Matrix (Fin 2) (Fin 2) 𝒪 :=
  ((qU ^ (2 * wr w) : 𝒪ˣ) : 𝒪) • word (burauB t) w

theorem Mw_append (w₁ w₂ : List (Fin 3 × Bool)) : Mw (w₁ ++ w₂) = Mw w₁ * Mw w₂ := by
  simp only [Mw, wr_append, word_append, mul_add, _root_.zpow_add, Units.val_mul,
    smul_mul_smul_comm]

theorem Nw_append (w₁ w₂ : List (Fin 3 × Bool)) : Nw (w₁ ++ w₂) = Nw w₁ * Nw w₂ := by
  simp only [Nw, wr_append, word_append, mul_add, _root_.zpow_add, Units.val_mul,
    smul_mul_smul_comm]

@[simp] theorem Mw_nil : Mw [] = 1 := by simp [Mw, wr, writhe_nil]

@[simp] theorem Nw_nil : Nw [] = 1 := by simp [Nw, wr, writhe_nil]

theorem ρ_ne_zero : ρ ≠ 0 := by
  intro h
  have h1 : q = 1 := by rw [ρ] at h; linear_combination -h
  have := hq
  rw [h1] at this
  norm_num at this

theorem conj_t : conj t = tinv := by simp [t, tinv]

theorem red_eq_zero_of_dvd {x : 𝒪} (h : ρ ∣ x) : red x = 0 := by
  obtain ⟨y, rfl⟩ := h; simp

/-- `5 = ρ⁴ ν` for the unit `ν = (1 + q)(1 + q + q²)(1 + q + q² + q³)`. -/
theorem five_eq : (5 : 𝒪) = ρ ^ 4 * ((1 + q) * (1 + q + q ^ 2) * (1 + q + q ^ 2 + q ^ 3)) := by
  rw [ρ]; cyc

theorem dvd_of_red_eq_zero {x : 𝒪} (h : red x = 0) : ρ ∣ x := by
  obtain ⟨c, rfl⟩ := exists_coord x
  have h5 : ((c 0 + c 1 + c 2 + c 3 : ℤ) : ZMod 5) = 0 := by
    simpa using h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h5
  refine ⟨ρ ^ 3 * ((1 + q) * (1 + q + q ^ 2) * (1 + q + q ^ 2 + q ^ 3)) * k
    - c 1 - c 2 * (1 + q) - c 3 * (1 + q + q ^ 2), ?_⟩
  have hk' : ((c 0 : 𝒪) + c 1 + c 2 + c 3) = 5 * k := by exact_mod_cast hk
  rw [five_eq] at hk'
  rw [ρ] at hk' ⊢
  linear_combination hk'

theorem dvd_iff_red_eq_zero {x : 𝒪} : ρ ∣ x ↔ red x = 0 :=
  ⟨red_eq_zero_of_dvd, dvd_of_red_eq_zero⟩

/-- Cancel a factor `ρ`. -/
theorem eq_of_ρ_mul {x y : 𝒪} (h : ρ * x = ρ * y) : x = y := mul_left_cancel₀ ρ_ne_zero h

theorem not_dvd_of_red_ne_zero {x : 𝒪} (k : ℕ) (hx : red x ≠ 0) : ¬ ρ ^ (k + 1) ∣ ρ ^ k * x := by
  rintro ⟨y, hy⟩
  apply hx
  rw [pow_succ, mul_assoc] at hy
  rw [mul_left_cancel₀ (pow_ne_zero k ρ_ne_zero) hy]
  simp

theorem s_mul_phi : s * (1 + s) = 1 := by rw [s]; cyc

theorem ρ_mul_conj : ρ * conj ρ = 2 - s := by simp only [ρ, s, map_sub, map_one, conj_q]; cyc

/-- An integral lift of a residue modulo `5`. -/
noncomputable def lift5 (z : ZMod 5) : 𝒪 := (z.val : 𝒪)

@[simp] theorem red_lift5 (z : ZMod 5) : red (lift5 z) = z := by simp [lift5]

@[simp] theorem conj_lift5 (z : ZMod 5) : conj (lift5 z) = lift5 z := by
  simp only [lift5, map_natCast]

/-- Real elements of `𝒪` lie in `ℤ[s]`. -/
theorem exists_real_coord {x : 𝒪} (hx : conj x = x) : ∃ j k : ℤ, x = j + k * s := by
  obtain ⟨c, rfl⟩ := exists_coord x
  simp only [map_add, map_mul, map_pow, map_intCast, conj_q] at hx
  have key : ((![-c 1, -2 * c 1, c 3 - c 1 - c 2, c 2 - c 1 - c 3] 0 : ℤ) : 𝒪) +
      ((![-c 1, -2 * c 1, c 3 - c 1 - c 2, c 2 - c 1 - c 3] 1 : ℤ) : 𝒪) * q +
      ((![-c 1, -2 * c 1, c 3 - c 1 - c 2, c 2 - c 1 - c 3] 2 : ℤ) : 𝒪) * q ^ 2 +
      ((![-c 1, -2 * c 1, c 3 - c 1 - c 2, c 2 - c 1 - c 3] 3 : ℤ) : 𝒪) * q ^ 3 = 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    linear_combination (norm := skip) hx
    cyc
  have h0 := coord_eq_zero q_isPrimitiveRoot minpoly_q _ key
  have h1 := congrFun h0 0
  have h2 := congrFun h0 2
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Int.reduceNeg, neg_mul,
      cons_val_zero, Pi.zero_apply, neg_eq_zero, cons_val] at h1 h2
  refine ⟨c 0 - c 2, -c 2, ?_⟩
  have h3 : c 3 = c 2 := by omega
  rw [h1, h3, s]
  push_cast
  cyc

/-! ### Forms and generators -/

/-- Squier's form, scaled by `ρ`. -/
noncomputable def S : Matrix (Fin 3) (Fin 3) 𝒪 := !![ρ, -1, 0; q, ρ, -1; 0, q, ρ]

/-- Its leading `2 × 2` block. -/
noncomputable def S₂ : Matrix (Fin 2) (Fin 2) 𝒪 := !![ρ, -1; q, ρ]

theorem burauA_preserves (i : Fin 3) : dag (burauA t i) * S * burauA t i = S := by
  fin_cases i <;> ext j k : 1 <;> fin_cases j <;> fin_cases k <;>
    simp only [dag, burauA, S, t, ρ] <;> entries <;> cyc

theorem burauB_preserves (i : Fin 3) : dag (burauB t i) * S₂ * burauB t i = S₂ := by
  fin_cases i <;> ext j k : 1 <;> fin_cases j <;> fin_cases k <;>
    simp only [dag, burauB, S₂, t, ρ] <;> entries <;> cyc

theorem burauA_mul_gen (i : Fin 3) : burauA t i * gen (burauA t i) false = 1 := by
  fin_cases i <;> ext j k : 1 <;> fin_cases j <;> fin_cases k <;>
    simp only [gen, burauA, t, tinv, Bool.false_eq_true, ↓reduceIte] <;> entries <;> cyc

theorem gen_mul_burauA (i : Fin 3) : gen (burauA t i) false * burauA t i = 1 := by
  fin_cases i <;> ext j k : 1 <;> fin_cases j <;> fin_cases k <;>
    simp only [gen, burauA, t, tinv, Bool.false_eq_true, ↓reduceIte] <;> entries <;> cyc

theorem burauB_mul_gen (i : Fin 3) : burauB t i * gen (burauB t i) false = 1 := by
  fin_cases i <;> ext j k : 1 <;> fin_cases j <;> fin_cases k <;>
    simp only [gen, burauB, t, tinv, Bool.false_eq_true, ↓reduceIte] <;> entries <;> cyc

theorem gen_mul_burauB (i : Fin 3) : gen (burauB t i) false * burauB t i = 1 := by
  fin_cases i <;> ext j k : 1 <;> fin_cases j <;> fin_cases k <;>
    simp only [gen, burauB, t, tinv, Bool.false_eq_true, ↓reduceIte] <;> entries <;> cyc

theorem det_burauA' (i : Fin 3) : (burauA t i).det = q := by
  fin_cases i <;> simp [burauA, det_fin_three, t]

theorem det_burauB' (i : Fin 3) : (burauB t i).det = q := by
  fin_cases i <;> simp [burauB, det_fin_two, t]

/-! ### Inverse words, determinants and preserved forms -/

/-- The inverse of a braid word. -/
def winv (w : List (Fin 3 × Bool)) : List (Fin 3 × Bool) := (w.map fun g ↦ (g.1, !g.2)).reverse

theorem winv_cons (g : Fin 3 × Bool) (w : List (Fin 3 × Bool)) :
    winv (g :: w) = winv w ++ [(g.1, !g.2)] := by simp [winv]

theorem winv_winv (w : List (Fin 3 × Bool)) : winv (winv w) = w := by
  simp [winv, List.map_reverse, List.map_map, Function.comp_def]

theorem wr_cons (g : Fin 3 × Bool) (w : List (Fin 3 × Bool)) :
    wr (g :: w) = (if g.2 then 1 else -1) + wr w := writhe_cons g w

theorem wr_winv (w : List (Fin 3 × Bool)) : wr (winv w) = -wr w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [winv_cons, wr_append, ih, wr_cons, wr_cons, wr_nil']
    cases g.2 <;> simp
where wr_nil' : wr [] = 0 := rfl

variable {n : ℕ} {X : Fin 3 → Matrix (Fin n) (Fin n) 𝒪}

/-- The generators are invertible, with inverses given by `gen _ false`. -/
def InvGens (X : Fin 3 → Matrix (Fin n) (Fin n) 𝒪) : Prop :=
  ∀ i, X i * gen (X i) false = 1 ∧ gen (X i) false * X i = 1

theorem gen_mul_gen_not (hX : InvGens X) (i : Fin 3) (b : Bool) :
    gen (X i) b * gen (X i) (!b) = 1 := by
  cases b
  · exact (hX i).2
  · exact (hX i).1

theorem word_mul_winv (hX : InvGens X) (w : List (Fin 3 × Bool)) :
    word X w * word X (winv w) = 1 := by
  induction w with
  | nil => simp [winv]
  | cons g w ih =>
    rw [word_cons, winv_cons, word_append, word_cons, word_nil, mul_one]
    calc gen (X g.1) g.2 * word X w * (word X (winv w) * gen (X g.1) (!g.2))
        = gen (X g.1) g.2 * (word X w * word X (winv w)) * gen (X g.1) (!g.2) := by
          simp only [mul_assoc]
      _ = 1 := by rw [ih, mul_one, gen_mul_gen_not hX]

theorem word_winv_mul (hX : InvGens X) (w : List (Fin 3 × Bool)) :
    word X (winv w) * word X w = 1 := by
  simpa [winv_winv] using word_mul_winv hX (winv w)

theorem det_gen (hX : InvGens X) (hdet : ∀ i, (X i).det = q) (i : Fin 3) (b : Bool) :
    (gen (X i) b).det = ((qU ^ (if b then (1 : ℤ) else -1) : 𝒪ˣ) : 𝒪) := by
  cases b
  · have h := congrArg det (hX i).1
    rw [det_mul, det_one, hdet] at h
    have e : ((qU ^ (if false = true then (1 : ℤ) else -1) : 𝒪ˣ) : 𝒪) = ((qU⁻¹ : 𝒪ˣ) : 𝒪) := by
      simp
    rw [e]
    calc (gen (X i) false).det = ((qU⁻¹ : 𝒪ˣ) : 𝒪) * (q * (gen (X i) false).det) := by
          rw [← mul_assoc, ← qU_val, Units.inv_mul, one_mul]
      _ = ((qU⁻¹ : 𝒪ˣ) : 𝒪) := by rw [h, mul_one]
  · simp [gen, hdet]

theorem det_word (hX : InvGens X) (hdet : ∀ i, (X i).det = q) (w : List (Fin 3 × Bool)) :
    (word X w).det = ((qU ^ wr w : 𝒪ˣ) : 𝒪) := by
  induction w with
  | nil => simp [wr, writhe_nil]
  | cons g w ih =>
    rw [word_cons, det_mul, ih, det_gen hX hdet, wr_cons, _root_.zpow_add, Units.val_mul]

theorem gen_preserves {H : Matrix (Fin n) (Fin n) 𝒪} (hX : InvGens X)
    (hH : ∀ i, dag (X i) * H * X i = H) (i : Fin 3) (b : Bool) :
    dag (gen (X i) b) * H * gen (X i) b = H := by
  cases b
  · have h1 := (hX i).1
    calc dag (gen (X i) false) * H * gen (X i) false
        = dag (gen (X i) false) * (dag (X i) * H * X i) * gen (X i) false := by rw [hH]
      _ = dag (X i * gen (X i) false) * H * (X i * gen (X i) false) := by
          simp only [dag_mul, mul_assoc]
      _ = H := by rw [h1, dag_one, one_mul, mul_one]
  · exact hH i

theorem word_preserves {H : Matrix (Fin n) (Fin n) 𝒪} (hX : InvGens X)
    (hH : ∀ i, dag (X i) * H * X i = H) (w : List (Fin 3 × Bool)) :
    dag (word X w) * H * word X w = H := by
  induction w with
  | nil => simp [dag_one]
  | cons g w ih =>
    rw [word_cons, dag_mul]
    calc dag (word X w) * dag (gen (X g.1) g.2) * H * (gen (X g.1) g.2 * word X w)
        = dag (word X w) * (dag (gen (X g.1) g.2) * H * gen (X g.1) g.2) * word X w := by
          simp only [mul_assoc]
      _ = H := by rw [gen_preserves hX hH, ih]

theorem invGens_A : InvGens (burauA t) := fun i ↦ ⟨burauA_mul_gen i, gen_mul_burauA i⟩

theorem invGens_B : InvGens (burauB t) := fun i ↦ ⟨burauB_mul_gen i, gen_mul_burauB i⟩

theorem qU_zpow_eq_one {k : ℤ} (hk : k % 5 = 0) : qU ^ k = 1 := by
  rw [qU_zpow_emod, hk, zpow_zero]

theorem det_Mw (w : List (Fin 3 × Bool)) : (Mw w).det = 1 := by
  rw [Mw, det_smul, det_word invGens_A det_burauA', Fintype.card_fin, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add,
    qU_zpow_eq_one (by omega), Units.val_one]

theorem det_Nw (w : List (Fin 3 × Bool)) : (Nw w).det = 1 := by
  rw [Nw, det_smul, det_word invGens_B det_burauB', Fintype.card_fin, ← Units.val_pow_eq_pow_val,
    ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_add,
    qU_zpow_eq_one (by omega), Units.val_one]

theorem Mw_preserves (w : List (Fin 3 × Bool)) : dag (Mw w) * S * Mw w = S := by
  simp only [Mw, dag_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    word_preserves invGens_A burauA_preserves]
  rw [mul_comm, conj_qU_zpow, one_smul]

theorem Nw_preserves (w : List (Fin 3 × Bool)) : dag (Nw w) * S₂ * Nw w = S₂ := by
  simp only [Nw, dag_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    word_preserves invGens_B burauB_preserves]
  rw [mul_comm, conj_qU_zpow, one_smul]

theorem Mw_mul_winv (w : List (Fin 3 × Bool)) : Mw w * Mw (winv w) = 1 := by
  rw [← Mw_append, Mw, wr_append, wr_winv, word_append, word_mul_winv invGens_A]; simp

theorem Nw_mul_winv (w : List (Fin 3 × Bool)) : Nw w * Nw (winv w) = 1 := by
  rw [← Nw_append, Nw, wr_append, wr_winv, word_append, word_mul_winv invGens_B]; simp

/-- Conjugating a word by `γ` preserves both traces and the writhe. -/
theorem trace_Mw_conj (γ w : List (Fin 3 × Bool)) :
    (Mw (winv γ ++ w ++ γ)).trace = (Mw w).trace := by
  rw [Mw_append, Mw_append, trace_mul_cycle, Mw_mul_winv, one_mul]

theorem trace_Nw_conj (γ w : List (Fin 3 × Bool)) :
    (Nw (winv γ ++ w ++ γ)).trace = (Nw w).trace := by
  rw [Nw_append, Nw_append, trace_mul_cycle, Nw_mul_winv, one_mul]

theorem wr_conj (γ w : List (Fin 3 × Bool)) : wr (winv γ ++ w ++ γ) = wr w := by
  rw [wr_append, wr_append, wr_winv]; ring

theorem Nw_conj (γ w : List (Fin 3 × Bool)) :
    Nw (winv γ ++ w ++ γ) = Nw (winv γ) * Nw w * Nw γ := by
  rw [Nw_append, Nw_append]

/-! ### Reduction modulo `ρ` -/

/-- The basis change `e₁, e₂, r` with `r = e₁ + e₃`, modulo `ρ`. -/
def Cm : Matrix (Fin 3) (Fin 3) (ZMod 5) := !![1, 0, 1; 0, 1, 0; 0, 0, 1]

/-- A block lower triangular matrix with upper block `Y`, last row `(z, 1)`. -/
def extM (Y : Matrix (Fin 2) (Fin 2) (ZMod 5)) (z : Fin 2 → ZMod 5) :
    Matrix (Fin 3) (Fin 3) (ZMod 5) :=
  !![Y 0 0, Y 0 1, 0; Y 1 0, Y 1 1, 0; z 0, z 1, 1]

theorem extM_mul (Y₁ Y₂ : Matrix (Fin 2) (Fin 2) (ZMod 5)) (z₁ z₂ : Fin 2 → ZMod 5) :
    extM Y₁ z₁ * extM Y₂ z₂ = extM (Y₁ * Y₂) (z₁ ᵥ* Y₂ + z₂) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [extM, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, vecMul, dotProduct]

/-- `X` fixes `r` and acts on the quotient by `r` as `Y`. -/
def Adapted (X : Matrix (Fin 3) (Fin 3) (ZMod 5)) (Y : Matrix (Fin 2) (Fin 2) (ZMod 5)) : Prop :=
  ∃ z, X * Cm = Cm * extM Y z

theorem Adapted.mul {X₁ X₂ : Matrix (Fin 3) (Fin 3) (ZMod 5)} {Y₁ Y₂ : Matrix (Fin 2) (Fin 2) (ZMod
    5)}
    (h₁ : Adapted X₁ Y₁) (h₂ : Adapted X₂ Y₂) : Adapted (X₁ * X₂) (Y₁ * Y₂) := by
  obtain ⟨z₁, h₁⟩ := h₁
  obtain ⟨z₂, h₂⟩ := h₂
  exact ⟨z₁ ᵥ* Y₂ + z₂, by rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc, extM_mul]⟩

theorem adapted_one : Adapted 1 1 := ⟨0, by decide⟩

theorem red_gen {n : ℕ} (Y : Matrix (Fin n) (Fin n) 𝒪) (b : Bool) :
    red.mapMatrix (gen Y b) =
      if b then red.mapMatrix Y else (-1 : ZMod 5) • (red.mapMatrix Y - (2 : ZMod 5) • 1) := by
  cases b
  · simp only [gen, Bool.false_eq_true, ↓reduceIte]
    ext i j : 1
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
      smul_eq_mul, map_mul, map_sub, red_tinv, Matrix.one_apply]
    split_ifs <;> simp [t]; ring
  · rfl

theorem adapted_gen (i : Fin 3) (b : Bool) :
    Adapted (red.mapMatrix (gen (burauA t i) b)) (red.mapMatrix (gen (burauB t i) b)) := by
  rw [red_gen, red_gen, map_burauA, map_burauB, red_t]
  fin_cases i <;> cases b
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨![0, 1], by decide⟩
  · exact ⟨![0, 4], by decide⟩

theorem red_qU_smul {n : ℕ} (k : ℤ) (Y : Matrix (Fin n) (Fin n) 𝒪) :
    red.mapMatrix (((qU ^ k : 𝒪ˣ) : 𝒪) • Y) = red.mapMatrix Y := by
  ext i j : 1; simp

theorem adapted_word (w : List (Fin 3 × Bool)) :
    Adapted (red.mapMatrix (Mw w)) (red.mapMatrix (Nw w)) := by
  rw [Mw, Nw, red_qU_smul, red_qU_smul]
  induction w with
  | nil => simpa using adapted_one
  | cons g w ih =>
    rw [word_cons, word_cons, map_mul, map_mul]
    exact (adapted_gen g.1 g.2).mul ih

/-! ### Complex embeddings -/

section Embedding

variable {y : ℂ} (hy : IsPrimitiveRoot y 5)
include hy

theorem emb_tinv : emb hy tinv = (emb hy t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, mul_comm, t_mul_tinv, map_one]

theorem emb_t_ne_zero : emb hy t ≠ 0 := by
  intro h
  have := congrArg (emb hy) t_mul_tinv
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem conj_emb_t : starRingEnd ℂ (emb hy t) = (emb hy t)⁻¹ := by
  rw [← emb_conj, conj_t, emb_tinv]

theorem one_add_emb_t : 1 + emb hy t = emb hy ρ := by simp [t, ρ, sub_eq_add_neg]

theorem emb_ρ_ne_zero : emb hy ρ ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (emb_injective hy)]; exact ρ_ne_zero

theorem one_add_emb_t_ne_zero : 1 + emb hy t ≠ 0 := by
  rw [one_add_emb_t]; exact emb_ρ_ne_zero hy

theorem emb_real {x : 𝒪} (hx : conj x = x) : emb hy x = ((emb hy x).re : ℂ) := by
  have h : starRingEnd ℂ (emb hy x) = emb hy x := by rw [← emb_conj, hx]
  apply Complex.ext
  · simp
  · have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    simp only [Complex.ofReal_im]
    linarith

theorem norm_one_add_emb_t_sq : ‖1 + emb hy t‖ ^ 2 = 2 - (emb hy s).re := by
  have h := Complex.mul_conj' (1 + emb hy t)
  rw [one_add_emb_t, ← emb_conj, ← map_mul, ρ_mul_conj] at h
  have h' := congrArg Complex.re h
  rw [map_sub, map_ofNat] at h'
  rw [one_add_emb_t, ← Complex.ofReal_re (‖emb hy ρ‖ ^ 2), Complex.ofReal_pow, ← h']
  simp

theorem emb_s_re : (emb hy s).re = 2 * y.re := by
  have hc : starRingEnd ℂ y = y ^ 4 := by
    rw [← Complex.inv_eq_conj (hy.norm'_eq_one (by norm_num))]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', hy.pow_eq_one]
  simp only [s, map_add, map_pow, emb_q, Complex.add_re]
  rw [← hc, Complex.conj_re]
  ring

theorem map_dag {n : ℕ} (X : Matrix (Fin n) (Fin n) 𝒪) :
    (emb hy).mapMatrix (dag X) = ((emb hy).mapMatrix X)ᴴ := by
  ext i j : 1
  simp [dag, Matrix.conjTranspose_apply, emb_conj]

theorem map_S : (emb hy).mapMatrix S = emb hy ρ • squier (emb hy t) := by
  have hρ : (1 : ℂ) - y ≠ 0 := by simpa [ρ] using emb_ρ_ne_zero hy
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [S, squier, t, ρ, ← sub_eq_add_neg] <;> field_simp

theorem map_S₂ : (emb hy).mapMatrix S₂ = emb hy ρ • squier₂ (emb hy t) := by
  have hρ : (1 : ℂ) - y ≠ 0 := by simpa [ρ] using emb_ρ_ne_zero hy
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [S₂, squier₂, t, ρ, ← sub_eq_add_neg] <;>
    field_simp

theorem preserves_map {n : ℕ} {X H : Matrix (Fin n) (Fin n) 𝒪} {H' : Matrix (Fin n) (Fin n) ℂ}
    (h : dag X * H * X = H) (hH : (emb hy).mapMatrix H = emb hy ρ • H') :
    ((emb hy).mapMatrix X)ᴴ * H' * (emb hy).mapMatrix X = H' := by
  have := congrArg (emb hy).mapMatrix h
  rw [map_mul, map_mul, map_dag, hH, Matrix.mul_smul, Matrix.smul_mul] at this
  exact smul_right_injective _ (emb_ρ_ne_zero hy) this

end Embedding

/-- The primitive fifth root of unity `e^{2πi/5}`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

theorem ω_prim : IsPrimitiveRoot ω 5 := by
  simpa [ω] using Complex.isPrimitiveRoot_exp 5 (by norm_num)

theorem ω2_prim : IsPrimitiveRoot (ω ^ 2) 5 := ω_prim.pow_of_coprime 2 (by norm_num)

/-- The embedding `q ↦ e^{2πi/5}`, at which Squier's form has signature `(2, 1)`. -/
noncomputable abbrev σ₀ : 𝒪 →+* ℂ := emb ω_prim

/-- The embedding `q ↦ e^{4πi/5}`, at which Squier's form is positive definite. -/
noncomputable abbrev σ₁ : 𝒪 →+* ℂ := emb ω2_prim

/-- `σ₀(s) = 2 cos(2π/5)`. -/
noncomputable def s₀ : ℝ := (σ₀ s).re

/-- `σ₁(s) = 2 cos(4π/5)`. -/
noncomputable def s₁ : ℝ := (σ₁ s).re

theorem σ₀_s : σ₀ s = s₀ := emb_real ω_prim conj_s

theorem σ₁_s : σ₁ s = s₁ := emb_real ω2_prim conj_s

theorem s₀_sq : s₀ ^ 2 + s₀ = 1 := by
  have := congrArg σ₀ s_sq
  rw [map_pow, map_sub, map_one, σ₀_s] at this
  exact_mod_cast (by linear_combination this : (s₀ : ℂ) ^ 2 + s₀ = 1)

theorem s₁_sq : s₁ ^ 2 + s₁ = 1 := by
  have := congrArg σ₁ s_sq
  rw [map_pow, map_sub, map_one, σ₁_s] at this
  exact_mod_cast (by linear_combination this : (s₁ : ℂ) ^ 2 + s₁ = 1)

theorem s₀_pos : 0 < s₀ := by
  have h : ω.re = Real.cos (2 * Real.pi / 5) := by
    rw [ω, show 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hc : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [s₀, emb_s_re, h]
  linarith

theorem s₁_neg : s₁ < 0 := by
  have h : (ω ^ 2).re = Real.cos (4 * Real.pi / 5) := by
    rw [ω, ← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) =
      ((4 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hc : Real.cos (4 * Real.pi / 5) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [s₁, emb_s_re, h]
  linarith

theorem s₀_add_s₁ : s₀ + s₁ = -1 := by
  have h : (s₀ - s₁) * (s₀ + s₁ + 1) = 0 := by linear_combination s₀_sq - s₁_sq
  rcases mul_eq_zero.mp h with h | h
  · linarith [s₀_pos, s₁_neg]
  · linarith

theorem s₀_mul_s₁ : s₀ * s₁ = -1 := by
  have := s₀_add_s₁
  nlinarith [s₀_sq]

theorem s₀_bounds : 0.618 < s₀ ∧ s₀ < 0.6181 := by
  constructor <;> nlinarith [s₀_sq, s₀_pos]

theorem s₁_bounds : -1.6181 < s₁ ∧ s₁ < -1.618 := by
  constructor <;> nlinarith [s₁_sq, s₁_neg]

/-- The value of an element `j + k s` of `ℤ[s]` at `σ₀`. -/
theorem σ₀_real (j k : ℤ) : σ₀ (j + k * s) = ((j + k * s₀ : ℝ) : ℂ) := by
  simp [σ₀_s]

theorem σ₁_real (j k : ℤ) : σ₁ (j + k * s) = ((j + k * s₁ : ℝ) : ℂ) := by
  simp [σ₁_s]

theorem pos_σ₁ (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (squier (σ₁ t) *ᵥ v)).re := by
  refine squier_pos (conj_emb_t ω2_prim) (emb_t_ne_zero ω2_prim) (one_add_emb_t_ne_zero ω2_prim)
    ?_ v hv
  rw [norm_one_add_emb_t_sq, ← s₁]; linarith [s₁_neg]

theorem pos₂_σ₀ (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (squier₂ (σ₀ t) *ᵥ v)).re := by
  refine squier₂_pos (conj_emb_t ω_prim) (emb_t_ne_zero ω_prim) ?_ v hv
  rw [norm_one_add_emb_t_sq, ← s₀]; nlinarith [s₀_sq, s₀_pos]

theorem pos₂_σ₁ (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ (squier₂ (σ₁ t) *ᵥ v)).re := by
  refine squier₂_pos (conj_emb_t ω2_prim) (emb_t_ne_zero ω2_prim) ?_ v hv
  rw [norm_one_add_emb_t_sq, ← s₁]; linarith [s₁_neg]

end Cyclo

end LittleGrasshopper.FourBraid
