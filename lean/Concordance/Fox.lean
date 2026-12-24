/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The Fox-derivative matrix of `12n846` lifted to the five-fold cover

The Wirtinger triples of the diagram of `12n846`, and the `55 × 55` Fox-derivative matrix
`F(φ, t)` whose `i`-th block row (for the `i`-th triple `(a, b, g)`, `i < 11`) has `I - X_g` in
block column `a`, `X_a` in block column `b` and `-I` in block column `g`, where
`X_j = diag(φ_j) S` and `S` is the `5 × 5` cyclic shift with `t` in entry `(4, 0)`. Block column
`11` is omitted. Over any commutative ring the phases `φ` are arbitrary; Note 0008 takes
`φ_{j,k} = ζ^{χ(e_{j,k})}` for a character `χ`.

We compute `F(φ, t)` applied to a vector, show that the determinant does not change when the
phases are shifted cyclically in `k` (orbit invariance), and record the column operation used
to split off a simple root.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

open Matrix

/-- The Wirtinger triples `(a, b, g)` (relator `x_a x_b x_a⁻¹ x_g⁻¹`) of the twelve crossings of
the diagram of `12n846`, on strands `0, …, 11`. -/
def wirtinger : Fin 12 → Fin 12 × Fin 12 × Fin 12 :=
  ![(2, 0, 11), (1, 6, 5), (2, 6, 7), (8, 2, 3), (4, 11, 10), (5, 10, 9),
    (6, 8, 9), (11, 7, 8), (8, 0, 1), (9, 2, 1), (10, 5, 4), (11, 4, 3)]

/-- The strand `a` of the `i`-th of the first eleven relations. -/
def ta (i : Fin 11) : Fin 12 := (wirtinger i.castSucc).1

/-- The strand `b` of the `i`-th of the first eleven relations. -/
def tb (i : Fin 11) : Fin 12 := (wirtinger i.castSucc).2.1

/-- The strand `g` of the `i`-th of the first eleven relations. -/
def tg (i : Fin 11) : Fin 12 := (wirtinger i.castSucc).2.2

section Matrices

variable {R : Type*} [CommRing R]

/-- The `5 × 5` cyclic shift matrix `S`, with `1`s on the superdiagonal and `t` in entry
`(4, 0)`. -/
def shiftMat (t : R) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun k l ↦ if k = 4 then (if l = 0 then t else 0) else
    (if (l : ℕ) = k + 1 then 1 else 0)

/-- `X_j = diag(φ_{j,0}, …, φ_{j,4}) S`. -/
def xMat (φ : Fin 12 → Fin 5 → R) (t : R) (j : Fin 12) : Matrix (Fin 5) (Fin 5) R :=
  Matrix.diagonal (φ j) * shiftMat t

/-- Block `(i, j)` of the Fox matrix. -/
def foxBlock (φ : Fin 12 → Fin 5 → R) (t : R) (i : Fin 11) (j : Fin 12) :
    Matrix (Fin 5) (Fin 5) R :=
  (if j = ta i then 1 - xMat φ t (tg i) else 0) + (if j = tb i then xMat φ t (ta i) else 0) -
    (if j = tg i then 1 else 0)

/-- The `55 × 55` Fox-derivative matrix `F(φ, t)` (block column `11` omitted). -/
def fox (φ : Fin 12 → Fin 5 → R) (t : R) : Matrix (Fin 11 × Fin 5) (Fin 11 × Fin 5) R :=
  Matrix.of fun p q ↦ foxBlock φ t p.1 q.1.castSucc p.2 q.2

/-- The factor `t` or `1` that `S` puts in row `k`. -/
def sfac (t : R) (k : Fin 5) : R := if k = 4 then t else 1

/-- A vector on the strands `0, …, 10`, extended by zero to strand `11`. -/
def extend (y : Fin 11 × Fin 5 → R) (j : Fin 12) (l : Fin 5) : R :=
  if h : (j : ℕ) < 11 then y (⟨j, h⟩, l) else 0

/-- The `i`-th lifted Wirtinger relation, `(I - X_g) Y_a + X_a Y_b - Y_g`, in row `k`. -/
def relV (φ : Fin 12 → Fin 5 → R) (t : R) (Y : Fin 12 → Fin 5 → R) (i : Fin 11) (k : Fin 5) : R :=
  Y (ta i) k - φ (tg i) k * sfac t k * Y (ta i) (k + 1) +
    φ (ta i) k * sfac t k * Y (tb i) (k + 1) - Y (tg i) k

theorem shiftMat_mulVec (t : R) (v : Fin 5 → R) (k : Fin 5) :
    (shiftMat t *ᵥ v) k = sfac t k * v (k + 1) := by
  fin_cases k <;> simp [shiftMat, sfac, mulVec, dotProduct, Fin.sum_univ_five]

theorem xMat_mulVec (φ : Fin 12 → Fin 5 → R) (t : R) (j : Fin 12) (v : Fin 5 → R) (k : Fin 5) :
    (xMat φ t j *ᵥ v) k = φ j k * sfac t k * v (k + 1) := by
  rw [xMat, ← mulVec_mulVec, mulVec_diagonal, shiftMat_mulVec, mul_assoc]

theorem fox_mulVec (φ : Fin 12 → Fin 5 → R) (t : R) (y : Fin 11 × Fin 5 → R) (i : Fin 11)
    (k : Fin 5) : (fox φ t *ᵥ y) (i, k) = relV φ t (extend y) i k := by
  have key : ∀ j : Fin 12, ∑ l : Fin 5, foxBlock φ t i j k l * extend y j l =
      (if j = ta i then extend y j k - φ (tg i) k * sfac t k * extend y j (k + 1) else 0) +
      (if j = tb i then φ (ta i) k * sfac t k * extend y j (k + 1) else 0) -
      (if j = tg i then extend y j k else 0) := by
    intro j
    have h1 := xMat_mulVec φ t (tg i) (extend y j) k
    have h2 := xMat_mulVec φ t (ta i) (extend y j) k
    simp only [mulVec, dotProduct] at h1 h2
    simp only [foxBlock, Matrix.add_apply, Matrix.sub_apply, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    split_ifs <;> simp [Matrix.one_apply, h1, h2, Matrix.sub_apply, sub_mul]
  have hsum : (fox φ t *ᵥ y) (i, k) = ∑ j : Fin 12, ∑ l : Fin 5,
      foxBlock φ t i j k l * extend y j l := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp [fox, extend]
  rw [hsum, Finset.sum_congr rfl fun j _ ↦ key j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp [relV]

theorem fox_map {S : Type*} [CommRing S] (f : R →+* S) (φ : Fin 12 → Fin 5 → R) (t : R) :
    (fox φ t).map f = fox (fun j k ↦ f (φ j k)) (f t) := by
  ext p q
  simp only [fox, foxBlock, xMat, shiftMat, map_apply, of_apply]
  split_ifs <;> simp [Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply, apply_ite f]

/-! ### Orbit invariance -/

/-- Phases shifted cyclically, `φ'_{j,k} = φ_{j,k+1}`. -/
def shiftPhase (φ : Fin 12 → Fin 5 → R) : Fin 12 → Fin 5 → R := fun j k ↦ φ j (k + 1)

/-- The block-diagonal matrix `I ⊗ S`. -/
def blockShift (t : R) : Matrix (Fin 11 × Fin 5) (Fin 11 × Fin 5) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then shiftMat t p.2 q.2 else 0

/-- `t S⁻¹`, block-diagonally. -/
def blockShiftAdj (t : R) : Matrix (Fin 11 × Fin 5) (Fin 11 × Fin 5) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ q.2 + 1 = p.2 then (if p.2 = 0 then 1 else t) else 0

theorem blockShift_mulVec (t : R) (v : Fin 11 × Fin 5 → R) (p : Fin 11 × Fin 5) :
    (blockShift t *ᵥ v) p = sfac t p.2 * v (p.1, p.2 + 1) := by
  have h := shiftMat_mulVec t (fun l ↦ v (p.1, l)) p.2
  simp only [mulVec, dotProduct] at h
  rw [← h, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · simp [blockShift]
  · intro j _ hj
    simp [blockShift, Ne.symm hj]
  · simp

theorem blockShiftAdj_mulVec (t : R) (v : Fin 11 × Fin 5 → R) (p : Fin 11 × Fin 5) :
    (blockShiftAdj t *ᵥ v) p = (if p.2 = 0 then 1 else t) * v (p.1, p.2 - 1) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single p.1]
  · rw [Finset.sum_eq_single (p.2 - 1)]
    · simp [blockShiftAdj]
    · intro l _ hl
      have : ¬ l + 1 = p.2 := fun h ↦ hl (eq_sub_of_add_eq h)
      simp [blockShiftAdj, this]
    · simp
  · intro j _ hj
    simp [blockShiftAdj, Ne.symm hj]
  · simp

theorem blockShift_mul_adj (t : R) : blockShift t * blockShiftAdj t = t • 1 := by
  apply Matrix.ext_of_mulVec_single
  intro q
  funext p
  rw [← mulVec_mulVec, blockShift_mulVec, blockShiftAdj_mulVec, smul_mulVec, one_mulVec]
  obtain ⟨i, k⟩ := p
  have h4 : (-1 : Fin 5) = 4 := rfl
  fin_cases k <;> simp [sfac, h4]

theorem det_blockShift_ne_zero [IsDomain R] {t : R} (ht : t ≠ 0) : (blockShift t).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (blockShift_mul_adj t)
  rw [det_mul, h, zero_mul, det_smul, det_one, mul_one] at this
  exact pow_ne_zero _ ht this.symm

theorem extend_blockShift (t : R) (y : Fin 11 × Fin 5 → R) (j : Fin 12) (l : Fin 5) :
    extend (blockShift t *ᵥ y) j l = sfac t l * extend y j (l + 1) := by
  unfold extend
  split_ifs <;> simp [blockShift_mulVec]

theorem blockShift_mul_fox (φ : Fin 12 → Fin 5 → R) (t : R) :
    blockShift t * fox φ t = fox (shiftPhase φ) t * blockShift t := by
  apply Matrix.ext_of_mulVec_single
  intro q
  funext p
  obtain ⟨i, k⟩ := p
  rw [← mulVec_mulVec, ← mulVec_mulVec, blockShift_mulVec, fox_mulVec, fox_mulVec]
  simp only [relV, shiftPhase, extend_blockShift]
  ring

/-- **Orbit invariance.** Shifting the phases cyclically does not change `det F`. -/
theorem det_fox_shiftPhase [IsDomain R] (φ : Fin 12 → Fin 5 → R) {t : R} (ht : t ≠ 0) :
    (fox (shiftPhase φ) t).det = (fox φ t).det := by
  have h := congrArg Matrix.det (blockShift_mul_fox φ t)
  rw [det_mul, det_mul, mul_comm] at h
  exact (mul_right_cancel₀ (det_blockShift_ne_zero ht) h).symm

/-! ### Splitting off a root -/

/-- The derivative in `t` of the lifted relations (only row `4` involves `t`). -/
def dRelV (φ : Fin 12 → Fin 5 → R) (Y : Fin 12 → Fin 5 → R) (i : Fin 11) (k : Fin 5) : R :=
  if k = 4 then φ (ta i) 4 * Y (tb i) 0 - φ (tg i) 4 * Y (ta i) 0 else 0

theorem relV_eq (φ : Fin 12 → Fin 5 → R) (t : R) (Y : Fin 12 → Fin 5 → R) (i : Fin 11)
    (k : Fin 5) : relV φ t Y i k = relV φ 0 Y i k + t * dRelV φ Y i k := by
  fin_cases k <;> simp [relV, dRelV, sfac]
  ring

/-- If `A x = c w` with `x_j = 1`, then `det A = c · det A'`, where `A'` is `A` with column `j`
replaced by `w`. -/
theorem det_eq_mul_det_updateCol {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) (j : n) (x w : n → R) (hx : x j = 1) (c : R) (hA : A *ᵥ x = c • w) :
    A.det = c * (A.updateCol j w).det := by
  have h1 : A * (1 : Matrix n n R).updateCol j x = A.updateCol j (A *ᵥ x) := by
    rw [mul_updateCol, mul_one]
  have h2 : ((1 : Matrix n n R).updateCol j x).det = 1 := by
    rw [← cramer_apply, cramer_one]
    simpa using hx
  calc A.det = (A * (1 : Matrix n n R).updateCol j x).det := by rw [det_mul, h2, mul_one]
    _ = (A.updateCol j (c • w)).det := by rw [h1, hA]
    _ = c * (A.updateCol j w).det := det_updateCol_smul _ _ _ _

theorem updateCol_mulVec {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n R) (j : n)
    (w y : n → R) : A.updateCol j w *ᵥ y = A *ᵥ Function.update y j 0 + y j • w := by
  funext i
  simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, updateCol_apply,
    Function.update_apply]
  rw [Finset.sum_congr rfl fun q _ ↦ (show (if q = j then w i else A i q) * y q =
      A i q * (if q = j then 0 else y q) + (if q = j then y j * w i else 0) by
    split_ifs with h
    · rw [h]; ring
    · ring), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem extend_map {S : Type*} [CommRing S] (f : R →+* S) (y : Fin 11 × Fin 5 → R) (j : Fin 12)
    (l : Fin 5) : extend (fun q ↦ f (y q)) j l = f (extend y j l) := by
  unfold extend
  split_ifs <;> simp

theorem relV_map {S : Type*} [CommRing S] (f : R →+* S) (φ : Fin 12 → Fin 5 → R) (t : R)
    (Y : Fin 12 → Fin 5 → R) (i : Fin 11) (k : Fin 5) :
    relV (fun j k ↦ f (φ j k)) (f t) (fun j k ↦ f (Y j k)) i k = f (relV φ t Y i k) := by
  simp only [relV, sfac, map_add, map_sub, map_mul, apply_ite f, map_one]

theorem dRelV_map {S : Type*} [CommRing S] (f : R →+* S) (φ : Fin 12 → Fin 5 → R)
    (Y : Fin 12 → Fin 5 → R) (i : Fin 11) (k : Fin 5) :
    dRelV (fun j k ↦ f (φ j k)) (fun j k ↦ f (Y j k)) i k = f (dRelV φ Y i k) := by
  simp only [dRelV, map_sub, map_mul, apply_ite f, map_zero]

end Matrices

end LittleGrasshopper.Concordance
