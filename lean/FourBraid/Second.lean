/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.LaurentTrace

/-!
# The second derivative at −1

The skein invariant uses x = √t. On a knot the coefficient of x^(2j) contributes
(-1)^j j(j-1) times its value to the second derivative in t. In a three-braid
trace we will isolate two diagonal terms. After setting t = -u every other term
contributes with the same weak sign as those two terms.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

open LaurentPolynomial LaurentTrace

noncomputable section

def paritySign (j : ℤ) : ℤ := j.negOnePow

def weight (e : ℤ) : ℤ :=
  if Even e then paritySign (e / 2) * (e / 2) * (e / 2 - 1) else 0

/-- V''(-1) in the Jones variable t, read from a knot polynomial in x = √t. -/
def jonesSecond : LaurentPolynomial ℤ →+ ℤ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℤ) (fun n ↦ weight n.toAdd)

namespace LaurentTrace

def D (j : ℤ) := j * (j - 1)

/-- t^j and (-t)^j. -/
def mon (j : ℤ) : L := T (2 * j)
def posMon (j : ℤ) : L := paritySign j • mon j

theorem sign_cases (j : ℤ) : paritySign j = 1 ∨ paritySign j = -1 := by
  rcases Int.units_eq_one_or j.negOnePow with e | e <;> simp [paritySign, e]

theorem sign_add (i j : ℤ) : paritySign (i + j) = paritySign i * paritySign j := by
  simp [paritySign, Int.negOnePow_add]

theorem sign_sq (j : ℤ) : paritySign j * paritySign j = 1 := by
  rw [← sign_add, ← two_mul, paritySign, Int.negOnePow_two_mul]; rfl

@[simp] theorem sign_zero : paritySign 0 = 1 := by simp [paritySign]

@[simp] theorem sign_one : paritySign 1 = -1 := by simp [paritySign]

@[simp] theorem sign_neg (j : ℤ) : paritySign (-j) = paritySign j := by
  simp [paritySign]

@[simp] theorem mon_zero : mon 0 = 1 := by simp [mon]

theorem mon_mul (i j : ℤ) : mon i * mon j = mon (i + j) := by
  simp only [mon, mul_T, mul_add]

@[simp] theorem pos_zero : posMon 0 = 1 := by simp [posMon]

theorem pos_mul (i j : ℤ) : posMon i * posMon j = posMon (i + j) := by
  rw [posMon, posMon, posMon, smul_mul_assoc, mul_smul_comm, mon_mul, sign_add, mul_smul]

theorem D_nonneg (j : ℤ) : 0 ≤ D j := by
  rcases le_or_gt j 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg h.le (by omega)

theorem second_term (e a : ℤ) : jonesSecond (C a * T e) = a * weight e := by
  rw [← single_eq_C_mul_T, jonesSecond, AddMonoidAlgebra.liftNC_single]
  rfl

theorem second_mono (e : ℤ) : jonesSecond (T e) = weight e := by
  simpa using second_term e 1

@[simp] theorem second_one : jonesSecond 1 = 0 := by
  rw [← T_zero, second_mono]
  norm_num [weight]

theorem second_mon (j : ℤ) : jonesSecond (mon j) = paritySign j * D j := by
  rw [mon, second_mono, weight, ite_eq_left (even_two_mul j), show 2 * j / 2 = j by omega, D]
  ring

theorem second_pos (i j : ℤ) :
    jonesSecond (mon i * posMon j) = paritySign i * D (i + j) := by
  rw [posMon, mul_smul_comm, mon_mul, map_zsmul, second_mon, sign_add, zsmul_eq_mul, Int.cast_id]
  linear_combination paritySign i * D (i + j) * sign_sq j

/-- Polynomials that have nonnegative coefficients in u = -t. -/
inductive Positive : L → Prop
  | zero : Positive 0
  | term (j : ℤ) : Positive (posMon j)
  | add {a b : L} : Positive a → Positive b → Positive (a + b)

theorem Positive.one : Positive 1 := pos_zero ▸ Positive.term 0

theorem Positive.mul {a b : L} (ha : Positive a) (hb : Positive b) : Positive (a * b) := by
  induction ha with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ih ig => rw [add_mul]; exact .add ih ig
  | term i =>
    induction hb with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ih ig => rw [mul_add]; exact .add ih ig
    | term j => rw [pos_mul]; exact .term _

theorem Positive.second {a : L} (ha : Positive a) (i : ℤ) :
    0 ≤ paritySign i * jonesSecond (mon i * a) := by
  induction ha with
  | zero => simp
  | term j => rw [second_pos, ← mul_assoc, sign_sq, one_mul]; exact D_nonneg _
  | add _ _ h g => rw [mul_add, map_add, mul_add]; exact add_nonneg h g

theorem weight_shift (e : ℤ) :
    weight (12 + e) - 3 * weight (8 + e) + 3 * weight (4 + e) - weight e = 0 := by
  by_cases he : Even e
  · obtain ⟨j, rfl⟩ := he
    have step (a : ℤ) : weight (4 * a + (j + j)) = paritySign j * D (2 * a + j) := by
      rw [show 4 * a + (j + j) = 2 * (2 * a + j) by ring, ← second_mono,
        ← show mon (2 * a + j) = T (2 * (2 * a + j)) from rfl, second_mon, sign_add,
        show paritySign (2*a) = 1 by simp [paritySign, Int.negOnePow_two_mul], one_mul]
    have h₃ := step 3
    have h₂ := step 2
    have h₁ := step 1
    have h₀ := step 0
    norm_num at h₃ h₂ h₁ h₀
    rw [h₃, h₂, h₁, h₀]
    unfold D; ring
  · have hn (a : ℤ) (ha : Even a) : ¬Even (a + e) := by
      rw [Int.even_iff] at he ha ⊢; omega
    simp [weight, he, hn 4 (by decide), hn 8 (by decide), hn 12 (by decide)]

/-- Agreement modulo (t² - 1)³ includes agreement of the second derivatives. -/
theorem second_eq_zero {p : L} (h : (T 4 - 1) ^ 3 ∣ p - 1) : jonesSecond p = 0 := by
  obtain ⟨q, hq⟩ := h
  have hx : jonesSecond ((T 4 - 1) ^ 3 * q) = 0 := by
    clear hq
    induction q using LaurentPolynomial.induction_on' with
    | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
    | C_mul_T e a =>
      have he : ((T 4 - 1) ^ 3 : L) * (C a * T e) = C a * T (12 + e) -
          3 • (C a * T (8 + e)) + 3 • (C a * T (4 + e)) - C a * T e := by
        simp only [T_add, nsmul_eq_mul]
        rw [show (T 12 : L) = (T 4)^3 by rw [T_pow]; rfl,
            show (T 8 : L) = (T 4)^2 by rw [T_pow]; rfl]
        push_cast
        ring
      rw [he, map_sub, map_add, map_sub, map_nsmul, map_nsmul]
      simp only [second_term, nsmul_eq_mul]
      push_cast
      linear_combination a * weight_shift e
  rw [← hq, map_sub, second_one, sub_zero] at hx
  exact hx

end LaurentTrace
end

end LittleGrasshopper.FourBraid
