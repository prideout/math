/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.TwistWords

/-!
# High-order agreement at every Nth root of unity

Work modulo powers of x^(4N) - 1, where x² = t. This includes t = -1 even
for odd N. The first step kills the residual shear. Each subsequent step
squares the modulus. Clearing the denominator in the trace formula costs
at most one power.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid.Twist

open LaurentPolynomial LaurentTrace Word

noncomputable section

variable {R : Type*} [CommRing R]

/-- The commutator disappears whenever the two braid matrices commute. -/
private theorem cancel_step {P Q W Z : Sq R} (hp : P * Q = 1)
    (hq : Q * P = 1) (hw : W * Z = 1) (hc : Commute P W) :
    P * W * Q * Q * Z * P = 1 := by
  have e : Commute Q W := Commute.units_inv_left (u := ⟨P, Q, hp, hq⟩) hc
  rw [hc.eq, mul_assoc W P, hp, mul_one, ← e.eq, mul_assoc Q W, hw, mul_one, hq]

private theorem step_dvd (h : L) (u : Word 3)
    (hc : ∀ {R : Type} [CommRing R] (f : L →+* R), f h = 0 →
      Commute (f.mapMatrix (A u)) (f.mapMatrix (A (conjugate u)))) :
    ∃ D : Sq L, A (step u) - 1 = h • D := by
  let I := Ideal.span {h}
  let f := Ideal.Quotient.mk I
  have hf : f h = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl h))
  have inv (v : Word 3) : f.mapMatrix (A v) * f.mapMatrix (A (back v)) = 1 := by
    rw [← map_mul, A_back, map_one]
  have hi := inv (back u)
  rw [back_back] at hi
  have hz : f.mapMatrix (A (step u) - 1) = 0 := by
    simp only [step, A_app, map_sub, map_one, map_mul]
    exact sub_eq_zero.mpr (cancel_step (inv u) hi (inv (conjugate u)) (hc f hf))
  have hentry (i j : Fin 3) : h ∣ (A (step u) - 1) i j :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (show f ((A (step u) - 1) i j) = 0 from congrArg (fun M => M i j) hz))
  choose D hD using hentry
  exact ⟨Matrix.of D, Matrix.ext fun i j => hD i j⟩

private theorem map_smul_mat (f : L →+* R) (a : L) (D : Sq L) :
    f.mapMatrix (a • D) = f a • f.mapMatrix D := by
  ext i j
  simp [RingHom.mapMatrix_apply]

theorem raise_order {u : Word 3} {a : L} {D : Sq L} (hu : A u - 1 = a • D) :
    ∃ E : Sq L, A (step u) - 1 = (a * a) • E := by
  let E := A middle * D * A (back middle)
  have hw : A (conjugate u) - 1 = a • E := by
    dsimp only [E]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hu,
      mul_sub, sub_mul, mul_one, A_back, A_conj]
  apply step_dvd
  intro R _ f hf
  rw [map_mul] at hf
  rw [sub_eq_iff_eq_add.mp hu, sub_eq_iff_eq_add.mp hw]
  simp only [commute_iff_eq, map_add, map_one, map_smul_mat, add_mul, mul_add, one_mul,
    mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hf, zero_smul]
  abel


/-- The two geometric sums in the middle column agree when q^m = 1. -/
private theorem outer_pow {q s : R} (h : q * s = 1) (m : ℕ) :
    ∃ a : R, q * a + 1 = a + q ^ m ∧
      outer q s ^ m = !![q^m,a,0; 0,1,0; 0,s^m*(q*a),s^m] := by
  induction m with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    obtain ⟨a, ha, hm⟩ := ih
    refine ⟨q * a + 1, ?_, ?_⟩
    · rw [ha, pow_succ']
      linear_combination ha
    have hlow : s ^ m * (q * a) + s ^ m = s ^ (m + 1) * (q * (q * a + 1)) := by
      rw [pow_succ, mul_assoc (s ^ m), ← mul_assoc s q, mul_comm s q, h, one_mul]
      ring
    rw [pow_succ] at hlow
    rw [pow_succ, hm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [outer, Matrix.mul_apply, Fin.sum_univ_three, pow_succ, ← ha, add_comm (q ^ m), hlow]

private def shear (a : R) : Sq R := !![1,a,0; 0,1,0; 0,a,1]

private theorem commute_shear {q s a : R} (hs : q * s = 1) (ha : q * a = a) :
    Commute (shear a) (mid q * shear a * midInv s) := by
  have e : mid q * shear a = !![1,a,0; -q,q,1; 0,a,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mid, shear, Matrix.mul_apply, Fin.sum_univ_three, ha]
  have hsa : a * s = a := by
    calc
      a * s = (q * a) * s := by rw [ha]
      _ = a := by rw [mul_comm q, mul_assoc, hs, mul_one]
  rw [e, commute_iff_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [midInv, shear, Matrix.mul_apply, Fin.sum_univ_three, hs, hsa] <;> ring


private theorem commutation {q s : R} {m : ℕ} (hs : q * s = 1) (hm : q ^ m = 1) :
    Commute (outer q s ^ m) (mid q * outer q s ^ m * midInv s) := by
  obtain ⟨a, ha, e⟩ := outer_pow hs m
  have hsm : s ^ m = 1 := by
    rw [← one_mul (s ^ m), ← hm, ← mul_pow, hs, one_pow, hm]
  rw [hm] at ha
  replace ha := add_right_cancel ha
  rw [e, hm, hsm, ha, one_mul]
  exact commute_shear hs ha

def modulus (N : ℕ) : L := (T 4) ^ N - 1

theorem first_order (N k : ℕ) :
    ∃ D : Sq L, A (U (2 * N * k) 1) - 1 = modulus N • D := by
  rw [U]
  apply step_dvd
  intro R _ f hf
  rw [modulus, map_sub, map_one, map_pow, sub_eq_zero] at hf
  have hp : (-f (T 2)) ^ (2 * N * k) = 1 := by
    rw [pow_mul, pow_mul, neg_sq, sq, ← map_mul, mul_T,
      show (2 : ℤ) + 2 = 4 from rfl, hf, one_pow]
  have hq : -f (T 2) * -f (T (-2)) = 1 := by
    rw [neg_mul_neg, ← map_mul, mul_T, add_neg_cancel, T_zero, map_one]
  rw [A_conj, map_mul, map_mul, map_middle, map_middle_inv, U,
    show A (copies X (2 * N * k)) = A X ^ (2 * N * k) from mw_copies _ _ _, map_pow, map_X]
  exact commutation hq hp

theorem high_order (N k j : ℕ) :
    ∃ D : Sq L, A (U (2 * N * k) (j + 1)) - 1 = modulus N ^ (2 ^ j) • D := by
  induction j with
  | zero => simpa using first_order N k
  | succ j ih =>
    obtain ⟨D, hD⟩ := ih
    rw [U, pow_succ, pow_mul, sq]
    exact raise_order hD

theorem d_dvd (N : ℕ) : d ∣ modulus N := by
  refine dvd_trans ?_ (sub_one_dvd_pow_sub_one (T 4) N)
  refine ⟨T 3 - T 1, ?_⟩
  simp only [d, add_mul, mul_sub, mul_T]
  change (T 4 : L) - 1 = T 4 + T 2 - (T 2 + T 0)
  rw [T_zero]
  abel

/-- Allow one extra power when clearing the denominator d. -/
theorem match_modulus {V : Braid → L} (hV : IsJones V) (N k j r : ℕ)
    (hr : r + 1 ≤ 2 ^ j) :
    modulus N ^ r ∣ V (closure (2 * N * k) (j + 1)) - 1 := by
  obtain ⟨D, hD⟩ := high_order N k j
  apply (mul_dvd_mul_iff_left d_ne).mp
  have div : d * modulus N ^ r ∣ modulus N ^ (r + 1) := by
    rw [pow_succ']
    exact mul_dvd_mul_right (d_dvd N) _
  refine div.trans ((pow_dvd_pow _ hr).trans ?_)
  rw [closure, difference hV (U_exp _ _) (U_fold _ _), hD,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem required_dvd (N : ℕ) : (T 2 : L) ^ N - 1 ∣ modulus N := by
  have e := sub_one_dvd_pow_sub_one ((T 2 : L) ^ N) 2
  rw [← pow_mul, mul_comm N, pow_mul, sq (T 2), mul_T] at e
  exact e

end
end LittleGrasshopper.FourBraid.Twist
