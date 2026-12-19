/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.LinearCombination

/-!
# The Jones Unknot Conjecture

Algebra of the clasp calculation in Note 0005. The geometric inputs are the two skein
identities for an antiparallel twist and for the same twist with positive clasps.
Index `n` here means signed twist length `2n - 1`, starting at length `-1`.

The conclusion `crossing_eq_of_bounded` explains why one cannot prove a uniform
upper degree bound for every exterior. It would make the two signs of the original
crossing indistinguishable.

The second part proves the span bounds in the note from the stated polynomial
divisibilities, using the positive reciprocal argument of Ichihara and Kishimoto.
Neither the topology nor the special values of the Jones polynomial are formalized.
-/

@[expose] public section

namespace LittleGrasshopper.Jones

/-- Subtract consecutive instances of the twist skein relation. -/
theorem twist_difference {R : Type*} [CommRing R] {t s : R} {P : ℕ → R}
    (twist : ∀ n, P (n + 1) = t ^ 2 * P n + s) (n : ℕ) :
    P (n + 1) - P n = t ^ (2 * n) * (P 1 - P 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, pow_add]
    linear_combination twist (n + 1) - twist n + t ^ 2 * ih

/-- Opening the two positive clasps multiplies the twist contribution by `t(t-1)²`
when solving for the clasped polynomial. The remaining terms are independent of `n`. -/
theorem clasp_difference {R : Type*} [CommRing R] {t s r : R} {P M : ℕ → R}
    (twist : ∀ n, P (n + 1) = t ^ 2 * P n + s)
    (clasps : ∀ n, M n = r + t * (t - 1) ^ 2 * P n) (n : ℕ) :
    M (n + 1) - M n = t ^ (2 * n + 1) * ((t - 1) ^ 2 * (P 1 - P 0)) := by
  rw [pow_succ]
  linear_combination clasps (n + 1) - clasps n + t * (t - 1) ^ 2 * twist_difference twist n

/-- At `t = -1` the trefoil and the unknot have values `-3` and `1`. Every added
positive full twist in the clasped diagram changes the value by 16. -/
theorem trefoil_difference {s r : ℤ} {P M : ℕ → ℤ}
    (twist : ∀ n, P (n + 1) = (-1 : ℤ) ^ 2 * P n + s)
    (clasps : ∀ n, M n = r + (-1 : ℤ) * (-1 - 1) ^ 2 * P n)
    (pos : P 1 = -3) (neg : P 0 = 1) (n : ℕ) :
    M (n + 1) - M n = 16 := by
  rw [clasp_difference twist clasps, pow_succ, pow_mul, pos, neg]
  norm_num

open LaurentPolynomial

/-- A nonzero coefficient of `(t-1)² (P₁-P₋₁)` shifts to arbitrarily high powers of `t`. -/
theorem crossing_eq_of_bounded {s r : ℤ[T;T⁻¹]} {P M : ℕ → ℤ[T;T⁻¹]}
    (twist : ∀ n, P (n + 1) = T 1 ^ 2 * P n + s)
    (clasps : ∀ n, M n = r + T 1 * (T 1 - 1) ^ 2 * P n)
    (b : ℤ) (bound : ∀ (n : ℕ) (k : ℤ), b < k → (M n).coeff k = 0) :
    P 1 = P 0 := by
  have vanish : (T 1 - 1) ^ 2 * (P 1 - P 0) = 0 := by
    ext i
    let n := (b - i).toNat
    have hi : b < ((2 * n + 1 : ℕ) : ℤ) + i := by unfold n; omega
    have h := clasp_difference twist clasps n
    rw [T_pow, mul_one] at h
    have eq := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff (((2 * n + 1 : ℕ) : ℤ) + i)) h.symm
    simpa only [T, AddMonoidAlgebra.coeff_single_mul_add, one_mul, AddMonoidAlgebra.coeff_sub,
      Finsupp.sub_apply, bound _ _ hi, sub_self, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] using eq
  have hT : (T 1 : ℤ[T;T⁻¹]) ≠ 1 := by
    intro he
    have h := congrArg (fun f : ℤ[T;T⁻¹] ↦ f.coeff 0) he
    simp at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hT)))

open Polynomial

local notation "Y" => (PowerSeries.X : PowerSeries ℤ)

/-- Every coefficient of the given power series is strictly positive. -/
def PositiveCoeffs (G : PowerSeries ℤ) : Prop :=
  ∀ i, 0 < PowerSeries.coeff i G

/-- Division by `1 - Y^d` preserves strict positivity of the coefficients. -/
private lemma geometric_pos {G : PowerSeries ℤ} {d : ℕ} (hd : 0 < d)
    (h : PositiveCoeffs ((1 - Y ^ d) * G)) : PositiveCoeffs G := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    specialize h i
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul'] at h
    split at h
    · have := ih (i - d) (by omega)
      omega
    · omega

/-- First divide a series with nonnegative coefficients and positive constant term
by `1 - Y` to get positive partial sums, then use `geometric_pos`. -/
private lemma partial_sums_pos {G P : PowerSeries ℤ} (n : ℕ)
    (eq : (1 - Y) ^ (n + 1) * G = P) (hp : 0 < PowerSeries.coeff 0 P)
    (hn : ∀ i, 0 ≤ PowerSeries.coeff i P) : PositiveCoeffs G := by
  induction n generalizing G with
  | zero =>
    rw [pow_one, sub_mul, one_mul] at eq
    intro i
    induction i with
    | zero => simpa [← eq] using hp
    | succ i ih =>
      have h := hn (i + 1)
      rw [← eq, map_sub, PowerSeries.coeff_succ_X_mul] at h
      omega
  | succ n ih =>
    apply geometric_pos (d := 1) (by decide)
    rw [pow_one]
    apply ih
    rw [← mul_assoc, ← pow_succ]
    exact eq

/-- The span argument in Note 0005, adapted from Ichihara and Kishimoto.
Write the Laurent polynomial as `X^(u-v) V` with `V` having nonzero constant term.
After inversion of the variable if needed, its highest exponent is nonnegative.
Clearing negative powers gives `X^v - X^u V = F H`. If the reciprocal of `F` has
strictly positive coefficients, the span of the original polynomial is at least `deg F - 1`. -/
theorem span_lower_bound {F V : ℤ[X]} {u v : ℕ}
    (shift : u = 0 ∨ v = 0) (top : v ≤ V.natDegree)
    (different : X ^ v ≠ X ^ u * V) (dvd : F ∣ X ^ v - X ^ u * V)
    (one : PowerSeries.constantCoeff (F : PowerSeries ℤ) = 1)
    (positive : ∀ G : PowerSeries ℤ, (F : PowerSeries ℤ) * G = 1 → PositiveCoeffs G) :
    F.natDegree ≤ V.natDegree + 1 := by
  let G := PowerSeries.invOfUnit (F : PowerSeries ℤ) 1
  have inv : (F : PowerSeries ℤ) * G = 1 := PowerSeries.mul_invOfUnit _ _ one
  obtain ⟨H, eqH⟩ := dvd
  have factor := eqH.symm
  have nonzero := right_ne_zero_of_mul (factor.trans_ne (sub_ne_zero.mpr different))
  have hf : F ≠ 0 := by rintro rfl; simp at inv
  have upper := natDegree_sub_le ((X : ℤ[X]) ^ v) (X ^ u * V)
  rw [← factor, natDegree_mul hf nonzero, natDegree_X_pow] at upper
  have prod : (X ^ u * V).natDegree ≤ u + V.natDegree := by
    simpa only [natDegree_X_pow] using (natDegree_mul_le (p := X ^ u) (q := V))
  rcases shift with hu | rfl
  · omega
  by_cases hu : u = 0
  · omega
  -- Below u, the coefficients of H agree with those of the reciprocal.
  have eq : (H : PowerSeries ℤ) = G - PowerSeries.X ^ u * ((V : PowerSeries ℤ) * G) := by
    have h := congrArg (fun p : ℤ[X] ↦ (p : PowerSeries ℤ) * G) factor
    simp only [pow_zero, coe_mul, coe_sub, coe_one, coe_pow, coe_X, sub_mul, one_mul] at h
    rw [mul_comm (F : PowerSeries ℤ), mul_assoc, inv, mul_one, mul_assoc] at h
    exact h
  have low : H.coeff (u - 1) ≠ 0 := by
    rw [← coeff_coe, eq, map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), sub_zero]
    exact (positive G inv _).ne'
  have := le_natDegree_of_ne_zero low
  omega

private lemma degree_factor (n d : ℕ) (hd : 0 < d) :
    ((1 - X) ^ (n + 1) * (1 - X ^ d) : ℤ[X]).natDegree = n + 1 + d := by
  have h₁ : (1 - X : ℤ[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X]
  have hd' : (1 - X ^ d : ℤ[X]).natDegree = d := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simpa), natDegree_X_pow]
  have hf : (1 - X : ℤ[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hg : (1 - X ^ d : ℤ[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [natDegree_mul (pow_ne_zero _ hf) hg, natDegree_pow, h₁, hd', mul_one]

/-- For order `m = n + 2` the cube-root factor gives span at least `m + 1`. -/
theorem first_order_bound {V : ℤ[X]} {u v n : ℕ}
    (shift : u = 0 ∨ v = 0) (top : v ≤ V.natDegree)
    (different : X ^ v ≠ X ^ u * V)
    (factor : (1 - X) ^ (n + 1) * (1 - X ^ 3) ∣ X ^ v - X ^ u * V) :
    n + 3 ≤ V.natDegree := by
  have hpos : ∀ G : PowerSeries ℤ, (1 - Y) ^ (n + 1) * (1 - Y ^ 3) * G = 1 →
      PositiveCoeffs G := by
    intro G inv
    apply geometric_pos (d := 3) (by decide)
    apply partial_sums_pos (P := 1) n
    · rwa [← mul_assoc]
    · simp
    · intro i
      rw [PowerSeries.coeff_one]
      split <;> simp
  have bound := span_lower_bound shift top different factor (by simp) (by simpa using hpos)
  rw [degree_factor n 3 (by decide)] at bound
  omega

/-- For order `m = n + 3`, the factor `1 + X²` gives span at least `m + d`.
Use `d = 3` in general and `d = 6` when the value at `-1` is one. -/
theorem higher_order_bound {V : ℤ[X]} {u v n d : ℕ} (hd : 0 < d)
    (shift : u = 0 ∨ v = 0) (top : v ≤ V.natDegree)
    (different : X ^ v ≠ X ^ u * V)
    (factor : (1 - X) ^ (n + 2) * (1 - X ^ d) * (1 + X ^ 2) ∣ X ^ v - X ^ u * V) :
    n + d + 3 ≤ V.natDegree := by
  have hpos : ∀ G : PowerSeries ℤ,
      (1 - Y) ^ (n + 2) * (1 - Y ^ d) * (1 + Y ^ 2) * G = 1 → PositiveCoeffs G := by
    intro G inv
    apply geometric_pos (d := 4) (by decide)
    apply geometric_pos hd
    apply partial_sums_pos (P := 1 + Y) n
    · rw [pow_succ _ (n + 1)] at inv
      linear_combination (1 + Y) * inv
    · simp
    · intro i
      rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
      split_ifs <;> decide
  have bound := span_lower_bound shift top different factor (by simp [hd.ne'])
    (by simpa using hpos)
  have hf := ne_zero_of_dvd_ne_zero (sub_ne_zero.mpr different) factor
  rw [natDegree_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf),
    degree_factor (n + 1) d hd, natDegree_add_eq_right_of_natDegree_lt (by simp),
    natDegree_X_pow] at bound
  omega

end LittleGrasshopper.Jones
