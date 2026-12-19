/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Linarith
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

The final part proves the four-braid writhe bound from the unitary trace formula.
The topology, special values, and braid representations are inputs to these arguments.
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

section FourBraid

open Real ComplexConjugate

/-- The discriminant of the characteristic polynomial, divided by the square
of the determinant. Here the determinant is exp(iπ/3) and the trace is x + iy. -/
private noncomputable def disc (x y : ℝ) : ℝ :=
  (x ^ 2 + y ^ 2) ^ 2 - 4 * x ^ 3 + 12 * x * y ^ 2 +
    4 * √3 * y * (y ^ 2 - 3 * x ^ 2) + 18 * (x ^ 2 + y ^ 2) - 27

private lemma unit_conj {a : ℂ} (ha : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj', ha, Complex.ofReal_one, one_pow]

private lemma unit_diff {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (a * b) * conj (a - b) = -(a - b) := by
  rw [map_sub]
  linear_combination b * unit_conj ha - a * unit_conj hb

/-- For three roots on the unit circle, the scaled discriminant is the negative
of the squared absolute value of the Vandermonde determinant. -/
private lemma unit_disc {a b c z u : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (sum : a + b + c = z) (prod : a * b * c = u)
    (ur : u.re = 1 / 2) (ui : u.im = √3 / 2) : disc z.re z.im ≤ 0 := by
  let v := (a - b) * (b - c) * (c - a)
  have hu : ‖u‖ = 1 := by simp [← prod, ha, hb, hc]
  have h₁ : u * conj z = a * b + b * c + c * a := by
    rw [← prod, ← sum, map_add, map_add]
    linear_combination b * c * unit_conj ha + a * c * unit_conj hb + a * b * unit_conj hc
  have h₂ : u ^ 2 * conj v = -v := by
    calc
      _ = (a * b * conj (a - b)) * (b * c * conj (b - c)) * (c * a * conj (c - a)) := by
        simp only [v, ← prod, map_mul]
        ring
      _ = -v := by rw [unit_diff ha hb, unit_diff hb hc, unit_diff hc ha]; unfold v; ring
  have e : (z * conj z) ^ 2 - 4 * (conj u * z ^ 3 + u * conj z ^ 3) +
      18 * (z * conj z) - 27 = -(v * conj v) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show u ≠ 0 from norm_ne_zero_iff.mp (by simp [hu])))
    calc
      _ = z ^ 2 * (u * conj z) ^ 2 - 4 * (u * (u * conj u) * z ^ 3 + (u * conj z) ^ 3)
          + 18 * u * z * (u * conj z) - 27 * u ^ 2 := by ring
      _ = v ^ 2 := by rw [unit_conj hu, h₁, ← sum, ← prod]; unfold v; ring
      _ = -v * (u ^ 2 * conj v) := by rw [h₂]; ring
      _ = _ := by ring
  rw [Complex.mul_conj v] at e
  have h := congrArg Complex.re e
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.conj_re, Complex.conj_im, ur, ui] at h
  unfold disc
  linarith only [h, Complex.normSq_nonneg v]

private lemma sqrt_three_lb : (433 : ℝ) / 250 ≤ √3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]

/-- On this rectangle the discriminant increases in both coordinates.
Use finite differences to keep the lower bound rational. -/
private lemma disc_pos {x y : ℝ} (hx : 27 / 100 ≤ x) (hx' : x ≤ 1 / 2)
    (hy : 969 / 1000 ≤ y) : 0 < disc x y := by
  let a := (27 : ℝ) / 100
  let b := (969 : ℝ) / 1000
  have h₀ : 0 < disc a b := by
    unfold disc a b
    linarith only [sqrt_three_lb]
  have ha : 0 ≤ a := by unfold a; norm_num
  have hb : 0 ≤ b := by unfold b; norm_num
  have xx : 0 ≤ x := ha.trans hx
  have yy : 0 ≤ y := hb.trans hy
  have h₁ : disc a b ≤ disc x b := by
    have hpos : 0 ≤ 18 - 13 * (x + a) := by unfold a; linarith
    have h : 0 ≤ (x - a) * ((x + a) * (x ^ 2 + a ^ 2 + 2 * b ^ 2) +
        3 * (2 * b - √3 * (x + a)) ^ 2 + (x + a) * (18 - 13 * (x + a)) + 4 * x * a) :=
      mul_nonneg (sub_nonneg.mpr hx) (by positivity)
    unfold disc
    linear_combination h + 3 * (x - a) * (x + a) ^ 2 *
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h₂ : disc x b ≤ disc x y := by
    have hpos : 0 ≤ y ^ 2 + y * b + b ^ 2 - 3 * x ^ 2 := by
      unfold b
      nlinarith only [xx, hx', hy]
    have h : 0 ≤ (y - b) * ((y + b) * (2 * x ^ 2 + y ^ 2 + b ^ 2 + 12 * x + 18) +
        4 * √3 * (y ^ 2 + y * b + b ^ 2 - 3 * x ^ 2)) :=
      mul_nonneg (sub_nonneg.mpr hy) (by positivity)
    unfold disc
    linear_combination h
  exact lt_of_lt_of_le h₀ (h₁.trans h₂)

/-- This is the only estimate on the dimension-two trace that is needed. -/
private lemma pair_trace {r s : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (hrs : r * s = -1) :
    (r + s).re = 0 ∧ (r + s).im ≤ 2 := by
  have h : s = -conj r := by
    linear_combination conj r * hrs - s * unit_conj hr
  constructor
  · simp [h]
  · rw [Complex.add_im]
    linarith [Complex.im_le_norm r, Complex.im_le_norm s]

private lemma trace_bounds {d x y m : ℝ} (hd : 191 / 100 ≤ d) (hd' : d ≤ 2) (hm : m ≤ 2)
    (hx : (d ^ 2 - 1) * x = (d ^ 4 - 3 * d ^ 2 + 1 - d) / 2)
    (hy : (d ^ 2 - 1) * y + m = √3 * (d ^ 4 - 3 * d ^ 2 + 1 + d) / 2) :
    0 < disc x y := by
  have h : 0 ≤ d - 191 / 100 := by linarith
  have hp : 0 < d ^ 2 - 1 := by nlinarith
  have h₁ : 0 ≤ (d - 191 / 100) ^ 2 := sq_nonneg _
  have h₂ := pow_nonneg h 3
  have h₃ := pow_nonneg h 4
  apply disc_pos
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hx, h, h₁, h₂, h₃]
  · apply le_of_mul_le_mul_left _ hp
    have ht : 0 ≤ d ^ 3 + 2 * d ^ 2 - 1 := by linarith only [h, h₁, h₂]
    linarith only [hx, mul_nonneg (sub_nonneg.mpr hd') ht]
  · apply le_of_mul_le_mul_left _ hp
    have ht : 0 ≤ d ^ 4 - 3 * d ^ 2 + 1 + d := by linarith only [h, h₁, h₂, h₃]
    linarith only [hy, hm, h, h₁, h₂, h₃, mul_le_mul_of_nonneg_right sqrt_three_lb ht]

/-- Necessary spectral data from the Jones trace of a closed four-braid with
odd writhe w at t = exp(2iθ), if its Jones value there is 1. All eigenvalues
are scaled by exp(-iwθ), and u is minus that phase. -/
def FourTrace (w : ℕ) (θ : ℝ) : Prop :=
  let d := 2 * cos θ
  let u := Complex.exp (((π - w * θ : ℝ) : ℂ) * Complex.I)
  ∃ a b c r s : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖r‖ = 1 ∧ ‖s‖ = 1 ∧
    a * b * c = u ∧ r * s = -1 ∧
    ((d ^ 2 - 1 : ℝ) : ℂ) * (a + b + c) + (r + s) =
      d * u ^ 2 + ((d ^ 4 - 3 * d ^ 2 + 1 : ℝ) : ℂ) * u

/-- Under the four-braid trace formula and unitarity, Jones value 1 forces
absolute writhe at most five. Apply this to the mirror if the writhe is negative. -/
theorem four_braid_writhe (w : ℕ) (odd : Odd w)
    (trace : ∀ θ : ℝ, 0 < θ → θ < π / 4 → FourTrace w θ) : w ≤ 5 := by
  by_contra! h
  have hw : (7 : ℝ) ≤ w := by
    obtain ⟨n, hn⟩ := odd
    exact_mod_cast (show 7 ≤ w by omega)
  let θ := 2 * π / (3 * w)
  have hp : 0 < θ := by
    have : 0 < (w : ℝ) := by linarith
    unfold θ
    positivity
  have ht : θ ≤ 3 / 10 := by
    unfold θ
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * w)]
    linarith [pi_lt_d2]
  have angle : π - w * θ = π / 3 := by
    have hn : (w : ℝ) ≠ 0 := by linarith
    unfold θ
    field_simp
    ring
  have hd : 191 / 100 ≤ 2 * cos θ := by
    nlinarith only [hp, ht, one_sub_sq_div_two_le_cos (x := θ)]
  obtain ⟨a, b, c, r, s, ha, hb, hc, hr, hs, abc, rs, eq⟩ :=
    trace θ hp (by linarith [pi_gt_three])
  set u := Complex.exp (((π - w * θ : ℝ) : ℂ) * Complex.I)
  have ur : u.re = 1 / 2 := by rw [Complex.exp_ofReal_mul_I_re, angle, cos_pi_div_three]
  have ui : u.im = √3 / 2 := by rw [Complex.exp_ofReal_mul_I_im, angle, sin_pi_div_three]
  have hn := unit_disc ha hb hc rfl abc ur ui
  obtain ⟨zero, bound⟩ := pair_trace hr hs rs
  set z := a + b + c
  have hx := congrArg Complex.re eq
  have hy := congrArg Complex.im eq
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two,
    Complex.ofReal_re, Complex.ofReal_im, ur, ui, zero] at hx hy
  rw [Complex.add_im] at bound
  apply (not_lt_of_ge hn)
  apply trace_bounds hd (by linarith [cos_le_one θ]) bound
  · linarith only [hx, congrArg (fun v : ℝ ↦ (2 * cos θ) * v)
      (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))]
  · linarith only [hy]

end FourBraid

end LittleGrasshopper.Jones
