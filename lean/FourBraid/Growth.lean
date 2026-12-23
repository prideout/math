/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.TwistWords
public import Mathlib.Topology.Instances.Matrix

/-!
# Growth away from the unit circle

At x = 2 (t = 4) the extreme eigenspaces of the outer twists control the
forward and inverse products. Normalizing by the same scalar at each step
leaves a pair of nonzero rank-one limits. The trace against the closing
braid δ detects the first of them.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

open LaurentPolynomial LaurentTrace Word Filter Topology

noncomputable section

/-- Evaluate at t = 4, i.e. x = 2 in the half-power variable. -/
def atFour : L →+* ℝ := atX (Units.mk0 (2 : ℝ) (by norm_num))

namespace Twist

private abbrev M := Sq ℝ

private def P : M := !![1, -(1 / 5), 0; 0,0,0; 0,0,0]
private def Q : M := !![0,0,0; 0,0,0; 0, -(4 / 5), 1]
private def S := mid (-4 : ℝ)
private def Si := midInv (-(1 / 4) : ℝ)

private def mat (u : Word 3) : M := atFour.mapMatrix (A u)

private theorem mat_mid : mat middle = S := by
  rw [mat, map_middle, S]
  norm_num [atFour]

private theorem mat_midInv : mat (back middle) = Si := by
  rw [mat, map_middle_inv, Si]
  norm_num [atFour]

private theorem mat_X : mat X = !![-4,1,0; 0,1,0; 0,1,-(1 / 4)] := by
  rw [mat, map_X, outer]
  norm_num [atFour]

private theorem mat_invX : mat (back X) = !![-(1 / 4),1 / 4,0; 0,1,0; 0,4,-4] := by
  rw [mat, map_outer_inv]
  norm_num [atFour]

private theorem trace_P : (P * mat delta).trace = -(4 / 5) := by
  rw [mat, A_delta]
  norm_num [P, RingHom.mapMatrix_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
    Matrix.mul_apply, atFour]

private theorem vec_zero : (0 : Fin 3 → ℝ) = ![0,0,0] := by
  funext i
  fin_cases i <;> rfl

private theorem product_P : next S Si P Q = (1 / 625 : ℝ) • P := by
  norm_num [next, P, Q, S, Si, mid, midInv, Matrix.mul_fin_three]
  exact vec_zero

private theorem product_Q : nextInv S Si P Q = (256 / 625 : ℝ) • Q := by
  norm_num [nextInv, P, Q, S, Si, mid, midInv, Matrix.mul_fin_three]
  exact vec_zero


private theorem next_smul (a b : ℝ) (D E : M) :
    next S Si (a • D) (b • E) = (a ^ 3 * b ^ 3) • next S Si D E := by
  simp only [next, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

private theorem nextInv_smul (a b : ℝ) (D E : M) :
    nextInv S Si (a • D) (b • E) = (a ^ 3 * b ^ 3) • nextInv S Si D E := by
  simp only [nextInv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  ring

private theorem mat_step (u : Word 3) :
    mat (step u) = next S Si (mat u) (mat (back u)) := by
  rw [← mat_mid, ← mat_midInv]
  simp only [mat, A_step, next, map_mul]

private theorem mat_step_inv (u : Word 3) :
    mat (back (step u)) = nextInv S Si (mat u) (mat (back u)) := by
  rw [← mat_mid, ← mat_midInv]
  simp only [mat, A_back_step, nextInv, map_mul]

/-- The spectral decomposition for both directions of twisting. -/
private theorem eig_pow (D E F : M) (he : D * E = (-4 : ℝ) • E)
    (hf : D * F = (-(1 / 4) : ℝ) • F) (hg : D * (1 - E - F) = 1 - E - F) (m : ℕ) :
    D ^ m = ((-4 : ℝ) ^ m) • E + ((-(1 / 4) : ℝ) ^ m) • F + (1 - E - F) := by
  induction m with
  | zero => simp only [pow_zero, one_smul]; abel
  | succ m ih =>
    rw [pow_succ' D, ih, mul_add, mul_add, hg, Matrix.mul_smul, Matrix.mul_smul,
      he, hf, smul_smul, smul_smul, pow_succ, pow_succ]

private theorem scaled_pow (D E F : M) (he : D * E = (-4 : ℝ) • E)
    (hf : D * F = (-(1 / 4) : ℝ) • F) (hg : D * (1 - E - F) = 1 - E - F)
    {m : ℕ} (hm : Even m) :
    ((1 / 4 : ℝ) ^ m) • D ^ m =
      E + ((1 / 4 : ℝ) ^ m) ^ 2 • F + ((1 / 4 : ℝ) ^ m) • (1 - E - F) := by
  rw [eig_pow D E F he hf hg, hm.neg_pow, hm.neg_pow, smul_add, smul_add,
    smul_smul, smul_smul, ← mul_pow, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_pow, one_smul, sq]


private theorem inv_copies (m : ℕ) :
    mat (back (copies X m)) = mat (back X) ^ m := by
  induction m with
  | zero => simp [mat, A, mw, back]
  | succ m ih =>
    rw [copies_succ, back_append, pow_succ, ← ih]
    simp only [mat, A_app, map_mul]

private def scale (N j k : ℕ) := ((1 / 4 : ℝ) ^ (2 * N * k)) ^ (6 ^ j)

private theorem scale_lim {N : ℕ} (hN : 0 < N) (j : ℕ) :
    Tendsto (scale N j) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 2 * N * k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k (by omega : 0 < 2 * N)) tendsto_id
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  unfold scale
  simpa only [Function.comp_def, zero_pow (show (6 : ℕ) ^ j ≠ 0 by positivity)] using
    (hq.comp h).pow (6 ^ j)

private theorem init_lim {N : ℕ} (hN : 0 < N) (D E F : M) (he : D * E = (-4 : ℝ) • E)
    (hf : D * F = (-(1 / 4) : ℝ) • F) (hg : D * (1 - E - F) = 1 - E - F) :
    Tendsto (fun k => scale N 0 k • D ^ (2 * N * k)) atTop (𝓝 E) := by
  have h := scale_lim hN 0
  have hlim : Tendsto (fun k => E + scale N 0 k ^ 2 • F + scale N 0 k • (1 - E - F))
      atTop (𝓝 E) := by
    simpa using ((tendsto_const_nhds (x := E)).add
      ((h.pow 2).smul (tendsto_const_nhds (x := F)))).add
        (h.smul (tendsto_const_nhds (x := 1 - E - F)))
  refine hlim.congr' (Eventually.of_forall fun k => ?_)
  simp only [scale, pow_zero, pow_one]
  exact (scaled_pow D E F he hf hg ((even_two_mul N).mul_right k)).symm

private theorem lim_X {N : ℕ} (hN : 0 < N) :
    Tendsto (fun k => scale N 0 k • mat (U (2 * N * k) 0)) atTop (𝓝 P) := by
  have e (m : ℕ) : mat (U m 0) = mat X ^ m := by
    simp only [mat, U, A, mw_copies, map_pow]
  simp only [e]
  apply init_lim hN _ _ Q <;> rw [mat_X] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three]

private theorem lim_invX {N : ℕ} (hN : 0 < N) :
    Tendsto (fun k => scale N 0 k • mat (back (U (2 * N * k) 0))) atTop (𝓝 Q) := by
  simp only [U, inv_copies]
  apply init_lim hN _ _ P <;> rw [mat_invX] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three]


private def forward (N j k : ℕ) : M := scale N j k • mat (U (2 * N * k) j)

private def backward (N j k : ℕ) : M := scale N j k • mat (back (U (2 * N * k) j))

private theorem scale_succ (N j k : ℕ) :
    scale N (j + 1) k = scale N j k ^ 3 * scale N j k ^ 3 := by
  rw [← pow_add, show 3 + 3 = 6 from rfl]
  simp only [scale, pow_succ 6, pow_mul]

private theorem forward_succ (N j k : ℕ) :
    forward N (j + 1) k = next S Si (forward N j k) (backward N j k) := by
  rw [forward, scale_succ, U, mat_step, forward, backward, next_smul]

private theorem backward_succ (N j k : ℕ) :
    backward N (j + 1) k = nextInv S Si (forward N j k) (backward N j k) := by
  rw [backward, scale_succ, U, mat_step_inv, forward, backward, nextInv_smul]

private theorem limits {N : ℕ} (hN : 0 < N) (j : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ Tendsto (forward N j) atTop (𝓝 (a • P)) ∧
      Tendsto (backward N j) atTop (𝓝 (b • Q)) := by
  induction j with
  | zero =>
    refine ⟨1, 1, one_pos, one_pos, ?_, ?_⟩
    · rw [one_smul]; exact lim_X hN
    · rw [one_smul]; exact lim_invX hN
  | succ j ih =>
    obtain ⟨a, b, ha, hb, hp, hq⟩ := ih
    refine ⟨a ^ 3 * b ^ 3 * (1 / 625), a ^ 3 * b ^ 3 * (256 / 625),
      by positivity, by positivity, ?_, ?_⟩
    · have cont : Continuous fun p : M × M => next S Si p.1 p.2 := by
        unfold next
        fun_prop
      have h := (cont.tendsto _).comp (hp.prodMk_nhds hq)
      change Tendsto (fun k => next S Si (forward N j k) (backward N j k)) atTop
        (𝓝 (next S Si (a • P) (b • Q))) at h
      simp only [← forward_succ, next_smul, product_P, smul_smul] at h
      exact h
    · have cont : Continuous fun p : M × M => nextInv S Si p.1 p.2 := by
        unfold nextInv
        fun_prop
      have h := (cont.tendsto _).comp (hp.prodMk_nhds hq)
      change Tendsto (fun k => nextInv S Si (forward N j k) (backward N j k)) atTop
        (𝓝 (nextInv S Si (a • P) (b • Q))) at h
      simp only [← backward_succ, nextInv_smul, product_Q, smul_smul] at h
      exact h


private theorem atFour_difference {V : Braid → L} (hV : IsJones V) (m j : ℕ) :
    atFour (V (closure m j)) - 1 =
      84 / 5 * ((mat (U m j) - 1) * mat delta).trace := by
  have h := congrArg atFour (difference hV (U_exp m j) (U_fold m j))
  have hd : atFour d = 5 / 2 := by norm_num [d, atFour]
  have ht : atFour (T 3) = 8 := by norm_num [atFour]
  simp only [map_mul, map_pow, map_sub, map_one, hd, ht, map_trace] at h
  unfold mat closure
  linear_combination (2 / 5) * h

private theorem scaled_difference {V : Braid → L} (hV : IsJones V) (N j k : ℕ) :
    scale N j k * atFour (V (closure (2 * N * k) j)) =
      84 / 5 * ((forward N j k - scale N j k • (1 : M)) * mat delta).trace + scale N j k := by
  rw [forward, ← smul_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← mul_left_comm (scale N j k) (84 / 5 : ℝ), ← atFour_difference hV]
  ring

private theorem nonzero_limit {V : Braid → L} (hV : IsJones V) {N : ℕ} (hN : 0 < N)
    (j : ℕ) : ∃ c : ℝ, c ≠ 0 ∧
      Tendsto (fun k => scale N j k * atFour (V (closure (2 * N * k) j))) atTop (𝓝 c) := by
  obtain ⟨a, _, ha, _, hp, _⟩ := limits hN j
  have hs := scale_lim hN j
  have h := (hp.sub (hs.smul (tendsto_const_nhds (x := (1 : M))))).mul
    (tendsto_const_nhds (x := mat delta))
  have tr := (continuous_id.matrix_trace.tendsto _).comp h
  refine ⟨84 / 5 * (a * (-(4 / 5))), by positivity, ?_⟩
  simp only [scaled_difference hV]
  simpa only [Function.comp_def, id_eq, zero_smul, sub_zero, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, trace_P, add_zero] using (tr.const_mul (84 / 5)).add hs

/-- For each fixed depth the values at t = 4 are unbounded in magnitude. -/
theorem unbounded {V : Braid → L} (hV : IsJones V) {N : ℕ} (hN : 0 < N) (j : ℕ) (C : ℝ) :
    ∃ k : ℕ, C < |atFour (V (closure (2 * N * k) j))| := by
  obtain ⟨c, hc, hlim⟩ := nonzero_limit hV hN j
  by_contra! hC
  apply hc
  apply tendsto_nhds_unique hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (g := fun k => |scale N j k| * C)
  · intro k
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC k) (abs_nonneg _)
  · simpa using ((scale_lim hN j).abs.mul_const C)

end Twist
end
end LittleGrasshopper.FourBraid
