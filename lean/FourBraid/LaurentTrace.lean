/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.ThreeWords

/-!
# Integral trace formulas on three and four strands

We work over ℤ[x,x⁻¹], where t = x². Keeping the entries integral makes it
possible to compare them modulo powers of a polynomial, including at t = -1.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

open LaurentPolynomial Word

namespace LaurentTrace

noncomputable section

abbrev L := LaurentPolynomial ℤ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) L

variable {n : ℕ}

/-- The same letters as in `heckeGen`, using the inverse monomial in the Laurent ring. -/
def gen (X : Mat n) (s : Bool) : Mat n :=
  if s then X else (T (-2) : L) • (X - (1 - T 2 : L) • 1)

def mw (X : Fin 3 → Mat n) (u : Word 3) : Mat n :=
  (u.map fun g ↦ gen (X g.1) g.2).prod

abbrev A := mw (burauA (T 2))
abbrev B := mw (burauB (T 2))
abbrev B₃ (u : Word 2) := B (addStrand u)

@[simp] theorem mw_nil (X : Fin 3 → Mat n) : mw X [] = 1 := rfl

@[simp] theorem mw_append (X : Fin 3 → Mat n) (u v : Word 3) :
    mw X (u ++ v) = mw X u * mw X v := by simp [mw]

@[simp] theorem mw_copies (X : Fin 3 → Mat n) (u : Word 3) (m : ℕ) :
    mw X (copies u m) = mw X u ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [copies_succ, mw_append, ih, pow_succ']

@[simp] theorem B₃_append (u v : Word 2) : B₃ (u ++ v) = B₃ u * B₃ v := by
  unfold B₃
  rw [show addStrand (u ++ v) = addStrand u ++ addStrand v by simp [addStrand]]
  exact mw_append _ _ _

theorem mul_T (m n : ℤ) : (T m * T n : L) = T (m + n) := (T_add m n).symm

theorem mul_back {X : Fin 3 → Mat n} (hq : ∀ i,
    X i * X i = (1 - T 2 : L) • X i + (T 2 : L) • 1) (w : Word 3) :
    mw X w * mw X (back w) = 1 := by
  induction w with
  | nil => exact one_mul _
  | cons g w ih =>
    change mw X ([g] ++ w) * mw X (back ([g] ++ w)) = 1
    rw [back_append, mw_append, mw_append, ← mul_assoc, mul_assoc _ (mw X w),
      ih, mul_one]
    obtain ⟨i, b⟩ := g
    cases b <;>
      simp only [back, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
        List.map_nil, Bool.not_true, Bool.not_false, mw, List.prod_cons, List.prod_nil, gen,
        Bool.false_eq_true, ↓reduceIte, mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, hq, add_sub_cancel_left, smul_smul,
        mul_T, neg_add_cancel, T_zero, one_smul]

theorem A_back (u : Word 3) : A u * A (back u) = 1 := by
  refine mul_back ?_ _
  intro i
  fin_cases i <;> ext j k : 1 <;> fin_cases j <;> fin_cases k <;>
    simp [burauA, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem B_back (u : Word 3) : B u * B (back u) = 1 := by
  refine mul_back ?_ _
  intro i
  fin_cases i <;> ext j k : 1 <;> fin_cases j <;> fin_cases k <;>
    simp [burauB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Evaluation at the square root variable. -/
def atX (x : ℝˣ) : L →+* ℝ := eval₂ (Int.castRingHom ℝ) x

@[simp] theorem atX_T (x : ℝˣ) (j : ℤ) : atX x (T j) = (x : ℝ) ^ j := by
  simp [atX, eval₂_T]

theorem ext_at {a b : L} (hab : ∀ x : ℝˣ, 2 ≤ (x : ℝ) → atX x a = atX x b) : a = b := by
  apply sub_eq_zero.mp
  apply eq_zero_of_eval₂_eq_zero _ (S := {x | 2 ≤ (x : ℝ)})
  · let f : ℕ → ℝˣ := fun m ↦ Units.mk0 (m + 2 : ℝ) (by positivity)
    have hf : StrictMono (fun m ↦ (f m : ℝ)) := by
      intro m k h
      change (m : ℝ) + 2 < (k : ℝ) + 2
      gcongr
    exact Set.infinite_of_injective_forall_mem
      (fun i j h ↦ hf.injective (congrArg Units.val h))
      (fun m ↦ show 2 ≤ (m : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) m])
  · intro x hx
    rw [map_sub]
    exact sub_eq_zero.mpr (hab x hx)

theorem map_trace {R : Type*} [CommRing R] (f : L →+* R) (D : Mat n) :
    f D.trace = (f.mapMatrix D).trace := by
  simp [Matrix.trace, map_sum, RingHom.mapMatrix_apply]

theorem mw_eval (x : ℝˣ) (X : Fin 3 → Mat n) (w : Word 3) :
    (atX x).mapMatrix (mw X w) =
      wordMatrix (fun i ↦ (atX x).mapMatrix (X i)) ((x : ℝ)^2) w := by
  simp only [mw, wordMatrix, map_list_prod, List.map_map]
  congr 2
  ext ⟨i, b⟩ j k
  cases b <;> by_cases e : j = k <;>
    simp [gen, heckeGen, RingHom.mapMatrix_apply, e, zpow_neg] <;> ring

theorem A_eval (x : ℝˣ) (w : Word 3) :
    (atX x).mapMatrix (A w) = wordMatrix (burauA ((x : ℝ)^2)) ((x : ℝ)^2) w := by
  rw [A, mw_eval]
  congr 1
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [burauA, RingHom.mapMatrix_apply]

theorem B_eval (x : ℝˣ) (w : Word 3) :
    (atX x).mapMatrix (B w) = wordMatrix (burauB ((x : ℝ)^2)) ((x : ℝ)^2) w := by
  rw [B, mw_eval]
  congr 1
  ext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [burauB, RingHom.mapMatrix_apply]

theorem block (u : Word 2) :
    ∃ b d : L, A (addStrand u) =
      !![B₃ u 0 0, B₃ u 0 1, b; B₃ u 1 0, B₃ u 1 1, d; 0, 0, 1] := by
  induction u with
  | nil => exact ⟨0, 0, by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  | cons g u ih =>
    obtain ⟨r, s, e⟩ := ih
    rw [show g :: u = [g] ++ u by rfl, B₃_append,
      show addStrand ([g] ++ u) = addStrand [g] ++ addStrand u by rfl,
      show A (addStrand [g] ++ addStrand u) = A (addStrand [g]) * A (addStrand u) from
        mw_append _ _ _, e]
    let D := A (addStrand [g]) *
      !![B₃ u 0 0, B₃ u 0 1, r; B₃ u 1 0, B₃ u 1 1, s; 0, 0, 1]
    refine ⟨D 0 2, D 1 2, ?_⟩
    have small (g : Fin 2 × Bool) :
        ∃ p q : L, A (addStrand [g]) =
          !![B₃ [g] 0 0, B₃ [g] 0 1, p; B₃ [g] 1 0, B₃ [g] 1 1, q; 0, 0, 1] := by
      refine ⟨A (addStrand [g]) 0 2, A (addStrand [g]) 1 2, ?_⟩
      obtain ⟨i, b⟩ := g
      fin_cases i <;> cases b <;> ext j k : 1 <;> fin_cases j <;> fin_cases k <;>
        simp only [A, B₃, B, mw, addStrand, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, gen, Bool.false_eq_true, ↓reduceIte, burauA, burauB,
          Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply,
          Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
          show (0 : Fin 2).castSucc = 0 from rfl, show (1 : Fin 2).castSucc = 1 from rfl,
          mul_zero, sub_zero, sub_sub_cancel, mul_T, neg_add_cancel, T_zero]
    obtain ⟨p, q, eq⟩ := small g
    unfold D
    rw [eq]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

def d : L := T 1 + T (-1)

def sumTr (w : Word 3) : L :=
  d ^ 4 - 3 * d ^ 2 + 1 + (d ^ 2 - 1) * (A w).trace + (B w).trace

theorem trace_formula {V : Braid → L} (hV : IsJones V) (w : Word 3) {u : L}
    (hu : ∀ x : ℝˣ, atX x u = (-(x : ℝ)) ^ exp w) :
    -(d * V ⟨3, w⟩) = u * sumTr w := by
  apply ext_at
  intro x hx
  have hz : (x : ℝ) - (x : ℝ)⁻¹ ≠ 0 := by
    have := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < x)
    linarith
  have e := jones_trace x hz (hV.eval x) w
  have hs : atX x (sumTr w) = traceSum (x : ℝ) w := by
    simp only [sumTr, map_add, map_mul, map_sub, map_pow, map_one, map_trace,
      A_eval, B_eval, traceSum]
    rw [show (3 : L) = 1 + 1 + 1 by norm_num, map_add, map_add, map_one]
    norm_num [d]
  rw [map_neg, map_mul, map_mul, hu, hs]
  rw [show atX x d = (x : ℝ) + (x : ℝ)⁻¹ by simp [d]]
  rw [inv_zpow] at e
  rw [← e, exp, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ (neg_ne_zero.mpr x.ne_zero)),
    mul_one]
  rfl

theorem d_ne : d ≠ 0 := by
  intro e
  have h := congrArg (fun p : L ↦ p.coeff 1) e
  norm_num [d] at h

theorem sq_d : d ^ 2 = T 2 + T (-2) + 2 := by
  rw [d, add_sq, T_pow, T_pow, mul_assoc, mul_T]
  norm_num
  ring

theorem split {V : Braid → L} (hV : IsJones V) (w : Word 2) :
    V ⟨3, addStrand w⟩ = -d * V ⟨2, w⟩ := by
  have hn : (T 1 - T (-1) : L) ≠ 0 := by
    intro e
    have h := congrArg (fun p : L ↦ p.coeff 1) e
    norm_num at h
  apply mul_left_cancel₀ hn
  rw [IsSkeinInvariant.split hV, ← mul_assoc (T 1 - T (-1)) (-d)]
  congr 1
  rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  change T (-1) ^ 2 - T 1 ^ 2 = (T 1 - T (-1)) * -(T 1 + T (-1))
  ring

theorem sumTr_free (w : Word 2) :
    sumTr (addStrand w) = d^2 * (T 2 + T (-2) + (B₃ w).trace) := by
  have e : (A (addStrand w)).trace = (B₃ w).trace + 1 := by
    obtain ⟨r, s, he⟩ := block w
    rw [he]
    simp [Matrix.trace_fin_three, Matrix.trace_fin_two]
  rw [sumTr, e, show B (addStrand w) = B₃ w from rfl, eq_sub_of_add_eq sq_d.symm]
  ring

/-- Formula (1) on three strands with even writhe. -/
theorem three {V : Braid → L} (hV : IsJones V) {w : Word 2} {m : ℤ} (hw : exp w = 2 * m) :
    V ⟨2, w⟩ = T (2 * m) * (T 2 + T (-2) + (B₃ w).trace) := by
  have e : exp (addStrand w) = 2 * m := by
    simpa [exp, writhe, addStrand, Function.comp_def] using hw
  have h := trace_formula hV (addStrand w) (u := T (2 * m)) fun x ↦ by
    rw [e, (even_two_mul m).neg_zpow, atX_T]
  rw [split hV, sumTr_free] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 d_ne)
  linear_combination h

def delta : Word 3 := [(0,true),(1,true),(2,true)]

theorem unknot_delta : MarkovEquiv unknot ⟨3, delta⟩ :=
  .trans _ _ _ (.rel _ _ (.stabilize ([] : Word 0) true))
    (.trans _ _ _ (.rel _ _ (.stabilize [(0,true)] true))
      (.rel _ _ (.stabilize [(0,true),(1,true)] true)))

/-- Formula (2), subtracting the value of the unknot with the same fold. -/
theorem difference {V : Braid → L} (hV : IsJones V) {w : Word 3}
    (hw : exp w = 0) (hb : B w = 1) :
    d * (V ⟨3, w ++ delta⟩ - 1) =
      T 3 * (d^2 - 1) * ((A w - 1) * A delta).trace := by
  have eq (v : Word 3) (hv : exp v = 3) :
      -(d * V ⟨3, v⟩) = -T 3 * sumTr v := by
    apply trace_formula hV
    intro x
    rw [hv, map_neg, atX_T]
    norm_num; ring
  have hd : exp delta = 3 := rfl
  have e := eq (w ++ delta) (by rw [exp_append, hw, zero_add, hd])
  have f := eq delta hd
  rw [← IsSkeinInvariant.markov hV _ _ unknot_delta, IsSkeinInvariant.unknot hV] at f
  have a : A (w ++ delta) = A w * A delta := mw_append _ _ _
  have b : B (w ++ delta) = B delta := by
    rw [show B (w ++ delta) = B w * B delta from mw_append _ _ _, hb, one_mul]
  rw [sumTr, a, b] at e
  rw [sumTr] at f
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  linear_combination f - e

end
end LaurentTrace
end LittleGrasshopper.FourBraid
