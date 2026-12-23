/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.ThreeDetection

/-!
# Values at roots of unity on two and three strands

At t = -1 the absolute Jones value on a two-braid is the absolute writhe.
On three strands the torus knots T(3, 6Nk + 1) match every value at an Nth
root of unity, but the second derivative at -1 tends to minus infinity.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

open LaurentPolynomial LaurentTrace Word

noncomputable section

/-- Evaluate at t = -1 by setting x = i. -/
def atMinusOne : L →+* ℂ :=
  eval₂ (Int.castRingHom ℂ) (Units.mk0 Complex.I Complex.I_ne_zero)

theorem atMinusOne_T (m : ℤ) : atMinusOne (T (2 * m)) = (-1 : ℂ) ^ m := by
  simp only [atMinusOne, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, zpow_mul]
  norm_num

theorem atMinusOne_t : atMinusOne (T 2) = -1 := by simpa using atMinusOne_T 1

theorem atMinusOne_inv : atMinusOne (T (-2)) = -1 := by
  simpa using atMinusOne_T (-1)

namespace Two

private theorem first (s : Bool) :
    atMinusOne.mapMatrix (B₃ [(0, s)]) = !![1, if s then 1 else -1; 0, 1] := by
  have hp : atMinusOne.mapMatrix (B₃ [(0, true)]) = !![1, 1;0, 1] := by
    rw [show B₃ [(0, true)] = burauB (T 2) 0 * (1 : Mat 2) from rfl]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [burauB, RingHom.mapMatrix_apply, atMinusOne_t]
  cases s
  · change atMinusOne.mapMatrix (B₃ [(0, false)]) = !![1, -1;0, 1]
    have e : B₃ [(0, true)] * B₃ [(0, false)] = 1 :=
      B_back [(0, true)]
    have hi : !![(1 : ℂ), -1;0, 1] * !![1, 1;0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [← one_mul (atMinusOne.mapMatrix _), ← hi, ← hp, mul_assoc, ← map_mul, e,
      map_one, mul_one]
  · exact hp

private theorem last :
    atMinusOne.mapMatrix (B₃ [(1, true)]) = !![1, 0; -1, 1] := by
  change atMinusOne.mapMatrix (burauB (T 2) 1 * (1 : Mat 2)) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [burauB, RingHom.mapMatrix_apply, atMinusOne_t]

private theorem shear (u : Word 1) :
    atMinusOne.mapMatrix (B₃ (addStrand u)) = !![1, (exp u : ℂ); 0, 1] := by
  induction u with
  | nil =>
    change atMinusOne.mapMatrix (1 : Mat 2) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | cons g u ih =>
    obtain ⟨i, s⟩ := g
    obtain rfl := Fin.eq_zero i
    rw [show addStrand ((0, s) :: u) = [(0, s)] ++ addStrand u from rfl]
    rw [B₃_append, map_mul, ih, first, Matrix.mul_fin_two]
    have e : exp ((0, s) :: u) = (if s then 1 else -1) + exp u := by
      simp [exp, writhe]
    rw [e]
    cases s <;> simp [add_comm]

theorem value {V : Braid → L} (hV : IsJones V) (u : Word 1) (hk : IsKnot ⟨1, u⟩) :
    ∃ m : ℤ, exp u + 1 = 2 * m ∧ atMinusOne (V ⟨1, u⟩) = (-1 : ℂ) ^ m * -(exp u : ℂ) := by
  let v := addStrand u ++ [(1, true)]
  obtain ⟨m, hm⟩ := Three.even_exp v (hk.stabilize true)
  rw [← two_mul] at hm
  refine ⟨m, ?_, ?_⟩
  · rw [← hm, show exp v = exp (addStrand u) + 1 from exp_append _ _]
    simp [exp, addStrand, writhe, Function.comp_def]
  · rw [← IsSkeinInvariant.stab hV 1 u true]
    rw [show Fin.last 1 = 1 from rfl]
    rw [three hV hm, map_mul, atMinusOne_T, map_add, map_add, atMinusOne_t,
      atMinusOne_inv, map_trace]
    unfold v
    rw [B₃_append, map_mul, shear, last, Matrix.mul_fin_two, Matrix.trace_fin_two]
    simp
    ring

/-- A word in one generator either has a single sign or has a cancellation. -/
private theorem split_word (s : Bool) (v : Word 1) :
    exp ((0, s) :: v) = (if s then (v.length : ℤ) + 1 else -((v.length : ℤ) + 1)) ∨
      ∃ (a b : Word 1) (t : Bool), (0, s) :: v = a ++ (0, t) :: (0, !t) :: b := by
  induction v generalizing s with
  | nil => left; cases s <;> rfl
  | cons g v ih =>
    obtain ⟨i, t⟩ := g
    obtain rfl := Fin.eq_zero i
    by_cases h : t = s
    · subst t
      rcases ih s with he | ⟨a, b, t, e⟩
      · left
        rw [show exp ((0, s) :: (0, s) :: v) = exp [(0, s)] + exp ((0, s) :: v) from
          exp_append [(0, s)] _, he]
        cases s <;> simp [exp, writhe]
        ring
      · exact .inr ⟨(0, s) :: a, b, t, congrArg (List.cons (0, s)) e⟩
    · obtain rfl : t = !s := by cases t <;> cases s <;> simp_all
      exact .inr ⟨[], v, s, rfl⟩

private theorem untwist (u : Word 1) (he : exp u = 1 ∨ exp u = -1) :
    MarkovEquiv ⟨1, u⟩ unknot := by
  cases hu : u with
  | nil => simp [hu] at he
  | cons g u =>
    rw [hu] at he
    obtain ⟨i, s⟩ := g
    obtain rfl := Fin.eq_zero i
    rcases split_word s u with h | ⟨a, b, t, e⟩
    · have l : u.length = 0 := by split at h <;> omega
      obtain rfl := List.length_eq_zero_iff.mp l
      exact .symm _ _ (.rel _ _ (.stabilize ([] : Word 0) s))
    · rw [e] at he ⊢
      refine .trans _ _ _ (.rel _ _ (.cancel a b 0 t)) (untwist (a ++ b) ?_)
      have e' : exp (a ++ (0, t) :: (0, !t) :: b) = exp (a ++ b) := by
        cases t <;> simp [exp, writhe]
      rwa [e'] at he
termination_by u.length
decreasing_by
  have := congrArg List.length e
  rw [hu]
  simp only [List.length_append, List.length_cons] at *
  omega

end Two

/-- Theorem 1, two strands. -/
theorem valueDetectsOnTwoBraids {V : Braid → LaurentPolynomial ℤ} (hV : IsJones V)
    {b : Braid} (hb : b.1 ≤ 1) (hk : IsKnot b) :
    atMinusOne (V b) = 1 ↔ MarkovEquiv b unknot := by
  refine ⟨fun hv => ?_, fun he => ?_⟩
  · obtain ⟨n, u⟩ := b
    change n ≤ 1 at hb
    interval_cases n
    · cases u with
      | nil => exact .refl _
      | cons g _ => exact Fin.elim0 g.1
    · obtain ⟨m,_, e⟩ := Two.value hV u hk
      apply Two.untwist
      rw [e, neg_one_zpow_eq_ite] at hv
      split at hv
      · right
        rw [one_mul, neg_eq_iff_eq_neg] at hv
        exact_mod_cast hv
      · left
        rw [neg_mul_neg, one_mul] at hv
        exact_mod_cast hv
  · rw [IsSkeinInvariant.markov hV _ _ he, IsSkeinInvariant.unknot hV, map_one]

namespace Three

/-- T(3, 3k+1), with the three strands cyclically permuted. -/
def torus (k : ℕ) : Braid := ⟨2, power full k ++ turn true⟩

theorem torus_knot (k : ℕ) : IsKnot (torus k) := by
  change ∀ i j, ∃ n : ℕ, (perm (power full (k : ℤ) ++ turn true) ^ n) i = j
  rw [perm_append, perm_power, show perm full = 1 by decide, one_zpow, one_mul]
  have h : ∀ i j : Fin 3, ∃ n : Fin 3, (perm (turn true) ^ n.val) i = j := by decide
  exact fun i j => (h i j).elim fun n e => ⟨n.val, e⟩

/-- For m = 3k + 1, we have V − 1 = −(t^(m−1) − 1)(t^(m+1) − 1). -/
theorem torus_factor {V : Braid → L} (hV : IsJones V) (k : ℕ) :
    V (torus k) - 1 = -((T 2 : L) ^ (3 * k) - 1) * (mon (3 * k + 2) - 1) := by
  let m := 3 * (k : ℤ) + 1
  have hw : exp (power full k ++ turn true) = 2 * m := (periodic k true).1
  have ht : (B₃ (power full k ++ turn true)).trace = -mon m := (periodic k true).2
  have hm : (T 2 : L) ^ (3 * k) = mon (3 * k) := by
    rw [T_pow, mon]; push_cast; ring_nf
  rw [torus, three hV hw, ht, hm, show T (2 * m) = mon m from rfl,
    show (T 2 : L) = mon 1 from rfl, show (T (-2) : L) = mon (-1) from rfl]
  have e : mon (3 * k + 2) = mon (3 * k) * mon 1 * mon 1 := by
    rw [mon_mul, mon_mul, add_assoc]; rfl
  rw [e, show mon m = mon (3 * k) * mon 1 from (mon_mul _ _).symm, mul_add, mul_add,
    mul_assoc _ _ (mon (-1)), mon_mul 1 (-1), add_neg_cancel, mon_zero]
  ring

theorem torus_second {V : Braid → L} (hV : IsJones V) (k : ℕ) :
    jonesSecond (V (torus k)) ≤ 2 * (1 - (3 * (k : ℤ) + 1) ^ 2) := by
  let m := 3 * (k : ℤ) + 1
  have hw : exp (power full k ++ turn true) = 2 * m := (periodic k true).1
  have ht : (B₃ (power full k ++ turn true)).trace = -mon m := (periodic k true).2
  rw [torus, second_three hV hw, ht, mul_neg, map_neg, mon_mul, second_mon,
    sign_add m m, sign_sq, one_mul]
  change -(paritySign m * S m) + -D (m + m) ≤ 2 * (1 - m ^ 2)
  have hs := S_pos m
  rcases sign_cases m with e | e <;> rw [e] <;> unfold S D at * <;> linarith

end Three

/-- Theorem 1, failure of every finite list of values on three strands. -/
theorem matchValuesOnThreeBraids {V : Braid → LaurentPolynomial ℤ} (hV : IsJones V)
    (N C : ℕ) (hN : 0 < N) :
    ∃ b : Braid, b.1 = 2 ∧ IsKnot b ∧ V b ≠ 1 ∧
      (T 2 : LaurentPolynomial ℤ) ^ N - 1 ∣ V b - 1 ∧ jonesSecond (V b) < -(C : ℤ) ∧
      ∀ c : Braid, c.1 ≤ 1 → IsKnot c → V b ≠ V c := by
  let k := 2 * N * (C + 1)
  let b := Three.torus k
  have hle : C + 1 ≤ k := Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * N)
  have hd : jonesSecond (V b) < -(C : ℤ) := by
    apply lt_of_le_of_lt (Three.torus_second hV k)
    have : (C : ℤ) + 1 ≤ k := by omega
    nlinarith
  have hv : V b ≠ 1 := by
    intro h
    rw [h, second_one] at hd
    omega
  have div (n : ℕ) (hn : n ∣ 3 * k) : (T 2 : L) ^ n - 1 ∣ V b - 1 := by
    rw [show b = Three.torus k from rfl, Three.torus_factor hV]
    apply dvd_mul_of_dvd_left
    apply dvd_neg.mpr
    obtain ⟨m, e⟩ := hn
    rw [e, pow_mul]
    exact sub_one_dvd_pow_sub_one _ _
  refine ⟨b, rfl, Three.torus_knot k, hv, div N ⟨3 * 2 * (C + 1), by unfold k; ring⟩, hd, ?_⟩
  intro c hc hkc he
  obtain ⟨q, hq⟩ := div 2 ⟨3 * N * (C + 1), by unfold k; ring⟩
  have h : atMinusOne (V c) = 1 := by
    rw [← he, ← sub_eq_zero, ← map_one atMinusOne, ← map_sub, hq, map_mul, map_sub,
      map_one, map_pow, atMinusOne_t]
    norm_num
  have hu := (valueDetectsOnTwoBraids hV hc hkc).mp h
  exact hv (he.trans ((IsSkeinInvariant.markov hV _ _ hu).trans (IsSkeinInvariant.unknot hV)))

end
end LittleGrasshopper.FourBraid
