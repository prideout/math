/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Second

/-!
# Three-strand Burau traces in the two normal forms

The central factor acts by a monomial. In the nonperiodic case, keeping the
two paths that stay on the diagonal leaves a positive remainder in u = -t.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid.Three

open LaurentPolynomial LaurentTrace Word

noncomputable section

theorem B₃_inv (u : W) {R : Mat 2} (he : R * B₃ u = 1) : B₃ (back u) = R := by
  have hb : B₃ u * B₃ (back u) = 1 := by
    rw [B₃, B₃, show addStrand (back u) = back (addStrand u) by
      simp [addStrand, back, List.map_reverse, Function.comp_def]]
    exact B_back _
  rw [← one_mul (B₃ (back u)), ← he, mul_assoc, hb, mul_one]

theorem B₃_rot : B₃ rot = !![0, -mon 1; mon 1, -mon 1] := by
  change burauB (T 2) 0 * (burauB (T 2) 1 * (1 : Mat 2)) = _
  rw [mul_one]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> norm_num [mon, burauB, Matrix.mul_apply, Fin.sum_univ_two]

theorem B₃_rot_inv : B₃ (back rot) = !![-mon (-1), mon (-1); -mon (-1), 0] := by
  apply B₃_inv
  rw [B₃_rot]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mon_mul]

theorem B₃_full : B₃ full = mon 3 • (1 : Mat 2) := by
  rw [full, B₃_append, B₃_append, B₃_rot]
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, mon_mul]

theorem B₃_full_inv : B₃ (back full) = mon (-3) • (1 : Mat 2) := by
  apply B₃_inv
  rw [B₃_full, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mon_mul, neg_add_cancel,
    mon_zero, one_smul, Matrix.one_mul]

theorem B₃_scalar_copies {v : W} {j : ℤ} (h : B₃ v = mon j • (1 : Mat 2)) (n : ℕ) :
    B₃ (copies v n) = mon (j * n) • (1 : Mat 2) := by
  induction n with
  | zero => rw [copies_zero, Nat.cast_zero, mul_zero, mon_zero, one_smul]; rfl
  | succ n ih =>
    rw [copies_succ, B₃_append, ih, h, Matrix.smul_mul, Matrix.one_mul, smul_smul, mon_mul,
      Nat.cast_succ, mul_add, mul_one, add_comm j]

theorem B₃_full_power (k : ℤ) : B₃ (power full k) = mon (3 * k) • (1 : Mat 2) := by
  cases k with
  | ofNat m => exact B₃_scalar_copies B₃_full m
  | negSucc m =>
    rw [power, B₃_scalar_copies B₃_full_inv, Int.negSucc_eq, Nat.cast_succ, mul_neg, neg_mul]

theorem trace_full (k : ℤ) (v : W) :
    (B₃ (power full k ++ v)).trace = mon (3 * k) * (B₃ v).trace := by
  rw [B₃_append, B₃_full_power, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

theorem exp_full : exp full = 6 := rfl

theorem exp_rot : exp rot = 2 := rfl

/-- The two possible orientations of the rotation, up to central powers. -/
def turn (s : Bool) : W := if s then rot else back rot

theorem periodic (k : ℤ) (s : Bool) :
    let m := 3 * k + (if s then 1 else -1)
    exp (power full k ++ turn s) = 2 * m ∧
    (B₃ (power full k ++ turn s)).trace = -mon m := by
  intro m
  constructor
  · rw [exp_append, exp_power, exp_full]
    cases s <;> simp [m, turn, exp_rot] <;> ring
  · rw [trace_full]
    cases s <;> simp [turn, B₃_rot, B₃_rot_inv, Matrix.trace_fin_two, mon_mul, m]

theorem B₃_left : B₃ (lr true) = !![posMon 1, 1; 0, 1] := by
  change burauB (T 2) 0 * (1 : Mat 2) = _
  rw [mul_one, posMon, sign_one, neg_one_smul, mon, mul_one]; rfl

theorem B₃_right : B₃ (lr false) = !![1, 0; 1, posMon (-1)] := by
  change B₃ (back ([(1,true)] : W)) = _
  apply B₃_inv
  change _ * (burauB (T 2) 1 * (1 : Mat 2)) = _
  rw [mul_one, posMon, sign_neg, sign_one, neg_one_smul]
  change !![1,0;1,-mon (-1)] * !![1,0;mon 1,-mon 1] = (1 : Mat 2)
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mon_mul]

/-- Keep the diagonal monomials, recording positivity for the other four entries. -/
theorem diagonal (v : List Bool) :
    ∃ a b d e, Positive a ∧ Positive b ∧ Positive d ∧ Positive e ∧
      B₃ (letters v) = !![posMon (v.count true) + a, b;
        d, posMon (-(v.count false : ℤ)) + e] := by
  induction v with
  | nil =>
    refine ⟨0,0,0,0,.zero,.zero,.zero,.zero,?_⟩
    rw [show B₃ (letters []) = 1 by rfl]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  | cons s v ih =>
    obtain ⟨a,b,d,e,ha,hb,hd,he,h⟩ := ih
    rw [show letters (s :: v) = lr s ++ letters v by rfl, B₃_append, h]
    let p : ℤ := v.count true
    let q : ℤ := -(v.count false : ℤ)
    have hp := Positive.term p
    have hq := Positive.term q
    cases s
    · refine ⟨a,b, (posMon p + a) + posMon (-1) * d, b + posMon (-1) * e, ha, hb,
        .add (hp.add ha) ((Positive.term _).mul hd),
        .add hb ((Positive.term _).mul he), ?_⟩
      rw [B₃_right]
      ext i j : 1
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, p, mul_add, pos_mul, neg_add_rev]
      ring
    · refine ⟨posMon 1 * a + d, posMon 1 * b + (posMon q + e), d, e,
        .add ((Positive.term _).mul ha) hd,
        .add ((Positive.term _).mul hb) (hq.add he), hd, he, ?_⟩
      rw [B₃_left]
      ext i j : 1
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, q, mul_add, pos_mul, add_comm (1 : ℤ)]
      ring

theorem trace_letters (v : List Bool) :
    ∃ a, Positive a ∧ (B₃ (letters v)).trace =
      posMon (v.count true) + posMon (-(v.count false : ℤ)) + a := by
  obtain ⟨a,b,d,e,ha,_,_,he,h⟩ := diagonal v
  refine ⟨a + e, ha.add he, ?_⟩
  rw [h]
  simp [Matrix.trace_fin_two]
  ring

theorem exp_letters (v : List Bool) :
    exp (letters v) = (v.count true : ℤ) - v.count false := by
  induction v with
  | nil => simp [letters]
  | cons s v ih =>
    rw [show letters (s :: v) = lr s ++ letters v by rfl, exp_append, ih]
    cases s <;> simp [show exp (lr false) = -1 by rfl, show exp (lr true) = 1 by rfl] <;> ring

theorem letter_counts (v : List Bool) :
    v.count true + v.count false = v.length := by
  induction v with
  | nil => rfl
  | cons s v ih => cases s <;> simp <;> omega

end
end LittleGrasshopper.FourBraid.Three
