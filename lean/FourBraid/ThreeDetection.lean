/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.ThreeTrace

/-!
# One Jones derivative detects the unknot through braid index three

Apply the weight j(j-1) to the two diagonal terms. In the equality cases
we exhibit the Markov moves to the trivial one-strand braid.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

open LaurentPolynomial LaurentTrace Word

namespace Three

variable {V : Braid → L}

def S (m : ℤ) : ℤ := 2 * (m ^ 2 - m + 1)

theorem S_pos (m : ℤ) : 0 < S m := by
  have h := D_nonneg m
  unfold D at h
  unfold S
  nlinarith

theorem second_three (hV : IsJones V) {w : W} {m : ℤ} (hw : exp w = 2 * m) :
    jonesSecond (V ⟨2, w⟩) =
      -(paritySign m * S m) + jonesSecond (mon m * (B₃ w).trace) := by
  rw [three hV hw, show T (2 * m) = mon m from rfl,
    show (T 2 : L) = mon 1 from rfl, show (T (-2) : L) = mon (-1) from rfl,
    mul_add, mul_add, map_add, map_add, mon_mul, mon_mul, second_mon, second_mon,
    sign_add, sign_add, sign_neg, sign_one]
  unfold S D
  ring

theorem two_crossings (s t : Bool) :
    MarkovEquiv ⟨2, [(0,s),(1,t)]⟩ unknot :=
  .symm _ _ (.trans _ _ _ (.rel _ _ (.stabilize ([] : Word 0) s))
    (.rel _ _ (.stabilize [(0,s)] t)))

theorem two_reverse (s t : Bool) :
    MarkovEquiv ⟨2, [(1,t),(0,s)]⟩ unknot :=
  .trans _ _ _ (rotate [(1,t)] [(0,s)]) (two_crossings s t)

/-- The torus-knot case yields |m| = 1. -/
theorem detect_periodic (hV : IsJones V) (k : ℤ) (s : Bool)
    (hv : jonesSecond (V ⟨2, power full k ++ turn s⟩) = 0) :
    MarkovEquiv ⟨2, power full k ++ turn s⟩ unknot := by
  let m := 3 * k + (if s then 1 else -1)
  have hw : exp (power full k ++ turn s) = 2 * m := (periodic k s).1
  have ht : (B₃ (power full k ++ turn s)).trace = -mon m := (periodic k s).2
  rw [second_three hV hw, ht, mul_neg, map_neg, mon_mul, second_mon,
    sign_add m m, sign_sq, one_mul] at hv
  have hs := S_pos m
  have hm : m ^ 2 ≤ 1 := by
    rcases sign_cases m with he | he <;> rw [he] at hv <;> unfold S D at * <;> nlinarith
  have hm' : -1 ≤ m ∧ m ≤ 1 := by
    constructor <;> nlinarith
  have e : k = 0 := by unfold m at hm'; split at hm' <;> omega
  subst k
  cases s
  · exact two_reverse false false
  · exact two_crossings true true

/-- If the diagonal contributions cancel against S, both signs of the writhe
give the same bound. -/
theorem diagonal_bound {m j p q : ℤ} {a : L} (ha : Positive a)
    (e : -(paritySign m * S m) +
      jonesSecond (mon j * (posMon p + posMon q + a)) = 0) :
    D (j + p) + D (j + q) ≤ S m := by
  rw [mul_add, mul_add, map_add, map_add, second_pos, second_pos] at e
  have h := ha.second j
  have hs := S_pos m
  rcases sign_cases j with hj | hj <;> rw [hj] at e h <;>
    rcases sign_cases m with hm | hm <;> rw [hm] at e <;> linarith

theorem tight {m k p q l : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hl : 0 < l) (hc : p + q = 2 * l) (hw : 6 * k + (p - q) = 2 * m)
    (hd : D (m + 3 * k + p) + D (m + 3 * k + -q) ≤ S m) :
    k = 0 ∧ p = 1 ∧ q = 1 := by
  rw [show m + 3 * k + p = 2 * m + l by omega, show m + 3 * k + -q = 2 * m - l by omega] at hd
  unfold S D at hd
  have hl' : l ≥ 1 := hl
  have he : l ^ 2 ≥ 1 := by nlinarith
  have h₁ : m = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · nlinarith [sq_nonneg m]
    · have : m ≥ 1 := h
      nlinarith
  have h₂ : l = 1 := by nlinarith
  omega

theorem short_word (v : List Bool) (hp : (v.count true : ℤ) = 1)
    (hq : (v.count false : ℤ) = 1) : MarkovEquiv ⟨2, letters v⟩ unknot := by
  have len : v.length = 2 := by have := letter_counts v; omega
  match v with
  | [true, false] => exact two_crossings true false
  | [false, true] => exact two_reverse true false
  | [true, true] => contradiction
  | [false, false] => contradiction
  | [] | [_] | _ :: _ :: _ :: _ => simp at len

theorem detect_letters (hV : IsJones V) (k : ℤ) (v : List Bool) (hv : v ≠ [])
    (he : Even v.length) (hd : jonesSecond (V ⟨2, power full k ++ letters v⟩) = 0) :
    MarkovEquiv ⟨2, power full k ++ letters v⟩ unknot := by
  obtain ⟨b, hb⟩ := he
  have hpos : 0 < (b : ℤ) := by have := List.length_pos_iff.mpr hv; omega
  let p : ℤ := v.count true
  let q : ℤ := v.count false
  have hc : p + q = 2 * (b : ℤ) := by
    unfold p q
    have := letter_counts v
    omega
  let m := 3 * k + p - b
  have hw : 6 * k + (p - q) = 2 * m := by unfold m; omega
  have hw' : exp (power full k ++ letters v) = 2 * m := by
    rw [exp_append, exp_power, exp_full, exp_letters, mul_comm k]
    exact hw
  obtain ⟨a, ha, h⟩ := trace_letters v
  rw [second_three hV hw', trace_full, h, ← mul_assoc, mon_mul] at hd
  obtain ⟨rfl, hp, hq⟩ := tight (Int.natCast_nonneg _) (Int.natCast_nonneg _) hpos hc hw
    (diagonal_bound ha hd)
  exact short_word v hp hq

theorem detect (hV : IsJones V) (w : W) (hk : IsKnot ⟨2, w⟩)
    (hv : jonesSecond (V ⟨2, w⟩) = 0) : MarkovEquiv ⟨2, w⟩ unknot := by
  rcases normal w hk with ⟨k, s, hm⟩ | ⟨k, v, hv', he, hm⟩
  · rw [IsSkeinInvariant.markov hV _ _ hm] at hv
    exact .trans _ _ _ hm (detect_periodic hV k s hv)
  · rw [IsSkeinInvariant.markov hV _ _ hm] at hv
    exact .trans _ _ _ hm (detect_letters hV k v hv' he hv)

theorem reduce (hV : IsJones V) (k : ℕ) : ∀ (n : ℕ) (w : Word n), n + k = 2 →
    IsKnot ⟨n, w⟩ → jonesSecond (V ⟨n, w⟩) = 0 → MarkovEquiv ⟨n, w⟩ unknot := by
  induction k with
  | zero =>
    intro n w e
    obtain rfl : n = 2 := by omega
    exact detect hV w
  | succ k ih =>
    intro n w e hk hd
    exact .trans _ _ _ (.rel _ _ (.stabilize w true))
      (ih (n + 1) _ (by omega) (hk.stabilize true) (by rw [IsSkeinInvariant.stab hV, hd]))

end Three

/-- Theorem 1, detection on three strands. -/
theorem secondDetectsOnThreeBraids {V : Braid → LaurentPolynomial ℤ} (hV : IsJones V)
    {b : Braid} (hb : b.1 ≤ 2) (hk : IsKnot b) :
    jonesSecond (V b) = 0 ↔ MarkovEquiv b unknot := by
  obtain ⟨n, w⟩ := b
  change n ≤ 2 at hb
  refine ⟨Three.reduce hV (2 - n) n w (by omega) hk, fun he ↦ ?_⟩
  rw [IsSkeinInvariant.markov hV _ _ he, IsSkeinInvariant.unknot hV, second_one]

end LittleGrasshopper.FourBraid
