/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Second

/-!
# Iterated commutators with fixed fold

The braid U₀ is a power of X = σ₁σ₃⁻¹. One step conjugates the commutator
[W,U⁻²] by U, where W = σ₂ U σ₂⁻¹. This file records the braid data kept
fixed at every step and the matrices of the letters used in the recursion.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid.Twist

open LaurentPolynomial LaurentTrace Word

noncomputable section

def X : Word 3 := [(0, true), (2, false)]
def middle : Word 3 := [(1, true)]

def conjugate (u : Word 3) := middle ++ u ++ back middle

def step (u : Word 3) :=
  u ++ conjugate u ++ back u ++ back u ++ back (conjugate u) ++ u

def U (m : ℕ) : ℕ → Word 3
  | 0 => copies X m
  | j + 1 => step (U m j)

def closure (m j : ℕ) : Braid := ⟨3, U m j ++ delta⟩

theorem U_exp (m j : ℕ) : exp (U m j) = 0 := by
  cases j with
  | zero => simp [U, show exp X = 0 by rfl]
  | succ j => simp only [U, step, exp_append, exp_back]; ring

theorem U_perm {m : ℕ} (hm : Even m) (j : ℕ) : perm (U m j) = 1 := by
  induction j with
  | zero =>
    obtain ⟨n, hn⟩ := hm
    rw [U, perm_copies, hn, ← two_mul, pow_mul, show perm X ^ 2 = 1 by decide, one_pow]
  | succ j ih => simp [U, step, conjugate, ih]

theorem knot {m : ℕ} (hm : Even m) (j : ℕ) : IsKnot (closure m j) := by
  change ∀ i j', ∃ k : ℕ, (perm (U m j ++ delta) ^ k) i = j'
  rw [perm_append, U_perm hm, one_mul]
  have h : ∀ i j : Fin 4, ∃ k : Fin 4, (perm delta ^ k.val) i = j := by decide
  exact fun i j ↦ (h i j).elim fun k e ↦ ⟨k.val, e⟩

theorem X_fold : B X = 1 := by
  have b := B_back [(0,true)]
  rw [show X = [(0,true)] ++ [(2,false)] from rfl, B, mw_append]
  exact b

@[simp] theorem A_app (u v : Word 3) : A (u ++ v) = A u * A v := mw_append _ _ _
@[simp] theorem B_app (u v : Word 3) : B (u ++ v) = B u * B v := mw_append _ _ _

theorem U_fold (m j : ℕ) : B (U m j) = 1 := by
  induction j with
  | zero =>
    rw [U, show B (copies X m) = B X ^ m from mw_copies _ _ _, X_fold, one_pow]
  | succ j ih =>
    have hi := B_back (U m j)
    rw [ih, one_mul] at hi
    rw [U, step]
    simp only [B_app, ih, hi, one_mul, mul_one, B_back]

abbrev Sq (R : Type*) := Matrix (Fin 3) (Fin 3) R

variable {R : Type*} [CommRing R]

def outer (q r : R) : Sq R := !![q,1,0; 0,1,0; 0,1,r]
def mid (q : R) : Sq R := !![1,0,0; -q,q,1; 0,0,1]
def midInv (r : R) : Sq R := !![1,0,0; 1,r,-r; 0,0,1]

theorem outer_inv {q r : R} (h : q * r = 1) :
    !![r, -r, 0; 0,1,0; 0,-q,q] * outer q r = (1 : Sq R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer, Matrix.mul_apply, Fin.sum_univ_three,
    h, show r * q = 1 from mul_comm r q |>.trans h]

theorem A_X : A X = outer (-T 2) (-T (-2)) := by
  let g : Word 3 := [(0, true)]
  let h : Word 3 := [(2, true)]
  have e : outer (-T 2) (-T (-2)) * A h = A g := by
    change outer (-T 2) (-T (-2)) * (burauA (T 2) 2 * 1) = burauA (T 2) 0 * (1 : Mat 3)
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [outer, burauA, Matrix.mul_apply, Fin.sum_univ_three,
        show (T (-2) * T 2 : L) = 1 from mul_T _ _]
  rw [show X = g ++ back h from rfl, A_app, ← e, mul_assoc, A_back, mul_one]

theorem A_middle : A middle = mid (-T 2) := by
  change burauA (T 2) 1 * (1 : Mat 3) = _
  rw [mul_one, mid, neg_neg]; rfl

theorem A_middle_inv : A (back middle) = midInv (-T (-2)) := by
  have e : midInv (-T (-2)) * A middle = (1 : Mat 3) := by
    rw [A_middle]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [midInv, mid, Matrix.mul_apply, Fin.sum_univ_three,
        show (T (-2) * T 2 : L) = 1 from mul_T _ _]
  rw [← one_mul (A (back middle)), ← e, mul_assoc, A_back, mul_one]

theorem A_delta : A delta = !![0,0,-T 2; T 2,0,-T 2; 0,T 2,-T 2] := by
  change burauA (T 2) 0 * (burauA (T 2) 1 * (burauA (T 2) 2 * (1 : Mat 3))) = _
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [burauA, Matrix.mul_apply, Fin.sum_univ_three]

theorem map_X (f : L →+* R) : f.mapMatrix (A X) = outer (-f (T 2)) (-f (T (-2))) := by
  rw [A_X]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [outer, RingHom.mapMatrix_apply]

theorem map_middle (f : L →+* R) : f.mapMatrix (A middle) = mid (-f (T 2)) := by
  rw [A_middle]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mid, RingHom.mapMatrix_apply]

theorem map_middle_inv (f : L →+* R) :
    f.mapMatrix (A (back middle)) = midInv (-f (T (-2))) := by
  rw [A_middle_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [midInv, RingHom.mapMatrix_apply]

theorem map_outer_inv (f : L →+* R) : f.mapMatrix (A (back X)) =
    !![-f (T (-2)), f (T (-2)), 0; 0, 1, 0; 0, f (T 2), -f (T 2)] := by
  have e := outer_inv (show -f (T 2) * -f (T (-2)) = 1 by
    rw [neg_mul_neg, ← map_mul, mul_T, add_neg_cancel, T_zero, map_one])
  rw [← map_X f, neg_neg, neg_neg] at e
  rw [← one_mul (f.mapMatrix (A (back X))), ← e, mul_assoc, ← map_mul, A_back, map_one, mul_one]

theorem A_conj (u : Word 3) :
    A (conjugate u) = A middle * A u * A (back middle) := by simp only [conjugate, A_app]

theorem back_conj (u : Word 3) : back (conjugate u) = conjugate (back u) := by
  simp [conjugate]

def next (S Ti P Q : Sq R) := P * (S * P * Ti) * Q * Q * (S * Q * Ti) * P
def nextInv (S Ti P Q : Sq R) := Q * (S * P * Ti) * P * P * (S * Q * Ti) * Q

theorem A_step (u : Word 3) :
    A (step u) = next (A middle) (A (back middle)) (A u) (A (back u)) := by
  simp only [step, A_app, back_conj, A_conj, next]

theorem A_back_step (u : Word 3) :
    A (back (step u)) = nextInv (A middle) (A (back middle)) (A u) (A (back u)) := by
  simp only [step, back_append, back_back, A_app, back_conj, A_conj, nextInv, mul_assoc]

end
end LittleGrasshopper.FourBraid.Twist
