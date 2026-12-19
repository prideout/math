import Saxton.Derivative
import Mathlib.Data.Nat.Factorial.Basic

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def rowPowers (c : I → J → K) (a : I → ℕ) (R : Finset I) (D : Finset J) :=
  ∏ i ∈ R, col (flip c) D i ^ a i

def multiplicity (a : I → ℕ) (R : Finset I) : ℕ :=
  ∏ i ∈ R, (a i).factorial

omit [DecidableEq J] in
theorem step_power {i : I} (hi : i ∈ R) (ha : 0 < a i) (c : I → J → K) (D : Finset J) :
    rowPowers c a R D = col (flip c) D i * rowPowers c (lower a i) R D := by
  rw [rowPowers,rowPowers,← mul_prod_erase _ _ hi,
    ← mul_prod_erase R (fun j => col (flip c) D j ^ lower a i j) hi,← mul_assoc]
  congr 1
  · rw [lower,ite_eq_left rfl,← pow_succ',Nat.sub_add_cancel ha]
  · exact prod_congr rfl fun j hj => by rw [lower,ite_eq_right (mem_erase.mp hj).1.symm]

omit [DecidableEq J] in
theorem step_mult {i : I} (hi : i ∈ R) (ha : 0 < a i) :
    multiplicity a R = a i * multiplicity (lower a i) R := by
  rw [multiplicity,multiplicity,← mul_prod_erase _ _ hi,
    ← mul_prod_erase R (fun j => (lower a i j).factorial) hi,← mul_assoc]
  congr 1
  · have he := Nat.factorial_succ (a i - 1)
    rw [Nat.sub_add_cancel ha] at he
    rwa [lower,ite_eq_left rfl]
  · exact prod_congr rfl fun j hj => by rw [lower,ite_eq_right (mem_erase.mp hj).1.symm]

omit [DecidableEq I] in
theorem row_single (hB : B ⊆ D) (c : I → J → K) (i : I) (P : MvPolynomial J K) :
    (col (flip c) D i * P).coeff (target (fun _ => 1) B) =
      ∑ j ∈ B, c i j * P.coeff (target (fun _ => 1) (B.erase j)) := by
  rw [col,sum_mul,coeff_sum,← sum_subset hB]
  · refine sum_congr rfl fun j hj => ?_
    have ht : target (fun _ => 1) B =
        Finsupp.single j 1 + target (fun _ => 1) (B.erase j) := by
      rw [target,← add_sum_erase _ _ hj];rfl
    rw [mul_assoc,coeff_C_mul,ht,coeff_X_mul]
    rfl
  · intro j _ hj
    have hz : j ∉ (target (fun _ => 1) B).support := by
      simp [Finsupp.mem_support_iff,target_apply,hj]
    rw [mul_assoc,coeff_C_mul,coeff_X_mul',ite_eq_right hz,mul_zero]

end
end Saxton
