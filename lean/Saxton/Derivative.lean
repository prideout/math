import Saxton.Raise

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

omit [DecidableEq I] [DecidableEq J] in
theorem col_deriv {i : I} (hi : i ∈ R) (c : I → J → K) (j : J) :
    pderiv i (col c R j) = C (c i j) := by
  classical
  rw [col,map_sum,sum_eq_single_of_mem _ hi]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro k _ hk;rw [pderiv_C_mul,pderiv_X_of_ne hk,mul_zero]

omit [DecidableEq I] in
theorem diff_product {i : I} (hi : i ∈ R) (c : I → J → K) (B : Finset J) :
    pderiv i (product c R B) = ∑ j ∈ B, C (c i j) * product c R (B.erase j) := by
  induction B using Finset.induction_on with
  | empty => simp [product]
  | @insert j B hj ih =>
    have he : product c R (insert j B) = col c R j * product c R B := prod_insert hj
    rw [he,pderiv_mul,col_deriv hi,ih,mul_sum,sum_insert hj,erase_insert hj]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have hlj : l ≠ j := by rintro rfl;contradiction
    rw [erase_insert_of_ne hlj.symm,product,product,prod_insert (by simpa [Ne.symm hlj] using hj)]
    ring

omit [DecidableEq I] in
theorem derivative_id {i : I} (hi : i ∈ R) (c : I → J → K) (B : Finset J) (d : I →₀ ℕ) :
    (product c R B).coeff (d+Finsupp.single i 1) * (↑(d i)+1) =
    ∑ j ∈ B, c i j * (product c R (B.erase j)).coeff d := by
  rw [← coeff_pderiv,diff_product hi,coeff_sum]
  exact sum_congr rfl fun j _ => coeff_C_mul _ _ _

def Vanishes (c : I → J → K) (R : Finset I) (D : Finset J) (n : ℕ) (d : I →₀ ℕ) :=
  ∀ B ⊆ D, B.card = n → (product c R B).coeff d = 0

omit [DecidableEq I] in
theorem Vanishes.raise [CharZero K] {i : I} (hi : i ∈ R) {n : ℕ} {d : I →₀ ℕ}
    (h : Vanishes c R D n d) : Vanishes c R D (n+1) (d+Finsupp.single i 1) := by
  intro B hb he
  have hh := derivative_id hi c B d
  rw [sum_eq_zero (fun j hj => by
    rw [h _ ((erase_subset j B).trans hb) (by rw [card_erase_of_mem hj,he];omega),mul_zero])] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast Nat.succ_ne_zero (d i))

end
end Saxton
