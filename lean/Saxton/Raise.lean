import Saxton.Core

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def Spans (c : I → J → K) (R : Finset I) (B : Finset J) :=
  ∀ i ∈ R, ∃ u : J → K, ∑ j ∈ B, C (u j) * col c R j = X i

def Sufficient (c : I → J → K) (R : Finset I) (D : Finset J) (q : ℕ) :=
  ∀ B ⊆ D, q ≤ B.card → Spans c R B

def lower (a : I → ℕ) (i : I) := fun k => if i = k then a i - 1 else a k

omit [DecidableEq J] in
theorem lower_budget {i : I} (hi : i ∈ R) (ha : 0 < a i) :
    budget (lower a i) R + 1 = budget a R := by
  rw [budget,budget,← add_sum_erase _ _ hi,← add_sum_erase _ a hi]
  have hs : ∑ j ∈ R.erase i, lower a i j = ∑ j ∈ R.erase i, a j :=
    sum_congr rfl fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1)
  rw [hs,lower,ite_eq_left rfl]
  omega

omit [DecidableEq J] in
theorem lower_target {i : I} (hi : i ∈ R) (ha : 0 < a i) :
    target a R = Finsupp.single i 1 + target (lower a i) R := by
  ext l
  rcases eq_or_ne i l with rfl|h
  · simp [target_apply,hi,lower];omega
  · simp [target_apply,lower,h]

theorem insert_weight {i : I} (hi : i ∈ R) (ha : 0 < a i)
    (hw : weight c (lower a i) R B ≠ 0) (hsp : Spans c R (D \ B)) :
    ∃ j ∈ D \ B, weight c a R (insert j B) ≠ 0 := by
  obtain ⟨u,hu⟩ := hsp i hi
  by_contra! hn
  apply hw
  rw [weight,← coeff_X_mul _ i,← lower_target hi ha,← hu,sum_mul,coeff_sum]
  refine sum_eq_zero fun j hj => ?_
  rw [mul_assoc,coeff_C_mul]
  have hh := hn j hj
  rw [weight,product,prod_insert (mem_sdiff.mp hj).2] at hh
  rw [product,hh,mul_zero]

end
end Saxton
