import Saxton.Core
import Mathlib.Combinatorics.Nullstellensatz

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def affinePoly (c : I → J → K) (b : I → K) (R : Finset I) (B : Finset J) :=
  ∏ i ∈ R, (col (flip c) B i + C (b i))

theorem deg_col (c : I → J → K) (R : Finset I) (j : J) :
    (col c R j).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  simp

theorem deg_affine (c : I → J → K) (b : I → K) (R : Finset I) (B : Finset J) :
    (affinePoly c b R B).totalDegree ≤ R.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  apply le_trans _ (show ∑ _ ∈ R, (1:ℕ) ≤ R.card by simp)
  refine sum_le_sum fun i _ => (totalDegree_add _ _).trans ?_
  exact max_le (deg_col _ _ _) (by simp)

theorem deg_target (a : I → ℕ) (R : Finset I) : (target a R).degree = budget a R := by
  simp [target,budget]
end
end Saxton
