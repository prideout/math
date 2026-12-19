import Saxton.Affine

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

theorem deg_product (c : I → J → K) (R : Finset I) (B : Finset J) :
    (product c R B).totalDegree ≤ B.card := by
  refine (totalDegree_finsetProd _ _).trans ?_
  apply le_trans _ (show ∑ _ ∈ B, (1:ℕ) ≤ B.card by simp)
  exact sum_le_sum fun j _ => deg_col _ _ _

theorem affine_top [DecidableEq I] (c : I → J → K) (b : I → K) (R : Finset I) (B : Finset J)
    {d : J →₀ ℕ} (hd : d.degree = R.card) :
    (affinePoly c b R B).coeff d = (product (flip c) B R).coeff d := by
  rw [affinePoly,prod_add,coeff_sum,sum_eq_single_of_mem R (mem_powerset_self _)]
  · simp [product]
  intro T ht hn
  apply coeff_eq_zero_of_totalDegree_lt
  change _ < d.degree
  rw [hd]
  refine lt_of_le_of_lt (totalDegree_mul _ _) ?_
  rw [← map_prod,totalDegree_C,Nat.add_zero]
  exact lt_of_le_of_lt (deg_product _ _ _) (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨mem_powerset.mp ht,hn⟩))
end
end Saxton
