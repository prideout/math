import Saxton.Separate

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable {T : Finset I}

omit [DecidableEq J] in
theorem reduce_col (h : Disjoint S T) {j : J} (hc : ∀ i ∈ S, c i j = 0) :
    col c (S ∪ T) j = col c T j := by
  rw [col,sum_union h,sum_eq_zero (fun i hi => by rw [hc i hi,map_zero,zero_mul]),zero_add]
  rfl

theorem reduce_product (h : Disjoint S T) (h' : Disjoint B D)
    (hc : ∀ i ∈ S, ∀ j ∈ D, c i j = 0) :
    product c (S ∪ T) (B ∪ D) = product c (S ∪ T) B * product c T D := by
  rw [product,prod_union h']
  exact congrArg _ (prod_congr rfl fun j hj => reduce_col h (fun i hi => hc i hi j hj))

theorem sep_sum (h : Disjoint S T) (hb : B.card = budget a S) (g : D → T) (c : I → J → K) :
    (∑ f : B → ↥(S ∪ T), if index (fun j => (f j).val) + index (fun j => (g j).val) =
      target a (S ∪ T) then vector c (S ∪ T) B f * vector c T D g else 0)
    = weight c a S B * (if index (fun j => (g j).val) = target a T then vector c T D g else 0) := by
  rw [weight_sum,sum_mul]
  symm
  refine Fintype.sum_of_injective _ (lift_inj (B:=B) (show S ⊆ S ∪ T from subset_union_left)) _ _ ?_ ?_
  · intro f hf
    apply ite_eq_right
    intro he
    exact hf ⟨fun j => ⟨(f j).val,index_mem h f g hb he j⟩,rfl⟩
  · intro f
    simp only [liftRows,hit_equiv h,vector]
    split_ifs <;> simp_all

theorem weight_factor (h : Disjoint S T) (h' : Disjoint B D)
    (hc : ∀ i ∈ S, ∀ j ∈ D, c i j = 0) (hb : B.card = budget a S) :
    weight c a (S ∪ T) (B ∪ D) = weight c a S B * weight c a T D := by
  rw [weight,reduce_product h h' hc,expand,expand,mul_sum,coeff_sum,weight_sum c a T,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp only [sum_mul,coeff_sum,monomial_mul_monomial,coeff_monomial]
  exact sep_sum h hb g c

end
end Saxton
