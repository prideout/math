import Saxton.Core

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def index {L : Type} [Fintype L] (f : L → I) := ∑ j, Finsupp.single (f j) (1:ℕ)

def vector (c : I → J → K) (R : Finset I) (B : Finset J) (f : B → R) :=
  ∏ j : B, c (f j) j

theorem prod_mono {L : Type} (s : Finset L) (d : L → I →₀ ℕ) (w : L → K) :
    ∏ j ∈ s, monomial (d j) (w j) = monomial (∑ j ∈ s, d j) (∏ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [prod_insert hx,sum_insert hx,prod_insert hx,ih,monomial_mul_monomial]

theorem expand [DecidableEq J] (c : I → J → K) (R : Finset I) (B : Finset J) :
    product c R B =
      ∑ f : B → R, monomial (index fun j => (f j).val) (vector c R B f) := by
  classical
  have h (j : J) : col c R j =
      ∑ i : R, monomial (Finsupp.single i.val 1) (c i j) := by
    rw [col,← sum_attach R]
    simp only [C_mul_X_eq_monomial]
    rfl
  rw [product,← prod_attach B]
  simp_rw [h]
  change (∏ j : B, ∑ i : R, monomial (Finsupp.single i.val 1) (c i j)) = _
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun f _ => prod_mono _ _ _

theorem weight_sum [DecidableEq J] [DecidableEq I] (c : I → J → K) (a : I → ℕ) (R : Finset I) (B : Finset J) :
    weight c a R B =
      ∑ f : B → R, if index (fun j => (f j).val) = target a R then vector c R B f else 0 := by
  simp only [weight,expand,coeff_sum,coeff_monomial]

theorem idx_hit [DecidableEq I] {L : Type} [Fintype L] (f : L → I) (S : Finset I) :
    ∑ i ∈ S, index f i = (univ.filter (fun j => f j ∈ S)).card := by
  simp only [index,Finsupp.finsetSum_apply]
  rw [sum_comm]
  simp [Finsupp.single_apply]

theorem idx_zero [DecidableEq I] {L : Type} [Fintype L] (f : L → I) {i : I}
    (h : ∀ j, f j ≠ i) : index f i = 0 := by
  simp [index,Finsupp.finsetSum_apply,h]

end
end Saxton
