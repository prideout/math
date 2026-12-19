import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
/-! Coefficients for the weighted Saxton–Yu problem. A selected set of
columns contributes one linear factor per column in the row variables. -/

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
open scoped Classical
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

/-- The set of columns in D met by at least one row in R. -/
def hits (c : I → J → K) (D : Finset J) (R : Finset I) :=
  D.filter fun j => ∃ i ∈ R, c i j ≠ 0

def budget (a : I → ℕ) (R : Finset I) := ∑ i ∈ R, a i

def Expands (c : I → J → K) (a : I → ℕ) (R : Finset I) (D : Finset J) :=
  ∀ S ⊆ R, S.Nonempty → budget a S + S.card ≤ (hits c D S).card + 1

def Positive (a : I → ℕ) (R : Finset I) := ∀ i ∈ R, 0 < a i

def col (c : I → J → K) (R : Finset I) (j : J) : MvPolynomial I K :=
  ∑ i ∈ R, C (c i j) * X i

def product (c : I → J → K) (R : Finset I) (B : Finset J) :=
  ∏ j ∈ B, col c R j

def target (a : I → ℕ) (R : Finset I) : I →₀ ℕ :=
  ∑ i ∈ R, Finsupp.single i (a i)

def weight (c : I → J → K) (a : I → ℕ) (R : Finset I) (B : Finset J) :=
  (product c R B).coeff (target a R)

def Survives (c : I → J → K) (a : I → ℕ) (R : Finset I) (D : Finset J) :=
  ∃ B ⊆ D, B.card = budget a R ∧ weight c a R B ≠ 0

omit [DecidableEq I] [DecidableEq J] in
theorem in_hits {j : J} : j ∈ hits c D R ↔ j ∈ D ∧ ∃ i ∈ R, c i j ≠ 0 := by
  simp [hits]

omit [DecidableEq I] [DecidableEq J] in
theorem hits_sub (c : I → J → K) (D : Finset J) (R : Finset I) : hits c D R ⊆ D :=
  filter_subset _ _

omit [DecidableEq J] in
theorem target_apply (a : I → ℕ) (R : Finset I) (i : I) :
    target a R i = if i ∈ R then a i else 0 := by
  simp [target,Finsupp.finsetSum_apply,Finsupp.single_apply]

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem empty (c : I → J → K) (a : I → ℕ) (D : Finset J) :
    Survives c a ∅ D :=
  ⟨∅,empty_subset _,by simp [budget],by simp [weight,product,target]⟩

omit [DecidableEq I] [DecidableEq J] in
theorem Survives.mono (h : Survives c a R B) (hs : B ⊆ D) : Survives c a R D := by
  obtain ⟨X,hX,hc,hw⟩ := h
  exact ⟨X,hX.trans hs,hc,hw⟩

end
end Saxton
