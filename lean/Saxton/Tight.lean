import Saxton.Split

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

structure Tight (c : I → J → K) (a : I → ℕ) (R : Finset I) (D : Finset J) : Prop where
  size : 2 ≤ R.card
  pos : Positive a R
  all : hits c D R = D
  exact_size : budget a R + R.card = D.card + 1
  strict : ∀ S ⊂ R, S.Nonempty → budget a S + S.card ≤ (hits c D S).card

omit [DecidableEq J] in
theorem singleton (i : I) (h : Expands c a {i} D) : Survives c a {i} D := by
  have hn := h {i} subset_rfl (singleton_nonempty _)
  simp only [budget,sum_singleton,card_singleton,Nat.add_le_add_iff_right] at hn
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq hn
  have he : product c {i} B = C (∏ j ∈ B, c i j) * X i ^ (a i) := by
    simp [product,col,prod_mul_distrib,hb]
  refine ⟨B,hB.trans (hits_sub _ _ _),by simpa [budget] using hb,?_⟩
  rw [weight,he,C_mul_X_pow_eq_monomial]
  simp only [target,sum_singleton,coeff_monomial,ite_true]
  exact prod_ne_zero_iff.mpr fun j hj => by simpa using (in_hits.mp (hB hj)).2

omit [DecidableEq I] in
theorem trim {j : J} (h : ∀ S ⊆ R, S.Nonempty → budget a S + S.card ≤ (hits c D S).card) :
    Expands c a R (D.erase j) := by
  intro S hs hn
  have he : hits c (D.erase j) S = (hits c D S).erase j := by
    ext l;simp only [in_hits,mem_erase];tauto
  rw [he]
  apply (h S hs hn).trans
  rw [card_erase_eq_ite];split <;> omega

omit [DecidableEq I] [DecidableEq J] in
theorem Tight.expands (h : Tight c a R D) : Expands c a R D := by
  intro S hs hn
  rcases eq_or_ne S R with rfl|hne
  · rw [h.all,h.exact_size]
  · exact (h.strict _ (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩) hn).trans (Nat.le_succ _)

end
end Saxton
