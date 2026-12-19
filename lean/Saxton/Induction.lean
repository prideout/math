import Saxton.Tight

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

/-- Only strict row inequalities and the smallest possible column count
need be considered. This reduction does not require characteristic zero. -/
theorem of_tight (c : I → J → K) (a : I → ℕ)
    (step : ∀ R D, Tight c a R D → Survives c a R D)
    (R : Finset I) (D : Finset J) (hp : Positive a R) (h : Expands c a R D) :
    Survives c a R D := by
  suffices aux : ∀ n, ∀ (R : Finset I) (D : Finset J), R.card + D.card = n → Positive a R →
      Expands c a R D → Survives c a R D from aux _ R D rfl hp h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R D hsize pos he
    rcases R.eq_empty_or_nonempty with rfl|hn
    · exact empty c a D
    rcases eq_or_ne R.card 1 with hc|hc
    · obtain ⟨i,rfl⟩ := card_eq_one.mp hc
      exact singleton i he
    have hr := he R subset_rfl hn
    have hsub := hits_sub c D R
    have hd := card_le_card hsub
    by_cases hx : hits c D R = D
    case neg =>
      have hh := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hx⟩)
      exact (ih (R.card + (hits c D R).card) (by omega) R _ rfl pos (restrict he subset_rfl)).mono hsub
    by_cases hs : ∀ S ⊂ R, S.Nonempty → budget a S + S.card ≤ (hits c D S).card
    · have hl : 2 ≤ R.card := by have := card_pos.mpr hn;omega
      by_cases eq : budget a R + R.card = D.card + 1
      · exact step _ _ ⟨hl,pos,hx,eq,hs⟩
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.card by omega)
      have ht : Expands c a R (D.erase j) := by
        apply trim
        intro S hS hne
        rcases eq_or_ne S R with rfl|h'
        · rw [hx];omega
        · exact hs S (Finset.ssubset_iff_subset_ne.mpr ⟨hS,h'⟩) hne
      have := card_erase_lt_of_mem hj
      exact (ih (R.card + (D.erase j).card) (by omega) R _ rfl pos ht).mono (erase_subset _ _)
    · push Not at hs
      obtain ⟨S,hS,hne,hlt⟩ := hs
      have hh := he S hS.1 hne
      have hl := card_lt_card hS
      have ht : (R \ S).card < R.card := by
        rw [card_sdiff_of_subset hS.1];have := card_pos.mpr hne;omega
      have hd₁ := card_le_card (hits_sub c D S)
      have hd₂ : (D \ hits c D S).card ≤ D.card := card_le_card sdiff_subset
      exact split_survives hS.1
        (ih (S.card + (hits c D S).card) (by omega) S _ rfl
          (fun i hi => pos i (hS.1 hi)) (restrict he hS.1))
        (ih ((R \ S).card + (D \ hits c D S).card) (by omega) _ _ rfl
          (fun i hi => pos i (sdiff_subset hi)) (residual he hS.1 (by omega)))

end
end Saxton
