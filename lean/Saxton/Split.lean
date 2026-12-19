import Saxton.Factor

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable {T : Finset I}

omit [DecidableEq J] in
theorem budget_sum (a : I → ℕ) (h : Disjoint S T) :
    budget a (S ∪ T) = budget a S + budget a T := sum_union h

theorem split_support (c : I → J → K) (D : Finset J) (S T : Finset I) :
    hits c D (S ∪ T) = hits c D S ∪ hits c (D \ hits c D S) T := by
  ext j
  simp only [in_hits,mem_union,mem_sdiff]
  grind

omit [DecidableEq I] [DecidableEq J] in
theorem restrict (h : Expands c a R D) (hs : S ⊆ R) :
    Expands c a S (hits c D S) := by
  intro T ht hn
  have he : hits c (hits c D S) T = hits c D T := by
    ext j
    simp only [in_hits]
    exact ⟨fun ⟨⟨hj,_⟩,hx⟩ => ⟨hj,hx⟩,fun ⟨hj,x,hx,hn⟩ =>
      ⟨⟨hj,x,ht hx,hn⟩,x,hx,hn⟩⟩
  rw [he];exact h _ (ht.trans hs) hn

theorem residual (h : Expands c a R D) (hs : S ⊆ R)
    (he : budget a S + S.card = (hits c D S).card + 1) :
    Expands c a (R \ S) (D \ hits c D S) := by
  intro T ht hn
  have hu : Disjoint S T := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (ht hj)).2 hi
  have hh := h (S ∪ T) (union_subset hs (ht.trans sdiff_subset)) (hn.mono subset_union_right)
  rw [budget_sum _ hu,card_union_of_disjoint hu,split_support] at hh
  have hc := card_union_le (hits c D S) (hits c (D \ hits c D S) T)
  omega

theorem split_survives (hs : S ⊆ R) (hl : Survives c a S (hits c D S))
    (hr : Survives c a (R \ S) (D \ hits c D S)) : Survives c a R D := by
  obtain ⟨B₁,h₁,b₁,v₁⟩ := hl
  obtain ⟨B₂,h₂,b₂,v₂⟩ := hr
  have hu : S ∪ (R \ S) = R := union_sdiff_of_subset hs
  have hd : Disjoint S (R \ S) := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hb : Disjoint B₁ B₂ := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (h₂ hj)).2 (h₁ hi)
  have hz : ∀ i ∈ S, ∀ j ∈ B₂, c i j = 0 := by
    intro i hi j hj
    obtain ⟨hj',hn⟩ := mem_sdiff.mp (h₂ hj)
    by_contra hh;exact hn (in_hits.mpr ⟨hj',i,hi,hh⟩)
  refine ⟨B₁ ∪ B₂,union_subset (h₁.trans (hits_sub _ _ _)) (h₂.trans sdiff_subset),?_,?_⟩
  · rw [card_union_of_disjoint hb,b₁,b₂,← budget_sum _ hd,hu]
  · have hv := weight_factor hd hb hz b₁
    rw [hu] at hv
    rw [hv];exact mul_ne_zero v₁ v₂

end
end Saxton
