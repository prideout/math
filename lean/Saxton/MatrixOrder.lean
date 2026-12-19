import Saxton.Counts
import Saxton.Period

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

variable [DecidableEq I]

theorem match_size (h : Tight c a R D) (hi : i ∈ R) (hn : L.Nodup) (hr : L.toFinset = R) :
    (make c R D (lower a i) L).size 0 =
      (axes K L).length + (axes K (copies (lower a i) L)).length := by
  have hl := List.toFinset_card_of_nodup hn
  have ht : budget (lower a i) R = (L.map (lower a i)).sum := by
    rw [budget,← hr,List.sum_toFinset _ hn]
  rw [hr] at hl
  simp only [Arrangement.size,make,List.length_map,Finset.length_toList,zero_mul,add_zero,
    axes,copies_len,← ht,← hl]
  have hb := lower_budget hi (h.pos i hi)
  have hs := h.exact_size
  omega

theorem no_cross (h : Tight c a R D) (hi : i ∈ R) (hn : L.Nodup) (hr : L.toFinset = R)
    (h0 : ∀ j ∈ hits c D (exposed F R), vec c R j ∉ F) :
    occ F (D.toList.map (vec c R)) ≤ mass (baseWt K (lower a i)) F (axes K L) := by
  have hcol := col_bound h0
  have hrow := row_count hn hr F (lower a i)
  have hb := lower_budget hi (h.pos i hi)
  have hs := h.exact_size
  rcases (filter_subset (fun j => unitAt K j ∉ F) R).eq_or_ssubset with he|he
  · change exposed F R = R at he
    rw [he,h.all] at hcol
    omega
  · change exposed F R ⊂ R at he
    rcases (exposed F R).eq_empty_or_nonempty with hE|hE
    · rw [hE,show budget (lower a i) ∅ = 0 by simp [budget],card_empty] at hrow
      omega
    · have ht := h.strict _ he hE
      have hsmall := smaller a i (exposed F R)
      omega

theorem seed_order (h : Tight c a R D) (hi : i ∈ R) (hn : L.Nodup) (hr : L.toFinset = R)
    (F : Submodule K (I →₀ K)) :
    Fit F ((make c R D (lower a i) L).size 0) (L.length-1)
      (min (occ F (D.toList.map (vec c R))) (mass (baseWt K (lower a i)) F (axes K L)+1))
      (seed K (lower a i) L) := by
  rw [match_size h hi hn hr,show L.length = (axes K L).length by simp [axes],seed]
  by_cases hc : ∀ j ∈ hits c D (exposed F R), vec c R j ∉ F
  · refine (central_order (volume_fit F _)).relax ?_
    rw [← base_mass]
    exact le_trans (min_le_left _ _) (no_cross h hi hn hr hc)
  push Not at hc
  obtain ⟨j,hj,hv⟩ := hc
  obtain ⟨l,hl,hx⟩ := (in_hits.mp hj).2
  obtain ⟨hlR,he⟩ := in_exposed.mp hl
  have ha : ∀ i ∈ R, i ∈ L := fun r hr' => List.mem_toFinset.mp (hr.symm ▸ hr')
  have hz : dir K l (vec c R j) ≠ 0 := by rw [coord_vec hlR]; exact hx
  have hvol := volume_extra he hv hz (ha l hlR) (vec_wedge ha c j)
  refine (central_order hvol).relax ?_
  rw [base_mass,add_right_comm (occ F (axes K L)) 1]
  exact min_le_right _ _

theorem walls (h : Tight c a R D) (hi : i ∈ R) (hn : L.Nodup) (hr : L.toFinset = R) :
    let d := make c R D (lower a i) L
    ∀ s, seed K (lower a i) L ∈ d.wall d.initial 0 (L.length-1) s := by
  intro d s
  rw [Arrangement.wall,zero_mul,add_zero,mem_forms]
  exact seed_order h hi hn hr _

end
end Saxton.Log
