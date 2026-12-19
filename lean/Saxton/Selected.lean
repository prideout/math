import Saxton.Repeats
import Saxton.MatrixOrder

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

variable [DecidableEq J] [CharZero K]

theorem selection_zero (h : Tight c a R D) (hn : L.Nodup) (hr : L.toFinset = R)
    (hz : Vanishes c R D (budget a R) (target a R)) (b : I → ℕ) (k : ℕ)
    (M : List (I →₀ K)) (hm : M.Sublist ((make c R D b L).pile k))
    (hl : M.length + (L.length-1) = ((make c R D b L).pile k).length) :
    (factors M).coeff (exponent a L R k) = 0 := by
  rw [layers_pile] at hm hl
  obtain ⟨A,B,rfl,ha,hB⟩ := List.sublist_append_iff.mp hm
  obtain ⟨U,hu,rfl⟩ := List.sublist_map_iff.mp ha
  obtain ⟨V,hv,rfl⟩ := List.sublist_map_iff.mp hB
  obtain ⟨T,ht⟩ := hu.exists_perm_append
  have hrT : ∀ i ∈ T, i ∈ R := by
    intro i hi
    rw [← hr,List.mem_toFinset]
    exact layers_mem L k (ht.mem_iff.mpr (List.mem_append_right _ hi))
  have hvn := hv.nodup (Finset.nodup_toList D)
  have hvD : V.toFinset ⊆ D := fun j hj =>
    Finset.mem_toList.mp (hv.subset (List.mem_toFinset.mp hj))
  have hvlen : V.toFinset.card = budget a R + T.length := by
    have hlen := ht.length_eq
    rw [List.length_append] at hlen
    have hR := List.toFinset_card_of_nodup hn
    rw [hr] at hR
    have hs := h.size
    have he := h.exact_size
    simp only [List.length_append,List.length_map,axes,Finset.length_toList] at hl
    rw [List.toFinset_card_of_nodup hvn]
    omega
  rw [factors_append,layer_split ht,factors_col hvn]
  exact (factors_axis U _ _).trans (raise_list hz hrT V.toFinset hvD hvlen)

theorem impossible (h : Tight c a R D) (hn : L.Nodup) (hr : L.toFinset = R)
    (hz : Vanishes c R D (budget a R) (target a R))
    (hg : Global ((make c R D b L).pile k) (L.length-1) f)
    (l : List (Pt K (I →₀ K))) :
    (readPoly l f).coeff (exponent a L R k) = 0 := by
  have h' := global_zero (m:=exponent a L R k) hg 1 (fun M hm hl => by
    rw [one_mul];exact selection_zero h hn hr hz b k M hm hl) l
  rwa [one_mul] at h'

end
end Saxton.Log
