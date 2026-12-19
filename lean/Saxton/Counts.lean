import Saxton.Columns

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

def exposed (F : Submodule K (I →₀ K)) (R : Finset I) :=
  R.filter fun i => unitAt K i ∉ F

theorem in_exposed : i ∈ exposed F R ↔ i ∈ R ∧ unitAt K i ∉ F :=
  mem_filter

theorem col_bound (h : ∀ j ∈ hits c D S, vec c R j ∉ F) :
    occ F (D.toList.map (vec c R)) + (hits c D S).card ≤ D.card := by
  let v := fun j => wt F (vec c R j)
  have he : occ F (D.toList.map (vec c R)) = ∑ j ∈ D, v j := by
    simp [occ,Function.comp_def,v]
  let u := fun j => if j ∈ hits c D S then 1 else (0:ℕ)
  have hu : ∑ j ∈ D, u j = (hits c D S).card := by
    simp [u,inter_eq_right.mpr (hits_sub c D S)]
  rw [he,← hu,← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ D, 1 := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ hits c D S
      · simp [u,v,hj,wt_out (h j hj)]
      · simpa [u,hj] using wt_le F (vec c R j)
    _ = _ := by simp

theorem row_count [DecidableEq I] (hn : L.Nodup) (hr : L.toFinset = R)
    (F : Submodule K (I →₀ K)) (b : I → ℕ) :
    mass (baseWt K b) F (axes K L) + (budget b (exposed F R) + (exposed F R).card) =
      budget b R + R.card := by
  let u := fun i => (b i + 1) * wt F (unitAt K i)
  have hu : mass (baseWt K b) F (axes K L) = ∑ i ∈ R, u i := by
    rw [← hr,List.sum_toFinset _ hn]
    simp [mass,axes,Function.comp_def,base_unit,u]
  have ht (S : Finset I) : budget b S + S.card = ∑ i ∈ S, (b i + 1) := by
    simp [budget,sum_add_distrib]
  rw [hu,ht,ht,exposed,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : unitAt K i ∈ F <;> simp [u,wt,hi]

theorem smaller [DecidableEq I] (a : I → ℕ) (i : I) (R : Finset I) :
    budget (lower a i) R ≤ budget a R := by
  refine sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j;simp [lower]
  · simp [lower,h]

end
end Saxton.Log
