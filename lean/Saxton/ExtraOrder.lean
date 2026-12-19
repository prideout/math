import Saxton.Central
import Saxton.Exact

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

theorem removed_volume (h : unitAt K i ∉ F) (L : List I) :
    Fit F ((axes K L).length - 1) ((axes K L).length - 1) (occ F (axes K L))
      (remove (dir K i) (volume (axes K L))) := by
  induction L with
  | nil =>
    rw [show axes K ([]:List I) = [] from rfl,volume,rem_un]
    exact .zero
  | cons j L ih =>
    rw [axes_cons,List.length_cons,Nat.succ_sub_one,volume,rem_wedge,occ_cons]
    apply Fit.sub
    · by_cases he : j = i
      · subst j
        rw [wt_out h,zero_add]
        exact .scale _ (volume_fit _ _)
      rw [dir_unit,ite_eq_right he,zero_smul];exact .zero
    cases L with
    | nil =>
      rw [show axes K ([]:List I) = [] from rfl,volume,rem_un,map_zero]
      exact .zero
    | cons j' L =>
      rw [axes_cons,List.length_cons,Nat.succ_sub_one] at ih
      rw [axes_cons,List.length_cons]
      exact Fit.out _ ih

theorem volume_extra {x : I →₀ K} (h : unitAt K i ∉ F)
    (hx : x ∈ F) (hn : dir K i x ≠ 0) (hl : i ∈ L)
    (he : wedge x (volume (axes K L)) = (0:Ω K (I →₀ K))) :
    Fit F (axes K L).length (axes K L).length (occ F (axes K L)+1)
      (volume (axes K L)) := by
  have heq := congrArg (remove (dir K i)) he
  rw [rem_wedge,map_zero,sub_eq_zero] at heq
  have hh := Fit.out x (removed_volume h L)
  have hc : 1 ≤ (axes K L).length := List.length_pos_of_mem (List.mem_map_of_mem (f:=unitAt K) hl)
  rw [Nat.sub_add_cancel hc,wt_mem hx,add_comm,← heq] at hh
  simpa only [inv_smul_smul₀ hn] using Fit.scale (dir K i x)⁻¹ hh
end
end Saxton.Log
