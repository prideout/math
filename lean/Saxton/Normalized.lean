import Saxton.ExtraOrder

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

theorem miss_axis (hi : i ∉ L) (f : Ω K (I →₀ K)) (t : Pt K (I →₀ K)) :
    wedge (unitAt K i) f t (dirs K L) = 0 := by
  induction L generalizing f with
  | nil => rfl
  | cons j L ih =>
    simp only [List.mem_cons, not_or] at hi
    obtain ⟨hne,ha⟩ := hi
    rw [show dirs K (j::L) = dir K j :: dirs K L from rfl,wedge_cons,
      dir_unit,ite_eq_right hne,ih ha,zero_mul,sub_zero]

theorem normalized (hn : L.Nodup) (t : Pt K (I →₀ K)) :
    volume (axes K L) t (dirs K L) = 1 := by
  induction L with
  | nil => simp [axes,dirs,volume,un]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    rw [axes_cons,volume,show dirs K (i::L) = dir K i :: dirs K L from rfl,wedge_cons,
      dir_unit,ite_eq_left rfl,ih hL,miss_axis hi,sub_zero,one_mul]

theorem interior_eval (hn : (i::L).Nodup) (y : I → K) :
    interior LinearMap.id (volume (axes K (i::L))) (atPoint y) (dirs K L) =
      eval y (X i) := by
  obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
  rw [axes_cons,volume,int_wedge,Pi.sub_apply,Pi.sub_apply,miss_axis hi,tens_apply,
    LinearMap.id_apply,normalized hL,unit_eq,eval_X,sub_zero,mul_one]

theorem through_stock (P : (I →₀ K) →ₗ[K] (I →₀ K)) (A : List (I →₀ K)) (f : Ω K (I →₀ K)) :
    interior P (stock A f) = stock A (interior P f) := by
  induction A with
  | nil => rfl
  | cons i A ih => rw [stock_cons,int_tens,ih,stock_cons]

theorem initial_one [Infinite K] (hn : (i::L).Nodup) (A : List I) :
    (readPoly (dirs K L) (central (axes K (i::L)) (axes K A))).coeff
      (meter A + Finsupp.single i 1) = 1 := by
  rw [central,through_stock,stock_coeff _ _ _ _ (interior_eval hn),coeff_X,ite_eq_left rfl]

end
end Saxton.Log
