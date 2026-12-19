import Saxton.Cut

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem Fit.rem (ha : Adapt x b F) (h : Fit F N p q f) :
    Fit F (N-1) (p-1) (q - wt F x) (remove b f) := by
  induction h with
  | unit => rw [rem_un];exact .zero
  | @times N p q f v hf ih =>
    rw [rem_tens]
    by_cases hn : N = 0
    · by_cases hp : p = 0
      · rw [hf.rem_zero _ hp,map_zero];exact .zero
      rw [hf.none (by omega),map_zero,map_zero];exact .zero
    rw [Nat.succ_sub_one,show N = N-1+1 by omega]
    exact ih.factor v (by omega)
  | @out N p q f v hf ih =>
    rw [rem_wedge,Nat.succ_sub_one,Nat.succ_sub_one]
    apply Fit.sub
    · by_cases hv : b v = 0
      · rw [hv,zero_smul];exact .zero
      exact Fit.scale _ (hf.relax (by have := ha.count hv;omega))
    by_cases hp : p = 0
    · rw [hf.rem_zero _ hp,map_zero];exact .zero
    by_cases hn : N = 0
    · rw [hf.none (by omega),map_zero,map_zero];exact .zero
    have hi := ih.differential v (r:=wt F v + q - wt F x) (by omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ N by omega),Nat.sub_add_cancel (show 1 ≤ p by omega)] at hi
  | zero => rw [map_zero];exact .zero
  | add _ _ i j => rw [map_add];exact i.add j
  | scale c _ i => rw [map_smul];exact .scale c i
  | relax _ le i => exact i.relax (Nat.sub_le_sub_right le _)

def residue (x : V) (b : Pt K V) : Ω K V →ₗ[K] Ω K V :=
  (project (cut x b)).comp (remove b)

theorem residue_def (x : V) (b : Pt K V) (f : Ω K V) :
    residue x b f = project (cut x b) (remove b f) := rfl

theorem Fit.res (ha : Adapt x b F) (h : Fit F N p q f) :
    Fit F (N-1) (p-1) (q - wt F x) (residue x b f) :=
  (Fit.rem ha h).map ha.preserves
end
end Saxton.Log
