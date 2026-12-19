import Saxton.Order

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem Fit.factor (x : V) {r : ℕ} (h : Fit F N p q f) (hr : r ≤ wt F x + q) :
    Fit F (N+1) p r (tens x f) := (Fit.times x h).relax hr

theorem Fit.differential (x : V) {r : ℕ} (h : Fit F N p q f) (hr : r ≤ wt F x + q) :
    Fit F (N+1) (p+1) r (wedge x f) := (Fit.out x h).relax hr

theorem Fit.map (h : Fit F N p q f) (hp : ∀ v ∈ F, P v ∈ G) :
    Fit G N p q (project P f) := by
  induction h with
  | unit => rw [project_un];exact .unit
  | times x _ ih =>
    rw [project_tens]
    exact ih.factor _ (Nat.add_le_add_right (wt_mono (hp x)) _)
  | out x _ ih =>
    rw [project_wedge]
    exact ih.differential _ (Nat.add_le_add_right (wt_mono (hp x)) _)
  | zero => rw [map_zero];exact .zero
  | add _ _ i j => rw [map_add];exact i.add j
  | scale c _ i => rw [map_smul];exact .scale c i
  | relax _ le i => exact i.relax le

theorem Degree.map' (P : V →ₗ[K] V) (h : Degree N p f) : Degree N p (project P f) :=
  h.map (by simp)

theorem Fit.none (h : Fit F N p q f) (hp : N < p ∨ N < q) : f = 0 := by
  induction h with
  | unit => omega
  | times x _ ih =>
    have := wt_le F x
    rw [ih (by omega),map_zero]
  | out x _ ih =>
    have := wt_le F x
    rw [ih (by omega),map_zero]
  | zero => rfl
  | add _ _ i j => rw [i hp,j hp,add_zero]
  | scale c _ i => rw [i hp,smul_zero]
  | relax _ le i => exact i (by omega)

theorem Fit.rem_zero (a : Pt K V) (h : Fit F N p q f) (hp : p = 0) :
    remove a f = 0 := by
  induction h with
  | unit => exact rem_un a
  | times x _ ih => rw [rem_tens,ih hp,map_zero]
  | out => omega
  | zero => rw [map_zero]
  | add _ _ i j => rw [map_add,i hp,j hp,add_zero]
  | scale c _ i => rw [map_smul,i hp,smul_zero]
  | relax _ _ i => exact i hp
end
end Saxton.Log
