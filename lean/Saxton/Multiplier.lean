import Saxton.Euler

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

omit [Infinite K] in
theorem Fit.scale_error (h : Fit F N p q f) (hp : Projection F P) (x : V) :
    Fit F (N+1) p (wt F x + q + 1)
      (tens (P x) f - (↑(wt F x):K) • tens x f) := by
  by_cases hx : x ∈ F
  · rw [hp.fixes _ hx,wt_mem hx,Nat.cast_one,one_smul,sub_self];exact .zero
  rw [wt_out hx,Nat.cast_zero,zero_smul,sub_zero]
  exact h.factor _ (by rw [wt_mem (hp.into x)];omega)

omit [Infinite K] in
theorem Fit.wedge_error (h : Fit F N p q f) (hp : Projection F P) (x : V) :
    Fit F (N+1) (p+1) (wt F x + q + 1)
      (wedge (P x) f - (↑(wt F x):K) • wedge x f) := by
  by_cases hx : x ∈ F
  · rw [hp.fixes _ hx,wt_mem hx,Nat.cast_one,one_smul,sub_self];exact .zero
  rw [wt_out hx,Nat.cast_zero,zero_smul,sub_zero]
  exact h.differential _ (by rw [wt_mem (hp.into x)];omega)

theorem Fit.euler_error (hp : Projection F P) (h : Fit F N p q f) :
    Fit F N p (q+1) (euler P f - (↑q:K) • f) := by
  induction h with
  | unit =>
    rw [euler_def,int_un,exterior_un,map_zero,map_zero,add_zero,Nat.cast_zero,zero_smul,sub_zero]
    exact .zero
  | @times N p q f x h i =>
    rw [euler_tens P _ h.degree,Nat.cast_add,add_smul]
    have hh := (h.scale_error hp x).add (i.factor x (r:=wt F x + q + 1) (by omega))
    rw [map_sub,map_smul] at hh
    convert hh using 1
    abel
  | @out N p q f x h i =>
    rw [euler_wedge P _ h.degree,Nat.cast_add,add_smul]
    have hh := (h.wedge_error hp x).add (i.differential x (r:=wt F x + q + 1) (by omega))
    rw [map_sub,map_smul] at hh
    convert hh using 1
    abel
  | zero => rw [map_zero,smul_zero,sub_zero];exact .zero
  | add _ _ i j =>
    rw [map_add,smul_add]
    convert i.add j using 1
    abel
  | scale c _ i =>
    rw [map_smul,smul_comm _ c,← smul_sub]
    exact .scale _ i
  | @relax N p q r f h he i =>
    rcases lt_or_eq_of_le he with h₀|rfl
    · have hh := i.relax (Nat.succ_le_succ he)
      have ha := hh.add (Fit.scale (↑q:K) (h.relax h₀))
      rw [sub_add_cancel] at ha
      exact ha.sub (.scale _ (h.relax h₀))
    exact i
end
end Saxton.Log
