import Saxton.Form

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem tens_add (x y : V) (f : Ω K V) : tens (x+y) f = tens x f + tens y f := by
  ext t l; simp [tens_apply,add_mul]

theorem tens_smul (a : K) (x : V) (f : Ω K V) : tens (a • x) f = a • tens x f := by
  ext t l; simp [tens_apply,mul_assoc]

theorem wedge_add (x y : V) (f : Ω K V) : wedge (x+y) f = wedge x f + wedge y f := by
  ext t l
  induction l generalizing f with
  | nil => simp [wedge_nil]
  | cons a l ih => simp only [Pi.add_apply,wedge_cons,map_add,ih];ring

theorem wedge_smul (a : K) (x : V) (f : Ω K V) : wedge (a • x) f = a • wedge x f := by
  ext t l
  induction l generalizing f with
  | nil => simp [wedge_nil]
  | cons b l ih =>
    simp only [Pi.smul_apply,wedge_cons,map_smul,ih,smul_eq_mul];ring

theorem tens_zero (f : Ω K V) : tens (0:V) f = 0 := by ext; simp [tens_apply]

theorem wedge_zero (f : Ω K V) : wedge (0:V) f = 0 := by
  simpa using wedge_smul (0:K) (0:V) f

theorem tens_comm (x y : V) (f : Ω K V) :
    tens x (tens y f) = tens y (tens x f) := by
  ext t l; simp only [tens_apply];ring

theorem wedge_tens (x y : V) (f : Ω K V) :
    wedge x (tens y f) = tens y (wedge x f) := by
  ext t l
  induction l generalizing f with
  | nil => simp [wedge_nil,tens_apply]
  | cons a l ih =>
    simp only [wedge_cons,tens_apply,rem_tens]
    have h := ih (remove a f)
    rw [tens_apply] at h
    rw [h];ring

theorem wedge_twice (x : V) (f : Ω K V) : wedge x (wedge x f) = 0 := by
  ext t l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [wedge_cons,rem_wedge,map_sub,map_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ih,Pi.zero_apply]
    ring

theorem wedge_swap (x y : V) (f : Ω K V) :
    wedge x (wedge y f) = -(wedge y (wedge x f)) := by
  have h := wedge_twice (y+x) f
  simpa [wedge_add,map_add,wedge_twice,← eq_neg_iff_add_eq_zero] using h
end
end Saxton.Log
