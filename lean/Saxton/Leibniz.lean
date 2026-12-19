import Saxton.Exterior

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

open Polynomial

def PolynomialLines (f : Ω K V) :=
  ∀ (t b : Pt K V) l, ∃ P : K[X], ∀ z : K, P.eval z = f (t + z • b) l

theorem exterior_wedge (x : V) (f : Ω K V) :
    exterior (wedge x f) = -(wedge x (exterior f)) := by
  ext t l
  induction l generalizing f with
  | nil => simp [exterior_nil,wedge_nil]
  | cons a l ih =>
    rw [exterior_cons,along_wedge,rem_wedge,map_sub,map_smul,Pi.neg_apply,Pi.neg_apply,wedge_cons]
    have he : remove a (exterior f) = along a f - exterior (remove a f) := rfl
    rw [he,map_sub]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ih,Pi.neg_apply]
    ring

theorem along_tens (x : V) (a : Pt K V) (h : PolynomialLines f) :
    along a (tens x f) = a x • f + tens x (along a f) := by
  ext t l
  obtain ⟨P,hP⟩ := h t a l
  have he := slope_times (fun z => f (t + z • a) l) (t x) (a x) P hP
  simpa only [along_apply,tens_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    LinearMap.add_apply,LinearMap.smul_apply,zero_smul,add_zero] using he

theorem exterior_tens (x : V) (h : PolynomialLines f) :
    exterior (tens x f) = wedge x f + tens x (exterior f) := by
  ext t l
  induction l generalizing f with
  | nil => simp [wedge_nil,exterior_nil,tens_apply]
  | cons a l ih =>
    have hh : PolynomialLines (remove a f) := fun u b s => h u b (a::s)
    rw [exterior_cons,along_tens _ _ h,rem_tens,ih hh]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,wedge_cons,tens_apply,exterior_cons]
    ring

theorem Fit.exterior (h : Fit F N p q f) :
    Fit F N (p+1) q (Saxton.Log.exterior f) := by
  induction h with
  | unit => rw [exterior_un];exact .zero
  | times x h i =>
    rw [exterior_tens _ h.line]
    exact (Fit.out x h).add (Fit.times x i)
  | out x _ i => rw [exterior_wedge];exact (Fit.out x i).neg
  | zero => rw [map_zero];exact .zero
  | add _ _ i j => rw [map_add];exact i.add j
  | scale c _ i => rw [map_smul];exact .scale _ i
  | relax _ h i => exact i.relax h

theorem Fit.dd (h : Fit F N p q f) : Saxton.Log.exterior (Saxton.Log.exterior f) = 0 := by
  induction h with
  | unit => rw [exterior_un,map_zero]
  | times x h i =>
    rw [exterior_tens _ h.line,map_add,exterior_wedge,exterior_tens _ h.exterior.line,
      i,map_zero,add_zero,neg_add_cancel]
  | out x _ i => rw [exterior_wedge,map_neg,exterior_wedge,i,map_zero,neg_zero,neg_zero]
  | zero => rw [map_zero,map_zero]
  | add _ _ i j => rw [map_add,map_add,i,j,add_zero]
  | scale c _ i => rw [map_smul,map_smul,i,smul_zero]
  | relax _ _ i => exact i
end
end Saxton.Log
