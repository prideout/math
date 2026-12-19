import Saxton.Slope

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

def exteriorFn (t : Pt K V) (f : Ω K V) : List (Pt K V) → K
  | [] => 0
  | a::l => along a f t l - exteriorFn t (remove a f) l

def exterior : Ω K V →ₗ[K] Ω K V where
  toFun f t := exteriorFn t f
  map_add' f g := by
    ext t l
    change exteriorFn t (f+g) l = exteriorFn t f l + exteriorFn t g l
    induction l generalizing f g with
    | nil => simp [exteriorFn]
    | cons a l ih => simp only [exteriorFn,map_add,ih,Pi.add_apply];ring
  map_smul' c f := by
    ext t l
    change exteriorFn t (c • f) l = c * exteriorFn t f l
    induction l generalizing f with
    | nil => simp [exteriorFn]
    | cons a l ih => simp only [exteriorFn,map_smul,ih,Pi.smul_apply,smul_eq_mul];ring

theorem exterior_nil (t : Pt K V) (f : Ω K V) : exterior f t [] = 0 := rfl

theorem exterior_cons (t a : Pt K V) (f : Ω K V) (l : List (Pt K V)) :
    exterior f t (a::l) = along a f t l - exterior (remove a f) t l := rfl

theorem along_apply (a : Pt K V) (f : Ω K V) (t : Pt K V) (l : List (Pt K V)) :
    along a f t l = slope K (fun z => f (t+z • a) l) := rfl

theorem exterior_un : exterior (un : Ω K V) = 0 := by
  ext t l
  cases l with
  | nil => rfl
  | cons a l =>
    rw [exterior_cons,rem_un,map_zero,along_apply]
    simp only [un,slope_const,Pi.zero_apply,sub_zero]

theorem rem_along (a b : Pt K V) (f : Ω K V) :
    remove a (along b f) = along b (remove a f) := rfl

theorem along_wedge (x : V) (b : Pt K V) (f : Ω K V) :
    along b (wedge x f) = wedge x (along b f) := by
  ext t l
  induction l generalizing f with
  | nil =>
    rw [along_apply,wedge_nil]
    exact slope_const 0
  | cons a l ih =>
    change along b (remove a (wedge x f)) t l = _
    rw [rem_wedge,map_sub,map_smul,wedge_cons,rem_along]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ih]
end
end Saxton.Log
