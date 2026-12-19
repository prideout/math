import Saxton.Core
import Mathlib.LinearAlgebra.Span.Basic

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
abbrev Pt (K V : Type) [Field K] [AddCommGroup V] [Module K V] := V →ₗ[K] K
abbrev Ω (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Pt K V → List (Pt K V) → K

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def un : Ω K V := fun _ d => if d = [] then 1 else 0

def tens (x : V) : Ω K V →ₗ[K] Ω K V where
  toFun f t d := t x * f t d
  map_add' f g := by ext; simp [mul_add]
  map_smul' a f := by ext; simp;ring

def remove (t : Pt K V) : Ω K V →ₗ[K] Ω K V where
  toFun f u d := f u (t::d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def project (P : V →ₗ[K] V) : Ω K V →ₗ[K] Ω K V where
  toFun f t d := f (t.comp P) (d.map (fun s => s.comp P))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def interior (P : V →ₗ[K] V) : Ω K V →ₗ[K] Ω K V where
  toFun f t d := f t (t.comp P :: d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def wedgeFn (x : V) (t : Pt K V) (f : Ω K V) : List (Pt K V) → K
  | [] => 0
  | a::l => a x * f t l - wedgeFn x t (remove a f) l

def wedge (x : V) : Ω K V →ₗ[K] Ω K V where
  toFun f t := wedgeFn x t f
  map_add' f g := by
    ext t l
    change wedgeFn x t (f+g) l = wedgeFn x t f l + wedgeFn x t g l
    induction l generalizing f g with
    | nil => simp [wedgeFn]
    | cons a l ih => simp only [wedgeFn,map_add,ih,Pi.add_apply];ring
  map_smul' c f := by
    ext t l
    change wedgeFn x t (c • f) l = c * wedgeFn x t f l
    induction l generalizing f with
    | nil => simp [wedgeFn]
    | cons a l ih => simp only [wedgeFn,map_smul,ih,Pi.smul_apply,smul_eq_mul];ring

theorem wedge_nil (x : V) (f : Ω K V) (t : Pt K V) : wedge x f t [] = 0 := rfl

theorem wedge_cons (x : V) (f : Ω K V) (t a : Pt K V) (l : List (Pt K V)) :
    wedge x f t (a::l) = a x * f t l - wedge x (remove a f) t l := rfl

theorem rem_wedge (a : Pt K V) (x : V) (f : Ω K V) :
    remove a (wedge x f) = a x • f - wedge x (remove a f) := rfl

theorem tens_apply (x : V) (f : Ω K V) (t : Pt K V) (l : List (Pt K V)) :
    tens x f t l = t x * f t l := rfl

theorem rem_tens (a : Pt K V) (x : V) (f : Ω K V) :
    remove a (tens x f) = tens x (remove a f) := rfl
end
end Saxton.Log
