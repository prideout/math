import Saxton.Logarithmic
import Mathlib.Algebra.MvPolynomial.Funext

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

def unitAt (K : Type) [Field K] (i : I) : I →₀ K := Finsupp.single i 1

def dir (K : Type) [Field K] (i : I) : Pt K (I →₀ K) := Finsupp.lapply i

def atPoint (y : I → K) : Pt K (I →₀ K) := Finsupp.linearCombination K y

def linear (K : Type) [Field K] (I : Type) :
    (I →₀ K) →ₗ[K] MvPolynomial I K := Finsupp.linearCombination K X

@[simp] theorem unit_eq (y : I → K) (i : I) : atPoint y (unitAt K i) = y i := by
  simp [atPoint,unitAt]

@[simp] theorem linear_unit (K : Type) [Field K] (i : I) :
    linear K I (unitAt K i) = X i := by simp [linear,unitAt]

theorem dir_unit [DecidableEq I] (K : Type) [Field K] (i j : I) :
    dir K i (unitAt K j) = if j = i then 1 else 0 := by
  simp [dir,unitAt,Finsupp.single_apply]

theorem unit_ne (K : Type) [Field K] (i : I) : unitAt K i ≠ 0 := by simp [unitAt]

theorem unit_inj (K : Type) [Field K] : Function.Injective (unitAt (I:=I) K) := by
  intro i j h
  have he := congrArg (dir K i) h
  simpa [dir_unit,eq_comm] using he

theorem eval_linear (v : I →₀ K) (y : I → K) :
    eval y (linear K I v) = atPoint y v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x z h₁ h₂ => simp [h₁,h₂]
  | single i c => simp [linear,atPoint,smul_eq_C_mul]

def polyFun (I K : Type) [Field K] :
    MvPolynomial I K →ₗ[K] ((I → K) → K) where
  toFun P y := eval y P
  map_add' _ _ := by ext;simp
  map_smul' a P := by ext;simp [smul_eq_C_mul]

variable [Infinite K]

theorem poly_inv : ∃ u : ((I → K) → K) →ₗ[K] MvPolynomial I K,
    u.comp (polyFun I K) = LinearMap.id := by
  refine LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr ?_)
  intro p q hp
  exact MvPolynomial.funext fun z => congrFun hp z

def readPoly (l : List (Pt K (I →₀ K))) : Ω K (I →₀ K) →ₗ[K] MvPolynomial I K :=
  (Classical.choose poly_inv).comp
    ({ toFun := fun f y => f (atPoint y) l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Ω K (I →₀ K) →ₗ[K] ((I → K) → K))

theorem read_eq (l : List (Pt K (I →₀ K))) (P : MvPolynomial I K)
    (h : ∀ y, f (atPoint y) l = eval y P) : readPoly l f = P := by
  have he := congrArg (fun q : MvPolynomial I K →ₗ[K] MvPolynomial I K => q P)
    (Classical.choose_spec (poly_inv (I:=I) (K:=K)))
  change Classical.choose poly_inv (fun y => f (atPoint y) l) = _
  rw [show (fun y => f (atPoint y) l) = polyFun I K P from _root_.funext h]
  exact he
end
end Saxton.Log
