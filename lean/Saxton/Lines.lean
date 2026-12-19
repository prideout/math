import Saxton.Filtered
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open Polynomial
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem Fit.line (h : Fit F N p q f) (t b : Pt K V) (l : List (Pt K V)) :
    ∃ P : K[X], ∀ z : K, P.eval z = f (t + z • b) l := by
  induction h generalizing l with
  | unit => exact ⟨C (un t l),fun z => by rw [eval_C];rfl⟩
  | times x _ ih =>
    obtain ⟨P,hP⟩ := ih l
    exact ⟨(C (t x) + X * C (b x))*P,fun z => by simp [hP,tens_apply];exact Or.inl (mul_comm _ _)⟩
  | @out _ _ _ f x hf ih =>
    clear hf
    induction l generalizing f with
    | nil => exact ⟨0,fun z => by simp [wedge_nil]⟩
    | cons a l il =>
      obtain ⟨P,hP⟩ := ih l
      obtain ⟨Q,hQ⟩ := il (f:=remove a f) (fun u => ih (a::u))
      exact ⟨C (a x)*P-Q,fun z => by simp [hP,hQ,wedge_cons]⟩
  | zero => exact ⟨0,fun z => by simp⟩
  | add _ _ i j =>
    obtain ⟨P,hP⟩ := i l
    obtain ⟨Q,hQ⟩ := j l
    exact ⟨P+Q,fun z => by simp [hP,hQ]⟩
  | scale c _ i =>
    obtain ⟨P,hP⟩ := i l
    exact ⟨C c * P,fun z => by simp [hP]⟩
  | relax _ _ i => exact i l

theorem tens_injective [Infinite K] (hb : b x = 1) (hf : Degree N p f)
    (hg : Degree N p g) (he : tens x f = tens x g) : f = g := by
  ext t l
  obtain ⟨P,hP⟩ := hf.line t b l
  obtain ⟨Q,hQ⟩ := hg.line t b l
  have h : (C (t x)+X)*P = (C (t x)+X)*Q := by
    apply Polynomial.funext
    intro z
    have hh := congrFun (congrFun he (t + z • b)) l
    simpa [hP,hQ,tens_apply,hb] using hh
  have hn : (C (t x)+X:K[X]) ≠ 0 := by
    intro hz
    simpa using congrArg (fun p : K[X] => p.coeff 1) hz
  have hh := mul_left_cancel₀ hn h
  simpa [hP,hQ] using congrArg (eval (0:K)) hh

theorem separate (h : x ∉ F) : ∃ b : Pt K V, b x = 1 ∧ ∀ y ∈ F, b y = 0 := by
  have hx : F.mkQ x ≠ 0 := by simpa using h
  obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hx
  exact ⟨b.comp F.mkQ,hb,fun y hy => by rw [LinearMap.comp_apply,show F.mkQ y = 0 by simpa using hy,map_zero]⟩
end
end Saxton.Log
