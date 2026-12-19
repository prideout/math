import Saxton.Read

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable [Infinite K] {l : List (Pt K (I →₀ K))}

theorem read_wedge (x : I →₀ K) (f : Ω K (I →₀ K)) (t : Pt K (I →₀ K)) (l) :
    readPoly (t::l) (wedge x f) =
      t x • readPoly l f - readPoly l (wedge x (remove t f)) := by
  rw [read_remove,rem_wedge,map_sub,map_smul]

theorem read_nil (x : I →₀ K) (f : Ω K (I →₀ K)) : readPoly [] (wedge x f) = 0 :=
  read_eq _ _ (fun _ => by rw [map_zero,wedge_nil])

omit [Infinite K] in
theorem deriv_linear [DecidableEq I] (i : I) (v : I →₀ K) :
    pderiv i (linear K I v) = C (dir K i v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x z h₁ h₂ => simp [h₁,h₂]
  | single j c =>
    rw [linear,Finsupp.linearCombination_single,smul_eq_C_mul,pderiv_C_mul,pderiv_X]
    by_cases h : j = i <;> simp [h,dir,Ne.symm]

theorem read_un (l : List (Pt K (I →₀ K))) :
    readPoly l un = C (un (0:Pt K (I →₀ K)) l) := by
  exact read_eq _ _ fun _ => by rw [eval_C];rfl

theorem Fit.along_eval [DecidableEq I] (h : Fit F N p q f) (i : I) (y : I → K)
    (l : List (Pt K (I →₀ K))) :
    along (dir K i) f (atPoint y) l = eval y (pderiv i (readPoly l f)) := by
  induction h generalizing l with
  | unit =>
    rw [read_un,pderiv_C,map_zero,along_apply]
    exact slope_const _
  | times x h ih =>
    rw [along_tens _ _ h.line,h.read_times,Derivation.leibniz,deriv_linear]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,tens_apply,ih]
    simp only [map_add,map_mul,eval_linear,h.eval_read,eval_C]
    ring
  | @out _ _ _ f x hf ih =>
    clear hf
    induction l generalizing f with
    | nil => rw [along_wedge,wedge_nil,read_nil,map_zero,map_zero]
    | cons a l il =>
      rw [along_wedge,wedge_cons,rem_along,← along_wedge,ih,il (f:=remove a f)
        (fun r => ih (a::r)),read_wedge,map_sub]
      simp [smul_eq_C_mul]
  | zero => simp
  | add _ _ i j => simp [i,j]
  | scale c _ i => simp [i,smul_eq_C_mul]
  | relax _ _ i => exact i l
end
end Saxton.Log
