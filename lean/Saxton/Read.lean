import Saxton.Coordinates

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable [Infinite K] {l : List (Pt K (I →₀ K))}

omit [Infinite K] in
theorem Fit.as_poly (h : Fit F N p q f) (l : List (Pt K (I →₀ K))) :
    ∃ P : MvPolynomial I K, ∀ y, f (atPoint y) l = eval y P := by
  induction h generalizing l with
  | unit =>
    exact ⟨C (un (0:Pt K (I →₀ K)) l),fun y => by rw [eval_C];rfl⟩
  | times x _ i =>
    obtain ⟨P,hP⟩ := i l
    exact ⟨linear K I x * P,fun y => by rw [tens_apply,hP,map_mul,eval_linear]⟩
  | @out _ _ _ f x hf ih =>
    clear hf
    induction l generalizing f with
    | nil => exact ⟨0,fun y => by rw [wedge_nil,map_zero]⟩
    | cons a l il =>
      obtain ⟨P,hP⟩ := ih l
      obtain ⟨Q,hQ⟩ := il (f:=remove a f) (fun u => ih (a::u))
      exact ⟨C (a x)*P-Q,fun y => by simp [wedge_cons,hP,hQ]⟩
  | zero => exact ⟨0,fun y => by simp⟩
  | add _ _ i j =>
    obtain ⟨P,hP⟩ := i l
    obtain ⟨Q,hQ⟩ := j l
    exact ⟨P+Q,fun z => by simp [hP,hQ]⟩
  | scale c _ i =>
    obtain ⟨P,hP⟩ := i l
    exact ⟨C c * P,fun z => by simp [hP]⟩
  | relax _ _ i => exact i l

theorem Fit.eval_read (h : Fit F N p q f) (y : I → K) (l : List (Pt K (I →₀ K))) :
    eval y (readPoly l f) = f (atPoint y) l := by
  obtain ⟨P,hP⟩ := h.as_poly l
  rw [read_eq _ _ hP,hP]

theorem Fit.read_times (h : Fit F N p q f) (v : I →₀ K) (l : List (Pt K (I →₀ K))) :
    readPoly l (tens v f) = linear K I v * readPoly l f := by
  apply read_eq
  intro y
  rw [tens_apply,map_mul,eval_linear,h.eval_read]

theorem Fit.read_unit (h : Fit F N p q f) (i : I) (l : List (Pt K (I →₀ K))) :
    readPoly l (tens (unitAt K i) f) = X i * readPoly l f := by
  rw [h.read_times,linear_unit]

theorem read_remove (f : Ω K (I →₀ K)) (t : Pt K (I →₀ K)) (l) :
    readPoly (t::l) f = readPoly l (remove t f) := rfl
end
end Saxton.Log
