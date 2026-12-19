import Saxton.StockCoeff
import Mathlib.Algebra.MvPolynomial.CommRing

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable [Infinite K] {l : List (Pt K (I →₀ K))}

variable [DecidableEq I] {w : (I →₀ K) → ℕ} {k : ℕ} {m : I →₀ ℕ}

theorem shift_erase (hi : i ∈ L) (h : Degree N p f) (l : List (Pt K (I →₀ K))) :
    (readPoly l (stock (axes K (L.erase i)) f)).coeff (meter L + m) =
      (readPoly l f).coeff (m + Finsupp.single i 1) := by
  have he : meter L + m = meter (L.erase i) + (m + Finsupp.single i 1) := by
    rw [meter_erase hi];abel
  rw [he,stock_coeff _ _ _ _ (fun y => (h.eval_read y l).symm)]

omit [DecidableEq I] in
theorem no_constant (f : Ω K (I →₀ K)) (w : (I →₀ K) → ℕ) (k : ℕ) (L : List I) :
    readPoly [] (diff w k (axes K L) f) = 0 := by
  apply read_eq
  intro y
  rw [map_zero]
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [axes_cons,diff_cons]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,wedge_nil,tens_apply,ih]
    ring

/-- The coefficient used for the period is zero on exact forms. -/
theorem exact_zero (A : List I) (hn : L.Nodup)
    (hw : ∀ i ∈ A, i ∈ L ∧ w (unitAt K i) + k = m i + 1) (hf : Degree N p f) :
    (readPoly (dirs K A) (diff w k (axes K L) f)).coeff (meter L + m) = 0 := by
  induction A generalizing f N p with
  | nil => rw [show dirs K ([]:List I) = [] from rfl,no_constant];simp
  | cons i A ih =>
    obtain ⟨hi,he⟩ := hw i List.mem_cons_self
    have hh := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
      (hf.rem (adapt_bot 0 (dir K i))).degree
    have ha := stock_coeff L (along (dir K i) f) (dirs K A) (pderiv i (readPoly (dirs K A) f))
      (fun y => hf.along_eval i y _) m
    rw [show dirs K (i::A) = dir K i :: dirs K A from rfl,read_remove,
      eq_sub_of_add_eq (dir_hit hi hn w k f),map_sub,map_sub,map_smul,AddMonoidAlgebra.coeff_sub_apply,AddMonoidAlgebra.coeff_sub_apply,
      AddMonoidAlgebra.coeff_smul_apply,hh,sub_zero,ha,coeff_pderiv,shift_erase hi hf,he,smul_eq_mul]
    push_cast
    ring
end
end Saxton.Log
