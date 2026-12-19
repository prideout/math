import Saxton.Columns

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

def factors (A : List (I →₀ K)) := (A.map (linear K I)).prod

theorem factors_cons (v : I →₀ K) (A : List (I →₀ K)) :
    factors (v::A) = linear K I v * factors A := by simp [factors]

theorem factors_append (A B : List (I →₀ K)) :
    factors (A ++ B) = factors A * factors B := by simp [factors]

theorem factors_axis (A : List I) (P : MvPolynomial I K) (m : I →₀ ℕ) :
    (factors (axes K A) * P).coeff (meter A + m) = P.coeff m := by
  induction A with
  | nil => simp [factors,axes,meter]
  | cons i A ih =>
    rw [axes_cons,factors_cons,linear_unit,mul_assoc,meter_cons,add_assoc,coeff_X_mul,ih]

theorem factors_col [DecidableEq J] {U : List J} (h : U.Nodup) (c : I → J → K)
    (R : Finset I) : factors (U.map (vec c R)) = product c R U.toFinset := by
  rw [product,List.prod_toFinset _ h]
  simp [factors,Function.comp_def,linear_vec]

variable [Infinite K] {M : List (I →₀ K)} {m : I →₀ ℕ}

theorem out_zero (v : I →₀ K) (l : List (Pt K (I →₀ K))) (P : MvPolynomial I K)
    (h : ∀ u, (P * readPoly u f).coeff m = 0) :
    (P * readPoly l (wedge v f)).coeff m = 0 := by
  induction l generalizing f with
  | nil => simp [read_nil]
  | cons t l ih =>
    have he := ih (f:=remove t f) (fun u => h (t::u))
    rw [read_wedge,mul_sub,mul_smul_comm,AddMonoidAlgebra.coeff_sub_apply,AddMonoidAlgebra.coeff_smul_apply,h,he,smul_zero,sub_zero]

/-- Only complementary sublists of the correct length contribute to
the coefficient of a selected product. -/
theorem global_zero (hg : Global M p f) (P : MvPolynomial I K)
    (h : ∀ A : List (I →₀ K), A.Sublist M → A.length+p = M.length →
      (P * factors A).coeff m = 0) (l : List (Pt K (I →₀ K))) :
    (P * readPoly l f).coeff m = 0 := by
  induction hg generalizing P l with
  | unit =>
    have hz : P.coeff m = 0 := by
      simpa [factors] using h [] (List.Sublist.refl []) rfl
    rw [read_un,mul_comm,← MvPolynomial.smul_eq_C_mul,
      AddMonoidAlgebra.coeff_smul_apply,hz,smul_zero]
  | times x hf ih =>
    rw [(hf.fit ⊥).read_times,← mul_assoc]
    apply ih
    intro A ha hl
    rw [mul_assoc,← factors_cons]
    exact h (x::A) (ha.cons_cons x) (by simp only [List.length_cons]; omega)
  | out x hf ih =>
    apply out_zero
    intro u
    apply ih
    exact fun A ha hl => h A (ha.cons x) (by simp only [List.length_cons];omega)
  | zero => simp
  | @add M p u v _ _ i j =>
    rw [map_add,mul_add]
    change (P * readPoly l u).coeff m + (P * readPoly l v).coeff m = 0
    rw [i _ h,j _ h,add_zero]
  | smul c _ i => rw [map_smul,mul_smul_comm,AddMonoidAlgebra.coeff_smul_apply,i _ h,smul_zero]

end
end Saxton.Log
