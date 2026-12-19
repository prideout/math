import Saxton.Lines

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open Polynomial
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def values (K : Type) [Field K] : K[X] →ₗ[K] (K → K) where
  toFun p x := p.eval x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Polynomial.smul_eq_C_mul]

variable [Infinite K]

theorem inv_values : ∃ u : (K → K) →ₗ[K] K[X], u.comp (values K) = LinearMap.id := by
  refine LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr ?_)
  intro p q hp
  exact Polynomial.funext fun z => congrFun hp z

/-- On polynomial functions this extracts the linear coefficient. The
arbitrary extension only supplies a linear operator on the ambient space. -/
def slope (K : Type) [Field K] [Infinite K] : (K → K) →ₗ[K] K :=
  (Polynomial.lcoeff K 1).comp (Classical.choose inv_values)

theorem slope_eq (w : K → K) (P : K[X]) (h : ∀ z, P.eval z = w z) :
    slope K w = P.coeff 1 := by
  rw [show w = values K P from (_root_.funext h).symm]
  have he := congrArg (fun q : K[X] →ₗ[K] K[X] => q P) (Classical.choose_spec
    (inv_values (K:=K)))
  unfold slope
  rw [LinearMap.comp_apply]
  change Classical.choose (inv_values (K:=K)) (values K P) = P at he
  rw [he];rfl

theorem slope_const (a : K) : slope K (fun _ => a) = 0 := by
  rw [slope_eq _ (C a) (by simp)]
  simp

theorem slope_times (w : K → K) (a c : K) (P : K[X]) (h : ∀ z, P.eval z = w z) :
    slope K (fun z => (a + z*c) * w z) = c*w 0 + a*slope K w := by
  rw [slope_eq _ ((C a + C c * X)*P) (by intro z;simp [h];exact Or.inl (mul_comm _ _)),slope_eq w P h]
  rw [← h 0,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
  simp [coeff_X_mul,coeff_zero_eq_eval_zero,add_comm]

def along (b : Pt K V) : Ω K V →ₗ[K] Ω K V where
  toFun f t l := slope K (fun z => f (t+z • b) l)
  map_add' f g := by
    ext t l
    exact map_add _ (fun z => f (t+z • b) l) (fun z => g (t+z • b) l)
  map_smul' c f := by
    ext t l; exact map_smul _ c (fun z => f (t+z • b) l)
end
end Saxton.Log
