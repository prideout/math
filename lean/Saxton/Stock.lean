import Saxton.Filtered

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def stock : List V → (Ω K V →ₗ[K] Ω K V)
  | [] => LinearMap.id
  | x::L => (tens x).comp (stock L)

theorem stock_nil (f : Ω K V) : stock [] f = f := rfl

theorem stock_cons (x : V) (L : List V) (f : Ω K V) :
    stock (x::L) f = tens x (stock L f) := rfl

theorem stock_append (A B : List V) (f : Ω K V) :
    stock (A++B) f = stock A (stock B f) := by
  induction A with
  | nil => rfl
  | cons x A i => exact congrArg (tens x) i

theorem stock_tens (L : List V) (x : V) (f : Ω K V) :
    stock L (tens x f) = tens x (stock L f) := by
  induction L with
  | nil => rfl
  | cons y L i => rw [stock_cons,i,tens_comm,stock_cons]

theorem stock_wedge (L : List V) (x : V) (f : Ω K V) :
    stock L (wedge x f) = wedge x (stock L f) := by
  induction L with
  | nil => rfl
  | cons y L i => rw [stock_cons,i,stock_cons,wedge_tens]

theorem stock_interior (L : List V) (P : V →ₗ[K] V) (f : Ω K V) :
    stock L (interior P f) = interior P (stock L f) := by
  induction L with
  | nil => rfl
  | cons y L i => rw [stock_cons,i,stock_cons,int_tens]

theorem Fit.stock' (L : List V) (h : Fit F N p q f) :
    Fit F (N+L.length) p (q+occ F L) (stock L f) := by
  induction L with
  | nil => exact h
  | cons y L i =>
    rw [stock_cons,List.length_cons,← Nat.add_assoc,occ_cons]
    exact i.factor y (by omega)

theorem Fit.interior_zero (P : V →ₗ[K] V) (h : Fit F N p q f) (hp : p = 0) :
    interior P f = 0 := by
  ext t l
  exact congrFun (congrFun (h.rem_zero (t.comp P) hp) t) l

theorem Fit.contract (hP : ∀ v ∈ F, P v ∈ F) (h : Fit F N p q f) :
    Fit F N (p-1) q (interior P f) := by
  induction h with
  | unit => rw [int_un];exact .zero
  | times x _ i => rw [int_tens]; exact .times x i
  | @out N p q f x h i =>
    rw [int_wedge,Nat.succ_sub_one]
    apply Fit.sub (h.factor _ (Nat.add_le_add_right (wt_mono (hP x)) _))
    by_cases hp : p = 0
    · rw [h.interior_zero P hp,map_zero];exact .zero
    have he := Fit.out x i
    rwa [Nat.sub_add_cancel (show 1 ≤ p by omega)] at he
  | zero => rw [map_zero];exact .zero
  | add _ _ i j => rw [map_add];exact i.add j
  | scale c _ i => rw [map_smul];exact .scale _ i
  | relax _ h i => exact i.relax h
end
end Saxton.Log
