import Saxton.Leibniz
import Saxton.Stock

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

variable {w : V → ℕ} {k : ℕ}

/-- If the denominator has exponent w(x)+k on the coordinate x, append
one copy of each coordinate when taking its differential. -/
def diff (w : V → ℕ) (k : ℕ) : List V → (Ω K V →ₗ[K] Ω K V)
  | [] => exterior
  | x::L => (tens x).comp (diff w k L) -
      (↑(w x+k):K) • (wedge x).comp (stock L)

theorem diff_nil (w : V → ℕ) (k : ℕ) (f : Ω K V) : diff w k [] f = exterior f := rfl

theorem diff_cons (w : V → ℕ) (k : ℕ) (x : V) (L : List V) (f : Ω K V) :
    diff w k (x::L) f = tens x (diff w k L f) - (↑(w x+k):K) • wedge x (stock L f) := rfl

theorem Fit.diff' (w : V → ℕ) (k : ℕ) (L : List V) (h : Fit F N p q f) :
    Fit F (N+L.length) (p+1) (q+occ F L) (diff w k L f) := by
  induction L with
  | nil => exact h.exterior
  | cons x L i =>
    rw [diff_cons,occ_cons,List.length_cons,← Nat.add_assoc]
    exact (i.factor _ (by omega)).sub (Fit.scale _ ((h.stock' L).differential _ (by omega)))

theorem diff_wedge (w : V → ℕ) (k : ℕ) (L : List V) (x : V) (f : Ω K V) :
    diff w k L (wedge x f) = -(wedge x (diff w k L f)) := by
  induction L with
  | nil => exact exterior_wedge _ _
  | cons y L i =>
    rw [diff_cons,i,stock_wedge,diff_cons,map_sub,map_smul,wedge_tens,wedge_swap y x,
      map_neg,smul_neg]
    abel

theorem diff_tens (w : V → ℕ) (k : ℕ) (L : List V) (x : V) (h : Degree N p f) :
    diff w k L (tens x f) = wedge x (stock L f) + tens x (diff w k L f) := by
  induction L with
  | nil => exact exterior_tens _ h.line
  | cons y L i =>
    rw [diff_cons,i,stock_tens,wedge_tens,map_add,diff_cons,stock_cons,wedge_tens,
      map_sub,map_smul,tens_comm y x]
    abel
end
end Saxton.Log
