import Saxton.Twist

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

variable {w : V → ℕ} {k : ℕ}

theorem diff_stock (w : V → ℕ) (k : ℕ) (L : List V) (h : Degree N p f) :
    diff w (k+1) L (stock L f) = stock L (diff w k L f) := by
  induction L with
  | nil => rfl
  | cons x L i =>
    rw [stock_cons,diff_cons,diff_tens _ _ _ _ (h.stock' L).degree,i,
      stock_tens,wedge_tens,diff_cons,stock_cons, map_sub (stock L),map_smul (stock L),
      stock_tens,stock_wedge,map_add,map_sub,map_smul]
    rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    abel

theorem diff_square (w : V → ℕ) (k : ℕ) (L : List V) (h : Degree N p f) :
    diff w (k+1) L (diff w k L f) = 0 := by
  induction L with
  | nil => exact h.dd
  | cons x L i =>
    rw [diff_cons w k,map_sub,map_smul,diff_wedge,diff_cons,diff_tens _ _ _ _ (h.diff' w k L).degree,
      i,map_zero,add_zero,stock_tens,wedge_tens,diff_cons,diff_stock _ _ _ h,
      map_sub,map_smul,wedge_twice,smul_zero,sub_zero,wedge_tens]
    rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one,add_smul,one_smul,smul_neg]
    abel
end
end Saxton.Log
