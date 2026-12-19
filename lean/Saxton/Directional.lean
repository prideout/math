import Saxton.Along

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable [Infinite K] {l : List (Pt K (I →₀ K))}

def axes (K : Type) [Field K] (L : List I) := L.map (unitAt K)

def dirs (K : Type) [Field K] (L : List I) := L.map (dir K)

omit [Infinite K] in
theorem stock_remove (b : Pt K (I →₀ K)) (L : List (I →₀ K)) (f : Ω K (I →₀ K)) :
    remove b (stock L f) = stock L (remove b f) := by
  induction L with
  | nil => rfl
  | cons x L i => rw [stock_cons,rem_tens,i,stock_cons]

variable {w : (I →₀ K) → ℕ} {k : ℕ}

theorem dir_step (x : I →₀ K) (v : List (I →₀ K)) (b : Pt K (I →₀ K)) :
    remove b (diff w k (x::v) f) + diff w k (x::v) (remove b f) =
      tens x (remove b (diff w k v f) + diff w k v (remove b f)) -
      (↑(w x+k):K) • b x • stock v f := by
  rw [diff_cons,map_sub,rem_tens,map_smul,rem_wedge,stock_remove,smul_sub,
      diff_cons,map_add]
  abel

omit [Infinite K] in
theorem axes_cons (K : Type) [Field K] (i : I) (L : List I) :
    axes K (i::L) = unitAt K i :: axes K L := rfl

theorem dir_miss [DecidableEq I] (hi : i ∉ L) (w : (I →₀ K) → ℕ) (k : ℕ) (f : Ω K (I →₀ K)) :
    remove (dir K i) (diff w k (axes K L) f) + diff w k (axes K L) (remove (dir K i) f) =
      stock (axes K L) (along (dir K i) f) := by
  induction L with
  | nil =>
    change along _ f - exterior (remove _ f) + exterior (remove _ f) = along _ f
    rw [sub_add_cancel]
  | cons j L ih =>
    have ⟨hij,hL⟩ : i ≠ j ∧ i ∉ L := by simpa using hi
    rw [axes_cons,dir_step,dir_unit,ite_eq_right (Ne.symm hij),zero_smul,smul_zero,
      sub_zero,stock_cons,ih hL]

theorem dir_hit [DecidableEq I] (hi : i ∈ L) (hn : L.Nodup)
    (w : (I →₀ K) → ℕ) (k : ℕ) (f : Ω K (I →₀ K)) :
    remove (dir K i) (diff w k (axes K L) f) + diff w k (axes K L) (remove (dir K i) f) =
      stock (axes K L) (along (dir K i) f) -
        (↑(w (unitAt K i)+k):K) • stock (axes K (L.erase i)) f := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hn
    by_cases h : j = i
    · subst j
      rw [List.erase_cons_head,axes_cons,dir_step,dir_unit,ite_eq_left rfl,
        one_smul,stock_cons,dir_miss hj]
    rw [List.erase_cons_tail (show (j == i) ≠ true by simpa using h),axes_cons,dir_step,dir_unit,
      ite_eq_right h,zero_smul,smul_zero,sub_zero,stock_cons,axes_cons,stock_cons,
      ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h)) hl,map_sub,map_smul]
end
end Saxton.Log
