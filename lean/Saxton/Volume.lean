import Saxton.Cartan

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def volume : List V → Ω K V
  | [] => un
  | x :: L => wedge x (volume L)

theorem volume_fit (F : Submodule K V) (L : List V) :
    Fit F L.length L.length (occ F L) (volume L) := by
  induction L with
  | nil => exact .unit
  | cons x L i => rw [volume,occ_cons];exact .out x i

theorem wedge_mem (h : x ∈ L) : wedge x (volume L : Ω K V) = 0 := by
  induction L with
  | nil => contradiction
  | cons y L i =>
    rw [volume]
    rcases List.mem_cons.mp h with rfl|h
    · exact wedge_twice _ _
    rw [wedge_swap,i h,map_zero,neg_zero]

theorem volume_twice (P : List V) (hx : x ∈ L) :
    wedge x (stock P (volume L : Ω K V)) = 0 := by
  rw [← stock_wedge,wedge_mem hx,map_zero]

theorem occ_top (K : Type) [Field K] [Module K V] (L : List V) :
    occ (⊤:Submodule K V) L = L.length := by
  induction L with
  | nil => rfl
  | cons x L i => simp [i,wt,Nat.add_comm]

variable [Infinite K]

theorem volume_deriv (L : List V) : exterior (volume L : Ω K V) = 0 := by
  induction L with
  | nil => exact exterior_un
  | cons x L i => rw [volume,exterior_wedge,i,map_zero,neg_zero]

theorem stock_deriv (hs : A ⊆ L) : exterior (stock A (volume L : Ω K V)) = 0 := by
  induction A with
  | nil => exact volume_deriv _
  | cons x A i =>
    rw [stock_cons,exterior_tens _ ((volume_fit ⊥ L).stock' A).line,
      volume_twice _ (hs List.mem_cons_self),i (fun _ h => hs (List.mem_cons_of_mem _ h)),
      map_zero,add_zero]

theorem volume_closed (w : V → ℕ) (k : ℕ) (hs : A ⊆ L) (h : B ⊆ L) :
    diff w k B (stock A (volume L : Ω K V)) = 0 := by
  induction B with
  | nil => exact stock_deriv hs
  | cons x B i =>
    rw [diff_cons,i (fun _ h' => h (List.mem_cons_of_mem _ h')),map_zero,
      ← stock_append,volume_twice _ (h List.mem_cons_self),smul_zero,sub_zero]
end
end Saxton.Log
