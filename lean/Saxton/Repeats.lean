import Saxton.Products
import Saxton.Period
import Saxton.Derivative

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

def layers (L : List I) : ℕ → List I
  | 0 => []
  | k+1 => L ++ layers L k

theorem layers_mem (L : List I) (k : ℕ) : layers L k ⊆ L := by
  induction k with
  | zero => exact List.nil_subset _
  | succ k ih =>
    rw [layers]
    exact List.append_subset.mpr ⟨List.Subset.refl _,ih⟩

theorem layers_meter (L : List I) (k : ℕ) : meter (layers L k) = k • meter L := by
  induction k with
  | zero => simp [layers,meter]
  | succ k ih => rw [layers,meter_append,ih,succ_nsmul,add_comm]

theorem layers_pile (c : I → J → K) (R : Finset I) (D : Finset J) (b : I → ℕ)
    (L : List I) (k : ℕ) : (make c R D b L).pile k =
      axes K (layers L k) ++ D.toList.map (vec c R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Arrangement.pile,ih,layers,axes,axes,List.map_append,List.append_assoc]
    rfl

theorem raise_list [DecidableEq J] [CharZero K] {d : I →₀ ℕ} {n : ℕ}
    (hz : Vanishes c R D n d) (hm : ∀ i ∈ L, i ∈ R) :
    Vanishes c R D (n + L.length) (meter L + d) := by
  induction L with
  | nil => simpa [meter] using hz
  | cons i L ih =>
    rw [List.length_cons,meter_cons,add_assoc (Finsupp.single _ _),add_comm (Finsupp.single _ _),
      ← add_assoc n]
    exact Vanishes.raise (hm i List.mem_cons_self) (ih fun j hj => hm j (List.mem_cons_of_mem _ hj))

theorem layer_split {A T : List I} (he : List.Perm (layers L k) (A++T))
    (a : I → ℕ) (R : Finset I) :
    exponent a L R k = meter A + (meter T + target a R) := by
  have hp : meter (layers L k) = meter (A++T) :=
    (he.map (fun i => Finsupp.single i (1:ℕ))).sum_eq
  rw [exponent,← layers_meter,hp,meter_append,add_assoc]

end
end Saxton.Log
