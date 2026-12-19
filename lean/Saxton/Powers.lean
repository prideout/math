import Saxton.ExtraOrder
import Saxton.Raise

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

def copies (b : I → ℕ) (L : List I) := L.flatMap (fun i => List.replicate (b i) i)

theorem copies_sub (b : I → ℕ) (L : List I) : copies b L ⊆ L := by
  intro i hi
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hi
  exact (List.mem_replicate.mp h).2.symm ▸ hj

theorem axes_sub {A : List I} (h : A ⊆ L) : axes K A ⊆ axes K L :=
  List.map_subset _ h

theorem meter_append (A L : List I) : meter (A++L) = meter A + meter L := by
  simp [meter]

theorem meter_replicate (i : I) (k : ℕ) :
    meter (List.replicate k i) = Finsupp.single i k := by
  induction k with
  | zero => simp [meter]
  | succ k ih => rw [List.replicate_succ,meter_cons,ih,← Finsupp.single_add,add_comm]

theorem copies_sum (b : I → ℕ) (L : List I) :
    meter (copies b L) = (L.map fun i => Finsupp.single i (b i)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [copies,List.flatMap_cons,meter_append,meter_replicate,← copies,ih,List.map_cons,List.sum_cons]

theorem copies_len (b : I → ℕ) (L : List I) :
    (copies b L).length = (L.map b).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [copies,List.flatMap_cons,List.length_append,List.length_replicate,← copies,ih,
      List.map_cons,List.sum_cons]

def baseWt (K : Type) [Field K] (b : I → ℕ) : (I →₀ K) → ℕ :=
  Function.extend (unitAt K) (fun i => b i + 1) (fun _ => 0)

theorem base_unit (K : Type) [Field K] (b : I → ℕ) (i : I) :
    baseWt K b (unitAt K i) = b i + 1 := (unit_inj K).extend_apply _ _ _

theorem base_mass (F : Submodule K (I →₀ K)) (b : I → ℕ) (L : List I) :
    mass (baseWt K b) F (axes K L) = occ F (axes K L) + occ F (axes K (copies b L)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have h : occ F (axes K (List.replicate (b i) i)) = b i * wt F (unitAt K i) := by
      simp [occ,axes,List.map_replicate,List.sum_replicate]
    rw [axes_cons,mass_cons,base_unit,copies,List.flatMap_cons,← copies,ih]
    have h' : ∀ A B : List I, axes K (A++B) = axes K A ++ axes K B :=
      fun _ _ => List.map_append
    rw [h',occ_append,h]
    simp only [occ,List.map_cons,List.sum_cons]
    ring

end
end Saxton.Log
