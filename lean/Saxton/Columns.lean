import Saxton.Powers
import Saxton.Tight

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

def vec (c : I → J → K) (R : Finset I) (u : J) : I →₀ K :=
  ∑ i ∈ R, c i u • unitAt K i

theorem coord_vec (hi : i ∈ R) (c : I → J → K) (u : J) :
    dir K i (vec c R u) = c i u := by
  simp [vec,map_sum,dir_unit,hi]

theorem linear_vec (c : I → J → K) (R : Finset I) (u : J) :
    linear K I (vec c R u) = col c R u := by
  simp [vec,col,smul_eq_C_mul]

theorem sum_wedge (R : Finset I) (v : I → I →₀ K) (f : Ω K (I →₀ K))
    (h : ∀ i ∈ R, wedge (v i) f = 0) : wedge (∑ i ∈ R, v i) f = 0 := by
  induction R using Finset.induction_on with
  | empty => rw [sum_empty,wedge_zero]
  | @insert i R hi ih =>
    rw [sum_insert hi,wedge_add,h i (mem_insert_self _ _),
      ih (fun j hj => h j (mem_insert_of_mem hj)),zero_add]

theorem vec_wedge (hr : ∀ i ∈ R, i ∈ L) (c : I → J → K) (u : J) :
    wedge (vec c R u) (volume (axes K L)) = (0:Ω K (I →₀ K)) := by
  apply sum_wedge
  intro i hi
  have hm : unitAt K i ∈ axes K L := List.mem_map_of_mem (hr i hi)
  rw [wedge_smul,wedge_mem hm,smul_zero]

def make (c : I → J → K) (R : Finset I) (D : Finset J) (b : I → ℕ) (L : List I) :
    Arrangement K (I →₀ K) (↥R ⊕ ↥D) where
  a := Sum.elim (fun i => unitAt K i.val) (fun j => vec c R j.val)
  cols := D.toList.map (vec c R)
  coord := axes K L
  w := baseWt K b

theorem columns_valid (h : hits c D R = D) (b : I → ℕ) (L : List I) :
    valid (make c R D b L).a (make c R D b L).cols := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  have hm := Finset.mem_toList.mp hj
  refine ⟨?_,Sum.inr ⟨j,hm⟩,rfl⟩
  obtain ⟨i,hi,hx⟩ := (in_hits.mp (show j ∈ hits c D R by rw [h];exact hm)).2
  intro he
  apply hx
  rw [← coord_vec hi c j,he,map_zero]

theorem axes_valid [DecidableEq I] (hr : L.toFinset = R) (c : I → J → K) (D : Finset J)
    (b : I → ℕ) : valid (make c R D b L).a (make c R D b L).coord := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact ⟨unit_ne _ _,Sum.inl ⟨i,hr ▸ List.mem_toFinset.mpr hi⟩,rfl⟩

end
end Saxton.Log
