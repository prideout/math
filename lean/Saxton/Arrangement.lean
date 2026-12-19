import Saxton.Horizontal
import Saxton.Cartan

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
structure Arrangement (K V E : Type) where
  a : E → V
  cols : List V
  coord : List V
  w : V → ℕ

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

omit [Field K] [Module K V] [AddCommGroup V] in
def Arrangement.size (d : Arrangement K V E) (k : ℕ) :=
  d.cols.length + k * d.coord.length

def Arrangement.floorAt (d : Arrangement K V E) (s : Finset E) :=
  mass d.w (flat K d.a s) d.coord

def Arrangement.goal (d : Arrangement K V E) (s : Finset E) :=
  occ (flat K d.a s) d.cols

def Arrangement.slab (d : Arrangement K V E) (k p : ℕ) := space K V (d.size k) p

def Arrangement.wall (d : Arrangement K V E) (r : Finset E → ℕ) (k p : ℕ) (s : Finset E) :=
  forms (flat K d.a s) (d.size k) p (r s + k * occ (flat K d.a s) d.coord)

def Arrangement.up (d : Arrangement K V E) : Ω K V →ₗ[K] Ω K V :=
  stock d.coord

omit [Module K V] [Field K] [AddCommGroup V] in
theorem size_succ (d : Arrangement K V E) (k : ℕ) :
    d.size (k+1) = d.size k + d.coord.length := by simp [Arrangement.size,Nat.add_mul,add_assoc]

theorem wall_le (d : Arrangement K V E) (r : Finset E → ℕ) (k p : ℕ) (s : Finset E) :
    d.wall r k p s ≤ d.slab k p := forms_le _ _ _ _

theorem wall_ideal : ideal (d.wall r k p) l ≤ d.slab k p :=
  ideal_le fun _ _ => wall_le _ _ _ _ _

theorem slab_up (h : f ∈ d.slab k p) : d.up f ∈ d.slab (k+1) p := by
  rw [Arrangement.slab,size_succ]
  exact ((mem_forms.mp h).stock' d.coord).degree

theorem wall_up (h : f ∈ d.wall r k p s) : d.up f ∈ d.wall r (k+1) p s := by
  rw [Arrangement.wall,size_succ,Nat.succ_mul,← Nat.add_assoc]
  exact (mem_forms.mp h).stock' d.coord

theorem ideal_up (h : f ∈ ideal (d.wall r k p) l) :
    d.up f ∈ ideal (d.wall r (k+1) p) l :=
  ideal_map d.up (fun _ hs _ h => summand _ hs (wall_up h)) h

variable [Infinite K]

def Arrangement.D (d : Arrangement K V E) (k : ℕ) : Ω K V →ₗ[K] Ω K V :=
  diff d.w k d.coord

theorem slab_D (h : f ∈ d.slab k p) : d.D k f ∈ d.slab (k+1) (p+1) := by
  rw [Arrangement.slab,size_succ]
  exact ((mem_forms.mp h).diff' _ _ _).degree

theorem wall_D (h : f ∈ d.wall r k p s) :
    d.D k f ∈ d.wall r (k+1) (p+1) s := by
  rw [Arrangement.wall,size_succ,Nat.succ_mul,← Nat.add_assoc]
  exact (mem_forms.mp h).diff' _ _ _

theorem ideal_D (h : f ∈ ideal (d.wall r k p) l) :
    d.D k f ∈ ideal (d.wall r (k+1) (p+1)) l :=
  ideal_map _ (fun _ hs _ h => summand _ hs (wall_D h)) h

theorem D_D (h : f ∈ d.slab k p) : d.D (k+1) (d.D k f) = 0 := diff_square _ _ _ h

theorem D_up (h : f ∈ d.slab k p) : d.D (k+1) (d.up f) = d.up (d.D k f) := diff_stock _ _ _ h
end
end Saxton.Log
