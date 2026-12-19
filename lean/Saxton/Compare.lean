import Saxton.Rise

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [Infinite K]

omit [Infinite K] in
def loss (d : Arrangement K V E) (r : Finset E → ℕ) (s : Finset E) : K :=
  (r s : K) - (d.floorAt s : K)

def discrepancy (d : Arrangement K V E) (k : ℕ) (P : V →ₗ[K] V) (c : K) :=
  action d.w k d.coord P - c • d.up

theorem discrepancy_eq (P : V →ₗ[K] V) (c : K) (f : Ω K V) :
    discrepancy d k P c f = d.D k (interior P f) + interior P (d.D k f) - c • d.up f :=
  rfl

theorem loss_wall (hr : Rise d r z s) (hP : Projection (flat K d.a s) P)
    (h : f ∈ d.wall r k p s) :
    discrepancy d k P (loss d r s) f ∈ d.wall z (k+1) p s := by
  have hh := (mem_forms.mp h).action_error d.w k d.coord hP
  have he : (↑(r s + k * occ (flat K d.a s) d.coord) : K) -
      ↑(mass d.w (flat K d.a s) d.coord + k * occ (flat K d.a s) d.coord) = loss d r s := by
    simp [loss,Arrangement.floorAt]
  rw [he] at hh
  rw [Arrangement.wall,size_succ,hr.here,Nat.succ_mul,mem_forms]
  convert hh using 1
  · omega
  rfl

theorem loss_ideal (hr : Rise d r z s) (hP : Projection (flat K d.a s) P)
    (hl : Flag n l) (hs : s ∈ l) (h : f ∈ ideal (d.wall r k p) l) :
    discrepancy d k P (loss d r s) f ∈ ideal (d.wall z (k+1) p) l := by
  refine ideal_map _ ?_ h
  intro t ht v hv
  refine summand _ ht ?_
  by_cases he : t = s
  · subst t;exact loss_wall hr hP hv
  have h₀ : d.wall z (k+1) p t = d.wall r (k+1) p t := by
    rw [Arrangement.wall,Arrangement.wall,hr.away t he]
  have hc := hP.preserve (G:=flat K d.a t)
    ((hl.comparable ht hs).imp (fun h => flat_mono h) (fun h => flat_mono h))
  rw [h₀,discrepancy_eq]
  apply Submodule.sub_mem _ _ (Submodule.smul_mem _ _ (wall_up hv))
  apply Submodule.add_mem
  · cases p with
    | zero =>
      rw [(mem_forms.mp hv).interior_zero P rfl,map_zero]
      exact Submodule.zero_mem _
    | succ p => exact wall_D (p:=p) (k:=k) (r:=r) (s:=t) (d:=d) ((mem_forms.mp hv).contract hc)
  exact (mem_forms.mp (wall_D hv)).contract hc
end
end Saxton.Log
