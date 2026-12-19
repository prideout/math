import Saxton.Compare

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

variable [CharZero K]

scoped instance (priority := 50) infiniteOfCharZero (K : Type) [Field K] [CharZero K] :
    Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective

theorem loss_ne (hr : Rise d r z s) : loss d r s ≠ 0 := by
  unfold loss
  apply sub_ne_zero.mpr
  exact_mod_cast (ne_of_gt hr.above)

/-- A flag with an increased order has a contracting operator given by
the radial derivative in that subspace divided by its positive weight. -/
theorem increase (hr : Rise d r z s) (hl : Flag n l)
    (h : f ∈ ideal (d.wall r k p) l) (hd : d.D k f ∈ ideal (d.wall z (k+1) (p+1)) l) :
    ∃ g ∈ ideal (d.wall r k (p-1)) l, (p = 0 → g = 0) ∧
      d.up f - d.D k g ∈ ideal (d.wall z (k+1) p) l := by
  by_cases hs : s ∈ l
  · obtain ⟨P,hP⟩ := exists_projection (flat K d.a s)
    let c := loss d r s
    have hn : c ≠ 0 := loss_ne hr
    have he := loss_ideal hr hP hl hs h
    rw [discrepancy_eq] at he
    have hi := contract_ideal hl hs hP hd
    rw [Nat.succ_sub_one] at hi
    have hv := (ideal (d.wall z (k+1) p) l).sub_mem hi he
    refine ⟨c⁻¹ • interior P f,Submodule.smul_mem _ _ (contract_ideal hl hs hP h),?_,?_⟩
    · intro hp
      rw [(mem_forms.mp (wall_ideal h)).interior_zero P hp,smul_zero]
    rw [map_smul]
    have hh : c • d.up f - d.D k (interior P f) ∈ ideal (d.wall z (k+1) p) l := by
      convert hv using 1
      unfold c
      abel
    have hq := (ideal (d.wall z (k+1) p) l).smul_mem c⁻¹ hh
    rwa [smul_sub,inv_smul_smul₀ hn] at hq
  exact ⟨0,Submodule.zero_mem _,fun _ => rfl,
    by rw [map_zero,sub_zero];exact ideal_up (wall_same hr hs h)⟩

theorem increase_zero (hr : Rise d r z s) (hl : Flag n l)
    (h : f ∈ ideal (d.wall r k 0) l) (hd : d.D k f ∈ ideal (d.wall z (k+1) 1) l) :
    d.up f ∈ ideal (d.wall z (k+1) 0) l := by
  obtain ⟨g,_,he,hg⟩ := increase hr hl h hd
  rwa [he rfl,map_zero,sub_zero] at hg
end
end Saxton.Log
