import Saxton.AllWalls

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

omit [CharZero K] in
theorem answer_value (hd : valid d.a d.cols) (hc : valid d.a d.coord) [Infinite K]
    (hu : On (d.slab k p) 0 u) (h : Local (d.wall d.goal k p) 1 (cob u)) :
    Global (d.pile k) p (u []) := by
  obtain ⟨g,_,v,hv,_,he⟩ := complete hd hc hu h
  have hh := he [] (by simp [Flag])
  simp only [cob_nil,sub_zero,ideal] at hh
  have h' : u [] = v := by apply sub_eq_zero.mp;simpa using hh
  rw [h'];exact mem_sections.mp hv

/-- The algebraic logarithmic comparison. Suppressing coordinate
denominators, a closed form satisfying the weak order conditions equals
a linear combination of the selected products up to an exact form. -/
theorem logarithmic [Fintype E] (hd : valid d.a d.cols) (hc : valid d.a d.coord)
    (h : ∀ s, f ∈ d.wall d.initial 0 p s) (h₀ : d.D 0 f = 0) :
    ∃ k g, g ∈ d.slab k (p-1) ∧
      Global (d.pile (k+1)) p (d.up^[k+1] f - d.D k g) := by
  have h₁ : d.initial ≤ d.goal := fun _ => min_le_left _ _
  obtain ⟨k,ht⟩ := all_walls (k:=0) (p:=p) (f:=f) le_rfl h₁ (first_tower h) h₀
  obtain ⟨j,v,hv,hneq,he⟩ := collapse hd hc ht
  have ha := answer_value hd hc (D_adjusted (ht.on.iterate j) hv hneq) he
  refine ⟨k+j,v [],hv _ (by simp [Flag]),?_⟩
  rw [shifted_const] at ha
  simp only [Pi.sub_apply,push] at ha
  rw [Function.iterate_succ_apply',show d.up^[k+j] f = d.up^[j] (d.up^[k] f) by rw [← Function.iterate_add_apply,Nat.add_comm]]
  exact ha
end
end Saxton.Log
