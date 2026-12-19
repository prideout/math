import Saxton.Collapse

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

theorem Tower.zero (d : Arrangement K V E) (r : Finset E → ℕ) (k p n : ℕ) :
    Tower d r k p n 0 := by
  induction p generalizing n with
  | zero =>
    refine Tower.base (zero_on _ _) ?_
    intro l _
    have h : cob (0 : Co K V E) l = 0 := by simpa using cob_sub (0:Co K V E) 0 l
    rw [h];exact Submodule.zero_mem _
  | succ p ih =>
    refine Tower.next (zero_on _ _) (ih (n+1)) ?_
    intro l _
    have h : cob (0 : Co K V E) l = 0 := by simpa using cob_sub (0:Co K V E) 0 l
    rw [h,Pi.zero_apply,map_zero,map_zero,sub_zero]
    exact Submodule.zero_mem _

theorem first_tower (hf : ∀ s, f ∈ d.wall r k p s) :
    Tower d r k p 0 (fun _ => f) := by
  have hh : Local (d.wall r k p) 1 (cob (fun _ => f)) := by
    intro l hl
    obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp hl.1
    rw [cob_cons,cob_nil,sub_zero]
    exact summand _ List.mem_cons_self (hf s)
  have ho : On (d.slab k p) 0 (fun _ : List (Finset E) => f) := fun _ _ => wall_le _ _ _ _ _ (hf ∅)
  cases p with
  | zero => exact .base ho hh
  | succ p =>
    refine Tower.next ho (Tower.zero _ _ _ _ _) ?_
    intro l hl
    rw [Pi.zero_apply,map_zero,sub_zero]
    exact ideal_up (hh _ hl)

omit [Infinite K] in
theorem shifted_const (d : Arrangement K V E) (j : ℕ) (f : Ω K V) :
    shiftBy d j (fun _ => f) = (fun _ => (d.up^[j]) f) := by
  induction j with
  | zero => rfl
  | succ j i => rw [shift_succ,i,Function.iterate_succ_apply'];rfl

theorem bump_constant (h : Tower d r k p 0 (fun _ => f)) (hd : d.D k f = 0)
    (hr : Rise d r z s) [CharZero K] :
    Tower d z (k+(p+1)) p 0 (fun _ => (d.up^[p+1]) f) := by
  have he : Local (d.wall z (k+1) (p+1)) 1
      (push (d.D k) (cob (fun _ => f))) := by
    intro l hl
    obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp hl.1
    simp only [push,cob_cons,cob_nil,sub_zero,hd]
    exact Submodule.zero_mem _
  rw [← shifted_const]
  exact h.improve hr he

theorem up_closed (hf : f ∈ d.slab k p) (hd : d.D k f = 0) (j : ℕ) :
    (d.up^[j]) f ∈ d.slab (k+j) p ∧ d.D (k+j) ((d.up^[j]) f) = 0 := by
  induction j with
  | zero => exact ⟨hf,hd⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨slab_up ih.1,?_⟩
    rw [← Nat.add_assoc,D_up ih.1,ih.2,map_zero]
end
end Saxton.Log
