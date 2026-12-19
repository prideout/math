import Saxton.Iteration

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

theorem first_improvement (hr : Rise d r z s) (hu : On (d.slab k (p+1)) n u)
    (hv : Tower d r k p (n+1) v) (h : Agree d r k (p+1) n u v)
    (hd : Local (d.wall z (k+1) (p+2)) (n+1) (push (d.D k) (cob u))) :
    ∃ v', Tower d r (k+1) p (n+1) v' ∧ Agree d z (k+1) (p+1) n (push d.up u) v' := by
  let e := fun l => d.up (cob u l) - d.D k (v l)
  have he (l) (hl : Flag (n+1) l) :
      d.D (k+1) (e l) ∈ ideal (d.wall z (k+2) (p+2)) l := by
    dsimp only [e]
    rw [map_sub,D_up (hu.step _ hl),D_D (hv.on _ hl),sub_zero]
    exact ideal_up (hd _ hl)
  have ex (l) : ∃ g, Flag (n+1) l →
      g ∈ ideal (d.wall r (k+1) p) l ∧ d.up (e l) - d.D (k+1) g ∈
        ideal (d.wall z (k+2) (p+1)) l := by
    by_cases hl : Flag (n+1) l
    · obtain ⟨g,hg,_,heq⟩ := increase hr hl (h l hl) (he l hl)
      exact ⟨g,fun _ => ⟨hg,heq⟩⟩
    exact ⟨0,fun h => (hl h).elim⟩
  choose g hg using ex
  refine ⟨push d.up v + g,hv.up.plus (fun l hl => (hg l hl).1),?_⟩
  intro l hl
  rw [push_cob,Pi.add_apply,map_add,push,D_up (hv.on _ hl),← sub_sub,← map_sub]
  exact (hg l hl).2

theorem Tower.improve (hr : Rise d r z s) (h : Tower d r k p n u)
    (hd : Local (d.wall z (k+1) (p+1)) (n+1) (push (d.D k) (cob u))) :
    Tower d z (k+(p+1)) p n (shiftBy d (p+1) u) := by
  induction p generalizing n k u with
  | zero =>
    refine Tower.base (h.on.iterate 1) ?_
    cases h with
    | base _ hc =>
      intro l hl
      rw [shift_succ,push_cob]
      exact increase_zero hr hl (hc _ hl) (hd _ hl)
  | succ p ih =>
    have hu := h.on
    cases h with
    | next _ t a =>
      obtain ⟨v',hv',h'⟩ := first_improvement hr hu t a hd
      have ht := ih hv' h'.closed
      have hh := h'.iterate hv'.on (p+1)
      rw [Nat.add_assoc,show 1+(p+1)=p+1+1 by omega] at ht hh
      rw [shift_before] at hh
      exact Tower.next (hu.iterate _) ht hh
end
end Saxton.Log
