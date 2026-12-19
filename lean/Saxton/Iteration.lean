import Saxton.Tower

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

def shiftBy (d : Arrangement K V E) (j : ℕ) (u : Co K V E) :=
  (push d.up)^[j] u

theorem shift_succ (d : Arrangement K V E) (j : ℕ) (u : Co K V E) :
    shiftBy d (j+1) u = push d.up (shiftBy d j u) := Function.iterate_succ_apply' _ _ _

theorem shift_before (d : Arrangement K V E) (j : ℕ) (u : Co K V E) :
    shiftBy d j (push d.up u) = shiftBy d (j+1) u := rfl

theorem On.iterate (h : On (d.slab k p) n u) (j : ℕ) :
    On (d.slab (k+j) p) n (shiftBy d j u) := by
  induction j with
  | zero => exact h
  | succ j i => rw [shift_succ];exact i.up

theorem Local.band (h : Local (d.wall r k p) n u) : On (d.slab k p) n u :=
  fun l hl => wall_ideal (h l hl)

variable [Infinite K]

theorem Agree.iterate (hv : On (d.slab k p) (n+1) v)
    (h : Agree d r k (p+1) n u v) (j : ℕ) :
    Agree d r (k+j) (p+1) n (shiftBy d j u) (shiftBy d j v) := by
  induction j with
  | zero => exact h
  | succ j i =>
    rw [shift_succ,shift_succ]
    exact i.up (hv.iterate j)

theorem Agree.closed (h : Agree d r k (p+1) n u v) :
    Local (d.wall r (k+1) (p+1)) (n+2) (push (d.D k) (cob v)) := by
  have hh : Local (d.wall r (k+1) (p+1)) (n+1)
      (push d.up (cob u) - push (d.D k) v) := h
  intro l hl
  have he := hh.step _ hl
  rw [cob_sub,push_cob,cob_cob,map_zero,zero_sub,push_cob] at he
  exact neg_mem_iff.mp he

theorem Tower.plus (h : Tower d r k p n u) (e : Local (d.wall r k p) n v) :
    Tower d r k p n (u+v) := by
  have hu : On (d.slab k p) n (u+v) :=
    fun _ hl => Submodule.add_mem _ (h.on _ hl) (e.band _ hl)
  cases h with
  | base _ hc =>
    apply Tower.base hu
    intro l hl
    rw [cob_add]
    exact Submodule.add_mem _ (hc _ hl) (e.step _ hl)
  | next _ t hc =>
    refine Tower.next hu t ?_
    intro l hl
    rw [cob_add,map_add,add_sub_right_comm]
    exact Submodule.add_mem _ (hc _ hl) (ideal_up (e.step _ hl))
end
end Saxton.Log
