import Saxton.Pile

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

theorem D_adjusted (h : On (d.slab k p) n u)
    (hg : On (d.slab k (p-1)) n v) (hne : p = 0 → v = 0) :
    On (d.slab (k+1) p) n (push d.up u - push (d.D k) v) := by
  cases p with
  | zero =>
    rw [hne rfl]
    intro l hl
    simp only [Pi.sub_apply,push,Pi.zero_apply,map_zero,sub_zero]
    exact slab_up (h _ hl)
  | succ p => exact h.up.sub (On.D (p:=p) hg)

theorem close_next (h : Agree d r k (p+1) n u v) (hv : On (d.slab k p) (n+1) v)
    {w g : Co K V E} (hw : On (d.slab k (p-1)) (n+1) w)
    (hh : Local (d.wall r (k+1) p) (n+1) (push d.up v - push (d.D k) w - cob g)) :
    Local (d.wall r (k+2) (p+1)) (n+1) (cob (push d.up (push d.up u) - push (d.D (k+1)) g)) := by
  intro l hl
  have h₁ := ideal_up (h l hl)
  have h₂ := ideal_D (hh l hl)
  simp only [Pi.sub_apply,push,map_sub,D_up (hv l hl),D_D (hw l hl),sub_zero] at h₂
  rw [map_sub] at h₁
  rw [cob_sub,push_cob,push_cob,push_cob]
  convert Submodule.add_mem _ h₁ h₂ using 1
  abel

theorem collapse (hd : valid d.a d.cols) (hc : valid d.a d.coord)
    (h : Tower d d.goal k p n u) :
    ∃ j v, On (d.slab (k+j) (p-1)) n v ∧ (p = 0 → v = 0) ∧
      Local (d.wall d.goal (k+j+1) p) (n+1)
        (cob (push d.up (shiftBy d j u) - push (d.D (k+j)) v)) := by
  induction h with
  | base _ h =>
    refine ⟨0,0,zero_on _ _,fun _ => rfl,?_⟩
    intro l hl
    have he : push (d.D k) (0 : Co K V E) = 0 := by funext u;exact map_zero _
    simp only [Nat.add_zero,he,sub_zero,push_cob]
    exact ideal_up (h _ hl)
  | @next p n u v _ hv ha ih =>
    obtain ⟨j,w,hw,hne,he⟩ := ih
    obtain ⟨g,hg,hh⟩ := primitive hd hc (D_adjusted (hv.on.iterate j) hw hne) he
    refine ⟨j+1,g,hg,by simp,?_⟩
    rw [shift_succ]
    exact close_next (ha.iterate hv.on j) (hv.on.iterate j) hw hh
end
end Saxton.Log
