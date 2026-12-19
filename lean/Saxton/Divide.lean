import Saxton.Remainder

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem Fit.divide (ha : Adapt x b F) (h : Fit F N p q f) :
    ∃ g, Fit F (N-1) p (q - wt F x) g ∧ (N = 0 → g = 0) ∧ extra x b f = tens x g := by
  induction h with
  | unit => exact ⟨0,.zero,fun _ => rfl,by rw [extra_un,map_zero]⟩
  | @times N p q f v hf ih =>
    obtain ⟨g,hg,h₀,he⟩ := ih
    refine ⟨tens (cut x b v) g + b v • f,?_,by simp,?_⟩
    · rw [Nat.succ_sub_one]
      apply Fit.add
      · by_cases hn : N = 0
        · rw [h₀ hn,map_zero];exact .zero
        have hm := wt_mono (ha.preserves v)
        have hh := hg.factor (cut x b v) (r:=wt F v + q - wt F x) (by omega)
        rwa [Nat.sub_add_cancel (show 1 ≤ N by omega)] at hh
      by_cases hv : b v = 0
      · rw [hv,zero_smul];exact .zero
      exact .scale _ (hf.relax (by have := ha.count hv;omega))
    · rw [extra_tens,he,tens_comm (cut x b v) x,map_add,map_smul]
  | @out N p q f v hf ih =>
    obtain ⟨g,hg,h₀,he⟩ := ih
    refine ⟨wedge v g,?_,by simp,by rw [extra_wedge,he,wedge_tens]⟩
    rw [Nat.succ_sub_one]
    by_cases hn : N = 0
    · rw [h₀ hn,map_zero];exact .zero
    have hh := hg.differential v (r:=wt F v + q - wt F x) (by omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ N by omega)] at hh
  | zero => exact ⟨0,.zero,fun _ => rfl,by rw [map_zero,map_zero]⟩
  | add _ _ i j =>
    obtain ⟨g,hg,h₀,he⟩ := i
    obtain ⟨g',hg',h₀',he'⟩ := j
    exact ⟨g+g',hg.add hg',fun h => by rw [h₀ h,h₀' h,add_zero],
        by rw [map_add,he,he',map_add]⟩
  | scale c _ i =>
    obtain ⟨g,hg,h₀,he⟩ := i
    exact ⟨c • g,.scale _ hg,fun h => by rw [h₀ h,smul_zero],
      by rw [map_smul,he,map_smul]⟩
  | relax _ le i =>
    obtain ⟨g,hg,h₀,he⟩ := i
    exact ⟨g,hg.relax (Nat.sub_le_sub_right le _),h₀,he⟩

theorem Fit.decompose (ha : Adapt x b F) (h : Fit F (N+1) p (wt F x + q) f) :
    ∃ g, Fit F N p q g ∧ f = project (cut x b) f + wedge x (residue x b f) + tens x g := by
  obtain ⟨g,hg,_,he⟩ := h.divide ha
  simp only [Nat.succ_sub_one,Nat.add_sub_cancel_left] at hg
  exact ⟨g,hg,by rw [← he,extra_def];abel⟩
end
end Saxton.Log
