import Saxton.PartLocal

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

omit [DecidableEq E] in
theorem reg_residue (h : f ∈ regularAt K a (x::L) (p+1) s)
    (hx : x ∈ flat K a s) (hm : ∀ v ∈ flat K a s, cut x b v ∈ F) :
    Fit F L.length p (occ (flat K a s) L) (residue x b f) := by
  have hg := ((mem_forms.mp h).rem (b:=b)
    (show Adapt x b (flat K a s) from fun _ _ _ => hx)).map hm
  rw [List.length_cons,occ_cons,Nat.succ_sub_one,Nat.succ_sub_one,Nat.add_sub_cancel_left] at hg
  exact hg

theorem part_shift (hi : a i = x) (hx : x ≠ 0) (s : Finset E) :
    withPart K a x L p (insert i s) ≤ withPart K a x L p s ⊔ xpart K x L.length p := by
  rintro f ⟨h,hf⟩
  obtain ⟨b,hb,ha⟩ := single_adapt hx (flat K a s)
  have h₀ := wpart_remove hb hf
  cases p with
  | zero =>
    have he := ((both_iff hb).mp hf).1.rem_zero b rfl
    rw [residue_def,he,map_zero,map_zero,sub_zero] at h₀
    exact Submodule.mem_sup_right h₀
  | succ p =>
    have hh := reg_residue h (hi ▸ mem_flat K (mem_insert_self i s) a)
      (fun v hv => flat_insert v hv hi b hb ha)
    refine Submodule.mem_sup.mpr ⟨_,⟨?_,w_mem hh.degree⟩,_,h₀,by abel⟩
    rw [regularAt,occ_cons]
    exact (Fit.out x hh).relax (Nat.add_le_add_left
      (occ_mono (flat_mono (subset_insert _ _)) L) _)

omit [DecidableEq E] in
theorem part_cone (hi : a i = x) (hx : x ≠ 0) (hr : 0 < occ (flat K a {i}) L) :
    withPart K a x L p {i} ≤ xpart K x L.length p := by
  rintro f ⟨h,hf⟩
  obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hx
  have hh := (mem_forms.mp h).rem (b:=b)
    (show Adapt x b (flat K a {i}) from fun _ _ _ => hi ▸ mem_flat K (mem_singleton_self i) a)
  have he := hh.killed (flat_line hi hb) (by rw [occ_cons,Nat.add_sub_cancel_left];exact hr)
  have h₀ := wpart_remove hb hf
  rwa [residue_def,he,map_zero,sub_zero] at h₀
end
end Saxton.Log
