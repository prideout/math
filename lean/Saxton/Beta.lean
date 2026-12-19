import Saxton.ProjectFlat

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
theorem reg_le : regularAt K a L p s ≤ space K V L.length p :=
  forms_le _ _ _ _

theorem reg_shift (hi : a i = x) (hx : x ≠ 0) (s : Finset E) :
    regularAt K a (x::L) p (insert i s) ≤ regularAt K a (x::L) p s ⊔ both K x L.length p := by
  intro f hf
  obtain ⟨b,hb,ha⟩ := single_adapt hx (flat K a s)
  have h₀ := left_over hb (show Degree (L.length+1) p f from reg_le hf)
  refine Submodule.mem_sup.mpr ⟨project (cut x b) f,?_,_,h₀,by abel⟩
  apply mem_forms.mpr
  have hv := (mem_forms.mp hf).map
    (fun v h => flat_insert v h hi b hb ha)
  exact hv.relax (occ_mono (flat_mono (subset_insert _ _)) _)

omit [DecidableEq E] in
theorem reg_cone (hi : a i = x) (hx : x ≠ 0) :
    regularAt K a (x::L) p {i} ≤ both K x L.length p := by
  intro f hf
  obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hx
  rw [both_iff hb]
  refine ⟨reg_le hf,(mem_forms.mp hf).killed (flat_line hi hb) ?_⟩
  have hm : x ∈ flat K a {i} := hi ▸ mem_flat K (mem_singleton_self i) a
  rw [occ_cons,wt_mem hm];omega

theorem beta (hi : a i = x) (hx : x ≠ 0) (hf : On (space K V (L.length+1) p) n u)
    (hc : Local (regularAt K a (x::L) p) (n+1) (cob u)) :
    ∃ g, On (space K V (L.length+1) p) (n-1) g ∧
      ∀ l, Flag n l → u l - cob g l - 0 ∈
        ideal (regularAt K a (x::L) p) l ⊔ both K x L.length p := by
  apply cone_to (u:=insert i) (s:={i}) _ _ _ (reg_shift hi hx) (reg_cone hi hx) hf hc
  · exact fun _ _ h => insert_subset_insert i h
  · exact fun _ => subset_insert _ _
  exact fun s => singleton_subset_iff.mpr (mem_insert_self _ _)
end
end Saxton.Log
