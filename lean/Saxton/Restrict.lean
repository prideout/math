import Saxton.Global

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

def ClosedFamily (K : Type) [Field K] [Module K V] (a : E → V) (L : List V) :=
  ∀ (p n : ℕ) (u : List (Finset E) → Ω K V), On (space K V L.length p) n u →
    Local (regularAt K a L p) (n+1) (cob u) →
    answer (space K V L.length p) (sections K L p) (regularAt K a L p) n u

theorem residual_map (hi : a i = x) (hb : b x = 1)
    (h : f ∈ regularAt K a (x::L) (p+1) (insert i s)) :
    residue x b f ∈ regularAt K (cut x b ∘ a) (L.map (cut x b)) p s := by
  rw [regularAt,List.length_map,project_count hi hb]
  apply reg_residue h (hi ▸ mem_flat K (mem_insert_self i s) a)
  intro v hv
  rw [← project_test hi hb]
  exact hv

theorem residual_local (hi : a i = x) (hb : b x = 1)
    (h : f ∈ ideal (regularAt K a (x::L) (p+1)) (l.map (insert i))) :
    residue x b f ∈ ideal (regularAt K (cut x b ∘ a) (L.map (cut x b)) p) l := by
  refine ideal_map _ ?_ h
  intro s hs v hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact summand _ hr (residual_map hi hb hv)

theorem residual_cob (hi : a i = x) (hb : b x = 1)
    (hc : Local (regularAt K a (x::L) (p+1)) n (cob u)) :
    Local (regularAt K (cut x b ∘ a) (L.map (cut x b)) p) n
      (cob fun l => residue x b (u (l.map (insert i)))) := by
  intro l hl
  have he := cob_map (pull (insert i) u) (residue x b).toAddMonoidHom l
  rw [cob_pull] at he
  exact he.symm ▸ residual_local hi hb (hc _ (hl.shift (fun _ _ h => insert_subset_insert i h)))

theorem wedge_local (hi : a i = x) (hb : b x = 1)
    (h : f ∈ ideal (regularAt K (cut x b ∘ a) (L.map (cut x b)) p) l) :
    wedge x f ∈ ideal (withPart K a x L (p+1)) (l.map (insert i)) := by
  refine ideal_map (wedge x) ?_ h
  intro s hs v hv
  have hm : flat K (cut x b ∘ a) s ≤ flat K a (insert i s) := by
    rw [← projected_flat hi hb]
    exact Submodule.map_le_iff_le_comap.mpr
      (fun w hw => (show Adapt x b (flat K a (insert i s)) from
        fun _ _ _ => hi ▸ mem_flat K (mem_insert_self i s) a).preserves w hw)
  rw [regularAt,List.length_map,project_count hi hb] at hv
  refine summand _ (List.mem_map_of_mem hs) ⟨?_,w_mem (mem_forms.mp hv).degree⟩
  have hh := (mem_forms.mp hv).map (P:=LinearMap.id) (G:=flat K a (insert i s)) (fun _ h => hm h)
  have he : project (LinearMap.id : V →ₗ[K] V) v = v := by
    ext t l
    change v t (l.map _) = v t l
    rw [show (fun s : Pt K V => s.comp (LinearMap.id : V →ₗ[K] V)) = id from rfl,List.map_id]
  rw [he] at hh
  rw [regularAt,occ_cons]
  exact Fit.out x hh
end
end Saxton.Log
