import Saxton.Recover

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem lift_section (h : f ∈ sections K (L.map P) p) (hz : 0 < n → f = 0) :
    ∃ g, Global L p g ∧ (0 < n → g = 0) ∧ project P g = f := by
  by_cases hn : 0 < n
  · exact ⟨0,.zero,fun _ => rfl,by rw [map_zero,hz hn]⟩
  obtain ⟨g,hg,he⟩ := (mem_sections.mp h).lift P
  exact ⟨g,hg,fun h => (hn h).elim,he⟩

theorem gamma (hi : a i = x) (hx : x ≠ 0) (hb : b x = 1)
    (ih : ClosedFamily K (cut x b ∘ a) (L.map (cut x b)))
    (hf : On (both K x L.length (p+1)) n u)
    (hc : Local (regularAt K a (x::L) (p+1)) (n+1) (cob u)) :
    ∃ g, On (both K x L.length (p+1)) (n-1) g ∧ ∃ z ∈ sections K (x::L) (p+1),
      (0 < n → z = 0) ∧ ∀ l, Flag n l → u l - cob g l - z ∈
        ideal (withPart K a x L (p+1)) l ⊔ xpart K x L.length (p+1) := by
  have h' : On (space K V (L.map (cut x b)).length p) n
      (fun l => residue x b (u (l.map (insert i)))) := by
    rw [List.length_map]
    intro l hl
    have hu := (both_iff hb).mp (hf _ (hl.shift (fun _ _ h => insert_subset_insert i h)))
    exact (hu.1.res (adapt_bot x b)).degree
  obtain ⟨g,hg,z,hz,hn,h⟩ := ih p n _ h' (residual_cob hi hb hc)
  obtain ⟨v,hv,hv₀,rfl⟩ := lift_section hz hn
  rw [List.length_map] at hg
  let gg := fun l => wedge x (g l)
  have hgg : On (both K x L.length (p+1)) (n-1) gg := fun _ hl => w_mem (hg _ hl)
  have he (l) (hl : Flag n l) :
      u (l.map (insert i)) - cob gg l - wedge x v ∈
        ideal (withPart K a x L (p+1)) l ⊔ xpart K x L.length (p+1) := by
    have heq : cob gg l = wedge x (cob g l) := cob_map g (wedge x).toAddMonoidHom l
    rw [heq]
    exact recover hi hx hb (hf _ (hl.shift (fun _ _ h => insert_subset_insert i h)))
      (hv.fit ⊥).degree (h l hl)
  obtain ⟨g',h₁,h₂⟩ := slide_to (u:=insert i) (fun _ _ h => insert_subset_insert i h)
    (fun _ => subset_insert _ _) (part_shift hi hx) hf (with_part hx hf hc) hgg he
  exact ⟨g',h₁,_,Global.out x hv,fun h => by rw [hv₀ h,map_zero],h₂⟩
end
end Saxton.Log
