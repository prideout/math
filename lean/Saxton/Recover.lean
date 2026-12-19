import Saxton.Restrict

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem xpart_sub (x : V) (f : Ω K V) (h : Degree N p f) :
    wedge x f - wedge x (project (cut x b) f) ∈ xpart K x N (p+1) := by
  obtain ⟨g,hg,h₀,he⟩ := h.divide (adapt_bot x b)
  have hh : Degree N (p+1) (wedge x g) := by
    by_cases hn : N = 0
    · rw [h₀ hn,map_zero];exact .zero
    have hf := (Fit.out x hg).degree
    rwa [Nat.sub_add_cancel (show 1 ≤ N by omega)] at hf
  refine ⟨_,hh,?_⟩
  rw [← wedge_tens,← he,extra_def,map_sub,map_sub,wedge_twice,sub_zero]

theorem shifted_sum (hshift : ∀ z, withPart K a x L p (insert i z) ≤
    withPart K a x L p z ⊔ xpart K x L.length p) :
    ideal (withPart K a x L p) (l.map (insert i)) ≤
      ideal (withPart K a x L p) l ⊔ xpart K x L.length p := by
  apply ideal_le
  intro s hs
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
  exact (hshift z).trans (sup_le_sup (summand _ hz) le_rfl)

theorem recover (hi : a i = x) (hx : x ≠ 0) (hb : b x = 1)
    (hf : f ∈ both K x L.length (p+1))
    (h₁ : Degree L.length p g)
    {v : Ω K V}
    (h : residue x b f - v - project (cut x b) g ∈
      ideal (regularAt K (cut x b ∘ a) (L.map (cut x b)) p) l) :
    f - wedge x v - wedge x g ∈ ideal (withPart K a x L (p+1)) l ⊔ xpart K x L.length (p+1) := by
  have hh := shifted_sum (l:=l) (part_shift hi hx) (wedge_local hi hb h)
  rw [map_sub,map_sub] at hh
  have h₀ := wpart_remove hb hf
  have h₂ := xpart_sub (b:=b) x g h₁
  have h₃ := (ideal (withPart K a x L (p+1)) l ⊔ xpart K x L.length (p+1) :
    Submodule K (Ω K V)).add_mem hh (Submodule.mem_sup_right
      ((xpart K x _ _).sub_mem h₀ h₂))
  convert h₃ using 1
  abel
end
end Saxton.Log
