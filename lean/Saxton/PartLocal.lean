import Saxton.Beta

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

section
variable {M T S : Type} [AddCommGroup M] [Module K M]
  [AddCommGroup T] [Module K T] {W : S → Submodule K M}

theorem ideal_map {c : List S} {Z : Submodule K T}
    (φ : M →ₗ[K] T) (h : ∀ s ∈ c, ∀ f ∈ W s, φ f ∈ Z)
    {v : M} (hv : v ∈ ideal W c) : φ v ∈ Z := by
  have hl : ideal W c ≤ Z.comap φ :=
    ideal_le fun s hs f hf => h s hs f hf
  exact hl hv

theorem ideal_incl {c : List S} {Z : S → Submodule K M} (h : ∀ s, W s ≤ Z s) :
    ideal W c ≤ ideal Z c := ideal_le fun s hs => (h s).trans (summand Z hs)
end

def withPart (K : Type) [Field K] [Module K V] (a : E → V) (x : V)
    (L : List V) (p : ℕ) (s : Finset E) :=
  regularAt K a (x::L) p s ⊓ both K x L.length p

omit [DecidableEq E] in
theorem with_part (hx : x ≠ 0) (hf : On (both K x L.length p) n u)
    (hc : Local (regularAt K a (x::L) p) (n+1) (cob u)) :
    Local (withPart K a x L p) (n+1) (cob u) := by
  intro l hl
  obtain ⟨b,hb,ha⟩ := adapt_flag (K:=K) a hl.2 hx
  have he := ((both_iff hb).mp (hf.step l hl)).2
  let φ : Ω K V →ₗ[K] Ω K V := LinearMap.id - project (cut x b)
  have hφ : φ (cob u l) = cob u l := by
    change cob u l - _ = _
    exact sub_eq_self.mpr he
  rw [← hφ]
  apply ideal_map φ _ (hc _ hl)
  intro s hs f h
  refine summand (withPart K a x L p) hs ⟨?_,left_over hb (reg_le h)⟩
  exact (regularAt K a (x::L) p s).sub_mem h ((mem_forms.mp h).map (ha s hs).preserves)

theorem wpart_remove (hb : b x = 1) (hh : f ∈ both K x N p) :
    f - wedge x (residue x b f) ∈ xpart K x N p := by
  obtain ⟨hf,h₀⟩ := (both_iff hb).mp hh
  obtain ⟨g,hg,_,he⟩ := hf.divide (adapt_bot x b)
  rw [extra_def,h₀,sub_zero] at he
  exact ⟨g,hg.degree,he.symm⟩
end
end Saxton.Log
