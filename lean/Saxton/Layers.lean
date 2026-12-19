import Saxton.DeleteAtom

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem inside_both (hi : a i = x) (hx : x ≠ 0)
    (ih : ∀ b : Pt K V, b x = 1 → occ (flat K a {i}) L = 0 →
      ClosedFamily K (cut x b ∘ a) (L.map (cut x b)))
    (hf : On (both K x L.length p) n u)
    (hc : Local (regularAt K a (x::L) p) (n+1) (cob u)) :
    ∃ g, On (both K x L.length p) (n-1) g ∧ ∃ z ∈ sections K (x::L) p,
      (0 < n → z = 0) ∧ ∀ l, Flag n l → u l - cob g l - z ∈
        ideal (withPart K a x L p) l ⊔ xpart K x L.length p := by
  rcases Nat.eq_zero_or_pos (occ (flat K a {i}) L) with h|h
  · cases p with
    | zero =>
      refine ⟨0,zero_on _ _,0,Submodule.zero_mem _,fun _ => rfl,?_⟩
      intro l hl
      have h₀ : cob (0:List (Finset E) → Ω K V) l = 0 := by
        simpa using (cob_sub (0:List (Finset E) → Ω K V) 0 l)
      rw [h₀,sub_zero,sub_zero]
      apply Submodule.mem_sup_right
      simpa [both,wpart] using hf _ hl
    | succ p =>
      obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hx
      exact gamma hi hx hb (ih b hb h) hf hc
  obtain ⟨g,hg,he⟩ := cone_to (u:=insert i) (s:={i}) (fun _ _ h => insert_subset_insert i h)
    (fun _ => subset_insert _ _) (fun _ => singleton_subset_iff.mpr (mem_insert_self _ _))
    (part_shift hi hx) (part_cone hi hx h) hf (with_part hx hf hc)
  exact ⟨g,hg,0,Submodule.zero_mem _,fun _ => rfl,he⟩

theorem add_atom [Infinite K] (hi : a i = x) (hx : x ≠ 0)
    (ht : ClosedFamily K a L)
    (ih : ∀ b : Pt K V, b x = 1 → occ (flat K a {i}) L = 0 →
      ClosedFamily K (cut x b ∘ a) (L.map (cut x b))) :
    ClosedFamily K a (x::L) := by
  intro p n f hf hc
  obtain ⟨g,hg,he⟩ := beta hi hx hf hc
  refine answer.lift hg (Submodule.zero_mem _) (fun _ => rfl) hc section_le he ?_
  intro u hu hl
  obtain ⟨g',hg',z,hz,hn,he'⟩ := inside_both hi hx ih hu hl
  have across (l : List (Finset E)) :
      ideal (withPart K a x L p) l ⊔ xpart K x L.length p ≤
      ideal (regularAt K a (x::L) p) l ⊔ xpart K x L.length p :=
    sup_le_sup (ideal_incl (fun _ => inf_le_left)) le_rfl
  refine answer.lift (g:=g') (fun l hh => both_le (hg' l hh)) hz hn hl section_le
    (fun l h => across l (he' l h)) ?_
  exact fun _ hf hc => delete_atom hx ht hf hc
end
end Saxton.Log
