import Saxton.Correction

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K M A : Type} [Field K] [AddCommGroup M] [Module K M] [Preorder A]
  {W : A → Submodule K M} {s : A} {l : List A} {f g : List A → M} {n : ℕ}

variable {U B G : Submodule K M} {u : A → A} {a : M}

theorem slide_to (hu : Monotone u) (hu' : ∀ s, s ≤ u s)
    (hshift : ∀ s, W (u s) ≤ W s ⊔ B)
    (hf : On U n f) (hc : Local W (n+1) (cob f))
    (hg : On U (n-1) g)
    (hp : ∀ l, Flag n l → f (l.map u) - cob g l - a ∈ ideal W l ⊔ B) :
    ∃ g', On U (n-1) g' ∧ ∀ l, Flag n l → f l - cob g' l - a ∈ ideal W l ⊔ B := by
  have h : On U (n-1) (prism u f) := by
    cases n with
    | zero =>
      intro l hl
      have he := List.eq_nil_of_length_eq_zero hl.1
      rw [he,prism]; exact U.zero_mem
    | succ n => exact On.prism_mem' hu hu' hf
  refine ⟨g - prism u f,hg.sub h,?_⟩
  intro l hl
  have hh : prism u (cob f) l ∈ ideal W l ⊔ B := by
    refine prism_mem hu hu' hl fun r hr hs => ideal_le ?_ (hc r hr)
    intro z hz
    rcases hs z hz with h₁|h₂
    · exact (summand W h₁).trans le_sup_left
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h₂
    exact (hshift y).trans (sup_le_sup (summand W hy) le_rfl)
  rw [cob_sub,eq_sub_of_add_eq (prism_boundary u f l)]
  convert (ideal W l ⊔ B : Submodule K M).sub_mem (hp l hl) hh using 1
  abel

theorem cone_to (hu : Monotone u) (hu' : ∀ s, s ≤ u s) (ha : ∀ z, s ≤ u z)
    (hshift : ∀ z, W (u z) ≤ W z ⊔ B) (hs : W s ≤ B)
    (hf : On U n f) (hc : Local W (n+1) (cob f)) :
    ∃ g, On U (n-1) g ∧ ∀ l, Flag n l → f l - cob g l - 0 ∈ ideal W l ⊔ B := by
  cases n with
  | zero =>
    refine ⟨0,zero_on _ _,?_⟩
    intro l hl
    obtain rfl := List.eq_nil_of_length_eq_zero hl.1
    have h := hc [s] (by simp [Flag])
    simp [cob_cons,ideal] at h ⊢
    exact hs h
  | succ n =>
    let g := fun l : List A => f (s :: l.map u)
    have h (l) (hl : Flag (n+1) l) : Flag (n+1+1) (s :: l.map u) :=
      (hl.shift hu).cons fun x hx => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx;exact ha y
    have hg : On U n g := by
      intro l hl
      exact hf _ ((hl.shift hu).cons fun x hx => by
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx;exact ha y)
    apply slide_to hu hu' hshift hf hc hg
    intro l hl
    have he := hc _ (h _ hl)
    rw [cob_cons,ideal] at he
    change _ - cob (pull u (fun l => f (s::l))) l - 0 ∈ _
    rw [sub_zero,cob_pull]
    refine (sup_le (hs.trans le_sup_right) (ideal_le ?_)) he
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (hshift y).trans (sup_le_sup (summand W hy) le_rfl)
end
end Saxton.Log
