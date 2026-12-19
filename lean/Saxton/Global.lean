import Saxton.Residue

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

/-- Choose for each atom either its linear form or its differential.
Combinations of the resulting products are global logarithmic forms
written with the common denominator suppressed. -/
inductive Global : List V → ℕ → Ω K V → Prop
  | unit : Global [] 0 (un : Ω K V)
  | times {L : List V} {p : ℕ} {f : Ω K V} (x : V) :
      Global L p f → Global (x::L) p (tens x f)
  | out {L : List V} {p : ℕ} {f : Ω K V} (x : V) :
      Global L p f → Global (x::L) (p+1) (wedge x f)
  | zero {L : List V} {p : ℕ} : Global L p (0 : Ω K V)
  | add {L : List V} {p : ℕ} {f g : Ω K V} :
      Global L p f → Global L p g → Global L p (f+g)
  | smul {L : List V} {p : ℕ} {f : Ω K V} (c : K) :
      Global L p f → Global L p (c • f)

def sections (K : Type) [Field K] [Module K V] (L : List V) (p : ℕ) :
    Submodule K (Ω K V) where
  carrier := {f | Global L p f}
  zero_mem' := Global.zero
  add_mem' := Global.add
  smul_mem' := fun c _ h => Global.smul c h

theorem mem_sections : f ∈ sections K L p ↔ Global L p f := Iff.rfl

theorem Global.fit (F : Submodule K V) (h : Global L p f) :
    Fit F L.length p (occ F L) f := by
  induction h with
  | unit => exact .unit
  | times x _ i => rw [occ_cons];exact Fit.times x i
  | out x _ i => rw [occ_cons];exact Fit.out x i
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | smul c _ i => exact .scale c i

omit [DecidableEq E] in
theorem section_le (s : Finset E) : sections K L p ≤ regularAt K a L p s :=
  fun _ h => (mem_sections.mp h).fit _

theorem Global.lift (P : V →ₗ[K] V) (h : Global (L.map P) p f) :
    ∃ g, Global L p g ∧ project P g = f := by
  generalize he : L.map P = A at h
  induction h generalizing L with
  | unit =>
    have := List.map_eq_nil_iff.mp he
    subst L
    exact ⟨un,.unit,project_un P⟩
  | times x _ i =>
    cases L with
    | nil => contradiction
    | cons y L =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj he
      obtain ⟨g,hg,rfl⟩ := i h₂
      exact ⟨tens y g,.times y hg,by rw [project_tens,h₁]⟩
  | out x _ i =>
    cases L with
    | nil => contradiction
    | cons y L =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj he
      obtain ⟨g,hg,rfl⟩ := i h₂
      exact ⟨wedge y g,.out y hg,by rw [project_wedge,h₁]⟩
  | zero => exact ⟨0,.zero,map_zero _⟩
  | add _ _ i j =>
    obtain ⟨g,hg,rfl⟩ := i he
    obtain ⟨g',hg',rfl⟩ := j he
    exact ⟨g+g',hg.add hg',map_add _ _ _⟩
  | smul c _ i =>
    obtain ⟨g,hg,rfl⟩ := i he
    exact ⟨c • g,.smul c hg,map_smul _ _ _⟩
end
end Saxton.Log
