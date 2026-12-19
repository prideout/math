import Saxton.Layers

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem Fit.constant (h : Fit F N p q f) (hN : N = 0) : Global [] p f := by
  induction h with
  | unit => exact .unit
  | times | out => contradiction
  | zero => exact .zero
  | add _ _ i j => exact (i hN).add (j hN)
  | scale c _ i => exact .smul c (i hN)
  | relax _ _ i => exact i hN

omit [DecidableEq E] in
theorem no_atoms (a : E → V) : ClosedFamily K a [] := by
  intro p n f hf _
  cases n with
  | zero =>
    refine ⟨0,zero_on _ _,f [],(mem_forms.mp (hf _ (by simp [Flag]))).constant rfl,
      fun h => by omega,?_⟩
    intro l hl
    rw [List.eq_nil_of_length_eq_zero hl.1,cob_nil,sub_zero,sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    apply answer.of_local
    intro l hl
    cases l with
    | nil => simp [Flag] at hl
    | cons s l =>
      exact summand _ List.mem_cons_self ((mem_forms.mp (hf _ hl)).free _)

/-- Every positive-degree cocycle for these order conditions is a
coboundary. In degree zero the simultaneous conditions give precisely
the span of products with a differential in each selected position. -/
theorem horizontal [Infinite K] (h : valid a L) : ClosedFamily K a L := by
  induction hn : L.length generalizing L a with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hn]
    exact no_atoms a
  | succ n ih =>
    cases L with
    | nil => contradiction
    | cons x L =>
      obtain ⟨hx,i,hi⟩ := h x List.mem_cons_self
      have hv : valid a L := fun _ hv => h _ (List.mem_cons_of_mem _ hv)
      have he := Nat.succ.inj hn
      apply add_atom hi hx (ih hv he)
      intro b _ h₀
      exact ih (project_valid hi b hv h₀) (by rw [List.length_map,he])
end
end Saxton.Log
