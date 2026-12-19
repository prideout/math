import Saxton.Flags

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K M A : Type} [Field K] [AddCommGroup M] [Module K M] [Preorder A]
  {W : A → Submodule K M} {s : A} {l : List A} {f g : List A → M} {n : ℕ}

variable {U : Submodule K M}

def On (U : Submodule K M) (n : ℕ) (f : List A → M) :=
  ∀ l, Flag n l → f l ∈ U

def Local (W : A → Submodule K M) (n : ℕ) (f : List A → M) :=
  ∀ l, Flag n l → f l ∈ ideal W l

theorem cob_mem (h : Flag (n+1) l)
    (hh : ∀ r, Flag n r → r ⊆ l → f r ∈ U) : cob f l ∈ U := by
  induction n generalizing f l with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h.1
    rw [cob_cons,cob_nil,sub_zero]
    exact hh [] (by simp [Flag]) (by simp)
  | succ n ih =>
    cases l with
    | nil => simp [Flag] at h
    | cons a l =>
      obtain ⟨ha,hl⟩ := h.head
      rw [cob_cons]
      refine U.sub_mem (hh _ hl (List.subset_cons_of_subset _ (List.Subset.refl _))) ?_
      apply ih hl
      intro r hr hs
      exact hh _ (hr.cons fun x hx => ha _ (hs hx)) (List.cons_subset_cons a hs)

theorem Local.step (h : Local W n f) : Local W (n+1) (cob f) := by
  intro l hl
  refine cob_mem hl fun r hr hs => ?_
  exact ideal_le (fun _ hx => summand W (hs hx)) (h r hr)

theorem On.step (h : On U n f) : On U (n+1) (cob f) :=
  fun _ hl => cob_mem hl fun _ hr _ => h _ hr

theorem On.sub (h : On U n f) (h' : On U n g) : On U n (f - g) :=
  fun _ hl => U.sub_mem (h _ hl) (h' _ hl)

theorem Local.sub (h : Local W n f) (h' : Local W n g) : Local W n (f - g) :=
  fun _ hl => (ideal W _).sub_mem (h _ hl) (h' _ hl)

theorem Local.change (h : Local W (n+1) (cob f)) (hg : Local W n g) :
    Local W (n+1) (cob (f-g)) := by
  intro l hl
  rw [cob_sub]
  exact (ideal W _).sub_mem (h _ hl) (hg.step _ hl)

theorem Local.correct (h : Local W n (cob f)) (g : List A → M) :
    Local W n (cob (f-cob g)) := by
  intro l hl
  rw [cob_sub,cob_cob,sub_zero]
  exact h _ hl
end
end Saxton.Log
