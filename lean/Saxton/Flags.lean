import Saxton.Core
import Mathlib.LinearAlgebra.Span.Basic

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
/-- Augmented cochains. Only nondecreasing lists of the specified
length are tested. Allowing repeated entries simplifies insertion maps. -/
def cob {A M : Type} [AddCommGroup M] (f : List A → M) : List A → M
  | [] => 0
  | s :: l => f l - cob (fun u => f (s :: u)) l

section
variable {A M N : Type} [AddCommGroup M] [AddCommGroup N]

@[simp] theorem cob_nil (f : List A → M) : cob f [] = 0 := rfl

theorem cob_cons (f : List A → M) (s : A) (l : List A) :
    cob f (s :: l) = f l - cob (fun u => f (s :: u)) l := rfl

theorem cob_map (f : List A → M) (p : M →+ N) (l : List A) :
    cob (fun u => p (f u)) l = p (cob f l) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih => rw [cob_cons,cob_cons, map_sub];rw [← ih (fun u => f (a::u))]

theorem cob_sub (f g : List A → M) (l : List A) :
    cob (f-g) l = cob f l - cob g l := by
  induction l generalizing f g with
  | nil => simp
  | cons a l ih =>
    rw [cob_cons,cob_cons,cob_cons]
    have h := ih (fun u => f (a::u)) (fun u => g (a::u))
    change f l - g l - cob ((fun u => f (a::u)) - (fun u => g (a::u))) l = _
    rw [h];abel

theorem cob_cob (f : List A → M) (l : List A) : cob (cob f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [cob_cons]
    have he : (fun u => cob f (a::u)) = f - cob (fun u => f (a::u)) := rfl
    rw [he,cob_sub,ih,sub_zero,sub_self]
end
variable {K M A : Type} [Field K] [AddCommGroup M] [Module K M] [Preorder A]
  {W : A → Submodule K M} {s : A} {l : List A} {f g : List A → M} {n : ℕ}

def Flag (n : ℕ) (l : List A) := l.length = n ∧ l.Pairwise (· ≤ ·)

theorem Flag.head (h : Flag (n+1) (s::l)) : (∀ a ∈ l, s ≤ a) ∧ Flag n l := by
  simpa [Flag,List.pairwise_cons,and_left_comm,and_assoc] using h

theorem Flag.cons (h : Flag n l) (hs : ∀ a ∈ l, s ≤ a) : Flag (n+1) (s::l) :=
  ⟨by simp [h.1],List.pairwise_cons.mpr ⟨hs,h.2⟩⟩

omit [Preorder A]
def ideal (W : A → Submodule K M) : List A → Submodule K M
  | [] => ⊥
  | s::l => W s ⊔ ideal W l

theorem summand (W : A → Submodule K M) (h : s ∈ l) : W s ≤ ideal W l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [ideal]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_sup_left
    exact (ih h).trans le_sup_right

theorem ideal_le {U : Submodule K M} (h : ∀ s ∈ l, W s ≤ U) : ideal W l ≤ U := by
  induction l with
  | nil => exact bot_le
  | cons s l ih =>
    rw [ideal]
    exact sup_le (h _ (by simp)) (ih fun a ha => h _ (List.mem_cons_of_mem _ ha))
end
end Saxton.Log
