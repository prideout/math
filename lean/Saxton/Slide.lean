import Saxton.Cochain
import Saxton.Prism

namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K M A : Type} [Field K] [AddCommGroup M] [Module K M] [Preorder A]
  {W : A → Submodule K M} {s : A} {l : List A} {f g : List A → M} {n : ℕ}

variable {u : A → A} {U : Submodule K M}

theorem Flag.shift (h : Flag n l) (hu : Monotone u) : Flag n (l.map u) :=
  ⟨by simp [h.1],List.pairwise_map.mpr (h.2.imp fun h => hu h)⟩

theorem prism_mem (hu : Monotone u) (hu' : ∀ s, s ≤ u s) (hl : Flag n l)
    (hh : ∀ r, Flag (n+1) r → (∀ z ∈ r, z ∈ l ∨ z ∈ l.map u) → f r ∈ U) :
    prism u f l ∈ U := by
  induction l generalizing n f with
  | nil => exact U.zero_mem
  | cons s l ih =>
    cases n with
    | zero => simp [Flag] at hl
    | succ n =>
      have he := (hl.shift hu)
      rw [List.map_cons] at he
      obtain ⟨hs,ht⟩ := hl.head
      have ha (x) (hx : x ∈ l.map u) : s ≤ x := by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact (hs y hy).trans (hu' _)
      rw [prism]
      apply U.sub_mem
      · refine hh _ (he.cons ?_) ?_
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact hu' _
          exact ha x hx
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Or.inl (by simp)
        exact Or.inr (by simpa only [List.map_cons] using hx)
      · apply ih ht
        intro r hr h
        refine hh _ (hr.cons ?_) ?_
        · exact fun x hx => (h x hx).elim (hs x) (ha x)
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Or.inl (by simp)
        exact (h x hx).imp (List.mem_cons_of_mem _) (by rw [List.map_cons];exact List.mem_cons_of_mem _)

theorem On.prism_mem' (hu : Monotone u) (hu' : ∀ s, s ≤ u s)
    (h : On U (n+1) f) : On U n (prism u f) :=
  fun _ hl => prism_mem hu hu' hl fun _ hr _ => h _ hr
end
end Saxton.Log
