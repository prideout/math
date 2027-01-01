/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# Gracefully labeled trees and slides

The definitions of Note 0016: gracefully labeled trees on `[0, N]`, slides, the slide graph, and the
statement of the Graceful Sliding Conjecture.
-/

open SimpleGraph

namespace LittleGrasshopper.Sliding

variable {N : ℕ} {T T' : SimpleGraph (Fin (N + 1))}

/-- The length `|i - j|` of the edge `ij`. -/
def length : Sym2 (Fin (N + 1)) → ℕ :=
  Sym2.lift ⟨fun i j ↦ ((i : ℤ) - j).natAbs, fun i j ↦ by dsimp only; omega⟩

/-- A gracefully labeled tree on `[0, N]`: a spanning tree with exactly one edge of each length
`1, …, N`. -/
structure IsGraceful (T : SimpleGraph (Fin (N + 1))) : Prop where
  isTree : T.IsTree
  existsUnique_length : ∀ d, 1 ≤ d → d ≤ N → ∃! e, e ∈ T.edgeSet ∧ length e = d

/-- `T'` is obtained from `T` by a slide: an edge is replaced by a different edge of the same
length, such that the result is again a tree. -/
def Slide (T T' : SimpleGraph (Fin (N + 1))) : Prop :=
  T'.IsTree ∧ ∃ e ∈ T.edgeSet, ∃ e', e' ≠ e ∧ length e' = length e ∧
    T'.edgeSet = insert e' (T.edgeSet \ {e})

/-- The slide graph: its vertices are the gracefully labeled trees on `[0, N]`, and two of them are
adjacent if one is obtained from the other by a slide. -/
def slideGraph (N : ℕ) : SimpleGraph {T : SimpleGraph (Fin (N + 1)) // IsGraceful T} :=
  .fromRel fun T T' ↦ Slide T.val T'.val

/-- The **Graceful Sliding Conjecture**, refuted in `GracefulSliding.Counterexample`. -/
def GracefulSlidingConjecture : Prop := ∀ N ≥ 1, (slideGraph N).Connected

theorem length_mk (i j : Fin (N + 1)) : length s(i, j) = ((i : ℤ) - j).natAbs := rfl

theorem length_mem {e : Sym2 (Fin (N + 1))} (he : e ∈ T.edgeSet) : 1 ≤ length e ∧ length e ≤ N := by
  induction e with
  | _ i j =>
    have h1 : (i : ℕ) ≠ j := fun h ↦ (T.mem_edgeSet.1 he).ne (Fin.ext h)
    rw [length_mk]; omega

/-- The star at 0 is a gracefully labeled tree. -/
theorem isGraceful_starGraph : IsGraceful (starGraph (0 : Fin (N + 1))) := by
  refine ⟨isTree_starGraph 0, fun d h1 h2 ↦ ⟨s(0, ⟨d, by omega⟩), ⟨?_, ?_⟩, ?_⟩⟩
  · rw [mem_edgeSet, starGraph_adj, Ne, Fin.ext_iff]
    exact ⟨by simp; omega, .inl rfl⟩
  · rw [length_mk]; simp
  · intro e he
    induction e with
    | _ i j =>
      obtain ⟨h3, h4⟩ := he
      rw [mem_edgeSet, starGraph_adj] at h3
      rw [length_mk] at h4
      rw [Sym2.eq_iff]
      rcases h3.2 with h5 | h5 <;> subst h5
      · exact .inl ⟨rfl, Fin.ext (by simp at h4 ⊢; omega)⟩
      · exact .inr ⟨Fin.ext (by simp at h4 ⊢; omega), rfl⟩

/-- A slide of a gracefully labeled tree gives a gracefully labeled tree. -/
theorem IsGraceful.slide (h : IsGraceful T) (hs : Slide T T') : IsGraceful T' := by
  obtain ⟨h1, e, he, e', hne, hl, hE⟩ := hs
  refine ⟨h1, fun d hd hdN ↦ ?_⟩
  obtain ⟨f, ⟨hf, hfd⟩, hu⟩ := h.existsUnique_length d hd hdN
  rw [hE]
  by_cases hed : length e = d
  · have h2 := hu e ⟨he, hed⟩
    refine ⟨e', ⟨Set.mem_insert _ _, hl.trans hed⟩, fun g hg ↦ ?_⟩
    rcases hg.1 with h3 | h3
    · exact h3
    · exact absurd ((hu g ⟨h3.1, hg.2⟩).trans h2.symm) h3.2
  · refine ⟨f, ⟨.inr ⟨hf, fun h2 ↦ hed ?_⟩, hfd⟩, fun g hg ↦ ?_⟩
    · rw [Set.mem_singleton_iff.1 h2] at hfd; exact hfd
    · rcases hg.1 with h3 | h3
      · exact absurd (hl.symm.trans (h3 ▸ hg.2)) hed
      · exact hu g ⟨h3.1, hg.2⟩

end LittleGrasshopper.Sliding
