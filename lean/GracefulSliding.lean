/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Counterexample
import GracefulSliding.Gain

/-!
# Graceful sliding

`GracefulSliding.Counterexample` proves `not_gracefulSlidingConjecture` by exhibiting a nonempty
family closed under slides on labels 0 through 52, with the star outside the family.
`GracefulSliding.ClosedFamily` proves the certificate test.

## The Consecutive Spokes Theorem

There is an absolute constant `K` such that every gracefully labeled tree
on `[0, N]` that contains the spokes `{0, 1}, …, {0, K}` can be transformed into the star at 0 by
finitely many slides (`consecutive_spokes`). `GracefulSliding.Basic` has the definitions.

The proof does linear algebra with position vectors: labels are the basis vectors of a vector space
over `ℚ`, edges are differences of labels, and two labels are in the same tree of a forest exactly
when their difference is in the span of its edges. The modules follow the outline in the note.

**Preparations**

- `GracefulSliding.Bridge`: trees as graphs and as position vectors;
- `GracefulSliding.Linear`, `GracefulSliding.Forest`: forests as independent sets of vectors.

**Exchanges in trees with almost all short spokes**

- `GracefulSliding.Primes`, `GracefulSliding.Poly`, `GracefulSliding.Branch`,
  `GracefulSliding.Grow`, `GracefulSliding.Targets`: attaching a label to a given target by sliding
  short spokes;
- `GracefulSliding.Swap`, `GracefulSliding.Lift`, `GracefulSliding.Exchange`: two such trees are
  connected by slides if they differ only at the length 1 and one other length;
- `GracefulSliding.Crossing`, `GracefulSliding.Near`, `GracefulSliding.Unique`: the same for trees
  that have the same long edges and differ at a bounded number of short lengths.

**The omission theorem** (Step 1 of the outline)

- `GracefulSliding.Generic`, `GracefulSliding.Exist`, `GracefulSliding.Value`,
  `GracefulSliding.ValueZero`: a forest with all long lengths and a few short edges determines a
  class of trees that are connected by slides, called its value;
- `GracefulSliding.Path`, `GracefulSliding.Install`, `GracefulSliding.Repair`,
  `GracefulSliding.Compare`, `GracefulSliding.ValueSucc`: this is also true if a few long lengths
  are missing (`exists_val`).

**Gaining a spoke** (Steps 2 to 5 of the outline)

- `GracefulSliding.Edges`, `GracefulSliding.Parents`: states as sets of edges, and parent edges;
- `GracefulSliding.Count`, `GracefulSliding.Reach`: every long edge is reached by a chain (Step 3);
- `GracefulSliding.Hook`, `GracefulSliding.Walk`: moving pieces to a different root, two at a time
  (Step 4);
- `GracefulSliding.Chain`, `GracefulSliding.Replace`: replacing the parent edge of a label by a
  spoke (Step 5);
- `GracefulSliding.Gain`: freeing the length of the new spoke (Step 2), and the induction.
-/

open SimpleGraph

namespace LittleGrasshopper.Sliding

/-- **The Consecutive Spokes Theorem.** There is an absolute constant `K` such that every gracefully
labeled tree on `[0, N]` that contains the spokes `{0, 1}, …, {0, K}` can be transformed into the
star at 0 by finitely many slides. -/
theorem consecutive_spokes : ∃ K : ℕ, ∀ (N : ℕ)
    (T : {T : SimpleGraph (Fin (N + 1)) // IsGraceful T}),
    (∀ i : Fin (N + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ K → T.val.Adj 0 i) →
    (slideGraph N).Reachable T ⟨starGraph 0, isGraceful_starGraph⟩ := by
  obtain ⟨M, hM⟩ := exists_linked_star
  refine ⟨M, fun N T hT ↦ ?_⟩
  obtain ⟨T, hG⟩ := T
  obtain ⟨p, hp, rfl⟩ := hG.exists_tree
  -- the position vector outside the lengths `1, …, N` does not matter
  classical
  set p' : ℕ → ℕ := fun d ↦ if d ≤ N then p d else 0 with hp'
  have h1 : ∀ d ≤ N, p' d = p d := fun d hd ↦ ite_eq_left hd
  have h2 : SStep N p p' := by
    refine ⟨hp, hp.congr fun d hd ↦ (h1 d (Finset.mem_Icc.1 hd).2).symm, 0, fun e he _ ↦ ?_⟩
    exact (h1 e (Finset.mem_Icc.1 he).2).symm
  have h3 : ∀ j, 1 ≤ j → j < M → p' j = 0 := by
    intro j hj hjM
    by_cases hjN : j ≤ N
    · have h4 := (gr_adj.1 (hT ⟨j, by omega⟩ hj hjM.le)).2
      have h5 : len ((0 : Fin (N + 1)) : ℕ) j = j := by simp [len]
      dsimp only at h4
      rw [h5] at h4
      rw [h1 j hjN, ← h4]; simp
    · exact ite_eq_right hjN
  have h4 := (Relation.ReflTransGen.single h2).trans (hM N p' h2.2.1 h3)
  have h5 := Linked.reachable h4 hp tree_zero
  have h6 : (⟨gr N 0, tree_zero.isGraceful⟩ : {T : SimpleGraph (Fin (N + 1)) // IsGraceful T}) =
      ⟨starGraph 0, isGraceful_starGraph⟩ := Subtype.ext gr_zero
  rwa [h6] at h5

end LittleGrasshopper.Sliding
