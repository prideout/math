/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Core
import Gracious.Corollaries

/-!
# Asymptotic Gracious Labelings

The results of Note 0014. A large connected bipartite graph with `m` edges, without a `K_t` minor,
in which any two vertices have at most `η m` common neighbors, has gracious labelings with
prescribed ends: one with distinct lengths and range at most `(1 + ε) m`, and one with range `m` and
at least `(1 - ε) m` distinct lengths (`theorem_1`). The corollaries are about trees, outerplanar
and planar graphs (`corollary_2`), cyclic packings (`corollary_3`), and odd-graceful and bigraceful
labelings (`corollary_4`).

No theorem is assumed: the facts about excluded minors and about matchings in hypergraphs that the
note cites are proved here, in the form that we need. The proof is spread over these modules:

- `Gracious.Basic`: the definitions and the statement of Theorem 1;
- `Gracious.Minor`, `Gracious.Separator`: graphs without a `K_t` minor are sparse, and they fall
  into small pieces if a few vertices are removed;
- `Gracious.MatchingStep`, `Gracious.MatchingNibble`, `Gracious.MatchingRandom`,
  `Gracious.Matching`: matchings in hypergraphs with small codegrees, also with restrictions that
  depend on random states;
- `Gracious.Cevian`, `Gracious.Placement`, `Gracious.Pieces`: the random positions of the pieces;
- `Gracious.Hubs`, `Gracious.Ends`, `Gracious.HubLabels`: the hubs and their labels;
- `Gracious.Product`, `Gracious.Cells`, `Gracious.Frame`, `Gracious.Chance`, `Gracious.Density`,
  `Gracious.Link`: a random placement of a piece, and the probabilities that we need;
- `Gracious.Owner`, `Gracious.Hyper`, `Gracious.Linkage`, `Gracious.Count`, `Gracious.Decode`,
  `Gracious.Assemble`: the hypergraph of all placements, the hypotheses of the matching theorem, and
  the labeling that a matching gives;
- `Gracious.Build`, `Gracious.Numbers`, `Gracious.Core`: the choice of the constants;
- `Gracious.Complete`, `Gracious.Main`: the vertices that remain, and both parts of Theorem 1;
- `Gracious.Glue`, `Gracious.Packing`, `Gracious.Corollaries`: the corollaries.
-/

namespace LittleGrasshopper.Gracious

/-- **Theorem 1.** -/
theorem theorem_1 (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∃ m₀ : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V) (A B : Set V),
      G.Connected → G.IsBipartiteWith A B → ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      m₀ ≤ G.edgeSet.ncard → CommonNeighborsLE (η * G.edgeSet.ncard) G →
      ∀ a₀ ∈ A, ∀ b₀ ∈ B,
        (∃ (N : ℕ) (f : V → ℕ), (N : ℝ) ≤ (1 + ε) * G.edgeSet.ncard ∧ IsGracious G A f N ∧
          f a₀ = 0 ∧ f b₀ = N ∧ Set.InjOn (length f) G.edgeSet) ∧
        ∃ f : V → ℕ, IsGracious G A f G.edgeSet.ncard ∧ f a₀ = 0 ∧ f b₀ = G.edgeSet.ncard ∧
          (1 - ε) * G.edgeSet.ncard ≤ (length f '' G.edgeSet).ncard :=
  asymptoticGraciousLabelings t ε hε

/-- **Theorem 1** for every class of graphs that are uniformly sparse and fall into small pieces if
a few vertices are removed. -/
theorem theorem_1_for_classes : AsymptoticGraciousLabelingsForClasses :=
  asymptoticGraciousLabelingsForClasses

/-- **Corollary 2.** -/
theorem corollary_2 :
    GraciousTrees ∧ GraciousOuterplanar ∧ GraciousPlanarGirth ∧ GraciousPlanarDegree :=
  ⟨graciousTrees asymptoticGraciousLabelings, graciousOuterplanar asymptoticGraciousLabelings,
    graciousPlanarGirth asymptoticGraciousLabelings,
    graciousPlanarDegree asymptoticGraciousLabelings⟩

/-- **Corollary 3.** -/
theorem corollary_3 : CyclicPackings := cyclicPackings asymptoticGraciousLabelings

/-- The special case of **Corollary 3** for lists of trees: there is no condition on the degrees. -/
theorem corollary_3_for_trees {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ (r : ℕ) (V : Fin r → Type) [∀ i, Finite (V i)] (T : ∀ i, SimpleGraph (V i)),
      (∀ i, (T i).IsTree) → (∀ i, (T i).edgeSet.Nonempty) → m₀ ≤ ∑ i, (T i).edgeSet.ncard →
      ∀ N x : ℕ, (1 + ε) * ∑ i, (T i).edgeSet.ncard ≤ N → 1 ≤ x →
      (∃ f : (i : Fin r) → Fin x → V i ↪ ZMod (2 * x * N + 1),
        Pairwise fun c c' : (_ : Fin r) × Fin x × ZMod (2 * x * N + 1) ↦
          Disjoint ((T c.1).map ((f c.1 c.2.1).trans (Equiv.addRight c.2.2).toEmbedding))
            ((T c'.1).map ((f c'.1 c'.2.1).trans (Equiv.addRight c'.2.2).toEmbedding))) ∧
      ∃ f : (i : Fin r) → Fin x → V i ↪ ZMod (x * N) ⊕ ZMod (x * N),
        (∀ i j, (T i).map (f i j) ≤ completeBipartiteGraph (ZMod (x * N)) (ZMod (x * N))) ∧
        Pairwise fun c c' : (_ : Fin r) × Fin x × ZMod (x * N) ↦
          Disjoint
            ((T c.1).map ((f c.1 c.2.1).trans
              (Equiv.sumCongr (Equiv.addRight c.2.2) (Equiv.addRight c.2.2)).toEmbedding))
            ((T c'.1).map ((f c'.1 c'.2.1).trans
              (Equiv.sumCongr (Equiv.addRight c'.2.2) (Equiv.addRight c'.2.2)).toEmbedding)) := by
  obtain ⟨η, hη, m₀, h⟩ := corollary_3 3 ε le_rfl hε
  refine ⟨max m₀ ⌈1 / η⌉₊, fun r V _ T hT hne hm N x hN hx ↦ ?_⟩
  have hm' : 1 ≤ η * ∑ i, ((T i).edgeSet.ncard : ℝ) := by
    rw [← div_le_iff₀' hη]
    exact_mod_cast (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans hm))
  refine h r V T (fun i ↦ (hT i).connected) (fun i ↦ (hT i).isBipartite) hne
    (fun i ↦ not_isMinor_of_isAcyclic (hT i).isAcyclic) ((le_max_left _ _).trans hm)
    (fun i u v huv ↦ ?_) N x hN hx
  have h₁ : CommonNeighborsLE 1 (T i) :=
    commonNeighborsLE_one fun u v a b huv hab hua hva hub hvb ↦ by
      have := egirth_le_four huv hab hua hva hub hvb
      rw [SimpleGraph.egirth_eq_top.2 (hT i).isAcyclic] at this
      simp at this
  exact (h₁ u v huv).trans (by exact_mod_cast hm')

/-- **Corollary 4.** -/
theorem corollary_4 : OddGracefulAndBigraceful :=
  oddGracefulAndBigraceful asymptoticGraciousLabelings

end LittleGrasshopper.Gracious
