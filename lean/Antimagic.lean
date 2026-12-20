/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Saxton.Squarefree
import Saxton.Top

/-!
# The Antimagic Graph Conjecture

An *antimagic labeling* of a finite simple graph `G = (V, E)` with `m = |E|` edges is a bijection
`ℓ : E → {1, ..., m}` such that the induced vertex sums

`s(v) = ∑_{e ∋ v} ℓ(e)`

are pairwise distinct across all `v ∈ V`. Hartsfield and Ringel (1990) conjectured that every
finite connected simple graph other than `K₂` is antimagic.

This file formalizes `vertexSum`, `IsAntimagicLabeling`, `IsAntimagic`, and `AntimagicConjecture`
using Mathlib's `SimpleGraph`, proves the impossibility of `K₂`, the vertex-sum handshaking
identity, a computable `Finset` criterion, concrete examples (including the Petersen graph), and
general antimagic labelings for all paths `Pₙ` (`isAntimagic_pathGraph`) and cycles `Cₙ`
(`isAntimagic_cycleGraph`) with `n ≥ 3`.

It also proves two list-antimagic theorems with arbitrary real vertex offsets:
- **Theorem 1** (`exists_list_antimagic`, `exists_vertexSum_injective`): for every connected graph
  with `n ≥ 3` vertices and `m` edges, lists of `m + k` real numbers suffice whenever
  `k * m ≥ n * (n - 1)`, using Cinna Davis's formalization of the Saxton–Yu permanent conjecture
  in `Saxton`.
- **Lemma 2, Theorem 3, and Lemma 4** (`exists_list_antimagic_of_treeCoeff`,
  `mvPolynomial_coeff_eq_sum_eval`, `natAbs_treeCoeff_starGraph`, `exists_list_antimagic_universal`,
  `exists_vertexSum_injective_universal`, `treeCoeff_eq_zero_of_edge_reversing_aut`): a spanning
  tree `T` with `treeCoeff T ≠ 0` gives lists of size `m + 1`; evaluating `treeCoeff` on stars
  `K_{1, m}` via Alon's multivariate coefficient formula on `(m + 1)`-st roots of unity gives
  `|treeCoeff (starGraph m)| = m!` for even `m` and `0` for odd `m`, yielding `m + 1` labels for
  all odd-order graphs with a universal vertex; and any tree with an edge-reversing automorphism
  has `treeCoeff T = 0`.
-/

open Finset SimpleGraph

namespace LittleGrasshopper

/-- The sum of edge labels incident to vertex `v` under an edge labeling `ℓ`. -/
def vertexSum {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (ℓ : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, ℓ e

/-- An antimagic labeling of `G` maps `G.edgeSet` bijectively onto `{1, ..., |E|}` so that
all vertex sums are pairwise distinct. -/
def IsAntimagicLabeling {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] [G.LocallyFinite]
    (ℓ : Sym2 V → ℕ) : Prop :=
  Set.BijOn ℓ G.edgeSet (Set.Icc 1 #G.edgeFinset) ∧
    Function.Injective (vertexSum G ℓ)

/-- A finite simple graph is antimagic if it admits an antimagic labeling. -/
def IsAntimagic {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] [G.LocallyFinite] : Prop :=
  ∃ ℓ, IsAntimagicLabeling G ℓ

/-- **Antimagic Graph Conjecture** (Hartsfield and Ringel, 1990):
Every finite connected simple graph not isomorphic to `K₂` is antimagic. -/
def AntimagicConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ Nonempty (G ≃g completeGraph (Fin 2)) → IsAntimagic G

/-! ### Basic Obstructions and Identities -/

/-- On `K₂`, both vertices have the exact same incidence set `{s(0, 1)}`, so every edge labeling
gives equal vertex sums at `0` and `1`. Hence `K₂` is not antimagic. -/
theorem not_isAntimagic_completeGraph_two : ¬ IsAntimagic (completeGraph (Fin 2)) := by
  rintro ⟨ℓ, -, hinj⟩
  have hinc : (completeGraph (Fin 2)).incidenceFinset 0 =
      (completeGraph (Fin 2)).incidenceFinset 1 := by decide
  have hsum : vertexSum (completeGraph (Fin 2)) ℓ 0 =
      vertexSum (completeGraph (Fin 2)) ℓ 1 := by
    simp only [vertexSum, hinc]
  exact absurd (hinj hsum) (by decide)

/-- Among connected graphs on a finite vertex type `V`, being isomorphic to `K₂` is equivalent
to having exactly two vertices. -/
theorem connected_iso_completeGraph_two_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    Nonempty (G ≃g completeGraph (Fin 2)) ↔ Fintype.card V = 2 := by
  classical
  constructor
  · rintro ⟨e⟩
    simpa using Fintype.card_congr e.toEquiv
  · intro hcard
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro a b
    constructor
    · intro h
      have hne : a ≠ b := fun hab ↦ by subst hab; simp at h
      rcases hconn a b with ⟨p⟩
      induction p with
      | nil => exact absurd rfl hne
      | @cons u w z hadj _ _ =>
        by_cases hwz : w = z
        · subst hwz; exact hadj
        · exfalso
          have h1 : e u ≠ e w := e.injective.ne hadj.ne
          have h2 : e u ≠ e z := e.injective.ne hne
          have h3 : e w ≠ e z := e.injective.ne hwz
          revert h1 h2 h3
          generalize e u = x, e w = y, e z = t
          decide +revert
    · intro hadj
      exact e.injective.ne hadj.ne

/-- Double-counting edge weights across endpoints: summing `vertexSum` over all vertices counts
each edge label twice. -/
theorem sum_vertexSum_eq_two_mul_sum_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℕ) :
    ∑ v : V, vertexSum G ℓ v = 2 * ∑ e ∈ G.edgeFinset, ℓ e := by
  classical
  simp_rw [vertexSum, incidenceFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.sum_filter]
  have hfilter : ({v ∈ (Finset.univ : Finset V) | v ∈ e}) = e.toFinset := by
    ext v; simp
  have hcard : ({v ∈ (Finset.univ : Finset V) | v ∈ e}).card = 2 := by
    rw [hfilter]
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeFinset he)
  rw [Finset.sum_const, hcard, smul_eq_mul]

/-- For any antimagic labeling of a graph with `m` edges, the sum of all vertex sums equals
`m * (m + 1)`. -/
theorem sum_vertexSum_of_isAntimagicLabeling {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : Sym2 V → ℕ}
    (hℓ : IsAntimagicLabeling G ℓ) :
    ∑ v : V, vertexSum G ℓ v = #G.edgeFinset * (#G.edgeFinset + 1) := by
  classical
  rw [sum_vertexSum_eq_two_mul_sum_edges]
  have hbij : Finset.image ℓ G.edgeFinset = Finset.Icc 1 #G.edgeFinset := by
    ext x
    simp only [Finset.mem_image, mem_edgeFinset, Finset.mem_Icc]
    have := hℓ.1.image_eq
    rw [Set.ext_iff] at this
    simpa [Set.mem_image, Set.mem_Icc] using this x
  have hinj : Set.InjOn ℓ (G.edgeFinset : Set (Sym2 V)) := by
    simpa [coe_edgeFinset] using hℓ.1.injOn
  have hsum : ∑ e ∈ G.edgeFinset, ℓ e = ∑ k ∈ Finset.Icc 1 #G.edgeFinset, k := by
    rw [← hbij, Finset.sum_image hinj]
  rw [hsum]
  set m := #G.edgeFinset
  have hIco : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
  rw [hIco]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega), Nat.mul_add, ih]
    ring

/-- By the finite pigeonhole principle, `ℓ` maps `G.edgeSet` bijectively onto `{1, ..., |E|}`
if and only if the finset image `G.edgeFinset.image ℓ` equals `Finset.Icc 1 #G.edgeFinset`. -/
theorem isAntimagicLabeling_iff_finset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℕ) :
    IsAntimagicLabeling G ℓ ↔
      G.edgeFinset.image ℓ = Finset.Icc 1 #G.edgeFinset ∧
        (∀ u v : V, vertexSum G ℓ u = vertexSum G ℓ v → u = v) := by
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hbij
    ext x
    simp only [Finset.mem_image, mem_edgeFinset, Finset.mem_Icc]
    have := hbij.image_eq
    rw [Set.ext_iff] at this
    simpa [Set.mem_image, Set.mem_Icc] using this x
  · intro himg
    have hcard : #(G.edgeFinset.image ℓ) = #G.edgeFinset := by
      rw [himg, Nat.card_Icc]
      omega
    have hinj : Set.InjOn ℓ G.edgeSet := by
      have := Finset.card_image_iff.mp hcard
      simpa [coe_edgeFinset] using this
    refine ⟨?_, hinj, ?_⟩
    · intro e he
      have : ℓ e ∈ G.edgeFinset.image ℓ := Finset.mem_image_of_mem ℓ ((mem_edgeFinset).mpr he)
      rw [himg, Finset.mem_Icc] at this
      exact this
    · intro k hk
      have : k ∈ G.edgeFinset.image ℓ := by
        rw [himg, Finset.mem_Icc]
        exact hk
      rcases Finset.mem_image.mp this with ⟨e, he, rfl⟩
      exact ⟨e, (mem_edgeFinset).mp he, rfl⟩

/-! ### Verified Examples -/

/-- The single-vertex graph `K₁` has `0` edges and is vacuously antimagic. -/
theorem isAntimagic_completeGraph_one : IsAntimagic (completeGraph (Fin 1)) := by
  refine ⟨fun _ ↦ 0, (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- The 3-vertex path `P₃` (`0 — 1 — 2`) is antimagic via `s(0, 1) ↦ 1, s(1, 2) ↦ 2`,
producing distinct vertex sums `(1, 3, 2)`. -/
theorem isAntimagic_pathGraph_three : IsAntimagic (pathGraph 3) := by
  refine ⟨fun e ↦ if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- The 4-vertex path `P₄` (`0 — 1 — 2 — 3`) is antimagic via edge labels `(1, 3, 2)`,
producing distinct vertex sums `(1, 4, 5, 2)`. -/
theorem isAntimagic_pathGraph_four : IsAntimagic (pathGraph 4) := by
  refine ⟨fun e ↦
    if e = s(0, 1) then 1 else if e = s(1, 2) then 3 else if e = s(2, 3) then 2 else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- The triangle `C₃` (`K₃`) is antimagic via edge labels `(1, 2, 3)`, producing distinct
vertex sums `(4, 3, 5)`. -/
theorem isAntimagic_cycleGraph_three : IsAntimagic (cycleGraph 3) := by
  refine ⟨fun e ↦
    if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else if e = s(0, 2) then 3 else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- The 4-cycle `C₄` is antimagic via edge labels `(1, 2, 4, 3)` around the cycle, producing
distinct vertex sums `(4, 3, 6, 7)`. -/
theorem isAntimagic_cycleGraph_four : IsAntimagic (cycleGraph 4) := by
  refine ⟨fun e ↦
    if e = s(0, 1) then 1
    else if e = s(1, 2) then 2
    else if e = s(2, 3) then 4
    else if e = s(0, 3) then 3
    else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- The complete graph `K₄` (`6` edges) is antimagic via lexicographic edge labels `1..6`,
producing distinct vertex sums `(6, 10, 12, 14)`. -/
theorem isAntimagic_completeGraph_four : IsAntimagic (completeGraph (Fin 4)) := by
  refine ⟨fun e ↦
    if e = s(0, 1) then 1
    else if e = s(0, 2) then 2
    else if e = s(0, 3) then 3
    else if e = s(1, 2) then 4
    else if e = s(1, 3) then 5
    else if e = s(2, 3) then 6
    else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- Adjacency predicate for the Petersen graph on `Fin 10`: vertices `0..4` form the outer
5-cycle, vertices `5..9` form the inner pentagram, and `(i, i + 5)` are the five radial spokes. -/
def petersenAdj (u v : Fin 10) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (b < 5 && ((a + 1 == b) || (a == 0 && b == 4))) ||
  (a < 5 && b == a + 5) ||
  (5 ≤ a && ((a + 2 == b) || (a + 3 == b)))

/-- The Petersen graph (`10` vertices, `15` edges, `3`-regular). -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v := petersenAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel petersenGraph.Adj := by
  unfold petersenGraph; infer_instance

/-- The Petersen graph (`10` vertices, `15` edges, `3`-regular) is antimagic: labeling the outer
pentagon `1..5`, the radial spokes `8, 9, 10, 6, 7`, and the inner chords `11..15` yields outer
vertex sums `{12, 13, 14, 15, 16}` and inner vertex sums `{32, 33, 34, 35, 36}`. -/
theorem isAntimagic_petersenGraph : IsAntimagic petersenGraph := by
  refine ⟨fun e ↦
    if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else if e = s(2, 3) then 3
    else if e = s(3, 4) then 4 else if e = s(4, 0) then 5
    else if e = s(0, 5) then 8 else if e = s(1, 6) then 9 else if e = s(2, 7) then 10
    else if e = s(3, 8) then 6 else if e = s(4, 9) then 7
    else if e = s(5, 7) then 11 else if e = s(6, 8) then 12 else if e = s(7, 9) then 13
    else if e = s(8, 5) then 14 else if e = s(9, 6) then 15
    else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-! ### Paths and Cycles -/

section PathsAndCycles

private def pathEdge (n : ℕ) (i : Fin (n - 1)) : Sym2 (Fin n) :=
  s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)

private theorem pathEdge_injective (n : ℕ) : Function.Injective (pathEdge n) := by
  intro i j h
  simp only [pathEdge, Sym2.eq_iff, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

private theorem pathGraph_edgeFinset_eq (n : ℕ) :
    (pathGraph n).edgeFinset = Finset.univ.image (pathEdge n) := by
  ext e
  induction e with | _ u v =>
  rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj]
  simp only [mem_image, mem_univ, true_and, pathEdge, Sym2.eq_iff, Fin.ext_iff]
  constructor
  · rintro (h | h)
    · exact ⟨⟨u.val, by omega⟩, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨⟨v.val, by omega⟩, Or.inr ⟨rfl, h⟩⟩
  · rintro ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;> omega

private theorem card_pathGraph_edgeFinset (n : ℕ) : #(pathGraph n).edgeFinset = n - 1 := by
  rw [pathGraph_edgeFinset_eq, card_image_of_injective _ (pathEdge_injective n), card_univ,
    Fintype.card_fin]

private def pathLabelFn (m : ℕ) (i : ℕ) : ℕ :=
  if m % 2 = 0 then i + 1
  else if i = m - 2 then m
  else if i = m - 1 then m - 1
  else i + 1

private def pathLabel (n : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v ↦ pathLabelFn (n - 1) (min u.val v.val), fun u v ↦ by
    dsimp only
    rw [min_comm]⟩

private theorem pathLabel_pathEdge (n : ℕ) (i : Fin (n - 1)) :
    pathLabel n (pathEdge n i) = pathLabelFn (n - 1) i.val := by
  simp [pathLabel, pathEdge]

private theorem pathGraph_vertexSum_eq {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    vertexSum (pathGraph n) (pathLabel n) v =
      (if 0 < v.val then pathLabelFn (n - 1) (v.val - 1) else 0) +
      (if v.val + 1 < n then pathLabelFn (n - 1) v.val else 0) := by
  unfold vertexSum
  have hmem (e : Sym2 (Fin n)) :
      e ∈ (pathGraph n).incidenceFinset v ↔
        ∃ i : Fin (n - 1), pathEdge n i = e ∧ (i.val = v.val ∨ i.val + 1 = v.val) := by
    rw [incidenceFinset_eq_filter, mem_filter, pathGraph_edgeFinset_eq, mem_image]
    constructor
    · rintro ⟨⟨i, -, rfl⟩, hv⟩
      simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff] at hv
      exact ⟨i, rfl, by omega⟩
    · rintro ⟨i, rfl, hv⟩
      refine ⟨⟨i, mem_univ _, rfl⟩, ?_⟩
      simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff]
      omega
  by_cases h0 : 0 < v.val <;> by_cases h1 : v.val + 1 < n
  · have hinc : (pathGraph n).incidenceFinset v =
        {pathEdge n ⟨v.val - 1, by omega⟩, pathEdge n ⟨v.val, by omega⟩} := by
      ext e
      rw [hmem, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl, hi | hi⟩
        · exact Or.inr (congrArg (pathEdge n) (Fin.ext (by dsimp; omega)))
        · exact Or.inl (congrArg (pathEdge n) (Fin.ext (by dsimp; omega)))
      · rintro (rfl | rfl)
        · exact ⟨⟨v.val - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩
        · exact ⟨⟨v.val, by omega⟩, rfl, Or.inl rfl⟩
    have hne : pathEdge n ⟨v.val - 1, by omega⟩ ≠ pathEdge n ⟨v.val, by omega⟩ :=
      (pathEdge_injective n).ne (by simp [Fin.ext_iff]; omega)
    rw [hinc, sum_pair hne, pathLabel_pathEdge, pathLabel_pathEdge, ite_eq_left h0, ite_eq_left h1]
  · have hinc : (pathGraph n).incidenceFinset v = {pathEdge n ⟨v.val - 1, by omega⟩} := by
      ext e
      rw [hmem, mem_singleton]
      constructor
      · rintro ⟨i, rfl, hi | hi⟩
        · omega
        · exact congrArg (pathEdge n) (Fin.ext (by dsimp; omega))
      · rintro rfl
        exact ⟨⟨v.val - 1, by omega⟩, rfl, Or.inr (by dsimp; omega)⟩
    rw [hinc, sum_singleton, pathLabel_pathEdge, ite_eq_left h0, ite_eq_right h1, add_zero]
  · have hinc : (pathGraph n).incidenceFinset v = {pathEdge n ⟨v.val, by omega⟩} := by
      ext e
      rw [hmem, mem_singleton]
      constructor
      · rintro ⟨i, rfl, hi | hi⟩
        · exact congrArg (pathEdge n) (Fin.ext (by omega))
        · omega
      · rintro rfl
        exact ⟨⟨v.val, by omega⟩, rfl, Or.inl rfl⟩
    rw [hinc, sum_singleton, pathLabel_pathEdge, ite_eq_right h0, ite_eq_left h1, zero_add]
  · omega

/-- Every path graph `Pₙ` with `n ≥ 3` vertices is antimagic. -/
theorem isAntimagic_pathGraph (n : ℕ) (hn : 3 ≤ n) : IsAntimagic (pathGraph n) := by
  refine ⟨pathLabel n, (isAntimagicLabeling_iff_finset _ _).mpr ⟨?_, ?_⟩⟩
  · rw [card_pathGraph_edgeFinset, pathGraph_edgeFinset_eq, Finset.image_image]
    ext k
    simp only [mem_image, mem_univ, true_and, Function.comp_apply, pathLabel_pathEdge, mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩
      unfold pathLabelFn
      split_ifs <;> omega
    · rintro ⟨hk1, hkn⟩
      by_cases he : (n - 1) % 2 = 0
      · exact ⟨⟨k - 1, by omega⟩, by simp [pathLabelFn, he]; omega⟩
      · by_cases hkm : k = n - 1
        · exact ⟨⟨n - 3, by omega⟩, by
            simp only [pathLabelFn, he, ite_false]; split_ifs <;> omega⟩
        · by_cases hkm1 : k = n - 2
          · exact ⟨⟨n - 2, by omega⟩, by
              simp only [pathLabelFn, he, ite_false]; split_ifs <;> omega⟩
          · exact ⟨⟨k - 1, by omega⟩, by
              simp only [pathLabelFn, he, ite_false]; split_ifs <;> omega⟩
  · intro u v h
    rw [pathGraph_vertexSum_eq hn u, pathGraph_vertexSum_eq hn v] at h
    apply Fin.ext
    by_cases he : (n - 1) % 2 = 0
    · simp only [pathLabelFn, he, ite_true] at h
      split_ifs at h <;> omega
    · simp only [pathLabelFn, he, ite_false] at h
      split_ifs at h <;> omega

private def cycleEdge {n : ℕ} [NeZero n] (i : Fin n) : Sym2 (Fin n) :=
  s(i, i + 1)

private theorem fin_one_val {n : ℕ} (hn : 3 ≤ n) [NeZero n] : (1 : Fin n).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private theorem fin_one_ne_zero {n : ℕ} (hn : 3 ≤ n) [NeZero n] : (1 : Fin n) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [fin_one_val hn, Fin.val_zero] at this
  omega

private theorem fin_add_one_ne_sub_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) :
    i + 1 + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin n) + 1 = 0 := by
    have := congrArg (· - i) h
    simpa [add_assoc] using this
  have hval := congrArg Fin.val h1
  rw [Fin.val_add, fin_one_val hn, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private theorem cycleEdge_injective {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    Function.Injective (cycleEdge (n := n)) := by
  intro i j h
  simp only [cycleEdge, Sym2.eq_iff] at h
  rcases h with ⟨rfl, -⟩ | ⟨h1, h2⟩
  · rfl
  · exact absurd (by rw [h2, ← h1]) (fin_add_one_ne_sub_one hn i)

private theorem cycleGraph_edgeFinset_eq {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    (cycleGraph n).edgeFinset = Finset.univ.image (cycleEdge (n := n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  ext e
  induction e with | _ u v =>
  rw [mem_edgeFinset, mem_edgeSet, cycleGraph_adj]
  simp only [mem_image, mem_univ, true_and, cycleEdge, Sym2.eq_iff]
  constructor
  · rintro (h | h)
    · refine ⟨v, Or.inr ⟨rfl, ?_⟩⟩
      have := congrArg (· + v) h
      simpa [add_comm] using this.symm
    · refine ⟨u, Or.inl ⟨rfl, ?_⟩⟩
      have := congrArg (· + u) h
      simpa [add_comm] using this.symm
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inr (by simp)
    · exact Or.inl (by simp)

private theorem card_cycleGraph_edgeFinset {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    #(cycleGraph n).edgeFinset = n := by
  rw [cycleGraph_edgeFinset_eq hn, card_image_of_injective _ (cycleEdge_injective hn), card_univ,
    Fintype.card_fin]

private def cycleLabelFn (n : ℕ) (i : ℕ) : ℕ :=
  if n % 2 = 1 then i + 1
  else if i < n / 2 then 2 * i + 1
  else 2 * (n - i)

private def cycleLabel {n : ℕ} (hn : 3 ≤ n) [NeZero n] : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v ↦
    if u + 1 = v then cycleLabelFn n u.val
    else if v + 1 = u then cycleLabelFn n v.val
    else 0, by
    intro u v
    dsimp only
    by_cases h1 : u + 1 = v <;> by_cases h2 : v + 1 = u
    · exact absurd (by rw [h1, h2]) (fin_add_one_ne_sub_one hn u)
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]⟩

private theorem cycleLabel_cycleEdge {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) :
    cycleLabel hn (cycleEdge i) = cycleLabelFn n i.val := by
  simp [cycleLabel, cycleEdge]

private theorem cycleGraph_vertexSum_eq {n : ℕ} (hn : 3 ≤ n) [NeZero n] (v : Fin n) :
    vertexSum (cycleGraph n) (cycleLabel hn) v =
      cycleLabelFn n (v - 1).val + cycleLabelFn n v.val := by
  unfold vertexSum
  have hinc : (cycleGraph n).incidenceFinset v = {cycleEdge (v - 1), cycleEdge v} := by
    ext e
    rw [incidenceFinset_eq_filter, mem_filter, cycleGraph_edgeFinset_eq hn, mem_image, mem_insert,
      mem_singleton]
    constructor
    · rintro ⟨⟨i, -, rfl⟩, hv⟩
      simp only [cycleEdge, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (by simp)
    · rintro (rfl | rfl)
      · exact ⟨⟨v - 1, mem_univ _, rfl⟩, by simp [cycleEdge]⟩
      · exact ⟨⟨v, mem_univ _, rfl⟩, by simp [cycleEdge]⟩
  have hne : cycleEdge (v - 1) ≠ cycleEdge v :=
    (cycleEdge_injective hn).ne fun h ↦
      fin_one_ne_zero hn (by simpa using congrArg (v - ·) h)
  rw [hinc, sum_pair hne, cycleLabel_cycleEdge, cycleLabel_cycleEdge]

private theorem fin_sub_one_val {n : ℕ} (hn : 3 ≤ n) [NeZero n] (v : Fin n) :
    (v - 1).val = if v.val = 0 then n - 1 else v.val - 1 := by
  rw [Fin.val_sub, fin_one_val hn]
  split_ifs with h0
  · rw [h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  · have := v.isLt
    rw [show n - 1 + v.val = n + (v.val - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]

/-- Every cycle graph `Cₙ` with `n ≥ 3` vertices is antimagic. -/
theorem isAntimagic_cycleGraph (n : ℕ) (hn : 3 ≤ n) : IsAntimagic (cycleGraph n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨cycleLabel hn, (isAntimagicLabeling_iff_finset _ _).mpr ⟨?_, ?_⟩⟩
  · rw [card_cycleGraph_edgeFinset hn, cycleGraph_edgeFinset_eq hn, Finset.image_image]
    ext k
    simp only [mem_image, mem_univ, true_and, Function.comp_apply, cycleLabel_cycleEdge, mem_Icc]
    constructor
    · rintro ⟨i, rfl⟩
      unfold cycleLabelFn
      split_ifs <;> omega
    · rintro ⟨hk1, hkn⟩
      by_cases ho : n % 2 = 1
      · exact ⟨⟨k - 1, by omega⟩, by simp [cycleLabelFn, ho]; omega⟩
      · by_cases hko : k % 2 = 1
        · exact ⟨⟨(k - 1) / 2, by omega⟩, by
            simp only [cycleLabelFn, ho, ite_false]; split_ifs <;> omega⟩
        · exact ⟨⟨n - k / 2, by omega⟩, by
            simp only [cycleLabelFn, ho, ite_false]; split_ifs <;> omega⟩
  · intro u v h
    rw [cycleGraph_vertexSum_eq hn u, cycleGraph_vertexSum_eq hn v,
      fin_sub_one_val hn u, fin_sub_one_val hn v] at h
    apply Fin.ext
    by_cases ho : n % 2 = 1
    · simp only [cycleLabelFn, ho, ite_true] at h
      split_ifs at h <;> omega
    · simp only [cycleLabelFn, ho, ite_false] at h
      split_ifs at h <;> omega

end PathsAndCycles

/-! ### Labels from Lists -/

section Lists

open MvPolynomial Saxton

/-- Here the graph has `N + 2` vertices and `m` edges. -/
private theorem quadratic_bound {N m k x y : ℕ} (hk : (N + 2) * (N + 1) ≤ k * m)
    (hy : y ≤ N) (hyx : y ≤ x) (hx : x + 1 ≤ m) : y * (y + 1) + x * x ≤ x * (m + k) := by
  have big : 2 * N + 3 ≤ m + k := by
    by_contra! h
    zify at *
    nlinarith [sq_nonneg ((m : ℤ) - k)]
  zify at *
  rcases le_or_gt (y : ℤ) (k + 1) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hyx) (by linarith : (0 : ℤ) ≤ m + k - x - y),
      mul_nonneg (by positivity : (0 : ℤ) ≤ y) (by linarith : (0 : ℤ) ≤ m + k - 2 * y - 1)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ m - 1 - x) (by linarith : (0 : ℤ) ≤ x - k - 1),
      mul_nonneg (by linarith : (0 : ℤ) ≤ N - y) (by positivity : (0 : ℤ) ≤ (N : ℤ) + y + 1)]

private theorem pairs_bound {N m k x w p : ℕ} (hk : (N + 2) * (N + 1) ≤ k * m)
    (hx0 : 1 ≤ x) (hx : x + 1 ≤ m)
    (h : p = 0 ∧ w ≤ x ∧ w ≤ N ∨ 2 ≤ p ∧ w + p ≤ N + 2 ∧ ∃ a, p ≤ 2 * a ∧ w + a ≤ x + 1) :
    w * (w - 1) + p + x * x ≤ x * (m + k) := by
  have big : 2 * N + 3 ≤ m + k := by
    by_contra! h
    zify at *
    nlinarith [sq_nonneg ((m : ℤ) - k)]
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk
    · exact h
  have sub : w * (w - 1) ≤ w * (w + 1) := Nat.mul_le_mul_left _ (by omega)
  rcases h with ⟨rfl, h₁, h₂⟩ | ⟨h₁, h₂, a, h₃, h₄⟩
  · have := quadratic_bound hk h₂ h₁ hx
    omega
  · obtain ⟨t, ht⟩ : ∃ t, t + 1 = (p + 1) / 2 := ⟨(p + 1) / 2 - 1, by omega⟩
    have key := quadratic_bound (y := w + t) hk (by omega) (by omega) hx
    by_cases hc : 1 ≤ w ∨ 2 ≤ t
    · have : w * (w - 1) + p ≤ (w + t) * (w + t + 1) := by
        have hp : p ≤ 2 * (t + 1) := by omega
        rcases w with _ | w
        · have : 2 ≤ t := by omega
          simp only [Nat.zero_mul, Nat.zero_add]
          nlinarith
        · simp only [Nat.add_sub_cancel]
          nlinarith
      omega
    · obtain rfl : w = 0 := by omega
      have hp : p ≤ 4 := by omega
      simp only [Nat.zero_mul, Nat.zero_add]
      rcases Nat.lt_or_ge x 2 with h2 | h2
      · obtain rfl : x = 1 := by omega
        omega
      · obtain ⟨q, hq⟩ : ∃ q, m + k = x + 2 + q := ⟨m + k - x - 2, by omega⟩
        rw [hq]
        nlinarith

open scoped Classical in
/-- If any `s` of the linear forms `R` together involve at least `2 * s / c` variables, then their
product has a monomial in which every exponent is at most `c`. -/
theorem exists_capped_weight {I J : Type} (A : I → J → ℝ) (R : Finset I) (D : Finset J) (c : ℕ)
    (h : ∀ S ⊆ R, 2 * #S ≤ c * #(hits A D S)) :
    ∃ d : J → ℕ, (∀ j, d j ≤ c) ∧ #R = budget d D ∧ weight (flip A) d D R ≠ 0 := by
  let M : I → J × Fin c → ℝ := fun i p ↦ A i p.1
  have hM : Expands M (fun _ ↦ 1) R (D ×ˢ univ) := by
    intro S hs _
    have eq : hits M (D ×ˢ univ) S = hits A D S ×ˢ univ := by
      ext ⟨j, k⟩
      simp [in_hits, M]
    rw [eq, card_product, card_univ, Fintype.card_fin,
      show budget (fun _ ↦ 1) S = #S by simp [budget]]
    have := h S hs
    rw [Nat.mul_comm] at this ⊢
    omega
  obtain ⟨B, hb, hc, hw⟩ := Log.selection (fun _ _ ↦ Nat.zero_lt_one) hM
  let d := fun j ↦ #{p ∈ B | p.1 = j}
  have maps : ∀ p ∈ B, p.1 ∈ D := fun p hp ↦ (mem_product.mp (hb hp)).1
  have size : #R = budget d D := by
    rw [budget, ← card_eq_sum_card_fiberwise maps, hc]
    simp [budget]
  refine ⟨d, fun j ↦ ?_, size, ?_⟩
  · have : #{p ∈ B | p.1 = j} ≤ #(univ : Finset (Fin c)) := by
      refine card_le_card_of_injOn Prod.snd (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_
      intro p hp q hq e
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) e
    simpa using this
  · have eq : product M R B = rowPowers (flip A) d D R := by
      have : product M R B = ∏ p ∈ B, col A R p.1 := rfl
      rw [this, ← prod_fiberwise_of_maps_to maps]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [prod_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2], prod_const]
      rfl
    rw [weight, eq, squarefree_eq (flip A) (Subset.refl R) size] at hw
    exact right_ne_zero_of_mul hw

open scoped Classical in
/-- One can choose from lists of more than `c` real numbers so that the affine forms are nonzero. -/
theorem exists_choice {I J : Type} [Fintype J] (A : I → J → ℝ) (b : I → ℝ) (R : Finset I) (c : ℕ)
    (h : ∀ S ⊆ R, 2 * #S ≤ c * #(hits A univ S)) (L : J → Finset ℝ) (hL : ∀ j, c < #(L j)) :
    ∃ y : J → ℝ, (∀ j, y j ∈ L j) ∧ ∀ i ∈ R, ∑ j, A i j * y j + b i ≠ 0 := by
  obtain ⟨d, hd, hc, hw⟩ := exists_capped_weight A R univ c h
  let P := affinePoly A b R univ
  have deg : (target d univ).degree = #R := by rw [deg_target, hc]
  have hp : P.coeff (target d univ) ≠ 0 := by
    unfold P
    rw [affine_top A b R univ deg]
    exact hw
  have ht : P.totalDegree = (target d univ).degree :=
    le_antisymm ((deg_affine _ _ _ _).trans_eq deg.symm) (le_totalDegree (mem_support_iff.mpr hp))
  obtain ⟨y, hy, hz⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P _ hp ht L fun j ↦ by
    rw [target_apply]
    simpa using (hd j).trans_lt (hL j)
  refine ⟨y, hy, fun i hi ↦ ?_⟩
  simp only [P, affinePoly, map_prod, prod_ne_zero_iff] at hz
  simpa [col, flip] using hz i hi

variable {V : Type} {G : SimpleGraph V}

/-- Each vertex other than `r` has a neighbor that is closer to `r`. -/
private theorem exists_parent (hG : G.Connected) (r : V) :
    ∃ p : V → V, ∀ v ≠ r, G.Adj v (p v) ∧ G.dist (p v) r < G.dist v r := by
  have (v : V) : ∃ u, v ≠ r → G.Adj v u ∧ G.dist u r < G.dist v r := by
    by_cases hv : v = r
    · exact ⟨v, fun h ↦ absurd hv h⟩
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist v r
    cases w with
    | nil => exact absurd rfl hv
    | @cons _ u _ h q =>
      refine ⟨u, fun _ ↦ ⟨h, ?_⟩⟩
      rw [Walk.length_cons] at hw
      have := dist_le q
      omega
  choose p hp using this
  exact ⟨p, hp⟩

open scoped Classical in
/-- The edges to the parents are all different. -/
private theorem card_le_of_parent {r : V} {p : V → V}
    (hp : ∀ v ≠ r, G.Adj v (p v) ∧ G.dist (p v) r < G.dist v r) {Y : Finset V}
    {X : Finset (Sym2 V)} (hY : ∀ v ∈ Y, v ≠ r ∧ s(v, p v) ∈ X) : #Y ≤ #X := by
  refine card_le_card_of_injOn (fun v ↦ s(v, p v)) (fun v hv ↦ (hY v hv).2) ?_
  intro u hu v hv e
  have h₁ := (hp u (hY u hu).1).2
  have h₂ := (hp v (hY v hv).1).2
  rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, h'⟩
  · exact h
  · rw [h'] at h₁
    rw [← h] at h₂
    omega

open scoped Classical in
/-- Let `X` be a proper subset of the edges. `T` contains the pairs of vertices whose difference
only involves labels from `X`. -/
private theorem pairs_count [Fintype V] (hG : G.Connected)
    {X : Finset (Sym2 V)} (hX : ∃ e ∈ G.edgeSet, e ∉ X) {T : Finset (V × V)}
    (hT : ∀ q ∈ T, q.1 ≠ q.2 ∧ q.swap ∈ T ∧ ∀ e ∈ G.edgeSet, e ∉ X → (q.1 ∈ e ↔ q.2 ∈ e)) :
    ∃ w p, #T ≤ w * (w - 1) + p ∧ (p = 0 ∧ w ≤ #X ∧ w + 2 ≤ Fintype.card V ∨
      2 ≤ p ∧ w + p ≤ Fintype.card V ∧ ∃ a, p ≤ 2 * a ∧ w + a ≤ #X + 1) := by
  let W : Finset V := {v | ∀ e ∈ G.edgeSet, v ∈ e → e ∈ X}
  let U : Finset V := {v | v ∉ W ∧ ∃ u, (v, u) ∈ T}
  have hW {v} : v ∈ W ↔ ∀ e ∈ G.edgeSet, v ∈ e → e ∈ X := by simp [W]
  have hU {v} : v ∈ U ↔ v ∉ W ∧ ∃ u, (v, u) ∈ T := by simp [U]
  -- An edge outside `X` at one vertex of a pair joins the pair.
  have partner {u v : V} (h : (u, v) ∈ T) {z : V} (hz : G.Adj u z) (hn : s(u, z) ∉ X) : z = v := by
    obtain ⟨hne, -, h⟩ := hT _ h
    have : v ∈ s(u, z) := (h _ hz hn).1 (Sym2.mem_mk_left u z)
    rcases Sym2.mem_iff.1 this with e | e
    · exact absurd e.symm hne
    · exact e.symm
  have out {v : V} (hv : v ∉ W) : ∃ z, G.Adj v z ∧ s(v, z) ∉ X := by
    rw [hW] at hv
    push Not at hv
    obtain ⟨e, he, hve, hn⟩ := hv
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hve
    exact ⟨z, he, hn⟩
  have notW {u v : V} (h : G.Adj u v) (hn : s(u, v) ∉ X) : u ∉ W :=
    fun hu ↦ hn (hW.1 hu _ h (Sym2.mem_mk_left u v))
  have unique {u v v' : V} (hu : u ∉ W) (h : (u, v) ∈ T) (h' : (u, v') ∈ T) : v = v' := by
    obtain ⟨z, hz, hn⟩ := out hu
    exact (partner h hz hn).symm.trans (partner h' hz hn)
  have count : #T ≤ #W * (#W - 1) + #U := by
    have sub : T ⊆ W.offDiag ∪ {q ∈ T | q.1 ∉ W} := by
      rintro ⟨u, v⟩ h
      by_cases hu : u ∈ W
      · refine mem_union_left _ (mem_offDiag.2 ⟨hu, ?_, (hT _ h).1⟩)
        by_contra hv
        obtain ⟨z, hz, hn⟩ := out hv
        obtain rfl := partner (hT _ h).2.1 hz hn
        exact notW hz.symm (by rwa [Sym2.eq_swap]) hu
      · exact mem_union_right _ (mem_filter.2 ⟨h, hu⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · rw [offDiag_card, Nat.mul_sub_one]
    · refine card_le_card_of_injOn Prod.fst ?_ ?_
      · rintro ⟨u, v⟩ h
        obtain ⟨h, hu⟩ := mem_filter.1 (mem_coe.1 h)
        exact hU.2 ⟨hu, v, h⟩
      · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' (rfl : u = u')
        obtain ⟨h, hu⟩ := mem_filter.1 (mem_coe.1 h)
        obtain ⟨h', -⟩ := mem_filter.1 (mem_coe.1 h')
        rw [unique hu h h']
  have disj : Disjoint W U := disjoint_left.2 fun v hv hv' ↦ (hU.1 hv').1 hv
  have total : #W + #U ≤ Fintype.card V := by
    rw [← card_union_of_disjoint disj]
    exact card_le_univ _
  refine ⟨#W, #U, count, ?_⟩
  rcases U.eq_empty_or_nonempty with hU0 | ⟨r, hr⟩
  · left
    obtain ⟨e, he, hn⟩ := hX
    induction e with | _ u v
    have hu := notW he hn
    have hv := notW (G.mem_edgeSet.1 he).symm (by rwa [Sym2.eq_swap])
    obtain ⟨p, hp⟩ := exists_parent hG u
    refine ⟨by rw [hU0, card_empty], card_le_of_parent hp fun v hv ↦ ?_, ?_⟩
    · have hvu : v ≠ u := fun h ↦ hu (h ▸ hv)
      exact ⟨hvu, hW.1 hv _ (hp v hvu).1 (Sym2.mem_mk_left _ _)⟩
    · have huv : u ≠ v := G.ne_of_adj he
      have : Disjoint W {u, v} := by
        rw [disjoint_right]
        simp [hu, hv]
      rw [← card_pair huv, ← card_union_of_disjoint this]
      exact card_le_univ _
  · right
    obtain ⟨p, hp⟩ := exists_parent hG r
    let U₁ : Finset V := {v ∈ U | v = r ∨ s(v, p v) ∈ X}
    have hU₁ {v} : v ∈ U₁ ↔ v ∈ U ∧ (v = r ∨ s(v, p v) ∈ X) := by simp [U₁]
    have far {v} (hv : v ∈ U \ U₁) : v ∈ U ∧ v ≠ r ∧ s(v, p v) ∉ X ∧ (v, p v) ∈ T := by
      obtain ⟨h, h'⟩ := mem_sdiff.1 hv
      rw [hU₁] at h'
      push Not at h'
      obtain ⟨h₁, h₂⟩ := h' h
      obtain ⟨-, u, hu⟩ := hU.1 h
      exact ⟨h, h₁, h₂, partner hu (hp v h₁).1 h₂ ▸ hu⟩
    have le : #(U \ U₁) ≤ #U₁ := by
      refine card_le_card_of_injOn p (fun v hv ↦ ?_) fun v hv v' hv' e ↦ ?_
      · obtain ⟨-, h₁, h₂, h₃⟩ := far (mem_coe.1 hv)
        have hs : s(p v, v) ∉ X := by rwa [Sym2.eq_swap]
        have hadj := (hp v h₁).1.symm
        refine mem_coe.2 (hU₁.2 ⟨hU.2 ⟨notW hadj hs, v, (hT _ h₃).2.1⟩, ?_⟩)
        by_contra! h
        have : p (p v) = v := partner (hT _ h₃).2.1 (hp _ h.1).1 h.2
        have h₄ := (hp _ h.1).2
        have h₅ := (hp v h₁).2
        rw [this] at h₄
        omega
      · obtain ⟨-, h₁, h₂, h₃⟩ := far (mem_coe.1 hv)
        obtain ⟨-, -, -, h₃'⟩ := far (mem_coe.1 hv')
        have hs : s(p v, v) ∉ X := by rwa [Sym2.eq_swap]
        refine unique (notW (hp v h₁).1.symm hs) (hT _ h₃).2.1 ?_
        have := (hT _ h₃').2.1
        rwa [← e] at this
    have hsub : U₁ ⊆ U := filter_subset _ _
    have hcard := card_sdiff_add_card_eq_card hsub
    have hr₁ : r ∈ U₁ := hU₁.2 ⟨hr, Or.inl rfl⟩
    have two : 2 ≤ #U := by
      obtain ⟨hrW, u, hu⟩ := hU.1 hr
      obtain ⟨z, hz, hn⟩ := out hrW
      obtain rfl := partner hu hz hn
      have : z ∈ U := hU.2 ⟨notW hz.symm (by rwa [Sym2.eq_swap]), r, (hT _ hu).2.1⟩
      exact one_lt_card.2 ⟨r, hr, z, this, G.ne_of_adj hz⟩
    refine ⟨two, total, #U₁, by omega, ?_⟩
    have hd : Disjoint W (U₁.erase r) :=
      disj.mono_right ((erase_subset _ _).trans hsub)
    have := card_le_of_parent hp (Y := W ∪ U₁.erase r) (X := X) fun v hv ↦ by
      rcases mem_union.1 hv with hv | hv
      · have hvr : v ≠ r := fun h ↦ (hU.1 hr).1 (h ▸ hv)
        exact ⟨hvr, hW.1 hv _ (hp v hvr).1 (Sym2.mem_mk_left _ _)⟩
      · obtain ⟨hvr, hv⟩ := mem_erase.1 hv
        exact ⟨hvr, (hU₁.1 hv).2.resolve_left hvr⟩
    rw [card_union_of_disjoint hd, card_erase_of_mem hr₁] at this
    have := card_pos.2 ⟨r, hr₁⟩
    omega

open scoped Classical in
/-- If no label is involved at all, then there are no pairs. -/
private theorem pairs_empty [Fintype V] (hG : G.Connected) (hV : 3 ≤ Fintype.card V)
    {u v : V} (huv : u ≠ v) (h : ∀ e ∈ G.edgeSet, (u ∈ e ↔ v ∈ e)) : False := by
  obtain ⟨r, hr⟩ : ∃ r, r ∉ ({u, v} : Finset V) := by
    by_contra! h
    have := card_le_card (fun x _ ↦ h x : (univ : Finset V) ⊆ {u, v})
    rw [card_pair huv, card_univ] at this
    omega
  simp only [mem_insert, mem_singleton, not_or] at hr
  obtain ⟨p, hp⟩ := exists_parent hG r
  obtain ⟨h₁, h₂⟩ := hp u (Ne.symm hr.1)
  obtain ⟨h₃, h₄⟩ := hp v (Ne.symm hr.2)
  have e₁ := (Sym2.mem_iff.1 ((h _ h₁).1 (Sym2.mem_mk_left _ _))).resolve_left huv.symm
  have e₂ := (Sym2.mem_iff.1 ((h _ h₃).2 (Sym2.mem_mk_left _ _))).resolve_left huv
  rw [← e₁] at h₂
  rw [← e₂] at h₄
  omega

private theorem card_symm {α : Type} [DecidableEq α] (g : α → ℕ) {S : Finset (α × α)}
    (hS : ∀ q ∈ S, g q.1 < g q.2) : #(S ∪ S.image Prod.swap) = 2 * #S := by
  rw [card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective, two_mul]
  refine disjoint_left.2 fun q hq hq' ↦ ?_
  obtain ⟨q', h, rfl⟩ := mem_image.1 hq'
  exact absurd (hS _ hq) (hS _ h).asymm

open scoped Classical in
/-- The coefficients of `x e - x f` and of `s(u) - s(v)`. -/
private noncomputable def row (G : SimpleGraph V) :
    (G.edgeSet × G.edgeSet) ⊕ (V × V) → G.edgeSet → ℝ :=
  Sum.elim (fun q j ↦ (if q.1 = j then 1 else 0) - if q.2 = j then 1 else 0)
    (fun q j ↦ (if q.1 ∈ j.val then 1 else 0) - if q.2 ∈ j.val then 1 else 0)

open scoped Classical in
private theorem row_expands [Fintype V] [DecidableRel G.Adj] (hG : G.Connected)
    (hV : 3 ≤ Fintype.card V) {k c : ℕ}
    (hk : Fintype.card V * (Fintype.card V - 1) ≤ k * #G.edgeFinset)
    (hc : c + 1 = #G.edgeFinset + k) (g : G.edgeSet → ℕ) (g' : V → ℕ)
    (S : Finset ((G.edgeSet × G.edgeSet) ⊕ (V × V)))
    (hl : ∀ q ∈ S.toLeft, g q.1 < g q.2) (hr : ∀ q ∈ S.toRight, g' q.1 < g' q.2) :
    2 * #S ≤ c * #(hits (row G) univ S) := by
  let X := hits (row G) univ S
  let Y : Finset (Sym2 V) := X.map (Function.Embedding.subtype _)
  have hY : #Y = #X := card_map _
  have hYE : Y ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨e, -, rfl⟩ := mem_map.1 he
    exact mem_edgeFinset.2 e.property
  let T := S.toRight ∪ S.toRight.image Prod.swap
  have hT2 : #T = 2 * #S.toRight := card_symm g' hr
  have left : 2 * #S.toLeft ≤ #X * (#X - 1) := by
    rw [← card_symm g hl, Nat.mul_sub_one, ← offDiag_card]
    have key : ∀ q ∈ S.toLeft, q.1 ∈ X ∧ q.2 ∈ X ∧ q.1 ≠ q.2 := by
      intro q hq
      have hne : q.1 ≠ q.2 := fun h ↦ (hl q hq).ne (congrArg g h)
      refine ⟨in_hits.2 ⟨mem_univ _, _, mem_toLeft.1 hq, ?_⟩,
        in_hits.2 ⟨mem_univ _, _, mem_toLeft.1 hq, ?_⟩, hne⟩
      · simp [row, hne.symm]
      · simp [row, hne]
    refine card_le_card (union_subset (fun q hq ↦ ?_) fun q hq ↦ ?_)
    · obtain ⟨h₁, h₂, h₃⟩ := key q hq
      exact mem_offDiag.2 ⟨h₁, h₂, h₃⟩
    · obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
      obtain ⟨h₁, h₂, h₃⟩ := key q' hq'
      exact mem_offDiag.2 ⟨h₂, h₁, h₃.symm⟩
  have right : ∀ q ∈ S.toRight, q.1 ≠ q.2 ∧ ∀ e ∈ G.edgeSet, e ∉ Y → (q.1 ∈ e ↔ q.2 ∈ e) := by
    intro q hq
    refine ⟨fun h ↦ (hr q hq).ne (congrArg g' h), fun e he hn ↦ ?_⟩
    by_contra hne
    refine hn (mem_map.2 ⟨⟨e, he⟩, in_hits.2 ⟨mem_univ _, _, mem_toRight.1 hq, ?_⟩, rfl⟩)
    by_cases h₁ : q.1 ∈ e <;> by_cases h₂ : q.2 ∈ e <;> simp_all [row]
  have hT : ∀ q ∈ T, q.1 ≠ q.2 ∧ q.swap ∈ T ∧ ∀ e ∈ G.edgeSet, e ∉ Y → (q.1 ∈ e ↔ q.2 ∈ e) := by
    intro q hq
    rcases mem_union.1 hq with h | h
    · exact ⟨(right q h).1, mem_union_right _ (mem_image_of_mem _ h), (right q h).2⟩
    · obtain ⟨q', h', rfl⟩ := mem_image.1 h
      exact ⟨(right q' h').1.symm, mem_union_left _ (by simpa using h'),
        fun e he hn ↦ ((right q' h').2 e he hn).symm⟩
  have size : #S = #S.toLeft + #S.toRight := card_toLeft_add_card_toRight.symm
  have edges : Fintype.card V ≤ #G.edgeFinset + 1 := by
    obtain ⟨r⟩ := hG.nonempty
    obtain ⟨p, hp⟩ := exists_parent hG r
    have := card_le_of_parent hp (Y := univ.erase r) (X := G.edgeFinset) fun v hv ↦
      ⟨ne_of_mem_erase hv, mem_edgeFinset.2 (hp v (ne_of_mem_erase hv)).1⟩
    rw [card_erase_of_mem (mem_univ _), card_univ] at this
    omega
  change 2 * #S ≤ c * #X
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N + 2 := ⟨Fintype.card V - 2, by omega⟩
  have expand : c * #X + #X = #X * (#G.edgeFinset + k) := by rw [← hc]; ring
  have square : #X * (#X - 1) + #X = #X * #X := by
    rcases #X with _ | n
    · rfl
    · simp only [Nat.add_sub_cancel]; ring
  rcases Nat.eq_zero_or_pos #X with h0 | h0
  · have hY0 : Y = ∅ := card_eq_zero.1 (hY.trans h0)
    have : T = ∅ := eq_empty_of_forall_notMem fun q hq ↦
      pairs_empty hG hV (hT q hq).1 fun e he ↦ (hT q hq).2.2 e he (by simp [hY0])
    rw [this, card_empty] at hT2
    rw [h0] at left ⊢
    omega
  by_cases hX : ∃ e ∈ G.edgeSet, e ∉ Y
  · obtain ⟨w, p, h₁, h₂⟩ := pairs_count hG hX hT
    have lt : #X + 1 ≤ #G.edgeFinset := by
      obtain ⟨e, he, hn⟩ := hX
      rw [← hY]
      exact card_lt_card ⟨hYE, fun h ↦ hn (h (mem_edgeFinset.2 he))⟩
    rw [hN] at h₂ hk edges
    rw [hY] at h₂
    have := pairs_bound (N := N) (m := #G.edgeFinset) (k := k) (x := #X) (w := w) (p := p)
      hk h0 lt (by
        rcases h₂ with ⟨a, b, c⟩ | h
        · exact Or.inl ⟨a, b, by omega⟩
        · exact Or.inr h)
    omega
  · have all : #X = #G.edgeFinset := by
      rw [← hY, subset_antisymm hYE fun e he ↦ by_contra fun hn ↦ hX ⟨e, mem_edgeFinset.1 he, hn⟩]
    have hT' : #T ≤ Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.mul_sub_one, ← card_univ, ← offDiag_card]
      exact card_le_card fun q hq ↦ mem_offDiag.2 ⟨mem_univ _, mem_univ _, (hT q hq).1⟩
    rw [all] at left expand square ⊢
    have : #G.edgeFinset * (#G.edgeFinset + k) =
        #G.edgeFinset * #G.edgeFinset + k * #G.edgeFinset := by ring
    omega

/-- Let `G` be a connected graph with `n ≥ 3` vertices and `m` edges, and let `k * m ≥ n * (n - 1)`.
If every edge has a list of at least `m + k` real numbers, then one can choose different labels
from the lists such that the sums `b v + ∑ x e` over the edges at `v` are all different. -/
theorem exists_list_antimagic [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) (k : ℕ)
    (hk : Fintype.card V * (Fintype.card V - 1) ≤ k * #G.edgeFinset)
    (L : Sym2 V → Finset ℝ) (hL : ∀ e ∈ G.edgeSet, #G.edgeFinset + k ≤ #(L e)) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ Set.InjOn x G.edgeSet ∧
      Function.Injective fun v ↦ b v + ∑ e ∈ G.incidenceFinset v, x e := by
  classical
  have pos : 0 < #G.edgeFinset + k := by
    rcases Nat.eq_zero_or_pos (#G.edgeFinset + k) with h | h
    · obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.1 h
      rw [h₁, Nat.mul_zero] at hk
      have : 0 < Fintype.card V * (Fintype.card V - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    · exact h
  obtain ⟨c, hc⟩ : ∃ c, c + 1 = #G.edgeFinset + k := ⟨_, Nat.succ_pred_eq_of_pos pos⟩
  let g : G.edgeSet → ℕ := fun e ↦ Fintype.equivFin _ e
  let g' : V → ℕ := fun v ↦ Fintype.equivFin _ v
  have hg : Function.Injective g := Fin.val_injective.comp (Equiv.injective _)
  have hg' : Function.Injective g' := Fin.val_injective.comp (Equiv.injective _)
  let R : Finset ((G.edgeSet × G.edgeSet) ⊕ (V × V)) :=
    disjSum {q | g q.1 < g q.2} {q | g' q.1 < g' q.2}
  obtain ⟨y, hy, hz⟩ := exists_choice (row G) (Sum.elim 0 fun q ↦ b q.1 - b q.2) R c
    (fun S hS ↦ row_expands hG hV (by convert hk) (by convert hc) g g' S
      (fun q hq ↦ by simpa [R] using hS (mem_toLeft.1 hq))
      (fun q hq ↦ by simpa [R] using hS (mem_toRight.1 hq)))
    (fun e ↦ L e) fun e ↦ by have := hL e e.property; omega
  let x (e : Sym2 V) : ℝ := if h : e ∈ G.edgeSet then y ⟨e, h⟩ else 0
  have hx (e : G.edgeSet) : x e = y e := dite_eq_left e.property
  have hs (v : V) :
      ∑ e ∈ G.incidenceFinset v, x e = ∑ e : G.edgeSet, if v ∈ e.val then y e else 0 := by
    rw [incidenceFinset_eq_filter, sum_filter, sum_subtype G.edgeFinset fun _ ↦ mem_edgeFinset]
    exact sum_congr rfl fun e _ ↦ by rw [hx]
  have edge (e f : G.edgeSet) (h : g e < g f) : y e ≠ y f := by
    have := hz (Sum.inl (e, f)) (by simpa [R] using h)
    simp only [row, Sum.elim_inl, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
      sum_ite_eq, mem_univ, ite_true, Pi.zero_apply, add_zero] at this
    exact sub_ne_zero.1 this
  have vertex (u v : V) (h : g' u < g' v) :
      b u + ∑ e ∈ G.incidenceFinset u, x e ≠ b v + ∑ e ∈ G.incidenceFinset v, x e := by
    have := hz (Sum.inr (u, v)) (by simpa [R] using h)
    simp only [row, Sum.elim_inr, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib] at this
    rw [hs, hs]
    intro he
    apply this
    linear_combination he
  refine ⟨x, fun e he ↦ ?_, fun e he f hf h ↦ ?_, fun u v h ↦ ?_⟩
  · rw [hx ⟨e, he⟩]
    exact hy ⟨e, he⟩
  · rw [hx ⟨e, he⟩, hx ⟨f, hf⟩] at h
    by_contra hne
    have hne : (⟨e, he⟩ : G.edgeSet) ≠ ⟨f, hf⟩ := fun h ↦ hne (congrArg Subtype.val h)
    rcases lt_or_gt_of_ne (hg.ne hne) with h' | h'
    · exact edge _ _ h' h
    · exact edge _ _ h' h.symm
  · by_contra hne
    rcases lt_or_gt_of_ne (hg'.ne hne) with h' | h'
    · exact vertex _ _ h' h
    · exact vertex _ _ h' h.symm

/-- The labels can be chosen from `{1, ..., m + k}`. For a tree with `n` vertices, `k = n` works. -/
theorem exists_vertexSum_injective [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) (k : ℕ)
    (hk : Fintype.card V * (Fintype.card V - 1) ≤ k * #G.edgeFinset) :
    ∃ ℓ : Sym2 V → ℕ, Set.MapsTo ℓ G.edgeSet (Set.Icc 1 (#G.edgeFinset + k)) ∧
      Set.InjOn ℓ G.edgeSet ∧ Function.Injective (vertexSum G ℓ) := by
  classical
  obtain ⟨x, hx, hi, hs⟩ := exists_list_antimagic G hG hV k hk
    (fun _ ↦ (Icc 1 (#G.edgeFinset + k)).map Nat.castEmbedding) (by simp) 0
  have hn (e) (he : e ∈ G.edgeSet) : ∃ a ∈ Icc 1 (#G.edgeFinset + k), (a : ℝ) = x e := by
    simpa only [mem_map, Nat.castEmbedding_apply] using hx e he
  choose! ℓ hℓ hcast using hn
  refine ⟨ℓ, fun e he ↦ mem_Icc.1 (hℓ e he), fun e he f hf h ↦ hi he hf ?_, fun u v h ↦ hs ?_⟩
  · rw [← hcast e he, ← hcast f hf, h]
  · have cast (v : V) : ∑ e ∈ G.incidenceFinset v, x e = vertexSum G ℓ v := by
      rw [vertexSum, Nat.cast_sum]
      exact sum_congr rfl fun e he ↦
        (hcast e (G.incidenceSet_subset v (mem_incidenceFinset.1 he))).symm
    simp only [Pi.zero_apply, zero_add, cast, h]

end Lists

/-! ### Spanning-Tree Coefficients and One Extra Label -/

section TreeCoeff

open MvPolynomial

open scoped Classical in
/-- Linear polynomial representing the vertex sum of `v` in `T`, with one variable per edge. -/
noncomputable def vertexSumPoly {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (v : V) : MvPolynomial T.edgeSet ℤ :=
  ∑ e : T.edgeSet, if v ∈ e.val then X e else 0

/-- The spanning-tree polynomial `P_T(x) = ∏_{e < f} (x_e - x_f) ∏_{u < v} (s_T(u) - s_T(v))`,
defined up to sign via the canonical enumerations of `E(T)` and `V`. -/
noncomputable def treePoly {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    MvPolynomial T.edgeSet ℤ :=
  let eE := (Fintype.equivFin T.edgeSet).symm
  let eV := (Fintype.equivFin V).symm
  (∏ i : Fin (Fintype.card T.edgeSet), ∏ j ∈ Finset.Ioi i, (X (eE i) - X (eE j))) *
    (∏ i : Fin (Fintype.card V), ∏ j ∈ Finset.Ioi i,
      (vertexSumPoly T (eV i) - vertexSumPoly T (eV j)))

/-- The coefficient `c(T)` of `∏_{e ∈ E(T)} x_e^m` in `treePoly T`, where `m = |E(T)|`. -/
noncomputable def treeCoeff {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] : ℤ :=
  (treePoly T).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ Fintype.card T.edgeSet)

private theorem card_sigma_Ioi_fin (n : ℕ) :
    2 * #(Finset.univ.sigma fun i : Fin n ↦ Finset.Ioi i) = n * (n - 1) := by
  let D : Finset (Fin n × Fin n) := {p | p.1 < p.2}
  have hcard : #(Finset.univ.sigma fun i : Fin n ↦ Finset.Ioi i) = #D := by
    refine Finset.card_bij (fun p _ ↦ (p.1, p.2))
      (fun p hp ↦ by simpa [D] using hp)
      (fun p _ q _ h ↦ by cases p; cases q; simp_all)
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simpa [D] using hp, rfl⟩)
  rw [hcard]
  have hdisj : Disjoint D (D.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨q, hq', rfl⟩ := mem_image.mp hq
    simp only [D, mem_filter, mem_univ, true_and] at hp hq'
    exact lt_asymm hp hq'
  have hunion : D ∪ D.image Prod.swap = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩
    simp only [D, mem_union, mem_filter, mem_univ, true_and, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq, mem_offDiag]
    constructor
    · rintro (h | ⟨c, d, hcd, rfl, rfl⟩)
      · exact h.ne
      · exact hcd.ne'
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr ⟨b, a, h, rfl, rfl⟩
  have hcard2 := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective, ← two_mul,
    offDiag_card, card_univ, Fintype.card_fin, ← Nat.mul_sub_one] at hcard2
  exact hcard2

private theorem totalDegree_prod_le_card {ι σ R : Type*} [CommRing R] (s : Finset ι)
    (p : ι → MvPolynomial σ R) (hp : ∀ i ∈ s, (p i).totalDegree ≤ 1) :
    (∏ i ∈ s, p i).totalDegree ≤ #s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    calc (p a * ∏ i ∈ s, p i).totalDegree
        ≤ (p a).totalDegree + (∏ i ∈ s, p i).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + #s := Nat.add_le_add (hp a (mem_insert_self a s))
          (ih fun i hi ↦ hp i (mem_insert_of_mem hi))
      _ = #s + 1 := Nat.add_comm _ _

private theorem totalDegree_sum_le_one {ι σ R : Type*} [CommRing R] (s : Finset ι)
    (p : ι → MvPolynomial σ R) (hp : ∀ i ∈ s, (p i).totalDegree ≤ 1) :
    (∑ i ∈ s, p i).totalDegree ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hp a (mem_insert_self a s)) (ih fun i hi ↦ hp i (mem_insert_of_mem hi)))

private theorem coeff_eq_zero_of_totalDegree_lt {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} {d : σ →₀ ℕ} (h : p.totalDegree < d.degree) : p.coeff d = 0 := by
  by_contra hc
  have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  have hdeg : d.degree = d.sum fun _ e ↦ e := rfl
  omega

private theorem coeff_prod_add_C {ι σ R : Type*} [CommRing R]
    (s : Finset ι) (g : ι → MvPolynomial σ R) (c : ι → R)
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ 1) (d : σ →₀ ℕ) (hd : d.degree = #s) :
    (∏ i ∈ s, (g i + C (c i))).coeff d = (∏ i ∈ s, g i).coeff d := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty => simp
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hd
    rw [prod_insert ha, prod_insert ha, add_mul,
      show ∀ p q : MvPolynomial σ R, (p + q).coeff d = p.coeff d + q.coeff d from fun p q ↦ by
        rw [AddMonoidAlgebra.coeff_add]
        rfl]
    have hdegP : (∏ i ∈ s, (g i + C (c i))).totalDegree ≤ #s := by
      refine totalDegree_prod_le_card s _ fun i hi ↦ ?_
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hg i (mem_insert_of_mem hi)) (by simp))
    have hC0 : (C (c a) * ∏ i ∈ s, (g i + C (c i))).coeff d = 0 := by
      refine coeff_eq_zero_of_totalDegree_lt ?_
      calc (C (c a) * ∏ i ∈ s, (g i + C (c i))).totalDegree
          ≤ (C (c a)).totalDegree + (∏ i ∈ s, (g i + C (c i))).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + #s := by simp [hdegP]
        _ < d.degree := by omega
    rw [hC0, add_zero, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have huv_eq : uv.1 + uv.2 = d := Finset.mem_antidiagonal.mp huv
    by_cases hga : (g a).coeff uv.1 = 0
    · simp [hga]
    · have h1 : uv.1.degree ≤ 1 := by
        have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hga)
        have hga1 := hg a (mem_insert_self a s)
        have : uv.1.degree = uv.1.sum fun _ e ↦ e := rfl
        omega
      have hdeg_add : uv.1.degree + uv.2.degree = d.degree := by
        rw [← huv_eq]
        exact (map_add Finsupp.degree uv.1 uv.2).symm
      by_cases hv : uv.2.degree = #s
      · rw [ih (fun i hi ↦ hg i (mem_insert_of_mem hi)) uv.2 hv]
      · have hgt : #s < uv.2.degree := by omega
        have hdegG : (∏ i ∈ s, g i).totalDegree ≤ #s :=
          totalDegree_prod_le_card s g fun i hi ↦ hg i (mem_insert_of_mem hi)
        rw [coeff_eq_zero_of_totalDegree_lt (hdegP.trans_lt hgt),
          coeff_eq_zero_of_totalDegree_lt (hdegG.trans_lt hgt)]

private theorem exists_injOn_of_card_le {α β : Type*} [Nonempty β]
    (S : Finset α) (L : α → Finset β) (hL : ∀ a ∈ S, #S ≤ #(L a)) :
    ∃ x : α → β, (∀ a ∈ S, x a ∈ L a) ∧ Set.InjOn x S := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary β, by simp, by simp⟩
  | @insert a s ha ih =>
    have hcard : #(insert a s) = #s + 1 := card_insert_of_notMem ha
    obtain ⟨x, hxL, hxinj⟩ := ih fun b hb ↦ by
      have := hL b (mem_insert_of_mem hb)
      omega
    have hnonempty : (L a \ s.image x).Nonempty := by
      rw [← Finset.card_pos]
      have h1 : #(s.image x) ≤ #s := card_image_le
      have h2 : #s + 1 ≤ #(L a) := hcard ▸ hL a (mem_insert_self a s)
      have h3 := card_sdiff_add_card_inter (L a) (s.image x)
      have h4 : #(L a ∩ s.image x) ≤ #(s.image x) := card_le_card inter_subset_right
      omega
    obtain ⟨y, hy⟩ := hnonempty
    rw [mem_sdiff] at hy
    refine ⟨Function.update x a y, ?_, ?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · simpa using hy.1
      · have hne : b ≠ a := fun h ↦ ha (h ▸ hb)
        simpa [Function.update_of_ne hne] using hxL b hb
    · intro b hb c hc hbc
      rcases mem_insert.mp (mem_coe.mp hb) with hba | hbs <;>
        rcases mem_insert.mp (mem_coe.mp hc) with hca | hcs
      · exact hba.trans hca.symm
      · have hnc : c ≠ a := fun h ↦ ha (h ▸ hcs)
        rw [hba, Function.update_self, Function.update_of_ne hnc] at hbc
        exact absurd (hbc ▸ mem_image_of_mem x hcs) hy.2
      · have hnb : b ≠ a := fun h ↦ ha (h ▸ hbs)
        rw [hca, Function.update_self, Function.update_of_ne hnb] at hbc
        exact absurd (hbc.symm ▸ mem_image_of_mem x hbs) hy.2
      · have hnb : b ≠ a := fun h ↦ ha (h ▸ hbs)
        have hnc : c ≠ a := fun h ↦ ha (h ▸ hcs)
        simp only [Function.update_of_ne hnb, Function.update_of_ne hnc] at hbc
        exact hxinj (mem_coe.mpr hbs) (mem_coe.mpr hcs) hbc

open scoped Classical in
/-- **Lemma 2 (One extra label from a spanning tree)**: If `G` contains a spanning subgraph `T`
with `|V| = |E(T)| + 1` and `treeCoeff T ≠ 0`, then for any edge lists of size at least
`|E(G)| + 1` and any real vertex offsets `b`, one can choose distinct labels from the lists so
that all offset vertex sums `b v + ∑_{e ∋ v} x e` are pairwise distinct. -/
theorem exists_list_antimagic_of_treeCoeff {V : Type*} [Fintype V]
    (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hcard : Fintype.card V = Fintype.card T.edgeSet + 1)
    (hc : treeCoeff T ≠ 0) (L : Sym2 V → Finset ℝ)
    (hL : ∀ e ∈ G.edgeSet, #G.edgeFinset + 1 ≤ #(L e)) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ Set.InjOn x G.edgeSet ∧
      Function.Injective fun v ↦ b v + ∑ e ∈ G.incidenceFinset v, x e := by
  have hsubE : T.edgeFinset ⊆ G.edgeFinset := fun e he ↦ by
    rw [mem_edgeFinset] at he ⊢
    exact edgeSet_mono hTG he
  let Eext := G.edgeFinset \ T.edgeFinset
  have hcardE : #Eext + #T.edgeFinset = #G.edgeFinset := card_sdiff_add_card_eq_card hsubE
  obtain ⟨x₀, hx₀L, hx₀inj⟩ := exists_injOn_of_card_le Eext L fun e he ↦ by
    have hmem : e ∈ G.edgeSet := (mem_edgeFinset).mp (sdiff_subset he)
    have := hL e hmem
    omega
  let used : Finset ℝ := Eext.image x₀
  have hused : #used ≤ #Eext := card_image_le
  let L' : T.edgeSet → Finset ℝ := fun e ↦ L e.val \ used
  set m : ℕ := Fintype.card T.edgeSet
  have hm : m = #T.edgeFinset := by
    simp [m, SimpleGraph.edgeFinset]
  have hL' : ∀ e : T.edgeSet, m < #(L' e) := by
    intro e
    have hmem : e.val ∈ G.edgeSet := edgeSet_mono hTG e.property
    have h1 := hL e.val hmem
    have h2 := card_sdiff_add_card_inter (L e.val) used
    have h3 : #(L e.val ∩ used) ≤ #used := card_le_card inter_subset_right
    change m < #(L e.val \ used)
    omega
  let b' : V → ℝ := fun v ↦ b v + ∑ e ∈ G.incidenceFinset v with e ∉ T.edgeFinset, x₀ e
  let sℝ (v : V) : MvPolynomial T.edgeSet ℝ :=
    MvPolynomial.map (Int.castRingHom ℝ) (vertexSumPoly T v)
  let eE := (Fintype.equivFin T.edgeSet).symm
  let eV := (Fintype.equivFin V).symm
  let IE : Finset (Σ _ : Fin m, Fin m) := Finset.univ.sigma Finset.Ioi
  let IV : Finset (Σ _ : Fin (Fintype.card V), Fin (Fintype.card V)) := Finset.univ.sigma Finset.Ioi
  let I := IE.disjSum IV
  let g : (Σ _ : Fin m, Fin m) ⊕ (Σ _ : Fin (Fintype.card V), Fin (Fintype.card V)) →
      MvPolynomial T.edgeSet ℝ :=
    Sum.elim (fun p ↦ X (eE p.1) - X (eE p.2)) (fun p ↦ sℝ (eV p.1) - sℝ (eV p.2))
  let cOff : (Σ _ : Fin m, Fin m) ⊕ (Σ _ : Fin (Fintype.card V), Fin (Fintype.card V)) → ℝ :=
    Sum.elim (fun _ ↦ 0) (fun p ↦ b' (eV p.1) - b' (eV p.2))
  let Q : MvPolynomial T.edgeSet ℝ := ∏ i ∈ I, (g i + C (cOff i))
  have hIcard : #I = m * m := by
    have hE : 2 * #IE = m * (m - 1) := card_sigma_Ioi_fin m
    have hV : 2 * #IV = (m + 1) * m := by
      have h0 := card_sigma_Ioi_fin (Fintype.card V)
      change 2 * #IV = Fintype.card V * (Fintype.card V - 1) at h0
      rw [h0, hcard, Nat.add_sub_cancel]
    rw [card_disjSum]
    have hsum : 2 * (#IE + #IV) = 2 * (m * m) := by
      rw [mul_add, hE, hV]
      rcases hm_eq : m with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    omega
  have hgdeg : ∀ i ∈ I, (g i).totalDegree ≤ 1 := by
    intro i _
    rcases i with p | p
    · exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X]))
    · have hsdeg (v : V) : (sℝ v).totalDegree ≤ 1 := by
        simp only [sℝ, vertexSumPoly, map_sum]
        refine totalDegree_sum_le_one Finset.univ _ fun e _ ↦ ?_
        by_cases hv : v ∈ e.val
        · simp [hv, MvPolynomial.totalDegree_X]
        · simp [hv]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hsdeg (eV p.1)) (hsdeg (eV p.2)))
  let t : T.edgeSet →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ m
  have htdeg : t.degree = #I := by
    rw [hIcard]
    change (t.sum fun _ e ↦ e) = m * m
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [t, m]
  have hPmap : ∏ i ∈ I, g i = MvPolynomial.map (Int.castRingHom ℝ) (treePoly T) := by
    rw [Finset.prod_disjSum]
    simp only [g, Sum.elim_inl, Sum.elim_inr, IE, IV, Finset.prod_sigma', treePoly, map_mul,
      map_prod, map_sub, map_X, sℝ, eE, eV]
    rfl
  have hQcoeff : Q.coeff t = (treeCoeff T : ℝ) := by
    rw [coeff_prod_add_C I g cOff hgdeg t htdeg, hPmap, MvPolynomial.coeff_map, treeCoeff]
    rfl
  have hQne : Q.coeff t ≠ 0 := by
    rw [hQcoeff]
    exact Int.cast_ne_zero.mpr hc
  have hQdeg : Q.totalDegree = t.degree := by
    refine le_antisymm ?_ (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hQne))
    rw [htdeg]
    exact totalDegree_prod_le_card I _ fun i hi ↦
      (MvPolynomial.totalDegree_add _ _).trans (max_le (hgdeg i hi) (by simp))
  obtain ⟨y, hyL', hyQ⟩ :=
    combinatorial_nullstellensatz_exists_eval_ne_zero Q t hQne hQdeg L' fun e ↦ by
      simpa [t] using hL' e
  let x : Sym2 V → ℝ := fun e ↦ if h : e ∈ T.edgeSet then y ⟨e, h⟩ else x₀ e
  have hxeT (e : T.edgeSet) : x e.val = y e := dite_eq_left e.property
  have hxeNotT {e : Sym2 V} (he : e ∉ T.edgeSet) : x e = x₀ e := dite_eq_right he
  have hevalQ : ∀ i ∈ I, MvPolynomial.eval y (g i + C (cOff i)) ≠ 0 := by
    simpa [Q, map_prod, prod_ne_zero_iff] using hyQ
  have hyinj : Function.Injective y := by
    intro e f hef
    by_contra hne
    have hne' : eE.symm e ≠ eE.symm f := eE.symm.injective.ne hne
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hne0 := hevalQ (Sum.inl ⟨eE.symm e, eE.symm f⟩)
        (mem_disjSum.mpr (Or.inl (by simpa [IE] using hlt)))
      simp [g, cOff, hef] at hne0
    · have hne0 := hevalQ (Sum.inl ⟨eE.symm f, eE.symm e⟩)
        (mem_disjSum.mpr (Or.inl (by simpa [IE] using hlt)))
      simp [g, cOff, hef] at hne0
  have hsum_eq (v : V) :
      b v + ∑ e ∈ G.incidenceFinset v, x e =
        MvPolynomial.eval y (sℝ v) + b' v := by
    have hsplit : ∑ e ∈ G.incidenceFinset v, x e =
        (∑ e ∈ G.incidenceFinset v with e ∈ T.edgeFinset, x e) +
        (∑ e ∈ G.incidenceFinset v with e ∉ T.edgeFinset, x e) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hTpart : ∑ e ∈ G.incidenceFinset v with e ∈ T.edgeFinset, x e =
        MvPolynomial.eval y (sℝ v) := by
      have hfilt : {e ∈ G.incidenceFinset v | e ∈ T.edgeFinset} = T.incidenceFinset v := by
        ext e
        simp only [mem_filter, incidenceFinset_eq_filter, mem_edgeFinset]
        exact ⟨fun ⟨⟨_, hv⟩, hT⟩ ↦ ⟨hT, hv⟩, fun ⟨hT, hv⟩ ↦ ⟨⟨edgeSet_mono hTG hT, hv⟩, hT⟩⟩
      have hsub : ∑ e ∈ T.edgeFinset, (if v ∈ e then x e else 0) =
          ∑ e : T.edgeSet, if v ∈ e.val then x e.val else 0 :=
        Finset.sum_subtype T.edgeFinset (fun _ ↦ mem_edgeFinset)
          (fun e ↦ if v ∈ e then x e else 0)
      rw [hfilt, incidenceFinset_eq_filter, sum_filter, hsub]
      simp only [sℝ, vertexSumPoly, map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hv : v ∈ e.val
      · simp [hv, hxeT]
      · simp [hv]
    have hNotTpart : ∑ e ∈ G.incidenceFinset v with e ∉ T.edgeFinset, x e =
        ∑ e ∈ G.incidenceFinset v with e ∉ T.edgeFinset, x₀ e := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnot : e ∉ T.edgeSet := by
        simpa [mem_edgeFinset] using (mem_filter.mp he).2
      exact hxeNotT hnot
    rw [hsplit, hTpart, hNotTpart]
    simp only [b']
    ring
  refine ⟨x, ?_, ?_, ?_⟩
  · intro e he
    by_cases hT : e ∈ T.edgeSet
    · rw [hxeT ⟨e, hT⟩]
      exact (mem_sdiff.mp (hyL' ⟨e, hT⟩)).1
    · rw [hxeNotT hT]
      exact hx₀L e (mem_sdiff.mpr ⟨(mem_edgeFinset).mpr he, by simpa [mem_edgeFinset] using hT⟩)
  · intro e he f hf hef
    by_cases hTe : e ∈ T.edgeSet <;> by_cases hTf : f ∈ T.edgeSet
    · rw [hxeT ⟨e, hTe⟩, hxeT ⟨f, hTf⟩] at hef
      exact congrArg Subtype.val (hyinj hef)
    · rw [hxeT ⟨e, hTe⟩, hxeNotT hTf] at hef
      have hfext : f ∈ Eext :=
        mem_sdiff.mpr ⟨(mem_edgeFinset).mpr hf, by simpa [mem_edgeFinset] using hTf⟩
      exact absurd (hef ▸ mem_image_of_mem x₀ hfext) (mem_sdiff.mp (hyL' ⟨e, hTe⟩)).2
    · rw [hxeNotT hTe, hxeT ⟨f, hTf⟩] at hef
      have heext : e ∈ Eext :=
        mem_sdiff.mpr ⟨(mem_edgeFinset).mpr he, by simpa [mem_edgeFinset] using hTe⟩
      exact absurd (hef.symm ▸ mem_image_of_mem x₀ heext) (mem_sdiff.mp (hyL' ⟨f, hTf⟩)).2
    · rw [hxeNotT hTe, hxeNotT hTf] at hef
      have heext : e ∈ Eext :=
        mem_sdiff.mpr ⟨(mem_edgeFinset).mpr he, by simpa [mem_edgeFinset] using hTe⟩
      have hfext : f ∈ Eext :=
        mem_sdiff.mpr ⟨(mem_edgeFinset).mpr hf, by simpa [mem_edgeFinset] using hTf⟩
      exact hx₀inj (mem_coe.mpr heext) (mem_coe.mpr hfext) hef
  · intro u v huv
    dsimp only at huv
    rw [hsum_eq u, hsum_eq v] at huv
    by_contra hne
    have hne' : eV.symm u ≠ eV.symm v := eV.symm.injective.ne hne
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hne0 := hevalQ (Sum.inr ⟨eV.symm u, eV.symm v⟩)
        (mem_disjSum.mpr (Or.inr (by simpa [IV] using hlt)))
      simp only [g, cOff, Sum.elim_inr, Equiv.apply_symm_apply, map_add, map_sub,
        MvPolynomial.eval_C] at hne0
      exact hne0 (by linarith)
    · have hne0 := hevalQ (Sum.inr ⟨eV.symm v, eV.symm u⟩)
        (mem_disjSum.mpr (Or.inr (by simpa [IV] using hlt)))
      simp only [g, cOff, Sum.elim_inr, Equiv.apply_symm_apply, map_add, map_sub,
        MvPolynomial.eval_C] at hne0
      exact hne0 (by linarith)

private def isoEdgePerm {V : Type*} {T : SimpleGraph V} (φ : T ≃g T) :
    Equiv.Perm T.edgeSet where
  toFun e := ⟨Sym2.map φ e.val, by
    rcases e with ⟨e, he⟩
    induction e with | _ a b =>
    simpa [mem_edgeSet] using (φ.map_rel_iff).mpr he⟩
  invFun e := ⟨Sym2.map φ.symm e.val, by
    rcases e with ⟨e, he⟩
    induction e with | _ a b =>
    simpa [mem_edgeSet] using (φ.symm.map_rel_iff).mpr he⟩
  left_inv e := Subtype.ext (by simp [Sym2.map_map])
  right_inv e := Subtype.ext (by simp [Sym2.map_map])

private theorem tree_firstDart_eq_of_adj {V : Type*} {T : SimpleGraph V}
    {u₀ v₀ : V} (hadj : T.Adj u₀ v₀) (f : ∀ x : V, T.Walk x u₀) (hf : ∀ x, (f x).IsPath)
    (g : ∀ x : V, T.Walk x v₀) (hg' : ∀ x (p : T.Walk x v₀), p.IsPath → p = g x)
    {w : V} (hwu : w ≠ u₀) (hwv : w ≠ v₀) :
    ((f w).firstDart (Walk.not_nil_of_ne hwu)).edge =
      ((g w).firstDart (Walk.not_nil_of_ne hwv)).edge := by
  classical
  by_cases hmem : v₀ ∈ (f w).support
  · have hgw : g w = (f w).takeUntil v₀ hmem :=
      (hg' w _ ((hf w).takeUntil hmem)).symm
    rw [hgw]
    generalize hfu : f w = p at hmem ⊢
    cases p with
    | nil => exact absurd rfl hwu
    | @cons _ b _ h q =>
      simp [Walk.takeUntil, hwv, Dart.edge]
  · have hpath : ((f w).concat hadj).IsPath := (hf w).concat hmem hadj
    have hgw : g w = (f w).concat hadj := (hg' w _ hpath).symm
    rw [hgw]
    generalize hfu : f w = p
    cases p with
    | nil => exact absurd rfl hwu
    | cons _ _ => simp [Walk.concat_cons, Dart.edge]

private theorem sign_mul_isoEdgePerm_eq_neg_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (φ : T ≃g T)
    {u₀ v₀ : V} (hadj : T.Adj u₀ v₀) (hu₀ : φ u₀ = v₀) (hv₀ : φ v₀ = u₀) :
    Equiv.Perm.sign (φ.toEquiv : Equiv.Perm V) * (isoEdgePerm φ).sign = -1 := by
  classical
  have huv : u₀ ≠ v₀ := T.ne_of_adj hadj
  choose f hf hf' using (hT.existsUnique_path · u₀)
  choose g hg hg' using (hT.existsUnique_path · v₀)
  have hfirst_eq (w : V) (hwu : w ≠ u₀) (hwv : w ≠ v₀) :
      ((f w).firstDart (Walk.not_nil_of_ne hwu)).edge =
        ((g w).firstDart (Walk.not_nil_of_ne hwv)).edge :=
    tree_firstDart_eq_of_adj hadj f hf g hg' hwu hwv
  let V' := {w : V // w ≠ u₀ ∧ w ≠ v₀}
  let E' := {e : T.edgeSet // e.val ≠ s(u₀, v₀)}
  have hmemE' (w : V') :
      ((f w.val).firstDart (Walk.not_nil_of_ne w.property.1)).edge ≠ s(u₀, v₀) := by
    intro h
    have hmem : w.val ∈ ((f w.val).firstDart (Walk.not_nil_of_ne w.property.1)).edge :=
      Sym2.mem_mk_left _ _
    rw [h, Sym2.mem_iff] at hmem
    rcases hmem with h1 | h2
    · exact w.property.1 h1
    · exact w.property.2 h2
  let toE' (w : V') : E' :=
    ⟨⟨((f w.val).firstDart (Walk.not_nil_of_ne w.property.1)).edge, by simp⟩, hmemE' w⟩
  have htoE'_inj : Function.Injective toE' := by
    have aux (a b : V') (hab : toE' a = toE' b) (hlen : (f a.val).length ≤ (f b.val).length) :
        a = b := by
      have h : ((f a.val).firstDart (Walk.not_nil_of_ne a.property.1)).edge =
          ((f b.val).firstDart (Walk.not_nil_of_ne b.property.1)).edge :=
        congrArg (fun x : E' ↦ x.val.val) hab
      apply Subtype.ext
      rw [dart_edge_eq_iff] at h
      rcases h with h | h
      · exact congrArg (·.fst) h
      · have h1 : (f a.val).snd = b.val := by
          have := congrArg (·.snd) h
          simpa using this
        have htail : ((f a.val).tail.copy h1 rfl).IsPath := by
          rw [Walk.isPath_copy]
          exact (hf a.val).tail
        have h3 := congrArg Walk.length (hf' b.val _ htail)
        rw [Walk.length_copy] at h3
        have h4 := Walk.length_tail_add_one (Walk.not_nil_of_ne a.property.1) (p := f a.val)
        omega
    intro a b hab
    rcases le_total (f a.val).length (f b.val).length with hlen | hlen
    · exact aux a b hab hlen
    · exact (aux b a hab.symm hlen).symm
  have htoE'_surj : Function.Surjective toE' := by
    rintro ⟨⟨e, he⟩, hne⟩
    induction e with | _ x y =>
    wlog hlen : (f x).length ≤ (f y).length generalizing x y
    · have he' : s(y, x) ∈ T.edgeSet := by rwa [Sym2.eq_swap]
      have hne' : s(y, x) ≠ s(u₀, v₀) := by rwa [Sym2.eq_swap]
      obtain ⟨w, hw⟩ := this y x he' hne' (le_of_not_ge hlen)
      refine ⟨w, Subtype.ext (Subtype.ext ?_)⟩
      simpa [Sym2.eq_swap] using congrArg (fun z : E' ↦ z.val.val) hw
    have hxy : T.Adj x y := he
    have hyu : y ≠ u₀ := by
      intro hyu_eq
      subst hyu_eq
      rw [← hf' y .nil Walk.IsPath.nil, Walk.length_nil,
        ← hf' x (.cons hxy .nil) (Walk.IsPath.nil.cons (by simpa using hxy.ne)),
        Walk.length_cons, Walk.length_nil] at hlen
      simp at hlen
    have hyv : y ≠ v₀ := by
      intro hyv_eq
      subst hyv_eq
      by_cases hxu : x = u₀
      · subst hxu; exact hne rfl
      · have hfx : (f x).length ≥ 1 := by
          cases h : f x with
          | nil => exact absurd rfl hxu
          | cons _ _ => simp
        have hfv : (f y).length = 1 := by
          rw [← hf' y (.cons hadj.symm .nil) (Walk.IsPath.nil.cons (by simpa using hadj.ne'))]
          simp
        have hlen1 : (f x).length = 1 := by omega
        obtain ⟨h1, h2⟩ : ∃ h1 : T.Adj x u₀, f x = .cons h1 .nil := by
          cases h : f x with
          | nil => simp [h] at hlen1
          | @cons _ z _ hxz p =>
            cases p with
            | nil => exact ⟨hxz, rfl⟩
            | cons _ _ => simp [h] at hlen1
        have hpath : (Walk.cons hxy.symm (f x)).IsPath := by
          rw [h2, Walk.cons_isPath_iff]
          refine ⟨(Walk.IsPath.nil.cons (by simpa using h1.ne)), ?_⟩
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false, not_or]
          exact ⟨hxy.ne', huv.symm⟩
        have hceq := hf' y _ hpath
        rw [h2] at hceq
        have := congrArg Walk.length hceq
        simp [hfv] at this
    refine ⟨⟨y, hyu, hyv⟩, Subtype.ext (Subtype.ext ?_)⟩
    change ((f y).firstDart (Walk.not_nil_of_ne hyu)).edge = s(x, y)
    have hcons : f y = .cons hxy.symm (f x) := by
      refine (hf' y (.cons hxy.symm (f x)) ?_).symm
      dsimp only
      rw [Walk.cons_isPath_iff]
      refine ⟨hf x, fun hy_mem ↦ ?_⟩
      have htake : (f x).takeUntil y hy_mem = .cons hxy .nil :=
        (hT.existsUnique_path x y).unique ((hf x).takeUntil hy_mem) (by simp [hxy.ne])
      have hspec := congrArg Walk.length ((f x).take_spec hy_mem)
      rw [Walk.length_append, htake, Walk.length_cons, Walk.length_nil,
        hf' y _ ((hf x).dropUntil hy_mem)] at hspec
      omega
    rw [hcons]
    simp [Dart.edge, Sym2.eq_swap]
  let ψ : V' ≃ E' := Equiv.ofBijective toE' ⟨htoE'_inj, htoE'_surj⟩
  have hV'_inv (w : V) : (φ w ≠ u₀ ∧ φ w ≠ v₀) ↔ (w ≠ u₀ ∧ w ≠ v₀) := by
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨fun h ↦ h2 (h ▸ hu₀), fun h ↦ h1 (h ▸ hv₀)⟩
    · exact ⟨fun h ↦ h2 (φ.injective (h.trans hv₀.symm)),
        fun h ↦ h1 (φ.injective (h.trans hu₀.symm))⟩
  have hE'_inv (e : T.edgeSet) : (isoEdgePerm φ e).val ≠ s(u₀, v₀) ↔ e.val ≠ s(u₀, v₀) := by
    constructor <;> intro h he
    · apply h
      have hmap : Sym2.map φ s(u₀, v₀) = s(u₀, v₀) := by
        simp [hu₀, hv₀, Sym2.eq_swap]
      simpa [isoEdgePerm, he] using hmap
    · apply h
      have hmap : Sym2.map φ.symm s(u₀, v₀) = s(u₀, v₀) := by
        have h1 : φ.symm u₀ = v₀ := φ.symm_apply_eq.mpr hv₀.symm
        have h2 : φ.symm v₀ = u₀ := φ.symm_apply_eq.mpr hu₀.symm
        simp [h1, h2, Sym2.eq_swap]
      have := congrArg (Sym2.map φ.symm) he
      simpa [isoEdgePerm, Sym2.map_map, hmap] using this
  let σV : Equiv.Perm V := φ.toEquiv
  let σV' : Equiv.Perm V' := Equiv.Perm.subtypePerm σV hV'_inv
  let σE' : Equiv.Perm E' := Equiv.Perm.subtypePerm (isoEdgePerm φ) hE'_inv
  have hconj : σE' = ψ.permCongr σV' := by
    apply Equiv.ext
    intro e
    obtain ⟨⟨w, hwu, hwv⟩, rfl⟩ := ψ.surjective e
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    apply Subtype.ext
    apply Subtype.ext
    change Sym2.map φ ((f w).firstDart (Walk.not_nil_of_ne hwu)).edge =
      ((f (φ w)).firstDart (Walk.not_nil_of_ne ((hV'_inv w).mpr ⟨hwu, hwv⟩).1)).edge
    rw [hfirst_eq w hwu hwv]
    have hmap_path : ((g w).map φ.toHom).IsPath :=
      (hg w).map φ.injective
    have hf_phi : f (φ w) = ((g w).map φ.toHom).copy rfl hv₀ :=
      (hf' (φ w) _ (by simpa [Walk.isPath_copy] using hmap_path)).symm
    rw [hf_phi]
    generalize hgw : g w = q
    cases q with
    | nil => exact absurd rfl hwv
    | @cons _ b _ h p =>
      simp [Dart.edge]
  have hofSubV : Equiv.swap u₀ v₀ * σV = Equiv.Perm.ofSubtype σV' := by
    apply Equiv.ext
    intro w
    simp only [Equiv.Perm.mul_apply]
    by_cases hw : w ≠ u₀ ∧ w ≠ v₀
    · rw [Equiv.Perm.ofSubtype_apply_of_mem σV' hw]
      have hφw := (hV'_inv w).mpr hw
      exact Equiv.swap_apply_of_ne_of_ne hφw.1 hφw.2
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem σV' hw]
      push Not at hw
      by_cases hwu : w = u₀
      · subst hwu; simp [σV, hu₀]
      · have hwv : w = v₀ := hw hwu
        subst hwv; simp [σV, hv₀]
  have hofSubE : isoEdgePerm φ = Equiv.Perm.ofSubtype σE' := by
    apply Equiv.ext
    intro e
    by_cases he : e.val ≠ s(u₀, v₀)
    · rw [Equiv.Perm.ofSubtype_apply_of_mem σE' he]
      rfl
    · rw [Equiv.Perm.ofSubtype_apply_of_not_mem σE' he]
      push Not at he
      apply Subtype.ext
      simp [isoEdgePerm, he, hu₀, hv₀, Sym2.eq_swap]
  have hs1 : (Equiv.swap u₀ v₀).sign * σV.sign = σV'.sign := by
    rw [← map_mul, hofSubV, Equiv.Perm.sign_ofSubtype]
  have hs2 : (isoEdgePerm φ).sign = σV'.sign := by
    rw [hofSubE, Equiv.Perm.sign_ofSubtype, hconj, Equiv.Perm.sign_permCongr]
  rw [Equiv.Perm.sign_swap huv] at hs1
  change σV.sign * (isoEdgePerm φ).sign = -1
  rw [hs2]
  have hmul : (-1 : ℤˣ) * σV.sign * σV'.sign = σV'.sign * σV'.sign := by
    rw [hs1]
  have hsq : σV'.sign * σV'.sign = 1 := Int.units_mul_self σV'.sign
  rw [hsq] at hmul
  have := congrArg ((-1 : ℤˣ) * ·) hmul
  simpa [mul_assoc] using this

open scoped Classical in
/-- **Lemma 4**: If a tree `T` has an automorphism swapping the two endpoints of some edge,
then `treeCoeff T = 0`. -/
theorem treeCoeff_eq_zero_of_edge_reversing_aut {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (φ : T ≃g T) {u₀ v₀ : V} (hadj : T.Adj u₀ v₀)
    (hu₀ : φ u₀ = v₀) (hv₀ : φ v₀ = u₀) : treeCoeff T = 0 := by
  let σV : Equiv.Perm V := φ.toEquiv
  let σE : Equiv.Perm T.edgeSet := isoEdgePerm φ
  let eE := (Fintype.equivFin T.edgeSet).symm
  let eV := (Fintype.equivFin V).symm
  let τE : Equiv.Perm (Fin (Fintype.card T.edgeSet)) := eE.symm.permCongr σE
  let τV : Equiv.Perm (Fin (Fintype.card V)) := eV.symm.permCongr σV
  have hrename_vs (v : V) :
      MvPolynomial.rename σE (vertexSumPoly T v) = vertexSumPoly T (φ v) := by
    simp only [vertexSumPoly, map_sum]
    refine Fintype.sum_equiv σE _ _ fun e ↦ ?_
    have hmem : φ v ∈ (σE e).val ↔ v ∈ e.val := by
      change φ v ∈ Sym2.map φ e.val ↔ v ∈ e.val
      simp [Sym2.mem_map]
    by_cases hv : v ∈ e.val
    · simp [hv, hmem.mpr hv]
    · simp [hv, mt hmem.mp hv]
  have hrename_poly : MvPolynomial.rename σE (treePoly T) = -(treePoly T) := by
    simp only [treePoly, map_mul, map_prod, map_sub, rename_X, hrename_vs]
    have hE_eq : ∀ i, σE ((Fintype.equivFin T.edgeSet).symm i) =
        (Fintype.equivFin T.edgeSet).symm (τE i) := fun i ↦ by
      have h1 : τE i = eE.symm (σE (eE i)) := by
        change (eE.symm.permCongr σE) i = _
        rw [Equiv.permCongr_apply, Equiv.symm_symm]
      rw [h1, Equiv.apply_symm_apply]
    have hV_eq : ∀ i, φ ((Fintype.equivFin V).symm i) =
        (Fintype.equivFin V).symm (τV i) := fun i ↦ by
      have h1 : τV i = eV.symm (σV (eV i)) := by
        change (eV.symm.permCongr σV) i = _
        rw [Equiv.permCongr_apply, Equiv.symm_symm]
      rw [h1, Equiv.apply_symm_apply]
      rfl
    simp_rw [hE_eq, hV_eq]
    rw [τE.prod_Ioi_comp_eq_sign_mul_prod
        (f := fun i j ↦ X ((Fintype.equivFin T.edgeSet).symm i) -
          X ((Fintype.equivFin T.edgeSet).symm j)) (fun _ _ ↦ by ring),
      τV.prod_Ioi_comp_eq_sign_mul_prod
        (f := fun i j ↦ vertexSumPoly T ((Fintype.equivFin V).symm i) -
          vertexSumPoly T ((Fintype.equivFin V).symm j)) (fun _ _ ↦ by ring)]
    have hsign : (τE.sign : ℤ) * (τV.sign : ℤ) = -1 := by
      have hτE : τE.sign = σE.sign := Equiv.Perm.sign_permCongr eE.symm σE
      have hτV : τV.sign = σV.sign := Equiv.Perm.sign_permCongr eV.symm σV
      rw [hτE, hτV]
      have h : (σV.sign * σE.sign : ℤˣ) = -1 :=
        sign_mul_isoEdgePerm_eq_neg_one hT φ hadj hu₀ hv₀
      have hc := congrArg (fun u : ℤˣ ↦ (u : ℤ)) h
      simp only [Units.val_mul, Units.val_neg, Units.val_one] at hc
      linarith
    calc ((τE.sign : ℤ) * ∏ i, ∏ j ∈ Finset.Ioi i, (X (eE i) - X (eE j))) *
          ((τV.sign : ℤ) * ∏ i, ∏ j ∈ Finset.Ioi i,
            (vertexSumPoly T (eV i) - vertexSumPoly T (eV j)))
        = ((τE.sign : ℤ) * (τV.sign : ℤ)) *
          ((∏ i, ∏ j ∈ Finset.Ioi i, (X (eE i) - X (eE j))) *
            (∏ i, ∏ j ∈ Finset.Ioi i, (vertexSumPoly T (eV i) - vertexSumPoly T (eV j)))) := by
          ring
      _ = -((∏ i, ∏ j ∈ Finset.Ioi i, (X (eE i) - X (eE j))) *
            (∏ i, ∏ j ∈ Finset.Ioi i, (vertexSumPoly T (eV i) - vertexSumPoly T (eV j)))) := by
          rw [← Int.cast_mul, hsign]
          simp
  let t : T.edgeSet →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ Fintype.card T.edgeSet
  have ht_inv : Finsupp.mapDomain σE t = t := by
    ext e
    rw [Finsupp.mapDomain_equiv_apply]
    simp [t]
  have hcoeff_eq : (MvPolynomial.rename σE (treePoly T)).coeff t = (treePoly T).coeff t := by
    nth_rw 1 [← ht_inv]
    exact MvPolynomial.coeff_rename_mapDomain σE σE.injective (treePoly T) t
  have hneg : treeCoeff T = -treeCoeff T := by
    unfold treeCoeff
    calc (treePoly T).coeff t
        = (MvPolynomial.rename σE (treePoly T)).coeff t := hcoeff_eq.symm
      _ = (-(treePoly T)).coeff t := by rw [hrename_poly]
      _ = -(treePoly T).coeff t := by
          rw [AddMonoidAlgebra.coeff_neg]
          rfl
  omega

/-! ### Alon's Coefficient Formula, Stars, and Universal Vertices -/

private theorem sum_pow_mul_inv_prod_sub {F : Type*} [Field F] [DecidableEq F]
    (s : Finset F) (hs : s.Nonempty) {k : ℕ} (hk : k ≤ #s - 1) :
    ∑ a ∈ s, a ^ k * (∏ b ∈ s.erase a, (a - b))⁻¹ = if k = #s - 1 then 1 else 0 := by
  let f : Polynomial F := Polynomial.X ^ k
  have hdeg : f.degree < #s := by
    rw [Polynomial.degree_X_pow]
    have hpos : 0 < #s := hs.card_pos
    exact_mod_cast (by omega : k < #s)
  have hint := Lagrange.eq_interpolate (s := s) (v := id) (f := f) (Set.injOn_id (s : Set F)) hdeg
  have hcoeff : f.coeff (#s - 1) =
      ∑ i ∈ s, (Polynomial.C (f.eval i) * Lagrange.basis s id i).coeff (#s - 1) := by
    have h1 := congrArg (Polynomial.lcoeff F (#s - 1)) hint
    rw [Lagrange.interpolate_apply, map_sum] at h1
    simpa [Polynomial.lcoeff_apply] using h1
  have hlhs : f.coeff (#s - 1) = if k = #s - 1 then 1 else 0 := by
    simp [f, Polynomial.coeff_X_pow, eq_comm]
  rw [hlhs] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Polynomial.coeff_C_mul]
  have heval : f.eval a = a ^ k := by simp [f]
  have hlead : (Lagrange.basis s id a).coeff (#s - 1) = (∏ b ∈ s.erase a, (a - b))⁻¹ := by
    have hnd := Lagrange.natDegree_basis (Set.injOn_id (s : Set F)) ha
    have hlc := Lagrange.leadingCoeff_basis (Set.injOn_id (s : Set F)) ha
    rw [Polynomial.leadingCoeff, hnd] at hlc
    simpa using hlc
  rw [heval, hlead]

/-- **Alon's multivariate coefficient formula**: if `P` has total degree at most `∑ i, t i` and
each `S i` has size `t i + 1`, then the coefficient of `∏ i, X i ^ (t i)` in `P` is given by the
Lagrange interpolation sum over the grid `∏ i, S i`. -/
theorem mvPolynomial_coeff_eq_sum_eval {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]
    [DecidableEq F] (P : MvPolynomial ι F) (t : ι → ℕ) (S : ι → Finset F)
    (hS : ∀ i, #(S i) = t i + 1) (hdeg : P.totalDegree ≤ ∑ i, t i) :
    P.coeff (Finsupp.equivFunOnFinite.symm t) =
      ∑ x ∈ Fintype.piFinset S,
        MvPolynomial.eval x P * (∏ i, ∏ a ∈ (S i).erase (x i), (x i - a))⁻¹ := by
  let t₀ : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm t
  have hmon (d : ι →₀ ℕ) (hd : d.sum (fun _ e ↦ e) ≤ ∑ i, t i) (c : F) :
      (monomial d c).coeff t₀ =
        ∑ x ∈ Fintype.piFinset S,
          MvPolynomial.eval x (monomial d c) *
            (∏ i, ∏ a ∈ (S i).erase (x i), (x i - a))⁻¹ := by
    have heval (x : ι → F) :
        MvPolynomial.eval x (monomial d c) * (∏ i, ∏ a ∈ (S i).erase (x i), (x i - a))⁻¹ =
          c * ∏ i, (x i) ^ (d i) * (∏ a ∈ (S i).erase (x i), (x i - a))⁻¹ := by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        ← Finset.prod_inv_distrib, mul_assoc, ← Finset.prod_mul_distrib]
    simp_rw [heval, ← Finset.mul_sum]
    rw [← Finset.prod_univ_sum (t := S)
      (f := fun i a ↦ a ^ (d i) * (∏ b ∈ (S i).erase a, (a - b))⁻¹)]
    have hfactor : ∀ i, ∑ a ∈ S i, a ^ (d i) * (∏ b ∈ (S i).erase a, (a - b))⁻¹ =
        if d i ≤ t i then (if d i = t i then 1 else 0) else
          ∑ a ∈ S i, a ^ (d i) * (∏ b ∈ (S i).erase a, (a - b))⁻¹ := by
      intro i
      by_cases hle : d i ≤ t i
      · rw [ite_eq_left hle]
        have hsne : (S i).Nonempty := Finset.card_pos.mp (by rw [hS i]; omega)
        have hsub : #(S i) - 1 = t i := by rw [hS i]; omega
        simpa [hsub] using sum_pow_mul_inv_prod_sub (S i) hsne (by omega : d i ≤ #(S i) - 1)
      · rw [ite_eq_right hle]
    by_cases hdt : d = t₀
    · subst hdt
      have h1 : ∀ i, ∑ a ∈ S i, a ^ (t₀ i) * (∏ b ∈ (S i).erase a, (a - b))⁻¹ = 1 := by
        intro i
        have h := hfactor i
        simpa [t₀] using h
      simp [h1]
    · rw [MvPolynomial.coeff_monomial, ite_eq_right hdt]
      have hlt : ∃ i, d i < t i := by
        by_contra hge
        push Not at hge
        have hsum_d : d.sum (fun _ e ↦ e) = ∑ i, d i := Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
        rw [hsum_d] at hd
        have heq : ∑ i, t i = ∑ i, d i :=
          le_antisymm (Finset.sum_le_sum fun i _ ↦ hge i) hd
        have hall : ∀ i ∈ (Finset.univ : Finset ι), t i = d i :=
          (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hge i).mp heq
        apply hdt
        ext i
        simpa [t₀] using (hall i (mem_univ i)).symm
      obtain ⟨i₀, hi₀⟩ := hlt
      have hz : ∑ a ∈ S i₀, a ^ (d i₀) * (∏ b ∈ (S i₀).erase a, (a - b))⁻¹ = 0 := by
        have h := hfactor i₀
        rw [ite_eq_left (le_of_lt hi₀), ite_eq_right (ne_of_lt hi₀)] at h
        exact h
      rw [Finset.prod_eq_zero (mem_univ i₀) hz, mul_zero]
  conv_lhs => rw [P.as_sum]
  conv_rhs =>
    arg 2; ext x
    rw [P.as_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsum_coeff :
      (∑ d ∈ P.support, monomial d (P.coeff d)).coeff t₀ =
        ∑ d ∈ P.support, (monomial d (P.coeff d)).coeff t₀ := by
    induction P.support using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      rw [AddMonoidAlgebra.coeff_add]
      rfl
  rw [hsum_coeff]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  exact hmon d ((MvPolynomial.le_totalDegree hd).trans hdeg) (P.coeff d)

/-- The star graph `K_{1, m}` on `Fin (m + 1)`, with center `0` adjacent to all leaves `1..m`. -/
def starGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

instance (m : ℕ) : DecidableRel (starGraph m).Adj := by
  unfold starGraph; infer_instance

private def starEdge (m : ℕ) (i : Fin m) : (starGraph m).edgeSet :=
  ⟨s(0, i.succ), by simp [starGraph, Fin.succ_ne_zero]⟩

private noncomputable def starEdgeEquiv (m : ℕ) : Fin m ≃ (starGraph m).edgeSet :=
  Equiv.ofBijective (starEdge m) ⟨fun i j h ↦ by
      have h' := congrArg Subtype.val h
      simp only [starEdge, Sym2.eq_iff] at h'
      rcases h' with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact Fin.succ_injective _ h1
      · exact absurd h1.symm (Fin.succ_ne_zero _),
    fun ⟨e, he⟩ ↦ by
      induction e with | _ u v =>
      rcases he with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · dsimp only at hu hv
        obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hv
        exact ⟨i, Subtype.ext (by simp [starEdge, hu, hi])⟩
      · dsimp only at hu hv
        obtain ⟨i, hi⟩ := Fin.eq_succ_of_ne_zero hu
        exact ⟨i, Subtype.ext (by simp [starEdge, hv, hi, Sym2.eq_swap])⟩⟩

private theorem starEdgeEquiv_apply (m : ℕ) (i : Fin m) :
    starEdgeEquiv m i = starEdge m i := rfl

private noncomputable def starPoly (m : ℕ) : MvPolynomial (Fin m) ℤ :=
  (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j)) ^ 2 *
    ∏ i : Fin m, ((∑ k : Fin m, X k) - X i)

private theorem prod_X_sub_roots {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1)) :
    let Ω : Finset ℂ := Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val
    ∏ a ∈ Ω, (Polynomial.X - Polynomial.C a) = Polynomial.X ^ (m + 1) - 1 := by
  intro Ω
  have hinj : Function.Injective (fun k : Fin (m + 1) ↦ ζ ^ k.val) := by
    intro a b h
    exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) h)
  have hcard : #Ω = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hmon1 : (∏ a ∈ Ω, (Polynomial.X - Polynomial.C a)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
  have hmon2 : (Polynomial.X ^ (m + 1) - 1 : Polynomial ℂ).Monic :=
    Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero m)
  have hdeg1 : (∏ a ∈ Ω, (Polynomial.X - Polynomial.C a)).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmon1.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a]
    simp [hcard]
  have hdeg2 : (Polynomial.X ^ (m + 1) - 1 : Polynomial ℂ).degree = ((m + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hmon2.ne_zero, ← Polynomial.C_1,
      Polynomial.natDegree_X_pow_sub_C]
  refine Polynomial.eq_of_degree_le_of_eval_finset_eq Ω ?_ (hdeg1.trans hdeg2.symm)
    (hmon1.leadingCoeff.trans hmon2.leadingCoeff.symm) ?_
  · rw [hdeg1, hcard]
  · intro a ha
    rw [Polynomial.eval_prod, Finset.prod_eq_zero ha (by simp), Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

private theorem prod_erase_root_sub {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1))
    {y : ℂ} (hy : y ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val) (z : ℂ) :
    ∏ a ∈ (Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val).erase y, (z - a) =
      ∑ k ∈ Finset.range (m + 1), z ^ k * y ^ (m - k) := by
  let Ω : Finset ℂ := Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val
  have hy_pow : y ^ (m + 1) = 1 := by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hy
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hpoly :
      (Polynomial.X - Polynomial.C y) * ∏ a ∈ Ω.erase y, (Polynomial.X - Polynomial.C a) =
        (Polynomial.X - Polynomial.C y) *
          ∑ k ∈ Finset.range (m + 1), Polynomial.X ^ k * Polynomial.C (y ^ (m - k)) := by
    have hlhs : (Polynomial.X - Polynomial.C y) *
        ∏ a ∈ Ω.erase y, (Polynomial.X - Polynomial.C a) = Polynomial.X ^ (m + 1) - 1 := by
      rw [Finset.mul_prod_erase Ω (fun a ↦ Polynomial.X - Polynomial.C a) hy, prod_X_sub_roots hζ]
    have hrhs : (Polynomial.X - Polynomial.C y) *
        ∑ k ∈ Finset.range (m + 1), Polynomial.X ^ k * Polynomial.C (y ^ (m - k)) =
          Polynomial.X ^ (m + 1) - 1 := by
      have hCy (k : ℕ) : (Polynomial.C y : Polynomial ℂ) ^ k = Polynomial.C (y ^ k) :=
        (map_pow Polynomial.C y k).symm
      calc (Polynomial.X - Polynomial.C y) *
            ∑ k ∈ Finset.range (m + 1), Polynomial.X ^ k * Polynomial.C (y ^ (m - k))
          = (∑ k ∈ Finset.range (m + 1),
              Polynomial.X ^ k * (Polynomial.C y : Polynomial ℂ) ^ (m + 1 - 1 - k)) *
            (Polynomial.X - Polynomial.C y) := by
            rw [mul_comm]
            congr 1
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk' : k < m + 1 := Finset.mem_range.mp hk
            rw [show m + 1 - 1 - k = m - k by omega, hCy]
        _ = Polynomial.X ^ (m + 1) - (Polynomial.C y : Polynomial ℂ) ^ (m + 1) :=
            geom_sum₂_mul (Polynomial.X : Polynomial ℂ) (Polynomial.C y) (m + 1)
        _ = Polynomial.X ^ (m + 1) - 1 := by
            rw [hCy, hy_pow, map_one]
    exact hlhs.trans hrhs.symm
  have hcancel := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero y) hpoly
  have heval := congrArg (Polynomial.eval z) hcancel
  simpa [Polynomial.eval_prod, Polynomial.eval_finsetSum] using heval

private theorem starPoly_inj_term {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1))
    {x : Fin m → ℂ} (hxΩ : ∀ i, x i ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val)
    (hxinj : Function.Injective x) (hm : 1 ≤ m) :
    let Ω : Finset ℂ := Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val
    ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) ^ 2 *
        ∏ i : Fin m, ((∑ k : Fin m, x k) - x i)) *
      (∏ i : Fin m, ∏ a ∈ Ω.erase (x i), (x i - a))⁻¹ =
      ((-1 : ℂ) ^ (m * (m + 1) / 2) * ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k) /
        (m + 1 : ℂ) := by
  classical
  intro Ω
  have hinj_pow : Function.Injective (fun k : Fin (m + 1) ↦ ζ ^ k.val) := by
    intro a b h
    exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) h)
  have hΩcard : #Ω = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj_pow, Finset.card_univ, Fintype.card_fin]
  have hΩsum : ∑ a ∈ Ω, a = 0 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj_pow h)]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) (m + 1)]
    exact hζ.geom_sum_eq_zero (by omega)
  have hsub : Finset.univ.image x ⊆ Ω := Finset.image_subset_iff.mpr fun i _ ↦ hxΩ i
  have himg_card : #(Finset.univ.image x) = m := by
    rw [Finset.card_image_of_injective _ hxinj, Finset.card_univ, Fintype.card_fin]
  have hsdiff_card : #(Ω \ Finset.univ.image x) = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    omega
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff_card
  have hyΩ : y ∈ Ω := (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).1
  have hy_not_img : y ∉ Finset.univ.image x :=
    (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).2
  have hΩ_erase_y : Ω.erase y = Finset.univ.image x := by
    ext a
    constructor
    · intro ha
      obtain ⟨hay, haΩ⟩ := Finset.mem_erase.mp ha
      by_contra hnot
      have hmem : a ∈ Ω \ Finset.univ.image x := Finset.mem_sdiff.mpr ⟨haΩ, hnot⟩
      rw [hy_eq, Finset.mem_singleton] at hmem
      exact hay hmem
    · intro ha
      exact Finset.mem_erase.mpr ⟨fun h ↦ hy_not_img (h ▸ ha), hsub ha⟩
  have hsum_x : ∑ k : Fin m, x k = -y := by
    have h1 : ∑ a ∈ Ω.erase y, a = ∑ k : Fin m, x k := by
      rw [hΩ_erase_y, Finset.sum_image (fun a _ b _ h ↦ hxinj h)]
    have h2 : y + ∑ a ∈ Ω.erase y, a = ∑ a ∈ Ω, a := Finset.add_sum_erase Ω id hyΩ
    rw [hΩsum, h1] at h2
    linear_combination h2
  have hnum_prod : ∏ i : Fin m, ((∑ k : Fin m, x k) - x i) =
      y ^ m * ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k := by
    rw [hsum_x]
    have h1 : ∏ i : Fin m, (-y - x i) = ∏ a ∈ Ω.erase y, (-y - a) := by
      rw [hΩ_erase_y, Finset.prod_image (fun a _ b _ h ↦ hxinj h)]
    rw [h1, prod_erase_root_sub hζ hyΩ (-y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hk']
    ring
  have hden_split : ∏ i : Fin m, ∏ a ∈ Ω.erase (x i), (x i - a) =
      (∏ i : Fin m, (x i - y)) *
        ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hy_mem : y ∈ Ω.erase (x i) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hy_not_img (h ▸ Finset.mem_image_of_mem x (mem_univ i)), hyΩ⟩
    rw [← Finset.mul_prod_erase _ _ hy_mem]
    congr 1
    have herase : (Ω.erase (x i)).erase y = (Finset.univ.erase i).image x := by
      ext a
      constructor
      · intro ha
        obtain ⟨hay, ha1⟩ := Finset.mem_erase.mp ha
        obtain ⟨hax, haΩ⟩ := Finset.mem_erase.mp ha1
        have ha_img : a ∈ Finset.univ.image x := by
          rw [← hΩ_erase_y]
          exact Finset.mem_erase.mpr ⟨hay, haΩ⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha_img
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ hax (h ▸ rfl), mem_univ j⟩, rfl⟩
      · intro ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hji, -⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ hy_not_img (h ▸ Finset.mem_image_of_mem x (mem_univ j)),
            Finset.mem_erase.mpr ⟨fun h ↦ hji (hxinj h), hxΩ j⟩⟩
    rw [herase, Finset.prod_image (fun a _ b _ h ↦ hxinj h)]
  have hden1 : ∏ i : Fin m, (x i - y) = (-1 : ℂ) ^ m * ((m + 1 : ℂ) * y ^ m) := by
    have h1 : ∏ i : Fin m, (x i - y) = (-1 : ℂ) ^ m * ∏ i : Fin m, (y - x i) := by
      have : ∀ i : Fin m, x i - y = (-1 : ℂ) * (y - x i) := fun i ↦ by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h2 : ∏ i : Fin m, (y - x i) = ∏ a ∈ Ω.erase y, (y - a) := by
      rw [hΩ_erase_y, Finset.prod_image (fun a _ b _ h ↦ hxinj h)]
    rw [h1, h2, prod_erase_root_sub hζ hyΩ y]
    have h3 : ∑ k ∈ Finset.range (m + 1), y ^ k * y ^ (m - k) = (m + 1 : ℂ) * y ^ m := by
      have hterm' : ∀ k ∈ Finset.range (m + 1), y ^ k * y ^ (m - k) = y ^ m := fun k hk ↦ by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [Finset.sum_congr rfl hterm', Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl
    rw [h3]
  have hden2 : ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (x i - x j) =
      (-1 : ℂ) ^ (m * (m - 1) / 2) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) ^ 2 := by
    have hsplit (i : Fin m) :
        ∏ j ∈ Finset.univ.erase i, (x i - x j) =
          (∏ j ∈ Finset.Ioi i, (x i - x j)) * ∏ j ∈ Finset.Iio i, (x i - x j) := by
      rw [← Finset.prod_union]
      · congr 1
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio]
        exact ne_iff_lt_or_gt.trans or_comm
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2
        exact lt_asymm hj1 hj2
    simp_rw [hsplit, Finset.prod_mul_distrib]
    have hcomm : ∏ i : Fin m, ∏ j ∈ Finset.Iio i, (x i - x j) =
        (-1 : ℂ) ^ (m * (m - 1) / 2) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
      have hswap : ∏ i : Fin m, ∏ j ∈ Finset.Iio i, (x i - x j) =
          ∏ j : Fin m, ∏ i ∈ Finset.Ioi j, (x i - x j) := by
        apply Finset.prod_comm'
        simp
      rw [hswap]
      have hneg : ∀ j : Fin m, ∏ i ∈ Finset.Ioi j, (x i - x j) =
          ∏ i ∈ Finset.Ioi j, ((-1 : ℂ) * (x j - x i)) := fun j ↦
        Finset.prod_congr rfl fun i _ ↦ by ring
      simp_rw [hneg]
      rw [Finset.prod_sigma' Finset.univ (fun j : Fin m ↦ Finset.Ioi j)
          (fun j i ↦ (-1 : ℂ) * (x j - x i)), Finset.prod_mul_distrib, Finset.prod_const,
        ← Finset.prod_sigma' Finset.univ (fun j : Fin m ↦ Finset.Ioi j) (fun j i ↦ x j - x i)]
      have hcard_half : #(Finset.univ.sigma fun i : Fin m ↦ Finset.Ioi i) = m * (m - 1) / 2 := by
        have := card_sigma_Ioi_fin m
        omega
      rw [hcard_half]
    rw [hcomm]
    ring
  have hv_ne : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hxinj.ne (Finset.mem_Ioi.mp hj).ne)
  have hy_ne : y ≠ 0 := by
    intro h0
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hyΩ
    have hpow : y ^ (m + 1) = 1 := by
      rw [← hk, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [h0, zero_pow (Nat.succ_ne_zero m)] at hpow
    exact zero_ne_one hpow
  have hsign_exp : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
    have h2 : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
      have := card_sigma_Ioi_fin m
      omega
    have h2' : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
      obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m
      omega
    have hsum : 2 * m + m * (m - 1) = m * (m + 1) := by
      rcases m with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    omega
  have hm1_ne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  rw [hnum_prod, hden_split, hden1, hden2]
  have hpow_sign : ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m * (m - 1) / 2))⁻¹ =
      (-1 : ℂ) ^ (m * (m + 1) / 2) := by
    rw [← pow_add, hsign_exp, ← inv_pow, inv_neg, inv_one]
  have hV2_ne : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) ^ 2 ≠ 0 := pow_ne_zero 2 hv_ne
  have hym_ne : y ^ m ≠ 0 := pow_ne_zero m hy_ne
  have hcalc :
      ((∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) ^ 2 *
          (y ^ m * ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k)) *
        ((-1 : ℂ) ^ m * ((m + 1 : ℂ) * y ^ m) *
          ((-1 : ℂ) ^ (m * (m - 1) / 2) *
            (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) ^ 2))⁻¹ =
      ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m * (m - 1) / 2))⁻¹ *
        (∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k) / (m + 1 : ℂ) := by
    field_simp [hV2_ne, hym_ne, hm1_ne]
  rw [hcalc, hpow_sign]

private theorem starPoly_coeff (m : ℕ) (hm : 1 ≤ m) :
    (starPoly m).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ m) =
      (-1 : ℤ) ^ (m * (m + 1) / 2) * (m.factorial : ℤ) * (if Even m then 1 else 0) := by
  classical
  apply Int.cast_injective (α := ℂ)
  let Pℂ : MvPolynomial (Fin m) ℂ := MvPolynomial.map (Int.castRingHom ℂ) (starPoly m)
  have hmap_coeff :
      ((starPoly m).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ m) : ℂ) =
        Pℂ.coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ m) := by
    rw [MvPolynomial.coeff_map]; rfl
  rw [hmap_coeff]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ))
  have hζ : IsPrimitiveRoot ζ (m + 1) := Complex.isPrimitiveRoot_exp (m + 1) (Nat.succ_ne_zero m)
  have hinj_pow : Function.Injective (fun k : Fin (m + 1) ↦ ζ ^ k.val) := by
    intro a b h
    exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) h)
  let Ω : Finset ℂ := Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val
  have hΩcard : #Ω = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj_pow, Finset.card_univ, Fintype.card_fin]
  have hdegP : Pℂ.totalDegree ≤ ∑ _i : Fin m, m := by
    let Vp : MvPolynomial (Fin m) ℂ := ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j)
    let Sp : MvPolynomial (Fin m) ℂ := ∏ i : Fin m, ((∑ k : Fin m, X k) - X i)
    have hVdeg : Vp.totalDegree ≤ #(Finset.univ.sigma fun i : Fin m ↦ Finset.Ioi i) := by
      have hVp : Vp = ∏ p ∈ Finset.univ.sigma (fun i : Fin m ↦ Finset.Ioi i),
          (X p.1 - X p.2 : MvPolynomial (Fin m) ℂ) := by
        simp [Vp, Finset.prod_sigma']
      rw [hVp]
      refine totalDegree_prod_le_card _ _ fun p _ ↦ ?_
      exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X]))
    have hSdeg : Sp.totalDegree ≤ m := by
      have hle := totalDegree_prod_le_card (Finset.univ : Finset (Fin m))
        (fun i ↦ ((∑ k : Fin m, X k) - X i : MvPolynomial (Fin m) ℂ)) fun i _ ↦ by
          refine (MvPolynomial.totalDegree_sub _ _).trans
            (max_le ?_ (by simp [MvPolynomial.totalDegree_X]))
          exact totalDegree_sum_le_one Finset.univ (fun k : Fin m ↦ (X k : MvPolynomial (Fin m) ℂ))
            fun k _ ↦ by simp [MvPolynomial.totalDegree_X]
      simpa [Sp] using hle
    have hIcard := card_sigma_Ioi_fin m
    have hPeq : Pℂ = Vp ^ 2 * Sp := by
      simp [Pℂ, starPoly, Vp, Sp, map_mul, map_pow, map_prod, map_sub, map_sum, map_X]
    rw [hPeq, sq]
    calc (Vp * Vp * Sp).totalDegree
        ≤ (Vp * Vp).totalDegree + Sp.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ Vp.totalDegree + Vp.totalDegree + m :=
          Nat.add_le_add (MvPolynomial.totalDegree_mul _ _) hSdeg
      _ ≤ 2 * #(Finset.univ.sigma fun i : Fin m ↦ Finset.Ioi i) + m := by omega
      _ = m * (m - 1) + m := by rw [hIcard]
      _ = ∑ _i : Fin m, m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rcases m with _ | k
          · simp
          · simp only [Nat.add_sub_cancel]; ring
  rw [mvPolynomial_coeff_eq_sum_eval Pℂ (fun _ ↦ m) (fun _ ↦ Ω) (fun _ ↦ hΩcard) hdegP]
  let G := Fintype.piFinset fun _ : Fin m ↦ Ω
  let Ginj := G.filter Function.Injective
  have hP_eval (x : Fin m → ℂ) :
      MvPolynomial.eval x Pℂ =
        (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (x i - x j)) ^ 2 *
          ∏ i : Fin m, ((∑ k : Fin m, x k) - x i) := by
    simp [Pℂ, starPoly, map_mul, map_pow, map_prod, map_sub, map_sum, MvPolynomial.eval_X]
  have hzero_noninj : ∀ x ∈ G, x ∉ Ginj →
      MvPolynomial.eval x Pℂ * (∏ i : Fin m, ∏ a ∈ Ω.erase (x i), (x i - a))⁻¹ = 0 := by
    intro x hx hni
    have hnotinj : ¬Function.Injective x := fun hi ↦ hni (Finset.mem_filter.mpr ⟨hx, hi⟩)
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    have hv0 : ∏ a : Fin m, ∏ b ∈ Finset.Ioi a, (x a - x b) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Finset.prod_eq_zero (mem_univ i)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [hij, sub_self]))
      · exact Finset.prod_eq_zero (mem_univ j)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [hij, sub_self]))
    rw [hP_eval, hv0]
    simp
  change ∑ x ∈ G, MvPolynomial.eval x Pℂ * (∏ i : Fin m, ∏ a ∈ Ω.erase (x i), (x i - a))⁻¹ = _
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_noninj]
  have hterm : ∀ x ∈ Ginj,
      MvPolynomial.eval x Pℂ * (∏ i : Fin m, ∏ a ∈ Ω.erase (x i), (x i - a))⁻¹ =
        ((-1 : ℂ) ^ (m * (m + 1) / 2) * ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k) /
          (m + 1 : ℂ) := by
    intro x hx
    obtain ⟨hxG, hxinj⟩ := Finset.mem_filter.mp hx
    rw [hP_eval]
    exact starPoly_inj_term hζ (Fintype.mem_piFinset.mp hxG) hxinj hm
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hGinj_card : #Ginj = (m + 1).factorial := by
    have hbij : #Ginj = Fintype.card (Fin m ↪ Ω) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf ↦ ⟨fun i ↦ ⟨f i, (Fintype.mem_piFinset.mp
          (Finset.mem_filter.mp hf).1) i⟩, fun i j h ↦
          (Finset.mem_filter.mp hf).2 (congrArg Subtype.val h)⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun f _ g _ h ↦ funext fun i ↦ congrArg (fun e : Fin m ↪ Ω ↦ (e i).val) h)
        (fun e _ ↦ ⟨fun i ↦ (e i).val,
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ (e i).property,
            fun i j h ↦ e.injective (Subtype.ext h)⟩, by ext i; rfl⟩)
    rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, hΩcard, Fintype.card_fin]
    have hdesc : (m + 1).descFactorial m = (m + 1).factorial := by
      have h := Nat.descFactorial_succ (m + 1) m
      rw [Nat.descFactorial_self, Nat.add_sub_cancel_left, one_mul] at h
      exact h.symm
    exact hdesc
  rw [hGinj_card]
  have halt : ∑ k ∈ Finset.range (m + 1), (-1 : ℂ) ^ k = if Even m then 1 else 0 := by
    clear hm hmap_coeff hζ hinj_pow hΩcard hdegP hP_eval hzero_noninj hterm hGinj_card
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · have hsucc : ¬Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [ite_eq_left hk, ite_eq_right hsucc, pow_succ, hk.neg_one_pow]
        ring
      · have hsucc : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        rw [ite_eq_right hk, ite_eq_left hsucc, pow_succ]
        have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        rw [hodd.neg_one_pow]
        ring
  rw [halt, Nat.factorial_succ]
  have hm1_ne : (m + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  push_cast
  by_cases he : Even m <;> simp only [he, ite_true, ite_false]
  · field_simp [hm1_ne]
  · simp

/-- The exact magnitude of `treeCoeff (starGraph m)` for `m ≥ 1`: it equals `m!` when `m` is even
and `0` when `m` is odd. -/
theorem natAbs_treeCoeff_starGraph (m : ℕ) (hm : 1 ≤ m) :
    (treeCoeff (starGraph m)).natAbs = if Even m then m.factorial else 0 := by
  classical
  let eEdge : Fin m ≃ (starGraph m).edgeSet := starEdgeEquiv m
  have hcardE : Fintype.card (starGraph m).edgeSet = m := by
    rw [Fintype.card_congr eEdge.symm, Fintype.card_fin]
  have hvs0 : vertexSumPoly (starGraph m) 0 = ∑ i : Fin m, X (eEdge i) := by
    unfold vertexSumPoly
    rw [← Equiv.sum_comp eEdge]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmem : (0 : Fin (m + 1)) ∈ (eEdge i).val := by
      simp [eEdge, starEdgeEquiv_apply, starEdge]
    simp [hmem]
  have hvs_succ (i : Fin m) : vertexSumPoly (starGraph m) i.succ = X (eEdge i) := by
    unfold vertexSumPoly
    rw [← Equiv.sum_comp eEdge, Finset.sum_eq_single i]
    · have hmem : i.succ ∈ (eEdge i).val := by
        simp [eEdge, starEdgeEquiv_apply, starEdge]
      simp [hmem]
    · intro j _ hji
      have hnot : i.succ ∉ (eEdge j).val := by
        simp only [eEdge, starEdgeEquiv_apply, starEdge, Sym2.mem_iff, not_or]
        exact ⟨Fin.succ_ne_zero i, fun h ↦ hji (Fin.succ_injective _ h).symm⟩
      simp [hnot]
    · intro h; exact absurd (mem_univ i) h
  let eE := (Fintype.equivFin (starGraph m).edgeSet).symm
  let eV := (Fintype.equivFin (Fin (m + 1))).symm
  let cE : Fin (Fintype.card (starGraph m).edgeSet) ≃ Fin m := eE.trans eEdge.symm
  let cV : Fin (Fintype.card (Fin (m + 1))) ≃ Fin (m + 1) := eV
  let σE : Equiv.Perm (Fin (Fintype.card (starGraph m).edgeSet)) :=
    cE.trans (finCongr hcardE.symm)
  let σV : Equiv.Perm (Fin (Fintype.card (Fin (m + 1)))) :=
    cV.trans (finCongr (Fintype.card_fin (m + 1)).symm)
  have hprodE :
      ∏ i : Fin (Fintype.card (starGraph m).edgeSet), ∏ j ∈ Finset.Ioi i,
          (X (eE i) - X (eE j) : MvPolynomial (starGraph m).edgeSet ℤ) =
        (σE.sign : ℤ) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          (X (eEdge i) - X (eEdge j) : MvPolynomial (starGraph m).edgeSet ℤ) := by
    have h1 : ∀ i j, (X (eE i) - X (eE j) : MvPolynomial (starGraph m).edgeSet ℤ) =
        X (eEdge (finCongr hcardE (σE i))) - X (eEdge (finCongr hcardE (σE j))) := fun i j ↦ by
      simp [σE, cE]
    simp_rw [h1]
    rw [σE.prod_Ioi_comp_eq_sign_mul_prod
      (f := fun i j ↦ X (eEdge (finCongr hcardE i)) - X (eEdge (finCongr hcardE j)))
      (fun _ _ ↦ by ring)]
    congr 1
    refine Fintype.prod_equiv (finCongr hcardE) _ _ fun i ↦ ?_
    refine Finset.prod_bij (fun j _ ↦ finCongr hcardE j)
      (fun j hj ↦ Finset.mem_Ioi.mpr (by
        change (finCongr hcardE i).val < (finCongr hcardE j).val
        simpa using Finset.mem_Ioi.mp hj))
      (fun _ _ _ _ h ↦ (finCongr hcardE).injective h)
      (fun k hk ↦ ⟨(finCongr hcardE).symm k, Finset.mem_Ioi.mpr (by
        change i.val < ((finCongr hcardE).symm k).val
        have hlt : (finCongr hcardE i).val < k.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hk)
        simpa using hlt), by simp⟩)
      (fun _ _ ↦ rfl)
  have hprodV :
      ∏ i : Fin (Fintype.card (Fin (m + 1))), ∏ j ∈ Finset.Ioi i,
          (vertexSumPoly (starGraph m) (eV i) - vertexSumPoly (starGraph m) (eV j)) =
        (σV.sign : ℤ) * ((∏ i : Fin m, ((∑ k : Fin m, X (eEdge k)) - X (eEdge i))) *
          ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X (eEdge i) - X (eEdge j))) := by
    have h1 : ∀ i j, vertexSumPoly (starGraph m) (eV i) - vertexSumPoly (starGraph m) (eV j) =
        vertexSumPoly (starGraph m) (finCongr (Fintype.card_fin (m + 1)) (σV i)) -
          vertexSumPoly (starGraph m) (finCongr (Fintype.card_fin (m + 1)) (σV j)) := fun i j ↦ by
      simp [σV, cV]
    simp_rw [h1]
    rw [σV.prod_Ioi_comp_eq_sign_mul_prod
      (f := fun i j ↦ vertexSumPoly (starGraph m) (finCongr (Fintype.card_fin (m + 1)) i) -
        vertexSumPoly (starGraph m) (finCongr (Fintype.card_fin (m + 1)) j))
      (fun _ _ ↦ by ring)]
    congr 1
    have hrew :
        ∏ i : Fin (Fintype.card (Fin (m + 1))), ∏ j ∈ Finset.Ioi i,
            (vertexSumPoly (starGraph m) (finCongr (Fintype.card_fin (m + 1)) i) -
              vertexSumPoly (starGraph m) (finCongr (Fintype.card_fin (m + 1)) j)) =
          ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
            (vertexSumPoly (starGraph m) i - vertexSumPoly (starGraph m) j) := by
      refine Fintype.prod_equiv (finCongr (Fintype.card_fin (m + 1))) _ _ fun i ↦ ?_
      refine Finset.prod_bij (fun j _ ↦ finCongr (Fintype.card_fin (m + 1)) j)
        (fun j hj ↦ Finset.mem_Ioi.mpr (by
          change (finCongr (Fintype.card_fin (m + 1)) i).val <
            (finCongr (Fintype.card_fin (m + 1)) j).val
          simpa using Finset.mem_Ioi.mp hj))
        (fun _ _ _ _ h ↦ (finCongr _).injective h)
        (fun k hk ↦ ⟨(finCongr _).symm k, Finset.mem_Ioi.mpr (by
          change i.val < ((finCongr (Fintype.card_fin (m + 1))).symm k).val
          have hlt : (finCongr (Fintype.card_fin (m + 1)) i).val < k.val :=
            Fin.lt_def.mp (Finset.mem_Ioi.mp hk)
          simpa using hlt), by simp⟩)
        (fun _ _ ↦ rfl)
    rw [hrew, Fin.prod_univ_succ]
    congr 1
    · rw [Fin.Ioi_zero_eq_map, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [hvs0, hvs_succ]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Fin.Ioi_succ, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [hvs_succ]
  have htree : treePoly (starGraph m) =
      ((σE.sign : ℤ) * (σV.sign : ℤ)) • MvPolynomial.rename eEdge (starPoly m) := by
    unfold treePoly
    dsimp only
    change (∏ i : Fin (Fintype.card (starGraph m).edgeSet), ∏ j ∈ Finset.Ioi i,
        (X (eE i) - X (eE j) : MvPolynomial (starGraph m).edgeSet ℤ)) *
      (∏ i : Fin (Fintype.card (Fin (m + 1))), ∏ j ∈ Finset.Ioi i,
        (vertexSumPoly (starGraph m) (eV i) - vertexSumPoly (starGraph m) (eV j))) = _
    rw [hprodE, hprodV]
    simp only [starPoly, map_mul, map_pow, map_prod, map_sub, map_sum, rename_X, zsmul_eq_mul,
      Int.cast_mul]
    ring
  let tE : (starGraph m).edgeSet →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun _ ↦ Fintype.card (starGraph m).edgeSet
  let tM : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ m
  have ht_map : Finsupp.mapDomain eEdge tM = tE := by
    ext e
    rw [Finsupp.mapDomain_equiv_apply]
    simp [tM, tE, hcardE]
  have hcoeff : treeCoeff (starGraph m) =
      ((σE.sign : ℤ) * (σV.sign : ℤ)) * (starPoly m).coeff tM := by
    unfold treeCoeff
    change (treePoly (starGraph m)).coeff tE = _
    rw [htree]
    have hsmul :
        ((((σE.sign : ℤ) * (σV.sign : ℤ)) • MvPolynomial.rename eEdge (starPoly m))).coeff tE =
          ((σE.sign : ℤ) * (σV.sign : ℤ)) * (MvPolynomial.rename eEdge (starPoly m)).coeff tE := by
      rw [AddMonoidAlgebra.coeff_smul]
      rfl
    rw [hsmul, ← ht_map, MvPolynomial.coeff_rename_mapDomain eEdge eEdge.injective (starPoly m) tM]
  rw [hcoeff, starPoly_coeff m hm]
  have h1 : (σE.sign : ℤ).natAbs = 1 := by
    rcases Int.units_eq_one_or σE.sign with h | h <;> simp [h]
  have h2 : (σV.sign : ℤ).natAbs = 1 := by
    rcases Int.units_eq_one_or σV.sign with h | h <;> simp [h]
  have h3 : ((-1 : ℤ) ^ (m * (m + 1) / 2)).natAbs = 1 := by
    rw [Int.natAbs_pow]; simp
  simp only [Int.natAbs_mul, h1, h2, h3, one_mul, Int.natAbs_natCast]
  by_cases he : Even m <;> simp [he]

/-- **Theorem 3 (One extra label for graphs with a universal vertex)**: Let `G` be a graph on an
odd number `n ≥ 3` of vertices with a vertex `r` adjacent to all other vertices. If every edge has
a list of at least `|E(G)| + 1` real numbers, then for any real vertex offsets `b` one can choose
distinct labels from the lists so that all offset vertex sums are pairwise distinct. -/
theorem exists_list_antimagic_universal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hodd : Odd (Fintype.card V)) (hV : 3 ≤ Fintype.card V)
    (r : V) (hr : ∀ v ≠ r, G.Adj r v) (L : Sym2 V → Finset ℝ)
    (hL : ∀ e ∈ G.edgeSet, #G.edgeFinset + 1 ≤ #(L e)) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ Set.InjOn x G.edgeSet ∧
      Function.Injective fun v ↦ b v + ∑ e ∈ G.incidenceFinset v, x e := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hm_even : Even m := by
    rw [hm, Nat.odd_iff] at hodd
    exact Nat.even_iff.mpr (by omega)
  have hm1 : 1 ≤ m := by omega
  let e₀ : V ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  let e : V ≃ Fin (m + 1) := e₀.trans (Equiv.swap (e₀ r) 0)
  have her : e r = 0 := by simp [e]
  let G' : SimpleGraph (Fin (m + 1)) := G.comap e.symm
  have hTG : starGraph m ≤ G' := by
    intro u v huv
    change G.Adj (e.symm u) (e.symm v)
    rcases huv with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
    · have h0 : e.symm 0 = r := e.symm_apply_eq.mpr her.symm
      rw [h0]
      exact hr _ fun h ↦ hv (by simpa [h, her] using (e.apply_symm_apply v).symm)
    · have h0 : e.symm 0 = r := e.symm_apply_eq.mpr her.symm
      rw [h0]
      exact (hr _ fun h ↦ hu (by simpa [h, her] using (e.apply_symm_apply u).symm)).symm
  have hstar_card : Fintype.card (Fin (m + 1)) = Fintype.card (starGraph m).edgeSet + 1 := by
    rw [Fintype.card_fin, Fintype.card_congr (starEdgeEquiv m).symm, Fintype.card_fin]
  have hc_ne : treeCoeff (starGraph m) ≠ 0 := by
    intro h0
    have h := natAbs_treeCoeff_starGraph m hm1
    rw [h0, Int.natAbs_zero, ite_eq_left hm_even] at h
    exact (Nat.factorial_ne_zero m) h.symm
  have hcardG' : #G'.edgeFinset = #G.edgeFinset := by
    refine Finset.card_bij (fun s _ ↦ Sym2.map e.symm s) ?_ ?_ ?_
    · intro s hs
      induction s with | _ u v =>
      simpa [G', mem_edgeFinset, mem_edgeSet] using hs
    · intro s₁ _ s₂ _ h
      have := congrArg (Sym2.map e) h
      simpa [Sym2.map_map] using this
    · intro s hs
      refine ⟨Sym2.map e s, ?_, by simp [Sym2.map_map]⟩
      induction s with | _ u v =>
      simpa [G', mem_edgeFinset, mem_edgeSet] using hs
  let L' : Sym2 (Fin (m + 1)) → Finset ℝ := fun s ↦ L (Sym2.map e.symm s)
  obtain ⟨x', hx'L, hx'inj, hx'sum⟩ :=
    exists_list_antimagic_of_treeCoeff G' (starGraph m) hTG hstar_card hc_ne L'
      (fun s hs ↦ by
        rw [hcardG']
        refine hL (Sym2.map e.symm s) ?_
        induction s with | _ u v =>
        simpa [G', mem_edgeSet] using hs)
      (fun i ↦ b (e.symm i))
  let x : Sym2 V → ℝ := fun s ↦ x' (Sym2.map e s)
  refine ⟨x, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : Sym2.map e s ∈ G'.edgeSet := by
      induction s with | _ u v =>
      simpa [G', mem_edgeSet] using hs
    simpa [x, L', Sym2.map_map] using hx'L (Sym2.map e s) hs'
  · intro s₁ hs₁ s₂ hs₂ h
    have hs₁' : Sym2.map e s₁ ∈ G'.edgeSet := by
      induction s₁ with | _ u v =>
      simpa [G', mem_edgeSet] using hs₁
    have hs₂' : Sym2.map e s₂ ∈ G'.edgeSet := by
      induction s₂ with | _ u v =>
      simpa [G', mem_edgeSet] using hs₂
    have heq := hx'inj hs₁' hs₂' h
    have := congrArg (Sym2.map e.symm) heq
    simpa [Sym2.map_map] using this
  · intro u v huv
    have hinc (w : V) :
        ∑ s ∈ G.incidenceFinset w, x s = ∑ s ∈ G'.incidenceFinset (e w), x' s := by
      refine Finset.sum_bij (fun s _ ↦ Sym2.map e s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro s hs
        rw [incidenceFinset_eq_filter, mem_filter, mem_edgeFinset] at hs ⊢
        refine ⟨?_, by simp [Sym2.mem_map, hs.2]⟩
        induction s with | _ a b =>
        simpa [G', mem_edgeSet] using hs.1
      · intro s₁ _ s₂ _ h
        have := congrArg (Sym2.map e.symm) h
        simpa [Sym2.map_map] using this
      · intro s hs
        rw [incidenceFinset_eq_filter, mem_filter, mem_edgeFinset] at hs
        refine ⟨Sym2.map e.symm s, ?_, by simp [Sym2.map_map]⟩
        rw [incidenceFinset_eq_filter, mem_filter, mem_edgeFinset]
        refine ⟨?_, ?_⟩
        · induction s with | _ a b =>
          simpa [G', mem_edgeSet] using hs.1
        · exact Sym2.mem_map.mpr ⟨e w, hs.2, e.symm_apply_apply w⟩
    have hsum' :
        b (e.symm (e u)) + ∑ s ∈ G'.incidenceFinset (e u), x' s =
          b (e.symm (e v)) + ∑ s ∈ G'.incidenceFinset (e v), x' s := by
      simpa [hinc] using huv
    exact e.injective (hx'sum hsum')

/-- Every graph on an odd number `n ≥ 3` of vertices with a universal vertex admits an injective
edge labeling from `{1, ..., m + 1}` whose vertex sums are all distinct. -/
theorem exists_vertexSum_injective_universal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hodd : Odd (Fintype.card V)) (hV : 3 ≤ Fintype.card V)
    (r : V) (hr : ∀ v ≠ r, G.Adj r v) :
    ∃ ℓ : Sym2 V → ℕ, Set.MapsTo ℓ G.edgeSet (Set.Icc 1 (#G.edgeFinset + 1)) ∧
      Set.InjOn ℓ G.edgeSet ∧ Function.Injective (vertexSum G ℓ) := by
  classical
  obtain ⟨x, hx, hi, hs⟩ := exists_list_antimagic_universal G hodd hV r hr
    (fun _ ↦ (Icc 1 (#G.edgeFinset + 1)).map Nat.castEmbedding) (by simp) 0
  have hn (e) (he : e ∈ G.edgeSet) : ∃ a ∈ Icc 1 (#G.edgeFinset + 1), (a : ℝ) = x e := by
    simpa only [mem_map, Nat.castEmbedding_apply] using hx e he
  choose! ℓ hℓ hcast using hn
  refine ⟨ℓ, fun e he ↦ mem_Icc.1 (hℓ e he), fun e he f hf h ↦ hi he hf ?_, fun u v h ↦ hs ?_⟩
  · rw [← hcast e he, ← hcast f hf, h]
  · have cast (v : V) : ∑ e ∈ G.incidenceFinset v, x e = vertexSum G ℓ v := by
      rw [vertexSum, Nat.cast_sum]
      exact sum_congr rfl fun e he ↦
        (hcast e (G.incidenceSet_subset v (mem_incidenceFinset.1 he))).symm
    simp only [Pi.zero_apply, zero_add, cast, h]

end TreeCoeff

end LittleGrasshopper
