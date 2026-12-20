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
- **Lemma 2, Theorem 3, Lemma 4, and Theorem 4** (`exists_list_antimagic_of_treeCoeff`,
  `mvPolynomial_coeff_eq_sum_eval`, `natAbs_treeCoeff_starGraph`, `exists_list_antimagic_universal`,
  `exists_vertexSum_injective_universal`, `treeCoeff_eq_zero_of_edge_reversing_aut`,
  `natAbs_treeCoeff_subdividedStarGraph`, `treeCoeff_subdividedStarGraph_ne_zero`,
  `exists_list_antimagic_of_deg_ge_sub_two`, `exists_vertexSum_injective_of_deg_ge_sub_two`): a
  spanning tree `T` with `treeCoeff T ≠ 0` gives lists of size `m + 1`; evaluating `treeCoeff` on
  stars `K_{1, m}` via Alon's multivariate coefficient formula on `(m + 1)`-st roots of unity gives
  `|treeCoeff (starGraph m)| = m!` for even `m` and `0` for odd `m`, yielding `m + 1` labels for
  all odd-order graphs with a universal vertex; any tree with an edge-reversing automorphism has
  `treeCoeff T = 0`; and evaluating `treeCoeff` on subdivided stars `S(1, m - 2)` yields the exact
  closed form `|treeCoeff (subdividedStarGraph m)| = (m - 2)! * |subdividedStarFactor (m + 1)|`,
  which is nonzero for every `m ≥ 4` (both even and odd), proving `m + 1` labels suffice for all
  connected graphs on `n ≥ 5` vertices with a vertex of degree at least `n - 2` other than
  even-order stars `K_{1, n - 1}`.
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

/-! ### Subdivided Stars and High Maximum Degree -/

section SubdividedStar

/-- The subdivided star `S(1, m - 2)` on `Fin (m + 1)` (for `m ≥ 2`): vertex `0` is adjacent to
`1` and `2`, and vertex `1` is adjacent to `0` and every vertex `j` with `3 ≤ j.val`. -/
def subdividedStarGraph (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v :=
    (u.val = 0 ∧ (v.val = 1 ∨ v.val = 2)) ∨
    (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2)) ∨
    (u.val = 1 ∧ 3 ≤ v.val) ∨
    (v.val = 1 ∧ 3 ≤ u.val)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> omega⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h | h | h <;> omega⟩

instance (m : ℕ) : DecidableRel (subdividedStarGraph m).Adj := by
  unfold subdividedStarGraph; infer_instance

private def subdividedStarEdge (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    (subdividedStarGraph m).edgeSet :=
  if h0 : i.val = 0 then
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [subdividedStarGraph]⟩
  else if h1 : i.val = 1 then
    ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [subdividedStarGraph]⟩
  else
    ⟨s(⟨1, by omega⟩, i.succ),
      Or.inr (Or.inr (Or.inl ⟨rfl, by simp [Fin.val_succ]; omega⟩))⟩

private noncomputable def subdividedStarEdgeEquiv (m : ℕ) (hm : 2 ≤ m) :
    Fin m ≃ (subdividedStarGraph m).edgeSet :=
  Equiv.ofBijective (subdividedStarEdge m hm) ⟨fun i j h ↦ by
      have h' := congrArg Subtype.val h
      unfold subdividedStarEdge at h'
      split_ifs at h' with hi0 hj0 hj1 hi1 hj0' hj1' hj0'' hj1'' <;>
        simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_succ] at h' <;>
        exact Fin.ext (by omega),
    fun ⟨e, he⟩ ↦ by
      induction e with | _ u v =>
      have hu_lt : u.val < m + 1 := u.isLt
      have hv_lt : v.val < m + 1 := v.isLt
      rcases he with ⟨hu, hv | hv⟩ | ⟨hv, hu | hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
      · dsimp only at hu hv
        refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
        simp [subdividedStarEdge, Fin.ext_iff, hu, hv]
      · dsimp only at hu hv
        refine ⟨⟨1, by omega⟩, Subtype.ext ?_⟩
        simp [subdividedStarEdge, Fin.ext_iff, hu, hv]
      · dsimp only at hu hv
        refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
        simp [subdividedStarEdge, Fin.ext_iff, hu, hv]
      · dsimp only at hu hv
        refine ⟨⟨1, by omega⟩, Subtype.ext ?_⟩
        simp [subdividedStarEdge, Fin.ext_iff, hu, hv]
      · dsimp only at hu hv
        refine ⟨⟨v.val - 1, by omega⟩, Subtype.ext ?_⟩
        have h0 : v.val - 1 ≠ 0 := by omega
        have h1 : v.val - 1 ≠ 1 := by omega
        simp [subdividedStarEdge, h0, h1, Fin.ext_iff, hu]
        omega
      · dsimp only at hu hv
        refine ⟨⟨u.val - 1, by omega⟩, Subtype.ext ?_⟩
        have h0 : u.val - 1 ≠ 0 := by omega
        have h1 : u.val - 1 ≠ 1 := by omega
        simp [subdividedStarEdge, h0, h1, Fin.ext_iff, hv]
        omega⟩

private theorem subdividedStarEdgeEquiv_apply (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    subdividedStarEdgeEquiv m hm i = subdividedStarEdge m hm i := rfl

private noncomputable def subdividedStarPoly (m : ℕ) (hm : 2 ≤ m) : MvPolynomial (Fin m) ℤ :=
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let s0 : MvPolynomial (Fin m) ℤ := X i0 + X i1
  let s1 : MvPolynomial (Fin m) ℤ := (∑ k : Fin m, X k) - X i1
  (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j)) *
    ((s0 - s1) *
      (∏ j ∈ Finset.Ioi i0, (s0 - X j)) *
      (∏ j ∈ Finset.Ioi i0, (s1 - X j)) *
      (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (X i - X j)))

/-- Geometric sum `Q_n(t) = ∑_{k = 0}^{n - 1} t^k`. -/
private def geomSum (n : ℕ) (t : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, t ^ k

private theorem mul_geomSum (n : ℕ) (t : ℂ) : (t - 1) * geomSum n t = t ^ n - 1 := by
  rw [geomSum, mul_comm]
  exact geom_sum_mul t n

private theorem geomSum_neg_one (n : ℕ) :
    geomSum n (-1 : ℂ) = (1 - (-1 : ℂ) ^ n) / 2 := by
  have h := mul_geomSum n (-1 : ℂ)
  have h2 : (-1 : ℂ) - 1 ≠ 0 := by norm_num
  linear_combination -h / 2

private theorem geomSum_neg_two (n : ℕ) :
    geomSum n (-2 : ℂ) = (1 - (-2 : ℂ) ^ n) / 3 := by
  have h := mul_geomSum n (-2 : ℂ)
  linear_combination -h / 3

/-- Orthogonality of `n`-th roots of unity: `∑_{z ∈ Ω} z^k` equals `n` if `n ∣ k` and `0`
otherwise. -/
private theorem sum_roots_pow {n : ℕ} (_hn : 1 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (k : ℕ) :
    ∑ z ∈ (Finset.univ.image fun j : Fin n ↦ ζ ^ j.val), z ^ k =
      if n ∣ k then (n : ℂ) else 0 := by
  have hinj : Function.Injective (fun j : Fin n ↦ ζ ^ j.val) := by
    intro a b h
    exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) h)
  rw [Finset.sum_image (fun a _ b _ h ↦ hinj h), Fin.sum_univ_eq_sum_range (fun j ↦ (ζ ^ j) ^ k) n]
  have hpow : ∀ j, (ζ ^ j) ^ k = (ζ ^ k) ^ j := fun j ↦ by rw [← pow_mul, mul_comm, pow_mul]
  simp_rw [hpow]
  by_cases hdvd : n ∣ k
  · rw [ite_eq_left hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have hzk : ζ ^ (n * q) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    simp [hzk]
  · rw [ite_eq_right hdvd]
    have hne1 : ζ ^ k ≠ 1 := fun h ↦ hdvd (hζ.dvd_of_pow_eq_one k h)
    have hmul : (∑ j ∈ Finset.range n, (ζ ^ k) ^ j) * (ζ ^ k - 1) = 0 := by
      rw [geom_sum_mul, ← pow_mul, mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)

/-- For every `x ∈ ℂ`, `∑_{z ∈ Ω} z (z - 1) Q_n(z + x) = n (n - 1) x`. -/
private theorem sum_roots_A {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1)) (x : ℂ) :
    let Ω : Finset ℂ := Finset.univ.image fun j : Fin (m + 1) ↦ ζ ^ j.val
    ∑ z ∈ Ω, z * (z - 1) * geomSum (m + 1) (z + x) = ((m + 1 : ℕ) : ℂ) * (m : ℂ) * x := by
  intro Ω
  have hexp (z : ℂ) :
      z * (z - 1) * geomSum (m + 1) (z + x) =
        ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * x ^ (k - j)) * (z ^ (j + 2) - z ^ (j + 1)) := by
    rw [geomSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hinner (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
      ∑ z ∈ Ω, ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * x ^ (k - j)) * (z ^ (j + 2) - z ^ (j + 1)) =
        if k = m - 1 then ((m + 1 : ℕ) : ℂ)
        else if k = m then ((m + 1 : ℕ) : ℂ) * ((m : ℂ) * x - 1)
        else 0 := by
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.sum_comm]
    have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
        ∑ z ∈ Ω, ((k.choose j : ℂ) * x ^ (k - j)) * (z ^ (j + 2) - z ^ (j + 1)) =
          ((k.choose j : ℂ) * x ^ (k - j)) *
            ((if m + 1 ∣ j + 2 then ((m + 1 : ℕ) : ℂ) else 0) -
              (if m + 1 ∣ j + 1 then ((m + 1 : ℕ) : ℂ) else 0)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_roots_pow (Nat.succ_pos m) hζ (j + 2),
        sum_roots_pow (Nat.succ_pos m) hζ (j + 1)]
    rw [Finset.sum_congr rfl hterm]
    have hdvd2 (j : ℕ) (hj : j ≤ m) : m + 1 ∣ j + 2 ↔ j = m - 1 := by
      constructor
      · rintro ⟨q, hq⟩
        have hq' : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
        rcases hq' with rfl | rfl | hq2
        · omega
        · omega
        · nlinarith
      · rintro rfl; exact ⟨1, by omega⟩
    have hdvd1 (j : ℕ) (hj : j ≤ m) : m + 1 ∣ j + 1 ↔ j = m := by
      constructor
      · rintro ⟨q, hq⟩
        have hq' : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
        rcases hq' with rfl | rfl | hq2
        · omega
        · omega
        · nlinarith
      · rintro rfl; exact ⟨1, by omega⟩
    by_cases hkm1 : k = m - 1
    · subst k
      rw [ite_eq_left rfl, Finset.sum_eq_single (m - 1)]
      · have h2 : m + 1 ∣ (m - 1) + 2 := (hdvd2 (m - 1) (by omega)).mpr rfl
        have h1 : ¬(m + 1 ∣ (m - 1) + 1) := by rw [hdvd1 (m - 1) (by omega)]; omega
        simp [h2, h1]
      · intro j hj hne
        have hj' : j ≤ m - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h2 : ¬(m + 1 ∣ j + 2) := by rw [hdvd2 j (by omega)]; omega
        have h1 : ¬(m + 1 ∣ j + 1) := by rw [hdvd1 j (by omega)]; omega
        simp [h2, h1]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
    · by_cases hkm : k = m
      · subst k
        rw [ite_eq_right hkm1, ite_eq_left rfl]
        have hm1_lt : m - 1 < m := by omega
        rw [Finset.sum_range_succ, Finset.sum_eq_single (m - 1)]
        · have h2a : m + 1 ∣ (m - 1) + 2 := (hdvd2 (m - 1) (by omega)).mpr rfl
          have h1a : ¬(m + 1 ∣ (m - 1) + 1) := by rw [hdvd1 (m - 1) (by omega)]; omega
          have h2b : ¬(m + 1 ∣ m + 2) := by rw [hdvd2 m le_rfl]; omega
          have h1b : m + 1 ∣ m + 1 := dvd_refl _
          have hch : m.choose (m - 1) = m := by
            rw [← Nat.choose_symm (by omega : m - 1 ≤ m),
              show m - (m - 1) = 1 by omega, Nat.choose_one_right]
          have hsub : m - (m - 1) = 1 := by omega
          simp only [h2a, h1a, h2b, h1b, ite_true, ite_false, hch, hsub, pow_one,
            Nat.choose_self, Nat.sub_self, pow_zero]
          ring
        · intro j hj hne
          have hj' : j < m := Finset.mem_range.mp hj
          have h2 : ¬(m + 1 ∣ j + 2) := by rw [hdvd2 j (by omega)]; omega
          have h1 : ¬(m + 1 ∣ j + 1) := by rw [hdvd1 j (by omega)]; omega
          simp [h2, h1]
        · intro h; exact absurd (Finset.mem_range.mpr hm1_lt) h
      · rw [ite_eq_right hkm1, ite_eq_right hkm]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h2 : ¬(m + 1 ∣ j + 2) := by rw [hdvd2 j (by omega)]; omega
        have h1 : ¬(m + 1 ∣ j + 1) := by rw [hdvd1 j (by omega)]; omega
        simp [h2, h1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_range_succ]
  have hm1_ne : m ≠ m - 1 := by omega
  rw [ite_eq_right hm1_ne, ite_eq_left rfl, Finset.sum_eq_single (m - 1)]
  · rw [ite_eq_left rfl]; ring
  · intro k hk hne
    have hk' : k < m := Finset.mem_range.mp hk
    rw [ite_eq_right hne, ite_eq_right (ne_of_lt hk')]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega : m - 1 < m)) h

/-- Polynomial evaluation identity on `Ω`: for any polynomial `R` of degree at most `n` with
coefficient `r_n` at `X^n`, summing `z * R(z) * ∑_{j = 0}^{n - 1} s^{n - 1 - j} z^j` over
`z ∈ Ω` gives `n * (R(s) - r_n * (s^n - 1))`. -/
private theorem sum_roots_poly_mul_geom {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1))
    (R : Polynomial ℂ) (hR : R.natDegree ≤ m + 1) (s : ℂ) :
    let Ω : Finset ℂ := Finset.univ.image fun j : Fin (m + 1) ↦ ζ ^ j.val
    ∑ z ∈ Ω, z * R.eval z * ∑ j ∈ Finset.range (m + 1), s ^ (m - j) * z ^ j =
      ((m + 1 : ℕ) : ℂ) * (R.eval s - R.coeff (m + 1) * (s ^ (m + 1) - 1)) := by
  intro Ω
  have hRsum (t : ℂ) : R.eval t = ∑ d ∈ Finset.range (m + 2), R.coeff d * t ^ d := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR)]
  have hexp (z : ℂ) :
      z * R.eval z * ∑ j ∈ Finset.range (m + 1), s ^ (m - j) * z ^ j =
        ∑ d ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 1),
          (R.coeff d * s ^ (m - j)) * z ^ (d + 1 + j) := by
    have hzR : z * R.eval z = ∑ d ∈ Finset.range (m + 2), z * (R.coeff d * z ^ d) := by
      rw [hRsum z, Finset.mul_sum]
    rw [hzR, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hd_inner (d : ℕ) (hd : d ∈ Finset.range (m + 2)) :
      ∑ z ∈ Ω, ∑ j ∈ Finset.range (m + 1), (R.coeff d * s ^ (m - j)) * z ^ (d + 1 + j) =
        ((m + 1 : ℕ) : ℂ) * (if d = m + 1 then R.coeff (m + 1) else R.coeff d * s ^ d) := by
    have hd' : d ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [Finset.sum_comm]
    have hterm (j : ℕ) :
        ∑ z ∈ Ω, (R.coeff d * s ^ (m - j)) * z ^ (d + 1 + j) =
          (R.coeff d * s ^ (m - j)) *
            (if m + 1 ∣ d + 1 + j then ((m + 1 : ℕ) : ℂ) else 0) := by
      rw [← Finset.mul_sum, sum_roots_pow (Nat.succ_pos m) hζ (d + 1 + j)]
    simp_rw [hterm]
    by_cases hdm1 : d = m + 1
    · subst d
      rw [ite_eq_left rfl, Finset.sum_eq_single m]
      · have hdvd : m + 1 ∣ m + 1 + 1 + m := ⟨2, by omega⟩
        simp only [hdvd, ite_true, Nat.sub_self, pow_zero, mul_one]
        ring
      · intro j hj hne
        have hj' : j < m := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
        have hndvd : ¬(m + 1 ∣ m + 1 + 1 + j) := by
          rintro ⟨q, hq⟩
          have : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q := by omega
          rcases this with rfl | rfl | rfl | h
          · omega
          · omega
          · omega
          · nlinarith
        simp [hndvd]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
    · by_cases hdm : d = m
      · subst d
        rw [ite_eq_right hdm1, Finset.sum_eq_single 0]
        · have hdvd : m + 1 ∣ m + 1 + 0 := dvd_refl _
          simp only [hdvd, ite_true, Nat.sub_zero]
          ring
        · intro j hj hne
          have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hndvd : ¬(m + 1 ∣ m + 1 + j) := by
            rintro ⟨q, hq⟩
            have : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
            rcases this with rfl | rfl | h
            · omega
            · omega
            · nlinarith
          simp [hndvd]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
      · rw [ite_eq_right hdm1, Finset.sum_eq_single (m - d)]
        · have hdvd : m + 1 ∣ d + 1 + (m - d) := ⟨1, by omega⟩
          have hsub : m - (m - d) = d := by omega
          simp only [hdvd, ite_true, hsub]
          ring
        · intro j hj hne
          have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hd_lt : d < m := by omega
          have hndvd : ¬(m + 1 ∣ d + 1 + j) := by
            rintro ⟨q, hq⟩
            have : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
            rcases this with rfl | rfl | h
            · omega
            · omega
            · nlinarith
          simp [hndvd]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega : m - d < m + 1)) h
  rw [Finset.sum_congr rfl hd_inner, ← Finset.mul_sum, Finset.sum_range_succ, ite_eq_left rfl]
  have hlt :
      ∑ d ∈ Finset.range (m + 1), (if d = m + 1 then R.coeff (m + 1) else R.coeff d * s ^ d) =
        ∑ d ∈ Finset.range (m + 1), R.coeff d * s ^ d :=
    Finset.sum_congr rfl fun d hd ↦ ite_eq_right (ne_of_lt (Finset.mem_range.mp hd))
  rw [hlt, hRsum s]
  conv_rhs => rw [Finset.sum_range_succ]
  ring

/-- The inner `B(x)` sum over `z ∈ Ω` collapses to `n * (Q_n(-1) - Q_n(-1 - x))`. -/
private theorem sum_roots_B {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1))
    (x : ℂ) (hx : (-2 : ℂ) - x ≠ 0) :
    let Ω : Finset ℂ := Finset.univ.image fun j : Fin (m + 1) ↦ ζ ^ j.val
    let s : ℂ := -1 - x
    ∑ z ∈ Ω, z * (z - 1) * geomSum (m + 1) (z + x) *
        (∑ j ∈ Finset.range (m + 1), s ^ (m - j) * z ^ j) / (-2 - x) =
      ((m + 1 : ℕ) : ℂ) * (geomSum (m + 1) (-1) - geomSum (m + 1) s) := by
  intro Ω s
  let R : Polynomial ℂ :=
    (Polynomial.X - 1) * ∑ k ∈ Finset.range (m + 1), (Polynomial.X + Polynomial.C x) ^ k
  have hQ_deg :
      (∑ k ∈ Finset.range (m + 1), (Polynomial.X + Polynomial.C x) ^ k).natDegree ≤ m := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le m, fun k hk ↦ ?_⟩
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Polynomial.natDegree_pow_le).trans
      (by simpa [Polynomial.natDegree_X_add_C] using hk')
  have hR_deg : R.natDegree ≤ m + 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (Polynomial.X - 1 : Polynomial ℂ).natDegree ≤ 1 := by
      simpa [sub_eq_add_neg] using Polynomial.natDegree_X_add_C (-1 : ℂ) |>.le
    omega
  have hR_eval (z : ℂ) : R.eval z = (z - 1) * geomSum (m + 1) (z + x) := by
    simp [R, geomSum, Polynomial.eval_finsetSum]
  have hR_coeff : R.coeff (m + 1) = 1 := by
    have hcoeff_sum :
        (∑ k ∈ Finset.range (m + 1), (Polynomial.X + Polynomial.C x) ^ k).coeff m = 1 := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [Finset.sum_eq_single m]
      · have hmon : ((Polynomial.X + Polynomial.C x) ^ m).Monic :=
          (Polynomial.monic_X_add_C x).pow m
        have hnd : ((Polynomial.X + Polynomial.C x) ^ m).natDegree = m := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
        simpa [Polynomial.leadingCoeff, hnd] using hmon.leadingCoeff
      · intro k hk hne
        have hlt : ((Polynomial.X + Polynomial.C x) ^ k).natDegree < m := by
          have hk' : k < m := by
            have := Finset.mem_range.mp hk; omega
          exact (Polynomial.natDegree_pow_le).trans_lt
            (by simpa [Polynomial.natDegree_X_add_C] using hk')
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
    have hcoeff_sum1 :
        (∑ k ∈ Finset.range (m + 1), (Polynomial.X + Polynomial.C x) ^ k).coeff (m + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hQ_deg)
    dsimp only [R]
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, hcoeff_sum, hcoeff_sum1,
      sub_zero]
  have hrew :
      ∑ z ∈ Ω, z * (z - 1) * geomSum (m + 1) (z + x) *
          (∑ j ∈ Finset.range (m + 1), s ^ (m - j) * z ^ j) / (-2 - x) =
        (∑ z ∈ Ω, z * R.eval z * ∑ j ∈ Finset.range (m + 1), s ^ (m - j) * z ^ j) / (-2 - x) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hR_eval z]
    ring
  rw [hrew, sum_roots_poly_mul_geom hζ R hR_deg s, hR_coeff, hR_eval s, one_mul]
  have hsx : s + x = -1 := by simp [s]
  have hs1 : s - 1 = -2 - x := by simp [s]; ring
  rw [hsx, ← mul_geomSum (m + 1) s, hs1]
  field_simp [hx]

/-- `∑_{x ∈ Ω} Q_n(-1 - x) = n * Q_n(-1)`. -/
private theorem sum_roots_geomSum_neg_one_sub {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1)) :
    let Ω : Finset ℂ := Finset.univ.image fun j : Fin (m + 1) ↦ ζ ^ j.val
    ∑ x ∈ Ω, geomSum (m + 1) (-1 - x) = ((m + 1 : ℕ) : ℂ) * geomSum (m + 1) (-1) := by
  intro Ω
  have hexp (x : ℂ) :
      geomSum (m + 1) (-1 - x) =
        ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℂ) * (-1 : ℂ) ^ k) * x ^ j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (-1 : ℂ) - x = (-1 : ℂ) * (x + 1) by ring, mul_pow, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [one_pow, mul_one]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm, geomSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Finset.sum_comm]
  have hterm (j : ℕ) :
      ∑ x ∈ Ω, ((k.choose j : ℂ) * (-1 : ℂ) ^ k) * x ^ j =
        ((k.choose j : ℂ) * (-1 : ℂ) ^ k) * (if m + 1 ∣ j then ((m + 1 : ℕ) : ℂ) else 0) := by
    rw [← Finset.mul_sum, sum_roots_pow (Nat.succ_pos m) hζ j]
  simp_rw [hterm]
  rw [Finset.sum_eq_single 0]
  · simp [mul_comm]
  · intro j hj hne
    have hj' : j ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hk'
    have hndvd : ¬(m + 1 ∣ j) := by
      intro hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
      omega
    simp [hndvd]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h

/-- Partial-fraction root sum: for `α ≠ 0` with `α^n ≠ 1`,
`∑_{x ∈ Ω} ((-1 - x)^n - 1) / (x - α) = n * (((-1 - α)^n - α^n) / (α * (1 - α^n)) - (-1)^n / α)`. -/
private theorem sum_roots_inv_sub {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1))
    {α : ℂ} (hα0 : α ≠ 0) (hαn : α ^ (m + 1) ≠ 1) :
    let Ω : Finset ℂ := Finset.univ.image fun j : Fin (m + 1) ↦ ζ ^ j.val
    ∑ x ∈ Ω, ((-1 - x) ^ (m + 1) - 1) / (x - α) =
      ((m + 1 : ℕ) : ℂ) *
        (((-1 - α) ^ (m + 1) - α ^ (m + 1)) / (α * (1 - α ^ (m + 1))) -
          (-1 : ℂ) ^ (m + 1) / α) := by
  intro Ω
  have h1α : 1 - α ^ (m + 1) ≠ 0 := sub_ne_zero.mpr hαn.symm
  have hpow (x : ℂ) (hx : x ∈ Ω) : x ^ (m + 1) = 1 := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hinv (x : ℂ) (hx : x ∈ Ω) :
      (x - α)⁻¹ = (∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m - j)) / (1 - α ^ (m + 1)) := by
    have hne : x - α ≠ 0 := by
      intro h0
      have : x = α := sub_eq_zero.mp h0
      rw [← this, hpow x hx] at hαn
      exact hαn rfl
    have hmul : (∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m - j)) * (x - α) =
        1 - α ^ (m + 1) := by
      have hg := geom_sum₂_mul x α (m + 1)
      have hcongr :
          ∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m + 1 - 1 - j) =
            ∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m - j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel]
      rw [hcongr, hpow x hx] at hg
      exact hg
    rw [eq_div_iff h1α, ← hmul]
    field_simp [hne]
  have hexp (x : ℂ) (hx : x ∈ Ω) :
      ((-1 - x) ^ (m + 1) - 1) / (x - α) =
        (((-1 : ℂ) ^ (m + 1) * (∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℂ) * x ^ k) +
            ((-1 : ℂ) ^ (m + 1) - 1)) *
          ∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m - j)) / (1 - α ^ (m + 1)) := by
    rw [div_eq_mul_inv, hinv x hx, ← mul_div_assoc]
    congr 2
    rw [show (-1 : ℂ) - x = (-1 : ℂ) * (x + 1) by ring, mul_pow, add_pow,
      Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
      hpow x hx]
    have h1 : ∀ k ∈ Finset.range (m + 1),
        x ^ k * (1 : ℂ) ^ (m + 1 - k) * ((m + 1).choose k : ℂ) =
          ((m + 1).choose k : ℂ) * x ^ k := fun k _ ↦ by simp [mul_comm]
    rw [Finset.sum_congr rfl h1]
    push_cast
    ring
  rw [Finset.sum_congr rfl hexp]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  have hconst_sum :
      ∑ x ∈ Ω, ∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m - j) =
        ((m + 1 : ℕ) : ℂ) * α ^ m := by
    rw [Finset.sum_comm]
    have hterm (j : ℕ) :
        ∑ x ∈ Ω, x ^ j * α ^ (m - j) =
          α ^ (m - j) * (if m + 1 ∣ j then ((m + 1 : ℕ) : ℂ) else 0) := by
      have hcomm : ∑ x ∈ Ω, x ^ j * α ^ (m - j) = ∑ x ∈ Ω, α ^ (m - j) * x ^ j :=
        Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [hcomm, ← Finset.mul_sum, sum_roots_pow (Nat.succ_pos m) hζ j]
    simp_rw [hterm]
    rw [Finset.sum_eq_single 0]
    · rw [Nat.sub_zero, ite_eq_left (dvd_zero _), mul_comm]
    · intro j hj hne
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hndvd : ¬(m + 1 ∣ j) := by
        intro hd
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
        omega
      rw [ite_eq_right hndvd, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
  have hmain_sum :
      ∑ x ∈ Ω, (∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℂ) * x ^ k) *
          (∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m - j)) =
        ((m + 1 : ℕ) : ℂ) *
          (α ^ m + ∑ k ∈ Finset.Ico 1 (m + 1), ((m + 1).choose k : ℂ) * α ^ (k - 1)) := by
    have hmul (x : ℂ) :
        (∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℂ) * x ^ k) *
            (∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m - j)) =
          ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
            (((m + 1).choose k : ℂ) * α ^ (m - j)) * x ^ (k + j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hmul]
    rw [Finset.sum_comm]
    have hk_inner (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
        ∑ x ∈ Ω, ∑ j ∈ Finset.range (m + 1),
            (((m + 1).choose k : ℂ) * α ^ (m - j)) * x ^ (k + j) =
          ((m + 1 : ℕ) : ℂ) *
            (if k = 0 then α ^ m else ((m + 1).choose k : ℂ) * α ^ (k - 1)) := by
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Finset.sum_comm]
      have hterm (j : ℕ) :
          ∑ x ∈ Ω, (((m + 1).choose k : ℂ) * α ^ (m - j)) * x ^ (k + j) =
            (((m + 1).choose k : ℂ) * α ^ (m - j)) *
              (if m + 1 ∣ k + j then ((m + 1 : ℕ) : ℂ) else 0) := by
        rw [← Finset.mul_sum, sum_roots_pow (Nat.succ_pos m) hζ (k + j)]
      simp_rw [hterm]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ite_eq_left rfl, Finset.sum_eq_single 0]
        · rw [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_zero,
            ite_eq_left (dvd_zero _), mul_comm]
        · intro j hj hne
          have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hndvd : ¬(m + 1 ∣ 0 + j) := by
            intro hd
            have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (by simpa using hd)
            omega
          rw [ite_eq_right hndvd, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
      · rw [ite_eq_right hk0, Finset.sum_eq_single (m + 1 - k)]
        · have hdvd : m + 1 ∣ k + (m + 1 - k) := ⟨1, by omega⟩
          have hsub : m - (m + 1 - k) = k - 1 := by omega
          rw [hsub, ite_eq_left hdvd]
          ring
        · intro j hj hne
          have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hndvd : ¬(m + 1 ∣ k + j) := by
            rintro ⟨q, hq⟩
            have : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
            rcases this with rfl | rfl | h
            · omega
            · omega
            · nlinarith
          simp [hndvd]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega : m + 1 - k < m + 1)) h
    rw [Finset.sum_congr rfl hk_inner, ← Finset.mul_sum]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m), ite_eq_left rfl]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact ite_eq_right (Nat.ne_of_gt (Finset.mem_Ico.mp hk).1)
  have hsplit :
      ∑ x ∈ Ω, (((-1 : ℂ) ^ (m + 1) * (∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℂ) * x ^ k) +
          ((-1 : ℂ) ^ (m + 1) - 1)) * ∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m - j)) =
        (-1 : ℂ) ^ (m + 1) *
          (∑ x ∈ Ω, (∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : ℂ) * x ^ k) *
            ∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m - j)) +
        ((-1 : ℂ) ^ (m + 1) - 1) *
          ∑ x ∈ Ω, ∑ j ∈ Finset.range (m + 1), x ^ j * α ^ (m - j) := by
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, hmain_sum, hconst_sum]
  have hbinom :
      α * ∑ k ∈ Finset.Ico 1 (m + 1), ((m + 1).choose k : ℂ) * α ^ (k - 1) =
        (α + 1) ^ (m + 1) - 1 - α ^ (m + 1) := by
    rw [Finset.mul_sum]
    have hrew : ∀ k ∈ Finset.Ico 1 (m + 1),
        α * (((m + 1).choose k : ℂ) * α ^ (k - 1)) = ((m + 1).choose k : ℂ) * α ^ k := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk1]
    rw [Finset.sum_congr rfl hrew]
    have hfull : (α + 1) ^ (m + 1) =
        1 + (∑ k ∈ Finset.Ico 1 (m + 1), ((m + 1).choose k : ℂ) * α ^ k) + α ^ (m + 1) := by
      rw [add_pow, Finset.sum_range_succ, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)]
      have h1 : ∀ k ∈ Finset.Ico 1 (m + 1),
          α ^ k * (1 : ℂ) ^ (m + 1 - k) * ((m + 1).choose k : ℂ) =
            ((m + 1).choose k : ℂ) * α ^ k := fun k _ ↦ by simp [mul_comm]
      rw [Finset.sum_congr rfl h1]
      simp [add_assoc]
    linear_combination -hfull
  have hneg_pow : (-1 : ℂ) ^ (m + 1) * (α + 1) ^ (m + 1) = (-1 - α) ^ (m + 1) := by
    rw [← mul_pow]; congr 1; ring
  have hα_pow : α * α ^ m = α ^ (m + 1) := by rw [← pow_succ']
  have hnum :
      α * ((-1 : ℂ) ^ (m + 1) *
          (((m + 1 : ℕ) : ℂ) *
            (α ^ m + ∑ k ∈ Finset.Ico 1 (m + 1), ((m + 1).choose k : ℂ) * α ^ (k - 1))) +
        ((-1 : ℂ) ^ (m + 1) - 1) * (((m + 1 : ℕ) : ℂ) * α ^ m)) =
      ((m + 1 : ℕ) : ℂ) *
        (((-1 - α) ^ (m + 1) - α ^ (m + 1)) - (-1 : ℂ) ^ (m + 1) * (1 - α ^ (m + 1))) := by
    linear_combination ((m + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ (m + 1) * hbinom +
      ((m + 1 : ℕ) : ℂ) * hneg_pow +
      ((m + 1 : ℕ) : ℂ) * (2 * (-1 : ℂ) ^ (m + 1) - 1) * hα_pow
  rw [div_eq_iff h1α]
  apply mul_left_cancel₀ hα0
  have hright :
      α * (((m + 1 : ℕ) : ℂ) *
        (((-1 - α) ^ (m + 1) - α ^ (m + 1)) * (α * (1 - α ^ (m + 1)))⁻¹ -
          (-1 : ℂ) ^ (m + 1) * α⁻¹) * (1 - α ^ (m + 1))) =
      ((m + 1 : ℕ) : ℂ) *
        (((-1 - α) ^ (m + 1) - α ^ (m + 1)) - (-1 : ℂ) ^ (m + 1) * (1 - α ^ (m + 1))) := by
    field_simp [hα0, h1α]
  rw [hright]
  exact hnum

/-- Closed-form evaluation of the diagonal sum `∑_{x ∈ Ω \ {1}} G(x, x) / n`. -/
private theorem sum_roots_diag {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1)) :
    let Ω : Finset ℂ := Finset.univ.image fun j : Fin (m + 1) ↦ ζ ^ j.val
    (∑ x ∈ Ω.erase 1,
        (3 * x + 1) * (x - 1) * geomSum (m + 1) (2 * x) *
          (∑ j ∈ Finset.range (m + 1), (-1 - x) ^ (m - j) * x ^ j) / (-2 - x)) /
        ((m + 1 : ℕ) : ℂ) =
      (1 - (-3 : ℂ) ^ (m + 1)) / 4 -
        ((2 : ℂ) ^ (m + 1) - 1) * (1 - (-1 : ℂ) ^ (m + 1)) / 2 := by
  intro Ω
  have hnorm1 (x : ℂ) (hx : x ∈ Ω) : ‖x‖ = 1 := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    rw [norm_pow, hζ.norm'_eq_one (Nat.succ_ne_zero m), one_pow]
  have hpow1 (x : ℂ) (hx : x ∈ Ω) : x ^ (m + 1) = 1 := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hne_2x1 (x : ℂ) (hx : x ∈ Ω) : (2 : ℂ) * x - 1 ≠ 0 := by
    intro h0
    have hx_eq : x = (1 : ℂ) / 2 := by linear_combination h0 / 2
    have hn := hnorm1 x hx
    rw [hx_eq] at hn
    norm_num at hn
  have hne_2x_add1 (x : ℂ) (hx : x ∈ Ω) : (-1 : ℂ) - 2 * x ≠ 0 := by
    intro h0
    have hx_eq : x = (-1 : ℂ) / 2 := by linear_combination -h0 / 2
    have hn := hnorm1 x hx
    rw [hx_eq] at hn
    norm_num at hn
  have hne_neg2 (x : ℂ) (hx : x ∈ Ω) : (-2 : ℂ) - x ≠ 0 := by
    intro h0
    have hx_eq : x = -2 := by linear_combination -h0
    have hn := hnorm1 x hx
    rw [hx_eq] at hn
    norm_num at hn
  have hterm (x : ℂ) (hx : x ∈ Ω) :
      (3 * x + 1) * (x - 1) * geomSum (m + 1) (2 * x) *
          (∑ j ∈ Finset.range (m + 1), (-1 - x) ^ (m - j) * x ^ j) / (-2 - x) =
        ((2 : ℂ) ^ (m + 1) - 1) *
          (((-1 : ℂ) / 8) * (((-1 - x) ^ (m + 1) - 1) / (x - 1 / 2)) +
           ((-1 : ℂ) / 8) * (((-1 - x) ^ (m + 1) - 1) / (x - (-1 / 2))) +
           (((-1 - x) ^ (m + 1) - 1) / (x - (-2)))) := by
    have hQ2x : geomSum (m + 1) (2 * x) = ((2 : ℂ) ^ (m + 1) - 1) / (2 * x - 1) := by
      have h := mul_geomSum (m + 1) (2 * x)
      rw [mul_pow, hpow1 x hx, mul_one] at h
      exact (eq_div_iff (hne_2x1 x hx)).mpr (by linear_combination h)
    have hsum_j : ∑ j ∈ Finset.range (m + 1), (-1 - x) ^ (m - j) * x ^ j =
        ((-1 - x) ^ (m + 1) - 1) / (-1 - 2 * x) := by
      have hg := geom_sum₂_mul x (-1 - x) (m + 1)
      have hcongr :
          ∑ j ∈ Finset.range (m + 1), x ^ j * (-1 - x) ^ (m + 1 - 1 - j) =
            ∑ j ∈ Finset.range (m + 1), (-1 - x) ^ (m - j) * x ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel, mul_comm]
      rw [hcongr, hpow1 x hx] at hg
      have hmul : (∑ j ∈ Finset.range (m + 1), (-1 - x) ^ (m - j) * x ^ j) * (-1 - 2 * x) =
          (-1 - x) ^ (m + 1) - 1 := by
        have hx2 : -1 - 2 * x = -(x - (-1 - x)) := by ring
        rw [hx2, mul_neg, hg]
        ring
      exact (eq_div_iff (hne_2x_add1 x hx)).mpr hmul
    rw [hQ2x, hsum_j]
    have h1 : x - (1 : ℂ) / 2 ≠ 0 := fun h ↦ hne_2x1 x hx (by linear_combination 2 * h)
    have h2 : x - -((1 : ℂ) / 2) ≠ 0 := fun h ↦ hne_2x_add1 x hx (by linear_combination -2 * h)
    have h3 : x - (-2 : ℂ) ≠ 0 := fun h ↦ hne_neg2 x hx (by linear_combination -h)
    have h4 := hne_2x1 x hx
    have h5 := hne_2x_add1 x hx
    have h6 := hne_neg2 x hx
    have hpf :
        (3 * x + 1) * (x - 1) / ((2 * x - 1) * (-1 - 2 * x) * (-2 - x)) =
          ((-1 : ℂ) / 8) / (x - 1 / 2) + ((-1 : ℂ) / 8) / (x - -((1 : ℂ) / 2)) +
            1 / (x - (-2)) := by
      have h1m : ((-1 : ℂ) / 8) / (x - 1 / 2) = (-1 : ℂ) / (4 * (2 * x - 1)) := by
        rw [div_eq_div_iff h1 (mul_ne_zero (by norm_num) h4)]; ring
      have h2m : ((-1 : ℂ) / 8) / (x - -((1 : ℂ) / 2)) = (1 : ℂ) / (4 * (-1 - 2 * x)) := by
        rw [div_eq_div_iff h2 (mul_ne_zero (by norm_num) h5)]; ring
      have h3m : (1 : ℂ) / (x - (-2)) = (-1 : ℂ) / (-2 - x) := by
        rw [div_eq_div_iff h3 h6]; ring
      rw [h1m, h2m, h3m]
      have hden : 4 * (2 * x - 1) * (-1 - 2 * x) * (-2 - x) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h4) h5) h6
      apply mul_right_cancel₀ hden
      have hL : (3 * x + 1) * (x - 1) / ((2 * x - 1) * (-1 - 2 * x) * (-2 - x)) *
          (4 * (2 * x - 1) * (-1 - 2 * x) * (-2 - x)) = 4 * (3 * x + 1) * (x - 1) := by
        rw [show 4 * (2 * x - 1) * (-1 - 2 * x) * (-2 - x) =
            ((2 * x - 1) * (-1 - 2 * x) * (-2 - x)) * 4 by ring,
          ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero h4 h5) h6)]
        ring
      have hR1 : (-1 : ℂ) / (4 * (2 * x - 1)) * (4 * (2 * x - 1) * (-1 - 2 * x) * (-2 - x)) =
          -((-1 - 2 * x) * (-2 - x)) := by
        rw [show 4 * (2 * x - 1) * (-1 - 2 * x) * (-2 - x) =
            (4 * (2 * x - 1)) * ((-1 - 2 * x) * (-2 - x)) by ring,
          ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h4)]
        ring
      have hR2 : (1 : ℂ) / (4 * (-1 - 2 * x)) * (4 * (2 * x - 1) * (-1 - 2 * x) * (-2 - x)) =
          (2 * x - 1) * (-2 - x) := by
        rw [show 4 * (2 * x - 1) * (-1 - 2 * x) * (-2 - x) =
            (4 * (-1 - 2 * x)) * ((2 * x - 1) * (-2 - x)) by ring,
          ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h5)]
        ring
      have hR3 : (-1 : ℂ) / (-2 - x) * (4 * (2 * x - 1) * (-1 - 2 * x) * (-2 - x)) =
          -4 * (2 * x - 1) * (-1 - 2 * x) := by
        rw [show 4 * (2 * x - 1) * (-1 - 2 * x) * (-2 - x) =
            (-2 - x) * (4 * (2 * x - 1) * (-1 - 2 * x)) by ring,
          ← mul_assoc, div_mul_cancel₀ _ h6]
        ring
      rw [hL, add_mul, add_mul, hR1, hR2, hR3]
      ring
    have hcomb :
        (3 * x + 1) * (x - 1) * (((2 : ℂ) ^ (m + 1) - 1) / (2 * x - 1)) *
            (((-1 - x) ^ (m + 1) - 1) / (-1 - 2 * x)) / (-2 - x) =
          ((2 : ℂ) ^ (m + 1) - 1) * ((-1 - x) ^ (m + 1) - 1) *
            ((3 * x + 1) * (x - 1) / ((2 * x - 1) * (-1 - 2 * x) * (-2 - x))) := by
      field_simp [h4, h5, h6]
    rw [hcomb, hpf]
    ring
  have h1Ω : (1 : ℂ) ∈ Ω := Finset.mem_image.mpr
    ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _, by simp only [pow_zero]⟩
  have hzero1 :
      (3 * (1 : ℂ) + 1) * ((1 : ℂ) - 1) * geomSum (m + 1) (2 * 1) *
        (∑ j ∈ Finset.range (m + 1), (-1 - (1 : ℂ)) ^ (m - j) * (1 : ℂ) ^ j) / (-2 - 1) = 0 := by
    simp
  have herase_eq :
      ∑ x ∈ Ω.erase 1,
          (3 * x + 1) * (x - 1) * geomSum (m + 1) (2 * x) *
            (∑ j ∈ Finset.range (m + 1), (-1 - x) ^ (m - j) * x ^ j) / (-2 - x) =
        ∑ x ∈ Ω,
          (3 * x + 1) * (x - 1) * geomSum (m + 1) (2 * x) *
            (∑ j ∈ Finset.range (m + 1), (-1 - x) ^ (m - j) * x ^ j) / (-2 - x) := by
    rw [← Finset.add_sum_erase Ω _ h1Ω, hzero1, zero_add]
  rw [herase_eq, Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hhalf_ne : ((1 : ℂ) / 2) ^ (m + 1) ≠ 1 := by
    intro h
    have h1 := congrArg (fun z : ℂ ↦ ‖z‖) h
    rw [norm_pow] at h1
    have hlt : ‖(1 : ℂ) / 2‖ ^ (m + 1) < 1 := by
      have hle : ‖(1 : ℂ) / 2‖ < 1 := by norm_num
      exact pow_lt_one₀ (norm_nonneg _) hle (Nat.succ_ne_zero m)
    linarith [show ‖(1 : ℂ)‖ = 1 by norm_num]
  have hnhalf_ne : (-(1 : ℂ) / 2) ^ (m + 1) ≠ 1 := by
    intro h
    have h1 := congrArg (fun z : ℂ ↦ ‖z‖) h
    rw [norm_pow] at h1
    have hlt : ‖-(1 : ℂ) / 2‖ ^ (m + 1) < 1 := by
      have hle : ‖-(1 : ℂ) / 2‖ < 1 := by norm_num
      exact pow_lt_one₀ (norm_nonneg _) hle (Nat.succ_ne_zero m)
    linarith [show ‖(1 : ℂ)‖ = 1 by norm_num]
  have hn2_ne : (-2 : ℂ) ^ (m + 1) ≠ 1 := by
    intro h
    have h1 := congrArg (fun z : ℂ ↦ ‖z‖) h
    rw [norm_pow] at h1
    have hgt : 1 < ‖(-2 : ℂ)‖ ^ (m + 1) := by
      have hge : (1 : ℝ) < ‖(-2 : ℂ)‖ := by norm_num
      exact one_lt_pow₀ hge (Nat.succ_ne_zero m)
    linarith [show ‖(1 : ℂ)‖ = 1 by norm_num]
  rw [sum_roots_inv_sub hζ (by norm_num) hhalf_ne,
    sum_roots_inv_sub hζ (by norm_num) hnhalf_ne,
    sum_roots_inv_sub hζ (by norm_num) hn2_ne]
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h2pow_ne : (2 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
  have h1_half : 1 - ((1 : ℂ) / 2) ^ (m + 1) ≠ 0 := sub_ne_zero.mpr hhalf_ne.symm
  have h1_nhalf : 1 - (-(1 : ℂ) / 2) ^ (m + 1) ≠ 0 := sub_ne_zero.mpr hnhalf_ne.symm
  have h1_n2 : 1 - (-2 : ℂ) ^ (m + 1) ≠ 0 := sub_ne_zero.mpr hn2_ne.symm
  have h_n3 : (-1 - (1 : ℂ) / 2) ^ (m + 1) = (-3 : ℂ) ^ (m + 1) / (2 : ℂ) ^ (m + 1) := by
    rw [← div_pow]; congr 1; ring
  have h_n1 : (-1 - (-(1 : ℂ) / 2)) ^ (m + 1) = (-(1 : ℂ) / 2) ^ (m + 1) := by
    congr 1; ring
  have h_p1 : (-1 - (-2 : ℂ)) ^ (m + 1) = 1 := by
    have : (-1 - (-2 : ℂ)) = 1 := by ring
    rw [this, one_pow]
  have h_hpow : ((1 : ℂ) / 2) ^ (m + 1) = 1 / (2 : ℂ) ^ (m + 1) := by
    rw [div_pow, one_pow]
  have h2m1 : (2 : ℂ) ^ (m + 1) - 1 ≠ 0 := by
    intro h0
    apply hhalf_ne
    rw [h_hpow, div_eq_one_iff_eq h2pow_ne]
    linear_combination -h0
  rw [h_n3, h_n1, h_p1, sub_self, zero_div, zero_sub]
  rw [h_hpow] at h1_half ⊢
  field_simp [hm1_ne, h2pow_ne, h1_half, h1_n2, h2m1]
  ring

/-- The integer factor `s_n` governing `|c(S(1, n - 3))| = (n - 3)! * |s_n|`. -/
def subdividedStarFactor (n : ℕ) : ℤ :=
  if Even n then
    ((3 : ℤ) ^ n - 1) / 4 - (n : ℤ) * ((2 : ℤ) ^ n - 1) / 3
  else
    -((3 : ℤ) ^ n + 1) / 4 + (((n : ℤ) + 3) * (2 : ℤ) ^ n + (n : ℤ)) / 3 -
      ((n : ℤ) ^ 2 - (n : ℤ) + 2)

private theorem subdividedStarFactor_cast (n : ℕ) :
    (subdividedStarFactor n : ℂ) =
      (((n : ℂ) - 1) - (n : ℂ) ^ 2) * ((1 - (-1 : ℂ) ^ n) / 2) +
        (n : ℂ) * ((1 - (-2 : ℂ) ^ n) / 3) -
        ((1 - (-3 : ℂ) ^ n) / 4 - ((2 : ℂ) ^ n - 1) * (1 - (-1 : ℂ) ^ n) / 2) := by
  unfold subdividedStarFactor
  by_cases he : Even n
  · rw [ite_eq_left he]
    obtain ⟨k, rfl⟩ := he
    have h4 : (4 : ℤ) ∣ (3 : ℤ) ^ (k + k) - 1 := by
      have : (3 : ℤ) ^ (k + k) = (9 : ℤ) ^ k := by rw [← two_mul, pow_mul]; norm_num
      rw [this]
      exact ⟨∑ j ∈ Finset.range k, (9 : ℤ) ^ j * (2 : ℤ), by
        have hg := geom_sum_mul (9 : ℤ) k
        have h2 : ∑ j ∈ Finset.range k, (9 : ℤ) ^ j * (2 : ℤ) =
            2 * ∑ j ∈ Finset.range k, (9 : ℤ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h2]
        linarith⟩
    have h3 : (3 : ℤ) ∣ ((k + k : ℕ) : ℤ) * ((2 : ℤ) ^ (k + k) - 1) := by
      have : (2 : ℤ) ^ (k + k) = (4 : ℤ) ^ k := by rw [← two_mul, pow_mul]; norm_num
      rw [this]
      exact dvd_mul_of_dvd_right ⟨∑ j ∈ Finset.range k, (4 : ℤ) ^ j, by
        have hg := geom_sum_mul (4 : ℤ) k
        linarith⟩ _
    have h4c : (((((3 : ℤ) ^ (k + k) - 1) / 4 : ℤ) : ℂ)) = ((3 : ℂ) ^ (k + k) - 1) / 4 := by
      obtain ⟨q, hq⟩ := h4
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hq' := congrArg (Int.cast (R := ℂ)) hq
      push_cast at hq' ⊢
      linear_combination -hq' / 4
    have h3c : (((((k + k : ℕ) : ℤ) * ((2 : ℤ) ^ (k + k) - 1) / 3 : ℤ) : ℂ)) =
        ((k + k : ℕ) : ℂ) * ((2 : ℂ) ^ (k + k) - 1) / 3 := by
      obtain ⟨q, hq⟩ := h3
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hq' := congrArg (Int.cast (R := ℂ)) hq
      push_cast at hq' ⊢
      linear_combination -hq' / 3
    have hev : Even (k + k) := ⟨k, rfl⟩
    have hm1 : (-1 : ℂ) ^ (k + k) = 1 := hev.neg_one_pow
    have hm2 : (-2 : ℂ) ^ (k + k) = (2 : ℂ) ^ (k + k) := by
      rw [show (-2 : ℂ) = (-1 : ℂ) * 2 by ring, mul_pow, hm1, one_mul]
    have hm3 : (-3 : ℂ) ^ (k + k) = (3 : ℂ) ^ (k + k) := by
      rw [show (-3 : ℂ) = (-1 : ℂ) * 3 by ring, mul_pow, hm1, one_mul]
    rw [Int.cast_sub, h4c, h3c, hm1, hm2, hm3]
    ring
  · rw [ite_eq_right he]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
    have h4 : (4 : ℤ) ∣ -((3 : ℤ) ^ (2 * k + 1) + 1) := by
      have : (3 : ℤ) ^ (2 * k + 1) + 1 = 3 * ((9 : ℤ) ^ k - 1) + 4 := by
        rw [pow_succ, pow_mul]; norm_num; ring
      rw [this]
      refine dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right ?_ 3) (dvd_refl 4))
      exact ⟨∑ j ∈ Finset.range k, (9 : ℤ) ^ j * (2 : ℤ), by
        have hg := geom_sum_mul (9 : ℤ) k
        have h2 : ∑ j ∈ Finset.range k, (9 : ℤ) ^ j * (2 : ℤ) =
            2 * ∑ j ∈ Finset.range k, (9 : ℤ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h2]; linarith⟩
    have h3 : (3 : ℤ) ∣ (((2 * k + 1 : ℕ) : ℤ) + 3) * (2 : ℤ) ^ (2 * k + 1) + (2 * k + 1 : ℕ) := by
      have hpow2 : (2 : ℤ) ^ (2 * k + 1) = 2 * ((4 : ℤ) ^ k - 1) + 2 := by
        rw [pow_succ, pow_mul]; norm_num; ring
      have h4d : (3 : ℤ) ∣ (4 : ℤ) ^ k - 1 := ⟨∑ j ∈ Finset.range k, (4 : ℤ) ^ j, by
        have hg := geom_sum_mul (4 : ℤ) k; linarith⟩
      have hrew : (((2 * k + 1 : ℕ) : ℤ) + 3) * (2 : ℤ) ^ (2 * k + 1) + (2 * k + 1 : ℕ) =
          2 * (((2 * k + 1 : ℕ) : ℤ) + 3) * ((4 : ℤ) ^ k - 1) + 3 * (2 * (k : ℤ) + 3) := by
        rw [hpow2]; push_cast; ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_right h4d _) (dvd_mul_right 3 _)
    have h4c : (((-((3 : ℤ) ^ (2 * k + 1) + 1) / 4 : ℤ) : ℂ)) =
        -((3 : ℂ) ^ (2 * k + 1) + 1) / 4 := by
      obtain ⟨q, hq⟩ := h4
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hq' := congrArg (Int.cast (R := ℂ)) hq
      push_cast at hq' ⊢
      linear_combination -hq' / 4
    have h3c : ((((((2 * k + 1 : ℕ) : ℤ) + 3) * (2 : ℤ) ^ (2 * k + 1) +
        (2 * k + 1 : ℕ)) / 3 : ℤ) : ℂ) =
        ((((2 * k + 1 : ℕ) : ℂ) + 3) * (2 : ℂ) ^ (2 * k + 1) + (2 * k + 1 : ℕ)) / 3 := by
      obtain ⟨q, hq⟩ := h3
      rw [hq, Int.mul_ediv_cancel_left _ (by norm_num)]
      have hq' := congrArg (Int.cast (R := ℂ)) hq
      push_cast at hq' ⊢
      linear_combination -hq' / 3
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hm1 : (-1 : ℂ) ^ (2 * k + 1) = -1 := hodd.neg_one_pow
    have hm2 : (-2 : ℂ) ^ (2 * k + 1) = -(2 : ℂ) ^ (2 * k + 1) := by
      rw [show (-2 : ℂ) = (-1 : ℂ) * 2 by ring, mul_pow, hm1]; ring
    have hm3 : (-3 : ℂ) ^ (2 * k + 1) = -(3 : ℂ) ^ (2 * k + 1) := by
      rw [show (-3 : ℂ) = (-1 : ℂ) * 3 by ring, mul_pow, hm1]; ring
    rw [Int.cast_sub, Int.cast_add, h4c, h3c, hm1, hm2, hm3]
    push_cast
    ring

/-- The double sum over distinct non-identity `(m + 1)`-st roots of unity evaluates exactly to
`subdividedStarFactor (m + 1)`. -/
private theorem sum_roots_subdividedStar {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (m + 1)) :
    let Ω : Finset ℂ := Finset.univ.image fun j : Fin (m + 1) ↦ ζ ^ j.val
    (∑ u ∈ Ω.erase 1, ∑ v ∈ (Ω.erase 1).erase u,
        (u + 2 * v + 1) * u * (u - 1) * (geomSum (m + 1) (u + v) / v) *
          ((∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v))) /
        ((m + 1 : ℕ) : ℂ) =
      (subdividedStarFactor (m + 1) : ℂ) := by
  intro Ω
  have h1Ω : (1 : ℂ) ∈ Ω := Finset.mem_image.mpr
    ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _, by simp only [pow_zero]⟩
  have hinj_pow : Function.Injective (fun j : Fin (m + 1) ↦ ζ ^ j.val) := by
    intro a b h
    exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) h)
  have hΩcard : #Ω = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj_pow, Finset.card_univ, Fintype.card_fin]
  have hnorm1 (x : ℂ) (hx : x ∈ Ω) : ‖x‖ = 1 := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    rw [norm_pow, hζ.norm'_eq_one (Nat.succ_ne_zero m), one_pow]
  have hpow1 (x : ℂ) (hx : x ∈ Ω) : x ^ (m + 1) = 1 := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hne0 (x : ℂ) (hx : x ∈ Ω) : x ≠ 0 := by
    intro h0; have := hnorm1 x hx; rw [h0, norm_zero] at this; norm_num at this
  have hne_neg2 (x : ℂ) (hx : x ∈ Ω) : (-2 : ℂ) - x ≠ 0 := by
    intro h0
    have hx_eq : x = -2 := by linear_combination -h0
    have hn := hnorm1 x hx; rw [hx_eq] at hn; norm_num at hn
  -- Swap sums: sum over `v ∈ Ω \ {1}` outside, `u ∈ (Ω \ {1}) \ {v}` inside.
  let F : ℂ → ℂ → ℂ := fun u v ↦
    (u + 2 * v + 1) * u * (u - 1) * (geomSum (m + 1) (u + v) / v) *
      ((∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v))
  have hswap :
      ∑ u ∈ Ω.erase 1, ∑ v ∈ (Ω.erase 1).erase u, F u v =
        ∑ v ∈ Ω.erase 1, ∑ u ∈ (Ω.erase 1).erase v, F u v := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
      exact ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩
    · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
      cases h; rfl
    · rintro ⟨v, u⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
      exact ⟨⟨u, v⟩, ⟨hp.2.2, Ne.symm hp.2.1, hp.1⟩, rfl⟩
  change (∑ u ∈ Ω.erase 1, ∑ v ∈ (Ω.erase 1).erase u, F u v) / ((m + 1 : ℕ) : ℂ) = _
  rw [hswap]
  -- Evaluate the inner sum over `u ∈ Ω` for each fixed `v ∈ Ω \ {1}`.
  have hinner_full (v : ℂ) (hv : v ∈ Ω.erase 1) :
      ∑ u ∈ Ω, F u v =
        ((m + 1 : ℕ) : ℂ) *
          (geomSum (m + 1) (-1) - ((m + 1 : ℕ) : ℂ) * geomSum (m + 1) (-1 - v)) := by
    have hvΩ : v ∈ Ω := Finset.mem_of_mem_erase hv
    have hv0 : v ≠ 0 := hne0 v hvΩ
    have hv2 : (-2 : ℂ) - v ≠ 0 := hne_neg2 v hvΩ
    have hsplit (u : ℂ) (hu : u ∈ Ω) :
        F u v =
          (-(geomSum (m + 1) (-1 - v)) / v) * (u * (u - 1) * geomSum (m + 1) (u + v)) +
            u * (u - 1) * geomSum (m + 1) (u + v) *
              (∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v) := by
      have hg : (∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) * (-1 - v - u) =
          (-1 - v) ^ (m + 1) - 1 := by
        have h1 := geom_sum₂_mul (-1 - v) u (m + 1)
        have hcongr :
            ∑ j ∈ Finset.range (m + 1), (-1 - v) ^ j * u ^ (m + 1 - 1 - j) =
              ∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1' : m + 1 - 1 - (m + 1 - 1 - j) = j := by omega
          have h2' : m + 1 - 1 - j = m - j := by omega
          rw [h1', h2']
        rw [hcongr, hpow1 u hu] at h1
        exact h1
      have hQsv : (-2 - v) * geomSum (m + 1) (-1 - v) = (-1 - v) ^ (m + 1) - 1 := by
        have h := mul_geomSum (m + 1) (-1 - v)
        simpa [show (-1 - v) - 1 = -2 - v by ring] using h
      have hkey :
          (u + 2 * v + 1) * (∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) =
            -((-2 - v) * geomSum (m + 1) (-1 - v)) +
              v * (∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) := by
        have hdecom : u + 2 * v + 1 = -(-1 - v - u) + v := by ring
        rw [hdecom, add_mul, neg_mul, mul_comm (-1 - v - u), hg, hQsv]
      dsimp only [F]
      field_simp [hv0, hv2]
      linear_combination u * (u - 1) * geomSum (m + 1) (u + v) * hkey
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_roots_A hm hζ v, sum_roots_B hζ v hv2]
    field_simp [hv0]
    push_cast
    ring
  have hinner (v : ℂ) (hv : v ∈ Ω.erase 1) :
      ∑ u ∈ (Ω.erase 1).erase v, F u v =
        ((m + 1 : ℕ) : ℂ) * (geomSum (m + 1) (-1) - ((m + 1 : ℕ) : ℂ) * geomSum (m + 1) (-1 - v)) -
          F v v := by
    have hF1 : F 1 v = 0 := by simp [F]
    have h1 : F 1 v + ∑ u ∈ Ω.erase 1, F u v = ∑ u ∈ Ω, F u v :=
      Finset.add_sum_erase Ω (fun u ↦ F u v) h1Ω
    have h2 : F v v + ∑ u ∈ (Ω.erase 1).erase v, F u v = ∑ u ∈ Ω.erase 1, F u v :=
      Finset.add_sum_erase (Ω.erase 1) (fun u ↦ F u v) hv
    rw [hF1, zero_add] at h1
    rw [← hinner_full v hv, ← h1, ← h2, add_sub_cancel_left]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, sub_div]
  have hdiag_eq :
      (∑ v ∈ Ω.erase 1, F v v) / ((m + 1 : ℕ) : ℂ) =
        (1 - (-3 : ℂ) ^ (m + 1)) / 4 -
          ((2 : ℂ) ^ (m + 1) - 1) * (1 - (-1 : ℂ) ^ (m + 1)) / 2 := by
    rw [← sum_roots_diag hζ]
    congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv0 : v ≠ 0 := hne0 v (Finset.mem_of_mem_erase hv)
    have hv2 : (-2 : ℂ) - v ≠ 0 := hne_neg2 v (Finset.mem_of_mem_erase hv)
    dsimp only [F]
    have h1 : v + 2 * v + 1 = 3 * v + 1 := by ring
    have h2 : v + v = 2 * v := by ring
    rw [h1, h2]
    field_simp [hv0, hv2]
  rw [hdiag_eq]
  have hmain_eq :
      (∑ v ∈ Ω.erase 1,
          ((m + 1 : ℕ) : ℂ) *
            (geomSum (m + 1) (-1) - ((m + 1 : ℕ) : ℂ) * geomSum (m + 1) (-1 - v))) /
          ((m + 1 : ℕ) : ℂ) =
        (((m + 1 : ℕ) : ℂ) - 1 - ((m + 1 : ℕ) : ℂ) ^ 2) * geomSum (m + 1) (-1) +
          ((m + 1 : ℕ) : ℂ) * geomSum (m + 1) (-2) := by
    have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hm1_ne, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_erase_of_mem h1Ω, hΩcard, Nat.add_sub_cancel, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hQsum : ∑ v ∈ Ω.erase 1, geomSum (m + 1) (-1 - v) =
        ((m + 1 : ℕ) : ℂ) * geomSum (m + 1) (-1) - geomSum (m + 1) (-2) := by
      have h := Finset.add_sum_erase Ω (fun v ↦ geomSum (m + 1) (-1 - v)) h1Ω
      rw [sum_roots_geomSum_neg_one_sub hζ, show (-1 : ℂ) - 1 = -2 by ring] at h
      linear_combination h
    rw [hQsum]
    push_cast
    ring
  rw [hmain_eq, geomSum_neg_one, geomSum_neg_two, subdividedStarFactor_cast (m + 1)]

private theorem prod_erase_roots_factor {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1))
    {f : Fin m → ℂ} (hfΩ : ∀ i, f i ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val)
    (hfinj : Function.Injective f) {y : ℂ}
    (hyΩ : y ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val)
    (hy_not : y ∉ Finset.univ.image f)
    (hΩ_erase_y : (Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val).erase y =
      Finset.univ.image f) :
    let Ω : Finset ℂ := Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val
    ∏ i : Fin m, ∏ a ∈ Ω.erase (f i), (f i - a) =
      (-1 : ℂ) ^ m * (((m + 1 : ℕ) : ℂ) * y ^ m) *
        ((-1 : ℂ) ^ (m * (m - 1) / 2) * (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (f i - f j)) ^ 2) := by
  classical
  intro Ω
  let ΔE : ℂ := ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (f i - f j)
  have hden_split : ∏ i : Fin m, ∏ a ∈ Ω.erase (f i), (f i - a) =
      (∏ i : Fin m, (f i - y)) *
        ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (f i - f j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hy_mem : y ∈ Ω.erase (f i) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hy_not (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)), hyΩ⟩
    rw [← Finset.mul_prod_erase _ _ hy_mem]
    congr 1
    have herase : (Ω.erase (f i)).erase y = (Finset.univ.erase i).image f := by
      ext a
      constructor
      · intro ha
        obtain ⟨hay, ha1⟩ := Finset.mem_erase.mp ha
        obtain ⟨haf, haΩ⟩ := Finset.mem_erase.mp ha1
        have ha_img : a ∈ Finset.univ.image f := by
          rw [← hΩ_erase_y]; exact Finset.mem_erase.mpr ⟨hay, haΩ⟩
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha_img
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_erase.mpr ⟨fun h ↦ haf (h ▸ rfl), Finset.mem_univ j⟩, rfl⟩
      · intro ha
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hji, -⟩ := Finset.mem_erase.mp hj
        exact Finset.mem_erase.mpr
          ⟨fun h ↦ hy_not (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)),
            Finset.mem_erase.mpr ⟨fun h ↦ hji (hfinj h), hfΩ j⟩⟩
    rw [herase, Finset.prod_image (fun a _ b _ h ↦ hfinj h)]
  have hden1 : ∏ i : Fin m, (f i - y) = (-1 : ℂ) ^ m * (((m + 1 : ℕ) : ℂ) * y ^ m) := by
    have h1 : ∏ i : Fin m, (f i - y) = (-1 : ℂ) ^ m * ∏ i : Fin m, (y - f i) := by
      have : ∀ i : Fin m, f i - y = (-1 : ℂ) * (y - f i) := fun i ↦ by ring
      simp_rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have h2 : ∏ i : Fin m, (y - f i) = ∏ a ∈ Ω.erase y, (y - a) := by
      rw [hΩ_erase_y, Finset.prod_image (fun a _ b _ h ↦ hfinj h)]
    rw [h1, h2, prod_erase_root_sub hζ hyΩ y]
    have ht : ∀ k ∈ Finset.range (m + 1), y ^ k * y ^ (m - k) = y ^ m := fun k hk ↦ by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hden2 : ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, (f i - f j) =
      (-1 : ℂ) ^ (m * (m - 1) / 2) * ΔE ^ 2 := by
    have hsplit (i : Fin m) :
        ∏ j ∈ Finset.univ.erase i, (f i - f j) =
          (∏ j ∈ Finset.Ioi i, (f i - f j)) * ∏ j ∈ Finset.Iio i, (f i - f j) := by
      rw [← Finset.prod_union]
      · congr 1; ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio]
        exact ne_iff_lt_or_gt.trans or_comm
      · rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj1 hj2
        exact lt_asymm hj1 hj2
    simp_rw [hsplit, Finset.prod_mul_distrib]
    have hcomm : ∏ i : Fin m, ∏ j ∈ Finset.Iio i, (f i - f j) =
        (-1 : ℂ) ^ (m * (m - 1) / 2) * ΔE := by
      have hswap : ∏ i : Fin m, ∏ j ∈ Finset.Iio i, (f i - f j) =
          ∏ j : Fin m, ∏ i ∈ Finset.Ioi j, (f i - f j) := by
        apply Finset.prod_comm'; simp
      rw [hswap]
      have hneg : ∀ j : Fin m, ∏ i ∈ Finset.Ioi j, (f i - f j) =
          ∏ i ∈ Finset.Ioi j, ((-1 : ℂ) * (f j - f i)) := fun j ↦
        Finset.prod_congr rfl fun i _ ↦ by ring
      simp_rw [hneg]
      rw [Finset.prod_sigma' Finset.univ (fun j : Fin m ↦ Finset.Ioi j)
          (fun j i ↦ (-1 : ℂ) * (f j - f i)), Finset.prod_mul_distrib, Finset.prod_const,
        ← Finset.prod_sigma' Finset.univ (fun j : Fin m ↦ Finset.Ioi j) (fun j i ↦ f j - f i)]
      have hcard_half : #(Finset.univ.sigma fun i : Fin m ↦ Finset.Ioi i) = m * (m - 1) / 2 := by
        have := card_sigma_Ioi_fin m; omega
      rw [hcard_half]
    rw [hcomm]; ring
  rw [hden_split, hden1, hden2]

private theorem prod_erase_two_roots {m : ℕ} (hm : 2 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (m + 1)) {y z x : ℂ}
    (hyΩ : y ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val)
    (hzΩ : z ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val)
    (hxΩ : x ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val)
    (hzy : z ≠ y) :
    let Ω : Finset ℂ := Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val
    let u : ℂ := y⁻¹ * z
    let v : ℂ := y⁻¹ * x
    (∏ a ∈ (Ω.erase y).erase z, (z - a) = ((m + 1 : ℕ) : ℂ) * z ^ m / (z - y)) ∧
    (∏ a ∈ (Ω.erase y).erase z, (z + x - a) = y ^ (m - 1) * geomSum (m + 1) (u + v) / v) ∧
    (∏ a ∈ (Ω.erase y).erase z, (-y - x - a) =
      y ^ (m - 1) * (∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v)) := by
  intro Ω u v
  have hnorm1 (a : ℂ) (ha : a ∈ Ω) : ‖a‖ = 1 := by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
    rw [norm_pow, hζ.norm'_eq_one (Nat.succ_ne_zero m), one_pow]
  have hne0 (a : ℂ) (ha : a ∈ Ω) : a ≠ 0 := by
    intro h0; have := hnorm1 a ha; rw [h0, norm_zero] at this; norm_num at this
  have hy0 : y ≠ 0 := hne0 y hyΩ
  have hx0 : x ≠ 0 := hne0 x hxΩ
  have hzu : z = y * u := (mul_inv_cancel_left₀ hy0 z).symm
  have hxv : x = y * v := (mul_inv_cancel_left₀ hy0 x).symm
  have hv0 : v ≠ 0 := by intro h0; rw [h0, mul_zero] at hxv; exact hx0 hxv
  have hnorm_v : ‖v‖ = 1 := by
    rw [show v = y⁻¹ * x from rfl, norm_mul, norm_inv, hnorm1 y hyΩ, hnorm1 x hxΩ]; norm_num
  have hv2 : (-2 : ℂ) - v ≠ 0 := by
    intro h0; have hv_eq : v = -2 := by linear_combination -h0
    rw [hv_eq] at hnorm_v; norm_num at hnorm_v
  have hyp : y ^ m = y * y ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · have h2 : (Ω.erase y).erase z = (Ω.erase z).erase y := Finset.erase_right_comm
    have hy_in_z : y ∈ Ω.erase z := Finset.mem_erase.mpr ⟨hzy.symm, hyΩ⟩
    have h3 : (z - y) * ∏ a ∈ (Ω.erase z).erase y, (z - a) = ∏ a ∈ Ω.erase z, (z - a) :=
      Finset.mul_prod_erase (Ω.erase z) (fun a ↦ z - a) hy_in_z
    have h4 : ∏ a ∈ Ω.erase z, (z - a) = ((m + 1 : ℕ) : ℂ) * z ^ m := by
      rw [prod_erase_root_sub hζ hzΩ z]
      have ht : ∀ k ∈ Finset.range (m + 1), z ^ k * z ^ (m - k) = z ^ m := fun k hk ↦ by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h2, eq_div_iff (sub_ne_zero.mpr hzy), mul_comm, h3, h4]
  · have hz_in_y : z ∈ Ω.erase y := Finset.mem_erase.mpr ⟨hzy, hzΩ⟩
    have h2 : x * ∏ a ∈ (Ω.erase y).erase z, (z + x - a) = ∏ a ∈ Ω.erase y, (z + x - a) := by
      simpa [show z + x - z = x by ring] using
        Finset.mul_prod_erase (Ω.erase y) (fun a ↦ z + x - a) hz_in_y
    have h3 : ∏ a ∈ Ω.erase y, (z + x - a) = y ^ m * geomSum (m + 1) (u + v) := by
      rw [prod_erase_root_sub hζ hyΩ (z + x), geomSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [hzu, hxv, ← mul_add, mul_pow, mul_right_comm, ← pow_add, show k + (m - k) = m by omega]
    rw [eq_div_iff hv0]
    have hmul : y * v * ∏ a ∈ (Ω.erase y).erase z, (z + x - a) =
        y ^ m * geomSum (m + 1) (u + v) := by rw [← hxv, h2, h3]
    rw [hyp] at hmul
    apply mul_left_cancel₀ hy0
    linear_combination hmul
  · have h2 : (Ω.erase y).erase z = (Ω.erase z).erase y := Finset.erase_right_comm
    have hy_in_z : y ∈ Ω.erase z := Finset.mem_erase.mpr ⟨hzy.symm, hyΩ⟩
    have h3 : (-y - x - y) * ∏ a ∈ (Ω.erase z).erase y, (-y - x - a) =
        ∏ a ∈ Ω.erase z, (-y - x - a) :=
      Finset.mul_prod_erase (Ω.erase z) (fun a ↦ -y - x - a) hy_in_z
    have h4 : ∏ a ∈ Ω.erase z, (-y - x - a) =
        y ^ m * ∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j := by
      rw [prod_erase_root_sub hζ hzΩ (-y - x), Finset.mul_sum, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub1 : m + 1 - 1 - j = m - j := by omega
      have hsub2 : m - (m - j) = j := by omega
      rw [hsub1, hsub2, hzu, hxv, show -y - y * v = y * (-1 - v) by ring, mul_pow, mul_pow]
      have hpowy : y ^ (m - j) * y ^ j = y ^ m := by rw [← pow_add, Nat.sub_add_cancel hj']
      linear_combination (-1 - v) ^ (m - j) * u ^ j * hpowy
    rw [h2, eq_div_iff hv2]
    have hmul : y * (-2 - v) * ∏ a ∈ (Ω.erase z).erase y, (-y - x - a) =
        y * (y ^ (m - 1) * ∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) := by
      have hleft : y * (-2 - v) = -y - x - y := by rw [hxv]; ring
      rw [hleft, h3, h4, hyp, mul_assoc]
    apply mul_left_cancel₀ hy0
    linear_combination hmul

private theorem erase_eq_image_of_inj {m : ℕ} {Ω : Finset ℂ} (hΩcard : #Ω = m + 1)
    {f : Fin m → ℂ} (hfΩ : ∀ i, f i ∈ Ω) (hfinj : Function.Injective f)
    {y : ℂ} (hyΩ : y ∈ Ω) (hy_not : y ∉ Finset.univ.image f) :
    Ω.erase y = Finset.univ.image f := by
  have hsub : Finset.univ.image f ⊆ Ω := Finset.image_subset_iff.mpr fun i _ ↦ hfΩ i
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro a ha
    obtain ⟨hay, haΩ⟩ := Finset.mem_erase.mp ha
    by_contra hnot
    have hcard_sdiff : #(Ω \ Finset.univ.image f) = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have h2 : #(Finset.univ.image f) = m := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hy_in : y ∈ Ω \ Finset.univ.image f := Finset.mem_sdiff.mpr ⟨hyΩ, hy_not⟩
    have ha_in : a ∈ Ω \ Finset.univ.image f := Finset.mem_sdiff.mpr ⟨haΩ, hnot⟩
    rw [hw, Finset.mem_singleton] at hy_in ha_in
    exact hay (ha_in.trans hy_in.symm)
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem hyΩ, hΩcard]
    omega

private theorem subdividedStarPoly_inj_term {m : ℕ} (hm : 2 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (m + 1)) {f : Fin m → ℂ}
    (hfΩ : ∀ i, f i ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val)
    (hfinj : Function.Injective f) {y : ℂ}
    (hyΩ : y ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val)
    (hy_not : y ∉ Finset.univ.image f) :
    let Ω : Finset ℂ := Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let u : ℂ := y⁻¹ * f i0
    let v : ℂ := y⁻¹ * f i1
    MvPolynomial.eval f (MvPolynomial.map (Int.castRingHom ℂ) (subdividedStarPoly m hm)) *
        (∏ i : Fin m, ∏ a ∈ Ω.erase (f i), (f i - a))⁻¹ =
      (-1 : ℂ) ^ (m * (m + 1) / 2) / ((m + 1 : ℕ) : ℂ) ^ 2 *
        ((u + 2 * v + 1) * u * (u - 1) * (geomSum (m + 1) (u + v) / v) *
          ((∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v))) := by
  classical
  intro Ω i0 i1 u v
  have hinj_pow : Function.Injective (fun k : Fin (m + 1) ↦ ζ ^ k.val) := by
    intro a b h
    exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) h)
  have hΩcard : #Ω = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj_pow, Finset.card_univ, Fintype.card_fin]
  have hΩsum : ∑ a ∈ Ω, a = 0 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj_pow h),
      Fin.sum_univ_eq_sum_range (fun k ↦ ζ ^ k) (m + 1)]
    exact hζ.geom_sum_eq_zero (by omega)
  have hpow1 (a : ℂ) (ha : a ∈ Ω) : a ^ (m + 1) = 1 := by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hnorm1 (a : ℂ) (ha : a ∈ Ω) : ‖a‖ = 1 := by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha
    rw [norm_pow, hζ.norm'_eq_one (Nat.succ_ne_zero m), one_pow]
  have hne0 (a : ℂ) (ha : a ∈ Ω) : a ≠ 0 := by
    intro h0; have := hnorm1 a ha; rw [h0, norm_zero] at this; norm_num at this
  have hΩ_erase_y : Ω.erase y = Finset.univ.image f :=
    erase_eq_image_of_inj hΩcard hfΩ hfinj hyΩ hy_not
  have hsum_f : ∑ k : Fin m, f k = -y := by
    have h1 : ∑ a ∈ Ω.erase y, a = ∑ k : Fin m, f k := by
      rw [hΩ_erase_y, Finset.sum_image (fun a _ b _ h ↦ hfinj h)]
    have h2 : y + ∑ a ∈ Ω.erase y, a = ∑ a ∈ Ω, a := Finset.add_sum_erase Ω id hyΩ
    rw [hΩsum, h1] at h2
    linear_combination h2
  have hIoi_img : (Finset.Ioi i0).image f = (Ω.erase y).erase (f i0) := by
    ext a
    constructor
    · intro ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      have hj0 : j ≠ i0 := (Finset.mem_Ioi.mp hj).ne'
      exact Finset.mem_erase.mpr ⟨hfinj.ne hj0,
        hΩ_erase_y ▸ Finset.mem_image_of_mem f (Finset.mem_univ j)⟩
    · intro ha
      obtain ⟨ha0, hay⟩ := Finset.mem_erase.mp ha
      rw [hΩ_erase_y] at hay
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hay
      have hj0 : i0 < j := by
        have hne : j ≠ i0 := fun h ↦ ha0 (congrArg f h)
        change (0 : ℕ) < j.val
        have : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        omega
      exact Finset.mem_image.mpr ⟨j, Finset.mem_Ioi.mpr hj0, rfl⟩
  let z : ℂ := f i0
  let x : ℂ := f i1
  have hzΩ : z ∈ Ω := hfΩ i0
  have hxΩ : x ∈ Ω := hfΩ i1
  have hy0 : y ≠ 0 := hne0 y hyΩ
  have hz0 : z ≠ 0 := hne0 z hzΩ
  have hx0 : x ≠ 0 := hne0 x hxΩ
  have hzy : z ≠ y := fun h ↦ hy_not (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ i0))
  have hzu : z = y * u := (mul_inv_cancel_left₀ hy0 z).symm
  have hxv : x = y * v := (mul_inv_cancel_left₀ hy0 x).symm
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hxv; exact hx0 hxv
  have hnorm_v : ‖v‖ = 1 := by
    rw [show v = y⁻¹ * x from rfl, norm_mul, norm_inv, hnorm1 y hyΩ, hnorm1 x hxΩ]
    norm_num
  have hv2 : (-2 : ℂ) - v ≠ 0 := by
    intro h0
    have hv_eq : v = -2 := by linear_combination -h0
    rw [hv_eq] at hnorm_v
    norm_num at hnorm_v
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  obtain ⟨hpz_Ω, hps0_Ω, hps1_Ω⟩ := prod_erase_two_roots hm hζ hyΩ hzΩ hxΩ hzy
  have hprod_z : ∏ j ∈ Finset.Ioi i0, (z - f j) = ((m + 1 : ℕ) : ℂ) * z ^ m / (z - y) := by
    rw [← hpz_Ω, ← hIoi_img, Finset.prod_image (fun a _ b _ h ↦ hfinj h)]
  have hprod_s0 :
      ∏ j ∈ Finset.Ioi i0, (z + x - f j) = y ^ (m - 1) * geomSum (m + 1) (u + v) / v := by
    rw [← hps0_Ω, ← hIoi_img, Finset.prod_image (fun a _ b _ h ↦ hfinj h)]
  have hprod_s1 :
      ∏ j ∈ Finset.Ioi i0, (-y - x - f j) =
        y ^ (m - 1) * (∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v) := by
    rw [← hps1_Ω, ← hIoi_img, Finset.prod_image (fun a _ b _ h ↦ hfinj h)]
  -- Evaluate `subdividedStarPoly` and factor out `Δ_E^2` just like in `starPoly_inj_term`.
  let ΔE : ℂ := ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (f i - f j)
  have hΔE_split : ΔE =
      (∏ j ∈ Finset.Ioi i0, (z - f j)) *
        (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (f i - f j)) := by
    have huniv : (Finset.univ : Finset (Fin m)) = insert i0 (Finset.Ioi i0) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioi, true_iff]
      by_cases hj : j = i0
      · exact Or.inl hj
      · exact Or.inr (show (0 : ℕ) < j.val by
          have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
          omega)
    have hnot : i0 ∉ Finset.Ioi i0 := Finset.notMem_Ioi_self
    dsimp only [ΔE]
    rw [huniv, Finset.prod_insert hnot]
  have hΔE_ne : ΔE ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hfinj.ne (Finset.mem_Ioi.mp hj).ne)
  have heval_P :
      MvPolynomial.eval f (MvPolynomial.map (Int.castRingHom ℂ) (subdividedStarPoly m hm)) *
          (∏ j ∈ Finset.Ioi i0, (z - f j)) =
        ΔE ^ 2 * ((z + x - (-y - x)) *
          (∏ j ∈ Finset.Ioi i0, (z + x - f j)) *
          (∏ j ∈ Finset.Ioi i0, (-y - x - f j))) := by
    have hpe :
        MvPolynomial.eval f (MvPolynomial.map (Int.castRingHom ℂ) (subdividedStarPoly m hm)) =
          ΔE * ((z + x - (-y - x)) *
            (∏ j ∈ Finset.Ioi i0, (z + x - f j)) *
            (∏ j ∈ Finset.Ioi i0, (-y - x - f j)) *
            (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (f i - f j))) := by
      simp [subdividedStarPoly, ΔE, z, x, i0, i1, hsum_f, map_mul, map_prod, map_sub, map_add,
        map_sum, MvPolynomial.eval_X]
    rw [hpe]
    linear_combination
      ΔE * (z + x - (-y - x)) * (∏ j ∈ Finset.Ioi i0, (z + x - f j)) *
        (∏ j ∈ Finset.Ioi i0, (-y - x - f j)) * hΔE_split.symm
  have hden := prod_erase_roots_factor hζ hfΩ hfinj hyΩ hy_not hΩ_erase_y
  have hsign_exp : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
    have h2 : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
      have := card_sigma_Ioi_fin m; omega
    have h2' : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
      obtain ⟨k, hk⟩ := Nat.even_mul_succ_self m; omega
    have hsum : 2 * m + m * (m - 1) = m * (m + 1) := by
      rcases m with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]; ring
    omega
  have hpow_sign : ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m * (m - 1) / 2))⁻¹ =
      (-1 : ℂ) ^ (m * (m + 1) / 2) := by
    rw [← pow_add, hsign_exp, ← inv_pow, inv_neg, inv_one]
  have hpz_ne : ∏ j ∈ Finset.Ioi i0, (z - f j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hfinj.ne (Finset.mem_Ioi.mp hj).ne)
  have hpe_div :
      MvPolynomial.eval f (MvPolynomial.map (Int.castRingHom ℂ) (subdividedStarPoly m hm)) =
        ΔE ^ 2 * ((z + x - (-y - x)) *
          (∏ j ∈ Finset.Ioi i0, (z + x - f j)) *
          (∏ j ∈ Finset.Ioi i0, (-y - x - f j))) /
        (∏ j ∈ Finset.Ioi i0, (z - f j)) :=
    (eq_div_iff hpz_ne).mpr heval_P
  rw [hpe_div, hden, hprod_z, hprod_s0, hprod_s1]
  have hzm : z ^ m = z⁻¹ := by
    apply mul_left_cancel₀ hz0
    rw [← pow_succ', hpow1 z hzΩ, mul_inv_cancel₀ hz0]
  have hdiff : z + x - (-y - x) = y * (u + 2 * v + 1) := by rw [hzu, hxv]; ring
  have hzy_u : z - y = y * (u - 1) := by rw [hzu]; ring
  have hy_comb : y * (y ^ (m - 1) * y ^ (m - 1)) * (y * y) = y ^ m * y ^ (m + 1) := by
    have h1 : y ^ (m - 1) * y = y ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have h2 : y ^ (m - 1) * y * y = y ^ (m + 1) := by
      rw [h1, ← pow_succ]
    linear_combination y ^ (m - 1) * y * y * h1 + y ^ m * h2
  have hyp1 : y ^ (m + 1) = 1 := hpow1 y hyΩ
  have hzm_ne : z ^ m ≠ 0 := pow_ne_zero m hz0
  have hym_ne : y ^ m ≠ 0 := pow_ne_zero m hy0
  have hΔE2_ne : ΔE ^ 2 ≠ 0 := pow_ne_zero 2 hΔE_ne
  have hzy_ne : z - y ≠ 0 := sub_ne_zero.mpr hzy
  have hzm_eq : (z ^ m)⁻¹ = y * u := by rw [hzm, inv_inv, hzu]
  rw [hdiff]
  have hstep :
      (ΔE ^ 2 * (y * (u + 2 * v + 1) * (y ^ (m - 1) * geomSum (m + 1) (u + v) / v) *
          (y ^ (m - 1) * (∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v))) /
        (((m + 1 : ℕ) : ℂ) * z ^ m / (z - y))) *
        ((-1 : ℂ) ^ m * (((m + 1 : ℕ) : ℂ) * y ^ m) * ((-1 : ℂ) ^ (m * (m - 1) / 2) * ΔE ^ 2))⁻¹ =
      ((-1 : ℂ) ^ m * (-1 : ℂ) ^ (m * (m - 1) / 2))⁻¹ / ((m + 1 : ℕ) : ℂ) ^ 2 *
        ((y * y ^ (m - 1) * y ^ (m - 1) * (z - y) * (z ^ m)⁻¹ / y ^ m) *
          ((u + 2 * v + 1) * (geomSum (m + 1) (u + v) / v) *
            ((∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v)))) := by
    field_simp [hΔE2_ne, hym_ne, hm1_ne, hzm_ne, hzy_ne, hv0, hv2]
  rw [hstep, hpow_sign, hzy_u, hzm_eq]
  have hy_fac : y * y ^ (m - 1) * y ^ (m - 1) * (y * (u - 1)) * (y * u) / y ^ m = u * (u - 1) := by
    rw [div_eq_iff hym_ne]
    calc y * y ^ (m - 1) * y ^ (m - 1) * (y * (u - 1)) * (y * u)
        = (y * (y ^ (m - 1) * y ^ (m - 1)) * (y * y)) * (u * (u - 1)) := by ring
      _ = (y ^ m * y ^ (m + 1)) * (u * (u - 1)) := by rw [hy_comb]
      _ = u * (u - 1) * y ^ m := by rw [hyp1, mul_one, mul_comm]
  rw [hy_fac]
  ring

private theorem subdividedStarPoly_totalDegree (m : ℕ) (hm : 2 ≤ m) :
    (MvPolynomial.map (Int.castRingHom ℂ) (subdividedStarPoly m hm)).totalDegree ≤
      ∑ _i : Fin m, m := by
  let Pℂ : MvPolynomial (Fin m) ℂ := MvPolynomial.map (Int.castRingHom ℂ) (subdividedStarPoly m hm)
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let s0 : MvPolynomial (Fin m) ℂ := X i0 + X i1
  let s1 : MvPolynomial (Fin m) ℂ := (∑ k : Fin m, X k) - X i1
  have hs0 : s0.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X]))
  have hs1 : s1.totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (totalDegree_sum_le_one _ _ fun _ _ ↦ by simp [MvPolynomial.totalDegree_X])
        (by simp [MvPolynomial.totalDegree_X]))
  have hsub1 (p q : MvPolynomial (Fin m) ℂ) (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
      (p - q).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hp hq)
  have hIoi_card : #(Finset.Ioi i0) = m - 1 := by
    have h : Finset.Ioi i0 = (Finset.univ : Finset (Fin m)).erase i0 := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hlt; exact hlt.ne'
      · intro hne
        change (0 : ℕ) < j.val
        have : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        omega
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
  have hdeg1 :
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin m) ℂ)).totalDegree ≤
        #(Finset.univ.sigma fun i : Fin m ↦ Finset.Ioi i) := by
    rw [Finset.prod_sigma']
    exact totalDegree_prod_le_card _ _ fun p _ ↦
      hsub1 _ _ (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X])
  have hdeg2 : (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i,
      (X i - X j : MvPolynomial (Fin m) ℂ)).totalDegree ≤
      #((Finset.Ioi i0).sigma fun i : Fin m ↦ Finset.Ioi i) := by
    rw [Finset.prod_sigma']
    exact totalDegree_prod_le_card _ _ fun p _ ↦
      hsub1 _ _ (by simp [MvPolynomial.totalDegree_X]) (by simp [MvPolynomial.totalDegree_X])
  have hsig_sub : #((Finset.Ioi i0).sigma fun i : Fin m ↦ Finset.Ioi i) + (m - 1) =
      #(Finset.univ.sigma fun i : Fin m ↦ Finset.Ioi i) := by
    rw [Finset.card_sigma, Finset.card_sigma]
    have huniv : (Finset.univ : Finset (Fin m)) = insert i0 (Finset.Ioi i0) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioi, true_iff]
      by_cases hj : j = i0
      · exact Or.inl hj
      · exact Or.inr (show (0 : ℕ) < j.val by
          have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); omega)
    rw [huniv, Finset.sum_insert Finset.notMem_Ioi_self, hIoi_card, add_comm]
  have hdeg_s0 : (∏ j ∈ Finset.Ioi i0, (s0 - X j)).totalDegree ≤ m - 1 := by
    rw [← hIoi_card]
    exact totalDegree_prod_le_card _ _ fun _ _ ↦
      hsub1 _ _ hs0 (by simp [MvPolynomial.totalDegree_X])
  have hdeg_s1 : (∏ j ∈ Finset.Ioi i0, (s1 - X j)).totalDegree ≤ m - 1 := by
    rw [← hIoi_card]
    exact totalDegree_prod_le_card _ _ fun _ _ ↦
      hsub1 _ _ hs1 (by simp [MvPolynomial.totalDegree_X])
  have hPeq : Pℂ =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin m) ℂ)) *
        ((s0 - s1) * (∏ j ∈ Finset.Ioi i0, (s0 - X j)) *
          (∏ j ∈ Finset.Ioi i0, (s1 - X j)) *
          (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (X i - X j))) := by
    simp [Pℂ, subdividedStarPoly, s0, s1, i0, i1, map_mul, map_prod, map_sub, map_add,
      map_sum, map_X]
  have hIcard := card_sigma_Ioi_fin m
  change Pℂ.totalDegree ≤ _
  rw [hPeq]
  have h1 := MvPolynomial.totalDegree_mul
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin m) ℂ))
    ((s0 - s1) * (∏ j ∈ Finset.Ioi i0, (s0 - X j)) * (∏ j ∈ Finset.Ioi i0, (s1 - X j)) *
      (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (X i - X j)))
  have h2 := MvPolynomial.totalDegree_mul
    ((s0 - s1) * (∏ j ∈ Finset.Ioi i0, (s0 - X j)) * (∏ j ∈ Finset.Ioi i0, (s1 - X j)))
    (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (X i - X j))
  have h3 := MvPolynomial.totalDegree_mul
    ((s0 - s1) * (∏ j ∈ Finset.Ioi i0, (s0 - X j)))
    (∏ j ∈ Finset.Ioi i0, (s1 - X j))
  have h4 := MvPolynomial.totalDegree_mul (s0 - s1) (∏ j ∈ Finset.Ioi i0, (s0 - X j))
  have h5 := hsub1 s0 s1 hs0 hs1
  have hsum_m : ∑ _i : Fin m, m = m * m := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have harith : m * (m - 1) + m = m * m := by
    rcases m with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; ring
  rw [hsum_m]
  omega

private theorem card_subdividedStar_fiber {m : ℕ} (hm : 2 ≤ m) {Ω : Finset ℂ}
    (hΩcard : #Ω = m + 1) {y' u' v' : ℂ} (hy'Ω : y' ∈ Ω) (hy'0 : y' ≠ 0)
    (hyu_mem : y' * u' ∈ Ω.erase y') (hyv_mem : y' * v' ∈ (Ω.erase y').erase (y' * u')) :
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let Ginj := (Fintype.piFinset fun _ : Fin m ↦ Ω).filter Function.Injective
    let key : (Fin m → ℂ) → ℂ × ℂ × ℂ := fun f ↦
      let y := ∑ a ∈ Ω \ Finset.univ.image f, a
      (y, y⁻¹ * f i0, y⁻¹ * f i1)
    #(Ginj.filter (fun f ↦ key f = (y', u', v'))) = (m - 2).factorial := by
  classical
  intro i0 i1 Ginj key
  let rem : Finset ℂ := ((Ω.erase y').erase (y' * u')).erase (y' * v')
  have hrem_card : #rem = m - 2 := by
    dsimp only [rem]
    rw [Finset.card_erase_of_mem hyv_mem, Finset.card_erase_of_mem hyu_mem,
      Finset.card_erase_of_mem hy'Ω, hΩcard]
    omega
  have hbij : #(Ginj.filter (fun f ↦ key f = (y', u', v'))) =
      Fintype.card (Fin (m - 2) ↪ rem) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun f hf ↦ ⟨fun k ↦ ⟨f ⟨k.val + 2, by omega⟩, by
        obtain ⟨hfGinj, hkf⟩ := Finset.mem_filter.mp hf
        obtain ⟨hfG, hfinj⟩ := Finset.mem_filter.mp hfGinj
        have hfΩ : ∀ i, f i ∈ Ω := Fintype.mem_piFinset.mp hfG
        have hsub : Finset.univ.image f ⊆ Ω := Finset.image_subset_iff.mpr fun i _ ↦ hfΩ i
        have hcard_sdiff : #(Ω \ Finset.univ.image f) = 1 := by
          have h1 := Finset.card_sdiff_add_card_eq_card hsub
          have h2 : #(Finset.univ.image f) = m := by
            rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
        have hy0_mem : y0 ∈ Ω \ Finset.univ.image f := hy0_eq ▸ Finset.mem_singleton_self y0
        have hy0_sum : ∑ a ∈ Ω \ Finset.univ.image f, a = y0 := by
          rw [hy0_eq, Finset.sum_singleton]
        simp only [key, hy0_sum, Prod.mk.injEq] at hkf
        rcases hkf with ⟨rfl, hu_eq, hv_eq⟩
        have hf0 : f i0 = y0 * u' := by rw [← hu_eq, mul_inv_cancel_left₀ hy'0]
        have hf1 : f i1 = y0 * v' := by rw [← hv_eq, mul_inv_cancel_left₀ hy'0]
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_,
          Finset.mem_erase.mpr ⟨?_, hfΩ _⟩⟩⟩
        · rw [← hf1]; exact hfinj.ne (by simp [i1, Fin.ext_iff])
        · rw [← hf0]; exact hfinj.ne (by simp [i0, Fin.ext_iff])
        · intro h; exact (Finset.mem_sdiff.mp hy0_mem).2
            (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))⟩,
        fun a b h ↦ by
          have hfGinj := (Finset.mem_filter.mp hf).1
          have hfinj := (Finset.mem_filter.mp hfGinj).2
          have hval := hfinj (congrArg Subtype.val h)
          exact Fin.ext (by simpa [Fin.ext_iff] using hval)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f hf g' hg' heq ↦ by
        have hkey_eq (h : Fin m → ℂ) (hh : h ∈ Ginj.filter (fun f ↦ key f = (y', u', v'))) :
            h i0 = y' * u' ∧ h i1 = y' * v' := by
          obtain ⟨hh1, hkh⟩ := Finset.mem_filter.mp hh
          obtain ⟨hhG, hhinj⟩ := Finset.mem_filter.mp hh1
          have hhΩ : ∀ i, h i ∈ Ω := Fintype.mem_piFinset.mp hhG
          have hsub : Finset.univ.image h ⊆ Ω := Finset.image_subset_iff.mpr fun i _ ↦ hhΩ i
          have hcard_sdiff : #(Ω \ Finset.univ.image h) = 1 := by
            have h1 := Finset.card_sdiff_add_card_eq_card hsub
            have h2 : #(Finset.univ.image h) = m := by
              rw [Finset.card_image_of_injective _ hhinj, Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
          have hy0_sum : ∑ a ∈ Ω \ Finset.univ.image h, a = y0 := by
            rw [hy0_eq, Finset.sum_singleton]
          simp only [key, hy0_sum, Prod.mk.injEq] at hkh
          rcases hkh with ⟨rfl, hu_eq, hv_eq⟩
          exact ⟨by rw [← hu_eq, mul_inv_cancel_left₀ hy'0],
            by rw [← hv_eq, mul_inv_cancel_left₀ hy'0]⟩
        obtain ⟨hf0, hf1⟩ := hkey_eq f hf
        obtain ⟨hg0, hg1⟩ := hkey_eq g' hg'
        funext i
        by_cases h0 : i.val = 0
        · have hi : i = i0 := Fin.ext h0
          rw [hi, hf0, hg0]
        · by_cases h1 : i.val = 1
          · have hi : i = i1 := Fin.ext h1
            rw [hi, hf1, hg1]
          · have hk : f ⟨i.val - 2 + 2, by omega⟩ = g' ⟨i.val - 2 + 2, by omega⟩ :=
              congrArg (fun e : Fin (m - 2) ↪ rem ↦ (e ⟨i.val - 2, by omega⟩).val) heq
            have hi_eq : (⟨i.val - 2 + 2, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            simpa [hi_eq] using hk)
      (fun e _ ↦ by
        let f : Fin m → ℂ := fun i ↦
          if h0 : i.val = 0 then y' * u'
          else if h1 : i.val = 1 then y' * v'
          else (e ⟨i.val - 2, by omega⟩).val
        have hfΩ : ∀ i, f i ∈ Ω := fun i ↦ by
          dsimp only [f]
          split_ifs
          · exact Finset.mem_of_mem_erase hyu_mem
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hyv_mem)
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase (e _).property))
        have hfinj : Function.Injective f := by
          intro a b hab
          dsimp only [f] at hab
          split_ifs at hab with ha0 hb0 hb1 ha1 hb0' hb1' hb0'' hb1''
          · exact Fin.ext (by omega)
          · exact absurd hab.symm (Finset.mem_erase.mp hyv_mem).1
          · exact absurd hab.symm (Finset.mem_erase.mp (Finset.mem_erase.mp (e _).property).2).1
          · exact absurd hab (Finset.mem_erase.mp hyv_mem).1
          · exact Fin.ext (by omega)
          · exact absurd hab.symm (Finset.mem_erase.mp (e _).property).1
          · exact absurd hab (Finset.mem_erase.mp (Finset.mem_erase.mp (e _).property).2).1
          · exact absurd hab (Finset.mem_erase.mp (e _).property).1
          · have h := e.injective (Subtype.ext hab)
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        have hy_not : y' ∉ Finset.univ.image f := by
          intro hmem
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
          dsimp only [f] at hi
          split_ifs at hi
          · exact (Finset.mem_erase.mp hyu_mem).1 hi
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hyv_mem).2).1 hi
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (e _).property).2).2).1 hi
        have hsdiff : Ω \ Finset.univ.image f = {y'} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hy'Ω, hy_not⟩, fun a ha ↦ ?_⟩
          have hsub : Finset.univ.image f ⊆ Ω := Finset.image_subset_iff.mpr fun i _ ↦ hfΩ i
          have hcard_sdiff : #(Ω \ Finset.univ.image f) = 1 := by
            have h1 := Finset.card_sdiff_add_card_eq_card hsub
            have h2 : #(Finset.univ.image f) = m := by
              rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
            omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_sdiff
          have h1 := Finset.mem_singleton.mp (hw ▸ ha)
          have h2 := Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨hy'Ω, hy_not⟩)
          exact h1.trans h2.symm
        have hkf : key f = (y', u', v') := by
          simp only [key, hsdiff, Finset.sum_singleton, Prod.mk.injEq, true_and]
          refine ⟨?_, ?_⟩
          · simp [f, i0, inv_mul_cancel_left₀ hy'0]
          · simp [f, i1, inv_mul_cancel_left₀ hy'0]
        refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr hfΩ, hfinj⟩, hkf⟩, ?_⟩
        ext k
        simp [f])
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, hrem_card, Fintype.card_fin,
    Nat.descFactorial_self]

private theorem roots_mul_mem {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1)) {a b : ℂ}
    (ha : a ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val)
    (hb : b ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val) :
    a * b ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
  refine Finset.mem_image.mpr ⟨⟨(j.val + k.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩,
    Finset.mem_univ _, ?_⟩
  dsimp only
  calc ζ ^ ((j.val + k.val) % (m + 1))
      = 1 * ζ ^ ((j.val + k.val) % (m + 1)) := (one_mul _).symm
    _ = (ζ ^ (m + 1)) ^ ((j.val + k.val) / (m + 1)) * ζ ^ ((j.val + k.val) % (m + 1)) := by
        rw [hζ.pow_eq_one, one_pow]
    _ = ζ ^ ((m + 1) * ((j.val + k.val) / (m + 1)) + (j.val + k.val) % (m + 1)) := by
        rw [← pow_mul, ← pow_add]
    _ = ζ ^ (j.val + k.val) := by rw [Nat.div_add_mod]
    _ = ζ ^ j.val * ζ ^ k.val := pow_add _ _ _

private theorem roots_inv_mem {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (m + 1)) {a : ℂ}
    (ha : a ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val) :
    a⁻¹ ∈ Finset.univ.image fun k : Fin (m + 1) ↦ ζ ^ k.val := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
  refine Finset.mem_image.mpr ⟨⟨(m + 1 - j.val) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩,
    Finset.mem_univ _, ?_⟩
  have hj : j.val < m + 1 := j.isLt
  have hmul : ζ ^ ((m + 1 - j.val) % (m + 1)) * ζ ^ j.val = 1 := by
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · rw [Nat.mod_eq_of_lt (by omega), ← pow_add, Nat.sub_add_cancel (by omega), hζ.pow_eq_one]
  exact eq_inv_of_mul_eq_one_left hmul

private theorem subdividedStarPoly_coeff (m : ℕ) (hm : 2 ≤ m) :
    (subdividedStarPoly m hm).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ m) =
      (-1 : ℤ) ^ (m * (m + 1) / 2) * ((m - 2).factorial : ℤ) * subdividedStarFactor (m + 1) := by
  classical
  apply Int.cast_injective (α := ℂ)
  let Pℂ : MvPolynomial (Fin m) ℂ := MvPolynomial.map (Int.castRingHom ℂ) (subdividedStarPoly m hm)
  have hmap_coeff :
      ((subdividedStarPoly m hm).coeff (Finsupp.equivFunOnFinite.symm fun _ ↦ m) : ℂ) =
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
  have h1Ω : (1 : ℂ) ∈ Ω := Finset.mem_image.mpr
    ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _, by simp only [pow_zero]⟩
  have hmul_mem (a b : ℂ) (ha : a ∈ Ω) (hb : b ∈ Ω) : a * b ∈ Ω := roots_mul_mem hζ ha hb
  have hinv_mem (a : ℂ) (ha : a ∈ Ω) : a⁻¹ ∈ Ω := roots_inv_mem hζ ha
  have hne0 (a : ℂ) (ha : a ∈ Ω) : a ≠ 0 := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ha
    exact pow_ne_zero _ (hζ.ne_zero (Nat.succ_ne_zero m))
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hdegP : Pℂ.totalDegree ≤ ∑ _i : Fin m, m := subdividedStarPoly_totalDegree m hm
  rw [mvPolynomial_coeff_eq_sum_eval Pℂ (fun _ ↦ m) (fun _ ↦ Ω) (fun _ ↦ hΩcard) hdegP]
  let G := Fintype.piFinset fun _ : Fin m ↦ Ω
  let Ginj := G.filter Function.Injective
  have hzero_noninj : ∀ f ∈ G, f ∉ Ginj →
      MvPolynomial.eval f Pℂ * (∏ i : Fin m, ∏ a ∈ Ω.erase (f i), (f i - a))⁻¹ = 0 := by
    intro f hf hni
    have hnotinj : ¬Function.Injective f := fun hi ↦ hni (Finset.mem_filter.mpr ⟨hf, hi⟩)
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hij, hne⟩ := hnotinj
    have hv0 : ∏ a : Fin m, ∏ b ∈ Finset.Ioi a, (f a - f b) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact Finset.prod_eq_zero (Finset.mem_univ i)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [hij, sub_self]))
      · exact Finset.prod_eq_zero (Finset.mem_univ j)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [hij, sub_self]))
    have hev : MvPolynomial.eval f Pℂ = 0 := by
      simp [Pℂ, subdividedStarPoly, map_mul, map_prod, map_sub, map_add, map_sum,
        MvPolynomial.eval_X, hv0]
    rw [hev, zero_mul]
  change ∑ f ∈ G, MvPolynomial.eval f Pℂ * (∏ i : Fin m, ∏ a ∈ Ω.erase (f i), (f i - a))⁻¹ = _
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_noninj]
  -- Partition `Ginj` by `(y, u, v)` (`y` omitted root, `u = y⁻¹ * f 0`, `v = y⁻¹ * f 1`).
  let T : Finset (ℂ × ℂ × ℂ) :=
    Ω.biUnion fun y ↦ (Ω.erase 1).biUnion fun u ↦ ((Ω.erase 1).erase u).image fun v ↦ (y, u, v)
  let key : (Fin m → ℂ) → ℂ × ℂ × ℂ := fun f ↦
    let y := ∑ a ∈ Ω \ Finset.univ.image f, a
    (y, y⁻¹ * f i0, y⁻¹ * f i1)
  have hmaps : ∀ f ∈ Ginj, key f ∈ T := by
    intro f hf
    obtain ⟨hfG, hfinj⟩ := Finset.mem_filter.mp hf
    have hfΩ : ∀ i, f i ∈ Ω := Fintype.mem_piFinset.mp hfG
    have hsub : Finset.univ.image f ⊆ Ω := Finset.image_subset_iff.mpr fun i _ ↦ hfΩ i
    have hcard_sdiff : #(Ω \ Finset.univ.image f) = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      have h2 : #(Finset.univ.image f) = m := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hyΩ : y ∈ Ω := (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).1
    have hy_not : y ∉ Finset.univ.image f :=
      (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).2
    have hkey_y : ∑ a ∈ Ω \ Finset.univ.image f, a = y := by rw [hy_eq, Finset.sum_singleton]
    have hy0 : y ≠ 0 := hne0 y hyΩ
    have huΩ : y⁻¹ * f i0 ∈ Ω := hmul_mem _ _ (hinv_mem y hyΩ) (hfΩ i0)
    have hvΩ : y⁻¹ * f i1 ∈ Ω := hmul_mem _ _ (hinv_mem y hyΩ) (hfΩ i1)
    have hu1 : y⁻¹ * f i0 ≠ 1 := by
      intro h1
      have : f i0 = y := by rw [← mul_inv_cancel_left₀ hy0 (f i0), h1, mul_one]
      exact hy_not (this ▸ Finset.mem_image_of_mem f (Finset.mem_univ i0))
    have hv1 : y⁻¹ * f i1 ≠ 1 := by
      intro h1
      have : f i1 = y := by rw [← mul_inv_cancel_left₀ hy0 (f i1), h1, mul_one]
      exact hy_not (this ▸ Finset.mem_image_of_mem f (Finset.mem_univ i1))
    have hvu : y⁻¹ * f i1 ≠ y⁻¹ * f i0 := by
      intro h
      have hfi : f i1 = f i0 := mul_left_cancel₀ (inv_ne_zero hy0) h
      have h01 : i1 = i0 := hfinj hfi
      have := congrArg Fin.val h01
      simp [i0, i1] at this
    simp only [key, hkey_y, T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase]
    exact ⟨y, hyΩ, y⁻¹ * f i0, ⟨hu1, huΩ⟩, y⁻¹ * f i1, ⟨hvu, hv1, hvΩ⟩, rfl⟩
  let g : ℂ → ℂ → ℂ := fun u v ↦
    (-1 : ℂ) ^ (m * (m + 1) / 2) / ((m + 1 : ℕ) : ℂ) ^ 2 *
      ((u + 2 * v + 1) * u * (u - 1) * (geomSum (m + 1) (u + v) / v) *
        ((∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber (p : ℂ × ℂ × ℂ) (hp : p ∈ T) :
      ∑ f ∈ Ginj.filter (fun f ↦ key f = p),
          MvPolynomial.eval f Pℂ * (∏ i : Fin m, ∏ a ∈ Ω.erase (f i), (f i - a))⁻¹ =
        ((m - 2).factorial : ℂ) * g p.2.1 p.2.2 := by
    rcases p with ⟨y, u, v⟩
    simp only [T, Finset.mem_biUnion, Finset.mem_image, Finset.mem_erase, Prod.mk.injEq] at hp
    obtain ⟨y', hy'Ω, u', ⟨hu'1, hu'Ω⟩, v', ⟨hv'u', hv'1, hv'Ω⟩, rfl, rfl, rfl⟩ := hp
    have hconst : ∀ f ∈ Ginj.filter (fun f ↦ key f = (y', u', v')),
        MvPolynomial.eval f Pℂ * (∏ i : Fin m, ∏ a ∈ Ω.erase (f i), (f i - a))⁻¹ = g u' v' := by
      intro f hf
      obtain ⟨hfGinj, hkf⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfG, hfinj⟩ := Finset.mem_filter.mp hfGinj
      have hfΩ : ∀ i, f i ∈ Ω := Fintype.mem_piFinset.mp hfG
      have hsub : Finset.univ.image f ⊆ Ω := Finset.image_subset_iff.mpr fun i _ ↦ hfΩ i
      have hcard_sdiff : #(Ω \ Finset.univ.image f) = 1 := by
        have h1 := Finset.card_sdiff_add_card_eq_card hsub
        have h2 : #(Finset.univ.image f) = m := by
          rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hy0_mem : y0 ∈ Ω \ Finset.univ.image f := hy0_eq ▸ Finset.mem_singleton_self y0
      have hy0_sum : ∑ a ∈ Ω \ Finset.univ.image f, a = y0 := by
        rw [hy0_eq, Finset.sum_singleton]
      simp only [key, hy0_sum, Prod.mk.injEq] at hkf
      rcases hkf with ⟨rfl, hu_eq, hv_eq⟩
      have hterm := subdividedStarPoly_inj_term hm hζ hfΩ hfinj
        (Finset.mem_sdiff.mp hy0_mem).1 (Finset.mem_sdiff.mp hy0_mem).2
      simpa [Pℂ, g, i0, i1, hu_eq, hv_eq] using hterm
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hy'0 : y' ≠ 0 := hne0 y' hy'Ω
    have hyu_mem : y' * u' ∈ Ω.erase y' :=
      Finset.mem_erase.mpr ⟨fun h ↦ hu'1 (mul_left_cancel₀ hy'0 (by simpa using h)),
        hmul_mem _ _ hy'Ω hu'Ω⟩
    have hyv_mem : y' * v' ∈ (Ω.erase y').erase (y' * u') :=
      Finset.mem_erase.mpr ⟨fun h ↦ hv'u' (mul_left_cancel₀ hy'0 h),
        Finset.mem_erase.mpr ⟨fun h ↦ hv'1 (mul_left_cancel₀ hy'0 (by simpa using h)),
          hmul_mem _ _ hy'Ω hv'Ω⟩⟩
    exact_mod_cast card_subdividedStar_fiber hm hΩcard hy'Ω hy'0 hyu_mem hyv_mem
  rw [Finset.sum_congr rfl hfiber]
  -- Expand the sum over `T` into triple nested sums over `y`, `u`, `v`.
  have hT_sum :
      ∑ p ∈ T, ((m - 2).factorial : ℂ) * g p.2.1 p.2.2 =
        ∑ y ∈ Ω, ∑ u ∈ Ω.erase 1, ∑ v ∈ (Ω.erase 1).erase u,
          ((m - 2).factorial : ℂ) * g u v := by
    dsimp only [T]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_image (fun v₁ _ v₂ _ h ↦ by simpa using h)]
      · intro u₁ _ u₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨v₂, -, h⟩ := Finset.mem_image.mp hp2
        exact hne (Prod.mk.inj (Prod.mk.inj h.symm).2).1
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨u₁, -, hp1'⟩ := Finset.mem_biUnion.mp hp1
      obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp hp1'
      obtain ⟨u₂, -, hp2'⟩ := Finset.mem_biUnion.mp hp2
      obtain ⟨v₂, -, h⟩ := Finset.mem_image.mp hp2'
      exact hne (Prod.mk.inj h.symm).1
  rw [hT_sum, Finset.sum_const, hΩcard, nsmul_eq_mul]
  have hpull :
      ∑ u ∈ Ω.erase 1, ∑ v ∈ (Ω.erase 1).erase u, ((m - 2).factorial : ℂ) * g u v =
        ((m - 2).factorial : ℂ) * ((-1 : ℂ) ^ (m * (m + 1) / 2) / ((m + 1 : ℕ) : ℂ) ^ 2) *
          ∑ u ∈ Ω.erase 1, ∑ v ∈ (Ω.erase 1).erase u,
            (u + 2 * v + 1) * u * (u - 1) * (geomSum (m + 1) (u + v) / v) *
              ((∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    dsimp only [g]
    ring
  rw [hpull]
  have hdouble := sum_roots_subdividedStar (by omega : 1 ≤ m) hζ
  have hm1_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hdouble' :
      ∑ u ∈ Ω.erase 1, ∑ v ∈ (Ω.erase 1).erase u,
          (u + 2 * v + 1) * u * (u - 1) * (geomSum (m + 1) (u + v) / v) *
            ((∑ j ∈ Finset.range (m + 1), (-1 - v) ^ (m - j) * u ^ j) / (-2 - v)) =
        ((m + 1 : ℕ) : ℂ) * (subdividedStarFactor (m + 1) : ℂ) := by
    rw [mul_comm]
    exact (div_eq_iff hm1_ne).mp hdouble
  rw [hdouble']
  push_cast
  field_simp [hm1_ne]

private theorem subdividedStarGraph_vertexSumPoly_zero (m : ℕ) (hm : 2 ≤ m) :
    vertexSumPoly (subdividedStarGraph m) ⟨0, by omega⟩ =
      X (subdividedStarEdgeEquiv m hm ⟨0, by omega⟩) +
        X (subdividedStarEdgeEquiv m hm ⟨1, by omega⟩) := by
  classical
  let eEdge := subdividedStarEdgeEquiv m hm
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  unfold vertexSumPoly
  rw [← Equiv.sum_comp eEdge, ← Finset.sum_subset (Finset.subset_univ {i0, i1})]
  · rw [Finset.sum_pair (by simp [i0, i1, Fin.ext_iff])]
    have hm0 : (⟨0, by omega⟩ : Fin (m + 1)) ∈ (eEdge i0).val := by
      dsimp only [eEdge, subdividedStarEdgeEquiv_apply, subdividedStarEdge, i0]
      rw [dite_eq_left rfl]; simp
    have hm1 : (⟨0, by omega⟩ : Fin (m + 1)) ∈ (eEdge i1).val := by
      dsimp only [eEdge, subdividedStarEdgeEquiv_apply, subdividedStarEdge, i1]
      rw [dite_eq_right (by norm_num), dite_eq_left rfl]; simp
    rw [ite_eq_left hm0, ite_eq_left hm1]
  · intro i _ hnot
    have hi0 : i.val ≠ 0 := fun h ↦ hnot (by rw [show i = i0 from Fin.ext h]; simp)
    have hi1 : i.val ≠ 1 := fun h ↦ hnot (by rw [show i = i1 from Fin.ext h]; simp)
    have hnotmem : (⟨0, by omega⟩ : Fin (m + 1)) ∉ (eEdge i).val := by
      dsimp only [eEdge, subdividedStarEdgeEquiv_apply, subdividedStarEdge]
      rw [dite_eq_right hi0, dite_eq_right hi1]
      simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_succ, not_or]
      omega
    exact ite_eq_right hnotmem

private theorem subdividedStarGraph_vertexSumPoly_one (m : ℕ) (hm : 2 ≤ m) :
    vertexSumPoly (subdividedStarGraph m) ⟨1, by omega⟩ =
      (∑ k : Fin m, X (subdividedStarEdgeEquiv m hm k)) -
        X (subdividedStarEdgeEquiv m hm ⟨1, by omega⟩) := by
  classical
  let eEdge := subdividedStarEdgeEquiv m hm
  let i1 : Fin m := ⟨1, by omega⟩
  unfold vertexSumPoly
  rw [← Equiv.sum_comp eEdge]
  trans ∑ i : Fin m, if i = i1 then (0 : MvPolynomial (subdividedStarGraph m).edgeSet ℤ)
      else X (eEdge i)
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi0 : i.val = 0
    · have hne : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i1] at this; omega
      have hmem : (⟨1, by omega⟩ : Fin (m + 1)) ∈ (eEdge i).val := by
        dsimp only [eEdge, subdividedStarEdgeEquiv_apply, subdividedStarEdge]
        rw [dite_eq_left hi0]; simp
      rw [ite_eq_left hmem, ite_eq_right hne]
    · by_cases hi1 : i.val = 1
      · have heq : i = i1 := Fin.ext hi1
        have hnotmem : (⟨1, by omega⟩ : Fin (m + 1)) ∉ (eEdge i).val := by
          dsimp only [eEdge, subdividedStarEdgeEquiv_apply, subdividedStarEdge]
          rw [dite_eq_right hi0, dite_eq_left hi1]
          simp only [Sym2.mem_iff, Fin.ext_iff, not_or]
          omega
        rw [ite_eq_right hnotmem, ite_eq_left heq]
      · have hne : i ≠ i1 := fun h ↦ hi1 (congrArg Fin.val h)
        have hmem : (⟨1, by omega⟩ : Fin (m + 1)) ∈ (eEdge i).val := by
          dsimp only [eEdge, subdividedStarEdgeEquiv_apply, subdividedStarEdge]
          rw [dite_eq_right hi0, dite_eq_right hi1]; simp
        rw [ite_eq_left hmem, ite_eq_right hne]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ X (eEdge i)) (Finset.mem_univ i1),
    ← Finset.add_sum_erase Finset.univ
      (fun i ↦ if i = i1 then (0 : MvPolynomial _ ℤ) else X (eEdge i)) (Finset.mem_univ i1)]
  have hcongr :
      ∑ i ∈ Finset.univ.erase i1, (if i = i1 then (0 : MvPolynomial _ ℤ) else X (eEdge i)) =
        ∑ i ∈ Finset.univ.erase i1, X (eEdge i) :=
    Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
  rw [ite_eq_left rfl, zero_add, hcongr, add_sub_cancel_left]

private theorem subdividedStarGraph_vertexSumPoly_leaf (m : ℕ) (hm : 2 ≤ m)
    (j : Fin m) (hj : (⟨0, by omega⟩ : Fin m) < j) :
    vertexSumPoly (subdividedStarGraph m) j.succ = X (subdividedStarEdgeEquiv m hm j) := by
  classical
  let eEdge := subdividedStarEdgeEquiv m hm
  have hj0 : j.val ≠ 0 := Nat.ne_of_gt hj
  unfold vertexSumPoly
  rw [← Equiv.sum_comp eEdge, Finset.sum_eq_single j]
  · by_cases hj1 : j.val = 1
    · have hsucc : j.succ = ⟨2, by omega⟩ := Fin.ext (by simp [Fin.val_succ, hj1])
      have hmem : j.succ ∈ (eEdge j).val := by
        dsimp only [eEdge, subdividedStarEdgeEquiv_apply, subdividedStarEdge]
        rw [dite_eq_right hj0, dite_eq_left hj1, hsucc]; simp
      rw [ite_eq_left hmem]
    · have hmem : j.succ ∈ (eEdge j).val := by
        dsimp only [eEdge, subdividedStarEdgeEquiv_apply, subdividedStarEdge]
        rw [dite_eq_right hj0, dite_eq_right hj1]; simp
      rw [ite_eq_left hmem]
  · intro k _ hkj
    have hnotmem : j.succ ∉ (eEdge k).val := by
      dsimp only [eEdge, subdividedStarEdgeEquiv_apply, subdividedStarEdge]
      split_ifs with hk0 hk1
      · simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_succ, not_or]; omega
      · simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_succ, not_or]
        have : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
        omega
      · simp only [Sym2.mem_iff, Fin.ext_iff, Fin.val_succ, not_or]
        have : k.val ≠ j.val := fun h ↦ hkj (Fin.ext h)
        omega
    exact ite_eq_right hnotmem
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem rename_subdividedStarPoly (m : ℕ) (hm : 2 ≤ m) :
    let eEdge := subdividedStarEdgeEquiv m hm
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    MvPolynomial.rename eEdge (subdividedStarPoly m hm) =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          (X (eEdge i) - X (eEdge j) : MvPolynomial (subdividedStarGraph m).edgeSet ℤ)) *
        ((X (eEdge i0) + X (eEdge i1) - ((∑ k : Fin m, X (eEdge k)) - X (eEdge i1))) *
          (∏ j ∈ Finset.Ioi i0, (X (eEdge i0) + X (eEdge i1) - X (eEdge j))) *
          (∏ j ∈ Finset.Ioi i0, (((∑ k : Fin m, X (eEdge k)) - X (eEdge i1)) - X (eEdge j))) *
          (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (X (eEdge i) - X (eEdge j)))) := by
  intro eEdge i0 i1
  have hsum : MvPolynomial.rename eEdge (∑ k : Fin m, (X k : MvPolynomial (Fin m) ℤ)) =
      ∑ k : Fin m, X (eEdge k) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ rename_X eEdge k
  have hs0 : MvPolynomial.rename eEdge (X i0 + X i1 : MvPolynomial (Fin m) ℤ) =
      X (eEdge i0) + X (eEdge i1) := by
    rw [map_add, rename_X, rename_X]
  have hs1 : MvPolynomial.rename eEdge ((∑ k : Fin m, (X k : MvPolynomial (Fin m) ℤ)) - X i1) =
      (∑ k : Fin m, X (eEdge k)) - X (eEdge i1) := by
    rw [map_sub, hsum, rename_X]
  unfold subdividedStarPoly
  dsimp only
  rw [map_mul, map_mul, map_mul, map_mul, map_sub, hs0, hs1]
  have hp1 : MvPolynomial.rename eEdge
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin m) ℤ)) =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, (X (eEdge i) - X (eEdge j)) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ by rw [map_sub, rename_X, rename_X]
  have hp2 : MvPolynomial.rename eEdge
      (∏ j ∈ Finset.Ioi i0, (X i0 + X i1 - X j : MvPolynomial (Fin m) ℤ)) =
      ∏ j ∈ Finset.Ioi i0, (X (eEdge i0) + X (eEdge i1) - X (eEdge j)) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ by rw [map_sub, hs0, rename_X]
  have hp3 : MvPolynomial.rename eEdge
      (∏ j ∈ Finset.Ioi i0, ((∑ k : Fin m, (X k : MvPolynomial (Fin m) ℤ)) - X i1 - X j)) =
      ∏ j ∈ Finset.Ioi i0, ((∑ k : Fin m, X (eEdge k)) - X (eEdge i1) - X (eEdge j)) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ by rw [map_sub, hs1, rename_X]
  have hp4 : MvPolynomial.rename eEdge
      (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin m) ℤ)) =
      ∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (X (eEdge i) - X (eEdge j)) := by
    rw [map_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_prod]; refine Finset.prod_congr rfl fun j _ ↦ by rw [map_sub, rename_X, rename_X]
  rw [hp1, hp2, hp3, hp4]

/-- The exact magnitude of `treeCoeff (subdividedStarGraph m)` for every `m ≥ 2`:
`|c(S(1, m - 2))| = (m - 2)! * |subdividedStarFactor (m + 1)|`. -/
theorem natAbs_treeCoeff_subdividedStarGraph (m : ℕ) (hm : 2 ≤ m) :
    (treeCoeff (subdividedStarGraph m)).natAbs =
      (m - 2).factorial * (subdividedStarFactor (m + 1)).natAbs := by
  classical
  let eEdge : Fin m ≃ (subdividedStarGraph m).edgeSet := subdividedStarEdgeEquiv m hm
  have hcardE : Fintype.card (subdividedStarGraph m).edgeSet = m := by
    rw [Fintype.card_congr eEdge.symm, Fintype.card_fin]
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hvs0 := subdividedStarGraph_vertexSumPoly_zero m hm
  have hvs1 := subdividedStarGraph_vertexSumPoly_one m hm
  have hvs_leaf := subdividedStarGraph_vertexSumPoly_leaf m hm
  let eE := (Fintype.equivFin (subdividedStarGraph m).edgeSet).symm
  let eV := (Fintype.equivFin (Fin (m + 1))).symm
  let cE : Fin (Fintype.card (subdividedStarGraph m).edgeSet) ≃ Fin m := eE.trans eEdge.symm
  let σE : Equiv.Perm (Fin (Fintype.card (subdividedStarGraph m).edgeSet)) :=
    cE.trans (finCongr hcardE.symm)
  let σV : Equiv.Perm (Fin (Fintype.card (Fin (m + 1)))) :=
    eV.trans (finCongr (Fintype.card_fin (m + 1)).symm)
  have hprodE :
      ∏ i : Fin (Fintype.card (subdividedStarGraph m).edgeSet), ∏ j ∈ Finset.Ioi i,
          (X (eE i) - X (eE j) : MvPolynomial (subdividedStarGraph m).edgeSet ℤ) =
        (σE.sign : ℤ) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i,
          (X (eEdge i) - X (eEdge j) : MvPolynomial (subdividedStarGraph m).edgeSet ℤ) := by
    have h1 : ∀ i j, (X (eE i) - X (eE j) : MvPolynomial (subdividedStarGraph m).edgeSet ℤ) =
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
          (vertexSumPoly (subdividedStarGraph m) (eV i) -
            vertexSumPoly (subdividedStarGraph m) (eV j)) =
        (σV.sign : ℤ) *
          ((vertexSumPoly (subdividedStarGraph m) ⟨0, by omega⟩ -
              vertexSumPoly (subdividedStarGraph m) ⟨1, by omega⟩) *
            (∏ j ∈ Finset.Ioi i0,
              (vertexSumPoly (subdividedStarGraph m) ⟨0, by omega⟩ - X (eEdge j))) *
            (∏ j ∈ Finset.Ioi i0,
              (vertexSumPoly (subdividedStarGraph m) ⟨1, by omega⟩ - X (eEdge j))) *
            (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (X (eEdge i) - X (eEdge j)))) := by
    have h1 : ∀ i j, vertexSumPoly (subdividedStarGraph m) (eV i) -
        vertexSumPoly (subdividedStarGraph m) (eV j) =
        vertexSumPoly (subdividedStarGraph m) (finCongr (Fintype.card_fin (m + 1)) (σV i)) -
          vertexSumPoly (subdividedStarGraph m) (finCongr (Fintype.card_fin (m + 1)) (σV j)) :=
      fun i j ↦ by simp [σV]
    simp_rw [h1]
    rw [σV.prod_Ioi_comp_eq_sign_mul_prod
      (f := fun i j ↦
        vertexSumPoly (subdividedStarGraph m) (finCongr (Fintype.card_fin (m + 1)) i) -
          vertexSumPoly (subdividedStarGraph m) (finCongr (Fintype.card_fin (m + 1)) j))
      (fun _ _ ↦ by ring)]
    congr 1
    have hrew :
        ∏ i : Fin (Fintype.card (Fin (m + 1))), ∏ j ∈ Finset.Ioi i,
            (vertexSumPoly (subdividedStarGraph m) (finCongr (Fintype.card_fin (m + 1)) i) -
              vertexSumPoly (subdividedStarGraph m) (finCongr (Fintype.card_fin (m + 1)) j)) =
          ∏ i : Fin (m + 1), ∏ j ∈ Finset.Ioi i,
            (vertexSumPoly (subdividedStarGraph m) i -
              vertexSumPoly (subdividedStarGraph m) j) := by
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
    have h0eq : (0 : Fin (m + 1)) = ⟨0, by omega⟩ := rfl
    have h1eq : (i0.succ : Fin (m + 1)) = ⟨1, by omega⟩ := rfl
    have hfirst :
        ∏ j ∈ Finset.Ioi (0 : Fin (m + 1)),
            (vertexSumPoly (subdividedStarGraph m) 0 - vertexSumPoly (subdividedStarGraph m) j) =
          (vertexSumPoly (subdividedStarGraph m) ⟨0, by omega⟩ -
              vertexSumPoly (subdividedStarGraph m) ⟨1, by omega⟩) *
            ∏ j ∈ Finset.Ioi i0,
              (vertexSumPoly (subdividedStarGraph m) ⟨0, by omega⟩ - X (eEdge j)) := by
      rw [Fin.Ioi_zero_eq_map, Finset.prod_map]
      have huniv : (Finset.univ : Finset (Fin m)) = insert i0 (Finset.Ioi i0) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioi, true_iff]
        by_cases hj : j = i0
        · exact Or.inl hj
        · exact Or.inr (show (0 : ℕ) < j.val by have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); omega)
      rw [huniv, Finset.prod_insert Finset.notMem_Ioi_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [eEdge, hvs_leaf j (Finset.mem_Ioi.mp hj)]
    have hrest :
        ∏ i : Fin m, ∏ j ∈ Finset.Ioi i.succ,
            (vertexSumPoly (subdividedStarGraph m) i.succ -
              vertexSumPoly (subdividedStarGraph m) j) =
          (∏ j ∈ Finset.Ioi i0,
              (vertexSumPoly (subdividedStarGraph m) ⟨1, by omega⟩ - X (eEdge j))) *
            (∏ i ∈ Finset.Ioi i0, ∏ j ∈ Finset.Ioi i, (X (eEdge i) - X (eEdge j))) := by
      have huniv : (Finset.univ : Finset (Fin m)) = insert i0 (Finset.Ioi i0) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ioi, true_iff]
        by_cases hj : j = i0
        · exact Or.inl hj
        · exact Or.inr (show (0 : ℕ) < j.val by have : j.val ≠ 0 := fun h ↦ hj (Fin.ext h); omega)
      rw [huniv, Finset.prod_insert Finset.notMem_Ioi_self]
      congr 1
      · rw [Fin.Ioi_succ, Finset.prod_map]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        simp [eEdge, h1eq, hvs_leaf j (Finset.mem_Ioi.mp hj)]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        rw [Fin.Ioi_succ, Finset.prod_map]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hi' : i0 < i := Finset.mem_Ioi.mp hi
        have hj' : i0 < j := lt_trans hi' (Finset.mem_Ioi.mp hj)
        simp [eEdge, hvs_leaf i hi', hvs_leaf j hj']
    rw [hfirst, hrest]
    ring
  have htree : treePoly (subdividedStarGraph m) =
      ((σE.sign : ℤ) * (σV.sign : ℤ)) • MvPolynomial.rename eEdge (subdividedStarPoly m hm) := by
    unfold treePoly
    dsimp only
    change (∏ i : Fin (Fintype.card (subdividedStarGraph m).edgeSet), ∏ j ∈ Finset.Ioi i,
        (X (eE i) - X (eE j) : MvPolynomial (subdividedStarGraph m).edgeSet ℤ)) *
      (∏ i : Fin (Fintype.card (Fin (m + 1))), ∏ j ∈ Finset.Ioi i,
        (vertexSumPoly (subdividedStarGraph m) (eV i) -
          vertexSumPoly (subdividedStarGraph m) (eV j))) = _
    rw [hprodE, hprodV, hvs0, hvs1, rename_subdividedStarPoly m hm, zsmul_eq_mul, Int.cast_mul]
    ring
  let tE : (subdividedStarGraph m).edgeSet →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun _ ↦ Fintype.card (subdividedStarGraph m).edgeSet
  let tM : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ m
  have ht_map : Finsupp.mapDomain eEdge tM = tE := by
    ext e
    rw [Finsupp.mapDomain_equiv_apply]
    simp [tM, tE, hcardE]
  have hcoeff : treeCoeff (subdividedStarGraph m) =
      ((σE.sign : ℤ) * (σV.sign : ℤ)) * (subdividedStarPoly m hm).coeff tM := by
    unfold treeCoeff
    change (treePoly (subdividedStarGraph m)).coeff tE = _
    rw [htree]
    have hsmul :
        ((((σE.sign : ℤ) * (σV.sign : ℤ)) •
            MvPolynomial.rename eEdge (subdividedStarPoly m hm))).coeff tE =
          ((σE.sign : ℤ) * (σV.sign : ℤ)) *
            (MvPolynomial.rename eEdge (subdividedStarPoly m hm)).coeff tE := by
      rw [AddMonoidAlgebra.coeff_smul]; rfl
    rw [hsmul, ← ht_map,
      MvPolynomial.coeff_rename_mapDomain eEdge eEdge.injective (subdividedStarPoly m hm) tM]
  rw [hcoeff, subdividedStarPoly_coeff m hm]
  have h1 : (σE.sign : ℤ).natAbs = 1 := by
    rcases Int.units_eq_one_or σE.sign with h | h <;> simp [h]
  have h2 : (σV.sign : ℤ).natAbs = 1 := by
    rcases Int.units_eq_one_or σV.sign with h | h <;> simp [h]
  have h3 : ((-1 : ℤ) ^ (m * (m + 1) / 2)).natAbs = 1 := by
    rw [Int.natAbs_pow]; simp
  simp only [Int.natAbs_mul, h1, h2, h3, one_mul, Int.natAbs_natCast]

private theorem three_pow_gt_linear_two_pow :
    ∀ n : ℕ, 7 ≤ n → 3 * (3 : ℤ) ^ n > 4 * ((n : ℤ) + 3) * (2 : ℤ) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast [pow_succ]
    have h2pos : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    nlinarith

/-- For every `n ≥ 5`, `subdividedStarFactor n ≠ 0` (regardless of the parity of `n`). -/
theorem subdividedStarFactor_ne_zero (n : ℕ) (hn : 5 ≤ n) : subdividedStarFactor n ≠ 0 := by
  rcases eq_or_lt_of_le hn with rfl | hn6
  · decide
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn6) with rfl | hn7
  · decide
  unfold subdividedStarFactor
  have hdom := three_pow_gt_linear_two_pow n hn7
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  by_cases he : Even n
  · rw [ite_eq_left he]
    have hge : 12 * (((3 : ℤ) ^ n - 1) / 4 - (n : ℤ) * ((2 : ℤ) ^ n - 1) / 3) > 0 := by
      have h4 : 4 * (((3 : ℤ) ^ n - 1) / 4) ≥ (3 : ℤ) ^ n - 4 := by omega
      have h3 : 3 * ((n : ℤ) * ((2 : ℤ) ^ n - 1) / 3) ≤ (n : ℤ) * ((2 : ℤ) ^ n - 1) := by omega
      nlinarith
    omega
  · rw [ite_eq_right he]
    have hlt : 12 * (-((3 : ℤ) ^ n + 1) / 4 +
        (((n : ℤ) + 3) * (2 : ℤ) ^ n + (n : ℤ)) / 3 - ((n : ℤ) ^ 2 - (n : ℤ) + 2)) < 0 := by
      have h4 : 4 * (-((3 : ℤ) ^ n + 1) / 4) ≤ -((3 : ℤ) ^ n + 1) := by omega
      have h3 : 3 * ((((n : ℤ) + 3) * (2 : ℤ) ^ n + (n : ℤ)) / 3) ≤
          ((n : ℤ) + 3) * (2 : ℤ) ^ n + (n : ℤ) := by omega
      have hquad : (n : ℤ) ^ 2 - (n : ℤ) + 2 ≥ (n : ℤ) := by nlinarith
      nlinarith
    omega

/-- For every `m ≥ 4` (both even and odd), the subdivided star `S(1, m - 2)` has nonzero
balanced Nullstellensatz coefficient `treeCoeff`. -/
theorem treeCoeff_subdividedStarGraph_ne_zero (m : ℕ) (hm : 4 ≤ m) :
    treeCoeff (subdividedStarGraph m) ≠ 0 := by
  intro h0
  have h := natAbs_treeCoeff_subdividedStarGraph m (by omega)
  rw [h0, Int.natAbs_zero] at h
  have hfac : (m - 2).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hsf : (subdividedStarFactor (m + 1)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (subdividedStarFactor_ne_zero (m + 1) (by omega))
  exact mul_ne_zero hfac hsf h.symm

/-- Helper: if `G` on `n ≥ 5` vertices has distinct vertices `r, u, w` with `G.Adj u w`,
`G.Adj r u`, and `G.Adj r v` for all `v ∉ {r, w}`, then `G` contains a spanning subdivided star
`S(1, n - 3)` and therefore admits list-antimagic labelings from lists of size `m + 1` for all
real vertex offsets. -/
private theorem exists_list_antimagic_of_subdividedStar_triple {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 5 ≤ Fintype.card V)
    (r u w : V) (hur : u ≠ r) (hwr : w ≠ r) (huw : G.Adj u w)
    (hradj : ∀ v, v ≠ r → v ≠ w → G.Adj r v)
    (L : Sym2 V → Finset ℝ) (hL : ∀ e ∈ G.edgeSet, #G.edgeFinset + 1 ≤ #(L e)) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ Set.InjOn x G.edgeSet ∧
      Function.Injective fun v ↦ b v + ∑ e ∈ G.incidenceFinset v, x e := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 := ⟨Fintype.card V - 1, by omega⟩
  have hm4 : 4 ≤ m := by omega
  let e0 : V ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  let e1 : V ≃ Fin (m + 1) := e0.trans (Equiv.swap (e0 u) ⟨0, by omega⟩)
  have he1u : e1 u = ⟨0, by omega⟩ := by simp [e1]
  have he1r_ne0 : e1 r ≠ ⟨0, by omega⟩ := fun h ↦ hur (e1.injective (h.trans he1u.symm)).symm
  let e2 : V ≃ Fin (m + 1) := e1.trans (Equiv.swap (e1 r) ⟨1, by omega⟩)
  have he2u : e2 u = ⟨0, by omega⟩ := by
    simp only [e2, Equiv.trans_apply, he1u]
    exact Equiv.swap_apply_of_ne_of_ne he1r_ne0.symm (by simp [Fin.ext_iff])
  have he2r : e2 r = ⟨1, by omega⟩ := by simp [e2]
  have he2w_ne0 : e2 w ≠ ⟨0, by omega⟩ := fun h ↦
    huw.ne' (e2.injective (h.trans he2u.symm))
  have he2w_ne1 : e2 w ≠ ⟨1, by omega⟩ := fun h ↦
    hwr (e2.injective (h.trans he2r.symm))
  let e : V ≃ Fin (m + 1) := e2.trans (Equiv.swap (e2 w) ⟨2, by omega⟩)
  have heu : e u = ⟨0, by omega⟩ := by
    simp only [e, Equiv.trans_apply, he2u]
    exact Equiv.swap_apply_of_ne_of_ne he2w_ne0.symm (by simp [Fin.ext_iff])
  have her : e r = ⟨1, by omega⟩ := by
    simp only [e, Equiv.trans_apply, he2r]
    exact Equiv.swap_apply_of_ne_of_ne he2w_ne1.symm (by simp [Fin.ext_iff])
  have hew : e w = ⟨2, by omega⟩ := by simp [e]
  have heu_symm : e.symm ⟨0, by omega⟩ = u := e.symm_apply_eq.mpr heu.symm
  have her_symm : e.symm ⟨1, by omega⟩ = r := e.symm_apply_eq.mpr her.symm
  have hew_symm : e.symm ⟨2, by omega⟩ = w := e.symm_apply_eq.mpr hew.symm
  let G' : SimpleGraph (Fin (m + 1)) := G.comap e.symm
  have hTG : subdividedStarGraph m ≤ G' := by
    intro a b hab
    change G.Adj (e.symm a) (e.symm b)
    rcases hab with ⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩ | ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [show a = ⟨0, by omega⟩ from Fin.ext ha, show b = ⟨1, by omega⟩ from Fin.ext hb,
        heu_symm, her_symm]
      exact (hradj u hur huw.ne).symm
    · rw [show a = ⟨0, by omega⟩ from Fin.ext ha, show b = ⟨2, by omega⟩ from Fin.ext hb,
        heu_symm, hew_symm]
      exact huw
    · rw [show b = ⟨0, by omega⟩ from Fin.ext hb, show a = ⟨1, by omega⟩ from Fin.ext ha,
        heu_symm, her_symm]
      exact hradj u hur huw.ne
    · rw [show b = ⟨0, by omega⟩ from Fin.ext hb, show a = ⟨2, by omega⟩ from Fin.ext ha,
        heu_symm, hew_symm]
      exact huw.symm
    · rw [show a = ⟨1, by omega⟩ from Fin.ext ha, her_symm]
      exact hradj (e.symm b)
        (fun h ↦ by
          have := congrArg e h; rw [e.apply_symm_apply, her] at this
          have := congrArg Fin.val this; dsimp at this; omega)
        (fun h ↦ by
          have := congrArg e h; rw [e.apply_symm_apply, hew] at this
          have := congrArg Fin.val this; dsimp at this; omega)
    · rw [show b = ⟨1, by omega⟩ from Fin.ext hb, her_symm]
      exact (hradj (e.symm a)
        (fun h ↦ by
          have := congrArg e h; rw [e.apply_symm_apply, her] at this
          have := congrArg Fin.val this; dsimp at this; omega)
        (fun h ↦ by
          have := congrArg e h; rw [e.apply_symm_apply, hew] at this
          have := congrArg Fin.val this; dsimp at this; omega)).symm
  have hT_card :
      Fintype.card (Fin (m + 1)) = Fintype.card (subdividedStarGraph m).edgeSet + 1 := by
    rw [Fintype.card_fin, Fintype.card_congr (subdividedStarEdgeEquiv m (by omega)).symm,
      Fintype.card_fin]
  have hcardG' : #G'.edgeFinset = #G.edgeFinset := by
    refine Finset.card_bij (fun s _ ↦ Sym2.map e.symm s) ?_ ?_ ?_
    · intro s hs; induction s with | _ a b => simpa [G', mem_edgeFinset, mem_edgeSet] using hs
    · intro s₁ _ s₂ _ h; have := congrArg (Sym2.map e) h; simpa [Sym2.map_map] using this
    · intro s hs; refine ⟨Sym2.map e s, ?_, by simp [Sym2.map_map]⟩
      induction s with | _ a b => simpa [G', mem_edgeFinset, mem_edgeSet] using hs
  let L' : Sym2 (Fin (m + 1)) → Finset ℝ := fun s ↦ L (Sym2.map e.symm s)
  obtain ⟨x', hx'L, hx'inj, hx'sum⟩ :=
    exists_list_antimagic_of_treeCoeff G' (subdividedStarGraph m) hTG hT_card
      (treeCoeff_subdividedStarGraph_ne_zero m hm4) L'
      (fun s hs ↦ by
        rw [hcardG']
        refine hL (Sym2.map e.symm s) ?_
        induction s with | _ a b => simpa [G', mem_edgeSet] using hs)
      (fun i ↦ b (e.symm i))
  refine ⟨fun s ↦ x' (Sym2.map e s), ?_, ?_, ?_⟩
  · intro s hs
    have hs' : Sym2.map e s ∈ G'.edgeSet := by
      induction s with | _ a b => simpa [G', mem_edgeSet] using hs
    simpa [L', Sym2.map_map] using hx'L (Sym2.map e s) hs'
  · intro s₁ hs₁ s₂ hs₂ h
    have hs₁' : Sym2.map e s₁ ∈ G'.edgeSet := by
      induction s₁ with | _ a b => simpa [G', mem_edgeSet] using hs₁
    have hs₂' : Sym2.map e s₂ ∈ G'.edgeSet := by
      induction s₂ with | _ a b => simpa [G', mem_edgeSet] using hs₂
    have := congrArg (Sym2.map e.symm) (hx'inj hs₁' hs₂' h)
    simpa [Sym2.map_map] using this
  · intro v₁ v₂ huv
    have hinc (v₀ : V) :
        ∑ s ∈ G.incidenceFinset v₀, x' (Sym2.map e s) =
          ∑ s ∈ G'.incidenceFinset (e v₀), x' s := by
      refine Finset.sum_bij (fun s _ ↦ Sym2.map e s) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro s hs
        rw [incidenceFinset_eq_filter, mem_filter, mem_edgeFinset] at hs ⊢
        refine ⟨?_, by simp [Sym2.mem_map, hs.2]⟩
        induction s with | _ a b => simpa [G', mem_edgeSet] using hs.1
      · intro s₁ _ s₂ _ h; have := congrArg (Sym2.map e.symm) h; simpa [Sym2.map_map] using this
      · intro s hs
        rw [incidenceFinset_eq_filter, mem_filter, mem_edgeFinset] at hs
        refine ⟨Sym2.map e.symm s, ?_, by simp [Sym2.map_map]⟩
        rw [incidenceFinset_eq_filter, mem_filter, mem_edgeFinset]
        refine ⟨?_, Sym2.mem_map.mpr ⟨e v₀, hs.2, e.symm_apply_apply v₀⟩⟩
        induction s with | _ a b => simpa [G', mem_edgeSet] using hs.1
    have hsum' :
        b (e.symm (e v₁)) + ∑ s ∈ G'.incidenceFinset (e v₁), x' s =
          b (e.symm (e v₂)) + ∑ s ∈ G'.incidenceFinset (e v₂), x' s := by
      simpa [hinc] using huv
    exact e.injective (hx'sum hsum')

/-- **Theorem 4 (One extra label for graphs with a spanning subdivided star)**:
Let `G` be a connected graph on `n ≥ 5` vertices (even or odd) with a vertex `r` of degree at
least `n - 2`. Unless `G` is an even-order star `K_{1, n - 1}` (equivalently, assuming `n` is odd,
or `G.degree r = n - 2`, or `#G.edgeFinset ≥ n`), lists of `|E(G)| + 1` real numbers suffice for
all real vertex offsets. -/
theorem exists_list_antimagic_of_deg_ge_sub_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hV : 5 ≤ Fintype.card V)
    (r : V) (hr : Fintype.card V - 2 ≤ G.degree r)
    (hnotstar : Odd (Fintype.card V) ∨ G.degree r = Fintype.card V - 2 ∨
      Fintype.card V ≤ #G.edgeFinset)
    (L : Sym2 V → Finset ℝ) (hL : ∀ e ∈ G.edgeSet, #G.edgeFinset + 1 ≤ #(L e)) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ Set.InjOn x G.edgeSet ∧
      Function.Injective fun v ↦ b v + ∑ e ∈ G.incidenceFinset v, x e := by
  classical
  by_cases hdeg_univ : G.degree r = Fintype.card V - 1
  · have hradj : ∀ v ≠ r, G.Adj r v := by
      have hcard : #(G.neighborFinset r) = #((Finset.univ : Finset V).erase r) := by
        rw [← G.card_neighborFinset_eq_degree] at hdeg_univ
        rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hdeg_univ]
      have hsub : G.neighborFinset r ⊆ (Finset.univ : Finset V).erase r := by
        intro v hv
        rw [mem_neighborFinset] at hv
        exact Finset.mem_erase.mpr ⟨hv.ne', Finset.mem_univ v⟩
      have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
      intro v hv
      have : v ∈ G.neighborFinset r := heq ▸ Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
      exact (mem_neighborFinset G r v).mp this
    rcases hnotstar with hodd | hdeg2 | hedges
    · exact exists_list_antimagic_universal G hodd (by omega) r hradj L hL b
    · omega
    · have hex : ∃ u w : V, u ≠ r ∧ w ≠ r ∧ G.Adj u w := by
        by_contra hno
        push Not at hno
        have hsub : G.edgeFinset ⊆ G.incidenceFinset r := by
          intro e he
          induction e with | _ u w =>
          rw [mem_edgeFinset, mem_edgeSet] at he
          rw [incidenceFinset_eq_filter, mem_filter, mem_edgeFinset, mem_edgeSet]
          refine ⟨he, ?_⟩
          by_contra hrnot
          simp only [Sym2.mem_iff, not_or] at hrnot
          exact hno u w (Ne.symm hrnot.1) (Ne.symm hrnot.2) he
        have hle := Finset.card_le_card hsub
        rw [G.card_incidenceFinset_eq_degree] at hle
        omega
      obtain ⟨u, w, hur, hwr, huw⟩ := hex
      exact exists_list_antimagic_of_subdividedStar_triple G hV r u w hur hwr huw
        (fun v hvr _ ↦ hradj v hvr) L hL b
  · have hdeg_le : G.degree r ≤ Fintype.card V - 1 := by
      have h := G.degree_lt_card_verts r
      omega
    have hdeg_eq : G.degree r = Fintype.card V - 2 := by omega
    let nonNbr : Finset V := ((Finset.univ : Finset V).erase r) \ G.neighborFinset r
    have hsub_nbr : G.neighborFinset r ⊆ (Finset.univ : Finset V).erase r := by
      intro v hv
      exact Finset.mem_erase.mpr ⟨((mem_neighborFinset G r v).mp hv).ne', Finset.mem_univ v⟩
    have hcard_non : #nonNbr = 1 := by
      have h := Finset.card_sdiff_add_card_eq_card hsub_nbr
      change #nonNbr + #(G.neighborFinset r) = #((Finset.univ : Finset V).erase r) at h
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
        G.card_neighborFinset_eq_degree, hdeg_eq] at h
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_non
    have hw_mem : w ∈ nonNbr := hw_eq ▸ Finset.mem_singleton_self w
    have hwr : w ≠ r := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw_mem).1).1
    have hnot_rw : ¬G.Adj r w := fun h ↦
      (Finset.mem_sdiff.mp hw_mem).2 ((mem_neighborFinset G r w).mpr h)
    have hradj : ∀ v, v ≠ r → v ≠ w → G.Adj r v := by
      intro v hvr hvw
      by_contra hnot
      have hv_in : v ∈ nonNbr :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩,
          fun h ↦ hnot ((mem_neighborFinset G r v).mp h)⟩
      rw [hw_eq, Finset.mem_singleton] at hv_in
      exact hvw hv_in
    obtain ⟨p⟩ := hconn w r
    cases p with
    | nil => exact absurd rfl hwr
    | @cons _ u _ hwu _ =>
      have hur : u ≠ r := fun h ↦ hnot_rw (h ▸ hwu.symm)
      exact exists_list_antimagic_of_subdividedStar_triple G hV r u w hur hwr hwu.symm hradj L hL b

/-- Every connected graph on `n ≥ 5` vertices (even or odd) with a vertex of degree at least
`n - 2`—other than an even-order star `K_{1, n - 1}`—admits an injective edge labeling from
`{1, ..., m + 1}` whose vertex sums are all distinct. -/
theorem exists_vertexSum_injective_of_deg_ge_sub_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hV : 5 ≤ Fintype.card V)
    (r : V) (hr : Fintype.card V - 2 ≤ G.degree r)
    (hnotstar : Odd (Fintype.card V) ∨ G.degree r = Fintype.card V - 2 ∨
      Fintype.card V ≤ #G.edgeFinset) :
    ∃ ℓ : Sym2 V → ℕ, Set.MapsTo ℓ G.edgeSet (Set.Icc 1 (#G.edgeFinset + 1)) ∧
      Set.InjOn ℓ G.edgeSet ∧ Function.Injective (vertexSum G ℓ) := by
  classical
  obtain ⟨x, hx, hi, hs⟩ := exists_list_antimagic_of_deg_ge_sub_two G hconn hV r hr hnotstar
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

end SubdividedStar

end TreeCoeff

end LittleGrasshopper
