/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Tactic.Ring

/-!
# The Antimagic Graph Conjecture

An *antimagic labeling* of a finite simple graph `G = (V, E)` with `m = |E|` edges is a bijection
`ℓ : E → {1, ..., m}` such that the induced vertex sums

`s(v) = ∑_{e ∋ v} ℓ(e)`

are pairwise distinct across all `v ∈ V`. Hartsfield and Ringel (1990) conjectured that every
finite connected simple graph other than `K₂` is antimagic.

This file formalizes `vertexSum`, `IsAntimagicLabeling`, `IsAntimagic`, and `AntimagicConjecture`
using Mathlib's `SimpleGraph`, proves the impossibility of `K₂`, the vertex-sum handshaking
identity, and a computable `Finset` criterion, and machine-checks explicit antimagic labelings on
several concrete graphs.
-/

@[expose] public section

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

end LittleGrasshopper
