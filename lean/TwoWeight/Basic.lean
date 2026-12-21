/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Hypergraph123
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Two-weight weak weightings: statements

The statements of Theorems 1 and 2 of Note 0012. The vertex sums are `Hypergraph123.color`.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwoWeight

open Hypergraph123

variable {α : Type} [Fintype α] (H : Hypergraph α)

/-- Edge labels form a weak weighting if no edge is monochromatic in the vertex sums. -/
def IsWeakWeighting (x : H.edgeSet → ℝ) : Prop :=
  ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v

/-- The degree of a vertex: the number of edges that contain it. -/
def degree (v : α) : ℕ :=
  Set.ncard {e | e ∈ H.edgeSet ∧ v ∈ e}

/-- No two distinct vertices of the hypergraph belong to exactly the same edges. -/
def TwinFree : Prop :=
  ∀ u ∈ H.vertexSet, ∀ v ∈ H.vertexSet, (∀ e ∈ H.edgeSet, u ∈ e ↔ v ∈ e) → u = v

/-- Distinct edges share at most `c` vertices. -/
def InterAtMost (c : ℝ) : Prop :=
  ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → ((e ∩ f).ncard : ℝ) ≤ c

/-- **Theorem 1, part 1.** Lists of two reals suffice for a twin-free `r`-uniform hypergraph
of maximum degree at most `d` if `2^K ≥ e (1 + r² (d - 1)²)`, where every `k < K` has
`∑_{j < d} (k choose j) < r`. (The note takes the least `K` with `∑_{j < d} (K choose j) ≥ r`.) -/
def BoundedDegreeRank : Prop :=
  ∀ (α : Type) [Fintype α] (H : Hypergraph α) (r d K : ℕ), 2 ≤ r → 2 ≤ d →
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H → (∀ v, degree H v ≤ d) →
    (∀ k < K, ∑ j ∈ range d, k.choose j < r) →
    Real.exp 1 * (1 + (r : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 2) ≤ 2 ^ K →
    ∀ L : H.edgeSet → Finset ℝ, (∀ e, #(L e) = 2) →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧ IsWeakWeighting H x

/-- **Theorem 1, part 2.** Lists of two reals suffice for a twin-free `r`-uniform hypergraph
of maximum degree at most `d` if `d - 1 ≤ r / (20 K²)` with `K = ⌈3 log₂ r⌉`. -/
def BoundedDegreeLog : Prop :=
  ∀ (α : Type) [Fintype α] (H : Hypergraph α) (r d : ℕ), 2 ≤ r → 2 ≤ d →
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H → (∀ v, degree H v ≤ d) →
    (d : ℝ) - 1 ≤ r / (20 * (⌈3 * Real.logb 2 r⌉₊ : ℝ) ^ 2) →
    ∀ L : H.edgeSet → Finset ℝ, (∀ e, #(L e) = 2) →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧ IsWeakWeighting H x

/-- **Theorem 2, first part.** For all large enough `r`, the labels `{1, 2}` suffice for a
twin-free `r`-uniform hypergraph whose distinct edges share at most `1 + (r - 2) / 4096`
vertices. -/
def SmallIntersections : Prop :=
  ∃ R : ℕ, ∀ r ≥ R, ∀ (α : Type) [Fintype α] (H : Hypergraph α),
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H →
    InterAtMost H (1 + ((r : ℝ) - 2) / 4096) →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e = 1 ∨ x e = 2) ∧ IsWeakWeighting H x

/-- **Theorem 2, second part.** For `r ≥ 256`, the labels `{1, 2}` suffice for an `r`-uniform
hypergraph with no isolated edge whose distinct edges share at most
`1 + (r - 2) / (8 ⌈20 log₂ r⌉)` vertices, for instance a linear one. -/
def NearlyLinear : Prop :=
  ∀ r ≥ 256, ∀ (α : Type) [Fintype α] (H : Hypergraph α),
    (∀ e ∈ H.edgeSet, e.ncard = r) → (∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) →
    InterAtMost H (1 + ((r : ℝ) - 2) / (8 * ⌈20 * Real.logb 2 r⌉₊)) →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e = 1 ∨ x e = 2) ∧ IsWeakWeighting H x

end LittleGrasshopper.TwoWeight
