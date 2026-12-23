/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# Asymptotic gracious labelings: definitions

The definitions of Note 0014: gracious labelings, edge lengths, and graph minors, together with
the two properties of a class of graphs that the proof uses.
-/

open Finset

namespace LittleGrasshopper.Gracious

variable {V W : Type*}

/-- An injective labeling by `0, …, N` in which every vertex of `A` has a smaller label than all
its neighbors. -/
structure IsGracious (G : SimpleGraph V) (A : Set V) (f : V → ℕ) (N : ℕ) : Prop where
  injective : Function.Injective f
  le : ∀ v, f v ≤ N
  lt : ∀ x ∈ A, ∀ y, G.Adj x y → f x < f y

/-- The length `|f x - f y|` of an edge `xy`. -/
def length (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y ↦ ((f x : ℤ) - f y).natAbs, fun x y ↦ by dsimp only; omega⟩

@[simp]
theorem length_mk (f : V → ℕ) (x y : V) : length f s(x, y) = ((f x : ℤ) - f y).natAbs := rfl

/-- `H` is a minor of `G`: there are disjoint connected sets `B w` of vertices of `G`, one for each
vertex `w` of `H`, with an edge of `G` between `B w` and `B w'` whenever `w` and `w'` are adjacent
in `H`. -/
def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V, (∀ w, (G.induce (B w)).Connected) ∧
    Pairwise (fun w w' ↦ Disjoint (B w) (B w')) ∧
    ∀ w w', H.Adj w w' → ∃ x ∈ B w, ∃ y ∈ B w', G.Adj x y

open Classical in
/-- Property (P1): every set `S` of vertices spans at most `C * #S` edges. The left side counts
every edge twice. -/
def Sparse (C : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, #{p ∈ S ×ˢ S | G.Adj p.1 p.2} ≤ 2 * (C * #S)

/-- Property (P2) for one value of `κ`: after the removal of at most `κ * n` vertices, all connected
sets have at most `K` vertices. -/
def Fragments (κ : ℝ) (K : ℕ) [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ F : Finset V, (#F : ℝ) ≤ κ * Fintype.card V ∧
    ∀ S : Finset V, Disjoint S F → (G.induce (S : Set V)).Connected → #S ≤ K

/-- The conclusion of Theorem 1 for one graph: there are gracious labelings with prescribed ends,
one with distinct lengths and range at most `(1 + ε) m`, and one with range `m` and at least
`(1 - ε) m` distinct lengths. -/
def HasLabelings (ε : ℝ) (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∀ a₀ ∈ A, ∀ b₀ ∈ B,
    (∃ (N : ℕ) (f : V → ℕ), (N : ℝ) ≤ (1 + ε) * G.edgeSet.ncard ∧ IsGracious G A f N ∧
      f a₀ = 0 ∧ f b₀ = N ∧ Set.InjOn (length f) G.edgeSet) ∧
    ∃ f : V → ℕ, IsGracious G A f G.edgeSet.ncard ∧ f a₀ = 0 ∧ f b₀ = G.edgeSet.ncard ∧
      (1 - ε) * G.edgeSet.ncard ≤ (length f '' G.edgeSet).ncard

/-- Any two vertices of `G` have at most `c` common neighbors. -/
def CommonNeighborsLE (c : ℝ) (G : SimpleGraph V) : Prop :=
  ∀ u v, u ≠ v → ((G.commonNeighbors u v).ncard : ℝ) ≤ c

/-- **Theorem 1.** -/
def AsymptoticGraciousLabelings : Prop :=
  ∀ (t : ℕ) (ε : ℝ), 0 < ε → ∃ η > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (V : Type) [Finite V] (G : SimpleGraph V) (A B : Set V),
      G.Connected → G.IsBipartiteWith A B → ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G →
      m₀ ≤ G.edgeSet.ncard → CommonNeighborsLE (η * G.edgeSet.ncard) G →
      HasLabelings ε G A B

/-- **Theorem 1 for general classes of graphs**, given by the constants in (P1) and (P2). -/
def AsymptoticGraciousLabelingsForClasses : Prop :=
  ∀ (C : ℕ) (K : ℝ → ℕ) (ε : ℝ), 0 < ε → ∃ η > (0 : ℝ), ∃ m₀ : ℕ,
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Set V),
      G.Connected → G.IsBipartiteWith A B → Sparse C G → (∀ κ > 0, Fragments κ (K κ) G) →
      m₀ ≤ G.edgeSet.ncard → CommonNeighborsLE (η * G.edgeSet.ncard) G →
      HasLabelings ε G A B

end LittleGrasshopper.Gracious
