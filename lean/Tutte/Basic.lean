/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The Tutte Polynomial Detects a Cycle of Length at Least Six

The statement of Theorem 1 of Note 0007 (`TutteDetectsCycleSix`), proved in the top module
`Tutte`, together with:

- `not_hasLongCycle_of_card_le_five`: no graph on at most five vertices has a cycle of
  length at least six;
- `four_vertex_weight_six`: Lemma 5 from Note 0007, the four-vertex weighted multigraph
  step showing that any heavy 4-cycle forces a weight-6 cycle when at least three pairs
  carry weight-1 edges.
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

variable {V : Type}

/-- Graphic rank on the entire vertex type, including isolated vertices. -/
noncomputable def rank [Finite V] (G : SimpleGraph V) : ℕ :=
  Nat.card V - Nat.card G.ConnectedComponent

/-- The Tutte polynomial of a finite simple graph, with variables `0` and `1`
representing `x` and `y`. -/
noncomputable def tutte [Finite V] (G : SimpleGraph V) : MvPolynomial (Fin 2) ℤ :=
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  let x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  ∑ A ∈ G.edgeFinset.powerset,
    let r := rank (SimpleGraph.fromEdgeSet (A : Set (Sym2 V)))
    (x - 1) ^ (rank G - r) * (y - 1) ^ (A.card - r)

/-- `G` contains a simple cycle of length at least `6` (chords allowed). -/
def hasLongCycle (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 6 ≤ p.length

/-- **Theorem 1:** Equal Tutte polynomials imply equal existence of a cycle
of length at least `6`. -/
def TutteDetectsCycleSix : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W),
    tutte G = tutte H → (hasLongCycle G ↔ hasLongCycle H)

/-- A finite simple graph on at most `5` vertices has no cycle of length at least `6`. -/
theorem not_hasLongCycle_of_card_le_five [Finite V] (G : SimpleGraph V)
    (hV : Nat.card V ≤ 5) : ¬ hasLongCycle G := by
  classical
  rintro ⟨v, p, hcyc, hlen⟩
  have : Fintype V := Fintype.ofFinite V
  have hnodup : p.support.tail.Nodup := hcyc.support_nodup
  have hcard : p.support.tail.length ≤ Fintype.card V := by
    simpa [List.toFinset_card_of_nodup hnodup] using
      Finset.card_le_univ p.support.tail.toFinset
  have htail : p.support.tail.length = p.length := by
    simp [SimpleGraph.Walk.length_support]
  rw [Nat.card_eq_fintype_card] at hV
  omega

/-- A weighted edge of weight `1` or `2` between `u` and `v` in `(w1, w2)`. -/
def HasWeight (w1 w2 : SimpleGraph (Fin 4)) (u v : Fin 4) (wt : ℕ) : Prop :=
  (wt = 1 ∧ w1.Adj u v) ∨ (wt = 2 ∧ w2.Adj u v)

/-- A 4-cycle on `Fin 4` of given total weight in the weighted multigraph `(w1, w2)`. -/
def HasFourCycleOfWeight (w1 w2 : SimpleGraph (Fin 4)) (total : ℕ) : Prop :=
  ∃ (a b c d : Fin 4) (s₁ s₂ s₃ s₄ : ℕ),
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    HasWeight w1 w2 a b s₁ ∧ HasWeight w1 w2 b c s₂ ∧
    HasWeight w1 w2 c d s₃ ∧ HasWeight w1 w2 d a s₄ ∧
    s₁ + s₂ + s₃ + s₄ = total

/-- If a simple graph on `Fin 4` with at least 3 edges misses three of the four sides
of a 4-cycle `(a, b, c, d)`, then it contains both diagonals `ac` and `bd`. -/
private lemma both_diagonals (w1 : SimpleGraph (Fin 4)) [DecidableRel w1.Adj]
    (h3 : 3 ≤ w1.edgeFinset.card) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : ¬ w1.Adj b c) (h2 : ¬ w1.Adj c d) (h3' : ¬ w1.Adj d a) :
    w1.Adj a c ∧ w1.Adj b d := by
  have hall : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d := by
    intro x
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases x <;> simp_all
  have hsub : w1.edgeFinset ⊆ {s(a, b), s(a, c), s(b, d)} := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : w1.Adj u v := he
      rcases hall u with rfl | rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl | rfl <;>
        simp_all [SimpleGraph.adj_comm, Sym2.eq_swap]
  have mem_of_sub : ∀ e₁ e₂ e₃ : Sym2 (Fin 4),
      w1.edgeFinset ⊆ {e₁, e₂, e₃} → e₂ ∈ w1.edgeFinset := by
    intro e₁ e₂ e₃ hs
    by_contra hnot
    have hs' : w1.edgeFinset ⊆ {e₁, e₃} := by
      intro e he
      rcases Finset.mem_insert.mp (hs he) with rfl | hrest
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp hrest with rfl | hlast
        · exact absurd he hnot
        · exact Finset.mem_insert_of_mem hlast
    have hle : w1.edgeFinset.card ≤ 2 :=
      (Finset.card_le_card hs').trans Finset.card_le_two
    omega
  constructor
  · exact (SimpleGraph.mem_edgeFinset).mp (mem_of_sub _ _ _ hsub)
  · refine (SimpleGraph.mem_edgeFinset).mp (mem_of_sub s(a, b) s(b, d) s(a, c) ?_)
    intro e he
    have := hsub he
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    tauto

/-- Rotate the 4-cycle so that side `ab` has weight `1` (or all sides have weight `2`)
and handle the two cases of Lemma 5 uniformly. -/
private lemma four_vertex_step (w1 w2 : SimpleGraph (Fin 4)) [DecidableRel w1.Adj]
    (h3 : 3 ≤ w1.edgeFinset.card) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hbc2 : w2.Adj b c) (hcd2 : w2.Adj c d) (hda2 : w2.Adj d a) (hab1 : w1.Adj a b) :
    HasFourCycleOfWeight w1 w2 6 := by
  by_cases hbc1 : w1.Adj b c
  · exact ⟨a, b, c, d, 1, 1, 2, 2, hab, hac, had, hbc, hbd, hcd,
      Or.inl ⟨rfl, hab1⟩, Or.inl ⟨rfl, hbc1⟩, Or.inr ⟨rfl, hcd2⟩, Or.inr ⟨rfl, hda2⟩, rfl⟩
  by_cases hcd1 : w1.Adj c d
  · exact ⟨a, b, c, d, 1, 2, 1, 2, hab, hac, had, hbc, hbd, hcd,
      Or.inl ⟨rfl, hab1⟩, Or.inr ⟨rfl, hbc2⟩, Or.inl ⟨rfl, hcd1⟩, Or.inr ⟨rfl, hda2⟩, rfl⟩
  by_cases hda1 : w1.Adj d a
  · exact ⟨a, b, c, d, 1, 2, 2, 1, hab, hac, had, hbc, hbd, hcd,
      Or.inl ⟨rfl, hab1⟩, Or.inr ⟨rfl, hbc2⟩, Or.inr ⟨rfl, hcd2⟩, Or.inl ⟨rfl, hda1⟩, rfl⟩
  obtain ⟨hac1, hbd1⟩ := both_diagonals w1 h3 hab hac had hbc hbd hcd hbc1 hcd1 hda1
  exact ⟨a, d, b, c, 2, 1, 2, 1, had, hab, hac, hbd.symm, hcd.symm, hbc,
    Or.inr ⟨rfl, hda2.symm⟩, Or.inl ⟨rfl, hbd1.symm⟩, Or.inr ⟨rfl, hbc2⟩,
    Or.inl ⟨rfl, hac1.symm⟩, rfl⟩

/-- **Lemma 5 (Four-vertex weighted multigraphs):** If a weighted multigraph on four
vertices has at least `3` simple weight-1 edges and a 4-cycle of total weight at least
`6`, then it has a 4-cycle of total weight exactly `6`. -/
theorem four_vertex_weight_six (w1 w2 : SimpleGraph (Fin 4)) [DecidableRel w1.Adj]
    (h3 : 3 ≤ w1.edgeFinset.card)
    {total : ℕ} (ht : 6 ≤ total) (hcyc : HasFourCycleOfWeight w1 w2 total) :
    HasFourCycleOfWeight w1 w2 6 := by
  by_cases h6 : total = 6
  · rwa [h6] at hcyc
  obtain ⟨a, b, c, d, s₁, s₂, s₃, s₄, hab, hac, had, hbc, hbd, hcd,
    e₁, e₂, e₃, e₄, hsum⟩ := hcyc
  have hle : ∀ {u v s}, HasWeight w1 w2 u v s → s = 1 ∨ s = 2 := by
    rintro u v s (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> simp
  have h2 : ∀ {u v s}, HasWeight w1 w2 u v s → s = 2 → w2.Adj u v := by
    rintro u v s (⟨rfl, _⟩ | ⟨_, h⟩) hs
    · omega
    · exact h
  have h1 : ∀ {u v s}, HasWeight w1 w2 u v s → s = 1 → w1.Adj u v := by
    rintro u v s (⟨_, h⟩ | ⟨rfl, _⟩) hs
    · exact h
    · omega
  rcases hle e₁ with rfl | rfl <;> rcases hle e₂ with rfl | rfl <;>
    rcases hle e₃ with rfl | rfl <;> rcases hle e₄ with rfl | rfl <;>
    try omega
  · exact four_vertex_step w1 w2 h3 hab hac had hbc hbd hcd
      (h2 e₂ rfl) (h2 e₃ rfl) (h2 e₄ rfl) (h1 e₁ rfl)
  · exact four_vertex_step w1 w2 h3 hbc hbd hab.symm hcd hac.symm had.symm
      (h2 e₃ rfl) (h2 e₄ rfl) (h2 e₁ rfl) (h1 e₂ rfl)
  · exact four_vertex_step w1 w2 h3 hcd hac.symm hbc.symm had.symm hbd.symm hab
      (h2 e₄ rfl) (h2 e₁ rfl) (h2 e₂ rfl) (h1 e₃ rfl)
  · exact four_vertex_step w1 w2 h3 had.symm hbd.symm hcd.symm hab hac hbc
      (h2 e₁ rfl) (h2 e₂ rfl) (h2 e₃ rfl) (h1 e₄ rfl)
  · -- All four sides have weight 2.
    have hab2 := h2 e₁ rfl; have hbc2 := h2 e₂ rfl
    have hcd2 := h2 e₃ rfl; have hda2 := h2 e₄ rfl
    by_cases hab1 : w1.Adj a b
    · exact four_vertex_step w1 w2 h3 hab hac had hbc hbd hcd hbc2 hcd2 hda2 hab1
    by_cases hbc1 : w1.Adj b c
    · exact four_vertex_step w1 w2 h3 hbc hbd hab.symm hcd hac.symm had.symm hcd2 hda2 hab2 hbc1
    by_cases hcd1 : w1.Adj c d
    · exact four_vertex_step w1 w2 h3 hcd hac.symm hbc.symm had.symm hbd.symm hab
        hda2 hab2 hbc2 hcd1
    obtain ⟨hdb1, hac1⟩ := both_diagonals w1 h3 had.symm hbd.symm hcd.symm hab hac hbc
      hab1 hbc1 hcd1
    exact ⟨a, b, d, c, 2, 1, 2, 1, hab, had, hac, hbd, hbc, hcd.symm,
      Or.inr ⟨rfl, hab2⟩, Or.inl ⟨rfl, hdb1.symm⟩, Or.inr ⟨rfl, hcd2.symm⟩,
      Or.inl ⟨rfl, hac1.symm⟩, rfl⟩

end LittleGrasshopper.Tutte
