/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import WeakWeighting.Gadget
import WeakWeighting.Offsets
import WeakWeighting.Sharp
import WeakWeighting.Signed

/-!
# Weak List Weightings of Uniform Hypergraphs

Formalization of Note 0010. A labeling `x` of the edges of a hypergraph is a *weak weighting*
if no edge is monochromatic in the vertex sums `color H x v`.

* `weak_list123` (Theorem 1): an `r`-uniform hypergraph (`r ≥ 2`) with no isolated edge has a
  weak weighting from any lists of three positive reals. Proved in `Hypergraph123`, from the
  affine forms lemma `LittleGrasshopper.exists_choice` (Lemma 1) in `Antimagic`.
* `weak_list123_sharp`: two labels do not suffice, for any `r ≥ 2` (the twin 6-cycle,
  `WeakWeighting/Sharp.lean`).
* `minimal_failing_disjoint` (Lemma 2): with vertex offsets and lists of at least three reals,
  a minimal failing set of edges is pairwise disjoint (`pairwise_disjoint_of_minimal` in
  `WeakWeighting/Disjoint.lean`).
* `weak_offsets` and `weak_offsets_sharp` (Theorem 2): with arbitrary vertex offsets, lists of
  `r + 1` reals suffice and lists of `r` reals can fail, for every `r ≥ 2`
  (`WeakWeighting/Offsets.lean`).
* `weak_signed` and `weak_signed_sharp` (Theorem 3): without offsets, lists of `r` arbitrary
  reals suffice for `r ≥ 3` (`WeakWeighting/Signed.lean`, with Step 1 in
  `WeakWeighting/Positive.lean`), and lists of three reals can fail for `r ≥ 4`
  (`WeakWeighting/Gadget.lean`).

The basic tools are in `WeakWeighting/Basic.lean`.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.WeakWeighting

open Hypergraph123

variable {α : Type} [Fintype α] (H : Hypergraph α) {r : ℕ}

/-- **Theorem 1.** An `r`-uniform hypergraph (`r ≥ 2`) with no isolated edge has a weak
weighting from any lists of three positive reals. -/
theorem weak_list123 (hr : 2 ≤ r) (uniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (notIsolated : ∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f)
    (L : H.edgeSet → Finset ℝ) (length : ∀ e, 2 < #(L e)) (pos : ∀ e, ∀ t ∈ L e, 0 < t) :
    ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
      ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v :=
  Hypergraph123.weak_list123 H hr uniform notIsolated L length pos

/-- **Theorem 1 is sharp.** For every `r ≥ 2` there is an `r`-uniform hypergraph with no
isolated edge that has no weak weighting from any common set of at most two reals. -/
theorem weak_list123_sharp (hr : 2 ≤ r) :
    ∃ (α : Type) (_ : Fintype α) (H : Hypergraph α), (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) ∧
      ∀ T : Finset ℝ, #T ≤ 2 → ¬ ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ T) ∧
        ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v :=
  twinCycle_sharp hr

/-- **Lemma 2** (reduction to disjoint edges). With vertex offsets `b` and lists of at least
three reals, an inclusion-minimal set `R` of edges whose tests cannot all be passed (with all edge
labels available) consists of pairwise disjoint edges. -/
theorem minimal_failing_disjoint (hr : 2 ≤ r) (uniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (b : α → ℝ) (L : H.edgeSet → Finset ℝ) (length : ∀ e, 2 < #(L e)) (R : Finset H.edgeSet)
    (fail : ¬ ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
      ∀ e ∈ R, ∃ u ∈ e.val, ∃ v ∈ e.val, b u + color H x u ≠ b v + color H x v)
    (minimal : ∀ T ⊂ R, ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
      ∀ e ∈ T, ∃ u ∈ e.val, ∃ v ∈ e.val, b u + color H x u ≠ b v + color H x v) :
    ∀ e ∈ R, ∀ f ∈ R, e ≠ f → Disjoint e.val f.val := by
  classical
  have key := pairwise_disjoint_of_minimal (verts_injective H) (by omega)
    (card_verts_eq H uniform) b L length
    (fun ⟨x, hx, hg⟩ ↦ fail ⟨x, hx, fun e he ↦ (good_verts_iff H b x e).mp (hg e he)⟩)
    (fun T hT ↦
      let ⟨x, hx, hg⟩ := minimal T hT
      ⟨x, hx, fun e he ↦ (good_verts_iff H b x e).mpr (hg e he)⟩)
  intro e he f hf hne
  have := key e he f hf hne
  rw [← Finset.disjoint_coe] at this
  simpa [verts] using this

/-- **Theorem 2**, upper bound: with arbitrary vertex offsets `b`, lists of `r + 1` reals
suffice for a weak weighting. -/
theorem weak_offsets (hr : 2 ≤ r) (uniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (notIsolated : ∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) (b : α → ℝ)
    (L : H.edgeSet → Finset ℝ) (length : ∀ e, r < #(L e)) :
    ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
      ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, b u + color H x u ≠ b v + color H x v := by
  classical
  obtain ⟨x, hx, hg⟩ := offsets_family (verts_injective H) hr (card_verts_eq H uniform)
    (exists_inc_verts H notIsolated) b L length
  exact ⟨x, hx, fun e he ↦ (good_verts_iff H b x ⟨e, he⟩).mp (hg _ (mem_univ _))⟩

/-- **Theorem 2**, lower bound: with vertex offsets, lists of `r` reals can fail, for every
`r ≥ 2`. -/
theorem weak_offsets_sharp (hr : 2 ≤ r) :
    ∃ (α : Type) (_ : Fintype α) (H : Hypergraph α), (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) ∧
      ∃ (b : α → ℝ) (L : H.edgeSet → Finset ℝ), (∀ e, #(L e) = r) ∧
        ¬ ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
          ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, b u + color H x u ≠ b v + color H x v :=
  offsets_sharp hr

/-- **Theorem 3**, upper bound: for `r ≥ 3`, lists of `r` arbitrary reals suffice for a weak
weighting. -/
theorem weak_signed (hr : 3 ≤ r) (uniform : ∀ e ∈ H.edgeSet, e.ncard = r)
    (notIsolated : ∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f)
    (L : H.edgeSet → Finset ℝ) (length : ∀ e, r ≤ #(L e)) :
    ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
      ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v := by
  classical
  obtain ⟨x, hx, hg⟩ := signed_family (verts_injective H) hr (card_verts_eq H uniform)
    (exists_inc_verts H notIsolated) L length
  refine ⟨x, hx, fun e he ↦ ?_⟩
  simpa using (good_verts_iff H (fun _ ↦ 0) x ⟨e, he⟩).mp (hg _ (mem_univ _))

/-- **Theorem 3**, lower bound: for every `r ≥ 4`, lists of three arbitrary reals can fail. -/
theorem weak_signed_sharp (hr : 4 ≤ r) :
    ∃ (α : Type) (_ : Fintype α) (H : Hypergraph α), (∀ e ∈ H.edgeSet, e.ncard = r) ∧
      (∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) ∧
      ∃ L : H.edgeSet → Finset ℝ, (∀ e, #(L e) = 3) ∧
        ¬ ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
          ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, color H x u ≠ color H x v :=
  signed_sharp hr

end LittleGrasshopper.WeakWeighting
