/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.Degrees
import TwoWeight.BoundedDegree

/-!
# Two Weights Suffice for Twin-Free Hypergraphs

Formalization of Note 0013. The statements are in `TwinFreeWeighting.Basic`. The vertex sums are
`Hypergraph123.color`, and the notions `IsWeakWeighting`, `TwinFree` and `degree` are in
`TwoWeight.Basic`.

* **Lemma 1** (repeated columns) is `repeated_columns` in `TwinFreeWeighting.Columns`. The tests are
  chosen in `TwinFreeWeighting.Select`, and **Lemma 2** (few tests at every edge) follows from
  `exists_prune` there.
* **Lemma 3** (rounding) is `exists_rounding`, and **Lemma 6** (signs) is `exists_signs`. Both are
  in `TwinFreeWeighting.Rounding`.
* **Lemma 4** (the undecided edges) is split into `exists_sparse` in `TwinFreeWeighting.Sparse`, for
  the first set, and `exists_thin` in `TwinFreeWeighting.Rounding`, for the others.
* **Lemma 5** (the first stage) is `first_stage` in `TwinFreeWeighting.FirstStage`. The
  anticoncentration bounds are in `TwinFreeWeighting.Anti`.
* **Lemma 7** (the pair tests) is `pair_stage` in `TwinFreeWeighting.Pairs`.
* **Lemma 8** (the separated sets) is `stage_step` in `TwinFreeWeighting.Stage`.
* **Theorems 2 and 3** for families of edges are `exists_labeling` in `TwinFreeWeighting.Main` and
  `exists_labeling_degrees` in `TwinFreeWeighting.Degrees`. This file translates them to
  hypergraphs.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

section Transfer

variable {α : Type} [Fintype α] (H : Hypergraph α)

open scoped Classical in
/-- The vertex sums of the family `edgeFinset H` are the colors of `H`. -/
theorem vsum_edgeFinset (a b : H.edgeSet → ℝ) (c : α → ℝ) (ω : H.edgeSet → Bool) (v : α) :
    vsum (edgeFinset H) a b c ω v = c v + color H (lab a b ω) v := by
  simp [vsum, color, inc, sum_filter]

open scoped Classical in
/-- If the test of all vertices of an edge passes, then two vertex sums on the edge differ. -/
theorem exists_ne_of_not_mono {a b : H.edgeSet → ℝ} {c : α → ℝ} {ω : H.edgeSet → Bool}
    {e : H.edgeSet} (h : ¬ Mono (edgeFinset H) a b c (edgeFinset H e) ω) :
    ∃ u ∈ e.val, ∃ v ∈ e.val,
      c u + color H (lab a b ω) u ≠ c v + color H (lab a b ω) v := by
  simp only [Mono, not_forall] at h
  obtain ⟨u, hu, v, hv, huv⟩ := h
  rw [vsum_edgeFinset, vsum_edgeFinset] at huv
  exact ⟨u, (mem_edgeFinset H).mp hu, v, (mem_edgeFinset H).mp hv, huv⟩

end Transfer

/-- **Theorem 2**: lists of two bounded and separated labels. -/
theorem boundedLists : BoundedLists := by
  intro C δ _ hδ
  obtain ⟨R, hR⟩ := exists_labeling ⌈C⌉₊ δ hδ
  refine ⟨R, fun r hr α _ H uniform twin a b hab ↦ ?_⟩
  classical
  obtain ⟨ω, hω⟩ := hR r hr a b (fun e ↦ (card_edgeFinset H e).trans (uniform _ e.property))
    (twin_edgeFinset H twin)
    fun f ↦ ⟨(hab f).1, (hab f).2.1, (hab f).2.2.trans (Nat.le_ceil C)⟩
  refine ⟨lab a b ω, fun e ↦ ?_, fun e he ↦ ?_⟩
  · rw [lab]
    split_ifs <;> simp
  · simpa using exists_ne_of_not_mono H (hω ⟨e, he⟩)

/-- **Theorem 1**: the labels `1` and `2`. This is a case of Theorem 2. -/
theorem twoWeights : TwoWeights := by
  obtain ⟨R, hR⟩ := boundedLists 2 1 (by norm_num) one_pos
  refine ⟨R, fun r hr α _ H uniform twin ↦ ?_⟩
  exact hR r hr α H uniform twin (fun _ ↦ 1) (fun _ ↦ 2) fun _ ↦ by norm_num

/-- **Theorem 3**: any lists of two labels, for polynomial degrees. -/
theorem polynomialDegrees : PolynomialDegrees := by
  intro D
  obtain ⟨R, hR⟩ := exists_labeling_degrees D
  refine ⟨R, fun r hr α _ H uniform twin hdeg L c hL ↦ ?_⟩
  classical
  have hpair : ∀ e, ∃ a b : ℝ, a < b ∧ L e = {a, b} := by
    intro e
    obtain ⟨x, y, hxy, h⟩ := card_eq_two.mp (hL e)
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨x, y, hlt, h⟩
    · exact ⟨y, x, hlt, h.trans (pair_comm x y)⟩
  choose a b hab hLab using hpair
  obtain ⟨ω, hω⟩ := hR r hr a b c (fun e ↦ (card_edgeFinset H e).trans (uniform _ e.property))
    (twin_edgeFinset H twin) hab fun v ↦ (card_filter_eq_degree H v).trans_le (hdeg v)
  refine ⟨lab a b ω, fun e ↦ ?_, fun e he ↦ exists_ne_of_not_mono H (hω ⟨e, he⟩)⟩
  rw [hLab e, lab]
  split_ifs <;> simp

end LittleGrasshopper.TwinFreeWeighting
