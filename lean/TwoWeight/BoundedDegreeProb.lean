/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Two local lemmas for fair coins

The outcomes are the functions `ι → Bool`, all equally likely, so that probabilities are
ratios of counts. An event `B` has a *fiber bound* `c` on a set `P` of coordinates if, whatever
the coordinates outside `P`, at most a fraction `c` of the completions on `P` lie in `B`.

* `card_inter_le`: an event with fiber bound `c` on `P` has conditional probability at most `c`
  given any event that only depends on the coordinates outside `P`.
* `exists_good_symm`: the symmetric Lovász local lemma, in the form `p ≤ x (1 - x)^Δ`.
* `exists_good_weighted`: a weighted variant, where each event has a fiber bound `q / 2` on at
  most `K` coordinates, and the weights of the events that depend on any one coordinate sum to
  at most `ρ` with `K ρ ≤ 1 / 2`.
-/

open Finset

namespace LittleGrasshopper.TwoWeight.Bounded

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The outcomes that agree with `ω` outside `P`. -/
def fiber (P : Finset ι) (ω : ι → Bool) : Finset (ι → Bool) :=
  Fintype.piFinset fun i ↦ if i ∈ P then univ else {ω i}

theorem mem_fiber {P : Finset ι} {ω ω' : ι → Bool} :
    ω' ∈ fiber P ω ↔ ∀ i ∉ P, ω' i = ω i := by
  simp only [fiber, Fintype.mem_piFinset]
  constructor
  · intro h i hi
    simpa [hi] using h i
  · intro h i
    by_cases hi : i ∈ P <;> simp [hi, h]

theorem card_fiber (P : Finset ι) (ω : ι → Bool) : #(fiber P ω) = 2 ^ #P := by
  simp only [fiber, Fintype.card_piFinset, apply_ite card, card_univ, Fintype.card_bool,
    card_singleton]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- The event `A` is determined by the coordinates in `W`. -/
def DependsOn (A : Finset (ι → Bool)) (W : Finset ι) : Prop :=
  ∀ ω ω', (∀ i ∈ W, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

/-- An event with fiber bound `c` on `P` has conditional probability at most `c` given an event
that is determined by the coordinates outside `P`. -/
theorem card_inter_le {B C : Finset (ι → Bool)} {P : Finset ι} {c : ℝ}
    (hB : ∀ ω, (#(B ∩ fiber P ω) : ℝ) ≤ c * 2 ^ #P)
    (hC : ∀ ω ω', (∀ i ∉ P, ω i = ω' i) → (ω ∈ C ↔ ω' ∈ C)) :
    (#(B ∩ C) : ℝ) ≤ c * #C := by
  have key : ∑ ω ∈ C, #(B ∩ fiber P ω) = 2 ^ #P * #(B ∩ C) := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := C) (t := B) (fun ω ω' ↦ ω' ∈ fiber P ω)
    simp only [bipartiteAbove, bipartiteBelow, filter_mem_eq_inter] at h
    rw [h, card_eq_sum_ones (B ∩ C), mul_sum, mul_one, ← sum_filter_add_sum_filter_not B (· ∈ C),
      filter_mem_eq_inter]
    have h0 : ∑ ω' ∈ B with ω' ∉ C, #{ω ∈ C | ω' ∈ fiber P ω} = 0 := by
      refine sum_eq_zero fun ω' hω' ↦ card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
      intro ω hω hf
      rw [mem_fiber] at hf
      exact (mem_filter.mp hω').2 ((hC ω ω' fun i hi ↦ (hf i hi).symm).mp hω)
    rw [h0, add_zero]
    refine sum_congr rfl fun ω' hω' ↦ ?_
    rw [← card_fiber P ω']
    congr 1
    ext ω
    simp only [mem_filter, mem_fiber]
    constructor
    · exact fun h i hi ↦ (h.2 i hi).symm
    · intro h
      exact ⟨(hC ω' ω fun i hi ↦ (h i hi).symm).mp (mem_inter.mp hω').2,
        fun i hi ↦ (h i hi).symm⟩
  have hpos : (0 : ℝ) < 2 ^ #P := by positivity
  have : (2 : ℝ) ^ #P * #(B ∩ C) ≤ 2 ^ #P * (c * #C) := by
    have := sum_le_sum fun ω (_ : ω ∈ C) ↦ hB ω
    rw [sum_const, nsmul_eq_mul] at this
    have key' : ((∑ ω ∈ C, #(B ∩ fiber P ω) : ℕ) : ℝ) = 2 ^ #P * #(B ∩ C) := by
      rw [key]
      push_cast
      ring
    push_cast at key'
    linarith
  exact le_of_mul_le_mul_left this hpos

variable {κ : Type*} [DecidableEq κ]

/-- The outcomes that avoid every event `B j` with `j ∈ S`. -/
def good (B : κ → Finset (ι → Bool)) (S : Finset κ) : Finset (ι → Bool) :=
  univ.filter fun ω ↦ ∀ j ∈ S, ω ∉ B j

theorem good_anti (B : κ → Finset (ι → Bool)) {S T : Finset κ} (h : S ⊆ T) :
    good B T ⊆ good B S := by
  intro ω hω
  simp only [good, mem_filter, mem_univ, true_and] at hω ⊢
  exact fun j hj ↦ hω j (h hj)

theorem card_good_insert (B : κ → Finset (ι → Bool)) (S : Finset κ) (j : κ) :
    (#(good B (insert j S)) : ℝ) = #(good B S) - #(B j ∩ good B S) := by
  have h : good B (insert j S) = good B S \ (B j ∩ good B S) := by
    ext ω
    simp only [good, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp, mem_sdiff,
      mem_inter]
    tauto
  rw [h, card_sdiff_of_subset inter_subset_right]
  rw [Nat.cast_sub (card_le_card inter_subset_right)]

/-- The events `B j` with `j ∈ S` are determined by the coordinates outside `P`. -/
theorem good_dependsOff (B : κ → Finset (ι → Bool)) (W : κ → Finset ι) {S : Finset κ}
    {P : Finset ι} (hdep : ∀ j ∈ S, DependsOn (B j) (W j)) (hdisj : ∀ j ∈ S, Disjoint (W j) P) :
    ∀ ω ω', (∀ i ∉ P, ω i = ω' i) → (ω ∈ good B S ↔ ω' ∈ good B S) := by
  intro ω ω' h
  simp only [good, mem_filter, mem_univ, true_and]
  refine forall₂_congr fun j hj ↦ not_congr (hdep j hj ω ω' fun i hi ↦ h i ?_)
  exact disjoint_left.mp (hdisj j hj) hi

theorem good_empty_nonempty (B : κ → Finset (ι → Bool)) : (good B ∅).Nonempty :=
  ⟨fun _ ↦ false, by simp [good]⟩

/-- If every event has conditional probability less than one given any set of the others,
some outcome avoids them all. -/
theorem good_nonempty_of (B : κ → Finset (ι → Bool)) (T : Finset κ) (y : κ → ℝ)
    (hy : ∀ j ∈ T, y j < 1)
    (h : ∀ S ⊆ T, ∀ j ∈ T, j ∉ S → (#(B j ∩ good B S) : ℝ) ≤ y j * #(good B S)) :
    (good B T).Nonempty := by
  suffices ∀ S ⊆ T, 0 < #(good B S) from card_pos.mp (this T subset_rfl)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ ↦ card_pos.mpr (good_empty_nonempty B)
  | insert j S hj ih =>
    intro hS
    have hjT := hS (mem_insert_self j S)
    have hST : S ⊆ T := (subset_insert j S).trans hS
    have h1 := ih hST
    have h2 := h S hST j hjT hj
    have h3 := card_good_insert B S j
    have : (0 : ℝ) < #(good B (insert j S)) := by
      have : (0 : ℝ) < #(good B S) := by exact_mod_cast h1
      nlinarith [hy j hjT]
    exact_mod_cast this

/-- **The symmetric local lemma.** Every event `B i` has fiber bound `p` on a set `P i` that
is disjoint from the coordinates `W j` that determine the events `B j` outside a set `N i`
of at most `Δ` exceptions. If `p ≤ x (1 - x)^Δ` with `0 ≤ x < 1`, some outcome avoids every
event. -/
theorem exists_good_symm (T : Finset κ) (B : κ → Finset (ι → Bool)) (W P : κ → Finset ι)
    (N : κ → Finset κ) (p x : ℝ) (Δ : ℕ)
    (hdep : ∀ i ∈ T, DependsOn (B i) (W i))
    (hfib : ∀ i ∈ T, ∀ ω, (#(B i ∩ fiber (P i) ω) : ℝ) ≤ p * 2 ^ #(P i))
    (hN : ∀ i ∈ T, #(N i) ≤ Δ)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, j ≠ i → j ∉ N i → Disjoint (W j) (P i))
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hp : p ≤ x * (1 - x) ^ Δ) :
    (good B T).Nonempty := by
  have claim : ∀ S ⊆ T, ∀ i ∈ T, i ∉ S → (#(B i ∩ good B S) : ℝ) ≤ x * #(good B S) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
    intro hST i hi hiS
    set S₁ := S.filter (· ∈ N i)
    set S₂ := S.filter (· ∉ N i)
    have h₂ : (#(B i ∩ good B S₂) : ℝ) ≤ p * #(good B S₂) := by
      refine card_inter_le (hfib i hi) (good_dependsOff B W ?_ ?_)
      · exact fun j hj ↦ hdep j (hST (mem_filter.mp hj).1)
      · intro j hj
        obtain ⟨hjS, hjN⟩ := mem_filter.mp hj
        exact hdisj i hi j (hST hjS) (fun h ↦ hiS (h ▸ hjS)) hjN
    have chain : ∀ U ⊆ S₁, (1 - x) ^ #U * #(good B S₂) ≤ (#(good B (S₂ ∪ U)) : ℝ) := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | insert j U hjU ihU =>
        intro hU
        have hjS₁ := hU (mem_insert_self j U)
        have hUS₁ : U ⊆ S₁ := (subset_insert j U).trans hU
        obtain ⟨hjS, hjN⟩ := mem_filter.mp hjS₁
        have hRS : S₂ ∪ U ⊂ S := by
          refine ssubset_iff_subset_ne.mpr ⟨union_subset (filter_subset _ _)
            (hUS₁.trans (filter_subset _ _)), fun h ↦ ?_⟩
          rw [← h] at hjS
          rcases mem_union.mp hjS with h' | h'
          · exact (mem_filter.mp h').2 hjN
          · exact hjU h'
        have hjR : j ∉ S₂ ∪ U := fun h ↦ (ssubset_iff_subset_ne.mp hRS).2 (by
          rcases mem_union.mp h with h' | h'
          · exact absurd hjN (mem_filter.mp h').2
          · exact absurd h' hjU)
        have hIH := ih _ hRS (hRS.subset.trans hST) j (hST hjS) hjR
        have hins : S₂ ∪ insert j U = insert j (S₂ ∪ U) := by
          ext; simp only [mem_union, mem_insert]; tauto
        rw [hins, card_good_insert, card_insert_of_notMem hjU, pow_succ]
        have := ihU hUS₁
        have h1x : 0 ≤ 1 - x := by linarith
        nlinarith
    have hS : S₂ ∪ S₁ = S := filter_union_filter_neg_eq _ _ |>.symm.trans
      (by rw [union_comm]) |>.symm
    have hc := chain S₁ subset_rfl
    rw [hS] at hc
    have hsub : B i ∩ good B S ⊆ B i ∩ good B S₂ :=
      inter_subset_inter_left (good_anti B (filter_subset _ _))
    have h1 : (#(B i ∩ good B S) : ℝ) ≤ #(B i ∩ good B S₂) := by
      exact_mod_cast card_le_card hsub
    have hpow : (1 - x) ^ Δ ≤ (1 - x) ^ #S₁ :=
      pow_le_pow_of_le_one (by linarith) (by linarith)
        ((card_le_card (filter_subset_of_mem _)).trans (hN i hi))
    have hg : (0 : ℝ) ≤ #(good B S₂) := Nat.cast_nonneg _
    calc (#(B i ∩ good B S) : ℝ) ≤ p * #(good B S₂) := h1.trans h₂
      _ ≤ x * (1 - x) ^ Δ * #(good B S₂) := mul_le_mul_of_nonneg_right hp hg
      _ ≤ x * ((1 - x) ^ #S₁ * #(good B S₂)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hg) hx0
      _ ≤ x * #(good B S) := mul_le_mul_of_nonneg_left hc hx0
  exact good_nonempty_of B T (fun _ ↦ x) (fun _ _ ↦ hx1) claim

/-- **The weighted local lemma.** Every event `B i` is determined by the coordinates `W i`, and
has fiber bound `q i / 2` on a set `P i` of at most `K` coordinates. If the weights `q i` of the
events determined by any one coordinate sum to at most `ρ`, with `K ρ ≤ 1 / 2` and each
`q i < 1`, some outcome avoids every event. -/
theorem exists_good_weighted (T : Finset κ) (B : κ → Finset (ι → Bool)) (W P : κ → Finset ι)
    (q : κ → ℝ) (K : ℕ) (ρ : ℝ)
    (hdep : ∀ i ∈ T, DependsOn (B i) (W i))
    (hfib : ∀ i ∈ T, ∀ ω, (#(B i ∩ fiber (P i) ω) : ℝ) ≤ q i / 2 * 2 ^ #(P i))
    (hP : ∀ i ∈ T, #(P i) ≤ K)
    (hρ : ∀ k, ∑ i ∈ T with k ∈ W i, q i ≤ ρ) (hρ0 : 0 ≤ ρ) (hKρ : K * ρ ≤ 1 / 2)
    (hq0 : ∀ i ∈ T, 0 ≤ q i) (hq1 : ∀ i ∈ T, q i < 1) :
    (good B T).Nonempty := by
  have claim : ∀ S ⊆ T, ∀ i ∈ T, i ∉ S → (#(B i ∩ good B S) : ℝ) ≤ q i * #(good B S) := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
    intro hST i hi _
    set S' := S.filter fun g ↦ Disjoint (W g) (P i)
    have h' : (#(B i ∩ good B S') : ℝ) ≤ q i / 2 * #(good B S') := by
      refine card_inter_le (hfib i hi) (good_dependsOff B W ?_ ?_)
      · exact fun j hj ↦ hdep j (hST (mem_filter.mp hj).1)
      · exact fun j hj ↦ (mem_filter.mp hj).2
    have hsub : B i ∩ good B S ⊆ B i ∩ good B S' :=
      inter_subset_inter_left (good_anti B (filter_subset _ _))
    have h1 : (#(B i ∩ good B S) : ℝ) ≤ #(B i ∩ good B S') := by
      exact_mod_cast card_le_card hsub
    have hqi := hq0 i hi
    by_cases hS : S' = S
    · rw [hS] at h'
      have : (0 : ℝ) ≤ #(good B S) := Nat.cast_nonneg _
      calc (#(B i ∩ good B S) : ℝ) ≤ q i / 2 * #(good B S) := by rw [← hS] at h1 ⊢; exact h1.trans h'
        _ ≤ q i * #(good B S) := by nlinarith
    have hS' : S' ⊂ S := ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, hS⟩
    have hIH : ∀ g ∈ S \ S', (#(B g ∩ good B S') : ℝ) ≤ q g * #(good B S') := by
      intro g hg
      obtain ⟨hgS, hgS'⟩ := mem_sdiff.mp hg
      exact ih _ hS' (hS'.subset.trans hST) g (hST hgS) hgS'
    -- The dropped events have small total weight.
    have hsum : ∑ g ∈ S \ S', q g ≤ 1 / 2 := by
      calc ∑ g ∈ S \ S', q g
          ≤ ∑ g ∈ S \ S', ∑ k ∈ P i, if k ∈ W g then q g else 0 := by
            refine sum_le_sum fun g hg ↦ ?_
            obtain ⟨hgS, hgS'⟩ := mem_sdiff.mp hg
            have hnd : ¬ Disjoint (W g) (P i) := fun h ↦ hgS' (mem_filter.mpr ⟨hgS, h⟩)
            obtain ⟨k, hkW, hkP⟩ := not_disjoint_iff.mp hnd
            have hqg := hq0 g (hST hgS)
            calc q g = if k ∈ W g then q g else 0 := by simp [hkW]
              _ ≤ ∑ k ∈ P i, if k ∈ W g then q g else 0 :=
                single_le_sum (f := fun k ↦ if k ∈ W g then q g else 0)
                  (fun k _ ↦ by split_ifs <;> simp [hqg]) hkP
        _ = ∑ k ∈ P i, ∑ g ∈ S \ S' with k ∈ W g, q g := by
            rw [sum_comm]
            exact sum_congr rfl fun k _ ↦ (sum_filter _ _).symm
        _ ≤ ∑ k ∈ P i, ∑ g ∈ T with k ∈ W g, q g := by
            refine sum_le_sum fun k _ ↦ sum_le_sum_of_subset_of_nonneg ?_ ?_
            · exact filter_subset_filter _ (sdiff_subset.trans hST)
            · exact fun g hg _ ↦ hq0 g (mem_filter.mp hg).1
        _ ≤ ∑ _k ∈ P i, ρ := sum_le_sum fun k _ ↦ hρ k
        _ = #(P i) * ρ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ K * ρ := mul_le_mul_of_nonneg_right (by exact_mod_cast hP i hi) hρ0
        _ ≤ 1 / 2 := hKρ
    -- Hence avoiding them costs at most a factor of two.
    have hlost : (#(good B S') : ℝ) - #(good B S) ≤ ∑ g ∈ S \ S', (#(B g ∩ good B S') : ℝ) := by
      have hsub' : good B S ⊆ good B S' := good_anti B (filter_subset _ _)
      have hcover : good B S' \ good B S ⊆ (S \ S').biUnion fun g ↦ B g ∩ good B S' := by
        intro ω hω
        obtain ⟨hω', hωS⟩ := mem_sdiff.mp hω
        simp only [good, mem_filter, mem_univ, true_and, not_forall, not_not] at hω' hωS
        obtain ⟨g, hgS, hgB⟩ := hωS
        refine mem_biUnion.mpr ⟨g, mem_sdiff.mpr ⟨hgS, fun hg ↦ hω' g hg hgB⟩, ?_⟩
        exact mem_inter.mpr ⟨hgB, by simpa [good] using hω'⟩
      have hc1 := card_le_card hcover
      have hc2 := card_biUnion_le (s := S \ S') (t := fun g ↦ B g ∩ good B S')
      have hc3 : #(good B S' \ good B S) + #(good B S) = #(good B S') :=
        card_sdiff_add_card_eq_card hsub'
      have : (#(good B S') : ℝ) - #(good B S) = #(good B S' \ good B S) := by
        rw [← hc3]; push_cast; ring
      rw [this]
      exact_mod_cast hc1.trans hc2
    have hhalf : (#(good B S') : ℝ) ≤ 2 * #(good B S) := by
      have : ∑ g ∈ S \ S', (#(B g ∩ good B S') : ℝ) ≤ ∑ g ∈ S \ S', q g * #(good B S') :=
        sum_le_sum hIH
      rw [← sum_mul] at this
      have hg0 : (0 : ℝ) ≤ #(good B S') := Nat.cast_nonneg _
      nlinarith
    calc (#(B i ∩ good B S) : ℝ) ≤ q i / 2 * #(good B S') := h1.trans h'
      _ ≤ q i / 2 * (2 * #(good B S)) := mul_le_mul_of_nonneg_left hhalf (by linarith)
      _ = q i * #(good B S) := by ring
  exact good_nonempty_of B T q hq1 claim

end LittleGrasshopper.TwoWeight.Bounded
