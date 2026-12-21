/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib.Combinatorics.Hall.Basic
import WeakWeighting.Basic

/-!
# Sums with positive coefficients

Step 1 of the proof of Theorem 3 of Note 0010. Requirements `∑_{j ∈ S i} x j ≠ κ i` can all be
met from lists of more than `c` reals if every `s` of them involve at least `|s| / c` variables
(`exists_positive`): Hall's theorem assigns to each requirement one of its variables, using no
variable more than `c` times, and since all coefficients are `1`, the corresponding monomial of
the product of the sums does not cancel, so Alon's Combinatorial Nullstellensatz applies.

The Hall condition holds with `c = r - 1` when every variable occurs in at most `r ≥ 3`
requirements and, apart from one exceptional requirement, no two requirements are the same
single variable (`hall_of_count`).
-/

noncomputable section

open Finset MvPolynomial Saxton

namespace LittleGrasshopper.WeakWeighting

variable {J : Type} [DecidableEq J]

omit [DecidableEq J] in
/-- A monomial of `∏ᵢ ∑_{j ∈ S i} X j` that picks a variable of each sum has a positive
coefficient. -/
theorem coeff_prod_pos {ι : Type} [Fintype ι] (S : ι → Finset J) (g : ι → J)
    (hg : ∀ i, g i ∈ S i) :
    0 < (∏ i, ∑ j ∈ S i, (X j : MvPolynomial J ℝ)).coeff (∑ i, Finsupp.single (g i) 1) := by
  classical
  rw [prod_univ_sum, coeff_sum]
  have term (p : ι → J) : (∏ i, (X (p i) : MvPolynomial J ℝ)) =
      monomial (∑ i, Finsupp.single (p i) 1) 1 := by
    rw [monomial_sum_one]
    rfl
  simp only [term, coeff_monomial]
  refine lt_of_lt_of_le zero_lt_one ?_
  have := single_le_sum (s := Fintype.piFinset S) (f := fun p : ι → J ↦
    if ∑ i, Finsupp.single (p i) 1 = ∑ i, Finsupp.single (g i) 1 then (1 : ℝ) else 0)
    (fun _ _ ↦ by split <;> norm_num) (Fintype.mem_piFinset.mpr hg)
  simpa using this

variable [Finite J]

/-- **Step 1.** Requirements with positive coefficients can be met from lists of more than `c`
reals if every `s` of them involve at least `|s| / c` variables. -/
theorem exists_positive {I : Type} (S : I → Finset J) (κ : I → ℝ) (R : Finset I) (c : ℕ)
    (hall : ∀ s ⊆ R, #s ≤ c * #(s.biUnion S)) (L : J → Finset ℝ) (hL : ∀ j, c < #(L j)) :
    ∃ x : J → ℝ, (∀ j, x j ∈ L j) ∧ ∀ i ∈ R, ∑ j ∈ S i, x j ≠ κ i := by
  classical
  have := Fintype.ofFinite J
  -- Hall's theorem for `c` copies of each variable.
  let t : R → Finset (J × Fin c) := fun i ↦ S i ×ˢ univ
  have ht : ∀ s : Finset R, #s ≤ #(s.biUnion t) := by
    intro s
    have hs : s.biUnion t = (s.map (Function.Embedding.subtype _)).biUnion S ×ˢ univ := by
      ext ⟨j, k⟩
      simp [t]
    rw [hs, card_product, card_univ, Fintype.card_fin, mul_comm]
    have := hall (s.map (Function.Embedding.subtype _)) fun i hi ↦ by
      simp only [mem_map, Function.Embedding.coe_subtype] at hi
      obtain ⟨i', -, rfl⟩ := hi
      exact i'.prop
    rwa [card_map] at this
  obtain ⟨f, finj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp ht
  have hg (i : R) : (f i).1 ∈ S i := (mem_product.mp (hf i)).1
  let d : J →₀ ℕ := ∑ i, Finsupp.single (f i).1 1
  have hd (j : J) : d j ≤ c := by
    have : d j = #{i | (f i).1 = j} := by
      rw [card_filter]
      simp [d, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [this]
    calc #{i | (f i).1 = j} ≤ #(univ : Finset (Fin c)) := by
          refine card_le_card_of_injOn (fun i ↦ (f i).2) (fun _ _ ↦ mem_univ _) ?_
          intro i hi i' hi' h
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
          exact finj (Prod.ext (hi.trans hi'.symm) h)
      _ = c := by simp
  have deg : d.degree = #(univ : Finset R) := by
    simp [d, map_sum, Finsupp.degree_single]
  -- The polynomial `∏ᵢ (∑_{j ∈ S i} X j - κ i)`.
  let A : R → J → ℝ := fun i j ↦ if j ∈ S i then 1 else 0
  let P := affinePoly A (fun i ↦ -κ i) univ univ
  have hp : P.coeff d ≠ 0 := by
    unfold P
    rw [affine_top A _ univ univ deg]
    have : product (flip A) univ univ = ∏ i : R, ∑ j ∈ S i, (X j : MvPolynomial J ℝ) := by
      refine prod_congr rfl fun i _ ↦ ?_
      simp only [col, flip, A]
      rw [← sum_subset (subset_univ (S i)) fun j _ hj ↦ by simp [hj]]
      exact sum_congr rfl fun j hj ↦ by simp [hj]
    rw [this]
    exact (coeff_prod_pos (fun i : R ↦ S i) _ hg).ne'
  have htot : P.totalDegree = d.degree :=
    le_antisymm ((deg_affine _ _ _ _).trans_eq deg.symm) (le_totalDegree (mem_support_iff.mpr hp))
  obtain ⟨x, hx, hz⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P d hp htot L
    fun j ↦ (hd j).trans_lt (hL j)
  refine ⟨x, hx, fun i hi heq ↦ ?_⟩
  simp only [P, affinePoly, map_prod, prod_ne_zero_iff] at hz
  apply hz ⟨i, hi⟩ (mem_univ _)
  simp [col, flip, A, ← heq]

omit [Finite J] in
/-- **Step 1, counting.** If every variable occurs in at most `r ≥ 3` requirements, and apart
from one exceptional requirement `q₀` no two requirements are the same single variable, then
every `s` requirements involve at least `|s| / (r - 1)` variables. -/
theorem hall_of_count (Q : Finset (Finset J × ℝ)) {r : ℕ} (hr : 3 ≤ r)
    (ne : ∀ q ∈ Q, q.1.Nonempty) (occ : ∀ j, #{q ∈ Q | j ∈ q.1} ≤ r)
    (q₀ : Finset J × ℝ) (single : ∀ j, #{q ∈ Q.erase q₀ | q.1 = {j}} ≤ 1) :
    ∀ s ⊆ Q, #s ≤ (r - 1) * #(s.biUnion Prod.fst) := by
  intro s hs
  set D := s.biUnion Prod.fst
  -- Double counting the occurrences of variables.
  have h1 : ∑ q ∈ s, #q.1 ≤ r * #D := by
    have e1 : ∀ q ∈ s, #q.1 = ∑ j ∈ D, if j ∈ q.1 then 1 else 0 := by
      intro q hq
      rw [← card_filter]
      congr 1
      ext j
      simp only [mem_filter, D, mem_biUnion]
      exact ⟨fun h ↦ ⟨⟨q, hq, h⟩, h⟩, fun h ↦ h.2⟩
    rw [sum_congr rfl e1, sum_comm]
    calc ∑ j ∈ D, ∑ q ∈ s, (if j ∈ q.1 then 1 else 0) ≤ ∑ _j ∈ D, r :=
          sum_le_sum fun j _ ↦ by
            rw [← card_filter]
            exact (card_le_card (filter_subset_filter _ hs)).trans (occ j)
      _ = r * #D := by rw [sum_const, smul_eq_mul, mul_comm]
  -- At most `|D| + 1` requirements of `s` are a single variable.
  let s₁ := s.filter fun q ↦ #q.1 = 1
  have h2 : #s₁ ≤ #D + 1 := by
    have : s₁.erase q₀ ⊆ D.biUnion fun j ↦ {q ∈ Q.erase q₀ | q.1 = {j}} := by
      intro q hq
      obtain ⟨hq₀, hq⟩ := mem_erase.mp hq
      obtain ⟨hqs, hq1⟩ := mem_filter.mp hq
      obtain ⟨j, hj⟩ := card_eq_one.mp hq1
      refine mem_biUnion.mpr ⟨j, mem_biUnion.mpr ⟨q, hqs, by simp [hj]⟩, ?_⟩
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hq₀, hs hqs⟩, hj⟩
    have := (card_le_card this).trans card_biUnion_le
    have h3 : ∑ j ∈ D, #{q ∈ Q.erase q₀ | q.1 = {j}} ≤ #D := by
      simpa using sum_le_sum fun j (_ : j ∈ D) ↦ single j
    have := pred_card_le_card_erase (s := s₁) (a := q₀)
    omega
  -- Every other requirement has at least two variables.
  have h3 : 2 * #s ≤ ∑ q ∈ s, #q.1 + #s₁ := by
    rw [card_eq_sum_ones s, mul_sum, card_eq_sum_ones s₁, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun q hq ↦ ?_
    have := card_pos.mpr (ne q (hs hq))
    split <;> omega
  rcases s.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  have hD : 1 ≤ #D := by
    obtain ⟨j, hj⟩ := ne q (hs hq)
    exact card_pos.mpr ⟨j, mem_biUnion.mpr ⟨q, hq, hj⟩⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  have : (k + 3 + 1) * #D + 1 ≤ 2 * ((k + 3 - 1) * #D) + 1 := by
    have : k + 3 - 1 = k + 2 := by omega
    rw [this]
    nlinarith
  nlinarith

/-- **Step 1** with the counting: requirements with positive coefficients can be met from lists
of `r ≥ 3` reals if every variable occurs in at most `r` of them and, apart from one exceptional
requirement `q₀`, no two of them are the same single variable. -/
theorem stepOne {r : ℕ} (hr : 3 ≤ r) (Q : Finset (Finset J × ℝ))
    (ne : ∀ q ∈ Q, q.1.Nonempty) (occ : ∀ j, #{q ∈ Q | j ∈ q.1} ≤ r) (q₀ : Finset J × ℝ)
    (single : ∀ j, #{q ∈ Q.erase q₀ | q.1 = {j}} ≤ 1) (L : J → Finset ℝ)
    (hL : ∀ j, r ≤ #(L j)) : ∃ x : J → ℝ, (∀ j, x j ∈ L j) ∧ ∀ q ∈ Q, ∑ j ∈ q.1, x j ≠ q.2 :=
  exists_positive Prod.fst Prod.snd Q (r - 1) (hall_of_count Q hr ne occ q₀ single) L
    fun j ↦ by have := hL j; omega

end LittleGrasshopper.WeakWeighting
