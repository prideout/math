/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.MatchingNibble
import Gracious.MatchingRandom

/-!
# Matchings in weighted hypergraphs

A weighted version of the theorem of Pippenger and Spencer (`exists_matching`): if the edges of a
hypergraph have bounded size and weights such that all degrees are at most `1` and the codegrees
are small, both up to a small error on average, then there is a matching whose cost is at least the
weighted sum of all costs, up to a small error.

The proof first makes all degrees equal to `1`: it scales down the edges at vertices of larger
degree, and it adds edges with a single vertex and no cost. Then it applies
`Nibble.exists_steps` with a small step length.

In `exists_restricted_matching` the edges of the matching must also meet demands on random choices,
which are independent for different blocks. Its proof multiplies the weight of every edge by the
inverse of the probability that its demands are met, or by `0` if they are not met. Second moments
show that for some choices the degrees and the costs are close to their averages
(`Nibble.exists_badness_le`), so that `exists_matching` applies.
-/

open Finset

namespace LittleGrasshopper.Gracious

namespace Nibble

theorem one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (T : ℕ) : (1 + x) ^ T ≤ Real.exp (T * x) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) T

/-- The theorem for hypergraphs in which all degrees are `1`. -/
theorem exists_matching_of_deg_eq_one (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) : ∃ δ > (0 : ℝ),
    ∀ {ι El : Type} [Fintype ι] [Fintype El] [DecidableEq El] (e : ι → Finset El) (w c : ι → ℝ),
      (∀ i, (e i).Nonempty) → (∀ i, #(e i) ≤ k) → (∀ i, 0 ≤ w i) → (∀ i, 0 ≤ c i) →
      (∀ i, c i ≤ 1) → (∀ g, deg e w g = 1) → codegSum e w ≤ δ * Fintype.card El →
      ∃ M : Finset ι, (∀ i ∈ M, 0 < w i) ∧ (M : Set ι).PairwiseDisjoint e ∧
        ∑ i, w i * c i - ζ * Fintype.card El ≤ ∑ i ∈ M, c i := by
  obtain ⟨τ, hτ⟩ := exists_nat_ge (4 / ζ)
  have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le (by positivity) hτ
  have hexp : Real.exp (-τ) ≤ ζ / 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith [Real.add_one_le_exp (τ : ℝ)]
  set R := Real.exp (k * τ) with hR
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hR0 : 0 < R := by linarith
  set β := ζ / (4 * R * τ) with hβ
  have hβ0 : 0 < β := by positivity
  set A := R / β * Real.exp ((2 * R + 1) * τ) with hA
  have hA0 : 0 < A := by positivity
  set Q := 24 * A * k * R ^ 3 * τ + 1 with hQ
  have hQ0 : 0 < Q := by positivity
  refine ⟨ζ / Q, by positivity, ?_⟩
  intro ι El _ _ _ e w c he hk hw hc hc1 hdeg hS
  set n : ℝ := (Fintype.card El : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  set B := k ^ 2 * R ^ 2 + A * (2 * k * R ^ 3 * n + k ^ 2 * R ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨m, hm⟩ := exists_nat_ge (k + n * R + 4 * τ * B / ζ + 1)
  have h1 : 0 ≤ 4 * τ * B / ζ := by positivity
  have h2 : 0 ≤ n * R := by positivity
  have h3 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hm0 : (0 : ℝ) < m := by linarith
  set h : ℝ := (m : ℝ)⁻¹ with hh
  have hh0 : 0 < h := by positivity
  have hle : ∀ x : ℝ, x ≤ m → h * x ≤ 1 := fun x hx ↦ by
    rw [hh, inv_mul_le_iff₀ hm0, mul_one]; exact hx
  have hT : ((τ * m : ℕ) : ℝ) * h = τ := by
    rw [hh, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hm0.ne', mul_one]
  have hgrow : (1 + k * h) ^ (τ * m) ≤ R := by
    refine (one_add_pow_le_exp (by positivity) _).trans_eq ?_
    rw [hR, ← hT]; ring_nf
  have hgrow0 : 0 ≤ (1 + k * h) ^ (τ * m) := by positivity
  obtain ⟨M, hM, hMd, hMc⟩ := exists_steps (a := R / β) (A := A) (D := ζ / Q * n * R ^ 2)
    hk he hc hc1 hR1 hh0.le (by simpa using hle 1 (by linarith))
    (by rw [mul_comm]; exact hle k (by linarith)) (hle _ (by linarith)) hβ0 le_rfl le_rfl (τ * m)
    w 0 hw (fun g ↦ by rw [hdeg, one_mul]; exact hgrow)
    (by
      rw [← pow_mul, mul_comm 2, pow_mul]
      exact mul_le_mul hS (pow_le_pow_left₀ hgrow0 hgrow 2) (by positivity) (by positivity))
    (fun i _ g _ ↦ by rw [hdeg]; simp)
    (by
      refine mul_le_mul_of_nonneg_left ((one_add_pow_le_exp (by positivity) _).trans_eq ?_)
        (by positivity)
      rw [← hT]; ring_nf)
  refine ⟨M, hM, hMd, le_trans ?_ hMc⟩
  have hw1 : ∑ i, w i * c i ≤ n := by
    have := sum_le_card_mul hw he fun g ↦ (hdeg g).le
    rw [mul_one] at this
    exact (sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hw i) (hc1 i)).trans this
  have hw0 : 0 ≤ ∑ i, w i * c i := sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hc i)
  have hq : (1 - h) ^ (τ * m) ≤ ζ / 4 := by
    refine le_trans ?_ hexp
    rw [← hT, ← mul_neg, Real.exp_natCast_mul]
    refine pow_le_pow_left₀ (sub_nonneg.2 (by simpa using hle 1 (by linarith))) ?_ _
    linarith [Real.add_one_le_exp (-h)]
  have h4 : (1 - h) ^ (τ * m) * ∑ i, w i * c i ≤ ζ / 4 * n :=
    mul_le_mul hq hw1 hw0 (by positivity)
  have h5 : τ * (R * β) = ζ / 4 := by rw [hβ]; field_simp
  have h6 : h * (τ * B) ≤ ζ / 4 := by
    have := hle (4 * τ * B / ζ) (by linarith)
    rw [mul_div_assoc', div_le_one hζ] at this
    linarith
  have h7 : τ * (A * (6 * k * R * (ζ / Q * R ^ 2))) ≤ ζ / 4 := by
    have : τ * (A * (6 * k * R * (ζ / Q * R ^ 2))) = ζ / 4 * ((Q - 1) / Q) := by
      rw [hQ]; field_simp; ring
    rw [this]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one hQ0]; linarith)
  rw [← mul_assoc, hT]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
    mul_zero, sub_zero]
  have h8 := mul_le_mul_of_nonneg_right h5.le hn0
  have h9 := mul_le_mul_of_nonneg_right h6 hn0
  have h10 := mul_le_mul_of_nonneg_right h7 hn0
  rw [hB] at h9
  linarith

variable {ι El : Type*} [DecidableEq El] [Fintype ι] {e : ι → Finset El} {w : ι → ℝ}

omit [DecidableEq El] in
theorem one_sub_prod_le (s : Finset El) (a : El → ℝ) (h0 : ∀ g, 0 ≤ a g) (h1 : ∀ g, a g ≤ 1) :
    1 - ∏ g ∈ s, a g ≤ ∑ g ∈ s, (1 - a g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert g s hg ih =>
    rw [prod_insert hg, sum_insert hg]
    have h2 : ∏ g ∈ s, a g ≤ 1 := prod_le_one₀ (fun g _ ↦ h0 g) fun g _ ↦ h1 g
    nlinarith [mul_nonneg (sub_nonneg.2 (h1 g)) (sub_nonneg.2 h2)]

/-- The weights can be scaled down so that all degrees are at most `1`. -/
theorem exists_scaled [Fintype El] (hw : ∀ i, 0 ≤ w i) : ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧
    (∀ i, w' i ≤ w i) ∧ (∀ g, deg e w' g ≤ 1) ∧
    ∑ i, (w i - w' i) ≤ ∑ g, max (deg e w g - 1) 0 := by
  set a : El → ℝ := fun g ↦ (max 1 (deg e w g))⁻¹ with ha
  have hm : ∀ g, 1 ≤ max 1 (deg e w g) := fun g ↦ le_max_left _ _
  have ha0 : ∀ g, 0 ≤ a g := fun g ↦ inv_nonneg.2 (by linarith [hm g])
  have ha1 : ∀ g, a g ≤ 1 := fun g ↦ inv_le_one_of_one_le₀ (hm g)
  refine ⟨fun i ↦ w i * ∏ g ∈ e i, a g, fun i ↦ mul_nonneg (hw i) (prod_nonneg fun g _ ↦ ha0 g),
    fun i ↦ mul_le_of_le_one_right (hw i) (prod_le_one₀ (fun g _ ↦ ha0 g) fun g _ ↦ ha1 g), ?_, ?_⟩
  · intro g
    calc deg e (fun i ↦ w i * ∏ g ∈ e i, a g) g ≤ ∑ i with g ∈ e i, w i * a g := by
          refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
          rw [← mul_prod_erase _ _ (mem_filter.1 hi).2]
          exact mul_le_of_le_one_right (ha0 g) (prod_le_one₀ (fun g _ ↦ ha0 g) fun g _ ↦ ha1 g)
      _ = deg e w g * a g := (sum_mul _ _ _).symm
      _ ≤ 1 := by
          rw [ha, ← div_eq_mul_inv, div_le_one (by linarith [hm g])]
          exact le_max_right _ _
  · calc ∑ i, (w i - w i * ∏ g ∈ e i, a g) ≤ ∑ i, w i * ∑ g ∈ e i, (1 - a g) := by
          refine sum_le_sum fun i _ ↦ ?_
          have := mul_le_mul_of_nonneg_left (one_sub_prod_le (e i) a ha0 ha1) (hw i)
          linarith
      _ = ∑ g, deg e w g * (1 - a g) := (sum_deg_mul _ _).symm
      _ ≤ ∑ g, max (deg e w g - 1) 0 := by
          refine sum_le_sum fun g _ ↦ ?_
          rcases le_total (deg e w g) 1 with hg | hg
          · simp [ha, hg]
          · refine le_trans (le_of_eq ?_) (le_max_left _ _)
            have : deg e w g ≠ 0 := by linarith
            rw [ha]
            simp only [max_eq_right hg]
            field_simp

end Nibble

open Nibble in
/-- **Matchings in weighted hypergraphs.** Let the edges `e i` have at most `k` vertices, weights
`ω i ≥ 0` and costs `c i ∈ [0, 1]`. If the sums of the excesses of the degrees over `1` and of the
squared codegrees are at most `δ` times the number of vertices, then there is a matching of edges
of positive weight whose cost is at least the weighted sum of the costs minus `ζ` times the number
of vertices. -/
theorem exists_matching (k : ℕ) {ζ : ℝ} (hζ : 0 < ζ) : ∃ δ > (0 : ℝ),
    ∀ {ι El : Type} [Fintype ι] [Fintype El] [DecidableEq El] (e : ι → Finset El) (ω c : ι → ℝ),
      (∀ i, (e i).Nonempty) → (∀ i, #(e i) ≤ k) → (∀ i, 0 ≤ ω i) → (∀ i, 0 ≤ c i) →
      (∀ i, c i ≤ 1) →
      ∑ g, max (∑ i with g ∈ e i, ω i - 1) 0 ≤ δ * Fintype.card El →
      ∑ g, ∑ g' with g' ≠ g, (∑ i with g ∈ e i ∧ g' ∈ e i, ω i) ^ 2 ≤ δ * Fintype.card El →
      ∃ M : Finset ι, (∀ i ∈ M, 0 < ω i) ∧ (M : Set ι).PairwiseDisjoint e ∧
        ∑ i, ω i * c i - ζ * Fintype.card El ≤ ∑ i ∈ M, c i := by
  obtain ⟨δ, hδ, hmain⟩ := exists_matching_of_deg_eq_one (k + 1) (half_pos hζ)
  refine ⟨min δ (ζ / 2), lt_min hδ (half_pos hζ), ?_⟩
  intro ι El _ _ _ e ω c he hk hω hc hc1 hdeg hcodeg
  have hn : (0 : ℝ) ≤ Fintype.card El := Nat.cast_nonneg _
  obtain ⟨w, hw, hwω, hw1, hloss⟩ := exists_scaled (e := e) hω
  -- add an edge of cost `0` at every vertex, so that all degrees become `1`
  set e' : ι ⊕ El → Finset El := Sum.elim e fun g ↦ {g} with he'
  set w' : ι ⊕ El → ℝ := Sum.elim w fun g ↦ 1 - deg e w g with hw'
  have hdeg' : ∀ g, deg e' w' g = 1 := by
    intro g
    simp only [deg, he', hw', sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      mem_singleton, sum_ite_eq, mem_univ, ite_true]
    exact add_sub_cancel _ _
  have hcodeg' : codegSum e' w' ≤ δ * Fintype.card El := by
    calc codegSum e' w' = codegSum e w := by
          refine sum_congr rfl fun g _ ↦ sum_congr rfl fun g' hg' ↦ ?_
          have h1 : ∀ x : El, ¬ (g = x ∧ g' = x) := fun x hx ↦
            (mem_filter.1 hg').2 (hx.2.trans hx.1.symm)
          simp only [he', hw', sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            mem_singleton, h1, ite_false, sum_const_zero, add_zero]
          rfl
      _ ≤ codegSum e ω := codegSum_mono hw hwω
      _ ≤ _ := hcodeg.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn)
  obtain ⟨M, hM, hMd, hMc⟩ := hmain e' w' (Sum.elim c 0)
    (by rintro (i | g) <;> simp [he', he]) (by
      rintro (i | g)
      · exact (hk i).trans k.le_succ
      · simp [he'])
    (by
      rintro (i | g)
      · exact hw i
      · exact sub_nonneg.2 (hw1 g))
    (by rintro (i | g) <;> simp [hc]) (by rintro (i | g) <;> simp [hc1]) hdeg' hcodeg'
  refine ⟨M.toLeft, fun i hi ↦ (hM _ (mem_toLeft.1 hi)).trans_le (hwω i), ?_, ?_⟩
  · intro i hi j hj hij
    exact hMd (mem_toLeft.1 hi) (mem_toLeft.1 hj) (by simpa using hij)
  · have h1 : ∑ i ∈ M, Sum.elim c 0 i = ∑ i ∈ M.toLeft, c i := by
      conv_lhs => rw [← toLeft_disjSum_toRight (u := M)]
      simp [sum_disjSum]
    have h2 : ∑ i, w' i * Sum.elim c (0 : El → ℝ) i = ∑ i, w i * c i := by
      simp [hw', Fintype.sum_sum_type]
    have h3 : ∑ i, ω i * c i - ∑ i, w i * c i ≤ ζ / 2 * Fintype.card El := by
      calc ∑ i, ω i * c i - ∑ i, w i * c i = ∑ i, (ω i - w i) * c i := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i, (ω i - w i) := sum_le_sum fun i _ ↦
            mul_le_of_le_one_right (sub_nonneg.2 (hwω i)) (hc1 i)
        _ ≤ _ := hloss.trans (hdeg.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hn))
    rw [h1, h2] at hMc
    linarith

namespace Nibble

section Restricted

variable {ι Pc El Bl : Type*} [Fintype ι] [DecidableEq Pc] [DecidableEq El] [DecidableEq Bl]
  {D k : ℕ} {pc : ι → Pc} {el : ι → Finset El} {b : El → Bl} {dem : ι → El → Finset (Fin D)}
  {q c : ι → ℝ}

/-- The edges `i` and `j` use a common block, not counting the block of a common vertex `g`. -/
def Linked (el : ι → Finset El) (b : El → Bl) (g : El) (i j : ι) : Prop :=
  ∃ g₁ ∈ el i, ∃ g₂ ∈ el j, g₁ ≠ g ∧ g₂ ≠ g ∧ b g₁ = b g₂

/-- The edges `i` and `j` use a common block. -/
def Share (el : ι → Finset El) (b : El → Bl) (i j : ι) : Prop :=
  ∃ g₁ ∈ el i, ∃ g₂ ∈ el j, b g₁ = b g₂

instance (g : El) (i j : ι) : Decidable (Linked el b g i j) := by unfold Linked; infer_instance

instance (i j : ι) : Decidable (Share el b i j) := by unfold Share; infer_instance

/-- The codegrees of the hypergraph with the edges `{pc i} ∪ el i` are bounded by the numbers of
linked pairs. -/
theorem codegSum_disjSum_le [Fintype Pc] [Fintype El] (hel : ∀ i, #(el i) ≤ k)
    (hq : ∀ i, 0 ≤ q i) :
    codegSum (fun i ↦ ({pc i} : Finset Pc).disjSum (el i)) q ≤
      k * ∑ i, ∑ j, q i * q j * #{g ∈ el i ∩ el j | Linked el b g i j} +
      2 * k * ∑ i, ∑ j with pc j = pc i ∧ Share el b i j, q i * q j := by
  rw [codegSum_eq, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  have h1 : ({pc i} : Finset Pc).disjSum (el i) ∩ ({pc j} : Finset Pc).disjSum (el j) =
      ({pc i} ∩ {pc j} : Finset Pc).disjSum (el i ∩ el j) := by
    ext (P | g) <;> simp
  set m := #(el i ∩ el j) with hm
  have hmk : m ≤ k := (card_le_card inter_subset_left).trans (hel i)
  -- pairs of two vertices in `el i ∩ el j`
  have h2 : m * m - m ≤ k * #{g ∈ el i ∩ el j | Linked el b g i j} := by
    rcases Nat.lt_or_ge 1 m with h | h
    · rw [filter_true_of_mem]
      · exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ hmk)
      · intro g _
        obtain ⟨g', hg', hne⟩ := exists_mem_ne h g
        obtain ⟨h3, h4⟩ := mem_inter.1 hg'
        exact ⟨g', h3, g', h4, hne, hne, rfl⟩
    · interval_cases m <;> simp
  -- pairs of a piece and a vertex
  have h3 : #(({pc i} ∩ {pc j} : Finset Pc).disjSum (el i ∩ el j)).offDiag ≤
      (m * m - m) + 2 * k * if pc j = pc i ∧ Share el b i j then 1 else 0 := by
    rw [offDiag_card, card_disjSum, ← hm]
    by_cases hP : pc j = pc i
    · rw [hP, inter_self, card_singleton]
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · simp [h0]
      · obtain ⟨g, hg⟩ := card_pos.1 h0
        obtain ⟨h4, h5⟩ := mem_inter.1 hg
        rw [ite_eq_left ⟨rfl, g, h4, g, h5, rfl⟩]
        have : m ≤ m * m := Nat.le_mul_self m
        have : (1 + m) * (1 + m) = m * m + 2 * m + 1 := by ring
        omega
    · rw [disjoint_iff_inter_eq_empty.1 (by simpa using fun h ↦ hP h.symm)]
      simp
  have h4 : (#(({pc i} ∩ {pc j} : Finset Pc).disjSum (el i ∩ el j)).offDiag : ℝ) ≤
      k * #{g ∈ el i ∩ el j | Linked el b g i j} +
        2 * k * if pc j = pc i ∧ Share el b i j then 1 else 0 := by
    exact_mod_cast h3.trans (Nat.add_le_add_right h2 _)
  rw [h1]
  refine (mul_le_mul_of_nonneg_left h4 (mul_nonneg (hq i) (hq j))).trans_eq ?_
  split_ifs <;> ring

/-- The three deviations from the averages that have to be small. -/
noncomputable def badness [Fintype Pc] [Fintype El] (pc : ι → Pc) (el : ι → Finset El) (b : El → Bl)
    (dem : ι → El → Finset (Fin D)) (q c : ι → ℝ) (u : Bl → Fin D) : ℝ :=
  ∑ P, (∑ i with pc i = P, q i * (wt b (dem i) (el i) u - 1)) ^ 2 +
  ∑ P, (∑ i with pc i = P, q i * c i * (wt b (dem i) (el i) u - 1)) ^ 2 +
  ∑ g, (∑ i with g ∈ el i,
    q i * (factor (dem i g) (u (b g)) * (wt b (dem i) ((el i).erase g) u - 1))) ^ 2

theorem exists_badness_le [Fintype Pc] [Fintype El] [Finite Bl] (hD : 0 < D)
    (hel : ∀ i, #(el i) ≤ k) (hb : ∀ i, Set.InjOn b (el i))
    (hdem : ∀ i, ∀ g ∈ el i, (dem i g).Nonempty) (hq : ∀ i, 0 ≤ q i) (hc : ∀ i, 0 ≤ c i)
    (hc1 : ∀ i, c i ≤ 1) :
    ∃ u, badness pc el b dem q c u ≤ (D ^ (k + 1) : ℝ) ^ 2 *
      (∑ i, ∑ j, q i * q j * #{g ∈ el i ∩ el j | Linked el b g i j} +
        2 * ∑ i, ∑ j with pc j = pc i ∧ Share el b i j, q i * q j) := by
  have := Fintype.ofFinite Bl
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set B : ℝ := D ^ (k + 1) with hB
  have hkB : (D : ℝ) ^ k ≤ B := pow_le_pow_right₀ hD1 k.le_succ
  set U : ℝ := (Fintype.card (Bl → Fin D) : ℝ) with hU
  -- the pieces, with any weights that are at most `q`
  have h1 : ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ q i) →
      ∑ u, ∑ P, (∑ i with pc i = P, a i * (wt b (dem i) (el i) u - 1)) ^ 2 ≤
        U * (B ^ 2 * ∑ i, ∑ j with pc j = pc i ∧ Share el b i j, q i * q j) := by
    intro a ha haq
    have h2 : ∀ P, ∑ u, (∑ i with pc i = P, a i * (wt b (dem i) (el i) u - 1)) ^ 2 ≤
        U * (B ^ 2 * ∑ i with pc i = P, ∑ j ∈ {j | pc j = P} with Share el b i j, a i * a j) :=
      fun P ↦ sum_sq_le _ a _ (Share el b) ha
        (fun i _ u ↦ (abs_wt_sub_one_le hD (hel i) u).trans hkB) fun i _ j _ hij ↦
          sum_wt_mul_wt hD (hb i) (hdem i) fun g hg g' hg' h ↦ hij ⟨g, hg, g', hg', h⟩
    rw [sum_comm]
    refine (sum_le_sum fun P _ ↦ h2 P).trans ?_
    rw [← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
    calc ∑ P, ∑ i with pc i = P, ∑ j ∈ {j | pc j = P} with Share el b i j, a i * a j
        = ∑ P, ∑ i with pc i = P, ∑ j with pc j = pc i ∧ Share el b i j, a i * a j := by
          refine sum_congr rfl fun P _ ↦ sum_congr rfl fun i hi ↦ ?_
          rw [filter_filter, (mem_filter.1 hi).2]
      _ = ∑ i, ∑ j with pc j = pc i ∧ Share el b i j, a i * a j :=
          sum_fiberwise _ _ _
      _ ≤ _ := sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
          mul_le_mul (haq i) (haq j) (ha j) (hq i)
  -- the vertices
  have h3 : ∑ u : Bl → Fin D, ∑ g, (∑ i with g ∈ el i,
      q i * (factor (dem i g) (u (b g)) * (wt b (dem i) ((el i).erase g) u - 1))) ^ 2 ≤
        U * (B ^ 2 * ∑ i, ∑ j, q i * q j * #{g ∈ el i ∩ el j | Linked el b g i j}) := by
    have h4 : ∀ g, ∑ u : Bl → Fin D, (∑ i with g ∈ el i,
        q i * (factor (dem i g) (u (b g)) * (wt b (dem i) ((el i).erase g) u - 1))) ^ 2 ≤
        U * (B ^ 2 * ∑ i with g ∈ el i, ∑ j ∈ {j | g ∈ el j} with Linked el b g i j,
          q i * q j) := by
      intro g
      refine sum_sq_le _ q (fun i u ↦ factor (dem i g) (u (b g)) *
        (wt b (dem i) ((el i).erase g) u - 1)) (Linked el b g) hq (fun i _ u ↦ ?_)
        fun i hi j _ hij ↦ ?_
      · rw [abs_mul, abs_of_nonneg (factor_nonneg _ _), hB, pow_succ']
        exact mul_le_mul (factor_le _ _) (abs_wt_sub_one_le hD
          ((card_le_card (erase_subset _ _)).trans (hel i)) u) (abs_nonneg _) (by positivity)
      · refine sum_factor_mul_wt hD ((hb i).mono (by simp)) (fun g₁ hg₁ ↦
          hdem i g₁ (mem_of_mem_erase hg₁)) (fun g₁ hg₁ g₂ hg₂ h ↦ hij ⟨g₁, mem_of_mem_erase hg₁,
            g₂, mem_of_mem_erase hg₂, ne_of_mem_erase hg₁, ne_of_mem_erase hg₂, h⟩)
          (fun g₁ hg₁ h ↦ ne_of_mem_erase hg₁ (hb i (mem_of_mem_erase hg₁)
            (mem_filter.1 hi).2 h)) _ _
    rw [sum_comm]
    refine (sum_le_sum fun g _ ↦ h4 g).trans_eq ?_
    rw [← mul_sum, ← mul_sum]
    congr 2
    let f : El → ι → ι → ℝ := fun g i j ↦
      if g ∈ el i ∧ g ∈ el j ∧ Linked el b g i j then q i * q j else 0
    calc ∑ g, ∑ i with g ∈ el i, ∑ j ∈ {j | g ∈ el j} with Linked el b g i j, q i * q j
        = ∑ g, ∑ i, ∑ j, f g i j := by
          refine sum_congr rfl fun g _ ↦ ?_
          rw [sum_filter]
          refine sum_congr rfl fun i _ ↦ ?_
          split_ifs with hg <;> simp [f, hg, filter_filter, sum_filter]
      _ = ∑ i, ∑ j, ∑ g, f g i j := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ ↦ sum_comm
      _ = _ := by
          refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
          congr 3
          ext g
          simp [and_assoc]
  have h5 := h1 q hq fun i ↦ le_rfl
  have h6 := h1 (fun i ↦ q i * c i) (fun i ↦ mul_nonneg (hq i) (hc i)) fun i ↦
    mul_le_of_le_one_right (hq i) (hc1 i)
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  obtain ⟨u, -, hu⟩ := exists_le_of_sum_le (s := (univ : Finset (Bl → Fin D)))
    (f := badness pc el b dem q c) (g := fun _ ↦ B ^ 2 *
      (∑ i, ∑ j, q i * q j * #{g ∈ el i ∩ el j | Linked el b g i j} +
        2 * ∑ i, ∑ j with pc j = pc i ∧ Share el b i j, q i * q j)) univ_nonempty (by
      simp only [badness, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hU]
      linarith)
  exact ⟨u, hu⟩

end Restricted

end Nibble

open Nibble in
/-- **Matchings with random restrictions.** Every edge `i` consists of the piece `pc i` and the
elements `el i`, which lie in distinct blocks, and every element `g` of it demands that the choice
`u (b g)` in its block belongs to `dem i g`. Suppose that the weights `q i ≥ 0` have sum at most `1`
at every piece, and also at every element for each choice in its block, if the weights are
divided by the probability of the demand. If few pairs of edges with a common piece or a common
element have another common block, then for some choices `u` there is a matching of edges whose
demands are met, and whose cost is nearly the weighted sum of the costs `c i ∈ [0, 1]`. -/
theorem exists_restricted_matching (k D : ℕ) (hD : 0 < D) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ δ > (0 : ℝ), ∀ {ι Pc El Bl : Type} [Fintype ι] [Fintype Pc] [Fintype El] [Fintype Bl]
      [DecidableEq ι] [DecidableEq Pc] [DecidableEq El] [DecidableEq Bl]
      (pc : ι → Pc) (el : ι → Finset El) (b : El → Bl) (dem : ι → El → Finset (Fin D))
      (q c : ι → ℝ),
      (∀ i, #(el i) ≤ k) → (∀ i, Set.InjOn b (el i)) → (∀ i, ∀ g ∈ el i, (dem i g).Nonempty) →
      (∀ i, 0 ≤ q i) → (∀ i, 0 ≤ c i) → (∀ i, c i ≤ 1) →
      (∀ P, ∑ i with pc i = P, q i ≤ 1) →
      (∀ g u, ∑ i with g ∈ el i ∧ u ∈ dem i g, q i * (D / #(dem i g)) ≤ 1) →
      ∑ i, ∑ j, q i * q j *
          #{g ∈ el i ∩ el j | ∃ g₁ ∈ el i, ∃ g₂ ∈ el j, g₁ ≠ g ∧ g₂ ≠ g ∧ b g₁ = b g₂} ≤
        δ * (Fintype.card Pc + Fintype.card El) →
      ∑ i, ∑ j with pc j = pc i ∧ ∃ g₁ ∈ el i, ∃ g₂ ∈ el j, b g₁ = b g₂, q i * q j ≤
        δ * (Fintype.card Pc + Fintype.card El) →
      ∃ (u : Bl → Fin D) (M : Finset ι), (∀ i ∈ M, 0 < q i) ∧
        (∀ i ∈ M, ∀ j ∈ M, i ≠ j → pc i ≠ pc j ∧ Disjoint (el i) (el j)) ∧
        (∀ i ∈ M, ∀ g ∈ el i, u (b g) ∈ dem i g) ∧
        ∑ i, q i * c i - ζ * (Fintype.card Pc + Fintype.card El) ≤ ∑ i ∈ M, c i := by
  obtain ⟨δ₁, hδ₁, hmain⟩ := exists_matching (k + 1) (half_pos hζ)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set B : ℝ := D ^ (k + 1) with hB
  have hB0 : 0 < B := by positivity
  set β := min δ₁ (ζ / 2) / 2 with hβ
  have hβ0 : 0 < β := half_pos (lt_min hδ₁ (half_pos hζ))
  refine ⟨min (β ^ 2 / (3 * B ^ 2)) (δ₁ / (3 * B ^ 2 * (k + 1))),
    lt_min (by positivity) (by positivity), ?_⟩
  intro ι Pc El Bl _ _ _ _ _ _ _ _ pc el b dem q c hel hb hdem hq hc hc1 hpc hcap hL1 hL2
  set n : ℝ := (Fintype.card Pc : ℝ) + Fintype.card El with hn
  have hn0 : 0 ≤ n := by positivity
  set L1 := ∑ i, ∑ j, q i * q j * #{g ∈ el i ∩ el j | Linked el b g i j} with hL1'
  set L2 := ∑ i, ∑ j with pc j = pc i ∧ Share el b i j, q i * q j with hL2'
  replace hL1 : L1 ≤ _ := hL1
  replace hL2 : L2 ≤ _ := hL2
  set δ := min (β ^ 2 / (3 * B ^ 2)) (δ₁ / (3 * B ^ 2 * (k + 1))) with hδ
  have hδβ : 3 * B ^ 2 * δ ≤ β ^ 2 := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_left (β ^ 2 / (3 * B ^ 2)) _ |>.trans' hδ.le)
    linarith
  have hδ1 : 3 * B ^ 2 * (k + 1) * δ ≤ δ₁ := by
    have := (le_div_iff₀ (by positivity)).1
      (min_le_right _ (δ₁ / (3 * B ^ 2 * (k + 1))) |>.trans' hδ.le)
    linarith
  obtain ⟨u, hu⟩ := exists_badness_le (pc := pc) hD hel hb hdem hq hc hc1
  -- the sum of all absolute deviations is small
  set Z₁ : Pc → ℝ := fun P ↦ ∑ i with pc i = P, q i * (wt b (dem i) (el i) u - 1) with hZ₁
  set Z₂ : Pc → ℝ := fun P ↦ ∑ i with pc i = P, q i * c i * (wt b (dem i) (el i) u - 1) with hZ₂
  set Z₃ : El → ℝ := fun g ↦ ∑ i with g ∈ el i,
    q i * (factor (dem i g) (u (b g)) * (wt b (dem i) ((el i).erase g) u - 1)) with hZ₃
  have hZ : ∑ P, Z₁ P ^ 2 + ∑ P, Z₂ P ^ 2 + ∑ g, Z₃ g ^ 2 ≤ β ^ 2 * n := by
    have h1 : B ^ 2 * (L1 + 2 * L2) ≤ B ^ 2 * (3 * (δ * n)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hδβ hn0
    exact hu.trans (h1.trans (by linarith))
  have habs : ∀ x : ℝ, |x| ≤ β + x ^ 2 / β := fun x ↦ by
    rw [← sub_le_iff_le_add', le_div_iff₀ hβ0, ← sq_abs]
    nlinarith [sq_nonneg (|x| - β), abs_nonneg x]
  have hsum : ∀ {X : Type} [Fintype X] (Z : X → ℝ),
      ∑ x, |Z x| ≤ β * Fintype.card X + (∑ x, Z x ^ 2) / β := by
    intro X _ Z
    refine (sum_le_sum fun x _ ↦ habs (Z x)).trans_eq ?_
    rw [sum_add_distrib, sum_div]
    simp [mul_comm]
  have hsq : ∀ {X : Type} [Fintype X] (Z : X → ℝ), 0 ≤ ∑ x, Z x ^ 2 :=
    fun Z ↦ sum_nonneg fun x _ ↦ sq_nonneg _
  have hdiv : ∀ x, x ≤ β ^ 2 * n → x / β ≤ β * n := fun x hx ↦ by
    rw [div_le_iff₀ hβ0]; linarith
  have h2β : 2 * β = min δ₁ (ζ / 2) := by rw [hβ]; ring
  set ω : ι → ℝ := fun i ↦ q i * wt b (dem i) (el i) u with hω
  have hω0 : ∀ i, 0 ≤ ω i := fun i ↦ mul_nonneg (hq i) (wt_nonneg u)
  set e : ι → Finset (Pc ⊕ El) := fun i ↦ ({pc i} : Finset Pc).disjSum (el i) with he
  have hcard : ((Fintype.card (Pc ⊕ El) : ℕ) : ℝ) = n := by rw [Fintype.card_sum, Nat.cast_add]
  obtain ⟨M, hM, hMd, hMc⟩ := hmain e ω c (fun i ↦ ⟨Sum.inl (pc i), by simp [he]⟩)
    (fun i ↦ by rw [he, card_disjSum, card_singleton, add_comm]; exact Nat.succ_le_succ (hel i))
    hω0 hc hc1
    (by
      rw [hcard, Fintype.sum_sum_type]
      have h1 : ∀ P, max (∑ i with Sum.inl P ∈ e i, ω i - 1) 0 ≤ |Z₁ P| := by
        intro P
        refine max_le ((le_abs_self _).trans' ?_) (abs_nonneg _)
        have : ∑ i with Sum.inl P ∈ e i, ω i = ∑ i with pc i = P, ω i := by
          simp [he, eq_comm]
        rw [this, hZ₁]
        simp only [hω, mul_sub, mul_one, sum_sub_distrib]
        linarith [hpc P]
      have h2 : ∀ g, max (∑ i with Sum.inr g ∈ e i, ω i - 1) 0 ≤ |Z₃ g| := by
        intro g
        refine max_le ((le_abs_self _).trans' ?_) (abs_nonneg _)
        have h3 : ∑ i with Sum.inr g ∈ e i, ω i = ∑ i with g ∈ el i,
            q i * (factor (dem i g) (u (b g)) * wt b (dem i) ((el i).erase g) u) := by
          simp only [he, inr_mem_disjSum]
          refine sum_congr rfl fun i hi ↦ ?_
          change q i * wt b (dem i) (el i) u = _
          unfold wt
          rw [← mul_prod_erase _ _ (mem_filter.1 hi).2]
        have h4 : ∑ i with g ∈ el i, q i * factor (dem i g) (u (b g)) ≤ 1 := by
          refine le_trans (le_of_eq ?_) (hcap g (u (b g)))
          rw [← filter_filter, sum_filter (p := fun i ↦ u (b g) ∈ dem i g)]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [factor, mul_ite, mul_zero]
        rw [h3, hZ₃]
        simp only [mul_sub, mul_one, sum_sub_distrib]
        linarith
      have h5 := hsum Z₁
      have h6 := hsum Z₃
      have h7 := hdiv (∑ P, Z₁ P ^ 2 + ∑ g, Z₃ g ^ 2) (by linarith [hsq Z₂])
      rw [add_div] at h7
      have h8 : 2 * β * n ≤ δ₁ * n :=
        mul_le_mul_of_nonneg_right (h2β.le.trans (min_le_left _ _)) hn0
      have h9 := add_le_add (sum_le_sum fun P (_ : P ∈ univ) ↦ h1 P)
        (sum_le_sum fun g (_ : g ∈ univ) ↦ h2 g)
      rw [hn] at h7 h8 ⊢
      linarith)
    (by
      rw [hcard]
      calc codegSum e ω ≤ codegSum e fun i ↦ q i * B := codegSum_mono hω0 fun i ↦
            mul_le_mul_of_nonneg_left ((wt_le hD (hel i) u).trans
              (pow_le_pow_right₀ hD1 k.le_succ)) (hq i)
        _ = codegSum e q * B ^ 2 := codegSum_mul_const B
        _ ≤ (k * L1 + 2 * k * L2) * B ^ 2 :=
            mul_le_mul_of_nonneg_right (codegSum_disjSum_le hel hq) (by positivity)
        _ ≤ ((k + 1) * (3 * (δ * n))) * B ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : (k : ℝ) * (L1 + 2 * L2) ≤ k * (3 * (δ * n)) :=
              mul_le_mul_of_nonneg_left (by linarith) k.cast_nonneg
            have h2 : 0 ≤ δ * n := mul_nonneg (by rw [hδ]; positivity) hn0
            linarith
        _ ≤ δ₁ * n := by linarith [mul_le_mul_of_nonneg_right hδ1 hn0])
  refine ⟨u, M, fun i hi ↦ (hq i).lt_of_ne' (left_ne_zero_of_mul (hM i hi).ne'), ?_,
    fun i hi g hg ↦ mem_of_wt_ne_zero (right_ne_zero_of_mul (hM i hi).ne') hg, ?_⟩
  · intro i hi j hj hij
    have hd := disjoint_left.1 (hMd hi hj hij)
    refine ⟨fun h ↦ hd (a := Sum.inl (pc i)) (by simp [he]) (by simp [he, h]),
      disjoint_left.2 fun g hg hg' ↦ hd (a := Sum.inr g) (by simpa [he]) (by simpa [he])⟩
  · refine le_trans ?_ hMc
    rw [hcard]
    have h1 : ∑ i, ω i * c i - ∑ i, q i * c i = ∑ P, Z₂ P := by
      rw [hZ₂, sum_fiberwise, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by rw [hω]; ring
    have h2 : -∑ P, |Z₂ P| ≤ ∑ P, Z₂ P := by
      rw [← sum_neg_distrib]; exact sum_le_sum fun P _ ↦ neg_abs_le _
    have h3 := hsum Z₂
    have h4 := hdiv (∑ P, Z₂ P ^ 2) (by linarith [hsq Z₁, hsq Z₃])
    have h5 : β * Fintype.card Pc ≤ β * n :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) hβ0.le
    have h6 : 2 * β * n ≤ ζ / 2 * n :=
      mul_le_mul_of_nonneg_right (h2β.le.trans (min_le_right _ _)) hn0
    linarith

end LittleGrasshopper.Gracious
