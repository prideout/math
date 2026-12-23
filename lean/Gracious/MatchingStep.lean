/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# Matchings in weighted hypergraphs: one random step

A hypergraph has the edges `e i : Finset El` with the weights `w i ≥ 0`. In one step of length `h`
the edge `e j` is selected with probability `h * w j`, and no edge is selected with the remaining
probability. The weight of `e i` is then multiplied by `1 + (#(e i) - 1) * h`, or it becomes `0`
if `e i` meets the selected edge.

If all degrees are close to `1`, this has the following effects on average:

* the weighted sum of any costs `c i ∈ [0, 1]` shrinks by a factor of about `1 - h`
  (`Nibble.sum_weight_step`), and
* the sum of the squared deviations of the degrees from `1`, over the vertices that are not yet
  covered, hardly grows (`Nibble.sum_dev_step`).
-/

open Finset

namespace LittleGrasshopper.Gracious

namespace Nibble

variable {ι El : Type*} [DecidableEq El]

/-- The total weight of the edges that contain the vertex `g`. -/
def deg [Fintype ι] (e : ι → Finset El) (w : ι → ℝ) (g : El) : ℝ := ∑ i with g ∈ e i, w i

/-- The sum of the squares of the codegrees of all ordered pairs of vertices. -/
def codegSum [Fintype ι] [Fintype El] (e : ι → Finset El) (w : ι → ℝ) : ℝ :=
  ∑ g, ∑ g' with g' ≠ g, (∑ i with g ∈ e i ∧ g' ∈ e i, w i) ^ 2

/-- `1` if the edges `e i` and `e j` meet, and `0` otherwise. -/
def meet (e : ι → Finset El) (i j : ι) : ℝ := if Disjoint (e i) (e j) then 0 else 1

/-- The total weight of the edges that meet `e i`. -/
def around [Fintype ι] (e : ι → Finset El) (w : ι → ℝ) (i : ι) : ℝ := ∑ j, w j * meet e i j

/-- By how much the sum of the degrees in `e i` exceeds the weight of the edges that meet `e i`. -/
def excess [Fintype ι] (e : ι → Finset El) (w : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, w j * (#(e i ∩ e j) - meet e i j)

/-- The weight of the edges that contain `g` and meet `e j`. -/
def lost [Fintype ι] (e : ι → Finset El) (w : ι → ℝ) (g : El) (j : ι) : ℝ :=
  ∑ i with g ∈ e i, w i * meet e i j

variable {e : ι → Finset El} {w : ι → ℝ} {k : ℕ} {R h : ℝ}

theorem meet_nonneg (i j : ι) : 0 ≤ meet e i j := by unfold meet; split_ifs <;> norm_num

theorem meet_le_one (i j : ι) : meet e i j ≤ 1 := by unfold meet; split_ifs <;> norm_num

theorem meet_le_card (i j : ι) : meet e i j ≤ #(e i ∩ e j) := by
  unfold meet
  split_ifs with hd
  · positivity
  · rw [disjoint_iff_inter_eq_empty, ← ne_eq, ne_empty_iff_nonempty] at hd
    exact_mod_cast hd.card_pos

theorem card_sub_meet_le (i j : ι) : (#(e i ∩ e j) - meet e i j : ℝ) ≤ #(e i ∩ e j).offDiag := by
  unfold meet
  split_ifs with hd
  · simp [disjoint_iff_inter_eq_empty.1 hd]
  · rw [disjoint_iff_inter_eq_empty, ← ne_eq, ne_empty_iff_nonempty] at hd
    have h1 : (1 : ℝ) ≤ #(e i ∩ e j) := by exact_mod_cast hd.card_pos
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    nlinarith

variable [Fintype ι]

theorem deg_nonneg (hw : ∀ i, 0 ≤ w i) (g : El) : 0 ≤ deg e w g := sum_nonneg fun i _ ↦ hw i

theorem lost_nonneg (hw : ∀ i, 0 ≤ w i) (g : El) (j : ι) : 0 ≤ lost e w g j :=
  sum_nonneg fun i _ ↦ mul_nonneg (hw i) (meet_nonneg i j)

theorem around_nonneg (hw : ∀ i, 0 ≤ w i) (i : ι) : 0 ≤ around e w i :=
  sum_nonneg fun j _ ↦ mul_nonneg (hw j) (meet_nonneg i j)

theorem excess_nonneg (hw : ∀ i, 0 ≤ w i) (i : ι) : 0 ≤ excess e w i :=
  sum_nonneg fun j _ ↦ mul_nonneg (hw j) (sub_nonneg.2 (meet_le_card i j))

theorem sum_deg_edge (w : ι → ℝ) (i : ι) :
    ∑ g ∈ e i, deg e w g = ∑ j, w j * #(e i ∩ e j) := by
  simp only [deg, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, filter_mem_eq_inter]

theorem around_eq (w : ι → ℝ) (i : ι) :
    around e w i = ∑ g ∈ e i, deg e w g - excess e w i := by
  rw [sum_deg_edge, around, excess, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- For `g ∉ e j`, the weight at `g` that is lost to `e j` is at most a sum of codegrees. -/
theorem lost_le (hw : ∀ i, 0 ≤ w i) (g : El) (j : ι) :
    lost e w g j ≤ ∑ g' ∈ e j, ∑ i with g ∈ e i ∧ g' ∈ e i, w i := by
  simp only [lost, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hg : g ∈ e i
  · simp only [hg, ite_true, true_and]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, filter_mem_eq_inter, inter_comm]
    exact mul_le_mul_of_nonneg_right (meet_le_card i j) (hw i)
  · simp [hg]

variable [Fintype El]

theorem sum_deg_mul (w : ι → ℝ) (z : El → ℝ) :
    ∑ g, deg e w g * z g = ∑ i, w i * ∑ g ∈ e i, z g := by
  simp only [deg, sum_filter, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [ite_mul]

theorem codegSum_eq (e : ι → Finset El) (w : ι → ℝ) :
    codegSum e w = ∑ i, ∑ j, w i * w j * #(e i ∩ e j).offDiag := by
  have h1 : ∀ g g', (∑ i with g ∈ e i ∧ g' ∈ e i, w i) ^ 2 =
      ∑ i, ∑ j, if g ∈ e i ∩ e j ∧ g' ∈ e i ∩ e j then w i * w j else 0 := by
    intro g g'
    rw [sq, sum_filter, sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [mem_inter, ite_mul, mul_ite, zero_mul, mul_zero]
    split_ifs <;> first | rfl | tauto
  simp_rw [codegSum, h1, sum_filter]
  rw [← Fintype.sum_prod_type' (f := fun g g' ↦ if g' ≠ g then
    ∑ i, ∑ j, if g ∈ e i ∩ e j ∧ g' ∈ e i ∩ e j then w i * w j else 0 else 0), ← sum_filter,
    sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 3
  ext ⟨g, g'⟩
  simp only [mem_filter, mem_univ, true_and, mem_offDiag, ne_eq]
  tauto

theorem codegSum_nonneg (e : ι → Finset El) (w : ι → ℝ) : 0 ≤ codegSum e w :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sum_mul_excess_le (hw : ∀ i, 0 ≤ w i) : ∑ i, w i * excess e w i ≤ codegSum e w := by
  rw [codegSum_eq]
  refine sum_le_sum fun i _ ↦ ?_
  rw [excess, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (card_sub_meet_le i j) (mul_nonneg (hw i) (hw j))

theorem sum_le_card_mul (hw : ∀ i, 0 ≤ w i) (he : ∀ i, (e i).Nonempty)
    (hR : ∀ g, deg e w g ≤ R) : ∑ i, w i ≤ Fintype.card El * R := by
  calc ∑ i, w i ≤ ∑ i, w i * ∑ g ∈ e i, (1 : ℝ) := by
        refine sum_le_sum fun i _ ↦ le_mul_of_one_le_right (hw i) ?_
        rw [sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (he i).card_pos
    _ = ∑ g, deg e w g * 1 := (sum_deg_mul w fun _ ↦ 1).symm
    _ ≤ ∑ g : El, R := sum_le_sum fun g _ ↦ by rw [mul_one]; exact hR g
    _ = _ := by simp

theorem sum_lost_sq_le (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, #(e i) ≤ k) (hR : ∀ g, deg e w g ≤ R) :
    ∑ j, w j * ∑ g with g ∉ e j, lost e w g j ^ 2 ≤ k * R * codegSum e w := by
  have h1 : ∀ j g, g ∉ e j → lost e w g j ^ 2 ≤
      k * ∑ g' ∈ e j, if g' ≠ g then (∑ i with g ∈ e i ∧ g' ∈ e i, w i) ^ 2 else 0 := by
    intro j g hg
    calc lost e w g j ^ 2 ≤ (∑ g' ∈ e j, ∑ i with g ∈ e i ∧ g' ∈ e i, w i) ^ 2 :=
          pow_le_pow_left₀ (lost_nonneg hw g j) (lost_le hw g j) 2
      _ ≤ #(e j) * ∑ g' ∈ e j, (∑ i with g ∈ e i ∧ g' ∈ e i, w i) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ k * ∑ g' ∈ e j, (∑ i with g ∈ e i ∧ g' ∈ e i, w i) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk j) (sum_nonneg fun _ _ ↦ sq_nonneg _)
      _ = _ := by
          congr 1
          refine sum_congr rfl fun g' hg' ↦ ?_
          rw [ite_eq_left]
          rintro rfl
          exact hg hg'
  calc ∑ j, w j * ∑ g with g ∉ e j, lost e w g j ^ 2
      ≤ ∑ j, w j * ∑ g, k * ∑ g' ∈ e j,
          if g' ≠ g then (∑ i with g ∈ e i ∧ g' ∈ e i, w i) ^ 2 else 0 := by
        refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hw j)
        refine (sum_le_sum fun g hg ↦ h1 j g (mem_filter.1 hg).2).trans ?_
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g _ _ ↦ ?_
        refine mul_nonneg k.cast_nonneg (sum_nonneg fun _ _ ↦ ?_)
        split_ifs <;> positivity
    _ = k * ∑ g, ∑ j, w j * ∑ g' ∈ e j,
          if g' ≠ g then (∑ i with g ∈ e i ∧ g' ∈ e i, w i) ^ 2 else 0 := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun g _ ↦ sum_congr rfl fun _ _ ↦ by ring
    _ ≤ k * ∑ g, R * ∑ g', if g' ≠ g then (∑ i with g ∈ e i ∧ g' ∈ e i, w i) ^ 2 else 0 := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun g _ ↦ ?_) k.cast_nonneg
        rw [← sum_deg_mul, mul_sum]
        refine sum_le_sum fun g' _ ↦ mul_le_mul_of_nonneg_right (hR g') ?_
        split_ifs <;> positivity
    _ = _ := by simp only [codegSum, sum_filter, ← mul_sum, mul_assoc]

/-- The rate at which the degree of `g` grows. -/
def extra (e : ι → Finset El) (w : ι → ℝ) (g : El) : ℝ :=
  ∑ i with g ∈ e i, w i * (#(e i) - 1)

/-- The weights after a step of length `h` in which no edge is selected. -/
def grow (e : ι → Finset El) (h : ℝ) (w : ι → ℝ) (i : ι) : ℝ := w i * (1 + (#(e i) - 1) * h)

/-- The weights after a step of length `h` in which the edge `e j` is selected. -/
def after (e : ι → Finset El) (h : ℝ) (w : ι → ℝ) (j i : ι) : ℝ := grow e h w i * (1 - meet e i j)

/-- The deviations of the degrees from `1` after a step in which no edge is selected. -/
def growDev (e : ι → Finset El) (h : ℝ) (w : ι → ℝ) (y : El → ℝ) (g : El) : ℝ :=
  y g + h * extra e w g

/-- The deviations of the degrees from `1` after a step in which the edge `e j` is selected. They
are `0` at the vertices of `e j`, which are not used any more. -/
def afterDev (e : ι → Finset El) (h : ℝ) (w : ι → ℝ) (y : El → ℝ) (j : ι) (g : El) :
    ℝ := if g ∈ e j then 0 else growDev e h w y g - lost e (grow e h w) g j

section Step

variable {y : El → ℝ} {c : ι → ℝ}

omit [Fintype El] in
theorem extra_nonneg (hw : ∀ i, 0 ≤ w i) (he : ∀ i, (e i).Nonempty) (g : El) :
    0 ≤ extra e w g := by
  refine sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sub_nonneg.2 ?_)
  exact_mod_cast (he i).card_pos

omit [Fintype El] in
theorem extra_le (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, #(e i) ≤ k) (hR : ∀ g, deg e w g ≤ R) (g : El) :
    extra e w g ≤ k * R := by
  calc extra e w g ≤ ∑ i with g ∈ e i, w i * k := by
        refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
        have : (#(e i) : ℝ) ≤ k := by exact_mod_cast hk i
        linarith
    _ = k * deg e w g := by rw [← sum_mul, mul_comm, deg]
    _ ≤ k * R := mul_le_mul_of_nonneg_left (hR g) k.cast_nonneg

omit [Fintype El] in
theorem lost_eq_deg {g : El} {j : ι} (hg : g ∈ e j) : lost e w g j = deg e w g := by
  refine sum_congr rfl fun i hi ↦ ?_
  have : ¬ Disjoint (e i) (e j) := not_disjoint_iff.2 ⟨g, (mem_filter.1 hi).2, hg⟩
  simp [meet, this]

/-- The main terms of the change of the sum of the squared deviations cancel, up to codegrees. -/
theorem sum_dev_mul_le (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, #(e i) ≤ k) (hR : ∀ g, deg e w g ≤ R)
    (hR1 : 1 ≤ R) (hy : ∀ i, w i ≠ 0 → ∀ g ∈ e i, deg e w g = 1 + y g) :
    ∑ g, y g * extra e w g - ∑ j, w j * ∑ g with g ∉ e j, y g * lost e w g j ≤
      R * ∑ g, y g ^ 2 + k * R * codegSum e w := by
  have h1 : ∑ g, y g * extra e w g = ∑ i, w i * ((#(e i) - 1) * ∑ g ∈ e i, y g) := by
    simp only [mul_comm (y _)]
    refine (sum_deg_mul (fun i ↦ w i * (#(e i) - 1)) y).trans (sum_congr rfl fun i _ ↦ by ring)
  have h2 : ∑ j, w j * ∑ g with g ∉ e j, y g * lost e w g j =
      ∑ i, w i * (around e w i * ∑ g ∈ e i, y g) - ∑ i, w i * ∑ g ∈ e i, y g * deg e w g := by
    have h3 : ∀ j, ∑ g with g ∉ e j, y g * lost e w g j =
        ∑ i, w i * meet e i j * ∑ g ∈ e i, y g - ∑ g ∈ e j, y g * deg e w g := by
      intro j
      rw [← sum_deg_mul (fun i ↦ w i * meet e i j) y,
        ← sum_filter_add_sum_filter_not univ (· ∈ e j), filter_mem_eq_inter, univ_inter]
      have h4 : ∑ g ∈ e j, deg e (fun i ↦ w i * meet e i j) g * y g =
          ∑ g ∈ e j, y g * deg e w g :=
        sum_congr rfl fun g hg ↦ by rw [← lost_eq_deg (w := w) hg, mul_comm]; rfl
      rw [h4, add_sub_cancel_left]
      exact sum_congr rfl fun g _ ↦ mul_comm _ _
    simp only [h3, mul_sub, sum_sub_distrib]
    congr 1
    simp only [mul_sum (s := univ), around, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have h5 : ∀ i, w i * ((#(e i) - 1) * ∑ g ∈ e i, y g) - (w i * (around e w i * ∑ g ∈ e i, y g) -
      w i * ∑ g ∈ e i, y g * deg e w g) ≤
      w i * ∑ g ∈ e i, y g ^ 2 + k * R * (w i * excess e w i) := by
    intro i
    by_cases hi : w i = 0
    · simp [hi]
    have h6 : ∑ g ∈ e i, deg e w g = #(e i) + ∑ g ∈ e i, y g := by
      rw [sum_congr rfl (hy i hi), sum_add_distrib]; simp
    have h7 : ∑ g ∈ e i, y g * deg e w g = ∑ g ∈ e i, y g + ∑ g ∈ e i, y g ^ 2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun g hg ↦ by rw [hy i hi g hg]; ring
    have h8 : ∑ g ∈ e i, y g ≤ k * R := by
      have : ∑ g ∈ e i, deg e w g ≤ k * R := by
        refine (sum_le_card_nsmul _ _ R fun g _ ↦ hR g).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk i) (by linarith)
      have h9 : (0 : ℝ) ≤ #(e i) := Nat.cast_nonneg _
      linarith
    rw [around_eq, h6, h7]
    have h10 := mul_le_mul_of_nonneg_right h8 (excess_nonneg (e := e) hw i)
    nlinarith [mul_le_mul_of_nonneg_left h10 (hw i),
      mul_nonneg (hw i) (sq_nonneg (∑ g ∈ e i, y g))]
  rw [h1, h2, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (sum_le_sum fun i _ ↦ h5 i).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_deg_mul, mul_sum (a := R)]
  refine add_le_add (sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hR g) (sq_nonneg _)) ?_
  exact mul_le_mul_of_nonneg_left (sum_mul_excess_le hw) (by positivity)

omit [Fintype El] in
theorem abs_dev_mul_extra_le (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, #(e i) ≤ k)
    (he : ∀ i, (e i).Nonempty) (hR : ∀ g, deg e w g ≤ R) (hR1 : 1 ≤ R)
    (hy : ∀ i, w i ≠ 0 → ∀ g ∈ e i, deg e w g = 1 + y g) (g : El) :
    |y g| * extra e w g ≤ k * R ^ 2 := by
  by_cases hg : ∃ i, w i ≠ 0 ∧ g ∈ e i
  · obtain ⟨i, hi, hgi⟩ := hg
    have h1 := hy i hi g hgi
    have h2 : |y g| ≤ R := abs_le.2 ⟨by linarith [deg_nonneg (e := e) hw g], by linarith [hR g]⟩
    calc |y g| * extra e w g ≤ R * (k * R) :=
          mul_le_mul h2 (extra_le hw hk hR g) (extra_nonneg hw he g) (by linarith)
      _ = k * R ^ 2 := by ring
  · push Not at hg
    have : extra e w g = 0 := sum_eq_zero fun i hi ↦ by
      by_contra h0
      exact hg i (left_ne_zero_of_mul h0) (mem_filter.1 hi).2
    rw [this, mul_zero]
    positivity

omit [Fintype El] in
theorem afterDev_sq_le (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, #(e i) ≤ k)
    (he : ∀ i, (e i).Nonempty) (hR : ∀ g, deg e w g ≤ R) (hR1 : 1 ≤ R) (hh : 0 ≤ h)
    (hkh : k * h ≤ 1) (hy : ∀ i, w i ≠ 0 → ∀ g ∈ e i, deg e w g = 1 + y g) (g : El) (j : ι)
    (hg : g ∉ e j) :
    afterDev e h w y j g ^ 2 ≤ growDev e h w y g ^ 2 - 2 * (y g * lost e w g j) +
      2 * h * (k * R ^ 2) + 4 * lost e w g j ^ 2 := by
  have h0 := extra_nonneg hw he g
  have hc : ∀ i, (0 : ℝ) ≤ #(e i) - 1 := fun i ↦ sub_nonneg.2 (by exact_mod_cast (he i).card_pos)
  set l := ∑ i with g ∈ e i, w i * (#(e i) - 1) * meet e i j with hl
  have hl0 : 0 ≤ l := sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (hw i) (hc i)) (meet_nonneg i j)
  have hl1 : l ≤ extra e w g := sum_le_sum fun i _ ↦
    mul_le_of_le_one_right (mul_nonneg (hw i) (hc i)) (meet_le_one i j)
  have hl2 : h * l ≤ lost e w g j := by
    rw [hl, mul_sum, lost]
    refine sum_le_sum fun i _ ↦ ?_
    have h2 : (#(e i) - 1 : ℝ) * h ≤ 1 := by
      have : (#(e i) : ℝ) ≤ k := by exact_mod_cast hk i
      nlinarith
    nlinarith [mul_nonneg (hw i) (meet_nonneg (e := e) i j)]
  have hl3 : lost e (grow e h w) g j = lost e w g j + h * l := by
    rw [hl, mul_sum, lost, lost, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [grow]; ring
  have h3 : -(y g * l) ≤ k * R ^ 2 := by
    calc -(y g * l) = -y g * l := by ring
      _ ≤ |y g| * extra e w g := mul_le_mul (neg_le_abs _) hl1 hl0 (abs_nonneg _)
      _ ≤ _ := abs_dev_mul_extra_le hw hk he hR hR1 hy g
  have h4 := lost_nonneg (e := e) hw g j
  rw [afterDev, ite_eq_right hg, hl3, growDev]
  nlinarith [mul_le_mul_of_nonneg_left h3 hh, mul_nonneg (mul_nonneg hh h0) h4,
    mul_nonneg (mul_nonneg hh h0) (mul_nonneg hh hl0), mul_nonneg hh hl0]

theorem sum_dev_step (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, #(e i) ≤ k)
    (he : ∀ i, (e i).Nonempty) (hR : ∀ g, deg e w g ≤ R) (hR1 : 1 ≤ R) (hh : 0 ≤ h)
    (hkh : k * h ≤ 1) (hy : ∀ i, w i ≠ 0 → ∀ g ∈ e i, deg e w g = 1 + y g) :
    (1 - h * ∑ j, w j) * ∑ g, growDev e h w y g ^ 2 +
        h * ∑ j, w j * ∑ g, afterDev e h w y j g ^ 2 ≤
      (1 + 2 * R * h) * ∑ g, y g ^ 2 + h * (6 * k * R * codegSum e w) +
        h ^ 2 * (Fintype.card El * (2 * k * R ^ 3 * Fintype.card El + k ^ 2 * R ^ 2)) := by
  set n : ℝ := (Fintype.card El : ℝ)
  have h1 : ∀ j, ∑ g, afterDev e h w y j g ^ 2 ≤ ∑ g, growDev e h w y g ^ 2 -
      2 * ∑ g with g ∉ e j, y g * lost e w g j + n * (2 * h * (k * R ^ 2)) +
      4 * ∑ g with g ∉ e j, lost e w g j ^ 2 := by
    intro j
    have hn : n * (2 * h * (k * R ^ 2)) = ∑ g : El, 2 * h * (k * R ^ 2) := by simp [n]
    rw [hn, mul_sum, mul_sum, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun g _ ↦ ?_
    split_ifs with hg
    · rw [afterDev, ite_eq_left hg]
      have : 0 ≤ 2 * h * (k * R ^ 2) := by positivity
      nlinarith [sq_nonneg (growDev e h w y g)]
    · exact afterDev_sq_le hw hk he hR hR1 hh hkh hy g j hg
  have h2 : ∑ j, w j * ∑ g, afterDev e h w y j g ^ 2 ≤
      (∑ j, w j) * ∑ g, growDev e h w y g ^ 2 -
      2 * ∑ j, w j * ∑ g with g ∉ e j, y g * lost e w g j +
      (∑ j, w j) * (n * (2 * h * (k * R ^ 2))) +
      4 * ∑ j, w j * ∑ g with g ∉ e j, lost e w g j ^ 2 := by
    refine (sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h1 j) (hw j)).trans_eq ?_
    rw [sum_mul, sum_mul, mul_sum (s := univ) (a := 2), mul_sum (s := univ) (a := 4),
      ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ g, growDev e h w y g ^ 2 ≤
      ∑ g, y g ^ 2 + 2 * h * ∑ g, y g * extra e w g + h ^ 2 * (n * (k * R) ^ 2) := by
    have hn : h ^ 2 * (n * (k * R) ^ 2) = ∑ g : El, h ^ 2 * (k * R) ^ 2 := by simp [n]; ring
    rw [hn, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun g _ ↦ ?_
    have := pow_le_pow_left₀ (extra_nonneg hw he g) (extra_le hw hk hR g) 2
    rw [growDev]
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg h)]
  have h4 := sum_dev_mul_le hw hk hR hR1 hy
  have h5 := sum_lost_sq_le hw hk hR
  have h6 : (∑ j, w j) * (n * (2 * h * (k * R ^ 2))) ≤ (n * R) * (n * (2 * h * (k * R ^ 2))) :=
    mul_le_mul_of_nonneg_right (sum_le_card_mul hw he hR) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h2 hh, mul_le_mul_of_nonneg_left h4 hh,
    mul_le_mul_of_nonneg_left h5 hh, mul_le_mul_of_nonneg_left h6 hh]

theorem sum_weight_step (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, #(e i) ≤ k)
    (he : ∀ i, (e i).Nonempty) (hR : ∀ g, deg e w g ≤ R) (hR1 : 1 ≤ R) (hh : 0 ≤ h)
    (hy : ∀ i, w i ≠ 0 → ∀ g ∈ e i, deg e w g = 1 + y g)
    (hc : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) :
    (1 - h) * ∑ i, w i * c i - h * (R * ∑ g, |y g|) - h ^ 2 * (Fintype.card El * (k ^ 2 * R ^ 2)) ≤
      (1 - h * ∑ j, w j) * ∑ i, grow e h w i * c i +
        h * ∑ j, w j * ∑ i, after e h w j i * c i := by
  have h1 : ∑ j, w j * ∑ i, after e h w j i * c i =
      (∑ j, w j) * ∑ i, grow e h w i * c i - ∑ i, grow e h w i * c i * around e w i := by
    have h0 : ∀ j, ∑ i, after e h w j i * c i =
        ∑ i, grow e h w i * c i - ∑ i, grow e h w i * c i * meet e i j := fun j ↦ by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by rw [after]; ring
    simp only [h0, mul_sub, sum_sub_distrib]
    rw [sum_mul]
    congr 1
    simp only [around, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  have h2 : ∀ i, (1 - h) * (w i * c i) - h * (w i * ∑ g ∈ e i, |y g|) - h ^ 2 * (k ^ 2 * R) * w i ≤
      grow e h w i * c i - h * (grow e h w i * c i * around e w i) := by
    intro i
    by_cases hi : w i = 0
    · simp [hi, grow]
    have h3 : around e w i ≤ ∑ g ∈ e i, deg e w g := by
      rw [around_eq]; linarith [excess_nonneg (e := e) hw i]
    have h4 : ∑ g ∈ e i, deg e w g ≤ #(e i) + ∑ g ∈ e i, |y g| := by
      rw [sum_congr rfl (hy i hi), sum_add_distrib]
      simpa using sum_le_sum fun g _ ↦ le_abs_self (y g)
    have hk' : (#(e i) : ℝ) ≤ k := by exact_mod_cast hk i
    have h5 : around e w i ≤ k * R := by
      refine h3.trans ((sum_le_card_nsmul _ _ R fun g _ ↦ hR g).trans ?_)
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hk' (by linarith)
    have h6 : (0 : ℝ) ≤ #(e i) - 1 := sub_nonneg.2 (by exact_mod_cast (he i).card_pos)
    have h7 : (#(e i) - 1) * around e w i ≤ k * (k * R) :=
      mul_le_mul (by linarith) h5 (around_nonneg hw i) k.cast_nonneg
    have h8 : 0 ≤ ∑ g ∈ e i, |y g| := sum_nonneg fun _ _ ↦ abs_nonneg _
    have h9 : 1 - h - (h * ∑ g ∈ e i, |y g| + h ^ 2 * (k ^ 2 * R)) ≤
        (1 + (#(e i) - 1) * h) * (1 - h * around e w i) := by
      nlinarith [mul_le_mul_of_nonneg_left (h3.trans h4) hh,
        mul_le_mul_of_nonneg_left h7 (sq_nonneg h)]
    have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg (hw i) (hc i))
    have h11 : w i * c i * (h * ∑ g ∈ e i, |y g| + h ^ 2 * (k ^ 2 * R)) ≤
        w i * (h * ∑ g ∈ e i, |y g| + h ^ 2 * (k ^ 2 * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw i) (hc1 i)) (by positivity)
    rw [grow]
    nlinarith
  have h12 := sum_le_sum fun i (_ : i ∈ univ) ↦ h2 i
  simp only [sum_sub_distrib, ← mul_sum] at h12
  rw [← sum_deg_mul] at h12
  have h13 : ∑ g, deg e w g * |y g| ≤ R * ∑ g, |y g| := by
    rw [mul_sum]
    exact sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_right (hR g) (abs_nonneg _)
  have h14 : h ^ 2 * (k ^ 2 * R) * ∑ i, w i ≤ h ^ 2 * (k ^ 2 * R) * (Fintype.card El * R) :=
    mul_le_mul_of_nonneg_left (sum_le_card_mul hw he hR) (by positivity)
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h13 hh]

end Step

end Nibble

end LittleGrasshopper.Gracious
