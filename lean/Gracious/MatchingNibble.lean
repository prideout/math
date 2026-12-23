/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.MatchingStep

/-!
# Matchings in weighted hypergraphs: many random steps

This file repeats the step of `Gracious.MatchingStep`. Since the costs of the selected edges and the
remaining weighted costs add up to a constant on average, up to small errors, some sequence of
choices gives a matching whose cost is almost the weighted sum of all costs (`Nibble.exists_steps`).
-/

open Finset

namespace LittleGrasshopper.Gracious

namespace Nibble

variable {ι El : Type*} [DecidableEq El] [Fintype ι] {e : ι → Finset El} {w w' : ι → ℝ} {k : ℕ}
  {h : ℝ}

/-- An average over the outcomes `i`, with probabilities `p i`, and one more outcome, with the
remaining probability, is attained or exceeded by an outcome of positive probability. -/
theorem exists_outcome (p Φ : ι → ℝ) (x Φ₀ : ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1)
    (hx : x ≤ (1 - ∑ i, p i) * Φ₀ + ∑ i, p i * Φ i) : x ≤ Φ₀ ∨ ∃ i, 0 < p i ∧ x ≤ Φ i := by
  by_contra! hcon
  obtain ⟨h0, h1⟩ := hcon
  have h2 : ∀ i, p i * Φ i ≤ p i * x := fun i ↦ by
    rcases (hp i).eq_or_lt with hi | hi
    · simp [← hi]
    · exact mul_le_mul_of_nonneg_left (h1 i hi).le hi.le
  have h3 : ∑ i, p i * Φ i ≤ (∑ i, p i) * x := by
    rw [sum_mul]; exact sum_le_sum fun i _ ↦ h2 i
  have h4 : ∑ i, p i = 1 := by nlinarith
  obtain ⟨i, -, hi⟩ : ∃ i ∈ univ, 0 < p i := by
    by_contra! hcon
    linarith [sum_nonpos hcon]
  have h5 : ∑ i, p i * Φ i < ∑ i, p i * x :=
    sum_lt_sum (fun i _ ↦ h2 i) ⟨i, mem_univ i, mul_lt_mul_of_pos_left (h1 i hi) hi⟩
  rw [← sum_mul, h4] at h5
  rw [h4] at hx
  linarith

theorem deg_mono (hw : ∀ i, w i ≤ w' i) (g : El) : deg e w g ≤ deg e w' g :=
  sum_le_sum fun i _ ↦ hw i

theorem deg_mul_const (a : ℝ) (g : El) : deg e (fun i ↦ w i * a) g = deg e w g * a :=
  (sum_mul _ _ _).symm

theorem codegSum_mono [Fintype El] (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ w' i) :
    codegSum e w ≤ codegSum e w' :=
  sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦
    pow_le_pow_left₀ (sum_nonneg fun i _ ↦ hw i) (sum_le_sum fun i _ ↦ hw' i) 2

theorem codegSum_mul_const [Fintype El] (a : ℝ) :
    codegSum e (fun i ↦ w i * a) = codegSum e w * a ^ 2 := by
  simp only [codegSum, ← sum_mul, mul_pow]

omit [DecidableEq El] [Fintype ι] in
theorem growth_nonneg (he : ∀ i, (e i).Nonempty) (hh : 0 ≤ h) (i : ι) :
    0 ≤ (#(e i) - 1 : ℝ) * h :=
  mul_nonneg (sub_nonneg.2 (by exact_mod_cast (he i).card_pos)) hh

omit [DecidableEq El] [Fintype ι] in
theorem grow_nonneg (hw : ∀ i, 0 ≤ w i) (he : ∀ i, (e i).Nonempty) (hh : 0 ≤ h) (i : ι) :
    0 ≤ grow e h w i := mul_nonneg (hw i) (by linarith [growth_nonneg he hh i])

omit [DecidableEq El] [Fintype ι] in
theorem grow_le (hw : ∀ i, 0 ≤ w i) (hk : ∀ i, #(e i) ≤ k) (hh : 0 ≤ h) (i : ι) :
    grow e h w i ≤ w i * (1 + k * h) := by
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  have : (#(e i) : ℝ) ≤ k := by exact_mod_cast hk i
  nlinarith

omit [Fintype ι] in
theorem after_nonneg (hw : ∀ i, 0 ≤ w i) (he : ∀ i, (e i).Nonempty) (hh : 0 ≤ h) (j i : ι) :
    0 ≤ after e h w j i := mul_nonneg (grow_nonneg hw he hh i) (sub_nonneg.2 (meet_le_one i j))

omit [Fintype ι] in
theorem after_le (hw : ∀ i, 0 ≤ w i) (he : ∀ i, (e i).Nonempty) (hh : 0 ≤ h) (j i : ι) :
    after e h w j i ≤ grow e h w i :=
  mul_le_of_le_one_right (grow_nonneg hw he hh i) (by linarith [meet_nonneg (e := e) i j])

theorem deg_grow (g : El) : deg e (grow e h w) g = deg e w g + h * extra e w g := by
  rw [deg, deg, extra, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [grow]; ring

theorem deg_after (j : ι) (g : El) :
    deg e (after e h w j) g = deg e (grow e h w) g - lost e (grow e h w) g j := by
  rw [deg, deg, lost, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ ↦ by rw [after]; ring

omit [Fintype ι] in
theorem of_after_ne_zero {i j : ι} (hi : after e h w j i ≠ 0) :
    grow e h w i ≠ 0 ∧ Disjoint (e i) (e j) := by
  refine ⟨left_ne_zero_of_mul hi, ?_⟩
  by_contra hd
  exact right_ne_zero_of_mul hi (by simp [meet, hd])

/-- The inequality between the bounds of two successive steps. `W`, `V` and `S` are the weighted
sum of the costs, the sum of the squared deviations and the sum of the squared codegrees. -/
theorem step_arith {W V S EW EV Y n k R h β a α A D ε q p t : ℝ} (hV : 0 ≤ V) (hS : 0 ≤ S)
    (hSD : S ≤ D) (hn : 0 ≤ n) (hk : 0 ≤ k) (hR1 : 1 ≤ R) (hh : 0 ≤ h) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hβ : 0 ≤ β) (ha : 0 ≤ a) (haα : a ≤ α) (hαA : α ≤ A) (hY : R * Y ≤ R * β * n + a * V)
    (hε : R * β * n + h * (n * (k ^ 2 * R ^ 2)) +
      A * (6 * k * R * D + h * (n * (2 * k * R ^ 3 * n + k ^ 2 * R ^ 2))) ≤ ε)
    (hEW : (1 - h) * W - h * (R * Y) - h ^ 2 * (n * (k ^ 2 * R ^ 2)) ≤ EW)
    (hEV : EV ≤ (1 + 2 * R * h) * V + h * (6 * k * R * S) +
      h ^ 2 * (n * (2 * k * R ^ 3 * n + k ^ 2 * R ^ 2)))
    (hp : p = α * (1 + (2 * R + 1) * h)) :
    (1 - q * (1 - h)) * W - p * V - (t + 1) * (h * ε) ≤
      h * W + (1 - q) * EW - α * EV - t * (h * ε) := by
  have hα : 0 ≤ α := ha.trans haα
  have hA : 0 ≤ A := hα.trans hαA
  set X := R * β * n + a * V + h * (n * (k ^ 2 * R ^ 2)) with hX
  have hX0 : 0 ≤ X := by positivity
  have h1 : (1 - h) * W - h * X ≤ EW := by
    refine le_trans ?_ hEW
    nlinarith [mul_le_mul_of_nonneg_left hY hh]
  have h2 : (1 - q) * ((1 - h) * W) - h * X ≤ (1 - q) * EW := by
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hq1)
    nlinarith [mul_nonneg hq0 (mul_nonneg hh hX0)]
  set Z := 6 * k * R * D + h * (n * (2 * k * R ^ 3 * n + k ^ 2 * R ^ 2)) with hZ
  have hD : 0 ≤ D := hS.trans hSD
  have hZ0 : 0 ≤ Z := by positivity
  have h3 : EV ≤ (1 + 2 * R * h) * V + h * Z := by
    refine hEV.trans ?_
    have : 6 * k * R * S ≤ 6 * k * R * D := mul_le_mul_of_nonneg_left hSD (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this hh]
  have h4 : α * EV ≤ α * ((1 + 2 * R * h) * V) + h * (A * Z) := by
    have h5 := mul_le_mul_of_nonneg_left h3 hα
    have h6 := mul_le_mul_of_nonneg_right hαA (mul_nonneg hh hZ0)
    linarith
  have h7 : h * (a * V) ≤ h * (α * V) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haα hV) hh
  have h8 := mul_le_mul_of_nonneg_left hε hh
  subst hp
  linarith

variable [Fintype El]

/-- After `T` steps the selected edges form a matching that is nearly as good as the weights `w`. -/
theorem exists_steps {R β a A D ε : ℝ} {c : ι → ℝ} (hk : ∀ i, #(e i) ≤ k)
    (he : ∀ i, (e i).Nonempty) (hc : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hR1 : 1 ≤ R) (hh : 0 ≤ h)
    (hh1 : h ≤ 1) (hkh : k * h ≤ 1) (hprob : h * (Fintype.card El * R) ≤ 1) (hβ : 0 < β)
    (ha : R / β ≤ a)
    (hε : R * β * Fintype.card El + h * (Fintype.card El * (k ^ 2 * R ^ 2)) +
      A * (6 * k * R * D + h * (Fintype.card El *
        (2 * k * R ^ 3 * Fintype.card El + k ^ 2 * R ^ 2))) ≤ ε) (T : ℕ) :
    ∀ (w : ι → ℝ) (y : El → ℝ), (∀ i, 0 ≤ w i) → (∀ g, deg e w g * (1 + k * h) ^ T ≤ R) →
      codegSum e w * ((1 + k * h) ^ 2) ^ T ≤ D →
      (∀ i, w i ≠ 0 → ∀ g ∈ e i, deg e w g = 1 + y g) → a * (1 + (2 * R + 1) * h) ^ T ≤ A →
      ∃ M : Finset ι, (∀ i ∈ M, 0 < w i) ∧ (M : Set ι).PairwiseDisjoint e ∧
        (1 - (1 - h) ^ T) * ∑ i, w i * c i - a * (1 + (2 * R + 1) * h) ^ T * ∑ g, y g ^ 2 -
          T * (h * ε) ≤ ∑ i ∈ M, c i := by
  classical
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  have hkh0 : 0 ≤ k * h := by positivity
  induction T with
  | zero =>
    intro w y _ _ _ _ _
    refine ⟨∅, by simp, by simp, ?_⟩
    have := mul_nonneg ha0 (sum_nonneg fun g (_ : g ∈ univ) ↦ sq_nonneg (y g))
    simpa using this
  | succ T ih =>
    intro w y hw hdeg hS hy hA
    -- the bounds for the present weights
    have hpow : 1 ≤ (1 + k * h) ^ (T + 1) := one_le_pow₀ (by linarith)
    have hR : ∀ g, deg e w g ≤ R := fun g ↦
      (le_mul_of_one_le_right (deg_nonneg hw g) hpow).trans (hdeg g)
    have hSD : codegSum e w ≤ D :=
      (le_mul_of_one_le_right (codegSum_nonneg e w)
        (one_le_pow₀ (one_le_pow₀ (by linarith)))).trans hS
    set p := 1 + (2 * R + 1) * h with hp
    have hp1 : 1 ≤ p := by rw [hp]; nlinarith
    have hpT : 1 ≤ p ^ T := one_le_pow₀ hp1
    have haA : a * p ^ T ≤ A :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 T.le_succ) ha0).trans hA
    -- the bounds for the weights after the step
    have hgdeg : ∀ g, deg e (grow e h w) g * (1 + k * h) ^ T ≤ R := fun g ↦ by
      refine le_trans ?_ (hdeg g)
      rw [pow_succ', ← mul_assoc, ← deg_mul_const (w := w)]
      exact mul_le_mul_of_nonneg_right (deg_mono (grow_le hw hk hh) g) (by positivity)
    have hgS : codegSum e (grow e h w) * ((1 + k * h) ^ 2) ^ T ≤ D := by
      refine le_trans ?_ hS
      rw [pow_succ' (_ ^ 2), ← mul_assoc, ← codegSum_mul_const (w := w)]
      exact mul_le_mul_of_nonneg_right
        (codegSum_mono (grow_nonneg hw he hh) (grow_le hw hk hh)) (by positivity)
    have hgy : ∀ i, grow e h w i ≠ 0 → ∀ g ∈ e i,
        deg e (grow e h w) g = 1 + growDev e h w y g := fun i hi g hg ↦ by
      rw [deg_grow, hy i (left_ne_zero_of_mul hi) g hg, growDev, add_assoc]
    -- the average over the outcomes
    have hwsum : h * ∑ j, w j ≤ 1 :=
      (mul_le_mul_of_nonneg_left (sum_le_card_mul hw he hR) hh).trans hprob
    have hEV := sum_dev_step hw hk he hR hR1 hh hkh hy
    have hEW := sum_weight_step hw hk he hR hR1 hh hy hc hc1
    have hY : R * ∑ g, |y g| ≤ R * β * Fintype.card El + a * ∑ g, y g ^ 2 := by
      have h1 : R * β * Fintype.card El = ∑ g : El, R * β := by simp; ring
      rw [h1, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun g _ ↦ ?_
      have h2 : |y g| ≤ β + y g ^ 2 / β := by
        rw [← sub_le_iff_le_add', le_div_iff₀ hβ, ← sq_abs]
        nlinarith [sq_nonneg (|y g| - β), abs_nonneg (y g)]
      calc R * |y g| ≤ R * (β + y g ^ 2 / β) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = R * β + R / β * y g ^ 2 := by ring
        _ ≤ _ := by gcongr
    have key := step_arith (t := T) (sum_nonneg fun g _ ↦ sq_nonneg (y g)) (codegSum_nonneg e w)
      hSD (Nat.cast_nonneg _) k.cast_nonneg hR1 hh (pow_nonneg (sub_nonneg.2 hh1) T)
      (pow_le_one₀ (sub_nonneg.2 hh1) (by linarith)) hβ.le ha0 (le_mul_of_one_le_right ha0 hpT) haA
      hY hε hEW hEV (p := a * p ^ (T + 1)) (by rw [pow_succ, mul_assoc])
    obtain h1 | ⟨j, hj, h1⟩ := exists_outcome (fun j ↦ h * w j)
      (fun j ↦ c j + ((1 - (1 - h) ^ T) * ∑ i, after e h w j i * c i -
        a * p ^ T * ∑ g, afterDev e h w y j g ^ 2 - T * (h * ε)))
      ((1 - (1 - h) ^ (T + 1)) * ∑ i, w i * c i - a * p ^ (T + 1) * ∑ g, y g ^ 2 -
        ((T + 1 : ℕ) : ℝ) * (h * ε))
      ((1 - (1 - h) ^ T) * ∑ i, grow e h w i * c i - a * p ^ T * ∑ g, growDev e h w y g ^ 2 -
        T * (h * ε)) (fun j ↦ mul_nonneg hh (hw j)) (by rwa [← mul_sum]) (by
        rw [Nat.cast_succ, pow_succ (1 - h)]
        refine key.trans_eq ?_
        have h2 : ∀ F G : ι → ℝ, ∑ j, h * w j * (c j + ((1 - (1 - h) ^ T) * F j -
            a * p ^ T * G j - T * (h * ε))) = h * ∑ j, w j * c j +
            (1 - (1 - h) ^ T) * (h * ∑ j, w j * F j) - a * p ^ T * (h * ∑ j, w j * G j) -
            (h * ∑ j, w j) * (T * (h * ε)) := by
          intro F G
          simp only [mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun j _ ↦ by ring
        rw [h2, ← mul_sum]
        ring)
    · obtain ⟨M, hM, hMd, hMc⟩ := ih _ _ (grow_nonneg hw he hh) hgdeg hgS hgy haA
      exact ⟨M, fun i hi ↦ (hw i).lt_of_ne' (left_ne_zero_of_mul (hM i hi).ne'), hMd, h1.trans hMc⟩
    · obtain ⟨M, hM, hMd, hMc⟩ := ih (after e h w j) (afterDev e h w y j) (after_nonneg hw he hh j)
        (fun g ↦ le_trans (mul_le_mul_of_nonneg_right (deg_mono (after_le hw he hh j) g)
          (by positivity)) (hgdeg g))
        (le_trans (mul_le_mul_of_nonneg_right
          (codegSum_mono (after_nonneg hw he hh j) (after_le hw he hh j)) (by positivity)) hgS)
        (fun i hi g hg ↦ by
          obtain ⟨h2, h3⟩ := of_after_ne_zero hi
          rw [deg_after, hgy i h2 g hg, afterDev,
            ite_eq_right fun hgj ↦ disjoint_left.1 h3 hg hgj, add_sub_assoc]) haA
      have hMj : ∀ i ∈ M, grow e h w i ≠ 0 ∧ Disjoint (e i) (e j) := fun i hi ↦
        of_after_ne_zero (hM i hi).ne'
      have hjM : j ∉ M := fun hj' ↦ (he j).ne_empty (disjoint_self_iff_empty _ |>.1 (hMj j hj').2)
      refine ⟨insert j M, ?_, ?_, ?_⟩
      · simp only [mem_insert, forall_eq_or_imp]
        exact ⟨pos_of_mul_pos_right hj hh, fun i hi ↦
          (hw i).lt_of_ne' (left_ne_zero_of_mul (hMj i hi).1)⟩
      · rw [coe_insert]
        exact hMd.insert fun i hi _ ↦ (hMj i hi).2.symm
      · rw [sum_insert hjM]
        linarith

end Nibble

end LittleGrasshopper.Gracious
