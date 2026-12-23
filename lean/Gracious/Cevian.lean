/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Basic

/-!
# Three cevians

Let `0 < c < 1`, and let `ϑ` be uniform on `(0, 1)`. In the triangle with the vertices `(0, 0)`,
`(0, 1)` and `(1, 1)`, each of the following points `(X, Y)` is uniform on a segment from a vertex
to the opposite side.

* I: `X = ϑ` and `Y = c + (1 - c) ϑ`, so that `Y - X = c (1 - ϑ)`;
* II: `X = c ϑ` and `Y = ϑ`, so that `Y - X = (1 - c) ϑ`;
* III: `X = c (1 - ϑ)` and `Y = c + (1 - c) ϑ`, so that `Y - X = ϑ`.

So `X`, `Y` and `Y - X` are uniform on intervals, and a mixture of the three points gives them
densities that are constant between the points `0`, `c`, `1 - c` and `1`. This file finds a mixture
for which two weighted sums of these densities are bounded by the total weight.
-/

open Finset

namespace LittleGrasshopper.Gracious

/-- The density at `u` of a mixture with the probabilities `p κ` of the uniform distributions on the
open intervals from `l κ` to `l κ + g κ`. -/
noncomputable def density (l g p : Fin 3 → ℝ) (u : ℝ) : ℝ :=
  ∑ κ, if l κ < u ∧ u < l κ + g κ then p κ / g κ else 0

theorem density_nonneg {l g p : Fin 3 → ℝ} (hg : ∀ κ, 0 < g κ) (hp : ∀ κ, 0 ≤ p κ) (u : ℝ) :
    0 ≤ density l g p u :=
  sum_nonneg fun κ _ ↦ by split_ifs; exacts [div_nonneg (hp κ) (hg κ).le, le_rfl]

/-- The left ends of the ranges of `X` on the three cevians. -/
def startX : Fin 3 → ℝ := ![0, 0, 0]

/-- The lengths of the ranges of `X` on the three cevians. -/
def widthX (c : ℝ) : Fin 3 → ℝ := ![1, c, c]

/-- The left ends of the ranges of `Y` on the three cevians. -/
def startY (c : ℝ) : Fin 3 → ℝ := ![c, 0, c]

/-- The lengths of the ranges of `Y` on the three cevians. -/
def widthY (c : ℝ) : Fin 3 → ℝ := ![1 - c, 1, 1 - c]

/-- The left ends of the ranges of `Y - X` on the three cevians. -/
def startD : Fin 3 → ℝ := ![0, 0, 0]

/-- The lengths of the ranges of `Y - X` on the three cevians. -/
def widthD (c : ℝ) : Fin 3 → ℝ := ![c, 1 - c, 1]

theorem density_X (c : ℝ) (p : Fin 3 → ℝ) (u : ℝ) : density startX (widthX c) p u =
    (if 0 < u ∧ u < 0 + 1 then p 0 / 1 else 0) + (if 0 < u ∧ u < 0 + c then p 1 / c else 0) +
      if 0 < u ∧ u < 0 + c then p 2 / c else 0 := Fin.sum_univ_three _

theorem density_Y (c : ℝ) (p : Fin 3 → ℝ) (u : ℝ) : density (startY c) (widthY c) p u =
    (if c < u ∧ u < c + (1 - c) then p 0 / (1 - c) else 0) +
      (if 0 < u ∧ u < 0 + 1 then p 1 / 1 else 0) +
      if c < u ∧ u < c + (1 - c) then p 2 / (1 - c) else 0 := Fin.sum_univ_three _

theorem density_D (c : ℝ) (p : Fin 3 → ℝ) (u : ℝ) : density startD (widthD c) p u =
    (if 0 < u ∧ u < 0 + c then p 0 / c else 0) +
      (if 0 < u ∧ u < 0 + (1 - c) then p 1 / (1 - c) else 0) +
      if 0 < u ∧ u < 0 + 1 then p 2 / 1 else 0 := Fin.sum_univ_three _

/-- Two numbers `x / c` and `y / (1 - c)`, of which at most one is counted. -/
theorem ite_add_ite_le {c x y A : ℝ} (hc : 0 < c) (hc' : 0 < 1 - c) (hA : 0 ≤ A) (hx : x ≤ c * A)
    (hy : y ≤ (1 - c) * A) {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬ (P ∧ Q)) :
    (if P then x / c else 0) + (if Q then y / (1 - c) else 0) ≤ A := by
  have h₁ : x / c ≤ A := by rwa [div_le_iff₀' hc]
  have h₂ : y / (1 - c) ≤ A := by rwa [div_le_iff₀' hc']
  by_cases hP : P <;> by_cases hQ : Q
  · exact absurd ⟨hP, hQ⟩ h
  · simpa [hP, hQ] using h₁
  · simpa [hP, hQ] using h₂
  · simpa [hP, hQ] using hA

theorem ite_le_self' {x : ℝ} (hx : 0 ≤ x) (P : Prop) [Decidable P] :
    (if P then x / 1 else 0) ≤ x := by
  rw [div_one]; split_ifs; exacts [le_rfl, hx]

/-- The bound for the labels. -/
theorem density_label_le {a b c A M : ℝ} {p : Fin 3 → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (hc' : 0 < 1 - c) (hp : ∀ κ, 0 ≤ p κ) (hA : 0 ≤ A) (h₁ : a * (p 1 + p 2) ≤ c * A)
    (h₂ : b * (p 0 + p 2) ≤ (1 - c) * A) (hM : a * p 0 + b * p 1 + A ≤ M) (u : ℝ) :
    a * density startX (widthX c) p u + b * density (startY c) (widthY c) p u ≤ M := by
  have key := ite_add_ite_le hc hc' hA h₁ h₂ (P := 0 < u ∧ u < 0 + c)
    (Q := c < u ∧ u < c + (1 - c)) (by rintro ⟨h, h'⟩; linarith [h.2, h'.1])
  have k₁ := mul_le_mul_of_nonneg_left (ite_le_self' (hp 0) (0 < u ∧ u < 0 + 1)) ha
  have k₂ := mul_le_mul_of_nonneg_left (ite_le_self' (hp 1) (0 < u ∧ u < 0 + 1)) hb
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add k₁ k₂) key).trans hM)
  rw [density_X, density_Y]
  split_ifs <;> ring

/-- The bound for the lengths. -/
theorem density_length_le {e s s' c A A' M : ℝ} {p : Fin 3 → ℝ} (he : 0 ≤ e) (hs : 0 ≤ s)
    (hs' : 0 ≤ s') (hc : 0 < c) (hc' : 0 < 1 - c) (hp : ∀ κ, 0 ≤ p κ) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (h₁ : e * p 0 ≤ c * A) (h₂ : s * (p 0 + p 2) ≤ (1 - c) * A)
    (h₃ : s' * (p 1 + p 2) ≤ c * A') (h₄ : e * p 1 ≤ (1 - c) * A')
    (hM : e * p 2 + s * p 1 + s' * p 0 + A + A' ≤ M) (u : ℝ) :
    e * density startD (widthD c) p u + s * density (startY c) (widthY c) p u +
      s' * density startX (widthX c) p (1 - u) ≤ M := by
  have key := ite_add_ite_le hc hc' hA h₁ h₂ (P := 0 < u ∧ u < 0 + c)
    (Q := c < u ∧ u < c + (1 - c)) (by rintro ⟨h, h'⟩; linarith [h.2, h'.1])
  have key' := ite_add_ite_le hc hc' hA' h₃ h₄ (P := 0 < 1 - u ∧ 1 - u < 0 + c)
    (Q := 0 < u ∧ u < 0 + (1 - c)) (by rintro ⟨h, h'⟩; linarith [h.2, h'.2])
  have k₁ := mul_le_mul_of_nonneg_left (ite_le_self' (hp 2) (0 < u ∧ u < 0 + 1)) he
  have k₂ := mul_le_mul_of_nonneg_left (ite_le_self' (hp 1) (0 < u ∧ u < 0 + 1)) hs
  have k₃ := mul_le_mul_of_nonneg_left (ite_le_self' (hp 0) (0 < 1 - u ∧ 1 - u < 0 + 1)) hs'
  refine le_trans (le_of_eq ?_)
    ((add_le_add (add_le_add (add_le_add (add_le_add k₁ k₂) k₃) key) key').trans hM)
  rw [density_X, density_Y, density_D]
  split_ifs <;> ring

/-- **Lemma 2** of Note 0014 (three cevians), with a lower bound for the distance of `c` from `0`
and `1`. -/
theorem exists_cevians {a b e s s' β R : ℝ} (hβ : 0 < β) (ha : β ≤ a) (hb : β ≤ b) (he : β ≤ e)
    (hs : β ≤ s) (hs' : β ≤ s') (hR : e + s + s' ≤ R) (hab : a + b ≤ e + s + s')
    (h : s * s' < e ^ 2 ∨ a + b ≤ s + s') :
    ∃ (c : ℝ) (p : Fin 3 → ℝ), β ^ 2 / R ^ 2 ≤ c ∧ β ^ 2 / R ^ 2 ≤ 1 - c ∧ (∀ κ, 0 ≤ p κ) ∧
      ∑ κ, p κ = 1 ∧
      (∀ u, a * density startX (widthX c) p u + b * density (startY c) (widthY c) p u ≤
        e + s + s') ∧
      ∀ u, e * density startD (widthD c) p u + s * density (startY c) (widthY c) p u +
        s' * density startX (widthX c) p (1 - u) ≤ e + s + s' := by
  have ha₀ := hβ.trans_le ha
  have hb₀ := hβ.trans_le hb
  have he₀ := hβ.trans_le he
  have hs₀ := hβ.trans_le hs
  have hs₀' := hβ.trans_le hs'
  have hR₀ : 0 < R := by linarith
  have hγ : 0 < β ^ 2 / R ^ 2 := by positivity
  rcases h with h | h
  · -- all three cevians, after `a` was increased to `a + b = e + s + s'`
    obtain ⟨a', haa', hab'⟩ : ∃ a', a ≤ a' ∧ a' + b = e + s + s' := ⟨e + s + s' - b, by linarith,
      by ring⟩
    have ha₀' : 0 < a' := ha₀.trans_le haa'
    set n := a' * e + b * s' with hn
    set k := b * e + a' * s with hk
    have hn₀ : 0 < n := by positivity
    have hk₀ : 0 < k := by positivity
    have hββ : ∀ {x y : ℝ}, β ≤ x → β ≤ y → β ^ 2 ≤ x * y := fun hx hy ↦ by
      rw [sq]; exact mul_le_mul hx hy hβ.le (hβ.le.trans hx)
    have hnk : n + k ≤ R ^ 2 := by
      have : n + k ≤ (a' + b) * (e + s + s') := by
        rw [hn, hk]; nlinarith [mul_pos ha₀' hs₀', mul_pos hb₀ hs₀]
      rw [hab'] at this
      nlinarith
    have hbound : ∀ x, β ^ 2 ≤ x → β ^ 2 / R ^ 2 ≤ x / (n + k) := fun x hx ↦
      div_le_div₀ ((sq_nonneg β).trans hx) hx (by positivity) hnk
    have hc' : 1 - n / (n + k) = k / (n + k) := by field_simp; ring
    have hc₁ : β ^ 2 / R ^ 2 ≤ n / (n + k) :=
      hbound n (by linarith [hββ (ha.trans haa') he, mul_pos hb₀ hs₀'])
    have hc₂ : β ^ 2 / R ^ 2 ≤ 1 - n / (n + k) := by
      rw [hc']; exact hbound k (by linarith [hββ hb he, mul_pos ha₀' hs₀])
    have hΔ : 0 ≤ e ^ 2 - s * s' := by linarith
    have hp : ∀ κ, 0 ≤ (![a' * s / k, b * s' / n, a' * b * (e ^ 2 - s * s') / (k * n)] :
        Fin 3 → ℝ) κ := by
      intro κ
      fin_cases κ
      · exact div_nonneg (by positivity) hk₀.le
      · exact div_nonneg (by positivity) hn₀.le
      · exact div_nonneg (mul_nonneg (by positivity) hΔ) (by positivity)
    have hsum : a' * s / k + b * s' / n + a' * b * (e ^ 2 - s * s') / (k * n) = 1 := by
      field_simp; rw [hn, hk]; ring
    have h₀₂ : a' * s / k + a' * b * (e ^ 2 - s * s') / (k * n) = a' * e / n := by
      field_simp; rw [hn, hk]; ring
    have h₁₂ : b * s' / n + a' * b * (e ^ 2 - s * s') / (k * n) = b * e / k := by
      field_simp; rw [hn, hk]; ring
    refine ⟨n / (n + k), ![a' * s / k, b * s' / n, a' * b * (e ^ 2 - s * s') / (k * n)], hc₁, hc₂,
      hp, ?_, fun u ↦ ?_, fun u ↦ ?_⟩
    · simpa [Fin.sum_univ_three] using hsum
    · refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right haa' (density_nonneg ?_ hp u))
        _) (density_label_le (A := a' * (b * e / k) + b * (a' * e / n)) ha₀'.le hb₀.le
          (hγ.trans_le hc₁) (hγ.trans_le hc₂) hp (by positivity) ?_ ?_ ?_ u)
      · intro κ; fin_cases κ
        exacts [one_pos, hγ.trans_le hc₁, hγ.trans_le hc₁]
      · simp only [Matrix.cons_val]
        rw [h₁₂]
        refine le_of_eq ?_
        field_simp
      · simp only [Matrix.cons_val]
        rw [h₀₂, hc']
        refine le_of_eq ?_
        field_simp
      · simp only [Matrix.cons_val]
        rw [← h₁₂, ← h₀₂]
        linear_combination (a' + b) * hsum + hab'
    · refine density_length_le (A := e * (a' * s / k) + s * (a' * e / n))
        (A' := s' * (b * e / k) + e * (b * s' / n)) he₀.le hs₀.le hs₀'.le
        (hγ.trans_le hc₁) (hγ.trans_le hc₂) hp (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_ u
      · simp only [Matrix.cons_val]
        refine le_of_eq ?_
        field_simp
      · simp only [Matrix.cons_val]
        rw [h₀₂, hc']
        refine le_of_eq ?_
        field_simp
      · simp only [Matrix.cons_val]
        rw [h₁₂]
        refine le_of_eq ?_
        field_simp
      · simp only [Matrix.cons_val]
        rw [hc']
        refine le_of_eq ?_
        field_simp
      · simp only [Matrix.cons_val]
        rw [← h₁₂, ← h₀₂]
        linear_combination (e + s + s') * hsum
  · -- one cevian is enough
    have hβR : β ^ 2 / R ^ 2 ≤ β / R := by
      rw [← div_pow]
      exact pow_le_of_le_one (by positivity) ((div_le_one hR₀).2 (by linarith)) two_ne_zero
    have hbound : ∀ x y, β ≤ x → 0 < y → x + y ≤ R → β ^ 2 / R ^ 2 ≤ x / (x + y) :=
      fun x y hx hy hxy ↦ hβR.trans
        (div_le_div₀ (hβ.le.trans hx) hx (by linarith) hxy)
    have hcompl : ∀ x y : ℝ, 0 < x → 0 < y → 1 - x / (x + y) = y / (y + x) := by
      intro x y hx hy; field_simp; ring
    rcases le_total (b * s') (a * s) with hbs | hbs
    · have hc' := hcompl e s he₀ hs₀
      have hc₁ := hbound e s he hs₀ (by linarith)
      have hc₂ : β ^ 2 / R ^ 2 ≤ 1 - e / (e + s) := hc' ▸ hbound s e hs he₀ (by linarith)
      have hp : ∀ κ, 0 ≤ (![1, 0, 0] : Fin 3 → ℝ) κ := by intro κ; fin_cases κ <;> simp
      refine ⟨e / (e + s), ![1, 0, 0], hc₁, hc₂, hp, by simp [Fin.sum_univ_three], fun u ↦ ?_,
        fun u ↦ ?_⟩
      · refine density_label_le (A := b * (s + e) / s) ha₀.le hb₀.le (hγ.trans_le hc₁)
          (hγ.trans_le hc₂) hp (by positivity) ?_ ?_ ?_ u
        · simp only [Matrix.cons_val]
          rw [add_zero, mul_zero]; positivity
        · simp only [Matrix.cons_val]
          rw [hc']
          refine le_of_eq ?_
          field_simp; ring
        · simp only [Matrix.cons_val]
          have hbs' : b ≤ s := le_of_mul_le_mul_right (by nlinarith) (add_pos hs₀ hs₀')
          have : b * e / s ≤ e := by
            rw [div_le_iff₀ hs₀, mul_comm e]
            exact mul_le_mul_of_nonneg_right hbs' he₀.le
          have h' : b * (s + e) / s = b + b * e / s := by field_simp
          rw [h']; linarith
      · refine density_length_le (A := e + s) (A' := 0) he₀.le hs₀.le hs₀'.le (hγ.trans_le hc₁)
          (hγ.trans_le hc₂) hp (by positivity) le_rfl ?_ ?_ ?_ ?_ ?_ u <;>
          simp only [Matrix.cons_val]
        · refine le_of_eq ?_
          field_simp
        · rw [hc']
          refine le_of_eq ?_
          field_simp; ring
        · simp
        · simp
        · linarith
    · have hc' := hcompl s' e hs₀' he₀
      have hc₁ := hbound s' e hs' he₀ (by linarith)
      have hc₂ : β ^ 2 / R ^ 2 ≤ 1 - s' / (s' + e) := hc' ▸ hbound e s' he hs₀' (by linarith)
      have hp : ∀ κ, 0 ≤ (![0, 1, 0] : Fin 3 → ℝ) κ := by intro κ; fin_cases κ <;> simp
      refine ⟨s' / (s' + e), ![0, 1, 0], hc₁, hc₂, hp, by simp [Fin.sum_univ_three], fun u ↦ ?_,
        fun u ↦ ?_⟩
      · refine density_label_le (A := a * (s' + e) / s') ha₀.le hb₀.le (hγ.trans_le hc₁)
          (hγ.trans_le hc₂) hp (by positivity) ?_ ?_ ?_ u
        · simp only [Matrix.cons_val]
          refine le_of_eq ?_
          field_simp; ring
        · simp only [Matrix.cons_val]
          rw [add_zero, mul_zero]
          exact mul_nonneg (hγ.le.trans hc₂) (by positivity)
        · simp only [Matrix.cons_val]
          have has' : a ≤ s' := le_of_mul_le_mul_right (by nlinarith) (add_pos hs₀ hs₀')
          have : a * e / s' ≤ e := by
            rw [div_le_iff₀ hs₀', mul_comm e]
            exact mul_le_mul_of_nonneg_right has' he₀.le
          have h' : a * (s' + e) / s' = a + a * e / s' := by field_simp
          rw [h']; linarith
      · refine density_length_le (A := 0) (A' := s' + e) he₀.le hs₀.le hs₀'.le (hγ.trans_le hc₁)
          (hγ.trans_le hc₂) hp le_rfl (by positivity) ?_ ?_ ?_ ?_ ?_ u <;>
          simp only [Matrix.cons_val]
        · simp
        · simp
        · refine le_of_eq ?_
          field_simp; ring
        · rw [hc']
          refine le_of_eq ?_
          field_simp; ring
        · linarith

end LittleGrasshopper.Gracious
