/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Cevian

/-!
# Placing the pieces

A discrete version of the mixture of three cevians. The parameter of a cevian is `t / N` for an
integer `t` that is not too close to `0` or `N`, and the coordinates are rounded down to integers.
Every window of `U` consecutive integers then contains a coordinate with a probability of at most
`(1 + η) U / N` times its density at any point near the window.
-/

open Finset

namespace LittleGrasshopper.Gracious

/-- A set of integers in an interval of length `K` has at most `K + 1` elements. -/
theorem card_le_of_dist_le {N : ℕ} (S : Finset (Fin N)) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ t ∈ S, ∀ t' ∈ S, |((t : ℕ) : ℝ) - (t' : ℕ)| ≤ K) : (#S : ℝ) ≤ K + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [card_empty, Nat.cast_zero]; linarith
  have hsub : S.map Fin.valEmbedding ⊆ Icc (S.min' hS : ℕ) (S.max' hS : ℕ) := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_map.1 hi
    exact mem_Icc.2 ⟨S.min'_le t ht, S.le_max' t ht⟩
  have h₁ := card_le_card hsub
  have h₂ : (S.min' hS : ℕ) ≤ (S.max' hS : ℕ) := S.min'_le _ (S.max'_mem hS)
  rw [card_map, Nat.card_Icc] at h₁
  have h₃ : (#S : ℝ) + (S.min' hS : ℕ) ≤ (S.max' hS : ℕ) + 1 := by
    exact_mod_cast (by omega : #S + (S.min' hS : ℕ) ≤ (S.max' hS : ℕ) + 1)
  have h₄ := (le_abs_self _).trans (h _ (S.max'_mem hS) _ (S.min'_mem hS))
  linarith

/-- The integers `t < N` that are not too close to `0` or `N`. -/
noncomputable def middle (N : ℕ) (μ : ℝ) : Finset (Fin N) :=
  {t | μ * N ≤ (t : ℕ) ∧ ((t : ℕ) : ℝ) ≤ (1 - μ) * N}

theorem card_middle_ge {N : ℕ} {μ : ℝ} (hN : 0 < N) (hμ : 0 < μ) (hμ' : μ ≤ 1) :
    (1 - 2 * μ) * N - 1 ≤ #(middle N μ) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsub : Icc ⌈μ * N⌉₊ ⌊(1 - μ) * N⌋₊ ⊆ (middle N μ).map Fin.valEmbedding := by
    intro i hi
    rw [mem_Icc, Nat.ceil_le, Nat.le_floor_iff (by nlinarith)] at hi
    have hiN : i < N := by
      have : (i : ℝ) < N := by nlinarith [mul_pos hμ hN']
      exact_mod_cast this
    exact mem_map.2 ⟨⟨i, hiN⟩, by simpa [middle] using hi, rfl⟩
  have h₁ := card_le_card hsub
  rw [card_map, Nat.card_Icc] at h₁
  have h₂ : (⌊(1 - μ) * N⌋₊ : ℝ) + 1 ≤ #(middle N μ) + ⌈μ * N⌉₊ := by
    exact_mod_cast (by omega : ⌊(1 - μ) * N⌋₊ + 1 ≤ #(middle N μ) + ⌈μ * N⌉₊)
  have h₃ := Nat.lt_floor_add_one ((1 - μ) * N)
  have h₄ := Nat.ceil_lt_add_one (mul_pos hμ hN').le
  linarith

/-- `w` runs through the interval from `N * l` to `N * (l + g)` in steps of `g`, in one of the two
directions. -/
def IsRun (N : ℕ) (l g : ℝ) (w : Fin N → ℝ) : Prop :=
  (∀ t, w t = N * l + g * (t : ℕ)) ∨ ∀ t, w t = N * l + g * (N - (t : ℕ))

theorem IsRun.bounds {N : ℕ} {l g γ μ : ℝ} {w : Fin N → ℝ} (hw : IsRun N l g w) (hγ : 0 < γ)
    (hg : γ ≤ g) (hμ : 0 ≤ μ) {t : Fin N} (ht : t ∈ middle N μ) :
    N * l + γ * μ * N ≤ w t ∧ w t ≤ N * (l + g) - γ * μ * N := by
  simp only [middle, mem_filter, mem_univ, true_and] at ht
  have h₀ : 0 ≤ μ * N := by positivity
  have h₁ : γ * (μ * N) ≤ g * (μ * N) := mul_le_mul_of_nonneg_right hg h₀
  have h₂ := mul_le_mul_of_nonneg_left ht.1 (hγ.le.trans hg)
  have h₃ := mul_le_mul_of_nonneg_left ht.2 (hγ.le.trans hg)
  rcases hw with hw | hw <;> rw [hw] <;> constructor <;> linarith

theorem IsRun.abs_sub {N : ℕ} {l g : ℝ} {w : Fin N → ℝ} (hw : IsRun N l g w) (hg : 0 < g)
    (t t' : Fin N) : |w t - w t'| = g * |((t : ℕ) : ℝ) - (t' : ℕ)| := by
  rcases hw with hw | hw <;> rw [hw, hw]
  · rw [← abs_of_pos hg, ← abs_mul, abs_of_pos hg]; congr 1; ring
  · rw [← abs_of_pos hg, ← abs_mul, abs_of_pos hg, ← abs_neg]; congr 1; ring

/-- The number of rounded values in a window of `U` integers up to `z`, compared with the interval
at a point `z'` near `z`. -/
theorem card_window_le {N U : ℕ} {l g γ μ : ℝ} {w : Fin N → ℝ} {W : Fin N → ℤ}
    (hw : IsRun N l g w) (hγ : 0 < γ) (hg : γ ≤ g) (hg' : g ≤ 1) (hμ : 0 ≤ μ)
    (hW : ∀ t, |(W t : ℝ) - w t| < 1) {z z' : ℤ} (hz : |(z - z' : ℝ)| + U + 1 ≤ γ * μ * N) :
    (#{t ∈ middle N μ | z - U < W t ∧ W t ≤ z} : ℝ) ≤
      if N * l < z' ∧ z' < N * (l + g) then (U + 2) / g else 0 := by
  have hg₀ : 0 < g := hγ.trans_le hg
  have hcast : ∀ t ∈ ({t ∈ middle N μ | z - U < W t ∧ W t ≤ z} : Finset (Fin N)),
      (z : ℝ) - U < w t ∧ w t < z + 1 := by
    intro t ht
    have h₁ : (z : ℝ) - U + 1 ≤ W t := by
      exact_mod_cast (by have := (mem_filter.1 ht).2.1; omega : z - U + 1 ≤ W t)
    have h₂ : (W t : ℝ) ≤ z := by exact_mod_cast (mem_filter.1 ht).2.2
    have h₃ := abs_lt.1 (hW t)
    constructor <;> linarith [h₃.1, h₃.2]
  split_ifs with h
  · have hle : (#{t ∈ middle N μ | z - U < W t ∧ W t ≤ z} : ℝ) ≤ (U + 1) / g + 1 := by
      refine card_le_of_dist_le _ (by positivity) fun t ht t' ht' ↦ ?_
      rw [le_div_iff₀' hg₀, ← hw.abs_sub hg₀, abs_le]
      have h₁ := hcast t ht
      have h₂ := hcast t' ht'
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
    have h1g : 1 ≤ 1 / g := by rwa [le_div_iff₀ hg₀, one_mul]
    calc _ ≤ _ := hle
      _ ≤ (U + 1) / g + 1 / g := by linarith
      _ = (U + 2) / g := by ring
  · -- a value in the window would be too close to an end of the interval
    rw [filter_false_of_mem, card_empty, Nat.cast_zero]
    intro t ht hW'
    have h₁ := hcast t (mem_filter.2 ⟨ht, hW'⟩)
    have h₂ := hw.bounds hγ hg hμ ht
    have h₃ := abs_le.1 (le_refl |(z - z' : ℝ)|)
    have hU : (0 : ℝ) ≤ U := U.cast_nonneg
    exact h ⟨by linarith [h₁.2, h₂.1, h₃.2], by linarith [h₁.1, h₂.2, h₃.1]⟩

theorem filter_window {ι : Type*} [Fintype ι] (W : ι → ℤ) (z : ℤ) (U : ℕ) :
    ({i | W i ≤ z ∧ z < W i + U} : Finset ι) = ({i | z - U < W i ∧ W i ≤ z} : Finset ι) :=
  filter_congr fun i _ ↦ by omega

/-- The probability of the point with the parameter `t` on the cevian `κ`. -/
noncomputable def weight (N : ℕ) (μ : ℝ) (p : Fin 3 → ℝ) (ω : Fin 3 × Fin N) : ℝ :=
  if ω.2 ∈ middle N μ then p ω.1 / #(middle N μ) else 0

/-- The probability of a window, compared with the density at a point near the window. -/
theorem sum_window_le {N U : ℕ} {γ μ η : ℝ} {l g p : Fin 3 → ℝ} {w : Fin 3 → Fin N → ℝ}
    {W : Fin 3 × Fin N → ℤ} (hw : ∀ κ, IsRun N (l κ) (g κ) (w κ)) (hγ : 0 < γ)
    (hg : ∀ κ, γ ≤ g κ) (hg' : ∀ κ, g κ ≤ 1) (hμ : 0 ≤ μ) (hp : ∀ κ, 0 ≤ p κ)
    (hW : ∀ κ t, |(W (κ, t) : ℝ) - w κ t| < 1) (hN : 0 < N) (hcard : 0 < #(middle N μ))
    (hU : (N : ℝ) * (U + 2) ≤ (1 + η) * U * #(middle N μ)) {z z' : ℤ}
    (hz : |(z - z' : ℝ)| + U + 1 ≤ γ * μ * N) :
    N * ∑ ω with z - U < W ω ∧ W ω ≤ z, weight N μ p ω ≤
      U * ((1 + η) * density l g p (z' / N)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hcard' : (0 : ℝ) < #(middle N μ) := Nat.cast_pos.2 hcard
  have hsum : ∑ ω with z - U < W ω ∧ W ω ≤ z, weight N μ p ω =
      ∑ κ, (#{t ∈ middle N μ | z - U < W (κ, t) ∧ W (κ, t) ≤ z} : ℝ) *
        (p κ / #(middle N μ)) := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ ↦ ?_
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    refine Eq.trans (sum_congr rfl fun t _ ↦ ?_) (Fintype.sum_ite_mem (middle N μ) _)
    unfold weight
    split_ifs <;> rfl
  rw [hsum, density, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun κ _ ↦ ?_
  have hgκ : 0 < g κ := hγ.trans_le (hg κ)
  have h₁ := card_window_le (hw κ) hγ (hg κ) (hg' κ) hμ (hW κ) hz
  have hiff : (l κ < (z' : ℝ) / N ∧ (z' : ℝ) / N < l κ + g κ) ↔
      N * l κ < z' ∧ z' < N * (l κ + g κ) := by
    rw [lt_div_iff₀' hN', div_lt_iff₀' hN']
  have hpκ : 0 ≤ p κ / #(middle N μ) := div_nonneg (hp κ) hcard'.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ hpκ) hN'.le).trans ?_
  simp only [hiff]
  split_ifs
  · calc N * ((U + 2) / g κ * (p κ / #(middle N μ)))
        = N * (U + 2) * (p κ / (g κ * #(middle N μ))) := by field_simp
      _ ≤ (1 + η) * U * #(middle N μ) * (p κ / (g κ * #(middle N μ))) :=
          mul_le_mul_of_nonneg_right hU (div_nonneg (hp κ) (by positivity))
      _ = U * ((1 + η) * (p κ / g κ)) := by field_simp
  · simp

/-- `N` times the first coordinate of the point with the parameter `t / N` on a cevian. -/
noncomputable def posX (N : ℕ) (c : ℝ) (κ : Fin 3) (t : Fin N) : ℝ :=
  ![((t : ℕ) : ℝ), c * (t : ℕ), c * (N - (t : ℕ))] κ

/-- `N` times the second coordinate of the point with the parameter `t / N` on a cevian. -/
noncomputable def posY (N : ℕ) (c : ℝ) (κ : Fin 3) (t : Fin N) : ℝ :=
  ![N * c + (1 - c) * (t : ℕ), ((t : ℕ) : ℝ), N * c + (1 - c) * (t : ℕ)] κ

theorem isRun_posX (N : ℕ) (c : ℝ) (κ : Fin 3) :
    IsRun N (startX κ) (widthX c κ) (posX N c κ) := by
  fin_cases κ
  · exact .inl fun t ↦ show ((t : ℕ) : ℝ) = N * 0 + 1 * (t : ℕ) by ring
  · exact .inl fun t ↦ show c * (t : ℕ) = N * 0 + c * (t : ℕ) by ring
  · exact .inr fun t ↦ show c * (N - (t : ℕ)) = N * 0 + c * (N - (t : ℕ)) by ring

theorem isRun_posY (N : ℕ) (c : ℝ) (κ : Fin 3) :
    IsRun N (startY c κ) (widthY c κ) (posY N c κ) := by
  fin_cases κ
  · exact .inl fun t ↦ rfl
  · exact .inl fun t ↦ show ((t : ℕ) : ℝ) = N * 0 + 1 * (t : ℕ) by ring
  · exact .inl fun t ↦ rfl

theorem isRun_posD (N : ℕ) (c : ℝ) (κ : Fin 3) :
    IsRun N (startD κ) (widthD c κ) (fun t ↦ posY N c κ t - posX N c κ t) := by
  fin_cases κ
  · exact .inr fun t ↦
      show N * c + (1 - c) * (t : ℕ) - (t : ℕ) = N * 0 + c * (N - (t : ℕ)) by ring
  · exact .inl fun t ↦ show (t : ℕ) - c * (t : ℕ) = N * 0 + (1 - c) * (t : ℕ) by ring
  · exact .inl fun t ↦
      show N * c + (1 - c) * (t : ℕ) - c * (N - (t : ℕ)) = N * 0 + 1 * (t : ℕ) by ring

/-- The placement for a fixed `N` and a fixed mixture of the three cevians. -/
theorem exists_placement_of_cevians {N : ℕ} {lam γ μ η c : ℝ} {p : Fin 3 → ℝ} (hγ : 0 < γ)
    (hc : γ ≤ c) (hc' : γ ≤ 1 - c) (hp : ∀ κ, 0 ≤ p κ) (hp' : ∑ κ, p κ = 1) (hμ : 0 ≤ μ)
    (hN : 0 < N) (hlam : γ * μ = 20 * lam) (hlamN : 1 ≤ lam * N) (hcard : 0 < #(middle N μ))
    (hU : (N : ℝ) * (⌊lam * N⌋₊ + 2) ≤ (1 + η) * ⌊lam * N⌋₊ * #(middle N μ)) :
    ∃ (π : Fin 3 × Fin N → ℝ) (X Y : Fin 3 × Fin N → ℤ),
      (∀ ω, 0 ≤ π ω) ∧ ∑ ω, π ω = 1 ∧
      (∀ ω, π ω ≠ 0 → 10 * lam * N ≤ X ω ∧ X ω + 10 * lam * N ≤ Y ω ∧
        Y ω ≤ (1 - 10 * lam) * N) ∧
      ∀ z z' : ℤ, |(z - z' : ℝ)| ≤ 5 * lam * N →
        N * ∑ ω with X ω ≤ z ∧ z < X ω + ⌊lam * N⌋₊, π ω ≤
          ⌊lam * N⌋₊ * ((1 + η) * density startX (widthX c) p (z' / N)) ∧
        N * ∑ ω with Y ω ≤ z ∧ z < Y ω + ⌊lam * N⌋₊, π ω ≤
          ⌊lam * N⌋₊ * ((1 + η) * density (startY c) (widthY c) p (z' / N)) ∧
        N * ∑ ω with z - ⌊lam * N⌋₊ < Y ω - X ω ∧ Y ω - X ω ≤ z, π ω ≤
          ⌊lam * N⌋₊ * ((1 + η) * density startD (widthD c) p (z' / N)) := by
  have hγ1 : γ ≤ 1 := by linarith
  have hwX : ∀ κ, γ ≤ widthX c κ := by intro κ; fin_cases κ; exacts [hγ1, hc, hc]
  have hwY : ∀ κ, γ ≤ widthY c κ := by intro κ; fin_cases κ; exacts [hc', hγ1, hc']
  have hwD : ∀ κ, γ ≤ widthD c κ := by intro κ; fin_cases κ; exacts [hc, hc', hγ1]
  have h₁ : c ≤ 1 := by linarith
  have h₂ : 1 - c ≤ 1 := by linarith
  have hwX' : ∀ κ, widthX c κ ≤ 1 := by intro κ; fin_cases κ; exacts [le_rfl, h₁, h₁]
  have hwY' : ∀ κ, widthY c κ ≤ 1 := by intro κ; fin_cases κ; exacts [h₂, le_rfl, h₂]
  have hwD' : ∀ κ, widthD c κ ≤ 1 := by intro κ; fin_cases κ; exacts [h₁, h₂, le_rfl]
  have hcard' : (0 : ℝ) < #(middle N μ) := Nat.cast_pos.2 hcard
  have hfl : ∀ x : ℝ, |(⌊x⌋ : ℝ) - x| < 1 := fun x ↦ abs_lt.2
    ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩
  have hUle : (⌊lam * N⌋₊ : ℝ) ≤ lam * N := Nat.floor_le (by linarith)
  refine ⟨weight N μ p, fun ω ↦ ⌊posX N c ω.1 ω.2⌋, fun ω ↦ ⌊posY N c ω.1 ω.2⌋, fun ω ↦ ?_, ?_,
    fun ω hω ↦ ?_, fun z z' hz ↦ ?_⟩
  · unfold weight
    split_ifs
    exacts [div_nonneg (hp _) hcard'.le, le_rfl]
  · rw [Fintype.sum_prod_type]
    simp only [weight, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    rw [← hp']
    exact sum_congr rfl fun κ _ ↦ by field_simp
  · obtain ⟨κ, t⟩ := ω
    have ht : t ∈ middle N μ := by
      by_contra ht
      exact hω (ite_eq_right ht)
    have hX := ((isRun_posX N c κ).bounds hγ (hwX κ) hμ ht).1
    have hY := ((isRun_posY N c κ).bounds hγ (hwY κ) hμ ht).2
    have hD := ((isRun_posD N c κ).bounds hγ (hwD κ) hμ ht).1
    have hsX : startX κ = 0 := by fin_cases κ <;> rfl
    have hsD : startD κ = 0 := by fin_cases κ <;> rfl
    have hsY : startY c κ + widthY c κ = 1 := by
      fin_cases κ
      exacts [add_sub_cancel c 1, zero_add 1, add_sub_cancel c 1]
    rw [hsX, hlam] at hX
    rw [hsD, hlam] at hD
    rw [hsY, hlam] at hY
    have hX₁ := Int.lt_floor_add_one (posX N c κ t)
    have hX₂ := Int.floor_le (posX N c κ t)
    have hY₁ := Int.lt_floor_add_one (posY N c κ t)
    have hY₂ := Int.floor_le (posY N c κ t)
    dsimp only at hD ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have hz' : |(z - z' : ℝ)| + ⌊lam * N⌋₊ + 1 ≤ γ * μ * N := by rw [hlam]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [filter_window]
      exact sum_window_le (W := fun ω ↦ ⌊posX N c ω.1 ω.2⌋) (isRun_posX N c) hγ hwX hwX' hμ hp
        (fun κ t ↦ hfl (posX N c κ t)) hN hcard hU hz'
    · rw [filter_window]
      exact sum_window_le (W := fun ω ↦ ⌊posY N c ω.1 ω.2⌋) (isRun_posY N c) hγ hwY hwY' hμ hp
        (fun κ t ↦ hfl (posY N c κ t)) hN hcard hU hz'
    · refine sum_window_le (W := fun ω ↦ ⌊posY N c ω.1 ω.2⌋ - ⌊posX N c ω.1 ω.2⌋)
        (isRun_posD N c) hγ hwD hwD' hμ hp (fun κ t ↦ ?_) hN hcard hU hz'
      have hX₁ := Int.lt_floor_add_one (posX N c κ t)
      have hX₂ := Int.floor_le (posX N c κ t)
      have hY₁ := Int.lt_floor_add_one (posY N c κ t)
      have hY₂ := Int.floor_le (posY N c κ t)
      push_cast
      exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- **Lemma 3** of Note 0014 (placing a piece), in a discrete form. For a piece with `a` and `b`
vertices in the two classes, `e` inner edges, and `s` and `s'` edges to hubs in the two classes,
there are a random pair `(X, Y)` of integers and bounds `gX`, `gY` and `gD` for the densities of
`X`, `Y` and `Y - X`, for which the expected numbers of labels and of lengths at any place are at
most `(1 + ε) (e + s + s')`. -/
theorem exists_placement {ε : ℝ} (hε : 0 < ε) : ∃ lam₀ > (0 : ℝ), ∀ lam, 0 < lam → lam ≤ lam₀ →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a b e s s' : ℕ, 1 ≤ e + s + s' → a + b ≤ e + s + s' →
      (s * s' ≤ e * e ∨ a + b ≤ s + s') →
      ∃ (π : Fin 3 × Fin N → ℝ) (X Y : Fin 3 × Fin N → ℤ) (gX gY gD : ℤ → ℝ),
        (∀ ω, 0 ≤ π ω) ∧ ∑ ω, π ω = 1 ∧
        (∀ ω, π ω ≠ 0 → 10 * lam * N ≤ X ω ∧ X ω + 10 * lam * N ≤ Y ω ∧
          Y ω ≤ (1 - 10 * lam) * N) ∧
        (∀ z, 0 ≤ gX z) ∧ (∀ z, 0 ≤ gY z) ∧ (∀ z, 0 ≤ gD z) ∧
        (∀ z, a * gX z + b * gY z ≤ (1 + ε) * (e + s + s')) ∧
        (∀ z, e * gD z + s * gY z + s' * gX (N - z) ≤ (1 + ε) * (e + s + s')) ∧
        (∀ z z' : ℤ, |(z - z' : ℝ)| ≤ 5 * lam * N →
          N * ∑ ω with X ω ≤ z ∧ z < X ω + ⌊lam * N⌋₊, π ω ≤ ⌊lam * N⌋₊ * gX z') ∧
        (∀ z z' : ℤ, |(z - z' : ℝ)| ≤ 5 * lam * N →
          N * ∑ ω with Y ω ≤ z ∧ z < Y ω + ⌊lam * N⌋₊, π ω ≤ ⌊lam * N⌋₊ * gY z') ∧
        (∀ z z' : ℤ, |(z - z' : ℝ)| ≤ 5 * lam * N →
          N * ∑ ω with z - ⌊lam * N⌋₊ < Y ω - X ω ∧ Y ω - X ω ≤ z, π ω ≤
            ⌊lam * N⌋₊ * gD z') := by
  obtain ⟨σ, hσ, hσ₁, hσε⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 24 ∧ 24 * σ ≤ ε :=
    ⟨min ε 1 / 24, by positivity, by linarith [min_le_right ε 1], by linarith [min_le_left ε 1]⟩
  have hσ₂ : σ ^ 2 ≤ σ / 24 := by nlinarith
  refine ⟨σ ^ 5 / 160, by positivity, fun lam hlam hlam' ↦ ⟨⌈(2 / σ + 2) / lam⌉₊,
    fun N hN a b e s s' hM hab h ↦ ?_⟩⟩
  -- the mixture of the three cevians for slightly larger numbers
  have ha₀ : (0 : ℝ) ≤ a := a.cast_nonneg
  have hb₀ : (0 : ℝ) ≤ b := b.cast_nonneg
  have he₀ : (0 : ℝ) ≤ e := e.cast_nonneg
  have hs₀ : (0 : ℝ) ≤ s := s.cast_nonneg
  have hs₀' : (0 : ℝ) ≤ s' := s'.cast_nonneg
  obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = e + s + s' := ⟨_, rfl⟩
  have hM₁ : 1 ≤ M := by rw [hMe]; exact_mod_cast hM
  have hM₀ : 0 < M := by linarith
  have hab' : (a + b : ℝ) ≤ M := by rw [hMe]; exact_mod_cast hab
  have hσM : 0 < σ * M := by positivity
  have hσM₂ : 0 < σ ^ 2 * M := by positivity
  have hσM₃ : σ ^ 2 * M ≤ σ / 24 * M := mul_le_mul_of_nonneg_right hσ₂ hM₀.le
  have hσM₄ : σ * M ≤ 1 / 24 * M := mul_le_mul_of_nonneg_right hσ₁ hM₀.le
  have h' : (s + σ ^ 2 * M) * (s' + σ ^ 2 * M) < (e + 2 * σ * M) ^ 2 ∨
      a + σ ^ 2 * M + (b + σ ^ 2 * M) ≤ s + σ ^ 2 * M + (s' + σ ^ 2 * M) := by
    refine h.imp (fun h ↦ ?_) fun h ↦ ?_
    · have h₁ : (s * s' : ℝ) ≤ e * e := by exact_mod_cast h
      have h₂ : σ ^ 2 * M * (s + s') ≤ σ ^ 2 * M * M :=
        mul_le_mul_of_nonneg_left (by linarith) hσM₂.le
      have h₃ : σ ^ 2 * M * (σ ^ 2 * M) ≤ σ ^ 2 * M * M :=
        mul_le_mul_of_nonneg_left (by linarith) hσM₂.le
      have h₄ : 0 ≤ e * (σ * M) := by positivity
      have h₅ : 0 < σ ^ 2 * M * M := by positivity
      linarith
    · have h₁ : (a + b : ℝ) ≤ s + s' := by exact_mod_cast h
      linarith
  obtain ⟨c, p, hc, hc', hp, hp', hlab, hlen⟩ := exists_cevians (R := 2 * M) hσM₂
    (le_add_of_nonneg_left ha₀) (le_add_of_nonneg_left hb₀)
    (by linarith : σ ^ 2 * M ≤ e + 2 * σ * M) (le_add_of_nonneg_left hs₀)
    (le_add_of_nonneg_left hs₀') (by linarith) (by linarith) h'
  have hγe : (σ ^ 2 * M) ^ 2 / (2 * M) ^ 2 = σ ^ 4 / 4 := by field_simp; norm_num
  rw [hγe] at hc hc'
  have hγ : 0 < σ ^ 4 / 4 := by positivity
  have hc₀ : 0 < c := hγ.trans_le hc
  have hc₀' : 0 < 1 - c := hγ.trans_le hc'
  -- the sizes of `N` and of the window
  obtain ⟨μ, hμe⟩ : ∃ μ, μ = 80 * lam / σ ^ 4 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ := by rw [hμe]; positivity
  have hμ₁ : μ ≤ σ / 2 := by
    rw [hμe, div_le_iff₀ (by positivity)]
    linarith [(by ring : σ / 2 * σ ^ 4 = σ ^ 5 / 2)]
  have hlam₁ : lam ≤ 1 := by
    have : σ ^ 5 ≤ 1 := pow_le_one₀ hσ.le (by linarith)
    linarith
  have hNlam : 2 / σ + 2 ≤ lam * N := by
    have := Nat.ceil_le.1 hN
    rwa [div_le_iff₀' hlam] at this
  have hN₁ : lam * N ≤ N := mul_le_of_le_one_left N.cast_nonneg hlam₁
  have h2σ : 0 < 2 / σ := by positivity
  have hN₀ : 0 < N := Nat.cast_pos.1 (by linarith : (0 : ℝ) < N)
  have hσN : 2 + 2 * σ ≤ σ * N := by
    have := mul_le_mul_of_nonneg_left (hNlam.trans hN₁) hσ.le
    rwa [mul_add, mul_div_cancel₀ _ hσ.ne', mul_comm σ 2] at this
  have hUσ : 1 ≤ σ * ⌊lam * N⌋₊ := by
    have h₁ : 2 / σ ≤ ⌊lam * N⌋₊ := by linarith [Nat.lt_floor_add_one (lam * N)]
    rw [div_le_iff₀' hσ] at h₁
    linarith
  have hmid : (1 + 2 * σ) * N ≤ (1 + 4 * σ) * #(middle N μ) := by
    have h₁ := card_middle_ge hN₀ hμ₀ (by linarith)
    have h₂ : (1 - σ) * N - 1 ≤ #(middle N μ) :=
      le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) N.cast_nonneg) _) h₁
    have h₃ : (1 + 4 * σ) * ((1 - σ) * N - 1) ≤ (1 + 4 * σ) * #(middle N μ) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    have h₄ : σ ^ 2 * N ≤ σ / 24 * N := mul_le_mul_of_nonneg_right hσ₂ N.cast_nonneg
    linarith
  have hcard : 0 < #(middle N μ) := by
    have h₁ : 0 < (1 + 4 * σ) * #(middle N μ) := lt_of_lt_of_le (by positivity) hmid
    exact Nat.cast_pos.1 (pos_of_mul_pos_right h₁ (by positivity))
  have hU : (N : ℝ) * (⌊lam * N⌋₊ + 2) ≤ (1 + 4 * σ) * ⌊lam * N⌋₊ * #(middle N μ) := by
    calc (N : ℝ) * (⌊lam * N⌋₊ + 2) ≤ N * ((1 + 2 * σ) * ⌊lam * N⌋₊) :=
          mul_le_mul_of_nonneg_left (by linarith) N.cast_nonneg
      _ = (1 + 2 * σ) * N * ⌊lam * N⌋₊ := by ring
      _ ≤ (1 + 4 * σ) * #(middle N μ) * ⌊lam * N⌋₊ :=
          mul_le_mul_of_nonneg_right hmid (Nat.cast_nonneg _)
      _ = _ := by ring
  obtain ⟨π, X, Y, hπ, hπ₁, hXY, hwin⟩ := exists_placement_of_cevians (lam := lam) hγ hc hc' hp hp'
    hμ₀.le hN₀ (by rw [hμe]; field_simp; norm_num) (by linarith) hcard hU
  -- the bounds for the densities
  have hη : 0 ≤ 1 + 4 * σ := by positivity
  have hX₀ : ∀ u, 0 ≤ density startX (widthX c) p u :=
    density_nonneg (by intro κ; fin_cases κ; exacts [one_pos, hc₀, hc₀]) hp
  have hY₀ : ∀ u, 0 ≤ density (startY c) (widthY c) p u :=
    density_nonneg (by intro κ; fin_cases κ; exacts [hc₀', one_pos, hc₀']) hp
  have hD₀ : ∀ u, 0 ≤ density startD (widthD c) p u :=
    density_nonneg (by intro κ; fin_cases κ; exacts [hc₀, hc₀', one_pos]) hp
  have hfin : ∀ x y : ℝ, x ≤ y → y ≤ e + 2 * σ * M + (s + σ ^ 2 * M) + (s' + σ ^ 2 * M) →
      (1 + 4 * σ) * x ≤ (1 + ε) * (e + s + s') := by
    intro x y hxy hy
    have h₁ : x ≤ (1 + 4 * σ) * M := by linarith
    have h₂ : (1 + 4 * σ) * x ≤ (1 + 4 * σ) * ((1 + 4 * σ) * M) := mul_le_mul_of_nonneg_left h₁ hη
    have h₃ : 24 * σ * M ≤ ε * M := mul_le_mul_of_nonneg_right hσε hM₀.le
    rw [← hMe]
    linarith
  refine ⟨π, X, Y, fun z ↦ (1 + 4 * σ) * density startX (widthX c) p (z / N),
    fun z ↦ (1 + 4 * σ) * density (startY c) (widthY c) p (z / N),
    fun z ↦ (1 + 4 * σ) * density startD (widthD c) p (z / N), hπ, hπ₁, hXY,
    fun z ↦ mul_nonneg hη (hX₀ _), fun z ↦ mul_nonneg hη (hY₀ _), fun z ↦ mul_nonneg hη (hD₀ _),
    fun z ↦ ?_, fun z ↦ ?_, fun z z' hz ↦ (hwin z z' hz).1, fun z z' hz ↦ (hwin z z' hz).2.1,
    fun z z' hz ↦ (hwin z z' hz).2.2⟩
  · refine le_trans (le_of_eq ?_) (hfin (a * density startX (widthX c) p (z / N) +
      b * density (startY c) (widthY c) p (z / N)) _ ?_ (hlab (z / N)))
    · ring
    · have h₁ := mul_nonneg hσM₂.le (hX₀ (z / N))
      have h₂ := mul_nonneg hσM₂.le (hY₀ (z / N))
      linarith
  · have hflip : (((N - z : ℤ) : ℝ) / N) = 1 - z / N := by
      have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN₀.ne'
      push_cast
      field_simp
    refine le_trans (le_of_eq ?_) (hfin (e * density startD (widthD c) p (z / N) +
      s * density (startY c) (widthY c) p (z / N) + s' * density startX (widthX c) p (1 - z / N))
      _ ?_ (hlen (z / N)))
    · dsimp only; rw [hflip]; ring
    · have h₁ := mul_nonneg hσM.le (hD₀ (z / N))
      have h₂ := mul_nonneg hσM₂.le (hY₀ (z / N))
      have h₃ := mul_nonneg hσM₂.le (hX₀ (1 - z / N))
      linarith

end LittleGrasshopper.Gracious
