/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.Rounding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pair tests

Lemma 7 of Note 0013: the labels on `R \ R'` give distinct sums to all tested pairs, regardless of
the labels on `R'`. We choose labels between the two allowed ones with `exists_signs`, and round
them with `exists_rounding`.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

section Core

variable {V E : Type} [DecidableEq V] [Fintype E] {F : E → Finset V}

/-- The difference between two vertex sums only involves the edges that contain exactly one of the
two vertices. -/
theorem abs_sum_inc_sub_le (y : E → ℝ) (u v : V) :
    |∑ f ∈ inc F u, y f - ∑ f ∈ inc F v, y f| ≤ ∑ f ∈ diff F u v, |y f| := by
  simp only [inc, diff, sum_filter, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ ↦ ?_)
  by_cases hu : u ∈ F f <;> by_cases hv : v ∈ F f <;> simp [hu, hv]

variable [DecidableEq E]

theorem sum_inc_inter (h : E → ℝ) (D : Finset E) (v : V) :
    ∑ f ∈ inc F v ∩ D, h f = ∑ f, if f ∈ D then if v ∈ F f then h f else 0 else 0 := by
  rw [← sum_filter, ← sum_filter]
  congr 1
  ext f
  simp [and_comm]

open scoped RealInnerProductSpace in
/-- The two steps of Lemma 7: fractional labels from `exists_signs`, and rounding. Here
`2 Λ² N (n + 2 r + 1)` is a lower bound for the number of edges of `R \ R'` that affect a pair,
where `n` is the number of undecided edges that affect it. -/
theorem pair_core [Finite V] (a b : E → ℝ) (c : V → ℝ) {δ Λ : ℝ} {r N : ℕ} (Ps : Finset (V × V))
    (R R' : Finset E) (ω₀ : E → Bool) (hr : ∀ e, #(F e) ≤ r) (hδ : 0 < δ) (hΛ : 1 ≤ Λ)
    (hlow : ∀ f, δ ≤ b f - a f) (hup : ∀ f, b f - a f ≤ Λ * δ)
    (few : ∀ f, #{p ∈ Ps | f ∈ diff F p.1 p.2} ≤ N) (hR : R' ⊆ R)
    (hpos : ∀ p ∈ Ps, 0 < #(diff F p.1 p.2 ∩ (R \ R')))
    (hnum : ∀ p ∈ Ps, 2 * Λ ^ 2 * N * (#(diff F p.1 p.2 ∩ R') + 2 * r + 1) ≤
      #(diff F p.1 p.2 ∩ (R \ R'))) :
    ∃ ω : E → Bool, (∀ f ∉ R, ω f = ω₀ f) ∧ ∀ ω' : E → Bool, (∀ f ∉ R', ω' f = ω f) →
      ∀ p ∈ Ps, vsum F a b c ω' p.1 ≠ vsum F a b c ω' p.2 := by
  classical
  have := Fintype.ofFinite V
  set D := R \ R' with hDdef
  let g : E → ℝ := fun f ↦ b f - a f
  have hg : ∀ f, 0 < g f := fun f ↦ hδ.trans_le (hlow f)
  have hΛδ : 0 < Λ * δ := by positivity
  -- The labels with `z = 0`: midpoints on `D`, the smaller label on `R'`.
  let x₀ : E → ℝ := fun f ↦ if f ∈ D then a f + g f / 2 else if f ∈ R' then a f else lab a b ω₀ f
  let s₀ : V → ℝ := fun v ↦ c v + ∑ f ∈ inc F v, x₀ f
  let u : Ps → EuclideanSpace ℝ E := fun p ↦ WithLp.toLp 2 fun f ↦ if f ∈ D then
    (if p.val.1 ∈ F f then g f / 2 else 0) - (if p.val.2 ∈ F f then g f / 2 else 0) else 0
  let d : Ps → ℝ := fun p ↦ #(diff F p.val.1 p.val.2 ∩ D)
  let k : Ps → ℝ := fun p ↦ #(diff F p.val.1 p.val.2 ∩ R')
  have hd : ∀ p, 0 < d p := fun p ↦ Nat.cast_pos.mpr (hpos p.val p.property)
  have hk : ∀ p, 0 ≤ k p := fun p ↦ Nat.cast_nonneg _
  have husq : ∀ p f, (u p f) ^ 2 = if f ∈ diff F p.val.1 p.val.2 ∩ D then (g f / 2) ^ 2 else 0 := by
    intro p f
    simp only [u, mem_inter, mem_diff]
    by_cases h₁ : p.val.1 ∈ F f <;> by_cases h₂ : p.val.2 ∈ F f <;> by_cases h₃ : f ∈ D <;>
      simp [h₁, h₂, h₃]
  have hu : ∀ p f, |u p f| ≤ if f ∈ diff F p.val.1 p.val.2 then Λ * δ / 2 else 0 := by
    intro p f
    refine abs_le_of_sq_le_sq ?_ (by split_ifs <;> positivity)
    rw [husq]
    by_cases h₁ : f ∈ diff F p.val.1 p.val.2 <;> by_cases h₂ : f ∈ D <;>
      simp only [mem_inter, h₁, h₂, and_self, and_false, false_and, ite_true, ite_false]
    · exact pow_le_pow_left₀ (by linarith [hg f]) (by linarith [hup f]) 2
    · positivity
    · norm_num
    · norm_num
  have hnorm : ∀ p, δ ^ 2 / 4 * d p ≤ ‖u p‖ ^ 2 := by
    intro p
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, husq]
    rw [sum_ite_mem, univ_inter]
    calc δ ^ 2 / 4 * d p = ∑ _f ∈ diff F p.val.1 p.val.2 ∩ D, (δ / 2) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun f _ ↦
          pow_le_pow_left₀ (by positivity) (by linarith [hlow f]) 2
  have hu0 : ∀ p, u p ≠ 0 := by
    intro p h
    have h₁ := hnorm p
    rw [h, norm_zero] at h₁
    have := hd p
    have : 0 < δ ^ 2 / 4 * d p := by positivity
    linarith
  let w : Ps → ℝ := fun p ↦ Λ * δ * (k p + 2 * r + 1)
  have hw : ∀ p, 0 < w p := fun p ↦ by have := hk p; positivity
  obtain ⟨ε, hε, hsep⟩ := exists_signs u hu0 (fun p ↦ s₀ p.val.2 - s₀ p.val.1) w hw
  set z : EuclideanSpace ℝ E := ∑ p, (ε p * (w p / ‖u p‖ ^ 2)) • u p
  -- The fractional labels are between the two allowed ones.
  have hz : ∀ f, |z f| ≤ 1 := by
    intro f
    have hterm : ∀ p : Ps, |ε p * (w p / ‖u p‖ ^ 2) * u p f| ≤
        if f ∈ diff F p.val.1 p.val.2 then 1 / (N : ℝ) else 0 := by
      intro p
      have hε' : |ε p| = 1 := by rcases hε p with h | h <;> simp [h]
      have hn0 : 0 < ‖u p‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hu0 p)) 2
      rw [abs_mul, abs_mul, hε', one_mul, abs_of_pos (div_pos (hw p) hn0)]
      refine (mul_le_mul_of_nonneg_left (hu p f) (div_pos (hw p) hn0).le).trans ?_
      split_ifs with hf
      · have hN : 0 < N := (card_pos.mpr ⟨p.val, mem_filter.mpr ⟨p.property, hf⟩⟩).trans_le (few f)
        have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hn0 hN', one_mul]
        refine le_trans ?_ (hnorm p)
        have := hnum p.val p.property
        calc w p * (Λ * δ / 2) * N
            = δ ^ 2 / 4 * (2 * Λ ^ 2 * N * (k p + 2 * r + 1)) := by simp only [w]; ring
          _ ≤ δ ^ 2 / 4 * d p := mul_le_mul_of_nonneg_left this (by positivity)
      · simp
    have hzf : z f = ∑ p, ε p * (w p / ‖u p‖ ^ 2) * u p f := by
      simp [z, WithLp.ofLp_sum, Finset.sum_apply]
    rw [hzf]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ ↦ hterm p).trans ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    refine Nat.cast_le.mpr (le_trans (le_of_eq ?_) (few f))
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext p
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ ⟨q.property, hq⟩, fun ⟨hp, hf⟩ ↦ ⟨⟨p, hp⟩, hf, rfl⟩⟩
  -- Rounding.
  let z' : E → ℝ := fun f ↦ if f ∈ D then (1 + z f) / 2 else 0
  have hz' : ∀ f, 0 ≤ z' f ∧ z' f ≤ 1 := by
    intro f
    simp only [z']
    split_ifs
    · have := abs_le.mp (hz f)
      constructor <;> linarith
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨y, hy, -, hround⟩ := exists_rounding (fun v : V ↦ inc F v ∩ D) (fun f ↦ g f / (Λ * δ))
    (fun f ↦ by
      rw [abs_of_pos (div_pos (hg f) hΛδ)]
      exact div_le_one_of_le₀ (hup f) hΛδ.le) r
    (fun f ↦ (card_le_card fun v hv ↦ by
      simp only [mem_filter, mem_inter, mem_inc] at hv; exact hv.2.1).trans (hr f)) z' hz'
  let ω : E → Bool := fun f ↦ if f ∈ D then decide (y f = 1) else if f ∈ R' then false else ω₀ f
  refine ⟨ω, fun f hf ↦ ?_, fun ω' hω' p hp heq ↦ ?_⟩
  · have h₁ : f ∉ D := fun h ↦ hf (mem_sdiff.mp h).1
    have h₂ : f ∉ R' := fun h ↦ hf (hR h)
    simp [ω, h₁, h₂]
  -- The sums under `ω` are close to the fractional ones.
  have hlab : ∀ f, lab a b ω f = x₀ f + if f ∈ D then g f * (y f - 1 / 2) else 0 := by
    intro f
    by_cases h₁ : f ∈ D
    · rcases hy f with h | h <;> simp only [lab, ω, x₀, g, h₁, h, ite_true] <;> norm_num <;> ring
    · by_cases h₂ : f ∈ R' <;> simp [lab, ω, x₀, h₁, h₂]
  have hin : ⟪u ⟨p, hp⟩, z⟫ = ∑ f ∈ inc F p.1 ∩ D, g f / 2 * z f -
      ∑ f ∈ inc F p.2 ∩ D, g f / 2 * z f := by
    rw [PiLp.inner_apply, sum_inc_inter, sum_inc_inter, ← sum_sub_distrib]
    refine sum_congr rfl fun f _ ↦ ?_
    simp only [u, RCLike.inner_apply, conj_trivial]
    by_cases h₁ : f ∈ D <;> by_cases h₂ : p.1 ∈ F f <;> by_cases h₃ : p.2 ∈ F f <;>
      simp [h₁, h₂, h₃, mul_comm]
  have hv : ∀ v, vsum F a b c ω v = s₀ v + ∑ f ∈ inc F v ∩ D, g f / 2 * z f +
      ∑ f ∈ inc F v ∩ D, g f * (y f - z' f) := by
    intro v
    simp only [vsum, hlab, s₀, sum_add_distrib, sum_ite_mem]
    rw [add_assoc, add_assoc, ← sum_add_distrib]
    congr 2
    refine sum_congr rfl fun f hf ↦ ?_
    simp only [z', (mem_inter.mp hf).2, ite_true]
    ring
  have hr' : ∀ v, |∑ f ∈ inc F v ∩ D, g f * (y f - z' f)| ≤ Λ * δ * r := by
    intro v
    have h := hround v
    have h₁ : ∑ f ∈ inc F v ∩ D, g f * (y f - z' f) =
        Λ * δ * ∑ f ∈ inc F v ∩ D, g f / (Λ * δ) * (y f - z' f) := by
      rw [mul_sum]
      refine sum_congr rfl fun f _ ↦ ?_
      field_simp
    rw [h₁, abs_mul, abs_of_pos hΛδ]
    exact mul_le_mul_of_nonneg_left h hΛδ.le
  -- The labels of `R'` change the difference by at most `Λ δ` per undecided edge.
  have hund : |(vsum F a b c ω' p.1 - vsum F a b c ω' p.2) -
      (vsum F a b c ω p.1 - vsum F a b c ω p.2)| ≤ Λ * δ * k ⟨p, hp⟩ := by
    have h₁ := abs_sum_inc_sub_le (F := F) (fun f ↦ lab a b ω' f - lab a b ω f) p.1 p.2
    simp only [sum_sub_distrib] at h₁
    have h₂ : ∑ f ∈ diff F p.1 p.2, |lab a b ω' f - lab a b ω f| ≤
        ∑ f ∈ diff F p.1 p.2, if f ∈ R' then Λ * δ else 0 := by
      refine sum_le_sum fun f _ ↦ ?_
      split_ifs with hf
      · have h₃ := hup f
        have h₄ := hg f
        simp only [g] at h₄
        rw [abs_le]
        cases h : ω' f <;> cases h' : ω f <;> simp only [lab, h, h'] <;> constructor <;>
          simp <;> linarith
      · simp [lab, hω' f hf]
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm] at h₂
    refine le_trans (le_of_eq ?_) (h₁.trans h₂)
    congr 1
    simp only [vsum]
    ring
  have h₁ := hsep ⟨p, hp⟩
  rw [hin] at h₁
  rw [heq, sub_self, zero_sub, abs_neg, hv, hv] at hund
  have h₂ := hr' p.1
  have h₃ := hr' p.2
  simp only [w] at h₁
  generalize ∑ f ∈ inc F p.1 ∩ D, g f / 2 * z f = A₁ at *
  generalize ∑ f ∈ inc F p.2 ∩ D, g f / 2 * z f = A₂ at *
  generalize ∑ f ∈ inc F p.1 ∩ D, g f * (y f - z' f) = B₁ at *
  generalize ∑ f ∈ inc F p.2 ∩ D, g f * (y f - z' f) = B₂ at *
  rw [abs_le] at h₂ h₃ hund
  rcases le_abs.mp h₁ with h | h <;> nlinarith

end Core

/-- The decided and the undecided edges of `R` in a set `X`. -/
theorem card_inter_sdiff_add {E : Type} [DecidableEq E] {R R' : Finset E} (h : R' ⊆ R)
    (X : Finset E) : #(X ∩ (R \ R')) + #(X ∩ R') = #(X ∩ R) := by
  rw [← card_union_of_disjoint, ← inter_union_distrib_left, sdiff_union_of_subset h]
  exact (disjoint_sdiff_self_left.mono inter_subset_right inter_subset_right)

theorem pow_split (n : ℕ) {i j k : ℕ} (h : i = j + k) : n ^ i = n ^ j * n ^ k := by
  rw [h, pow_add]

/-- The numeric condition of `pair_core`. Here `P` and `P Q` are the inverse densities of the two
sets of undecided edges, `x` is the number of edges that affect the pair, `ρ` and `k` are the
numbers of those in the two sets, and `A` is the error. -/
theorem pair_numeric {P Q A G T r x ρ k : ℝ} (hP : 0 < P) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hr : 0 ≤ r) (hG : 0 < G) (h₁ : x ≤ 4 * P * ρ + P * (8 * A))
    (h₂ : P * Q * k ≤ 4 * x + P * Q * (8 * A))
    (hx : P * G ≤ x) (hTQ : 64 * (T + 1) ≤ Q)
    (hTG : 16 * ((T + 1) * (8 * A) + T * r + 2 * A) ≤ G) :
    T * (k + r) ≤ ρ - k ∧ 0 < ρ - k := by
  obtain ⟨Y, rfl⟩ : ∃ Y, x = P * Y := ⟨x / P, by field_simp⟩
  have hGY : G ≤ Y := le_of_mul_le_mul_left hx hP
  have hY : 0 < Y := hG.trans_le hGY
  have e₁ : Y ≤ 4 * ρ + 8 * A := le_of_mul_le_mul_left (by linarith) hP
  have e₂ : Q * k ≤ 4 * Y + Q * (8 * A) := le_of_mul_le_mul_left (by linarith) hP
  have e₃ : (T + 1) * k ≤ Y / 16 + (T + 1) * (8 * A) := by
    have e₄ : (T + 1) * (k - 8 * A) ≤ Y / 16 := by
      by_cases hk : k - 8 * A ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hk).trans (by linarith)
      · nlinarith [mul_le_mul_of_nonneg_right hTQ (not_le.mp hk).le]
    linarith
  constructor
  · nlinarith
  · have hTr := mul_nonneg hT hr
    have hTA := mul_nonneg hT hA
    by_cases hk : k ≤ 0
    · linarith
    · linarith [mul_nonneg hT (not_le.mp hk).le]

/-- **Lemma 7.** -/
theorem pair_stage (Λ : ℝ) : ∃ m₀, ∀ m ≥ m₀, ∀ {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    [DecidableEq E] {F : E → Finset V} (a b : E → ℝ) (c : V → ℝ) (δ : ℝ) (Ps : Finset (V × V))
    (R R' : Finset E) (ω₀ : E → Bool),
    (∀ e, #(F e) ≤ (2 ^ m) ^ 21) →
    0 < δ → (∀ f, δ ≤ b f - a f) → (∀ f, b f - a f ≤ Λ * δ) →
    (∀ p ∈ Ps, (2 ^ m) ^ 1500 ≤ #(diff F p.1 p.2)) →
    (∀ f, #{p ∈ Ps | f ∈ diff F p.1 p.2} ≤ (2 ^ m) ^ 43) →
    R' ⊆ R →
    (∀ p ∈ Ps, Spread R (diff F p.1 p.2) ((2 ^ m) ^ 1400) (8 * (2 ^ m) ^ 43)) →
    (∀ p ∈ Ps, Spread R' (diff F p.1 p.2) ((2 ^ m) ^ 1800) (8 * (2 ^ m) ^ 43)) →
    ∃ ω : E → Bool, (∀ f ∉ R, ω f = ω₀ f) ∧ ∀ ω' : E → Bool, (∀ f ∉ R', ω' f = ω f) →
      ∀ p ∈ Ps, vsum F a b c ω' p.1 ≠ vsum F a b c ω' p.2 := by
  obtain ⟨L, hL⟩ := exists_nat_ge (2 * (max Λ 1) ^ 2)
  obtain ⟨m₀, hm₀⟩ := exists_linear_le 0 (L + 336)
  refine ⟨m₀, fun m hm V E _ _ _ _ F a b c δ Ps R R' ω₀ hr hδ hlow hup big few hR hS hS' ↦ ?_⟩
  have hn : L + 336 ≤ 2 ^ m := (Nat.le_add_left _ _).trans (hm₀ m hm)
  generalize 2 ^ m = n at *
  have hnR : (L : ℝ) + 336 ≤ n := by exact_mod_cast hn
  have hnpos : 0 < n := (by norm_num : 0 < 336).trans_le ((Nat.le_add_left 336 L).trans hn)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have npos : ∀ i, 0 < n ^ i := fun i ↦ Nat.pow_pos hnpos
  have ppos : ∀ i, (0 : ℝ) < (n : ℝ) ^ i := fun i ↦ pow_pos hn0 i
  have key : ∀ p ∈ Ps, 2 * (max Λ 1) ^ 2 * ((n ^ 43 : ℕ) : ℝ) *
      (#(diff F p.1 p.2 ∩ R') + 2 * ((n ^ 21 : ℕ) : ℝ) + 1) ≤ #(diff F p.1 p.2 ∩ (R \ R')) ∧
      0 < (#(diff F p.1 p.2 ∩ (R \ R')) : ℝ) := by
    intro p hp
    have hcard : (#(diff F p.1 p.2 ∩ (R \ R')) : ℝ) =
        #(diff F p.1 p.2 ∩ R) - #(diff F p.1 p.2 ∩ R') := by
      rw [← card_inter_sdiff_add hR]; push_cast; ring
    have h₁ := big p hp
    have h₂ := (hS p hp).2
    have h₃ := (hS' p hp).1
    rw [pow_split n (show 1500 = 1400 + 100 from rfl)] at h₁
    rw [pow_split n (show 1800 = 1400 + 400 from rfl)] at h₃
    obtain ⟨P, hP⟩ : ∃ P, P = n ^ 1400 := ⟨_, rfl⟩
    rw [← hP] at h₁ h₂ h₃
    replace hP : 0 < P := by rw [hP]; exact npos _
    have h₁' : (P : ℝ) * (n : ℝ) ^ 100 ≤ #(diff F p.1 p.2) := by exact_mod_cast h₁
    have h₂' : (#(diff F p.1 p.2) : ℝ) ≤ 4 * P * #(diff F p.1 p.2 ∩ R) +
        P * (8 * (n : ℝ) ^ 43) := by exact_mod_cast h₂
    have h₃' : P * (n : ℝ) ^ 400 * #(diff F p.1 p.2 ∩ R') ≤
        4 * #(diff F p.1 p.2) + P * (n : ℝ) ^ 400 * (8 * (n : ℝ) ^ 43) := by
      exact_mod_cast h₃
    have p1 : ∀ i, (1 : ℝ) ≤ (n : ℝ) ^ i := fun i ↦ one_le_pow₀ hn1
    have mono : ∀ {i j}, i ≤ j → (n : ℝ) ^ i ≤ (n : ℝ) ^ j := fun h ↦ pow_le_pow_right₀ hn1 h
    have hT : (L : ℝ) * (n : ℝ) ^ 43 + 1 ≤ (n : ℝ) ^ 44 := by
      rw [pow_succ' _ 43]; nlinarith only [p1 43, hnR]
    have hnum := pair_numeric (T := L * (n : ℝ) ^ 43) (r := 2 * (n : ℝ) ^ 21 + 1)
      (G := (n : ℝ) ^ 100) (Nat.cast_pos.mpr hP) (ppos 43).le
      (by positivity) (by positivity) (by positivity) h₂' h₃' h₁' ?_ ?_
    · rw [hcard]
      refine ⟨le_trans ?_ hnum.1, hnum.2⟩
      push_cast
      rw [add_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (ppos _).le)
        (by positivity)
    · calc 64 * (L * (n : ℝ) ^ 43 + 1) ≤ n * (n : ℝ) ^ 44 :=
            mul_le_mul (by linarith) hT (by positivity) hn0.le
        _ = (n : ℝ) ^ 45 := (pow_succ' _ _).symm
        _ ≤ _ := mono (by norm_num)
    · have t₁ : (L * (n : ℝ) ^ 43 + 1) * (8 * (n : ℝ) ^ 43) ≤ 8 * (n : ℝ) ^ 87 := by
        calc _ ≤ (n : ℝ) ^ 44 * (8 * (n : ℝ) ^ 43) := mul_le_mul_of_nonneg_right hT (by positivity)
          _ = _ := by ring
      have t₂ : L * (n : ℝ) ^ 43 * (2 * (n : ℝ) ^ 21 + 1) ≤ 3 * (n : ℝ) ^ 87 := by
        calc _ ≤ (n : ℝ) ^ 44 * (3 * (n : ℝ) ^ 21) :=
              mul_le_mul (by linarith) (by linarith [p1 21]) (by positivity) (by positivity)
          _ = 3 * (n : ℝ) ^ 65 := by ring
          _ ≤ _ := by linarith [mono (by norm_num : 65 ≤ 87)]
      have t₃ : (n : ℝ) ^ 43 ≤ (n : ℝ) ^ 87 := mono (by norm_num)
      calc _ ≤ 336 * (n : ℝ) ^ 87 := by linarith [p1 87]
        _ ≤ n * (n : ℝ) ^ 87 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (n : ℝ) ^ 88 := (pow_succ' _ _).symm
        _ ≤ _ := mono (by norm_num)
  exact pair_core a b c Ps R R' ω₀ hr hδ (le_max_right Λ 1) hlow
    (fun f ↦ (hup f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)) few hR
    (fun p hp ↦ by exact_mod_cast (key p hp).2) fun p hp ↦ (key p hp).1

end LittleGrasshopper.TwinFreeWeighting
