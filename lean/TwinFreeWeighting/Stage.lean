/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.Anti
import TwinFreeWeighting.Columns

/-!
# Separated sets

Lemma 8 of Note 0013: the labels on `R \ R'` pass all separated tests whose degrees are between
`τ ^ 20` and `τ ^ 40`, regardless of the labels on `R'`. The densities of `R` and `R'` are
`τ ^ (-18)` and `τ ^ (-36)`.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

section Core

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {F : E → Finset V}

/-- Lemma 8 with the numeric conditions as hypotheses: every test `U e` has blocks `B e m` of at
least `k e` edges with random labels, the undecided edges change its differences by at most
`J e δ`, and the failure probabilities `(κ (1 + J e) / √(k e)) ^ M` are small compared to the
dependencies. -/
theorem stage_core (M : ℕ) : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {V E : Type} [DecidableEq V] [Fintype E]
    [DecidableEq E] {F : E → Finset V} (a b : E → ℝ) (c : V → ℝ) (δ q : ℝ) (S : Finset E)
    (U : E → Finset V) (R R' : Finset E) (ω₀ : E → Bool) (J : E → ℝ) (k : E → ℕ) (K N : ℕ),
    0 < δ → (∀ f, δ ≤ b f - a f) → R' ⊆ R →
    (∀ e ∈ S, ∃ T : BlockTest F (U e) M 0, ∀ m, k e ≤ #(T.B m ∩ (R \ R')) ∧
      M * #(T.B m) ≤ K) →
    (∀ e ∈ S, 1 ≤ k e) → (∀ e ∈ S, 0 ≤ J e) →
    (∀ e ∈ S, ∀ u ∈ U e, ∀ v ∈ U e, ∑ f ∈ R' ∩ diff F u v, (b f - a f) ≤ J e * δ) →
    (∀ f, #{e ∈ S | f ∈ sep F (U e)} ≤ N) → 0 ≤ q → q < 1 → K * (N * q) ≤ 1 / 2 →
    (∀ e ∈ S, (κ * (1 + J e) / √(k e)) ^ M ≤ q / 2) →
    ∃ ω : E → Bool, (∀ f ∉ R, ω f = ω₀ f) ∧ ∀ ω' : E → Bool, (∀ f ∉ R', ω' f = ω f) →
      ∀ e ∈ S, ¬ Mono F a b c (U e) ω' := by
  obtain ⟨κ, hκ, anti⟩ := block_anti M
  refine ⟨κ, hκ, ?_⟩
  intro V E _ _ _ F a b c δ q S U R R' ω₀ J k K N hδ hlow hR hT hk hJ hund hN hq0 hq1 hKN hsmall
  classical
  set D := R \ R' with hD
  have hDR : Disjoint D R' := disjoint_sdiff_self_left
  choose T hT using hT
  let P : E → Finset E := fun e ↦ if he : e ∈ S then univ.biUnion fun m ↦ (T e he).B m ∩ D else ∅
  have hgood : (good (fun e ↦ bad F a b c D R' ω₀ (U e)) S).Nonempty := by
    refine exists_good_weighted S _ (fun e ↦ sep F (U e) ∩ D) P (fun _ ↦ q) K (N * q) ?_ ?_ ?_ ?_
      (by positivity) hKN (fun _ _ ↦ hq0) fun _ _ ↦ hq1
    · exact fun e _ ω ω' h ↦ bad_congr h
    · intro e he ω
      have h := anti (T e he) a b c D R' ω₀ δ (J e) (k e) (fun m ↦ (T e he).B m ∩ D)
        (fun f ↦ if f ∈ P e then univ else {ω f}) hδ hlow (hJ e he) hDR (hund e he)
        (fun m ↦ subset_rfl) (hk e he) (fun f ↦ by split_ifs <;> simp) (fun m ↦ ?_)
      · rw [filter_mem_eq_inter, inter_comm] at h
        refine h.trans ?_
        have hc : #(Fintype.piFinset fun f ↦ if f ∈ P e then univ else {ω f}) = 2 ^ #(P e) :=
          card_fiber (P e) ω
        rw [hc]
        push_cast
        exact mul_le_mul_of_nonneg_right (hsmall e he) (by positivity)
      · rw [filter_true_of_mem]
        · exact (hT e he m).1
        · intro f hf
          have : f ∈ P e := by
            simp only [P, he, dite_true]
            exact mem_biUnion.mpr ⟨m, mem_univ _, hf⟩
          simp [this]
    · intro e he
      simp only [P, he, dite_true]
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp
      refine card_biUnion_le.trans ?_
      have : ∀ m, #((T e he).B m ∩ D) ≤ K / M := fun m ↦
        (card_le_card inter_subset_left).trans
          ((Nat.le_div_iff_mul_le hM).mpr (by rw [mul_comm]; exact (hT e he m).2))
      calc ∑ m, #((T e he).B m ∩ D) ≤ ∑ _m : Fin M, K / M := sum_le_sum fun m _ ↦ this m
        _ = M * (K / M) := by simp
        _ ≤ K := Nat.mul_div_le K M
    · intro f
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ hq0
      refine Nat.cast_le.mpr ((card_le_card fun e he ↦ ?_).trans (hN f))
      simp only [mem_filter, mem_inter] at he ⊢
      exact ⟨he.1, he.2.1⟩
  obtain ⟨ω, hω⟩ := hgood
  simp only [good, mem_filter, mem_univ, true_and] at hω
  refine ⟨fun f ↦ if f ∈ D then ω f else ω₀ f, fun f hf ↦ ?_, fun ω' hω' e he ↦ ?_⟩
  · have : f ∉ D := fun h ↦ hf (mem_sdiff.mp h).1
    simp [this]
  · refine not_mono_of_notMem_bad (hω e he) (fun f hf ↦ ?_) fun f hf hf' ↦ ?_
    · rw [hω' f (mem_sdiff.mp hf).2]; simp [hf]
    · rw [hω' f hf']; simp [hf]

/-- The edges of `v` in `R` are private and decided, or undecided, or shared with another vertex
of `U`. -/
theorem card_inc_inter_le {U : Finset V} {v : V} (R R' : Finset E) :
    #(inc F v ∩ R) ≤ #(priv F U v ∩ (R \ R')) + #(inc F v ∩ R') +
      ∑ u ∈ U.erase v, #(inc F u ∩ inc F v ∩ R) := by
  have hsub : inc F v ∩ R ⊆ (priv F U v ∩ (R \ R') ∪ inc F v ∩ R') ∪
      (U.erase v).biUnion fun u ↦ inc F u ∩ inc F v ∩ R := by
    intro f hf
    obtain ⟨hv, hfR⟩ := mem_inter.mp hf
    by_cases h₁ : f ∈ R'
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv, h₁⟩))
    by_cases h₂ : ∀ u ∈ U, u ≠ v → u ∉ F f
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr
        ⟨mem_filter.mpr ⟨hv, h₂⟩, mem_sdiff.mpr ⟨hfR, h₁⟩⟩))
    · push Not at h₂
      obtain ⟨u, hu, huv, huf⟩ := h₂
      exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨huv, hu⟩,
        mem_inter.mpr ⟨mem_inter.mpr ⟨mem_inc.mpr huf, hv⟩, hfR⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  exact add_le_add (card_union_le _ _) card_biUnion_le

theorem card_inter_diff_le (R : Finset E) (u v : V) :
    #(R ∩ diff F u v) ≤ #(inc F u ∩ R) + #(inc F v ∩ R) := by
  refine (card_le_card fun f hf ↦ ?_).trans (card_union_le _ _)
  simp only [mem_inter, mem_diff, mem_union, mem_inc] at hf ⊢
  tauto

/-- Every edge is in the support of few tests from edges with small degrees. -/
theorem card_sep_filter_le {S : Finset E} {U : E → Finset V} {r d : ℕ} (hr : ∀ e, #(F e) ≤ r)
    (hU : ∀ e ∈ S, U e ⊆ F e) (hd : ∀ e ∈ S, ∀ v ∈ U e, #(inc F v) ≤ d) (f : E) :
    #{e ∈ S | f ∈ sep F (U e)} ≤ r * d := by
  have hsub : S.filter (fun e ↦ f ∈ sep F (U e)) ⊆
      (F f).biUnion fun v ↦ S.filter fun e ↦ v ∈ U e := by
    intro e he
    obtain ⟨he, hs⟩ := mem_filter.mp he
    obtain ⟨u, hu, -, -, huf, -⟩ := mem_sep.mp hs
    exact mem_biUnion.mpr ⟨u, huf, mem_filter.mpr ⟨he, hu⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ v ∈ F f, #(S.filter fun e ↦ v ∈ U e) ≤ ∑ _v ∈ F f, d := by
        refine sum_le_sum fun v _ ↦ ?_
        rcases (S.filter fun e ↦ v ∈ U e).eq_empty_or_nonempty with h | ⟨e, he⟩
        · simp [h]
        · obtain ⟨he, hv⟩ := mem_filter.mp he
          refine (card_le_card fun e' he' ↦ ?_).trans (hd e he v hv)
          obtain ⟨he', hv'⟩ := mem_filter.mp he'
          exact mem_inc.mpr (hU e' he' hv')
    _ = #(F f) * d := by rw [sum_const, smul_eq_mul]
    _ ≤ r * d := Nat.mul_le_mul_right d (hr f)

end Core

/-- The numbers of private, undecided and shared edges are `x`, `y` and `z`. -/
theorem priv_numeric {P A C M t x y z : ℝ} (hP : 0 < P) (ht : 0 ≤ t)
    (h₁ : t ≤ 4 * P * (x + y + z) + P * A) (h₂ : P * P * y ≤ 4 * (C * t) + P * P * A)
    (h₃ : 25 * (P * z) ≤ t + 25 * (M * (P * A))) (hC : 400 * C ≤ P)
    (hA : 5 * (P * A * (5 + 4 * M)) ≤ 2 * t) : t ≤ 10 * P * x := by
  have h₄ : 100 * (P * y - P * A) ≤ t := by
    refine le_of_mul_le_mul_left ?_ hP
    nlinarith [mul_le_mul_of_nonneg_right hC ht]
  nlinarith

/-- The failure probability of a separated test. Here `P = τ ^ 18`. -/
theorem anti_numeric {κ Λ C A τ t J : ℝ} {k M : ℕ} (hκ : 1 ≤ κ) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hA : 1 ≤ A) (hτ : 1 ≤ τ) (ht : τ ^ 20 ≤ t) (ht' : t ≤ τ ^ 40) (hM : 250 ≤ M)
    (hk : t ≤ 10 * τ ^ 18 * k) (hJ0 : 0 ≤ J) (hJ : J ≤ Λ * (8 * C * t / τ ^ 36 + 2 * A))
    (hB : 40 * (κ * (1 + 8 * C * Λ + 2 * Λ)) ^ 2 * A ^ 2 ≤ τ) :
    (κ * (1 + J) / √k) ^ M ≤ 1 / τ ^ 125 := by
  have hτ0 : 0 < τ := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hk0 : (0 : ℝ) < k := by
    by_contra! h
    have : 10 * τ ^ 18 * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  set G := κ * (1 + 8 * C * Λ + 2 * Λ) with hG
  have hG0 : 0 ≤ G := by positivity
  set s := t / τ ^ 36 with hs
  have hs0 : 0 ≤ s := by positivity
  have hJ' : κ * (1 + J) ≤ G * (s + A) := by
    rw [hG, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : 8 * C * t / τ ^ 36 = 8 * C * s := by rw [hs]; ring
    rw [this] at hJ
    nlinarith [mul_nonneg hC hΛ, mul_nonneg hΛ hs0,
      mul_nonneg (mul_nonneg hC hΛ) (by linarith : 0 ≤ A)]
  have hB' : 40 * G ^ 2 ≤ τ := by
    refine le_trans ?_ hB
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)
  have hsq : (κ * (1 + J) / √k) ^ 2 ≤ 1 / τ := by
    rw [div_pow, Real.sq_sqrt hk0.le, div_le_div_iff₀ hk0 hτ0, one_mul]
    have e₁ : (κ * (1 + J)) ^ 2 ≤ G ^ 2 * (2 * s ^ 2 + 2 * A ^ 2) := by
      refine (pow_le_pow_left₀ (by positivity) hJ' 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (s - A)]) (by positivity)
    have hP : (0 : ℝ) < 10 * τ ^ 18 := by positivity
    refine le_of_mul_le_mul_left (le_trans ?_ hk) hP
    -- Both squares contribute at most `t / 2`.
    have e₂ : 40 * G ^ 2 * (τ ^ 19 * s ^ 2) ≤ t := by
      have : τ ^ 19 * s ^ 2 = t * (t / τ ^ 53) := by rw [hs]; field_simp
      rw [this]
      have h₁ : t / τ ^ 53 ≤ 1 / τ := by
        rw [div_le_div_iff₀ (by positivity) hτ0]
        calc t * τ ≤ τ ^ 40 * τ := mul_le_mul_of_nonneg_right ht' hτ0.le
          _ = τ ^ 41 := (pow_succ _ _).symm
          _ ≤ 1 * τ ^ 53 := by rw [one_mul]; exact pow_le_pow_right₀ hτ (by norm_num)
      calc 40 * G ^ 2 * (t * (t / τ ^ 53)) ≤ τ * (t * (1 / τ)) :=
            mul_le_mul hB' (mul_le_mul_of_nonneg_left h₁ ht0.le) (by positivity) hτ0.le
        _ = t := by field_simp
    have e₃ : 40 * G ^ 2 * (τ ^ 19 * A ^ 2) ≤ t := by
      calc 40 * G ^ 2 * (τ ^ 19 * A ^ 2) = τ ^ 19 * (40 * G ^ 2 * A ^ 2) := by ring
        _ ≤ τ ^ 19 * τ := mul_le_mul_of_nonneg_left hB (by positivity)
        _ = τ ^ 20 := (pow_succ _ _).symm
        _ ≤ t := ht
    calc 10 * τ ^ 18 * ((κ * (1 + J)) ^ 2 * τ)
        = 10 * τ ^ 19 * (κ * (1 + J)) ^ 2 := by ring
      _ ≤ 10 * τ ^ 19 * (G ^ 2 * (2 * s ^ 2 + 2 * A ^ 2)) :=
          mul_le_mul_of_nonneg_left e₁ (by positivity)
      _ = (40 * G ^ 2 * (τ ^ 19 * s ^ 2) + 40 * G ^ 2 * (τ ^ 19 * A ^ 2)) / 2 := by ring
      _ ≤ t := by linarith
  have hy0 : 0 ≤ κ * (1 + J) / √k := by positivity
  have hy1 : κ * (1 + J) / √k ≤ 1 :=
    (sq_le_one_iff₀ hy0).mp (hsq.trans ((div_le_one hτ0).mpr hτ))
  calc (κ * (1 + J) / √k) ^ M ≤ (κ * (1 + J) / √k) ^ 250 := pow_le_pow_of_le_one hy0 hy1 hM
    _ = ((κ * (1 + J) / √k) ^ 2) ^ 125 := by rw [← pow_mul]
    _ ≤ (1 / τ) ^ 125 := pow_le_pow_left₀ (by positivity) hsq 125
    _ = 1 / τ ^ 125 := by rw [div_pow, one_pow]

/-- The failure probability `q = τ ^ (-100)` of a test is small compared to the dependencies. -/
theorem exists_prob {τ X Y : ℝ} (hτ : 2 ≤ τ) (hX : X ≤ τ) (hY : Y ≤ τ) (hY0 : 0 ≤ Y) :
    ∃ q : ℝ, 0 ≤ q ∧ q ≤ 1 / 2 ∧ X * Y * τ ^ 80 * q ≤ 1 ∧ 1 / τ ^ 125 ≤ q / 2 := by
  have hτ0 : 0 < τ := by linarith
  have hτ1 : 1 ≤ τ := by linarith
  refine ⟨1 / τ ^ 100, by positivity, ?_, ?_, ?_⟩
  · exact one_div_le_one_div_of_le two_pos (hτ.trans (le_self_pow₀ hτ1 (by norm_num)))
  · rw [mul_one_div, div_le_one (by positivity)]
    calc X * Y * τ ^ 80 ≤ τ * τ * τ ^ 80 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hX hY hY0 hτ0.le) (by positivity)
      _ = τ ^ 82 := by ring
      _ ≤ _ := pow_le_pow_right₀ hτ1 (by norm_num)
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
    calc τ ^ 100 * 2 ≤ τ ^ 100 * τ := mul_le_mul_of_nonneg_left hτ (by positivity)
      _ = τ ^ 101 := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hτ1 (by norm_num)

/-- **Lemma 8.** -/
theorem stage_step (M C : ℕ) (hM : 250 ≤ M) (Λ : ℝ) : ∃ m₀, ∀ m ≥ m₀, ∀ τ ≥ (2 ^ m) ^ 100,
    ∀ {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {F : E → Finset V} (a b : E → ℝ)
      (c : V → ℝ) (δ : ℝ) (S : Finset E) (U : E → Finset V) (t : E → ℕ) (R R' : Finset E)
      (ω₀ : E → Bool),
    (∀ e, #(F e) ≤ (2 ^ m) ^ 21) →
    0 < δ → (∀ f, δ ≤ b f - a f) → (∀ f, b f - a f ≤ Λ * δ) →
    (∀ e ∈ S, U e ⊆ F e ∧ Separated F (U e) M C (t e) ∧ τ ^ 20 ≤ t e ∧ t e < τ ^ 40) →
    R' ⊆ R →
    (∀ u v, Spread R (inc F u ∩ inc F v) (τ ^ 18) (8 * (2 ^ m) ^ 43)) →
    (∀ u v, Spread R' (inc F u ∩ inc F v) (τ ^ 36) (8 * (2 ^ m) ^ 43)) →
    ∃ ω : E → Bool, (∀ f ∉ R, ω f = ω₀ f) ∧ ∀ ω' : E → Bool, (∀ f ∉ R', ω' f = ω f) →
      ∀ e ∈ S, ¬ Mono F a b c (U e) ω' := by
  obtain ⟨κ, hκ, core⟩ := stage_core M
  set Λ' := max Λ 0 with hΛ'
  have hΛ0 : 0 ≤ Λ' := le_max_right _ _
  obtain ⟨L, hL⟩ := exists_nat_ge (2560 * (κ * (1 + 8 * C * Λ' + 2 * Λ')) ^ 2)
  obtain ⟨m₀, hm₀⟩ := exists_linear_le 0 (L + 400 * C + 20 * (5 + 4 * M) + 2 * M * C ^ 2 + 2)
  refine ⟨m₀, fun m hm τ hτ V E _ _ _ F a b c δ S U t R R' ω₀ hr hδ hlow hup hS hR hR₁ hR₂ ↦ ?_⟩
  have hn : L + 400 * C + 20 * (5 + 4 * M) + 2 * M * C ^ 2 + 2 ≤ 2 ^ m := by
    simpa using hm₀ m hm
  generalize 2 ^ m = n at *
  have hnR : (L : ℝ) + 400 * C + 20 * (5 + 4 * M) + 2 * M * C ^ 2 + 2 ≤ n := by exact_mod_cast hn
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr (by linarith)
  have hMC : (0 : ℝ) ≤ 2 * M * C ^ 2 := by positivity
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hτ' : (n : ℝ) ^ 100 ≤ τ := by exact_mod_cast hτ
  have hnτ : ∀ i ≤ 100, (n : ℝ) ^ i ≤ τ := fun i hi ↦ (pow_le_pow_right₀ hn1 hi).trans hτ'
  clear hτ hτ'
  have hnτ1 : (n : ℝ) ≤ τ := by simpa using hnτ 1 (by norm_num)
  have hτ1 : (1 : ℝ) ≤ τ := hn1.trans hnτ1
  have hτ0 : (0 : ℝ) < τ := by linarith
  have hτ2 : (2 : ℝ) ≤ τ := by linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 8 * (n : ℝ) ^ 43 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hAdef]; linarith [one_le_pow₀ hn1 (n := 43)]
  -- The two spread conditions over the reals.
  have hS₁ : ∀ u v, (τ : ℝ) ^ 18 * #(inc F u ∩ inc F v ∩ R) ≤
      4 * #(inc F u ∩ inc F v) + (τ : ℝ) ^ 18 * A := fun u v ↦ by
    rw [hAdef]; exact_mod_cast (hR₁ u v).1
  have hS₂ : ∀ v, (#(inc F v) : ℝ) ≤ 4 * (τ : ℝ) ^ 18 * #(inc F v ∩ R) + (τ : ℝ) ^ 18 * A :=
    fun v ↦ by
      have := (hR₁ v v).2
      rw [inter_self] at this
      rw [hAdef]; exact_mod_cast this
  have hS₃ : ∀ v, (τ : ℝ) ^ 36 * #(inc F v ∩ R') ≤ 4 * #(inc F v) + (τ : ℝ) ^ 36 * A :=
    fun v ↦ by
      have := (hR₂ v v).1
      rw [inter_self] at this
      rw [hAdef]; exact_mod_cast this
  have ht : ∀ e ∈ S, (τ : ℝ) ^ 20 ≤ t e := fun e he ↦ by exact_mod_cast (hS e he).2.2.1
  have ht' : ∀ e ∈ S, (t e : ℝ) ≤ (τ : ℝ) ^ 40 := fun e he ↦ by
    exact_mod_cast (hS e he).2.2.2.le
  have ht0 : ∀ e ∈ S, (0 : ℝ) < t e := fun e he ↦ lt_of_lt_of_le (by positivity) (ht e he)
  have hinc : ∀ e ∈ S, ∀ v ∈ U e, (#(inc F v) : ℝ) ≤ C * t e := fun e he v hv ↦ by
    exact_mod_cast (hS e he).2.1.inc_le v hv
  have hund : ∀ e ∈ S, ∀ v ∈ U e, (#(inc F v ∩ R') : ℝ) ≤ 4 * C * t e / (τ : ℝ) ^ 36 + A := by
    intro e he v hv
    have h₁ := hS₃ v
    have h₂ := hinc e he v hv
    have hp : (0 : ℝ) < (τ : ℝ) ^ 36 := by positivity
    rw [← sub_le_iff_le_add, le_div_iff₀ hp]
    linarith
  -- Every vertex of a test has many private decided edges.
  have hpriv : ∀ e ∈ S, ∀ v ∈ U e,
      (t e : ℝ) ≤ 10 * (τ : ℝ) ^ 18 * #(priv F (U e) v ∩ (R \ R')) := by
    intro e he v hv
    have hsep := (hS e he).2.1
    have hle : (t e : ℝ) ≤ #(inc F v) := by exact_mod_cast hsep.le_inc v hv
    have hcov : (#(inc F v ∩ R) : ℝ) ≤ #(priv F (U e) v ∩ (R \ R')) + #(inc F v ∩ R') +
        ∑ u ∈ (U e).erase v, (#(inc F u ∩ inc F v ∩ R) : ℝ) := by
      exact_mod_cast card_inc_inter_le (F := F) (U := U e) (v := v) R R'
    have hcard : #((U e).erase v) = M := by rw [card_erase_of_mem hv, hsep.card]; rfl
    have hshared : 25 * ((τ : ℝ) ^ 18 * ∑ u ∈ (U e).erase v, (#(inc F u ∩ inc F v ∩ R) : ℝ)) ≤
        t e + 25 * (M * ((τ : ℝ) ^ 18 * A)) := by
      have h₁ : ∀ u ∈ (U e).erase v, (τ : ℝ) ^ 18 * #(inc F u ∩ inc F v ∩ R) ≤
          t e / (25 * M) + (τ : ℝ) ^ 18 * A := by
        intro u hu
        have h₂ : 100 * (M : ℝ) * #(inc F u ∩ inc F v) ≤ t e := by
          exact_mod_cast hsep.common u (mem_of_mem_erase hu) v hv (ne_of_mem_erase hu)
        have h₃ : 4 * (#(inc F u ∩ inc F v) : ℝ) ≤ t e / (25 * M) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith [hS₁ u v]
      have h₂ := sum_le_sum h₁
      rw [← mul_sum, sum_const, hcard, nsmul_eq_mul] at h₂
      have h₃ : (M : ℝ) * (t e / (25 * M) + (τ : ℝ) ^ 18 * A) =
          t e / 25 + M * ((τ : ℝ) ^ 18 * A) := by field_simp
      rw [h₃] at h₂
      linarith
    refine priv_numeric (C := C) (M := M) (A := A) (y := #(inc F v ∩ R')) (by positivity)
      (ht0 e he).le ?_ ?_ hshared ?_ ?_
    · refine hle.trans ((hS₂ v).trans ?_)
      gcongr
    · rw [show (τ : ℝ) ^ 18 * (τ : ℝ) ^ 18 = (τ : ℝ) ^ 36 by ring]
      linarith [hS₃ v, hinc e he v hv]
    · calc 400 * (C : ℝ) ≤ n := by linarith
        _ ≤ τ := hnτ1
        _ ≤ _ := le_self_pow₀ hτ1 (by norm_num)
    · have h₁ : A * (5 + 4 * M) ≤ (τ : ℝ) ^ 2 * (2 / 5) := by
        rw [hAdef]
        calc 8 * (n : ℝ) ^ 43 * (5 + 4 * (M : ℝ))
            = (n : ℝ) ^ 43 * (20 * (5 + 4 * (M : ℝ))) * (2 / 5) := by ring
          _ ≤ (τ : ℝ) * τ * (2 / 5) := by
              refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
              exact mul_le_mul (hnτ 43 (by norm_num)) (by linarith) (by positivity) hτ0.le
          _ = _ := by ring
      calc 5 * ((τ : ℝ) ^ 18 * A * (5 + 4 * M)) = 5 * ((τ : ℝ) ^ 18 * (A * (5 + 4 * M))) := by ring
        _ ≤ 5 * ((τ : ℝ) ^ 18 * ((τ : ℝ) ^ 2 * (2 / 5))) := by gcongr
        _ = 2 * (τ : ℝ) ^ 20 := by ring
        _ ≤ _ := by linarith [ht e he]
  let J : E → ℝ := fun e ↦ Λ' * (8 * C * t e / (τ : ℝ) ^ 36 + 2 * A)
  let k : E → ℕ := fun e ↦ ⌈(t e : ℝ) / (10 * (τ : ℝ) ^ 18)⌉₊
  have hJ0 : ∀ e, 0 ≤ J e := fun e ↦ by positivity
  obtain ⟨q, hq0, hq1, hq2, hq3⟩ := exists_prob (X := 2 * M * C ^ 2) (Y := (n : ℝ) ^ 21) hτ2
    (by linarith) (hnτ 21 (by norm_num)) (by positivity)
  refine core a b c δ q S U R R' ω₀ J k (M * (C * τ ^ 40))
    (n ^ 21 * (C * τ ^ 40)) hδ hlow hR ?_ ?_ (fun e _ ↦ hJ0 e) ?_ ?_ hq0
    (hq1.trans_lt one_half_lt_one) ?_ ?_
  · intro e he
    obtain ⟨T, hT⟩ := (hS e he).2.1.exists_blockTest (h := 0) (by simp)
    refine ⟨T, fun i ↦ ⟨?_, ?_⟩⟩
    · rw [hT, Nat.ceil_le, div_le_iff₀ (by positivity)]
      linarith [hpriv e he _ (T.mem i)]
    · rw [hT]
      refine Nat.mul_le_mul_left M ((card_le_card (filter_subset _ _)).trans ?_)
      exact ((hS e he).2.1.inc_le _ (T.mem i)).trans
        (Nat.mul_le_mul_left C (hS e he).2.2.2.le)
  · intro e he
    have := ht0 e he
    exact Nat.ceil_pos.mpr (by positivity)
  · intro e he u hu v hv
    have h₁ : (#(R' ∩ diff F u v) : ℝ) ≤ #(inc F u ∩ R') + #(inc F v ∩ R') := by
      exact_mod_cast card_inter_diff_le (F := F) R' u v
    calc ∑ f ∈ R' ∩ diff F u v, (b f - a f) ≤ ∑ _f ∈ R' ∩ diff F u v, Λ' * δ :=
          sum_le_sum fun f _ ↦ (hup f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
      _ = Λ' * #(R' ∩ diff F u v) * δ := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ J e * δ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hΛ0) hδ.le
          have h₂ := hund e he u hu
          have h₃ := hund e he v hv
          have h₄ : 8 * (C : ℝ) * t e / (τ : ℝ) ^ 36 = 2 * (4 * C * t e / (τ : ℝ) ^ 36) := by ring
          rw [h₄]
          linarith
  · exact card_sep_filter_le hr (fun e he ↦ (hS e he).1) fun e he v hv ↦
      ((hS e he).2.1.inc_le v hv).trans (Nat.mul_le_mul_left C (hS e he).2.2.2.le)
  · push_cast
    calc (M : ℝ) * (C * (τ : ℝ) ^ 40) * ((n : ℝ) ^ 21 * (C * (τ : ℝ) ^ 40) * q)
        = 2 * M * C ^ 2 * (n : ℝ) ^ 21 * (τ : ℝ) ^ 80 * q / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  · intro e he
    refine (anti_numeric hκ hΛ0 hC0 hA1 hτ1 (ht e he) (ht' e he) hM ?_ (hJ0 e) le_rfl ?_).trans hq3
    · have := Nat.le_ceil ((t e : ℝ) / (10 * (τ : ℝ) ^ 18))
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    · rw [hAdef]
      calc 40 * (κ * (1 + 8 * C * Λ' + 2 * Λ')) ^ 2 * (8 * (n : ℝ) ^ 43) ^ 2
          = 2560 * (κ * (1 + 8 * C * Λ' + 2 * Λ')) ^ 2 * (n : ℝ) ^ 86 := by ring
        _ ≤ n * (n : ℝ) ^ 86 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (n : ℝ) ^ 87 := (pow_succ' _ _).symm
        _ ≤ τ := hnτ 87 (by norm_num)

end LittleGrasshopper.TwinFreeWeighting
