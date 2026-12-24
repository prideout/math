/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A sparse random set of undecided edges

The first set `R₁` of Lemma 4 of Note 0013. Every edge enters it with probability `n ^ (-1400)`,
where `n = 2 ^ m`, and the local lemma keeps the set evenly spread over chunks of the sets `X i`,
and off all but one edge of each of the small sets `Y i`.

The outcomes are families of `k = 1400 m` fair coins for every edge, and an edge enters the set
if all of its coins are `true`. The tail bounds come from the moment identity `sum_pow_chosen`.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

section Coins

variable {E : Type} [Fintype E] [DecidableEq E] {k : ℕ}

/-- The edges all of whose coins are `true`. -/
def chosen (ω : E × Fin k → Bool) : Finset E := univ.filter fun f ↦ ∀ j, ω (f, j) = true

omit [DecidableEq E] in
theorem mem_chosen {ω : E × Fin k → Bool} {f : E} : f ∈ chosen ω ↔ ∀ j, ω (f, j) = true := by
  simp [chosen]

/-- The coins of the edges in `c`. -/
def coins (k : ℕ) (c : Finset E) : Finset (E × Fin k) := c ×ˢ univ

omit [Fintype E] [DecidableEq E] in
theorem mem_coins {c : Finset E} {x : E × Fin k} : x ∈ coins k c ↔ x.1 ∈ c := by simp [coins]

omit [Fintype E] [DecidableEq E] in
theorem card_coins (c : Finset E) : #(coins k c) = #c * k := by simp [coins]

theorem inter_chosen_congr {c : Finset E} {ω ω' : E × Fin k → Bool}
    (h : ∀ x ∈ coins k c, ω x = ω' x) : c ∩ chosen ω = c ∩ chosen ω' := by
  ext f
  simp only [mem_inter, mem_chosen]
  refine and_congr_right fun hf ↦ forall_congr' fun j ↦ ?_
  rw [h (f, j) (mem_coins.mpr hf)]

/-- The moment generating function of the number of chosen edges in `c`. -/
theorem sum_pow_chosen (c : Finset E) (ω₀ : E × Fin k → Bool) (x : ℝ) :
    ∑ ω ∈ fiber (coins k c) ω₀, x ^ #(c ∩ chosen ω) = (2 ^ k - 1 + x) ^ #c := by
  classical
  let t : E → Finset (Fin k → Bool) := fun e ↦ if e ∈ c then univ else {fun j ↦ ω₀ (e, j)}
  let g : E → (Fin k → Bool) → ℝ := fun e y ↦ if e ∈ c then if ∀ j, y j = true then x else 1 else 1
  have h₁ : ∑ ω ∈ fiber (coins k c) ω₀, x ^ #(c ∩ chosen ω) =
      ∑ p ∈ Fintype.piFinset t, ∏ e, g e (p e) := by
    refine sum_nbij' (fun ω e j ↦ ω (e, j)) (fun p x ↦ p x.1 x.2) ?_ ?_ (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) ?_
    · intro ω hω
      rw [mem_fiber] at hω
      refine Fintype.mem_piFinset.mpr fun e ↦ ?_
      by_cases he : e ∈ c
      · simp [t, he]
      · simp only [t, he, ite_false, mem_singleton]
        exact funext fun j ↦ hω (e, j) (by simpa [mem_coins] using he)
    · intro p hp
      rw [mem_fiber]
      rintro ⟨e, j⟩ hx
      have := Fintype.mem_piFinset.mp hp e
      have he : e ∉ c := by simpa [mem_coins] using hx
      simp only [t, he, ite_false, mem_singleton] at this
      exact congrFun this j
    · intro ω _
      simp only [g]
      rw [prod_ite_mem, univ_inter, prod_ite, prod_const, prod_const_one, mul_one]
      congr 2
      ext f
      simp [mem_chosen]
  have h₂ : ∀ e, ∑ y ∈ t e, g e y = if e ∈ c then 2 ^ k - 1 + x else 1 := by
    intro e
    by_cases he : e ∈ c
    · simp only [t, g, he, ite_true]
      have h₃ : ∀ y : Fin k → Bool, (if ∀ j, y j = true then x else 1) =
          1 + if y = fun _ ↦ true then x - 1 else 0 := by
        intro y
        by_cases hy : ∀ j, y j = true
        · rw [ite_eq_left hy, ite_eq_left (funext hy)]; ring
        · rw [ite_eq_right hy, ite_eq_right fun h ↦ hy (congrFun h), add_zero]
      simp only [h₃, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      ring
    · simp [t, g, he]
  rw [h₁, ← prod_univ_sum, prod_congr rfl fun e _ ↦ h₂ e, prod_ite_mem, univ_inter, prod_const]

/-- **Markov's inequality** for `x ^ #(c ∩ chosen ω)`: if `s ≤ x ^ #(c ∩ chosen ω)` on the event
`B`, its probability is at most `exp ((x - 1) #c / 2 ^ k) / s`. -/
theorem card_event_le (c : Finset E) (ω₀ : E × Fin k → Bool) {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s)
    (B : Finset (E × Fin k → Bool)) (hB : ∀ ω ∈ B, s ≤ x ^ #(c ∩ chosen ω)) :
    (#(B ∩ fiber (coins k c) ω₀) : ℝ) ≤
      Real.exp ((x - 1) * (#c / 2 ^ k)) / s * 2 ^ #(coins k c) := by
  have h₁ : #(B ∩ fiber (coins k c) ω₀) * s ≤ (2 ^ k - 1 + x) ^ #c := by
    rw [← sum_pow_chosen c ω₀ x, ← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ (fun ω ↦ x ^ #(c ∩ chosen ω)) s
      fun ω hω ↦ hB ω (mem_inter.mp hω).1).trans ?_
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ pow_nonneg hx _
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h2' : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h₃ : (2 ^ k - 1 + x) ^ #c ≤
      Real.exp ((x - 1) * (#c / 2 ^ k)) * 2 ^ #(coins k c) := by
    have : (2 : ℝ) ^ k - 1 + x ≤ 2 ^ k * Real.exp ((x - 1) / 2 ^ k) := by
      have h := Real.add_one_le_exp ((x - 1) / 2 ^ k)
      calc (2 : ℝ) ^ k - 1 + x = 2 ^ k * ((x - 1) / 2 ^ k + 1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h h2.le
    refine (pow_le_pow_left₀ (by linarith) this _).trans_eq ?_
    rw [mul_pow, ← Real.exp_natCast_mul, card_coins, ← pow_mul, mul_comm k, mul_comm]
    congr 2
    ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  exact h₁.trans h₃

end Coins

/-- A set splits into chunks of size `N` and one smaller remainder. -/
theorem exists_chunks {E : Type} [DecidableEq E] {N : ℕ} (hN : 1 ≤ N) (X : Finset E) :
    ∃ (𝒞 : Finset (Finset E)) (r : Finset E), #r < N ∧ r ∉ 𝒞 ∧ (∀ c ∈ 𝒞, #c = N) ∧
      (∀ c ∈ insert r 𝒞, c ⊆ X) ∧ (∀ f, #{c ∈ insert r 𝒞 | f ∈ c} ≤ 1) ∧
      ∀ A : Finset E, #(X ∩ A) = ∑ c ∈ insert r 𝒞, #(c ∩ A) := by
  induction X using Finset.strongInduction with
  | H X ih =>
  by_cases hX : #X < N
  · refine ⟨∅, X, hX, by simp, by simp, by simp, fun f ↦ ?_, by simp⟩
    exact (card_filter_le _ _).trans (by simp)
  obtain ⟨c, hcX, hc⟩ := exists_subset_card_eq (not_lt.mp hX)
  have hne : c.Nonempty := card_pos.mp (by omega)
  obtain ⟨𝒞, r, hr, hr𝒞, hsize, hsub, hone, hsum⟩ := ih (X \ c) (sdiff_ssubset hcX hne)
  have hcr : c ≠ r := fun h ↦ by rw [← h, hc] at hr; omega
  have hdisj : ∀ d ∈ insert r 𝒞, Disjoint c d := fun d hd ↦
    disjoint_sdiff.mono_right (hsub d hd)
  have hc𝒞 : c ∉ insert r 𝒞 := fun h ↦ hne.ne_empty (disjoint_self_iff_empty _ |>.mp (hdisj c h))
  have hins : insert r (insert c 𝒞) = insert c (insert r 𝒞) := Finset.insert_comm _ _ _
  refine ⟨insert c 𝒞, r, hr, ?_, ?_, ?_, fun f ↦ ?_, fun A ↦ ?_⟩
  · rw [mem_insert]; exact not_or.mpr ⟨hcr.symm, hr𝒞⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl | hd
    exacts [hc, hsize d hd]
  · intro d hd
    rw [hins] at hd
    rcases mem_insert.mp hd with rfl | hd
    exacts [hcX, (hsub d hd).trans sdiff_subset]
  · rw [hins, filter_insert]
    split_ifs with hf
    · have : (insert r 𝒞).filter (f ∈ ·) = ∅ :=
        filter_eq_empty_iff.mpr fun d hd hfd ↦ disjoint_left.mp (hdisj d hd) hf hfd
      simp [this]
    · exact hone f
  · rw [hins, sum_insert hc𝒞, ← hsum, ← card_union_of_disjoint]
    · congr 1
      ext f
      simp only [mem_inter, mem_union, mem_sdiff]
      have := @hcX f
      tauto
    · exact (disjoint_sdiff.mono_left inter_subset_left).mono_right inter_subset_left

/-- The bad event of a chunk `c`: it has too many chosen edges, or it has full size `N` and too few
of them. -/
def chunkBad {E : Type} [Fintype E] [DecidableEq E] (k n N : ℕ) (c : Finset E) :
    Finset (E × Fin k → Bool) :=
  univ.filter fun ω ↦ 4 * n < #(c ∩ chosen ω) ∨ (#c = N ∧ 4 * #(c ∩ chosen ω) < n)

/-- The chosen edges are evenly spread over a chunk, except with probability `2 (7 / 8) ^ n`. -/
theorem card_chunkBad_le {E : Type} [Fintype E] [DecidableEq E] {k n N : ℕ} (hN : N = 2 ^ k * n)
    (c : Finset E) (hc : #c ≤ N) (ω₀ : E × Fin k → Bool) :
    (#(chunkBad k n N c ∩ fiber (coins k c) ω₀) : ℝ) ≤
      4 * (7 / 8) ^ n / 2 * 2 ^ #(coins k c) := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have hμ : (#c : ℝ) / 2 ^ k ≤ n := by
    rw [div_le_iff₀ h2]
    have : (#c : ℝ) ≤ N := by exact_mod_cast hc
    rw [hN] at this
    push_cast at this
    linarith
  set B₁ : Finset (E × Fin k → Bool) := univ.filter fun ω ↦ 4 * n < #(c ∩ chosen ω)
  set B₂ : Finset (E × Fin k → Bool) :=
    univ.filter fun ω ↦ #c = N ∧ 4 * #(c ∩ chosen ω) < n
  have hsub : chunkBad k n N c ∩ fiber (coins k c) ω₀ ⊆
      (B₁ ∩ fiber (coins k c) ω₀) ∪ (B₂ ∩ fiber (coins k c) ω₀) := by
    rw [← union_inter_distrib_right]
    refine inter_subset_inter_right fun ω hω ↦ ?_
    simpa [chunkBad, B₁, B₂] using hω
  have hcard : (#(chunkBad k n N c ∩ fiber (coins k c) ω₀) : ℝ) ≤
      #(B₁ ∩ fiber (coins k c) ω₀) + #(B₂ ∩ fiber (coins k c) ω₀) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have h₁ : (#(B₁ ∩ fiber (coins k c) ω₀) : ℝ) ≤ (7 / 8) ^ n * 2 ^ #(coins k c) := by
    refine (card_event_le c ω₀ (x := 2) (s := 2 ^ (4 * n)) (by norm_num) (by positivity) B₁
      fun ω hω ↦ ?_).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    · exact pow_le_pow_right₀ (by norm_num) (mem_filter.mp hω).2.le
    · rw [div_le_iff₀ (by positivity), pow_mul, ← mul_pow]
      calc Real.exp ((2 - 1) * (#c / 2 ^ k)) ≤ Real.exp (n * 1) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp 1 ^ n := Real.exp_natCast_mul n 1
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le
            (Real.exp_one_lt_d9.le.trans (by norm_num)) n
  have h₂ : (#(B₂ ∩ fiber (coins k c) ω₀) : ℝ) ≤ (7 / 8) ^ n * 2 ^ #(coins k c) := by
    by_cases hcN : #c = N
    · have hμ' : (#c : ℝ) / 2 ^ k = n := by
        rw [hcN, hN]; push_cast; field_simp
      refine (card_event_le c ω₀ (x := 1 / 16) (s := (1 / 2) ^ n) (by norm_num) (by positivity) B₂
        fun ω hω ↦ ?_).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      · have := (mem_filter.mp hω).2.2
        calc ((1 : ℝ) / 2) ^ n ≤ (1 / 2) ^ (4 * #(c ∩ chosen ω)) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) this.le
          _ = _ := by rw [pow_mul]; norm_num
      · rw [div_le_iff₀ (by positivity), hμ', ← mul_pow]
        have he : Real.exp (-(15 / 16)) ≤ 7 / 16 := by
          have h := Real.add_one_le_exp (15 / 64 : ℝ)
          have h' : (Real.exp (15 / 64)) ^ 4 = Real.exp (15 / 16) := by
            rw [← Real.exp_natCast_mul]; norm_num
          rw [Real.exp_neg]
          refine inv_le_of_inv_le₀ (by norm_num) ?_
          rw [← h']
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h 4)
        calc Real.exp ((1 / 16 - 1) * n) = Real.exp (-(15 / 16)) ^ n := by
              rw [← Real.exp_natCast_mul]; congr 1; ring
          _ ≤ (7 / 16) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le he n
          _ = _ := by norm_num
    · have : B₂ = ∅ := filter_eq_empty_iff.mpr fun ω _ h ↦ hcN h.1
      rw [this, empty_inter, card_empty, Nat.cast_zero]
      positivity
  calc _ ≤ _ := hcard
    _ ≤ (7 / 8 : ℝ) ^ n * 2 ^ #(coins k c) + (7 / 8) ^ n * 2 ^ #(coins k c) := add_le_add h₁ h₂
    _ = _ := by ring

/-- The bad event of a small set: it has two chosen edges. -/
def pairBad {E : Type} [Fintype E] [DecidableEq E] (k : ℕ) (c : Finset E) :
    Finset (E × Fin k → Bool) :=
  univ.filter fun ω ↦ 2 ≤ #(c ∩ chosen ω)

theorem card_pairBad_le {E : Type} [Fintype E] [DecidableEq E] {k : ℕ} (c : Finset E) {y : ℝ}
    (hy : 1 ≤ y) (hc : #c * y ≤ 2 ^ k) (ω₀ : E × Fin k → Bool) :
    (#(pairBad k c ∩ fiber (coins k c) ω₀) : ℝ) ≤ 6 / y ^ 2 / 2 * 2 ^ #(coins k c) := by
  refine (card_event_le c ω₀ (x := y) (s := y ^ 2) (by linarith) (by positivity) _
    fun ω hω ↦ pow_le_pow_right₀ hy (mem_filter.mp hω).2).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [div_right_comm]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h : (y - 1) * (#c / 2 ^ k) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    nlinarith [(Nat.cast_nonneg #c : (0 : ℝ) ≤ #c)]
  exact (Real.exp_le_exp.mpr h).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

/-- The construction of the sparse set, for given numbers of coins and dependencies. -/
theorem exists_sparse_core {E τ₁ τ₂ : Type} [Finite E] [DecidableEq E] [Fintype τ₁] [Fintype τ₂]
    (Y : τ₁ → Finset E) (X : τ₂ → Finset E) {k n K d₁ d₂ : ℕ} {y : ℝ} (hn : 1 ≤ n) (hy : 1 ≤ y)
    (hY : ∀ i, #(Y i) * y ≤ 2 ^ k) (hK : 2 ^ k * n * k ≤ K)
    (hd₁ : ∀ f, #{i | f ∈ Y i} ≤ d₁) (hd₂ : ∀ f, #{i | f ∈ X i} ≤ d₂)
    (hq₁ : 6 / y ^ 2 < 1) (hq₂ : 4 * (7 / 8 : ℝ) ^ n < 1)
    (hρ : K * (d₁ * (6 / y ^ 2) + d₂ * (4 * (7 / 8 : ℝ) ^ n)) ≤ 1 / 2) :
    ∃ R : Finset E, (∀ i, #(Y i ∩ R) ≤ 1) ∧ ∀ i, Spread R (X i) (2 ^ k) (4 * n) := by
  classical
  have := Fintype.ofFinite E
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  set N := 2 ^ k * n with hNdef
  have hN : 1 ≤ N := Nat.mul_pos h2 hn
  choose 𝒞 r hr hr𝒞 hsize hsub hone hsum using fun i ↦ exists_chunks hN (X i)
  have hle : ∀ i, ∀ c ∈ insert (r i) (𝒞 i), #c ≤ N := by
    intro i c hc
    rcases mem_insert.mp hc with rfl | hc
    exacts [(hr i).le, (hsize i c hc).le]
  -- The events: the small sets, and the chunks of the large ones.
  let T₂ : Finset (τ₂ × Finset E) := univ.filter fun p ↦ p.2 ∈ insert (r p.1) (𝒞 p.1)
  let T : Finset (τ₁ ⊕ (τ₂ × Finset E)) := univ.disjSum T₂
  let G : τ₁ ⊕ (τ₂ × Finset E) → Finset E := Sum.elim Y Prod.snd
  let B : τ₁ ⊕ (τ₂ × Finset E) → Finset (E × Fin k → Bool) :=
    Sum.elim (fun i ↦ pairBad k (Y i)) fun p ↦ chunkBad k n N p.2
  let q : τ₁ ⊕ (τ₂ × Finset E) → ℝ := Sum.elim (fun _ ↦ 6 / y ^ 2) fun _ ↦ 4 * (7 / 8 : ℝ) ^ n
  have hy0 : (0 : ℝ) < 6 / y ^ 2 := by positivity
  have hGcard : ∀ i ∈ T, #(G i) ≤ N := by
    rintro (i | p) hp
    · have h1 : (#(Y i) : ℝ) ≤ 2 ^ k :=
        (le_mul_of_one_le_right (Nat.cast_nonneg _) hy).trans (hY i)
      have h1' : #(Y i) ≤ 2 ^ k := by exact_mod_cast h1
      exact h1'.trans (Nat.le_mul_of_pos_right _ hn)
    · exact hle p.1 p.2 (mem_filter.mp (inr_mem_disjSum.mp hp)).2
  have hgood : (good B T).Nonempty := by
    refine exists_good_weighted T B (fun i ↦ coins k (G i)) (fun i ↦ coins k (G i)) q K
      (d₁ * (6 / y ^ 2) + d₂ * (4 * (7 / 8 : ℝ) ^ n)) ?_ ?_ ?_ ?_ ?_ hρ ?_ ?_
    · -- The events depend on the coins of their edges only.
      rintro (i | p) _ ω ω' h
      · simp only [B, G, Sum.elim_inl, pairBad, mem_filter, mem_univ, true_and] at h ⊢
        rw [inter_chosen_congr h]
      · simp only [B, G, Sum.elim_inr, chunkBad, mem_filter, mem_univ, true_and] at h ⊢
        rw [inter_chosen_congr h]
    · rintro (i | p) hp ω
      · exact card_pairBad_le (Y i) hy (hY i) ω
      · exact card_chunkBad_le hNdef p.2 (hGcard _ hp) ω
    · intro i hi
      rw [card_coins]
      exact (Nat.mul_le_mul_right k (hGcard i hi)).trans hK
    · rintro ⟨f, j⟩
      rw [sum_filter, sum_disjSum]
      refine add_le_add ?_ ?_
      · simp only [q, G, Sum.elim_inl, mem_coins]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd₁ f) hy0.le
      · simp only [q, G, Sum.elim_inr, mem_coins]
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : #(T₂.filter fun p ↦ f ∈ p.2) ≤ ∑ i : τ₂, if f ∈ X i then 1 else 0 := by
          calc #(T₂.filter fun p ↦ f ∈ p.2)
              ≤ #(univ.biUnion fun i : τ₂ ↦
                  ((insert (r i) (𝒞 i)).filter (f ∈ ·)).image (Prod.mk i)) := by
                refine card_le_card fun p hp ↦ ?_
                obtain ⟨hp, hf⟩ := mem_filter.mp hp
                exact mem_biUnion.mpr ⟨p.1, mem_univ _, mem_image.mpr
                  ⟨p.2, mem_filter.mpr ⟨(mem_filter.mp hp).2, hf⟩, rfl⟩⟩
            _ ≤ ∑ i : τ₂, #(((insert (r i) (𝒞 i)).filter (f ∈ ·)).image (Prod.mk i)) :=
                card_biUnion_le
            _ ≤ _ := by
                refine sum_le_sum fun i _ ↦ card_image_le.trans ?_
                split_ifs with hf
                · exact hone i f
                · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c hc hfc ↦ ?_)).le
                  exact hf (hsub i c hc hfc)
        rw [← card_filter] at this
        exact_mod_cast this.trans (hd₂ f)
    · positivity
    · rintro (i | p) _
      · exact hy0.le
      · simp only [q, Sum.elim_inr]; positivity
    · rintro (i | p) _
      · exact hq₁
      · exact hq₂
  obtain ⟨ω, hω⟩ := hgood
  simp only [good, mem_filter, mem_univ, true_and] at hω
  refine ⟨chosen ω, fun i ↦ ?_, fun i ↦ ?_⟩
  · have := hω (.inl i) (inl_mem_disjSum.mpr (mem_univ _))
    simp only [B, Sum.elim_inl, pairBad, mem_filter, mem_univ, true_and] at this
    omega
  · have key : ∀ c ∈ insert (r i) (𝒞 i), #(c ∩ chosen ω) ≤ 4 * n ∧
        (#c = N → n ≤ 4 * #(c ∩ chosen ω)) := by
      intro c hc
      have := hω (.inr (i, c)) (inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, hc⟩))
      simp only [B, Sum.elim_inr, chunkBad, mem_filter, mem_univ, true_and] at this
      omega
    have hXc : #(X i) = #(r i) + ∑ c ∈ 𝒞 i, #c := by
      have := hsum i univ
      simpa [sum_insert (hr𝒞 i)] using this
    have hXR := hsum i (chosen ω)
    rw [sum_insert (hr𝒞 i)] at hXR
    have hlow : ∑ c ∈ 𝒞 i, #c ≤ ∑ c ∈ 𝒞 i, 4 * 2 ^ k * #(c ∩ chosen ω) := by
      refine sum_le_sum fun c hc ↦ ?_
      have := (key c (mem_insert_of_mem hc)).2 (hsize i c hc)
      rw [hsize i c hc, hNdef]
      nlinarith
    have hup : ∑ c ∈ 𝒞 i, 2 ^ k * #(c ∩ chosen ω) ≤ ∑ c ∈ 𝒞 i, 4 * #c := by
      refine sum_le_sum fun c hc ↦ ?_
      have := (key c (mem_insert_of_mem hc)).1
      rw [hsize i c hc, hNdef]
      nlinarith
    have h0 := (key (r i) (mem_insert_self _ _)).1
    have hr' := hr i
    rw [← mul_sum] at hlow hup
    rw [← mul_sum] at hup
    constructor
    · rw [hXR, hXc]
      nlinarith
    · rw [hXR, hXc]
      rw [hNdef] at hr'
      nlinarith

/-- Exponentials beat powers. -/
theorem exists_pow_mul_lt (d : ℕ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, (n : ℝ) ^ d * (7 / 8 : ℝ) ^ n < 1 / 16 := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * (7 / 8 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one d
      (by rw [abs_of_pos] <;> norm_num : |(7 / 8 : ℝ)| < 1)
  exact Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))

theorem pow_aux {n : ℝ} (hn : 24 ≤ n) {i j l : ℕ} (h : i + j + 1 ≤ 2 * l) :
    n ^ i * (n ^ j * (6 / (n ^ l) ^ 2)) ≤ 1 / 4 := by
  have hn1 : 1 ≤ n := by linarith
  have hpos : 0 < n ^ (i + j) := by positivity
  have h₁ : n ^ (i + j) * 24 ≤ n ^ (2 * l) :=
    calc n ^ (i + j) * 24 ≤ n ^ (i + j) * n := mul_le_mul_of_nonneg_left hn hpos.le
      _ = n ^ (i + j + 1) := (pow_succ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hn1 h
  have h₂ : n ^ i * (n ^ j * (6 / (n ^ l) ^ 2)) = 6 * n ^ (i + j) / n ^ (2 * l) := by
    rw [← pow_mul, mul_comm l 2, pow_add]; ring
  rw [h₂, div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma 4, first set.** -/
theorem exists_sparse : ∃ m₀, ∀ m ≥ m₀, ∀ {E τ₁ τ₂ : Type} [Fintype E] [DecidableEq E]
    [Fintype τ₁] [Fintype τ₂] (Y : τ₁ → Finset E) (X : τ₂ → Finset E),
    (∀ i, #(Y i) ≤ (2 ^ m) ^ 401) → (∀ f, #{i | f ∈ Y i} ≤ (2 ^ m) ^ 423) →
    (∀ f, #{i | f ∈ X i} ≤ (2 ^ m) ^ 3000) →
    ∃ R : Finset E, (∀ i, #(Y i ∩ R) ≤ 1) ∧
      ∀ i, Spread R (X i) ((2 ^ m) ^ 1400) (4 * 2 ^ m) := by
  obtain ⟨m₁, hm₁⟩ := exists_linear_le 1400 24
  obtain ⟨d, hd⟩ : ∃ d, d = 3000 := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ := exists_pow_mul_lt (1402 + d)
  refine ⟨max m₁ m₂, fun m hm E τ₁ τ₂ _ _ _ _ Y X hY hd₁ hd₂ ↦ ?_⟩
  have hk := hm₁ m ((le_max_left _ _).trans hm)
  have hm' : m₂ ≤ 2 ^ m := ((le_max_right _ _).trans hm).trans Nat.lt_two_pow_self.le
  have hpow : 2 ^ (1400 * m) = (2 ^ m) ^ 1400 := by rw [← pow_mul, mul_comm]
  generalize hndef : 2 ^ m = n at *
  have hexp := hm₂ n hm'
  have hn : 24 ≤ n := by omega
  have hnR : (24 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hpowR : (2 : ℝ) ^ (1400 * m) = (n : ℝ) ^ 1400 := by exact_mod_cast hpow
  rw [← hpow]
  replace hd₂ : ∀ f, #{i | f ∈ X i} ≤ n ^ d := fun f ↦ by rw [hd]; exact hd₂ f
  refine exists_sparse_core Y X (k := 1400 * m) (K := n ^ 1402) (d₁ := n ^ 423) (d₂ := n ^ d)
    (y := (n : ℝ) ^ 999) (by omega) (one_le_pow₀ hn1) (fun i ↦ ?_) ?_ hd₁ hd₂ ?_ ?_ ?_
  · rw [hpowR]
    calc (#(Y i) : ℝ) * (n : ℝ) ^ 999 ≤ (n : ℝ) ^ 401 * (n : ℝ) ^ 999 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hY i) (by positivity)
      _ = _ := by rw [← pow_add]
  · calc 2 ^ (1400 * m) * n * (1400 * m) ≤ n ^ 1400 * n * n := by
          rw [hpow]; exact Nat.mul_le_mul_left _ (by omega)
      _ = n ^ 1402 := by rw [pow_add n 1400 2, sq, mul_assoc]
  · rw [div_lt_one (by positivity)]
    calc (6 : ℝ) < n := by linarith
      _ ≤ _ := le_self_pow₀ hn1 (by norm_num)
      _ ≤ _ := le_self_pow₀ (one_le_pow₀ hn1) (by norm_num)
  · have : (7 / 8 : ℝ) ^ n ≤ (n : ℝ) ^ (1402 + d) * (7 / 8) ^ n :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn1)
    linarith
  · push_cast
    have e₁ := pow_aux hnR (i := 1402) (j := 423) (l := 999) (by norm_num)
    have e₂ : (n : ℝ) ^ 1402 * ((n : ℝ) ^ d * (4 * (7 / 8 : ℝ) ^ n)) ≤ 1 / 4 := by
      have : (n : ℝ) ^ 1402 * ((n : ℝ) ^ d * (4 * (7 / 8 : ℝ) ^ n)) =
          4 * ((n : ℝ) ^ (1402 + d) * (7 / 8) ^ n) := by
        rw [pow_add]
        generalize (n : ℝ) ^ 1402 = A, (n : ℝ) ^ d = B
        ring
      rw [this]
      linarith
    rw [mul_add]
    linarith

end LittleGrasshopper.TwinFreeWeighting
