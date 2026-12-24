/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.FirstStage
import TwinFreeWeighting.Pairs
import TwinFreeWeighting.Select
import TwinFreeWeighting.Sparse
import TwinFreeWeighting.Stage

/-!
# Bounded lists

The proof of Theorem 2 of Note 0013 for a family `F : E → Finset V` of edges (`exists_labeling`).
We choose the tests and the undecided sets, and then label the edges in stages.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {F : E → Finset V}

/-- A number is between powers of `2 ^ m` with exponents `20` and `21`, for a large `m`. -/
theorem exists_power (m₀ : ℕ) : ∃ r₀, ∀ r ≥ r₀, ∃ m ≥ m₀, (2 ^ m) ^ 20 ≤ r ∧ r ≤ (2 ^ m) ^ 21 := by
  refine ⟨2 ^ (20 * (m₀ + 20)), fun r hr ↦ ⟨Nat.log 2 r / 20, ?_, ?_, ?_⟩⟩
  · have : 20 * (m₀ + 20) ≤ Nat.log 2 r := Nat.le_log_of_pow_le one_lt_two hr
    omega
  · have hr0 : r ≠ 0 := (lt_of_lt_of_le (by positivity) hr).ne'
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_log_le_self 2 hr0)
  · have h1 : 20 * (m₀ + 20) ≤ Nat.log 2 r := Nat.le_log_of_pow_le one_lt_two hr
    rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self one_lt_two r).le.trans
      (Nat.pow_le_pow_right two_pos (by omega))

omit [DecidableEq E] in
/-- **Edges that need no test.** With labels in `[1, C]`, the sum at `v` is between the degree and
`C` times the degree. -/
theorem vsum_bounds {a b : E → ℝ} {C : ℕ} (h : ∀ f, 1 ≤ a f ∧ a f ≤ b f ∧ b f ≤ C)
    (ω : E → Bool) (v : V) : (#(inc F v) : ℝ) ≤ vsum F a b 0 ω v ∧
      vsum F a b 0 ω v ≤ C * #(inc F v) := by
  have hl : ∀ f, 1 ≤ lab a b ω f ∧ lab a b ω f ≤ C := by
    intro f
    obtain ⟨h1, h2, h3⟩ := h f
    unfold lab
    split_ifs <;> constructor <;> linarith
  simp only [vsum, Pi.zero_apply, zero_add]
  constructor
  · simpa using card_nsmul_le_sum (inc F v) (lab a b ω) 1 fun f _ ↦ (hl f).1
  · simpa [mul_comm] using sum_le_card_nsmul (inc F v) (lab a b ω) C fun f _ ↦ (hl f).2

/-- The support of a separated test is covered by the edges at its vertices. -/
theorem Separated.sep_subset {U : Finset V} {M C t : ℕ} (_ : Separated F U M C t) :
    sep F U ⊆ U.biUnion (inc F) := by
  intro f hf
  obtain ⟨u, hu, -, -, huf, -⟩ := mem_sep.mp hf
  exact mem_biUnion.mpr ⟨u, hu, mem_inc.mpr huf⟩

omit [Fintype E] in
/-- The error of a spread set can be increased. -/
theorem Spread.mono {R X : Finset E} {P e e' : ℕ} (h : Spread R X P e) (he : e ≤ e') :
    Spread R X P e' :=
  ⟨h.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _),
    h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _)⟩

omit [Fintype E] in
/-- An upper bound for the undecided edges in a spread set. -/
theorem Spread.card_le {R X : Finset E} {P e y : ℕ} (h : Spread R X P e) (hP : 0 < P)
    (hX : #X ≤ P * y) : #(X ∩ R) ≤ 4 * y + e := by
  refine Nat.le_of_mul_le_mul_left (h.1.trans ?_) hP
  calc 4 * #X + P * e ≤ 4 * (P * y) + P * e := by gcongr
    _ = P * (4 * y + e) := by ring

/-- The tests chosen for the balanced edges, and the subfamilies that we keep. -/
structure Tests (F : E → Finset V) (M s C m : ℕ) where
  /-- The test of an edge. -/
  U : E → Finset V
  /-- The smallest degree of a vertex of an edge. -/
  t : E → ℕ
  /-- The ordered pairs of close vertices that we test. -/
  Ps : Finset (V × V)
  /-- The tests of class A. -/
  SA : Finset E
  /-- The tests of class B. -/
  SB : Finset E
  /-- The tests of class C. -/
  SC : Finset E
  /-- The separated tests of small degree. -/
  SD : Finset E
  /-- The separated tests of large degree. -/
  SH : Finset E
  subset : ∀ e ∈ SA ∪ SB ∪ SC ∪ SD ∪ SH, U e ⊆ F e
  close : ∀ p ∈ Ps, Close F (100 * M * C) p.1 p.2
  far : ∀ p ∈ Ps, (2 ^ m) ^ 1500 ≤ #(diff F p.1 p.2)
  disjAB : Disjoint SA SB
  disjAC : Disjoint SA (SC ∪ SD)
  disjBC : Disjoint SB (SC ∪ SD)
  testA : ∀ e ∈ SA, TestA F s m #(F e) (U e)
  testB : ∀ e ∈ SB, TestB F M s m (U e)
  testC : ∀ e ∈ SC, TestC F M m (U e)
  testD : ∀ e ∈ SD, Separated F (U e) M C (t e) ∧ (2 ^ m) ^ 1500 ≤ t e ∧ t e < (2 ^ m) ^ 2000
  testH : ∀ e ∈ SH, Separated F (U e) M C (t e) ∧ (2 ^ m) ^ 2000 ≤ t e
  fewA : ∀ v, #{e ∈ SA | v ∈ U e} ≤ (2 ^ m) ^ 3 + 1
  fewB : ∀ v, #{e ∈ SB | v ∈ U e} ≤ (2 ^ m) ^ 401 + 1
  fewC : ∀ v, #{e ∈ SC | v ∈ U e} ≤ (2 ^ m) ^ 1501 + 1
  fewD : ∀ v, #{e ∈ SD | v ∈ U e} ≤ (2 ^ m) ^ 2001 + 1
  /-- Every edge has very different degrees, or it contains a tested pair or a kept test. -/
  cover : ∀ e, (∃ u ∈ F e, ∃ v ∈ F e, C * #(inc F u) < #(inc F v)) ∨
    (∃ p ∈ Ps, p.1 ∈ F e ∧ p.2 ∈ F e) ∨ ∃ s ∈ SA ∪ SB ∪ SC ∪ SD ∪ SH, U s ⊆ F e

/-- The support of a separated test has at most `(M + 1) C t` edges. -/
theorem Separated.card_sep_le {U : Finset V} {M C t : ℕ} (h : Separated F U M C t) :
    #(sep F U) ≤ (M + 1) * C * t := by
  calc _ ≤ #(U.biUnion (inc F)) := card_le_card h.sep_subset
    _ ≤ ∑ u ∈ U, #(inc F u) := card_biUnion_le
    _ ≤ #U * (C * t) := sum_le_card_nsmul _ _ _ h.inc_le
    _ = _ := by rw [h.card]; ring

set_option exponentiation.threshold 2100 in
/-- **The choice of the tests.** -/
theorem exists_tests (M s C : ℕ) : ∃ m₀, ∀ m ≥ m₀, ∀ {V E : Type} [DecidableEq V] [Fintype V]
    [Fintype E] [DecidableEq E] {F : E → Finset V},
    (∀ e, (2 ^ m) ^ 20 ≤ #(F e)) → (∀ e, #(F e) ≤ (2 ^ m) ^ 21) → Nonempty (Tests F M s C m) := by
  obtain ⟨m₁, h₁⟩ := exists_test M s C
  obtain ⟨m₂, h₂⟩ := exists_linear_le 0 ((M + 1) * C)
  refine ⟨max m₁ m₂, fun m hm V E _ _ _ _ F hr hr' ↦ ?_⟩
  classical
  replace h₁ := @h₁ m (le_of_max_le_left hm) V E _ _ _ _ F
  replace h₂ := h₂ m (le_of_max_le_right hm)
  rw [zero_mul, zero_add] at h₂
  set n := 2 ^ m
  have hn : 0 < n := by positivity
  -- The smallest degrees.
  have hmin : ∀ e, ∃ v ∈ F e, ∀ u ∈ F e, #(inc F v) ≤ #(inc F u) := fun e ↦
    exists_min_image (F e) (fun v ↦ #(inc F v))
      (card_pos.mp (lt_of_lt_of_le (by positivity) (hr e)))
  choose w hw hwmin using hmin
  let t : E → ℕ := fun e ↦ #(inc F (w e))
  let Ps : Finset (V × V) := univ.filter fun p ↦
    Close F (100 * M * C) p.1 p.2 ∧ n ^ 1500 ≤ #(diff F p.1 p.2)
  let T : Finset E := univ.filter fun e ↦ (∀ v ∈ F e, #(inc F v) ≤ C * t e) ∧
    ∀ u ∈ F e, ∀ v ∈ F e, (u, v) ∉ Ps
  have hT : ∀ e ∈ T, ∃ (k : ℕ) (U : Finset V), U ⊆ F e ∧ k < 5 ∧
      (k = 0 → TestA F s m #(F e) U) ∧ (k = 1 → TestB F M s m U) ∧ (k = 2 → TestC F M m U) ∧
      (k = 3 → Separated F U M C (t e) ∧ n ^ 1500 ≤ t e ∧ t e < n ^ 2000) ∧
      (k = 4 → Separated F U M C (t e) ∧ n ^ 2000 ≤ t e) := by
    intro e he
    obtain ⟨-, hbal, hpair⟩ := mem_filter.mp he
    rcases h₁ e (t e) (hr e) (hr' e) (fun v hv ↦ ⟨hwmin e v hv, hbal v hv⟩) (fun u hu v hv huv ↦ by
        by_contra! hfar
        exact hpair u hu v hv (mem_filter.mpr ⟨mem_univ _, huv, hfar⟩)) with
      ⟨U, hU, h⟩ | ⟨U, hU, h⟩ | ⟨U, hU, h⟩ | ⟨U, hU, h, ht⟩
    · exact ⟨0, U, hU, by omega, fun _ ↦ h, by simp, by simp, by simp, by simp⟩
    · exact ⟨1, U, hU, by omega, by simp, fun _ ↦ h, by simp, by simp, by simp⟩
    · exact ⟨2, U, hU, by omega, by simp, by simp, fun _ ↦ h, by simp, by simp⟩
    · by_cases ht' : t e < n ^ 2000
      · exact ⟨3, U, hU, by omega, by simp, by simp, by simp, fun _ ↦ ⟨h, ht, ht'⟩, by simp⟩
      · exact ⟨4, U, hU, by omega, by simp, by simp, by simp, by simp, fun _ ↦ ⟨h, not_lt.mp ht'⟩⟩
  choose! k U hU hk hA hB hC hD hH using hT
  have hPsfar : ∀ p ∈ Ps, n ^ 1500 ≤ #(diff F p.1 p.2) := by
    intro p hp
    rw [mem_filter] at hp
    exact hp.2.2
  -- Prune the tests of every class.
  have hprune := fun i ↦ exists_prune (F := F) (T := T.filter (k · = i)) (U := U)
    fun e he ↦ hU e (mem_filter.mp he).1
  choose S hST hcov hfew using hprune
  have hSk : ∀ i, ∀ e ∈ S i, e ∈ T ∧ k e = i := fun i e he ↦ mem_filter.mp (hST i he)
  have hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [disjoint_left]
    intro e hi hj
    exact hij ((hSk i e hi).2.symm.trans (hSk j e hj).2)
  refine ⟨{
    U := U, t := t, Ps := Ps, SA := S 0, SB := S 1, SC := S 2, SD := S 3
    SH := T.filter (k · = 4)
    subset := ?_
    close := fun p hp ↦ (mem_filter.mp hp).2.1
    far := hPsfar
    disjAB := hdisj 0 1 (by omega)
    disjAC := disjoint_union_right.mpr ⟨hdisj 0 2 (by omega), hdisj 0 3 (by omega)⟩
    disjBC := disjoint_union_right.mpr ⟨hdisj 1 2 (by omega), hdisj 1 3 (by omega)⟩
    testA := fun e he ↦ hA e (hSk 0 e he).1 (hSk 0 e he).2
    testB := fun e he ↦ hB e (hSk 1 e he).1 (hSk 1 e he).2
    testC := fun e he ↦ hC e (hSk 2 e he).1 (hSk 2 e he).2
    testD := fun e he ↦ hD e (hSk 3 e he).1 (hSk 3 e he).2
    testH := fun e he ↦ hH e (mem_filter.mp he).1 (mem_filter.mp he).2
    fewA := hfew 0 _ fun e he ↦ (hA e (hSk 0 e he).1 (hSk 0 e he).2).2.1
    fewB := hfew 1 _ fun e he ↦ (hB e (hSk 1 e he).1 (hSk 1 e he).2).1
    fewC := hfew 2 _ fun e he ↦ (hC e (hSk 2 e he).1 (hSk 2 e he).2).1
    fewD := hfew 3 _ fun e he ↦ ?_
    cover := fun e ↦ ?_ }⟩
  · intro e he
    simp only [mem_union] at he
    rcases he with (((he | he) | he) | he) | he
    · exact hU e (hSk 0 e he).1
    · exact hU e (hSk 1 e he).1
    · exact hU e (hSk 2 e he).1
    · exact hU e (hSk 3 e he).1
    · exact hU e (mem_filter.mp he).1
  · obtain ⟨h1, -, h2⟩ := hD e (hSk 3 e he).1 (hSk 3 e he).2
    calc _ ≤ (M + 1) * C * t e := h1.card_sep_le
      _ ≤ (M + 1) * C * n ^ 2000 := Nat.mul_le_mul_left _ h2.le
      _ ≤ n ^ 2001 := mul_pow_le h₂ (by omega)
  · by_cases heT : e ∈ T
    · right; right
      by_cases h4 : k e = 4
      · exact ⟨e, mem_union_right _ (mem_filter.mpr ⟨heT, h4⟩), hU e heT⟩
      obtain ⟨s, hs, h⟩ := hcov (k e) e (mem_filter.mpr ⟨heT, rfl⟩)
      refine ⟨s, mem_union_left _ ?_, h⟩
      have h5 := hk e heT
      simp only [mem_union]
      have : k e = 0 ∨ k e = 1 ∨ k e = 2 ∨ k e = 3 := by omega
      rcases this with h | h | h | h <;> rw [h] at hs <;> tauto
    · simp only [T, mem_filter, mem_univ, true_and, not_and_or] at heT
      push Not at heT
      rcases heT with ⟨v, hv, h⟩ | ⟨u, hu, v, hv, h⟩
      · exact Or.inl ⟨w e, hw e, v, hv, h⟩
      · exact Or.inr (Or.inl ⟨(u, v), h, hu, hv⟩)

/-! ### Lemma 2 for the chosen tests -/

/-- Every edge is in few supports of tests of class A. -/
theorem card_touching_A {n : ℕ} (hn : 2 ≤ n) {S : Finset E} {U : E → Finset V}
    (hS : ∀ v, #{e ∈ S | v ∈ U e} ≤ n ^ 3 + 1) (f : E) (hr0 : 0 < #(F f))
    (hsplit : ∀ e ∈ S, f ∈ sep F (U e) → #(F f) ≤ n ^ 2 * #((U e).filter (· ∈ F f))) :
    #{e ∈ S | f ∈ sep F (U e)} ≤ n ^ 6 := by
  -- The least number of common vertices.
  rcases {e ∈ S | f ∈ sep F (U e)}.eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  obtain ⟨e₀, he₀, hmin⟩ := exists_min_image {e ∈ S | f ∈ sep F (U e)}
    (fun e ↦ #((U e).filter (· ∈ F f))) hne
  set q := #((U e₀).filter (· ∈ F f))
  have h1 := card_touching_le (F := F) (q := q) hS f fun e he hf ↦
    hmin e (mem_filter.mpr ⟨he, hf⟩)
  obtain ⟨he₀, hf₀⟩ := mem_filter.mp he₀
  have h2 : #(F f) ≤ n ^ 2 * q := hsplit e₀ he₀ hf₀
  refine Nat.le_of_mul_le_mul_right (?_ : _ * #(F f) ≤ _ * #(F f)) hr0
  calc _ ≤ #{e ∈ S | f ∈ sep F (U e)} * (n ^ 2 * q) := Nat.mul_le_mul_left _ h2
    _ = n ^ 2 * (#{e ∈ S | f ∈ sep F (U e)} * q) := by ring
    _ ≤ n ^ 2 * (#(F f) * (n ^ 3 + 1)) := Nat.mul_le_mul_left _ h1
    _ = n ^ 2 * (n ^ 3 + 1) * #(F f) := by ring
    _ ≤ n ^ 6 * #(F f) := by
      refine Nat.mul_le_mul_right _ ?_
      calc n ^ 2 * (n ^ 3 + 1) ≤ n ^ 2 * (n ^ 3 * 2) := by
            have : 0 < n ^ 3 := by positivity
            gcongr; omega
        _ ≤ n ^ 2 * (n ^ 3 * n) := by gcongr
        _ = n ^ 6 := by ring

/-- Every edge is in few supports of the chosen tests of class A. -/
theorem Tests.countA {M s C m : ℕ} (X : Tests F M s C m) (hr : ∀ e, (2 ^ m) ^ 20 ≤ #(F e))
    (heq : ∀ e f, #(F e) = #(F f)) (hm : 1 ≤ m) (f : E) :
    #{e ∈ X.SA | f ∈ sep F (X.U e)} ≤ (2 ^ m) ^ 6 :=
  card_touching_A (Nat.pow_le_pow_right two_pos hm) X.fewA f
    (lt_of_lt_of_le (by positivity) (hr f))
    fun e he hf ↦ (heq f e).le.trans ((X.testA e he).2.2.2 f hf)

omit [DecidableEq E] in
/-- The common part of the next three bounds. -/
theorem card_touching_pow [DecidableEq E] {n i : ℕ} (hn : 0 < n) {S : Finset E}
    {U : E → Finset V} (hS : ∀ v, #{e ∈ S | v ∈ U e} ≤ n ^ i + 1) (hr : ∀ e, #(F e) ≤ n ^ 21)
    (f : E) : #{e ∈ S | f ∈ sep F (U e)} ≤ 2 * n ^ (21 + i) := by
  calc _ ≤ #(F f) * (n ^ i + 1) := card_touching_le' hS f
    _ ≤ n ^ 21 * (n ^ i + n ^ i) := by
        have : 0 < n ^ i := by positivity
        gcongr
        · exact hr f
        · omega
    _ = _ := by rw [pow_add]; ring

set_option exponentiation.threshold 2100 in
/-- **Lemma 4** for the chosen tests: the first two sets of undecided edges. -/
theorem exists_undecided (M s C : ℕ) : ∃ m₀, ∀ m ≥ m₀, ∀ {V E : Type} [DecidableEq V] [Fintype V]
    [Fintype E] [DecidableEq E] {F : E → Finset V} (X : Tests F M s C m),
    (∀ e, (2 ^ m) ^ 20 ≤ #(F e)) → (∀ e, #(F e) ≤ (2 ^ m) ^ 21) → (∀ e f, #(F e) = #(F f)) →
    ∃ R₁ : Finset E, ∃ R₂ ⊆ R₁, (∀ e ∈ X.SA ∪ X.SB, #(sep F (X.U e) ∩ R₁) ≤ 1) ∧
      (∀ u v, Spread R₁ (inc F u ∩ inc F v) ((2 ^ m) ^ 1400) (8 * (2 ^ m) ^ 43)) ∧
      (∀ p ∈ X.Ps, Spread R₁ (diff F p.1 p.2) ((2 ^ m) ^ 1400) (8 * (2 ^ m) ^ 43)) ∧
      (∀ e ∈ X.SC, Spread R₁ (sep F (X.U e)) ((2 ^ m) ^ 1400) (8 * (2 ^ m) ^ 43)) ∧
      (∀ u v, Spread R₂ (inc F u ∩ inc F v) ((2 ^ m) ^ 1800) (8 * (2 ^ m) ^ 43)) ∧
      ∀ p ∈ X.Ps, Spread R₂ (diff F p.1 p.2) ((2 ^ m) ^ 1800) (8 * (2 ^ m) ^ 43) := by
  obtain ⟨m₁, h₁⟩ := exists_sparse
  obtain ⟨m₂, h₂⟩ := exists_linear_le 0 (2 * (100 * M * C) + 4)
  refine ⟨max m₁ m₂, fun m hm V E _ _ _ _ F X hr hr' heq ↦ ?_⟩
  classical
  replace h₂ := h₂ m (le_of_max_le_right hm)
  rw [zero_mul, zero_add] at h₂
  have hm1 : 1 ≤ m := by
    by_contra h
    obtain rfl : m = 0 := by omega
    simp at h₂
  have hA := X.countA hr heq hm1
  have hB := card_touching_pow (by positivity) X.fewB hr'
  have hC := card_touching_pow (by positivity) X.fewC hr'
  replace h₁ := @h₁ m (le_of_max_le_left hm) E
  set n := 2 ^ m
  have hn : 0 < n := by positivity
  have hn4 : 4 ≤ n := by omega
  -- Pairs of vertices and pair tests.
  let Z : (V × V) ⊕ (V × V) → Finset E := Sum.elim (fun p ↦ inc F p.1 ∩ inc F p.2)
    fun p ↦ if p ∈ X.Ps then diff F p.1 p.2 else ∅
  have hZ : ∀ f, #{i | f ∈ Z i} ≤ n ^ 43 := by
    intro f
    have hsub : ({i | f ∈ Z i} : Finset ((V × V) ⊕ (V × V))) ⊆
        ((F f ×ˢ F f).disjSum {p ∈ X.Ps | f ∈ diff F p.1 p.2}) := by
      rintro (p | p) hp
      · simpa [Z] using hp
      · by_cases hpP : p ∈ X.Ps
        · simpa [Z, hpP] using hp
        · simp [Z, hpP] at hp
    calc _ ≤ _ := card_le_card hsub
      _ = #(F f) * #(F f) + #{p ∈ X.Ps | f ∈ diff F p.1 p.2} := by
          rw [card_disjSum, card_product]
      _ ≤ n ^ 21 * n ^ 21 + 2 * (100 * M * C * n ^ 21 * n ^ 21) := by
          gcongr
          · exact hr' f
          · exact hr' f
          · exact card_pairs_le hr' X.close f
      _ = (2 * (100 * M * C) + 1) * n ^ 42 := by ring
      _ ≤ n ^ 43 := mul_pow_le (by omega) (by omega)
  let Y : E → Finset E := fun e ↦ if e ∈ X.SA ∪ X.SB then sep F (X.U e) else ∅
  let Z' : ((V × V) ⊕ (V × V)) ⊕ E → Finset E := Sum.elim Z
    fun e ↦ if e ∈ X.SC then sep F (X.U e) else ∅
  have hY1 : ∀ e, #(Y e) ≤ n ^ 401 := by
    intro e
    by_cases he : e ∈ X.SA ∪ X.SB
    · simp only [Y, he, ite_true]
      rcases mem_union.mp he with he | he
      · exact (X.testA e he).2.1.trans (Nat.pow_le_pow_right hn (by omega))
      · have := (X.testB e he).1
        assumption
    · simp only [Y, he, ite_false, card_empty]
      exact Nat.zero_le _
  have hY2 : ∀ f, #{e | f ∈ Y e} ≤ n ^ 423 := by
    intro f
    have hsub : ({e | f ∈ Y e} : Finset E) ⊆
        {e ∈ X.SA | f ∈ sep F (X.U e)} ∪ {e ∈ X.SB | f ∈ sep F (X.U e)} := by
      intro e he
      by_cases h : e ∈ X.SA ∪ X.SB
      · have : f ∈ sep F (X.U e) := by
          simpa only [mem_filter, mem_univ, true_and, Y, h, ite_true] using he
        rw [mem_union, mem_filter, mem_filter]
        rcases mem_union.mp h with h | h
        · exact Or.inl ⟨h, this⟩
        · exact Or.inr ⟨h, this⟩
      · simp only [mem_filter, Y, h, ite_false, notMem_empty, and_false] at he
    calc _ ≤ _ := (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ n ^ 6 + 2 * n ^ (21 + 401) := add_le_add (hA f) (hB f)
      _ ≤ n ^ 422 + 2 * n ^ 422 := by gcongr; omega
      _ = 3 * n ^ 422 := by ring
      _ ≤ n ^ 423 := mul_pow_le (by omega) (by omega)
  have hZ' : ∀ f, #{i | f ∈ Z' i} ≤ n ^ 3000 := by
    intro f
    have hsub : ({i | f ∈ Z' i} : Finset (((V × V) ⊕ (V × V)) ⊕ E)) ⊆
        (({i | f ∈ Z i} : Finset ((V × V) ⊕ (V × V))).disjSum
          {e ∈ X.SC | f ∈ sep F (X.U e)}) := by
      rintro (i | e) he
      · simpa [Z'] using he
      · by_cases h : e ∈ X.SC
        · simpa [Z', h] using he
        · simp [Z', h] at he
    calc _ ≤ _ := card_le_card hsub
      _ = _ := card_disjSum _ _
      _ ≤ n ^ 43 + 2 * n ^ (21 + 1501) := add_le_add (hZ f) (hC f)
      _ ≤ n ^ 1522 + 2 * n ^ 1522 := by gcongr; omega
      _ = 3 * n ^ 1522 := by ring
      _ ≤ n ^ 3000 := mul_pow_le (by omega) (by omega)
  obtain ⟨R₁, hY, hR₁⟩ := @h₁ E (((V × V) ⊕ (V × V)) ⊕ E) _ _ _ _ Y Z' hY1 hY2 hZ'
  have h8 : 4 * n ≤ 8 * n ^ 43 := by
    calc 4 * n = 4 * n ^ 1 := by rw [pow_one]
      _ ≤ 8 * n ^ 43 := by gcongr <;> omega
  have hR₁' : ∀ i, Spread R₁ (Z i) (n ^ 1400) (8 * n ^ 43) := fun i ↦ (hR₁ (Sum.inl i)).mono h8
  obtain ⟨R₂, hR₂, hR₂'⟩ := exists_thin R₁ Z (n ^ 43) (n ^ 1400) (n ^ 400)
    (by
      calc 2 ≤ n := by omega
        _ = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 400 := Nat.pow_le_pow_right hn (by omega)) hZ hR₁'
  rw [← pow_add] at hR₂'
  refine ⟨R₁, R₂, hR₂, fun e he ↦ ?_, fun u v ↦ hR₁' (Sum.inl (u, v)), fun p hp ↦ ?_,
    fun e he ↦ ?_, fun u v ↦ hR₂' (Sum.inl (u, v)), fun p hp ↦ ?_⟩
  · have := hY e
    simpa only [Y, he, ite_true] using this
  · have := hR₁' (Sum.inr p)
    simpa only [Z, Sum.elim_inr, hp, ite_true] using this
  · have := (hR₁ (Sum.inr e)).mono h8
    simpa only [Z', Sum.elim_inr, he, ite_true] using this
  · have := hR₂' (Sum.inr p)
    simpa only [Z, Sum.elim_inr, hp, ite_true] using this

/-- The later stages: all separated tests of large degree pass, and we do not spoil any property
`P` that holds regardless of the labels on `R₂`. -/
theorem exists_late_stages (M s C : ℕ) (hM : 250 ≤ M) (Λ : ℝ) : ∃ m₀, ∀ m ≥ m₀, ∀ {V E : Type}
    [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] {F : E → Finset V}
    (X : Tests F M s C m) (a b : E → ℝ) (δ : ℝ) (R₂ : Finset E) (ω₂ : E → Bool)
    (P : (E → Bool) → Prop),
    (∀ e, #(F e) ≤ (2 ^ m) ^ 21) → 0 < δ → (∀ f, δ ≤ b f - a f) → (∀ f, b f - a f ≤ Λ * δ) →
    (∀ u v, Spread R₂ (inc F u ∩ inc F v) ((2 ^ m) ^ 1800) (8 * (2 ^ m) ^ 43)) →
    (∀ ω' : E → Bool, (∀ f ∉ R₂, ω' f = ω₂ f) → P ω') →
    ∃ ω, P ω ∧ ∀ e ∈ X.SH, ¬ Mono F a b 0 (X.U e) ω := by
  obtain ⟨m₁, h₁⟩ := stage_step M C hM Λ
  refine ⟨max m₁ 1, fun m hm V E _ _ _ _ F X a b δ R₂ ω₂ P hr hδ hgap hgap' hspread hP ↦ ?_⟩
  replace h₁ := @h₁ m (le_of_max_le_left hm)
  have hm1 : 1 ≤ m := le_of_max_le_right hm
  have hSH := X.testH
  have hsubset : ∀ e ∈ X.SH, X.U e ⊆ F e := fun e he ↦ X.subset e (mem_union_right _ he)
  set n := 2 ^ m
  have hn : 2 ≤ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ n := Nat.pow_le_pow_right two_pos hm1
  let τ : ℕ → ℕ := fun i ↦ n ^ (100 * 2 ^ i)
  have hτ : ∀ i, n ^ 100 ≤ τ i := fun i ↦
    Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have hτs : ∀ i, τ (i + 1) = τ i ^ 2 := by
    intro i
    simp only [τ]
    rw [← pow_mul n]
    congr 1
    ring
  have key : ∀ i, ∃ (R : Finset E) (ω : E → Bool),
      (∀ u v, Spread R (inc F u ∩ inc F v) (τ i ^ 18) (8 * n ^ 43)) ∧
      ∀ ω' : E → Bool, (∀ f ∉ R, ω' f = ω f) →
        P ω' ∧ ∀ e ∈ X.SH, X.t e < τ i ^ 20 → ¬ Mono F a b 0 (X.U e) ω' := by
    intro i
    induction i with
    | zero =>
      have h18 : τ 0 ^ 18 = n ^ 1800 := by simp only [τ]; rw [← pow_mul n]; rfl
      have h20 : τ 0 ^ 20 = n ^ 2000 := by simp only [τ]; rw [← pow_mul n]; rfl
      refine ⟨R₂, ω₂, fun u v ↦ h18 ▸ hspread u v, fun ω' h ↦ ⟨hP ω' h, fun e he ht ↦ ?_⟩⟩
      rw [h20] at ht
      exact absurd (hSH e he).2 (not_le.mpr ht)
    | succ i ih =>
      obtain ⟨R, ω, hR, hω⟩ := ih
      have hcount : ∀ f, #{p : V × V | f ∈ inc F p.1 ∩ inc F p.2} ≤ n ^ 43 := by
        intro f
        have : ({p : V × V | f ∈ inc F p.1 ∩ inc F p.2} : Finset (V × V)) = F f ×ˢ F f := by
          ext p; simp
        rw [this, card_product]
        calc _ ≤ n ^ 21 * n ^ 21 := Nat.mul_le_mul (hr f) (hr f)
          _ = n ^ 42 := (pow_add _ _ _).symm
          _ ≤ n ^ 43 := Nat.pow_le_pow_right (by omega) (by omega)
      have h2τ : 2 ≤ τ i ^ 18 := by
        calc 2 ≤ n ^ 1 := by rwa [pow_one]
          _ ≤ n ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ τ i := hτ i
          _ = τ i ^ 1 := (pow_one _).symm
          _ ≤ τ i ^ 18 := Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity) (hτ i)) (by omega)
      obtain ⟨R', hR', hspr⟩ := exists_thin R (fun p : V × V ↦ inc F p.1 ∩ inc F p.2) (n ^ 43)
        (τ i ^ 18) (τ i ^ 18) h2τ hcount fun p ↦ hR p.1 p.2
      have h36 : τ i ^ 18 * τ i ^ 18 = τ i ^ 36 := (pow_add _ _ _).symm
      rw [h36] at hspr
      have hsq18 : τ (i + 1) ^ 18 = τ i ^ 36 := by rw [hτs, ← pow_mul (τ i)]
      have hsq20 : τ (i + 1) ^ 20 = τ i ^ 40 := by rw [hτs, ← pow_mul (τ i)]
      obtain ⟨ω₁, hω₁, hpass⟩ := h₁ (τ i) (hτ i) a b 0 δ
        (X.SH.filter fun e ↦ τ i ^ 20 ≤ X.t e ∧ X.t e < τ i ^ 40) X.U X.t R R' ω hr hδ hgap hgap'
        (fun e he ↦ by
          obtain ⟨he, h1, h2⟩ := mem_filter.mp he
          exact ⟨hsubset e he, (hSH e he).1, h1, h2⟩)
        hR' hR fun u v ↦ hspr (u, v)
      refine ⟨R', ω₁, fun u v ↦ hsq18 ▸ hspr (u, v), fun ω' hω' ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hω ω' fun f hf ↦ (hω' f fun h ↦ hf (hR' h)).trans (hω₁ f hf)
      refine ⟨h1, fun e he ht ↦ ?_⟩
      by_cases hlt : X.t e < τ i ^ 20
      · exact h2 e he hlt
      · exact hpass ω' hω' e (mem_filter.mpr ⟨he, not_lt.mp hlt, hsq20 ▸ ht⟩)
  obtain ⟨R, ω, -, hω⟩ := key (∑ e, X.t e)
  obtain ⟨h1, h2⟩ := hω ω fun _ _ ↦ rfl
  refine ⟨ω, h1, fun e he ↦ h2 e he ?_⟩
  set i := ∑ e, X.t e
  calc X.t e ≤ i := single_le_sum (f := X.t) (fun _ _ ↦ Nat.zero_le _) (mem_univ e)
    _ < 2 ^ i := Nat.lt_two_pow_self
    _ ≤ 100 * 2 ^ i := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ 2 ^ (100 * 2 ^ i) := Nat.lt_two_pow_self.le
    _ ≤ τ i := Nat.pow_le_pow_left hn _
    _ = τ i ^ 1 := (pow_one _).symm
    _ ≤ τ i ^ 20 := Nat.pow_le_pow_right (lt_of_lt_of_le (by positivity) (hτ i)) (by omega)

set_option exponentiation.threshold 2100 in
/-- The large blocks of the tests of classes C and D, and the bounds for their undecided edges. -/
theorem Tests.large_blocks {M s C m : ℕ} (X : Tests F M s C m) {R₁ : Finset E}
    (hn : (M + 1) * (4 * C + 8) + 12 ≤ 2 ^ m)
    (hinc : ∀ u v, Spread R₁ (inc F u ∩ inc F v) ((2 ^ m) ^ 1400) (8 * (2 ^ m) ^ 43))
    (hsep : ∀ e ∈ X.SC, Spread R₁ (sep F (X.U e)) ((2 ^ m) ^ 1400) (8 * (2 ^ m) ^ 43)) :
    ∀ g ∈ X.SC ∪ X.SD, ∃ h J : ℕ, Nonempty (BlockTest F (X.U g) M (h * (2 ^ m) ^ 25)) ∧
      #(sep F (X.U g) ∩ R₁) ≤ J ∧ (J + 1) ^ 2 * (2 ^ m) ^ 2 ≤ h ∧ h ≤ (2 ^ m) ^ 1400 := by
  have hC := X.testC
  have hD := X.testD
  set n := 2 ^ m
  have h12 : 12 ≤ n := by omega
  have hcD : (M + 1) * (4 * C + 8) ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hsq : ∀ i j, 2 * i + 3 ≤ j → (n ^ i + 1) ^ 2 * n ^ 2 ≤ n ^ j := by
    intro i j hij
    have h1 : 1 ≤ n ^ i := Nat.one_le_pow _ _ hn0
    calc (n ^ i + 1) ^ 2 * n ^ 2 ≤ (n ^ i + n ^ i) ^ 2 * n ^ 2 := by gcongr
      _ = 4 * n ^ (2 * i + 2) := by ring
      _ ≤ n ^ j := mul_pow_le (by omega) (by omega)
  intro g hg
  rcases mem_union.mp hg with hg | hg
  · obtain ⟨h1, h2⟩ := hC g hg
    refine ⟨n ^ 375, n ^ 102, ?_, ?_, hsq 102 375 (by omega),
      Nat.pow_le_pow_right hn0 (by omega)⟩
    · rwa [← pow_add]
    · refine ((hsep g hg).card_le (y := n ^ 101) (by positivity) ?_).trans ?_
      · rwa [← pow_add]
      · calc 4 * n ^ 101 + 8 * n ^ 43 ≤ 4 * n ^ 101 + 8 * n ^ 101 := by gcongr; omega
          _ = 12 * n ^ 101 := by ring
          _ ≤ n ^ 102 := mul_pow_le h12 (by omega)
  · obtain ⟨h1, h2, h3⟩ := hD g hg
    refine ⟨n ^ 1400, n ^ 601, ?_, ?_, hsq 601 1400 (by omega), le_rfl⟩
    · rw [← pow_add]
      obtain ⟨T, -⟩ := h1.exists_blockTest (h := n ^ (1400 + 25))
        ((mul_pow_le (by omega : 2 ≤ n) (by omega)).trans h2)
      exact ⟨T⟩
    · have hsub : sep F (X.U g) ∩ R₁ ⊆ (X.U g).biUnion fun u ↦ (inc F u ∩ inc F u) ∩ R₁ := by
        intro f hf
        obtain ⟨hf, hfR⟩ := mem_inter.mp hf
        obtain ⟨u, hu, hfu⟩ := mem_biUnion.mp (h1.sep_subset hf)
        exact mem_biUnion.mpr ⟨u, hu, mem_inter.mpr ⟨mem_inter.mpr ⟨hfu, hfu⟩, hfR⟩⟩
      calc _ ≤ _ := card_le_card hsub
        _ ≤ ∑ u ∈ X.U g, #((inc F u ∩ inc F u) ∩ R₁) := card_biUnion_le
        _ ≤ #(X.U g) * (4 * (C * n ^ 600) + 8 * n ^ 43) := by
            refine sum_le_card_nsmul _ _ _ fun u hu ↦ (hinc u u).card_le (by positivity) ?_
            rw [inter_self]
            calc #(inc F u) ≤ C * X.t g := h1.inc_le u hu
              _ ≤ C * n ^ (1400 + 600) := Nat.mul_le_mul_left _ h3.le
              _ = n ^ 1400 * (C * n ^ 600) := by rw [pow_add]; ring
        _ ≤ (M + 1) * (4 * (C * n ^ 600) + 8 * n ^ 600) := by
            rw [h1.card]
            gcongr; omega
        _ = (M + 1) * (4 * C + 8) * n ^ 600 := by ring
        _ ≤ n ^ 601 := mul_pow_le hcD (by omega)

set_option exponentiation.threshold 2100 in
/-- **Theorem 2** for a family of edges. -/
theorem exists_labeling (C : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ r₀, ∀ r ≥ r₀, ∀ {V E : Type}
    [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] {F : E → Finset V} (a b : E → ℝ),
    (∀ e, #(F e) = r) →
    (∀ e, ∀ u ∈ F e, ∀ v ∈ F e, (∀ f, u ∈ F f ↔ v ∈ F f) → u = v) →
    (∀ f, 1 ≤ a f ∧ a f + δ ≤ b f ∧ b f ≤ C) →
    ∃ ω : E → Bool, ∀ e, ¬ Mono F a b 0 (F e) ω := by
  -- The constants of the proof.
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℕ, 2023 ≤ κ₀ := ⟨_, le_rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, κ₀ + 1401 ≤ s := ⟨_, le_rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, 2 * s + 2 ≤ M := ⟨_, le_rfl⟩
  obtain ⟨m₁, h₁⟩ := exists_tests M s C
  obtain ⟨m₂, h₂⟩ := exists_undecided M s C
  obtain ⟨m₃, h₃⟩ := first_stage M s κ₀ hM hs (C / δ)
  obtain ⟨m₄, h₄⟩ := pair_stage (C / δ)
  obtain ⟨m₅, h₅⟩ := exists_late_stages M s C (by omega) (C / δ)
  obtain ⟨m₆, h₆⟩ := exists_linear_le 0 ((M + 1) * (4 * C + 8) + 12)
  obtain ⟨m₇, h₇⟩ := exists_linear_le 0 (2 * (100 * M * C))
  obtain ⟨r₀, hr₀⟩ := exists_power (m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇)
  refine ⟨r₀, fun r hr V E _ _ _ _ F a b hF twin hab ↦ ?_⟩
  obtain ⟨m, hm, hlo, hhi⟩ := hr₀ r hr
  have hlo' : ∀ e, (2 ^ m) ^ 20 ≤ #(F e) := fun e ↦ (hF e).symm ▸ hlo
  have hhi' : ∀ e, #(F e) ≤ (2 ^ m) ^ 21 := fun e ↦ (hF e).symm ▸ hhi
  have heq : ∀ e f, #(F e) = #(F f) := fun e f ↦ (hF e).trans (hF f).symm
  have hgap : ∀ f, δ ≤ b f - a f := fun f ↦ by linarith [(hab f).2.1]
  have hgap' : ∀ f, b f - a f ≤ C / δ * δ := fun f ↦ by
    rw [div_mul_cancel₀ _ hδ.ne']; linarith [(hab f).1, (hab f).2.2]
  obtain ⟨X⟩ := h₁ m (by omega) hlo' hhi'
  obtain ⟨R₁, R₂, hR, hAB, hinc₁, hdiff₁, hsep₁, hinc₂, hdiff₂⟩ :=
    h₂ m (by omega) X hlo' hhi' heq
  replace h₆ := h₆ m (by omega)
  rw [zero_mul, zero_add] at h₆
  replace h₇ := h₇ m (by omega)
  rw [zero_mul, zero_add] at h₇
  have hn12 : 12 ≤ 2 ^ m := by omega
  have hm1 : 1 ≤ m := by
    by_contra h
    obtain rfl : m = 0 := by omega
    simp at hn12
  have hlarge := X.large_blocks h₆ hinc₁ hsep₁
  have hn0 : 0 < 2 ^ m := by positivity
  -- Stage 1.
  have hcount : ∀ f, #{g ∈ X.SB ∪ (X.SC ∪ X.SD) | f ∈ sep F (X.U g)} ≤ (2 ^ m) ^ κ₀ := by
    intro f
    have hB := card_touching_pow hn0 X.fewB hhi' f
    have hC := card_touching_pow hn0 X.fewC hhi' f
    have hD := card_touching_pow hn0 X.fewD hhi' f
    set n := 2 ^ m
    rw [filter_union, filter_union]
    calc _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
      _ ≤ 2 * n ^ (21 + 401) + (2 * n ^ (21 + 1501) + 2 * n ^ (21 + 2001)) :=
          add_le_add hB (add_le_add hC hD)
      _ ≤ 2 * n ^ 2022 + (2 * n ^ 2022 + 2 * n ^ 2022) := by
          have h1 : n ^ (21 + 401) ≤ n ^ 2022 := Nat.pow_le_pow_right hn0 (by omega)
          have h2 : n ^ (21 + 1501) ≤ n ^ 2022 := Nat.pow_le_pow_right hn0 (by omega)
          have h3 : n ^ (21 + 2001) ≤ n ^ 2022 := Nat.pow_le_pow_right hn0 (by omega)
          omega
      _ = 6 * n ^ 2022 := by ring
      _ ≤ n ^ κ₀ := mul_pow_le (by omega) (by omega)
  obtain ⟨ω₁, hω₁⟩ := h₃ m (by omega) a b 0 δ R₁ X.U X.SA X.SB (X.SC ∪ X.SD) hδ hgap
    (fun f _ ↦ hgap' f) X.disjAB X.disjAC X.disjBC
    (fun g hg u hu v hv ↦ twin g u (X.subset g (by simp [hg]) hu) v (X.subset g (by simp [hg]) hv))
    (fun g hg ↦ (X.testA g hg).1) (fun g hg ↦ (X.testA g hg).2.1)
    (fun g hg ↦ (X.testA g hg).2.2.1) hAB (fun g hg ↦ (X.testB g hg).2) hlarge
    (X.countA hlo' heq hm1) hcount
  -- Stage 2.
  obtain ⟨ω₂, hω₂, hpass₂⟩ := h₄ m (by omega) a b 0 δ X.Ps R₁ R₂ ω₁ hhi' hδ hgap hgap' X.far
    (fun f ↦ by
      refine (card_pairs_le hhi' X.close f).trans ?_
      calc _ = 2 * (100 * M * C) * (2 ^ m) ^ 42 := by ring
        _ ≤ (2 ^ m) ^ 43 := mul_pow_le h₇ (by omega)) hR hdiff₁ hdiff₂
  -- The later stages.
  obtain ⟨ω, ⟨hpairs, hfirst⟩, hhigh⟩ := h₅ m (by omega) X a b δ R₂ ω₂
    (fun ω' ↦ (∀ p ∈ X.Ps, vsum F a b 0 ω' p.1 ≠ vsum F a b 0 ω' p.2) ∧
      ∀ g ∈ X.SA ∪ X.SB ∪ (X.SC ∪ X.SD), ¬ Mono F a b 0 (X.U g) ω')
    hhi' hδ hgap hgap' hinc₂ fun ω' hω' ↦ ⟨hpass₂ ω' hω', hω₁ ω' fun f hf ↦
      (hω' f fun h ↦ hf (hR h)).trans (hω₂ f hf)⟩
  refine ⟨ω, fun e hmono ↦ ?_⟩
  rcases X.cover e with ⟨u, hu, v, hv, huv⟩ | ⟨p, hp, h1, h2⟩ | ⟨g, hg, hU⟩
  · have hab' : ∀ f, 1 ≤ a f ∧ a f ≤ b f ∧ b f ≤ C := fun f ↦
      ⟨(hab f).1, by linarith [(hab f).2.1], (hab f).2.2⟩
    have h1 := (vsum_bounds (F := F) hab' ω v).1
    have h2 := (vsum_bounds (F := F) hab' ω u).2
    rw [hmono u hu v hv] at h2
    have : (C : ℝ) * #(inc F u) < #(inc F v) := by exact_mod_cast huv
    linarith
  · exact hpairs p hp (hmono _ h1 _ h2)
  · rcases mem_union.mp hg with hg | hg
    · refine hfirst g ?_ (hmono.anti hU)
      simp only [mem_union] at hg ⊢
      tauto
    · exact hhigh g hg (hmono.anti hU)

end LittleGrasshopper.TwinFreeWeighting
