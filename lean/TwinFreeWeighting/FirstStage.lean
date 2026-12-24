/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.Anti
import TwoWeight.LargeProb
import TwoWeight.LargeClosure

/-!
# The first stage

Lemma 5 of Note 0013: one labeling of the edges outside `Q` passes all first-stage tests,
regardless of the labels on `Q`. The tests in `SA` have small rank and small supports, the tests in
`SB` have large rank or blocks of size `n`, and the tests in `SC` (classes C and D) have large
blocks and many undecided edges. This is an instance of the conditional local lemma
`TwoWeight.Large.System`, in which the tests in `SA` are low for those in `SC`.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

/-! ### Certificates -/

/-- The data that a test contributes to the constraint system. -/
structure Cert (E : Type) where
  /-- The reserved edges. -/
  R : Finset E
  /-- The blocks of reserved edges. -/
  blocks : Finset (Finset E)
  /-- The size of every block. -/
  h : ℕ
  /-- The number of fair edges per block that makes failure unlikely. -/
  k : ℕ
  /-- The closures of the reserved edges. -/
  clos : E → Finset E
  /-- The tests that may touch reserved edges. -/
  low : E → Bool
  /-- The anticoncentration bound. -/
  p : ℝ
  /-- The weight of the low tests touching one reserved edge. -/
  ρ : ℝ
  /-- The size of the test. -/
  t : ℕ

instance (E : Type) : Nonempty (Cert E) := ⟨⟨∅, ∅, 0, 0, fun _ ↦ ∅, fun _ ↦ false, 0, 0, 0⟩⟩

section System

variable {E : Type} [Fintype E] [DecidableEq E]

/-- The conditions on the certificate of the test `e`. The low tests belong to `SA`. -/
structure Cert.OK (C SA : Finset E) (W : E → Finset E) (q : E → ℝ)
    (bad : E → Finset (E → Bool)) (e : E) (d : Cert E) : Prop where
  block_sub : ∀ b ∈ d.blocks, b ⊆ d.R
  card_block : ∀ b ∈ d.blocks, #b = d.h
  k_le : d.k ≤ d.h
  mem_clos : ∀ f ∈ d.R, f ∈ d.clos f
  clos_disj : ∀ f ∈ d.R, ∀ f' ∈ d.R, f ≠ f' → Disjoint (d.clos f) (d.clos f')
  low_mem : ∀ g, d.low g → g ∈ SA
  low_sub : ∀ g ∈ SA, d.low g → ∀ f ∈ d.R, f ∈ W g → W g ⊆ d.clos f
  low_t : ∀ g, d.low g → d.h + 1 - d.k < d.t
  t_pos : 1 ≤ d.t
  small : e ∈ SA → d.t = 1 ∧ ∀ f ∈ d.R, d.clos f ⊆ W e
  drop : ∑ g ∈ C with d.low g = false ∧ ¬ Disjoint (W g) d.R, q g ≤ 1 / 2
  wit : ∀ f ∈ d.R, ∑ g ∈ C with d.low g ∧ f ∈ W g, q g ≤ d.ρ
  ρ_nonneg : 0 ≤ d.ρ
  p_nonneg : 0 ≤ d.p
  anti : ∀ (ω : E → Bool) (𝒜 : E → Finset Bool), (∀ i ∉ d.R, 𝒜 i = {ω i}) →
    (∀ i, (𝒜 i).Nonempty) → (∀ b ∈ d.blocks, d.k ≤ #(b.filter fun f ↦ 𝒜 f = univ)) →
    (#((Fintype.piFinset 𝒜).filter (· ∈ bad e)) : ℝ) ≤ d.p * #(Fintype.piFinset 𝒜)
  numeric : 2 * (d.p + #d.blocks * (d.h.choose (d.h + 1 - d.k) : ℝ) *
    d.ρ ^ (d.h + 1 - d.k)) ≤ q e

/-- Tests with certificates can all be passed. -/
theorem exists_avoiding_of_cert (C SA : Finset E) (W : E → Finset E) (q : E → ℝ)
    (bad : E → Finset (E → Bool)) (hSA : SA ⊆ C)
    (hbad : ∀ g ∈ C, ∀ ω ω' : E → Bool, (∀ i ∈ W g, ω i = ω' i) → (ω ∈ bad g ↔ ω' ∈ bad g))
    (hq0 : ∀ g ∈ C, 0 ≤ q g) (hq1 : ∀ g ∈ C, q g < 1)
    (cert : ∀ e ∈ C, ∃ d : Cert E, d.OK C SA W q bad e) :
    ∃ ω : E → Bool, ∀ g ∈ C, ω ∉ bad g := by
  choose! d hd using cert
  let D : E → Finset E := fun e ↦ W e ∪ (d e).R.biUnion (d e).clos
  have hDA : ∀ g ∈ SA, D g = W g := by
    intro g hg
    refine union_eq_left.mpr (biUnion_subset.mpr fun f hf ↦ ?_)
    exact ((hd g (hSA hg)).small hg).2 f hf
  let X : Large.System E E :=
    { C := C
      W := W
      D := D
      t := fun e ↦ (d e).t
      q := q
      bad := bad
      R := fun e ↦ (d e).R
      blocks := fun e ↦ (d e).blocks
      h := fun e ↦ (d e).h
      k := fun e ↦ (d e).k
      clos := fun e ↦ (d e).clos
      low := fun e ↦ (d e).low
      p := fun e ↦ (d e).p
      ρ := fun e ↦ (d e).ρ
      bad_dep := hbad
      W_sub := fun g _ ↦ subset_union_left
      t_pos := fun g hg ↦ (hd g hg).t_pos
      q_nonneg := hq0
      q_lt := hq1
      block_sub := fun e he ↦ (hd e he).block_sub
      card_block := fun e he ↦ (hd e he).card_block
      k_le := fun e he ↦ (hd e he).k_le
      mem_clos := fun e he ↦ (hd e he).mem_clos
      clos_sub := fun e _ f hf ↦
        (subset_biUnion_of_mem (d e).clos hf).trans subset_union_right
      clos_disj := fun e he ↦ (hd e he).clos_disj
      low_sub := fun e he g _ hlow f hf hfg ↦ by
        have hg := (hd e he).low_mem g hlow
        rw [hDA g hg]
        exact (hd e he).low_sub g hg hlow f hf hfg
      low_t := fun e he g hgC hlow ↦ by
        have hg := (hd e he).low_mem g hlow
        rw [((hd g hgC).small hg).1, mul_one]
        exact (hd e he).low_t g hlow
      drop := fun e he ↦ (hd e he).drop
      wit := fun e he ↦ (hd e he).wit
      ρ_nonneg := fun e he ↦ (hd e he).ρ_nonneg
      p_nonneg := fun e he ↦ (hd e he).p_nonneg
      anti := fun e he ↦ (hd e he).anti
      numeric := fun e he ↦ (hd e he).numeric }
  exact X.exists_avoiding

omit [Fintype E] in
/-- The tests that touch `R` have small total weight. -/
theorem sum_touching_le (C : Finset E) (W : E → Finset E) (q : E → ℝ) (R : Finset E) {ρ : ℝ}
    (hq0 : ∀ g ∈ C, 0 ≤ q g) (hρ : ∀ f, ∑ g ∈ C with f ∈ W g, q g ≤ ρ) :
    ∑ g ∈ C with ¬ Disjoint (W g) R, q g ≤ #R * ρ := by
  calc ∑ g ∈ C with ¬ Disjoint (W g) R, q g
      ≤ ∑ g ∈ C with ¬ Disjoint (W g) R, ∑ f ∈ R, if f ∈ W g then q g else 0 := by
        refine sum_le_sum fun g hg ↦ ?_
        obtain ⟨hgC, hg⟩ := mem_filter.mp hg
        obtain ⟨f, hfW, hfR⟩ := not_disjoint_iff.mp hg
        calc q g = if f ∈ W g then q g else 0 := by simp [hfW]
          _ ≤ _ := single_le_sum (f := fun f ↦ if f ∈ W g then q g else 0)
            (fun f _ ↦ by split_ifs <;> simp [hq0 g hgC]) hfR
    _ ≤ ∑ g ∈ C, ∑ f ∈ R, if f ∈ W g then q g else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun g hg _ ↦
          sum_nonneg fun f _ ↦ by split_ifs <;> simp [hq0 g hg]
    _ = ∑ f ∈ R, ∑ g ∈ C with f ∈ W g, q g := by
        rw [sum_comm]
        exact sum_congr rfl fun f _ ↦ (sum_filter _ _).symm
    _ ≤ ∑ _f ∈ R, ρ := sum_le_sum fun f _ ↦ hρ f
    _ = #R * ρ := by rw [sum_const, nsmul_eq_mul]

omit [Fintype E] in
/-- A bound for the total weight of the tests at one edge. -/
theorem sum_weight_le (S : Finset E) (W : E → Finset E) (q : E → ℝ) (f : E) {N : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (hN : #{g ∈ S | f ∈ W g} ≤ N) (hq : ∀ g ∈ S, q g ≤ β) :
    ∑ g ∈ S with f ∈ W g, q g ≤ N * β := by
  calc ∑ g ∈ S with f ∈ W g, q g ≤ ∑ _g ∈ S with f ∈ W _g, β :=
        sum_le_sum fun g hg ↦ hq g (mem_filter.mp hg).1
    _ = #{g ∈ S | f ∈ W g} * β := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hN) hβ

end System

/-! ### Numerical bounds -/

/-- If `x ^ 2 ≤ c / n` with a constant `c`, then `x ^ M` is much smaller than `n ^ (-s)`. -/
theorem exists_pow_small (c : ℝ) {M s : ℕ} (hM : 2 * s + 2 ≤ M) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ c / n → 4 * x ^ M ≤ 1 / (n : ℝ) ^ s := by
  refine ⟨⌈|c|⌉₊ + ⌈4 * |c| ^ (s + 1)⌉₊ + 1, fun n hn x hx hxc ↦ ?_⟩
  have h1 : |c| ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have h2 : 4 * |c| ^ (s + 1) ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hxc' : x ^ 2 ≤ |c| / n :=
    hxc.trans (div_le_div_of_nonneg_right (le_abs_self c) hn0.le)
  have hx1 : x ≤ 1 := by
    have : x ^ 2 ≤ 1 := hxc'.trans ((div_le_one hn0).mpr h1)
    nlinarith
  calc 4 * x ^ M ≤ 4 * x ^ (2 * (s + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hx1 (by omega)) (by norm_num)
    _ = 4 * (x ^ 2) ^ (s + 1) := by rw [pow_mul]
    _ ≤ 4 * (|c| / n) ^ (s + 1) := by gcongr
    _ = 4 * |c| ^ (s + 1) / ((n : ℝ) ^ s * n) := by rw [div_pow, pow_succ (n : ℝ)]; ring
    _ ≤ n / ((n : ℝ) ^ s * n) := by gcongr
    _ = 1 / (n : ℝ) ^ s := by field_simp

/-- It is very unlikely that half of the reserved edges of a large block are forced. -/
theorem forced_small {M s n h j : ℕ} (hn : 32 ≤ n) (hMn : 4 * M ≤ n) (hj : s + 1 ≤ j)
    (hh : h ≤ 2 * j) : 4 * (M * (h.choose j : ℝ) * (8 / (n : ℝ) ^ 13) ^ j) ≤ 1 / (n : ℝ) ^ s := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h1 : (h.choose j : ℝ) ≤ 4 ^ j := by
    calc (h.choose j : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.choose_le_two_pow h j)
      _ ≤ ((2 ^ (2 * j) : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.pow_le_pow_right two_pos hh)
      _ = 4 ^ j := by rw [pow_mul]; norm_num
  have h2 : 4 * (8 / (n : ℝ) ^ 13) ≤ 1 / n := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hn0]
    have h32 : (32 : ℝ) ≤ n := by exact_mod_cast hn
    calc 4 * 8 * (n : ℝ) ≤ n * n := by nlinarith
      _ = (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 13 := pow_le_pow_right₀ hn1 (by norm_num)
      _ = 1 * (n : ℝ) ^ 13 := by ring
  have hMn' : 4 * (M : ℝ) ≤ n := by exact_mod_cast hMn
  calc 4 * (M * (h.choose j : ℝ) * (8 / (n : ℝ) ^ 13) ^ j)
      ≤ 4 * (M * 4 ^ j * (8 / (n : ℝ) ^ 13) ^ j) := by gcongr
    _ = 4 * M * (4 * (8 / (n : ℝ) ^ 13)) ^ j := by rw [mul_pow]; ring
    _ ≤ n * (1 / n) ^ j := by gcongr
    _ ≤ n * (1 / n) ^ (s + 1) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) ?_ hj) hn0.le
        exact (div_le_one hn0).mpr hn1
    _ = 1 / (n : ℝ) ^ s := by rw [pow_succ, one_div_pow]; field_simp

/-! ### Certificates for the three kinds of tests -/

section Kinds

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {F : E → Finset V}
  {a b : E → ℝ} {c : V → ℝ} {Q : Finset E} {U : E → Finset V} {C SA : Finset E} {q : E → ℝ} {e : E}

/-- A test with many independent columns. -/
theorem rank_cert (hab : ∀ f, a f < b f) {P : Finset E}
    (hP : LinearIndepOn ℝ (col F (U e)) (P : Set E)) (hPQ : Disjoint P Q)
    (hQ : #(sep F (U e) ∩ Q) ≤ 1)
    (hdrop : ∑ g ∈ C with ¬ Disjoint (sep F (U g) \ Q) P, q g ≤ 1 / 2)
    (hq : 4 / 2 ^ #P ≤ q e) :
    ∃ d : Cert E, d.OK C SA (fun g ↦ sep F (U g) \ Q) q
      (fun g ↦ bad F a b c Qᶜ Q (fun _ ↦ false) (U g)) e := by
  refine ⟨⟨P, {P}, #P, #P, fun f ↦ {f}, fun _ ↦ false, 2 / 2 ^ #P, 0, 1⟩, ?_⟩
  constructor <;> dsimp only
  · simp
  · simp
  · exact le_rfl
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact le_rfl
  · refine fun _ ↦ ⟨rfl, fun f hf ↦ singleton_subset_iff.mpr (mem_sdiff.mpr
      ⟨mem_sep_of_col_ne_zero (hP.ne_zero hf), disjoint_left.mp hPQ hf⟩)⟩
  · simpa using hdrop
  · simp
  · exact le_rfl
  · positivity
  · intro ω 𝒜 h𝒜 _ hk
    have hk := hk P (mem_singleton_self P)
    have hall : ∀ f ∈ P, 𝒜 f = univ := fun f hf ↦
      (filter_eq_self.mp (eq_of_subset_of_card_le (filter_subset _ _) hk)) f hf
    exact rank_anti hab c hP (fun f hf ↦ mem_compl.mpr (disjoint_left.mp hPQ hf))
      disjoint_compl_left hQ _ 𝒜 hall fun f hf ↦ by simp [h𝒜 f hf]
  · have : 2 * (2 / 2 ^ #P + (#({P} : Finset (Finset E)) : ℝ) * ((#P).choose (#P + 1 - #P) : ℝ) *
        (0 : ℝ) ^ (#P + 1 - #P)) = 4 / 2 ^ #P := by
      rw [Nat.add_sub_cancel_left]; simp; ring
    rw [this]
    exact hq

/-- The reserved edges `R m` of a test with independent blocks make failure unlikely. -/
theorem blocks_anti {M h k : ℕ} {R : Fin M → Finset E} {β : Finset (E → Bool)} {p : ℝ}
    (hanti : ∀ 𝒜 : E → Finset Bool, (∀ f, (𝒜 f).Nonempty) →
      (∀ m, k ≤ #((R m).filter fun f ↦ 𝒜 f = univ)) →
      (#((Fintype.piFinset 𝒜).filter (· ∈ β)) : ℝ) ≤ p ^ M * #(Fintype.piFinset 𝒜))
    (hR : ∀ m, #(R m) = h) (𝒜 : E → Finset Bool) (hne : ∀ f, (𝒜 f).Nonempty)
    (hk : ∀ b ∈ univ.image R, k ≤ #(b.filter fun f ↦ 𝒜 f = univ)) :
    (#((Fintype.piFinset 𝒜).filter (· ∈ β)) : ℝ) ≤ p ^ M * #(Fintype.piFinset 𝒜) ∧
      ∀ b ∈ univ.image R, #b = h := by
  refine ⟨hanti 𝒜 hne fun m ↦ hk _ (mem_image_of_mem R (mem_univ m)), fun b hb ↦ ?_⟩
  obtain ⟨m, -, rfl⟩ := mem_image.mp hb
  exact hR m

/-- A test with small independent blocks. -/
theorem block_cert {M h : ℕ} (he : e ∉ SA) {R : Fin M → Finset E} {p : ℝ} (hp : 0 ≤ p)
    (hR : ∀ m, #(R m) = h)
    (hanti : ∀ 𝒜 : E → Finset Bool, (∀ f, (𝒜 f).Nonempty) →
      (∀ m, h ≤ #((R m).filter fun f ↦ 𝒜 f = univ)) →
      (#((Fintype.piFinset 𝒜).filter (· ∈ bad F a b c Qᶜ Q (fun _ ↦ false) (U e))) : ℝ) ≤
        p ^ M * #(Fintype.piFinset 𝒜))
    (hdrop : ∑ g ∈ C with ¬ Disjoint (sep F (U g) \ Q) (univ.biUnion R), q g ≤ 1 / 2)
    (hq : 2 * p ^ M ≤ q e) :
    ∃ d : Cert E, d.OK C SA (fun g ↦ sep F (U g) \ Q) q
      (fun g ↦ bad F a b c Qᶜ Q (fun _ ↦ false) (U g)) e := by
  refine ⟨⟨univ.biUnion R, univ.image R, h, h, fun f ↦ {f}, fun _ ↦ false, p ^ M, 0, 1⟩, ?_⟩
  constructor <;> dsimp only
  · intro b hb
    obtain ⟨m, -, rfl⟩ := mem_image.mp hb
    exact subset_biUnion_of_mem R (mem_univ m)
  · intro b hb
    obtain ⟨m, -, rfl⟩ := mem_image.mp hb
    exact hR m
  · exact le_rfl
  · simp
  · simp
  · simp
  · simp
  · simp
  · exact le_rfl
  · exact fun h ↦ absurd h he
  · simpa using hdrop
  · simp
  · exact le_rfl
  · positivity
  · exact fun ω 𝒜 _ hne hk ↦ (blocks_anti hanti hR 𝒜 hne hk).1
  · rw [Nat.add_sub_cancel_left, pow_one, mul_zero, add_zero]
    exact hq

/-- The edge `f` together with the supports of the tests in `SA` that it belongs to. -/
def near (SA : Finset E) (W : E → Finset E) (f : E) : Finset E :=
  insert f ((SA.filter (f ∈ W ·)).biUnion W)

omit [Fintype E] in
theorem mem_near {W : E → Finset E} {f g : E} :
    g ∈ near SA W f ↔ g = f ∨ ∃ j ∈ SA, f ∈ W j ∧ g ∈ W j := by
  simp [near, and_assoc]

omit [Fintype E] in
theorem mem_near_comm {W : E → Finset E} {f g : E} : g ∈ near SA W f ↔ f ∈ near SA W g := by
  rw [mem_near, mem_near]
  constructor
  · rintro (rfl | ⟨j, hj, h1, h2⟩)
    · exact .inl rfl
    · exact .inr ⟨j, hj, h2, h1⟩
  · rintro (rfl | ⟨j, hj, h1, h2⟩)
    · exact .inl rfl
    · exact .inr ⟨j, hj, h2, h1⟩

omit [Fintype E] in
theorem card_near_le {W : E → Finset E} {N₁ N₂ : ℕ} (f : E) (h₁ : #{g ∈ SA | f ∈ W g} ≤ N₁)
    (h₂ : ∀ g ∈ SA, #(W g) ≤ N₂) : #(near SA W f) ≤ N₁ * N₂ + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ N₂ fun g hg ↦
    h₂ g (mem_filter.mp hg).1).trans ?_)
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ h₁

/-- A test with large independent blocks, whose reserved edges are not near to each other. -/
theorem big_cert {M h k : ℕ} (he : e ∉ SA) {R : Fin M → Finset E} {p ρ : ℝ} (hp : 0 ≤ p)
    (hρ : 0 ≤ ρ) (hR : ∀ m, #(R m) = h) (hkh : k ≤ h) (hk : 1 ≤ k) (hSA : SA ⊆ C)
    (hdisj : ∀ f ∈ univ.biUnion R, ∀ f' ∈ univ.biUnion R, f ≠ f' →
      Disjoint (near SA (fun g ↦ sep F (U g) \ Q) f) (near SA (fun g ↦ sep F (U g) \ Q) f'))
    (hanti : ∀ 𝒜 : E → Finset Bool, (∀ f, (𝒜 f).Nonempty) →
      (∀ m, k ≤ #((R m).filter fun f ↦ 𝒜 f = univ)) →
      (#((Fintype.piFinset 𝒜).filter (· ∈ bad F a b c Qᶜ Q (fun _ ↦ false) (U e))) : ℝ) ≤
        p ^ M * #(Fintype.piFinset 𝒜))
    (hdrop : ∑ g ∈ C with g ∉ SA ∧ ¬ Disjoint (sep F (U g) \ Q) (univ.biUnion R), q g ≤ 1 / 2)
    (hwit : ∀ f, ∑ g ∈ SA with f ∈ sep F (U g) \ Q, q g ≤ ρ)
    (hq : 2 * (p ^ M + M * (h.choose (h + 1 - k) : ℝ) * ρ ^ (h + 1 - k)) ≤ q e) :
    ∃ d : Cert E, d.OK C SA (fun g ↦ sep F (U g) \ Q) q
      (fun g ↦ bad F a b c Qᶜ Q (fun _ ↦ false) (U g)) e := by
  refine ⟨⟨univ.biUnion R, univ.image R, h, k, near SA fun g ↦ sep F (U g) \ Q,
    fun g ↦ decide (g ∈ SA), p ^ M, ρ, h + 2⟩, ?_⟩
  constructor <;> dsimp only
  · intro b hb
    obtain ⟨m, -, rfl⟩ := mem_image.mp hb
    exact subset_biUnion_of_mem R (mem_univ m)
  · intro b hb
    obtain ⟨m, -, rfl⟩ := mem_image.mp hb
    exact hR m
  · exact hkh
  · exact fun f _ ↦ mem_insert_self _ _
  · exact hdisj
  · simp
  · intro g hg _ f _ hfg i hi
    exact mem_near.mpr (.inr ⟨g, hg, hfg, hi⟩)
  · intro g _; omega
  · omega
  · exact fun h ↦ absurd h he
  · simpa using hdrop
  · intro f _
    refine le_trans (le_of_eq (sum_congr ?_ fun _ _ ↦ rfl)) (hwit f)
    ext g
    simp only [mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSA h.1, h⟩⟩
  · exact hρ
  · positivity
  · exact fun ω 𝒜 _ hne hk ↦ (blocks_anti hanti hR 𝒜 hne hk).1
  · refine le_trans ?_ hq
    have : (#(univ.image R) : ℝ) ≤ M := by
      exact_mod_cast card_image_le.trans (by simp)
    gcongr

omit [Fintype E] [DecidableEq E] in
/-- In a twin-free hypergraph, the rows of a test are distinct on a set of columns spanning the
column space, so that there are at most `2 ^ #P` of them. -/
theorem card_le_two_pow {R : Finset V}
    (htwin : ∀ u ∈ R, ∀ v ∈ R, (∀ f, u ∈ F f ↔ v ∈ F f) → u = v) {P : Finset E}
    (hspan : ∀ f, col F R f ∈ Submodule.span ℝ (col F R '' P)) : #R ≤ 2 ^ #P := by
  rw [← card_powerset]
  refine card_le_card_of_injOn (fun u ↦ P.filter (u ∈ F ·))
    (fun u _ ↦ mem_coe.mpr (mem_powerset.mpr (filter_subset _ _))) ?_
  intro u hu v hv huv
  have hu' : u ∈ R := hu
  have hv' : v ∈ R := hv
  have hP : ∀ f ∈ P, (u ∈ F f ↔ v ∈ F f) := by
    intro f hf
    have := congrArg (f ∈ ·) huv
    simpa [hf] using this
  let φ : (V × V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (u, v)
  have hcol : ∀ f, φ (col F R f) = (if u ∈ F f then 1 else 0) - (if v ∈ F f then 1 else 0) := by
    intro f
    simp [φ, col, hu', hv']
  have hle : Submodule.span ℝ (col F R '' P) ≤ LinearMap.ker φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hcol]
    have h3 := hP f hf
    by_cases h1 : u ∈ F f <;> by_cases h2 : v ∈ F f <;> simp [h1, h2] at h3 ⊢
  refine htwin u hu' v hv' fun f ↦ ?_
  have := LinearMap.mem_ker.mp (hle (hspan f))
  rw [hcol] at this
  by_cases h1 : u ∈ F f <;> by_cases h2 : v ∈ F f <;> simp_all

end Kinds

/-! ### Lemma 5 -/

section Weights

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {F : E → Finset V}

/-- The undecided edges change the differences of a test by at most `L J δ`. -/
theorem sum_undecided_le {a b : E → ℝ} {δ L : ℝ} (hδ : 0 < δ) (hL : 0 ≤ L) {Q : Finset E}
    (hQ : ∀ f ∈ Q, b f - a f ≤ L * δ) {U : Finset V} {J : ℕ} (hJ : #(sep F U ∩ Q) ≤ J) :
    ∀ u ∈ U, ∀ v ∈ U, ∑ f ∈ Q ∩ diff F u v, (b f - a f) ≤ L * J * δ := by
  intro u hu v hv
  have h1 : #(Q ∩ diff F u v) ≤ J := by
    rw [inter_comm]
    exact (card_le_card (inter_subset_inter_right (diff_subset_sep hu hv))).trans hJ
  calc ∑ f ∈ Q ∩ diff F u v, (b f - a f) ≤ ∑ _f ∈ Q ∩ diff F u v, L * δ :=
        sum_le_sum fun f hf ↦ hQ f (mem_inter.mp hf).1
    _ = #(Q ∩ diff F u v) * (L * δ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ J * (L * δ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)
    _ = L * J * δ := by ring

omit [Fintype E] in
/-- In disjoint sets `P m` with enough elements, we can choose `h` edges each, no two of which are
near to each other. -/
theorem exists_far {SA : Finset E} {W : E → Finset E} {n M h : ℕ} (hn : 2 ≤ n)
    (h₁ : ∀ f, #{g ∈ SA | f ∈ W g} ≤ n ^ 6) (h₂ : ∀ g ∈ SA, #(W g) ≤ n ^ 3)
    {P : Fin M → Finset E} (hP : ∀ m, M * h * n ^ 20 ≤ #(P m)) :
    ∃ R : Fin M → Finset E, (∀ m, R m ⊆ P m) ∧ (∀ m, #(R m) = h) ∧
      ∀ f ∈ univ.biUnion R, ∀ f' ∈ univ.biUnion R, f ≠ f' →
        Disjoint (near SA W f) (near SA W f') := by
  have hnear : ∀ f, #(near SA W f) ≤ n ^ 10 := fun f ↦ by
    refine (card_near_le f (h₁ f) h₂).trans ?_
    calc n ^ 6 * n ^ 3 + 1 ≤ 2 * n ^ 9 := by
          have : 1 ≤ n ^ 9 := Nat.one_le_pow _ _ (by omega)
          rw [← pow_add, show 6 + 3 = 9 from rfl]; omega
      _ ≤ n ^ 10 := mul_pow_le hn (by norm_num)
  let N : E → Finset E := fun f ↦ (near SA W f).biUnion (near SA W)
  have hN : ∀ f, #(N f) ≤ n ^ 20 := fun f ↦ by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (n ^ 10) fun g _ ↦ hnear g).trans ?_)
    rw [smul_eq_mul]
    calc #(near SA W f) * n ^ 10 ≤ n ^ 10 * n ^ 10 := Nat.mul_le_mul_right _ (hnear f)
      _ = n ^ 20 := by rw [← pow_add]
  have hself : ∀ f, f ∈ N f := fun f ↦
    mem_biUnion.mpr ⟨f, mem_insert_self _ _, mem_insert_self _ _⟩
  have hsymm : ∀ f g, g ∈ N f → f ∈ N g := by
    intro f g hg
    obtain ⟨i, hi, hig⟩ := mem_biUnion.mp hg
    exact mem_biUnion.mpr ⟨i, mem_near_comm.mp hig, mem_near_comm.mp hi⟩
  obtain ⟨X, -, hXP, hXN⟩ := Large.exists_greedy_blocks hself hsymm hN
    (Nat.one_le_pow _ _ (by omega)) (P := P) (univ : Finset (Fin M)) (by simp) fun m _ ↦ hP m
  choose R hRX hR using fun m ↦ exists_subset_card_eq (hXP m (mem_univ m))
  refine ⟨R, fun m ↦ (hRX m).trans inter_subset_right, hR, fun f hf f' hf' hne ↦ ?_⟩
  have hX : ∀ f ∈ univ.biUnion R, f ∈ X := fun f hf ↦ by
    obtain ⟨m, -, hm⟩ := mem_biUnion.mp hf
    exact (mem_inter.mp (hRX m hm)).1
  rw [disjoint_left]
  intro i hi hi'
  exact hXN f (hX f hf) f' (hX f' hf') hne
    (mem_biUnion.mpr ⟨i, hi, mem_near_comm.mp hi'⟩)

omit [Fintype E] in
/-- The total weight of the tests at one edge, and of the tests touching few reserved edges. -/
theorem sum_weights {n s κ₀ : ℕ} (hn : 40 ≤ n) (hs : κ₀ + 1401 ≤ s) {SA SB SC : Finset E}
    {W : E → Finset E} {q : E → ℝ} (hAB : Disjoint SA SB) (hAC : Disjoint SA SC)
    (hq0 : ∀ g, 0 ≤ q g) (hqA : ∀ g ∈ SA, q g ≤ 8 / (n : ℝ) ^ 19)
    (hqB : ∀ g ∈ SB ∪ SC, q g = 1 / (n : ℝ) ^ s) (hA : ∀ f, #{g ∈ SA | f ∈ W g} ≤ n ^ 6)
    (hB : ∀ f, #{g ∈ SB ∪ SC | f ∈ W g} ≤ n ^ κ₀) :
    (∀ f, ∑ g ∈ SA with f ∈ W g, q g ≤ 8 / (n : ℝ) ^ 13) ∧
      (∀ f, ∑ g ∈ SB ∪ SC with f ∈ W g, q g ≤ 1 / (n : ℝ) ^ 1401) ∧
      ∀ R : Finset E, #R ≤ n ^ 2 →
        ∑ g ∈ SA ∪ SB ∪ SC with ¬ Disjoint (W g) R, q g ≤ 1 / 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn40 : (40 : ℝ) ≤ n := by exact_mod_cast hn
  have hwA : ∀ f, ∑ g ∈ SA with f ∈ W g, q g ≤ 8 / (n : ℝ) ^ 13 := by
    intro f
    refine (sum_weight_le SA W q f (by positivity) (hA f) hqA).trans ?_
    push_cast
    refine le_of_eq ?_
    rw [show (n : ℝ) ^ 19 = (n : ℝ) ^ 6 * (n : ℝ) ^ 13 by rw [← pow_add]]
    field_simp
  have hwB : ∀ f, ∑ g ∈ SB ∪ SC with f ∈ W g, q g ≤ 1 / (n : ℝ) ^ 1401 := by
    intro f
    refine (sum_weight_le (SB ∪ SC) W q f (β := 1 / (n : ℝ) ^ s) (by positivity)
      (hB f) fun g hg ↦ (hqB g hg).le).trans ?_
    push_cast
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ hn1 hs
  have hw : ∀ f, ∑ g ∈ SA ∪ SB ∪ SC with f ∈ W g, q g ≤ 1 / (n : ℝ) ^ 12 := by
    intro f
    rw [union_assoc, filter_union, sum_union
      (disjoint_filter_filter (disjoint_union_right.mpr ⟨hAB, hAC⟩))]
    refine (add_le_add (hwA f) (hwB f)).trans ?_
    have h1 : 8 / (n : ℝ) ^ 13 + 1 / (n : ℝ) ^ 13 ≤ 1 / (n : ℝ) ^ 12 := by
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ (n : ℝ) 12]
      nlinarith [pow_pos hn0 12]
    have h2 : 1 / (n : ℝ) ^ 1401 ≤ 1 / (n : ℝ) ^ 13 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by norm_num))
    exact (add_le_add le_rfl h2).trans h1
  refine ⟨hwA, hwB, fun R hR ↦ (sum_touching_le _ W q R (fun g _ ↦ hq0 g) hw).trans ?_⟩
  have hR' : (#R : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hR
  calc #R * (1 / (n : ℝ) ^ 12) ≤ (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 12) := by gcongr
    _ = 1 / (n : ℝ) ^ 10 := by
        rw [show (n : ℝ) ^ 12 = (n : ℝ) ^ 2 * (n : ℝ) ^ 10 by rw [← pow_add]]; field_simp
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num)
        ((by linarith : (2 : ℝ) ≤ n).trans (le_self_pow₀ hn1 (by norm_num)))

/-- The bound of `block_anti` for a large block is small. -/
theorem sq_block_bound_le {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L) {J n h k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hhk : h ≤ 2 * k) (hJ : (J + 1) ^ 2 * n ^ 2 ≤ h) :
    (κ * (1 + L * J) / √(k : ℝ)) ^ 2 ≤ 2 * (κ * (1 + L)) ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (h : ℝ) ≤ 2 * k := by exact_mod_cast hhk
  have h2 : ((J : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 ≤ h := by exact_mod_cast hJ
  have h3 : (1 + L * J) ≤ (1 + L) * (J + 1) := by nlinarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
  rw [div_pow, Real.sq_sqrt hk0.le, div_le_div_iff₀ hk0 hn0]
  have h4 : (κ * (1 + L * J)) ^ 2 ≤ (κ * (1 + L)) ^ 2 * (J + 1) ^ 2 := by
    rw [← mul_pow, mul_assoc]
    gcongr
  have h5 : ((J : ℝ) + 1) ^ 2 * n ≤ 2 * k := by
    refine le_trans ?_ (h2.trans h1)
    gcongr
    exact le_self_pow₀ (by exact_mod_cast hn) (by norm_num)
  calc (κ * (1 + L * J)) ^ 2 * n ≤ (κ * (1 + L)) ^ 2 * (J + 1) ^ 2 * n := by gcongr
    _ = (κ * (1 + L)) ^ 2 * ((J + 1) ^ 2 * n) := by ring
    _ ≤ (κ * (1 + L)) ^ 2 * (2 * k) := by gcongr
    _ = 2 * (κ * (1 + L)) ^ 2 * k := by ring

/-- Few edges of a subset of the support are undecided. -/
theorem card_le_card_sdiff {U : Finset V} {P Q : Finset E} {J : ℕ} (hP : P ⊆ sep F U)
    (hQ : #(sep F U ∩ Q) ≤ J) : #P ≤ #(P \ Q) + J := by
  have h1 := card_sdiff_add_card_inter P Q
  have h2 := (card_le_card (inter_subset_inter_right hP (u := Q))).trans hQ
  omega

/-- A large block has enough decided edges for the greedy choice in `exists_far`. -/
theorem le_of_large_block {M n h J N N' : ℕ} (hMn : M + 1 ≤ n) (hJ : J ≤ h)
    (hN : h * n ^ 25 ≤ N) (hN' : N ≤ N' + J) : M * h * n ^ 20 ≤ N' := by
  have h4 : (M + 1) * n ^ 20 ≤ n ^ 25 := mul_pow_le hMn (by norm_num)
  have h5 : h ≤ h * n ^ 20 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have h6 : h * ((M + 1) * n ^ 20) ≤ h * n ^ 25 := Nat.mul_le_mul_left h h4
  have h7 : h * ((M + 1) * n ^ 20) = M * h * n ^ 20 + h * n ^ 20 := by ring
  omega

omit [Fintype E] in
/-- The reserved edges of a test with `M` blocks of size `h`. -/
theorem card_biUnion_blocks_le {M h : ℕ} {R : Fin M → Finset E} (hR : ∀ i, #(R i) = h) :
    #(univ.biUnion R) ≤ M * h :=
  card_biUnion_le.trans (by simp [hR])

end Weights

/-- **Lemma 5.** Here `n = 2 ^ m`, and `Λ` bounds the ratio between the gap of an undecided edge and
the smallest gap `δ`. -/
theorem first_stage (M s κ₀ : ℕ) (hM : 2 * s + 2 ≤ M) (hs : κ₀ + 1401 ≤ s) (Λ : ℝ) :
    ∃ m₀, ∀ m ≥ m₀, ∀ {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]
      {F : E → Finset V} (a b : E → ℝ) (c : V → ℝ) (δ : ℝ) (Q : Finset E) (U : E → Finset V)
      (SA SB SC : Finset E),
    0 < δ → (∀ f, δ ≤ b f - a f) → (∀ f ∈ Q, b f - a f ≤ Λ * δ) →
    Disjoint SA SB → Disjoint SA SC → Disjoint SB SC →
    (∀ g ∈ SA, ∀ u ∈ U g, ∀ v ∈ U g, (∀ f, u ∈ F f ↔ v ∈ F f) → u = v) →
    (∀ g ∈ SA, rk F (U g) ≤ s * m + 4) →
    (∀ g ∈ SA, #(sep F (U g)) ≤ (2 ^ m) ^ 3) →
    (∀ g ∈ SA, (2 ^ m) ^ 19 ≤ #(U g)) →
    (∀ g ∈ SA ∪ SB, #(sep F (U g) ∩ Q) ≤ 1) →
    (∀ g ∈ SB, s * m + 5 ≤ rk F (U g) ∨ Nonempty (BlockTest F (U g) M (2 ^ m))) →
    (∀ g ∈ SC, ∃ h J : ℕ, Nonempty (BlockTest F (U g) M (h * (2 ^ m) ^ 25)) ∧
      #(sep F (U g) ∩ Q) ≤ J ∧ (J + 1) ^ 2 * (2 ^ m) ^ 2 ≤ h ∧ h ≤ (2 ^ m) ^ 1400) →
    (∀ f, #{g ∈ SA | f ∈ sep F (U g)} ≤ (2 ^ m) ^ 6) →
    (∀ f, #{g ∈ SB ∪ SC | f ∈ sep F (U g)} ≤ (2 ^ m) ^ κ₀) →
    ∃ ω : E → Bool, ∀ ω' : E → Bool, (∀ f ∉ Q, ω' f = ω f) →
      ∀ g ∈ SA ∪ SB ∪ SC, ¬ Mono F a b c (U g) ω' := by
  obtain ⟨κ, hκ1, hκ⟩ := block_anti M
  set L : ℝ := max Λ 0
  have hL0 : 0 ≤ L := le_max_right _ _
  set c₀ : ℝ := 2 * (κ * (1 + L)) ^ 2
  obtain ⟨n₁, hn₁⟩ := exists_pow_small c₀ hM
  obtain ⟨m₁, hm₁⟩ := exists_linear_le s 4
  obtain ⟨m₂, hm₂⟩ := exists_linear_le 0 (n₁ + 4 * M + 40)
  refine ⟨max m₁ m₂, ?_⟩
  intro m hm V E _ _ _ F a b c δ Q U SA SB SC hδ hab hΛ hAB hAC hBC htwin hArk hAsep hAbig hABQ
    hBtype hCtype hAcount hcount
  have hlin := hm₁ m ((le_max_left _ _).trans hm)
  have hbig := hm₂ m ((le_max_right _ _).trans hm)
  rw [zero_mul, zero_add] at hbig
  have hnm : ((2 ^ m) ^ s : ℕ) = 2 ^ (s * m) := by rw [← pow_mul, mul_comm]
  have hm0 : 1 ≤ m := by
    by_contra h
    obtain rfl : m = 0 := by omega
    simp at hbig
  have heven : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
  generalize hn : 2 ^ m = n at *
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn40 : (40 : ℝ) ≤ n := by exact_mod_cast (by omega : 40 ≤ n)
  have hnN : 0 < n := by omega
  have hMn : 4 * M ≤ n := by omega
  have hnn₁ : n₁ ≤ n := by omega
  clear hm hbig hm₂ hm₁
  have hgap : ∀ f, a f < b f := fun f ↦ by linarith [hab f]
  have hΛ' : ∀ f ∈ Q, b f - a f ≤ L * δ := fun f hf ↦
    (hΛ f hf).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
  set W : E → Finset E := fun g ↦ sep F (U g) \ Q with hW
  set q : E → ℝ := fun g ↦ if g ∈ SA then 8 / #(U g) else 1 / (n : ℝ) ^ s with hqdef
  set C := SA ∪ SB ∪ SC with hC
  have hSAC : SA ⊆ C := subset_union_left.trans subset_union_left
  have hnotA : ∀ g ∈ SB ∪ SC, g ∉ SA := by
    intro g hg hgA
    rcases mem_union.mp hg with h | h
    · exact disjoint_left.mp hAB hgA h
    · exact disjoint_left.mp hAC hgA h
  -- The weights.
  have hUpos : ∀ g ∈ SA, (n : ℝ) ^ 19 ≤ #(U g) := fun g hg ↦ by exact_mod_cast hAbig g hg
  have hqA : ∀ g ∈ SA, q g ≤ 8 / (n : ℝ) ^ 19 := fun g hg ↦ by
    simp only [q, hg, ite_true]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (hUpos g hg)
  have hqB : ∀ g ∈ SB ∪ SC, q g = 1 / (n : ℝ) ^ s := fun g hg ↦ by simp [q, hnotA g hg]
  have hq0 : ∀ g, 0 ≤ q g := fun g ↦ by simp only [q]; split_ifs <;> positivity
  have hpow19 : (n : ℝ) ≤ (n : ℝ) ^ 19 := le_self_pow₀ hn1 (by norm_num)
  have hpows : (n : ℝ) ≤ (n : ℝ) ^ s := le_self_pow₀ hn1 (by omega)
  have hq1 : ∀ g ∈ C, q g < 1 := by
    intro g hg
    by_cases hgA : g ∈ SA
    · refine (hqA g hgA).trans_lt ((div_lt_one (by positivity)).mpr ?_)
      linarith
    · simp only [q, hgA, ite_false]
      exact (div_lt_one (by positivity)).mpr (by linarith)
  have hcountW : ∀ (S : Finset E) (f : E),
      #{g ∈ S | f ∈ W g} ≤ #{g ∈ S | f ∈ sep F (U g)} := fun S f ↦
    card_le_card (monotone_filter_right _ fun g _ h ↦ (mem_sdiff.mp h).1)
  -- Few tests touch a small set of reserved edges.
  obtain ⟨hwA, hwB, hdrop⟩ := sum_weights (by omega : 40 ≤ n) hs hAB hAC hq0 hqA hqB
    (fun f ↦ (hcountW SA f).trans (hAcount f)) fun f ↦ (hcountW _ f).trans (hcount f)
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  -- Every test has a certificate.
  have cert : ∀ e ∈ C, ∃ d : Cert E, d.OK C SA W q
      (fun g ↦ bad F a b c Qᶜ Q (fun _ ↦ false) (U g)) e := by
    intro e he
    by_cases heA : e ∈ SA
    · -- Class A.
      have hQ1 := hABQ e (mem_union_left _ heA)
      obtain ⟨P, hP, hPrk, hspan⟩ := exists_pivots (F := F) (U e)
      have hPsep : P ⊆ sep F (U e) := fun f hf ↦ mem_sep_of_col_ne_zero (hP.ne_zero hf)
      have hcardP := card_le_card_sdiff hPsep hQ1
      refine rank_cert hgap (hP.mono (coe_subset.mpr sdiff_subset)) sdiff_disjoint hQ1
        (hdrop _ ?_) ?_
      · have := card_le_card (sdiff_subset (s := P) (t := Q))
        have := hArk e heA
        omega
      · simp only [q, heA, ite_true]
        have h1 : (#(U e) : ℝ) ≤ 2 ^ (#(P \ Q) + 1) := by
          exact_mod_cast (card_le_two_pow (htwin e heA) hspan).trans
            (Nat.pow_le_pow_right two_pos hcardP)
        have h2 : (0 : ℝ) < #(U e) := lt_of_lt_of_le (by positivity) (hUpos e heA)
        rw [div_le_div_iff₀ (by positivity) h2]
        rw [pow_succ] at h1
        linarith
    have heBC : e ∈ SB ∪ SC := by
      rw [hC, union_assoc] at he
      exact (mem_union.mp he).resolve_left heA
    have hqe : q e = 1 / (n : ℝ) ^ s := hqB e heBC
    by_cases heB : e ∈ SB
    · have hQ1 := hABQ e (mem_union_right _ heB)
      rcases hBtype e heB with hrk | ⟨⟨T⟩⟩
      · -- Class B with large rank.
        obtain ⟨P, hP, hPrk, -⟩ := exists_pivots (F := F) (U e)
        have hPsep : P ⊆ sep F (U e) := fun f hf ↦ mem_sep_of_col_ne_zero (hP.ne_zero hf)
        have hcardP : s * m + 4 ≤ #(P \ Q) := by
          have := card_le_card_sdiff hPsep hQ1
          omega
        obtain ⟨P', hP'P, hP'⟩ := exists_subset_card_eq hcardP
        refine rank_cert hgap (hP.mono (coe_subset.mpr (hP'P.trans sdiff_subset)))
          (sdiff_disjoint.mono_left hP'P) hQ1 (hdrop _ (by omega)) ?_
        rw [hqe, hP', pow_add]
        have : (2 : ℝ) ^ (s * m) = (n : ℝ) ^ s := by exact_mod_cast hnm.symm
        rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hn0 s]
      · -- Class B with blocks.
        have hBQ : ∀ i, n / 2 ≤ #(T.B i \ Q) := by
          intro i
          have := card_le_card_sdiff (T.subset_sep i) hQ1
          have := T.card_le i
          omega
        choose R hRB hR using fun i ↦ exists_subset_card_eq (hBQ i)
        have hx0 : 0 ≤ κ * (1 + L * (1 : ℕ)) / √((n / 2 : ℕ) : ℝ) := by positivity
        have hhalf : ((n / 2 : ℕ) : ℝ) = n / 2 := by
          have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast heven
          linarith
        have hsmall := hn₁ n hnn₁ _ hx0 (by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), hhalf]
          refine le_of_eq ?_
          simp only [c₀]
          push_cast
          field_simp)
        refine block_cert heA hx0 hR (fun 𝒜 hne hk ↦ ?_) (hdrop _ ?_) ?_
        · exact hκ T a b c Qᶜ Q _ δ (L * (1 : ℕ)) (n / 2) R 𝒜 hδ hab (by positivity)
            disjoint_compl_left (sum_undecided_le hδ hL0 hΛ' hQ1)
            (fun i f hf ↦ by
              have := mem_sdiff.mp (hRB i hf)
              exact mem_inter.mpr ⟨this.1, mem_compl.mpr this.2⟩) (by omega) hne hk
        · calc #(univ.biUnion R) ≤ M * (n / 2) := card_biUnion_blocks_le hR
            _ ≤ n * n := Nat.mul_le_mul (by omega) (Nat.div_le_self _ _)
            _ = n ^ 2 := (sq n).symm
        · linarith [pow_nonneg hx0 M]
    · -- Classes C and D.
      have heC : e ∈ SC := (mem_union.mp heBC).resolve_left heB
      obtain ⟨h, J, ⟨T⟩, hJQ, hJh, hhn⟩ := hCtype e heC
      have hnh : n ≤ h := by
        refine le_trans ?_ hJh
        calc n ≤ n ^ 2 := hn2
          _ ≤ (J + 1) ^ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
      have hJ' : J ≤ h := by
        refine le_trans ?_ hJh
        calc J ≤ (J + 1) ^ 2 := by nlinarith
          _ ≤ (J + 1) ^ 2 * n ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
      have hBQ : ∀ i, M * h * n ^ 20 ≤ #(T.B i \ Q) := fun i ↦
        le_of_large_block (by omega) hJ' (T.card_le i) (card_le_card_sdiff (T.subset_sep i) hJQ)
      obtain ⟨R, hRB, hR, hfar⟩ := exists_far (SA := SA) (W := W) (by omega : 2 ≤ n)
        (fun f ↦ (hcountW SA f).trans (hAcount f))
        (fun g hg ↦ (card_le_card sdiff_subset).trans (hAsep g hg)) hBQ
      set k := (h + 1) / 2
      have hk1 : 1 ≤ k := by omega
      have hx0 : 0 ≤ κ * (1 + L * J) / √(k : ℝ) := by positivity
      have hsmall := hn₁ n hnn₁ _ hx0
        (sq_block_bound_le (by linarith) hL0 (by omega) hk1 (by omega : h ≤ 2 * k) hJh)
      have hforced := forced_small (M := M) (s := s) (n := n) (h := h) (j := h + 1 - k)
        (by omega) hMn (by omega) (by omega)
      refine big_cert heA hx0 (by positivity : (0 : ℝ) ≤ 8 / (n : ℝ) ^ 13) hR (by omega) hk1 hSAC
        hfar (fun 𝒜 hne hk ↦ ?_) ?_ hwA ?_
      · exact hκ T a b c Qᶜ Q _ δ (L * J) k R 𝒜 hδ hab (by positivity)
          disjoint_compl_left (sum_undecided_le hδ hL0 hΛ' hJQ)
          (fun i f hf ↦ by
            have := mem_sdiff.mp (hRB i hf)
            exact mem_inter.mpr ⟨this.1, mem_compl.mpr this.2⟩) hk1 hne hk
      · have hset : C.filter (fun g ↦ g ∉ SA ∧ ¬ Disjoint (W g) (univ.biUnion R)) ⊆
            (SB ∪ SC).filter fun g ↦ ¬ Disjoint (W g) (univ.biUnion R) := by
          intro g hg
          obtain ⟨hgC, hgA, hg⟩ := mem_filter.mp hg
          rw [hC, union_assoc] at hgC
          exact mem_filter.mpr ⟨(mem_union.mp hgC).resolve_left hgA, hg⟩
        refine (sum_le_sum_of_subset_of_nonneg hset fun g _ _ ↦ hq0 g).trans ?_
        refine (sum_touching_le _ W q _ (fun g _ ↦ hq0 g) hwB).trans ?_
        have hcard : #(univ.biUnion R) ≤ M * n ^ 1400 :=
          (card_biUnion_blocks_le hR).trans (Nat.mul_le_mul_left M hhn)
        have hcard' : (#(univ.biUnion R) : ℝ) ≤ M * (n : ℝ) ^ 1400 := by exact_mod_cast hcard
        have hMn' : 4 * (M : ℝ) ≤ n := by exact_mod_cast hMn
        calc _ ≤ M * (n : ℝ) ^ 1400 * (1 / (n : ℝ) ^ 1401) := by gcongr
          _ = M / n := by rw [pow_succ (n : ℝ) 1400]; field_simp
          _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hn0 two_pos]; linarith only [hMn']
      · linarith
  obtain ⟨ω, hω⟩ := exists_avoiding_of_cert C SA W q _ hSAC
    (fun g _ ω ω' h ↦ bad_congr fun f hf ↦ h f (by
      obtain ⟨h1, h2⟩ := mem_inter.mp hf
      exact mem_sdiff.mpr ⟨h1, mem_compl.mp h2⟩)) (fun g _ ↦ hq0 g) hq1 cert
  exact ⟨ω, fun ω' hω' g hg ↦ not_mono_of_notMem_bad (hω g hg)
    (fun f hf ↦ hω' f (mem_compl.mp hf)) fun f hf hf' ↦ absurd (mem_compl.mpr hf') hf⟩

end LittleGrasshopper.TwinFreeWeighting
