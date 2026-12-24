/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.Columns

/-!
# Choosing the tests

* `card_sep_le`: the support of a test has at most (rank) · (largest distance) edges.
* `exists_prune` and `card_touching_le`: Lemma 2 of Note 0013. It suffices to keep few tests, so
  that every edge belongs to few supports.
* `classify`: a large set of vertices with small distances contains a test with blocks of size
  `n = 2 ^ m`, a test of large rank, or a test of class A.
* `exists_test`: the classes A, B, C and separated tests for the edges with comparable degrees.
-/

noncomputable section

open Finset Submodule Module

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

variable {V E : Type} [DecidableEq V] [Fintype E] {F : E → Finset V}

/-! ### Rank and support -/

/-- A subspace of functions is determined by as many coordinates as its dimension. -/
theorem exists_coordinates {ι : Type*} (S : Submodule ℝ (ι → ℝ)) [FiniteDimensional ℝ S] :
    ∃ P : Finset ι, #P ≤ finrank ℝ S ∧ ∀ g ∈ S, (∀ p ∈ P, g p = 0) → g = 0 := by
  classical
  induction hk : finrank ℝ S using Nat.strong_induction_on generalizing S with
  | _ k ih =>
  by_cases hS : ∀ g ∈ S, g = 0
  · exact ⟨∅, by simp, fun g hg _ ↦ hS g hg⟩
  push Not at hS
  obtain ⟨g, hg, hg0⟩ := hS
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hg0
  let S' := S ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) p)
  have hlt : S' < S := by
    refine lt_of_le_of_ne inf_le_left fun h ↦ hp ?_
    have : g ∈ S' := h ▸ hg
    simpa [S'] using this.2
  have : FiniteDimensional ℝ S' := Submodule.finiteDimensional_of_le inf_le_left
  have hfin : finrank ℝ S' < finrank ℝ S := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨P, hP, h⟩ := ih _ (hk ▸ hfin) S' rfl
  refine ⟨insert p P, (card_insert_le _ _).trans (by omega), fun g hg h0 ↦ ?_⟩
  refine h g ⟨hg, ?_⟩ fun q hq ↦ h0 q (mem_insert_of_mem hq)
  simpa using h0 p (mem_insert_self p P)

/-- The bound (2) of the note: if the distances in `U` are at most `l`, the support of `U` has at
most `l` times as many edges as the rank. -/
theorem card_sep_le {U : Finset V} {l : ℕ} (h : ∀ u ∈ U, ∀ v ∈ U, #(diff F u v) ≤ l) :
    #(sep F U) ≤ rk F U * l := by
  classical
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range (col F U))
  obtain ⟨P, hP, hdet⟩ := exists_coordinates (span ℝ (Set.range (col F U)))
  let P' := P.filter fun p ↦ p.1 ∈ U ∧ p.2 ∈ U
  have hsub : sep F U ⊆ P'.biUnion fun p ↦ diff F p.1 p.2 := by
    intro f hf
    obtain ⟨u, hu, v, hv, huf, hvf⟩ := mem_sep.mp hf
    by_contra hn
    have h0 : col F U f = 0 := by
      refine hdet _ (subset_span ⟨f, rfl⟩) fun p hp ↦ ?_
      by_contra hne
      have hpU : p.1 ∈ U ∧ p.2 ∈ U := by
        by_contra hpU
        exact hne (by simp only [col, hpU, ite_false])
      refine hn (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hpU⟩, mem_diff.mpr fun hiff ↦ hne ?_⟩)
      simp only [col, hpU, and_self, ite_true, hiff, sub_self]
    have := congrFun h0 (u, v)
    simp [col, hu, hv, huf, hvf] at this
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ p ∈ P', #(diff F p.1 p.2) := card_biUnion_le
    _ ≤ #P' * l := by
        refine sum_le_card_nsmul _ _ _ fun p hp ↦ ?_
        obtain ⟨-, h1, h2⟩ := mem_filter.mp hp
        exact h _ h1 _ h2
    _ ≤ rk F U * l := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hP)

omit [Fintype E] in
/-- The rank is at most the number of rows. -/
theorem rk_le_card [Finite E] (U : Finset V) : rk F U ≤ #U := by
  let L : (U → ℝ) →ₗ[ℝ] V × V → ℝ := LinearMap.pi fun p ↦
    if h : p.1 ∈ U ∧ p.2 ∈ U then
      LinearMap.proj (R := ℝ) (φ := fun _ : U ↦ ℝ) ⟨p.1, h.1⟩ -
        LinearMap.proj (R := ℝ) (φ := fun _ : U ↦ ℝ) ⟨p.2, h.2⟩
    else 0
  have hle : span ℝ (Set.range (col F U)) ≤ LinearMap.range L := by
    refine span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    refine ⟨fun u ↦ if u.val ∈ F f then 1 else 0, ?_⟩
    funext p
    by_cases h : p.1 ∈ U ∧ p.2 ∈ U <;> simp [L, col, h]
  calc rk F U ≤ finrank ℝ (LinearMap.range L) := Submodule.finrank_mono hle
    _ ≤ finrank ℝ (U → ℝ) := LinearMap.finrank_range_le L
    _ = #U := by simp

/-! ### Keeping few tests -/

/-- **Lemma 2, pruning.** Of a family of tests, one for each edge in `T`, we can keep a subfamily
such that every edge in `T` contains a kept test, and every vertex belongs to few kept tests. -/
theorem exists_prune {T : Finset E} {U : E → Finset V} (hU : ∀ e ∈ T, U e ⊆ F e) :
    ∃ S ⊆ T, (∀ e ∈ T, ∃ s ∈ S, U s ⊆ F e) ∧
      ∀ w, (∀ s ∈ S, #(sep F (U s)) ≤ w) → ∀ v, #{s ∈ S | v ∈ U s} ≤ w + 1 := by
  classical
  induction T using Finset.strongInduction with
  | H T ih =>
  rcases T.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · exact ⟨∅, subset_rfl, by simp, by simp⟩
  let T' := T.filter fun e ↦ ¬ U e₀ ⊆ F e
  have hT' : T' ⊂ T := filter_ssubset.mpr ⟨e₀, he₀, not_not.mpr (hU e₀ he₀)⟩
  obtain ⟨S, hS, hcov, hfew⟩ := ih T' hT' fun e he ↦ hU e (hT'.subset he)
  refine ⟨insert e₀ S, insert_subset he₀ (hS.trans hT'.subset), fun e he ↦ ?_, fun w hw v ↦ ?_⟩
  · by_cases h : U e₀ ⊆ F e
    · exact ⟨e₀, mem_insert_self _ _, h⟩
    · obtain ⟨s, hs, h'⟩ := hcov e (mem_filter.mpr ⟨he, h⟩)
      exact ⟨s, mem_insert_of_mem hs, h'⟩
  · by_cases hv : v ∈ U e₀
    · -- Every other test at `v` comes from an edge in the support of the first one.
      have hsub : (insert e₀ S).filter (v ∈ U ·) ⊆ insert e₀ (sep F (U e₀)) := by
        intro s hs
        obtain ⟨hs, hvs⟩ := mem_filter.mp hs
        rcases mem_insert.mp hs with rfl | hs
        · exact mem_insert_self _ _
        · obtain ⟨hsT, hns⟩ := mem_filter.mp (hS hs)
          obtain ⟨u, hu, hus⟩ := not_subset.mp hns
          exact mem_insert_of_mem (mem_sep.mpr ⟨v, hv, u, hu, hU s hsT hvs, hus⟩)
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right (hw e₀ (mem_insert_self _ _)) 1))
    · rw [filter_insert, ite_eq_right hv]
      exact hfew w (fun s hs ↦ hw s (mem_insert_of_mem hs)) v

/-- **Lemma 2, counting.** If every vertex belongs to at most `w` tests, and the tests with `f` in
their support have at least `q` vertices in `F f`, there are at most `#(F f) w / q` of them. -/
theorem card_touching_le [DecidableEq E] {S : Finset E} {U : E → Finset V} {w q : ℕ}
    (hS : ∀ v, #{s ∈ S | v ∈ U s} ≤ w) (f : E)
    (hq : ∀ s ∈ S, f ∈ sep F (U s) → q ≤ #((U s).filter (· ∈ F f))) :
    #{s ∈ S | f ∈ sep F (U s)} * q ≤ #(F f) * w := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := {s ∈ S | f ∈ sep F (U s)}) (t := F f) (fun s v ↦ v ∈ U s)
  calc _ = ∑ _s ∈ S with f ∈ sep F (U _s), q := by simp
    _ ≤ ∑ s ∈ S with f ∈ sep F (U s), #(bipartiteAbove (fun s v ↦ v ∈ U s) (F f) s) := by
        refine sum_le_sum fun s hs ↦ ?_
        obtain ⟨hs, hf⟩ := mem_filter.mp hs
        refine (hq s hs hf).trans_eq (congrArg card ?_)
        ext v; simp [bipartiteAbove, and_comm]
    _ = _ := h
    _ ≤ ∑ _v ∈ F f, w := by
        refine sum_le_sum fun v _ ↦ (card_le_card ?_).trans (hS v)
        exact filter_subset_filter _ (filter_subset _ _)
    _ = _ := by simp

/-- The number of tests with `f` in their support, without a lower bound for the splits. -/
theorem card_touching_le' [DecidableEq E] {S : Finset E} {U : E → Finset V} {w : ℕ}
    (hS : ∀ v, #{s ∈ S | v ∈ U s} ≤ w) (f : E) :
    #{s ∈ S | f ∈ sep F (U s)} ≤ #(F f) * w := by
  have := card_touching_le (F := F) (q := 1) hS f fun s _ hf ↦ by
    obtain ⟨u, hu, -, -, huf, -⟩ := mem_sep.mp hf
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, huf⟩⟩
  simpa using this

/-! ### Classes A and B -/

/-- **Classes A and B.** Here `n = 2 ^ m`, and `U₀` has at least `n ^ 20 / c` vertices. It
contains a test with `M` independent blocks of size `n`, or a test of large rank, or a test of
class A: its rank and support are small, it is large, and every edge in its support contains many
of its vertices. -/
theorem classify (M s c : ℕ) : ∃ m₀, ∀ m ≥ m₀, ∀ {V E : Type} [DecidableEq V] [Finite V]
    [Fintype E] {F : E → Finset V} (U₀ : Finset V), (2 ^ m) ^ 20 ≤ c * #U₀ →
    (∃ U ⊆ U₀, #U ≤ M + 1 ∧ Nonempty (BlockTest F U M (2 ^ m))) ∨
    (∃ U ⊆ U₀, s * m + 5 ≤ rk F U ∧ #(sep F U) ≤ #U₀ * (2 ^ m) ^ 2) ∨
    ∃ U ⊆ U₀, rk F U ≤ s * m + 4 ∧ #(sep F U) ≤ (2 ^ m) ^ 3 ∧ (2 ^ m) ^ 19 ≤ #U ∧
      ∀ f ∈ sep F U, #U₀ ≤ 2 ^ m * #(U.filter (· ∈ F f)) := by
  obtain ⟨m₁, h₁⟩ := exists_linear_le (2 ^ (M + 2) * s) (2 ^ (M + 2) * 5)
  obtain ⟨m₂, h₂⟩ := exists_linear_le 0 (c * 2 ^ (M + 2))
  refine ⟨max m₁ m₂, fun m hm V E _ _ _ F U₀ hU₀ ↦ ?_⟩
  replace h₁ := h₁ m (le_of_max_le_left hm)
  replace h₂ := h₂ m (le_of_max_le_right hm)
  set n := 2 ^ m
  set K := s * m + 4
  rw [zero_mul, zero_add] at h₂
  have hK : 2 ^ (M + 2) * (K + 1) ≤ n := by
    calc _ = 2 ^ (M + 2) * s * m + 2 ^ (M + 2) * 5 := by simp only [K]; ring
      _ ≤ n := h₁
  have hM : 2 ^ (M + 2) ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos K)).trans hK
  have hKn : K + 1 ≤ n := (Nat.le_mul_of_pos_left _ (by positivity)).trans hK
  have hn : 0 < n := by positivity
  rcases repeated_columns (F := F) M n U₀ with h | ⟨U₁, hU₁, hcard, hdist⟩
  · exact Or.inl h
  right
  by_cases hrk : s * m + 5 ≤ rk F U₁
  · refine Or.inl ⟨U₁, hU₁, hrk, (card_sep_le hdist).trans ?_⟩
    refine Nat.mul_le_mul ((rk_le_card U₁).trans (card_le_card hU₁)) ?_
    rw [pow_two]
    exact Nat.mul_le_mul_right _ hM
  right
  replace hrk : rk F U₁ ≤ K := by simp only [K]; omega
  obtain ⟨U, hU, h1, h2, h3⟩ := exists_shrink (F := F) (2 * (K + 1)) #U₁ U₁
  have hhalf : #U₁ ≤ 2 * #U := by
    have : (K + 2) * #U₁ ≤ (K + 2) * (2 * #U) := by
      have := Nat.mul_le_mul_left #U₁ hrk
      nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  refine ⟨U, hU.trans hU₁, h2.trans hrk, ?_, ?_, fun f hf ↦ ?_⟩
  · calc #(sep F U) ≤ rk F U * (2 ^ (M + 2) * n) :=
          card_sep_le fun u hu v hv ↦ hdist u (hU hu) v (hU hv)
      _ ≤ n * (n * n) := Nat.mul_le_mul ((h2.trans hrk).trans (by omega))
          (Nat.mul_le_mul_right _ hM)
      _ = n ^ 3 := by ring
  · refine Nat.le_of_mul_le_mul_left (?_ : n * n ^ 19 ≤ n * #U) hn
    calc n * n ^ 19 = n ^ 20 := by ring
      _ ≤ c * #U₀ := hU₀
      _ ≤ c * (2 ^ M * (2 * #U)) :=
          Nat.mul_le_mul_left _ (hcard.trans (Nat.mul_le_mul_left _ hhalf))
      _ ≤ c * 2 ^ (M + 2) * #U := by
          rw [pow_add]; nlinarith [Nat.zero_le (c * 2 ^ M * #U)]
      _ ≤ n * #U := Nat.mul_le_mul_right _ h₂
  · calc #U₀ ≤ 2 ^ M * #U₁ := hcard
      _ ≤ 2 ^ M * (2 * (K + 1) * #(U.filter (· ∈ F f))) := Nat.mul_le_mul_left _ (h3 f hf).le
      _ ≤ 2 ^ (M + 2) * (K + 1) * #(U.filter (· ∈ F f)) := by
          rw [pow_add]; nlinarith [Nat.zero_le (2 ^ M * (K + 1) * #(U.filter (· ∈ F f)))]
      _ ≤ n * #(U.filter (· ∈ F f)) := Nat.mul_le_mul_right _ hK

/-! ### Close vertices -/

section Close

variable [DecidableEq E]

/-- Two vertices are close if they share at least a `1 / B` fraction of their edges. -/
def Close (F : E → Finset V) (B : ℕ) (u v : V) : Prop :=
  u ≠ v ∧ (inc F u ∩ inc F v).Nonempty ∧ #(inc F u) ≤ B * #(inc F u ∩ inc F v) ∧
    #(inc F v) ≤ B * #(inc F u ∩ inc F v)

theorem Close.symm {B : ℕ} {u v : V} (h : Close F B u v) : Close F B v u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [inter_comm] at h2 h3 h4
  exact ⟨h1.symm, h2, h4, h3⟩

/-- Every vertex is close to at most `B r` others. -/
theorem card_close_le [Fintype V] {B r : ℕ} (hr : ∀ e, #(F e) ≤ r) (v : V)
    [DecidablePred (Close F B v)] : #(univ.filter (Close F B v)) ≤ B * r := by
  rcases (univ.filter (Close F B v)).eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
  · simp [h]
  have hpos : 0 < #(inc F v) := by
    obtain ⟨-, ⟨f, hf⟩, -, -⟩ := (mem_filter.mp hu₀).2
    exact card_pos.mpr ⟨f, (mem_inter.mp hf).1⟩
  have hcount := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := univ.filter (Close F B v)) (t := inc F v) (fun u f ↦ u ∈ F f)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc #(univ.filter (Close F B v)) * #(inc F v)
      = ∑ _u ∈ univ.filter (Close F B v), #(inc F v) := by simp
    _ ≤ ∑ u ∈ univ.filter (Close F B v), B * #(inc F v ∩ inc F u) :=
        sum_le_sum fun u hu ↦ (mem_filter.mp hu).2.2.2.1
    _ = B * ∑ u ∈ univ.filter (Close F B v),
          #(bipartiteAbove (fun u f ↦ u ∈ F f) (inc F v) u) := by
        rw [mul_sum]
        refine sum_congr rfl fun u _ ↦ ?_
        congr 2
        ext f; simp [bipartiteAbove]
    _ = B * ∑ f ∈ inc F v, #(bipartiteBelow (fun u f ↦ u ∈ F f)
          (univ.filter (Close F B v)) f) := by rw [hcount]
    _ ≤ B * ∑ _f ∈ inc F v, r := by
        refine Nat.mul_le_mul_left _ (sum_le_sum fun f _ ↦ (card_le_card ?_).trans (hr f))
        intro u hu
        exact (mem_filter.mp hu).2
    _ = B * r * #(inc F v) := by simp; ring

/-- An edge affects at most `2 B r ^ 2` ordered close pairs. -/
theorem card_pairs_le [Finite V] {B r : ℕ} (hr : ∀ e, #(F e) ≤ r) {Ps : Finset (V × V)}
    (hPs : ∀ p ∈ Ps, Close F B p.1 p.2) (f : E) :
    #{p ∈ Ps | f ∈ diff F p.1 p.2} ≤ 2 * (B * r * r) := by
  classical
  have := Fintype.ofFinite V
  have hsub : {p ∈ Ps | f ∈ diff F p.1 p.2} ⊆
      (F f).biUnion (fun u ↦ (univ.filter (Close F B u)).image fun v ↦ (u, v)) ∪
      (F f).biUnion (fun v ↦ (univ.filter (Close F B v)).image fun u ↦ (u, v)) := by
    rintro ⟨u, v⟩ hp
    obtain ⟨hp, hf⟩ := mem_filter.mp hp
    have hc := hPs _ hp
    rw [mem_diff] at hf
    by_cases hu : u ∈ F f
    · exact mem_union_left _ (mem_biUnion.mpr ⟨u, hu, mem_image.mpr
        ⟨v, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v, by dsimp only at hf; tauto, mem_image.mpr
        ⟨u, mem_filter.mpr ⟨mem_univ _, hc.symm⟩, rfl⟩⟩)
  have hbound : ∀ g : V → V → V × V, #((F f).biUnion fun u ↦
      (univ.filter (Close F B u)).image (g u)) ≤ B * r * r := by
    intro g
    calc _ ≤ ∑ u ∈ F f, #((univ.filter (Close F B u)).image (g u)) := card_biUnion_le
      _ ≤ ∑ _u ∈ F f, B * r := sum_le_sum fun u _ ↦ card_image_le.trans (card_close_le hr u)
      _ = #(F f) * (B * r) := by simp
      _ ≤ r * (B * r) := Nat.mul_le_mul_right _ (hr f)
      _ = _ := by ring
  calc _ ≤ _ := (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ B * r * r + B * r * r := add_le_add (hbound fun u v ↦ (u, v)) (hbound fun v u ↦ (u, v))
    _ = _ := by ring

end Close

/-! ### Tests for edges with comparable degrees -/

/-- A set of vertices with comparable degrees contains a separated set of `M + 1` vertices, or at
least a `1 / (M + 1)` fraction of it is close to one of its vertices (or equal to it). -/
theorem exists_separated_or_cluster [DecidableEq E] {M C t : ℕ} {U₀ : Finset V}
    (hne : U₀.Nonempty)
    (hdeg : ∀ v ∈ U₀, t ≤ #(inc F v) ∧ #(inc F v) ≤ C * t) :
    (∃ U ⊆ U₀, Separated F U M C t) ∨
      ∃ w ∈ U₀, ∃ U ⊆ U₀, #U₀ ≤ (M + 1) * #U ∧ ∀ v ∈ U, v = w ∨ Close F (100 * M * C) v w := by
  classical
  rw [or_iff_not_imp_left]
  intro hno
  let far : Finset V → Prop := fun S ↦ ∀ u ∈ S, ∀ v ∈ S, ¬ Close F (100 * M * C) u v
  let 𝒮 := U₀.powerset.filter far
  obtain ⟨S, hS, hmax⟩ := exists_max_image 𝒮 card ⟨∅, by simp [𝒮, far]⟩
  obtain ⟨hSU, hsep⟩ := mem_filter.mp hS
  rw [mem_powerset] at hSU
  have hSM : #S ≤ M := by
    by_contra! hlt
    obtain ⟨U, hUS, hU⟩ := exists_subset_card_eq hlt
    refine hno ⟨U, hUS.trans hSU, hU, fun u hu ↦ (hdeg u (hSU (hUS hu))).1,
      fun u hu ↦ (hdeg u (hSU (hUS hu))).2, fun u hu v hv huv ↦ ?_⟩
    by_contra! hbig
    have hpos : 0 < #(inc F u ∩ inc F v) := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hbig
      omega
    have hle : C * t ≤ 100 * M * C * #(inc F u ∩ inc F v) := by
      calc C * t ≤ C * (100 * M * #(inc F u ∩ inc F v)) := Nat.mul_le_mul_left _ hbig.le
        _ = _ := by ring
    exact hsep u (hUS hu) v (hUS hv) ⟨huv, card_pos.mp hpos,
      (hdeg u (hSU (hUS hu))).2.trans hle, (hdeg v (hSU (hUS hv))).2.trans hle⟩
  have hnear : ∀ v ∈ U₀, ∃ w ∈ S, v = w ∨ Close F (100 * M * C) v w := by
    intro v hv
    by_contra! hfar
    have hvS : v ∉ S := fun h ↦ (hfar v h).1 rfl
    have hmem : insert v S ∈ 𝒮 := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hSU), fun a ha b hb hab ↦ ?_⟩
      rcases mem_insert.mp ha with rfl | ha'
      · rcases mem_insert.mp hb with rfl | hb'
        · exact hab.1 rfl
        · exact (hfar b hb').2 hab
      · rcases mem_insert.mp hb with rfl | hb'
        · exact (hfar a ha').2 hab.symm
        · exact hsep a ha' b hb' hab
    have := hmax _ hmem
    rw [card_insert_of_notMem hvS] at this
    omega
  choose! g hgS hg using hnear
  have hSne : S.Nonempty := hne.elim fun v hv ↦ ⟨_, hgS v hv⟩
  obtain ⟨w, hwS, hw⟩ := exists_max_image S (fun w ↦ #(U₀.filter (g · = w))) hSne
  refine ⟨w, hSU hwS, U₀.filter (g · = w), filter_subset _ _, ?_, fun v hv ↦ ?_⟩
  · calc #U₀ = ∑ z ∈ S, #(U₀.filter (g · = z)) :=
          card_eq_sum_card_fiberwise fun v hv ↦ hgS v hv
      _ ≤ ∑ _z ∈ S, #(U₀.filter (g · = w)) := sum_le_sum hw
      _ = #S * #(U₀.filter (g · = w)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨hv, hvw⟩ := mem_filter.mp hv
    exact hvw ▸ hg v hv

/-- A test of class A for an edge with `r` vertices. -/
def TestA (F : E → Finset V) (s m r : ℕ) (U : Finset V) : Prop :=
  rk F U ≤ s * m + 4 ∧ #(sep F U) ≤ (2 ^ m) ^ 3 ∧ (2 ^ m) ^ 19 ≤ #U ∧
    ∀ f ∈ sep F U, r ≤ (2 ^ m) ^ 2 * #(U.filter (· ∈ F f))

/-- A test of class B. -/
def TestB (F : E → Finset V) (M s m : ℕ) (U : Finset V) : Prop :=
  #(sep F U) ≤ (2 ^ m) ^ 401 ∧ (s * m + 5 ≤ rk F U ∨ Nonempty (BlockTest F U M (2 ^ m)))

/-- A test of class C. -/
def TestC (F : E → Finset V) (M m : ℕ) (U : Finset V) : Prop :=
  #(sep F U) ≤ (2 ^ m) ^ 1501 ∧ Nonempty (BlockTest F U M ((2 ^ m) ^ 400))

set_option exponentiation.threshold 2100 in
/-- **The choice of the tests.** If all vertices of an edge `e` have degrees between `t` and `C t`,
and close vertices of `e` have distance less than `n ^ 1500`, then `e` contains a test of class A,
B or C, or a separated set with `t ≥ n ^ 1500`. -/
theorem exists_test (M s C : ℕ) : ∃ m₀, ∀ m ≥ m₀, ∀ {V E : Type} [DecidableEq V] [Finite V]
    [Fintype E] [DecidableEq E] {F : E → Finset V} (e : E) (t : ℕ),
    (2 ^ m) ^ 20 ≤ #(F e) → #(F e) ≤ (2 ^ m) ^ 21 →
    (∀ v ∈ F e, t ≤ #(inc F v) ∧ #(inc F v) ≤ C * t) →
    (∀ u ∈ F e, ∀ v ∈ F e, Close F (100 * M * C) u v → #(diff F u v) < (2 ^ m) ^ 1500) →
    (∃ U ⊆ F e, TestA F s m #(F e) U) ∨ (∃ U ⊆ F e, TestB F M s m U) ∨
      (∃ U ⊆ F e, TestC F M m U) ∨ ∃ U ⊆ F e, Separated F U M C t ∧ (2 ^ m) ^ 1500 ≤ t := by
  obtain ⟨m₁, h₁⟩ := classify M s ((M + 1) * 2 ^ M)
  obtain ⟨m₂, h₂⟩ := exists_linear_le 0 ((M + 1) * 2 ^ (M + 2) * (2 * C + 2))
  refine ⟨max m₁ m₂, fun m hm V E _ _ _ _ F e t hr hr' hdeg hclose ↦ ?_⟩
  replace h₁ := @h₁ m (le_of_max_le_left hm) V E _ _ _ F
  replace h₂ := h₂ m (le_of_max_le_right hm)
  rw [zero_mul, zero_add] at h₂
  set n := 2 ^ m
  have hn : 0 < n := by positivity
  have hc₁ : (M + 1) * (2 * C + 2) ≤ n := by
    refine le_trans ?_ h₂
    calc (M + 1) * (2 * C + 2) = (M + 1) * 1 * (2 * C + 2) := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_two_pow
  have hc₂ : (M + 1) * 2 ^ (M + 2) ≤ n := (Nat.le_mul_of_pos_right _ (by omega)).trans h₂
  have hc₃ : (M + 1) * 2 ^ M ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (by omega))).trans hc₂
  have hne : (F e).Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hr)
  -- A large cluster, unless there is a separated set.
  by_cases hsep : (∃ U ⊆ F e, Separated F U M C t) ∧ n ^ 1500 ≤ t
  · obtain ⟨⟨U, hU, h⟩, ht⟩ := hsep
    exact Or.inr (Or.inr (Or.inr ⟨U, hU, h, ht⟩))
  obtain ⟨U₁, hU₁, hcard₁, hdist₁⟩ : ∃ U₁ ⊆ F e, #(F e) ≤ (M + 1) * #U₁ ∧
      ∀ u ∈ U₁, ∀ v ∈ U₁, #(diff F u v) ≤ (2 * C + 2) * n ^ 1500 := by
    by_cases ht : n ^ 1500 ≤ t
    · rcases exists_separated_or_cluster hne hdeg with h | ⟨w, hw, U, hU, h1, h2⟩
      · exact absurd ⟨h, ht⟩ hsep
      · have hw' : ∀ v ∈ U, #(diff F v w) ≤ n ^ 1500 := by
          intro v hv
          rcases h2 v hv with rfl | h
          · simp [diff]
          · exact (hclose v (hU hv) w hw h).le
        refine ⟨U, hU, h1, fun u hu v hv ↦ (card_diff_triangle u w v).trans ?_⟩
        rw [diff_comm w v]
        have := hw' u hu
        have := hw' v hv
        nlinarith [Nat.zero_le (C * n ^ 1500)]
    · refine ⟨F e, subset_rfl, Nat.le_mul_of_pos_left _ (Nat.succ_pos M), fun u hu v hv ↦ ?_⟩
      have hsub : diff F u v ⊆ inc F u ∪ inc F v := by
        intro f; simp only [mem_diff, mem_union, mem_inc]; tauto
      have h1 := (card_le_card hsub).trans (card_union_le _ _)
      have h2 := (hdeg u hu).2
      have h3 := (hdeg v hv).2
      have h4 : C * t ≤ C * n ^ 1500 := Nat.mul_le_mul_left _ (by omega)
      nlinarith [Nat.zero_le (n ^ 1500)]
  -- The first application of Lemma 1.
  rcases repeated_columns (F := F) M (n ^ 400) U₁ with ⟨U, hU, hUM, hT⟩ | ⟨U₂, hU₂, hcard₂, hdist₂⟩
  · refine Or.inr (Or.inr (Or.inl ⟨U, hU.trans hU₁, ?_, hT⟩))
    calc #(sep F U) ≤ rk F U * ((2 * C + 2) * n ^ 1500) :=
          card_sep_le fun u hu v hv ↦ hdist₁ u (hU hu) v (hU hv)
      _ ≤ (M + 1) * ((2 * C + 2) * n ^ 1500) := Nat.mul_le_mul_right _ ((rk_le_card U).trans hUM)
      _ = (M + 1) * (2 * C + 2) * n ^ 1500 := (mul_assoc _ _ _).symm
      _ ≤ n ^ 1501 := mul_pow_le hc₁ (by omega)
  -- The second application, and the reduction of the rank.
  have hcard : #(F e) ≤ (M + 1) * 2 ^ M * #U₂ := by
    calc _ ≤ _ := hcard₁
      _ ≤ (M + 1) * (2 ^ M * #U₂) := Nat.mul_le_mul_left _ hcard₂
      _ = _ := (mul_assoc _ _ _).symm
  have hU₂F := hU₂.trans hU₁
  rcases h₁ U₂ (hr.trans hcard) with
    ⟨U, hU, hUM, hT⟩ | ⟨U, hU, hrk, hs⟩ | ⟨U, hU, hrk, hs, hbig, hsp⟩
  · refine Or.inr (Or.inl ⟨U, hU.trans hU₂F, ?_, Or.inr hT⟩)
    calc #(sep F U) ≤ rk F U * (2 ^ (M + 2) * n ^ 400) :=
          card_sep_le fun u hu v hv ↦ hdist₂ u (hU hu) v (hU hv)
      _ ≤ (M + 1) * (2 ^ (M + 2) * n ^ 400) := Nat.mul_le_mul_right _ ((rk_le_card U).trans hUM)
      _ = (M + 1) * 2 ^ (M + 2) * n ^ 400 := (mul_assoc _ _ _).symm
      _ ≤ n ^ 401 := mul_pow_le hc₂ (by omega)
  · refine Or.inr (Or.inl ⟨U, hU.trans hU₂F, hs.trans ?_, Or.inl hrk⟩)
    calc #U₂ * n ^ 2 ≤ n ^ 21 * n ^ 2 := Nat.mul_le_mul_right _ ((card_le_card hU₂F).trans hr')
      _ = n ^ 23 := (pow_add _ _ _).symm
      _ ≤ n ^ 401 := Nat.pow_le_pow_right hn (by omega)
  · refine Or.inl ⟨U, hU.trans hU₂F, hrk, hs, hbig, fun f hf ↦ ?_⟩
    calc #(F e) ≤ (M + 1) * 2 ^ M * #U₂ := hcard
      _ ≤ n * (n * #(U.filter (· ∈ F f))) := Nat.mul_le_mul hc₃ (hsp f hf)
      _ = n ^ 2 * #(U.filter (· ∈ F f)) := by ring

end LittleGrasshopper.TwinFreeWeighting
