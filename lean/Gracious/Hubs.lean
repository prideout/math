/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Basic

/-!
# The hubs

The set `L` of big hubs, its closure `L₁`, and the set `H` of all hubs.

* `Sparse.exists_closure`: every set `S` lies in a set of at most `2 * #S` vertices such that every
  other vertex has at most `2 * C` neighbors in it.
* `exists_degree_gap`: there are two consecutive thresholds, from a given sequence, such that few
  edges meet a vertex with a degree between them.
* `exists_hubs`: `L` consists of two given vertices and the vertices above the higher threshold, and
  `H` contains all vertices with a degree between the thresholds, together with their neighbors. So
  the vertices of `H` that are not in `L` have few neighbors outside `H`.
-/

open Finset

namespace LittleGrasshopper.Gracious

variable {V : Type*} {G : SimpleGraph V}

open Classical in
/-- A vertex outside `S` with `d` neighbors in `S` adds `2 * d` ordered pairs. -/
theorem card_pairs_insert (G : SimpleGraph V) {S : Finset V} {v : V} (hv : v ∉ S) :
    #{p ∈ S ×ˢ S | G.Adj p.1 p.2} + 2 * #{w ∈ S | G.Adj v w} ≤
      #{p ∈ insert v S ×ˢ insert v S | G.Adj p.1 p.2} := by
  have hvv := G.loopless.irrefl v
  simp only [card_filter, sum_product, sum_insert hv, ite_eq_right hvv, sum_add_distrib,
    G.adj_comm _ v]
  omega

open Classical in
/-- **Closure.** Every set `S` lies in a set of at most `2 * #S` vertices such that every other
vertex has at most `2 * C` neighbors in it. -/
theorem Sparse.exists_closure [Finite V] {C : ℕ} (hG : Sparse C G) (S : Finset V) :
    ∃ S', S ⊆ S' ∧ #S' ≤ 2 * #S ∧ ∀ v ∉ S', #{w ∈ S' | G.Adj v w} ≤ 2 * C := by
  have := Fintype.ofFinite V
  obtain ⟨S', hS', hmax⟩ := exists_max_image (s := {T : Finset V | S ⊆ T ∧
    2 * ((2 * C + 1) * #T) ≤ #{p ∈ T ×ˢ T | G.Adj p.1 p.2} + 2 * ((2 * C + 1) * #S)}) (fun T ↦ #T)
    ⟨S, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hS' hmax
  refine ⟨S', hS'.1, ?_, fun v hv ↦ ?_⟩
  · have := hG S'
    nlinarith
  · by_contra! hlt
    have h1 := card_pairs_insert G hv
    have h2 := card_insert_of_notMem hv
    have := hmax (insert v S') ⟨hS'.1.trans (subset_insert v S'), by
      rw [h2, mul_add (2 * C + 1)]
      omega⟩
    omega

open Classical in
/-- **Thresholds with a gap.** For a decreasing sequence `θ`, one of the first `I` classes of
vertices with a degree in `[θ (i + 1) * m, θ i * m)` has a small sum of degrees. -/
theorem exists_degree_gap [Fintype V] (G : SimpleGraph V) {θ : ℕ → ℝ} (hθ : Antitone θ) {ξ : ℝ}
    {I : ℕ} (hI : 0 < I) (hξ : 2 ≤ ξ * I) : ∃ i < I,
      ∑ v with θ (i + 1) * G.edgeSet.ncard ≤ G.degree v ∧ (G.degree v : ℝ) < θ i * G.edgeSet.ncard,
        (G.degree v : ℝ) ≤ ξ * G.edgeSet.ncard := by
  set m : ℝ := (G.edgeSet.ncard : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hdeg : ∑ v, (G.degree v : ℝ) = 2 * m := by
    rw [hm, Set.ncard_eq_toFinset_card']
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  let g : ℕ → ℝ := fun i ↦ ∑ v with (G.degree v : ℝ) < θ i * m, (G.degree v : ℝ)
  have hg : ∀ i, ∑ v with θ (i + 1) * m ≤ G.degree v ∧ (G.degree v : ℝ) < θ i * m,
      (G.degree v : ℝ) = g i - g (i + 1) := fun i ↦ by
    have hle : θ (i + 1) * m ≤ θ i * m := mul_le_mul_of_nonneg_right (hθ i.le_succ) hm0
    simp only [g, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> first | (simp; done) | (exfalso; grind)
  obtain ⟨i, hi, h⟩ := exists_le_of_sum_le (s := range I) (f := fun i ↦ g i - g (i + 1))
    (g := fun _ ↦ ξ * m) (nonempty_range_iff.2 hI.ne') (by
      rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul]
      have h1 : g 0 ≤ 2 * m := hdeg ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ ↦ Nat.cast_nonneg _
      have h2 : 0 ≤ g I := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith)
  exact ⟨i, mem_range.1 hi, (hg i).trans_le h⟩

open Classical in
/-- The number of vertices with two neighbors in `L`. -/
theorem card_two_neighbors_le [Fintype V] {c : ℝ} (hc : 0 ≤ c) (hG : CommonNeighborsLE c G)
    (L : Finset V) :
    (#{w | ∃ x ∈ L, ∃ x' ∈ L, x ≠ x' ∧ G.Adj w x ∧ G.Adj w x'} : ℝ) ≤ (#L : ℝ) ^ 2 * c := by
  have hsub : ({w | ∃ x ∈ L, ∃ x' ∈ L, x ≠ x' ∧ G.Adj w x ∧ G.Adj w x'} : Finset V) ⊆
      L.offDiag.biUnion fun p ↦ (G.commonNeighbors p.1 p.2).toFinset := by
    intro w hw
    obtain ⟨x, hx, x', hx', hne, h, h'⟩ := (mem_filter.1 hw).2
    exact mem_biUnion.2 ⟨(x, x'), mem_offDiag.2 ⟨hx, hx', hne⟩, by
      simpa [SimpleGraph.mem_commonNeighbors] using ⟨h.symm, h'.symm⟩⟩
  have h1 : (#(L.offDiag.biUnion fun p ↦ (G.commonNeighbors p.1 p.2).toFinset) : ℝ) ≤
      ∑ p ∈ L.offDiag, (#(G.commonNeighbors p.1 p.2).toFinset : ℝ) := by
    exact_mod_cast card_biUnion_le
  have h2 : ∑ p ∈ L.offDiag, (#(G.commonNeighbors p.1 p.2).toFinset : ℝ) ≤ #L.offDiag • c :=
    sum_le_card_nsmul _ _ _ fun p hp ↦ by
      rw [← Set.ncard_eq_toFinset_card']
      exact hG p.1 p.2 (mem_offDiag.1 hp).2.2
  have h3 : (#L.offDiag : ℝ) ≤ (#L : ℝ) ^ 2 := by
    rw [offDiag_card]
    exact_mod_cast (Nat.sub_le _ _).trans (sq _).ge
  rw [nsmul_eq_mul] at h2
  calc _ ≤ _ := Nat.cast_le.2 (card_le_card hsub)
    _ ≤ _ := h1.trans h2
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hc

open Classical in
/-- The bound on the number of big hubs and their closure for the threshold `θ`. -/
theorem card_big_le [Fintype V] (G : SimpleGraph V) {θ : ℝ} (hθ : 0 < θ)
    (hm : 0 < G.edgeSet.ncard) (a b : V) :
    #(insert a (insert b (univ.filter fun v ↦ θ * G.edgeSet.ncard ≤ G.degree v))) ≤
      2 + ⌊2 / θ⌋₊ := by
  have hm' : (0 : ℝ) < G.edgeSet.ncard := by exact_mod_cast hm
  have hdeg : ∑ v, (G.degree v : ℝ) = 2 * G.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have h1 : #{v | θ * G.edgeSet.ncard ≤ G.degree v} • (θ * G.edgeSet.ncard) ≤
      ∑ v with θ * G.edgeSet.ncard ≤ G.degree v, (G.degree v : ℝ) :=
    card_nsmul_le_sum _ _ _ fun v hv ↦ (mem_filter.1 hv).2
  have h2 : ∑ v with θ * G.edgeSet.ncard ≤ G.degree v, (G.degree v : ℝ) ≤ 2 * G.edgeSet.ncard :=
    hdeg ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have h3 : #{v | θ * G.edgeSet.ncard ≤ G.degree v} ≤ ⌊2 / θ⌋₊ := by
    rw [Nat.le_floor_iff (by positivity), le_div_iff₀ hθ]
    rw [nsmul_eq_mul, ← mul_assoc] at h1
    exact le_of_mul_le_mul_right (h1.trans h2) hm'
  have h4 := card_insert_le a (insert b (univ.filter fun v ↦ θ * G.edgeSet.ncard ≤ G.degree v))
  have h5 := card_insert_le b (univ.filter fun v ↦ θ * G.edgeSet.ncard ≤ G.degree v)
  omega

open Classical in
/-- **The hubs.** The set `L` contains the vertices with the largest degrees, `L₁` is its closure,
and `H` is the set of all hubs. The degrees from `H \ L` to the other vertices are small in terms of
the size of `L₁`. -/
theorem exists_hubs (C K : ℕ) {κ : ℝ} (hκ : 0 < κ) (Θ : ℕ → ℝ) (hΘ : ∀ n, 0 < Θ n) :
    ∃ Λ₀ : ℕ, ∃ η > (0 : ℝ), ∃ m₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → Sparse C G → Fragments (κ / 8) K G → m₀ ≤ G.edgeSet.ncard →
      CommonNeighborsLE (η * G.edgeSet.ncard) G → ∀ a₀ b₀ : V,
      ∃ Λ ≤ Λ₀, ∃ L L₁ H : Finset V, a₀ ∈ L ∧ b₀ ∈ L ∧ L ⊆ L₁ ∧ L₁ ⊆ H ∧ #L₁ ≤ Λ ∧
        (#H : ℝ) ≤ κ * G.edgeSet.ncard ∧
        (∀ v ∉ L₁, #{w ∈ L₁ | G.Adj v w} ≤ 2 * C) ∧
        (∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C) ∧
        (∀ w ∉ H, ∀ x ∈ L, ∀ x' ∈ L, G.Adj w x → G.Adj w x' → x = x') ∧
        (∀ h ∈ H, h ∉ L → (#{w | w ∉ H ∧ G.Adj h w} : ℝ) ≤ Θ Λ * G.edgeSet.ncard) ∧
        ∀ S : Finset V, Disjoint S H → (G.induce (S : Set V)).Connected → #S ≤ K := by
  -- the thresholds
  let lam : ℝ → ℕ := fun θ ↦ 2 * (2 + ⌊2 / θ⌋₊)
  let θ : ℕ → ℝ := fun i ↦ i.rec 1 fun _ θ ↦ min (Θ (lam θ)) θ
  have hθs : ∀ i, θ (i + 1) = min (Θ (lam (θ i))) (θ i) := fun _ ↦ rfl
  have hθ0 : ∀ i, 0 < θ i := fun i ↦ by
    induction i with
    | zero => exact one_pos
    | succ i ih => exact hθs i ▸ lt_min (hΘ _) ih
  have hθ : Antitone θ := antitone_nat_of_succ_le fun i ↦ hθs i ▸ min_le_right _ _
  obtain ⟨I, hI⟩ := exists_nat_ge (32 / κ)
  have hI0 : 0 < I := by
    have : (0 : ℝ) < I := lt_of_lt_of_le (by positivity) hI
    exact_mod_cast this
  let Λ₀ : ℕ := (range I).sup fun i ↦ lam (θ i)
  refine ⟨Λ₀, κ / (16 * (Λ₀ + 1) ^ 2), by positivity, max 1 ⌈16 * Λ₀ / κ⌉₊, ?_⟩
  intro V _ G hc hsp ⟨F, hFc, hF⟩ hm₀ hcn a₀ b₀
  set m : ℝ := (G.edgeSet.ncard : ℝ) with hm
  have hm1 : 1 ≤ G.edgeSet.ncard := (le_max_left _ _).trans hm₀
  have hm1' : (1 : ℝ) ≤ m := by rw [hm]; exact_mod_cast hm1
  have hmΛ : Λ₀ ≤ κ * m / 16 := by
    have := (Nat.le_ceil (16 * Λ₀ / κ)).trans (Nat.cast_le.2 ((le_max_right _ _).trans hm₀))
    rw [div_le_iff₀ hκ] at this
    linarith
  have hn : (Fintype.card V : ℝ) ≤ m + 1 := by
    have := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
    rw [hm]
    exact_mod_cast this
  obtain ⟨i, hiI, hgap⟩ := exists_degree_gap G hθ (ξ := κ / 16) hI0 (by
    rw [div_le_iff₀ hκ] at hI
    linarith)
  rw [← hm] at hgap
  -- the big hubs and their closure
  set L : Finset V := insert a₀ (insert b₀ (univ.filter fun v ↦ θ i * m ≤ G.degree v)) with hL
  have hLc : #L ≤ 2 + ⌊2 / θ i⌋₊ := card_big_le G (hθ0 i) hm1 a₀ b₀
  obtain ⟨L₁, hLL₁, hL₁c, hL₁⟩ := hsp.exists_closure L
  have hΛ : lam (θ i) ≤ Λ₀ := le_sup (f := fun i ↦ lam (θ i)) (mem_range.2 hiI)
  have hL₁Λ : #L₁ ≤ lam (θ i) := hL₁c.trans (Nat.mul_le_mul_left 2 hLc)
  -- the vertices with a degree between the thresholds, and their neighbors
  set M : Finset V := {v | θ (i + 1) * m ≤ G.degree v ∧ (G.degree v : ℝ) < θ i * m} with hM
  have hMc : (#M : ℝ) ≤ κ / 16 * m := by
    refine le_trans ?_ hgap
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun v hv ↦ ?_
    have : (0 : ℝ) < G.degree v :=
      lt_of_lt_of_le (mul_pos (hθ0 (i + 1)) (zero_lt_one.trans_le hm1')) (mem_filter.1 hv).2.1
    exact_mod_cast this
  have hNc : (#(M.biUnion fun v ↦ G.neighborFinset v) : ℝ) ≤ κ / 16 * m := by
    refine le_trans ?_ hgap
    exact_mod_cast card_biUnion_le
  -- the vertices with two neighbors in `L`
  set Z : Finset V := {w | ∃ x ∈ L, ∃ x' ∈ L, x ≠ x' ∧ G.Adj w x ∧ G.Adj w x'} with hZ
  have hZc : (#Z : ℝ) ≤ κ * m / 16 := by
    refine (card_two_neighbors_le (by positivity) hcn L).trans ?_
    have h1 : (#L : ℝ) ≤ Λ₀ + 1 := by
      have := (card_le_card hLL₁).trans (hL₁Λ.trans hΛ)
      exact_mod_cast this.trans (Nat.le_succ _)
    calc (#L : ℝ) ^ 2 * (κ / (16 * (Λ₀ + 1) ^ 2) * m)
        ≤ (Λ₀ + 1 : ℝ) ^ 2 * (κ / (16 * (Λ₀ + 1) ^ 2) * m) := by gcongr
      _ = κ * m / 16 := by field_simp
  obtain ⟨H, hSH, hHc, hH⟩ := hsp.exists_closure
    (L₁ ∪ (F ∪ (Z ∪ (M ∪ M.biUnion fun v ↦ G.neighborFinset v))))
  simp only [union_subset_iff] at hSH
  obtain ⟨hL₁H, hFH, hZH, hMH, hNH⟩ := hSH
  refine ⟨lam (θ i), hΛ, L, L₁, H, by simp [hL], by simp [hL], hLL₁, hL₁H, hL₁Λ, ?_, hL₁, hH,
    fun w hw x hx x' hx' h h' ↦ ?_, fun h hh hhL ↦ ?_, fun S hS ↦ hF S (hS.mono_right hFH)⟩
  · have h1 := card_union_le L₁ (F ∪ (Z ∪ (M ∪ M.biUnion fun v ↦ G.neighborFinset v)))
    have h2 := card_union_le F (Z ∪ (M ∪ M.biUnion fun v ↦ G.neighborFinset v))
    have h3 := card_union_le Z (M ∪ M.biUnion fun v ↦ G.neighborFinset v)
    have h4 := card_union_le M (M.biUnion fun v ↦ G.neighborFinset v)
    have h5 : #H ≤ 2 * (#L₁ + (#F + (#Z + (#M + #(M.biUnion fun v ↦ G.neighborFinset v))))) := by
      omega
    have h6 : (#H : ℝ) ≤
        2 * (#L₁ + (#F + (#Z + (#M + #(M.biUnion fun v ↦ G.neighborFinset v))))) := by
      exact_mod_cast h5
    have h7 : (#L₁ : ℝ) ≤ Λ₀ := by exact_mod_cast hL₁Λ.trans hΛ
    have h8 : (#F : ℝ) ≤ κ / 8 * (2 * m) := hFc.trans (by gcongr; linarith)
    linarith
  · by_contra hne
    exact hw (hZH (mem_filter.2 ⟨mem_univ w, x, hx, x', hx', hne, h, h'⟩))
  · have hlt : (G.degree h : ℝ) < θ i * m := by
      by_contra! hle
      exact hhL (by simp [hL, hle])
    obtain hle | hlt' := le_or_gt (θ (i + 1) * m) (G.degree h)
    · have : #{w | w ∉ H ∧ G.Adj h w} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun w _ ⟨hw, hhw⟩ ↦ hw (hNH (mem_biUnion.2 ⟨h, mem_filter.2 ⟨mem_univ h, hle, hlt⟩,
          (G.mem_neighborFinset h w).2 hhw⟩))
      rw [this, Nat.cast_zero]
      exact mul_nonneg (hΘ _).le (by linarith)
    · have h1 : #{w | w ∉ H ∧ G.Adj h w} ≤ G.degree h := by
        rw [← G.card_neighborFinset_eq_degree]
        exact card_le_card fun w hw ↦ (G.mem_neighborFinset h w).2 (mem_filter.1 hw).2.2
      calc (#{w | w ∉ H ∧ G.Adj h w} : ℝ) ≤ G.degree h := Nat.cast_le.2 h1
        _ ≤ θ (i + 1) * m := hlt'.le
        _ ≤ Θ (lam (θ i)) * m := by
          rw [hθs]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)

end LittleGrasshopper.Gracious
