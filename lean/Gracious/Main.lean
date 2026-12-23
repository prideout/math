/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Separator
import Gracious.Complete

/-!
# From the main step to Theorem 1

The main step labels the hubs and most of the pieces. This file completes such a labeling, which
gives both parts of Theorem 1 for the classes of graphs with the properties (P1) and (P2), and then
for graphs without a fixed complete minor. In part 2, some labels near the ends must remain unused
by the vertices of each side. If necessary, a cheap set of pieces loses its labels.
-/

open Finset

namespace LittleGrasshopper.Gracious

open Classical in
/-- The main step: a labeling of most of the graph. The set `H` contains the hubs, the function `pc`
divides the other vertices into small pieces without edges between them, and the pieces in `M` are
labeled. -/
def PartialLabelings : Prop :=
  ∀ (C : ℕ) (K : ℝ → ℕ) (ε ζ lam₁ : ℝ), 0 < ε → 0 < ζ → 0 < lam₁ →
    ∃ lam : ℝ, 0 < lam ∧ lam ≤ lam₁ ∧ ∃ k : ℕ, ∃ η > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (A : Set V),
        G.Connected → (∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) → Sparse C G →
        (∀ κ > 0, Fragments κ (K κ) G) → m₀ ≤ G.edgeSet.ncard →
        CommonNeighborsLE (η * G.edgeSet.ncard) G → ∀ a₀ ∈ A, ∀ b₀ ∉ A,
        ∀ (N : ℕ) (φ : ℝ), 0 ≤ φ → φ ≤ 1 → (1 + ε) * φ * G.edgeSet.ncard ≤ N →
        G.edgeSet.ncard ≤ N → N ≤ 2 * G.edgeSet.ncard →
        ∃ (H : Finset V) (pc : V → V) (M : Finset V) (f : V → ℕ),
          PartialLabeling G A H (univ.filter fun v ↦ v ∈ H ∨ pc v ∈ M) N ⌊lam * N⌋₊ f ∧
          a₀ ∈ H ∧ b₀ ∈ H ∧ f a₀ = 0 ∧ f b₀ = N ∧
          (∀ x y, G.Adj x y → x ∉ H → y ∉ H → pc x = pc y) ∧
          (∀ P, #{v | v ∉ H ∧ pc v = P} ≤ k) ∧
          (∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C) ∧
          (#H : ℝ) ≤ ζ * lam * G.edgeSet.ncard ∧
          (#{p : V × V | p.1 ∈ A ∧ G.Adj p.1 p.2 ∧ ((p.1 ∉ H ∧ pc p.1 ∉ M) ∨
            (p.2 ∉ H ∧ pc p.2 ∉ M))} : ℝ) ≤ (1 - φ + ζ * lam) * G.edgeSet.ncard

/-! ## Groups of pieces -/

/-- A part of a sum that is just large enough. -/
theorem exists_subset_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) {k U : ℕ}
    (hk : ∀ i ∈ s, a i ≤ k) (h : U ≤ ∑ i ∈ s, a i) :
    ∃ Q ⊆ s, U ≤ ∑ i ∈ Q, a i ∧ ∑ i ∈ Q, a i ≤ U + k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, h, by simp⟩
  | insert i s hi ih =>
    by_cases hU : U ≤ ∑ j ∈ s, a j
    · obtain ⟨Q, hQ, hQ'⟩ := ih (fun j hj ↦ hk j (mem_insert_of_mem hj)) hU
      exact ⟨Q, hQ.trans (subset_insert _ _), hQ'⟩
    · refine ⟨insert i s, subset_rfl, h, ?_⟩
      rw [sum_insert hi]
      have := hk i (mem_insert_self _ _)
      omega

/-- A part of a sum that is large for `a` and cheap for `c`. -/
theorem exists_cheap_subset {ι : Type*} (s : Finset ι) (a c : ι → ℕ) {k U t : ℕ}
    (hk : ∀ i ∈ s, a i ≤ k) (h : t * (U + k) ≤ ∑ i ∈ s, a i) (ht : 0 < t) :
    ∃ Q ⊆ s, U ≤ ∑ i ∈ Q, a i ∧ t * ∑ i ∈ Q, c i ≤ ∑ i ∈ s, c i := by
  classical
  induction t, ht using Nat.le_induction generalizing s with
  | base => exact ⟨s, subset_rfl, by omega, by omega⟩
  | succ t ht ih =>
    have ht' : 0 < t := ht
    rw [add_mul, one_mul] at h
    obtain ⟨Q, hQ, hQ₁, hQ₂⟩ := exists_subset_sum_le s a hk (by omega : U ≤ _)
    have hsa := sum_sdiff (f := a) hQ
    have hsc := sum_sdiff (f := c) hQ
    obtain ⟨Q', hQ', hQ₁', hQ₂'⟩ := ih (s \ Q) (fun i hi ↦ hk i (mem_sdiff.1 hi).1) (by omega)
    by_cases hc : (t + 1) * ∑ i ∈ Q, c i ≤ ∑ i ∈ s, c i
    · exact ⟨Q, hQ, hQ₁, hc⟩
    · refine ⟨Q', hQ'.trans sdiff_subset, hQ₁', le_of_mul_le_mul_left ?_ ht'⟩
      rw [not_le] at hc
      nlinarith

/-! ## Edges at the pieces without labels -/

section Pieces

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A : Set V} {H M : Finset V} {pc : V → V}

open Classical in
/-- The hubs and the vertices of the pieces in `M`. -/
noncomputable def labeled (H : Finset V) (pc : V → V) (M : Finset V) : Finset V :=
  univ.filter fun v ↦ v ∈ H ∨ pc v ∈ M

theorem notMem_labeled {v : V} : v ∉ labeled H pc M ↔ v ∉ H ∧ pc v ∉ M := by
  simp [labeled]

open Classical in
/-- The edges, with their ends in the order given by `A`. -/
noncomputable def edgePairs (G : SimpleGraph V) (A : Set V) : Finset (V × V) :=
  {p | p.1 ∈ A ∧ G.Adj p.1 p.2}

open Classical in
/-- The edges at the pieces that are not in `M`. -/
noncomputable def barePairs (G : SimpleGraph V) (A : Set V) (H : Finset V) (pc : V → V)
    (M : Finset V) : Finset (V × V) :=
  {p | p.1 ∈ A ∧ G.Adj p.1 p.2 ∧ ((p.1 ∉ H ∧ pc p.1 ∉ M) ∨ (p.2 ∉ H ∧ pc p.2 ∉ M))}

open Classical in
theorem card_edgePairs (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) :
    #(edgePairs G A) = G.edgeSet.ncard := by
  refine le_antisymm ?_ (ncard_edgeSet_le hG)
  rw [← card_image_of_injOn (f := fun p : V × V ↦ s(p.1, p.2)), ← Set.ncard_coe_finset]
  · refine Set.ncard_le_ncard (fun e he ↦ ?_) (Set.toFinite _)
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem_coe.1 he)
    exact (mem_filter.1 hp).2.2
  · intro p hp q hq h
    obtain ⟨-, hpA, hpp⟩ := mem_filter.1 (mem_coe.1 hp)
    obtain ⟨-, hqA, hqq⟩ := mem_filter.1 (mem_coe.1 hq)
    rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Prod.ext h₁ h₂
    · exact absurd (h₁ ▸ hpA) ((hG _ _ hqq).1 hqA)

open Classical in
/-- Every vertex without a label is on an edge at a piece that is not in `M`. -/
theorem card_compl_labeled_le (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (hadj : ∀ v, ∃ w, G.Adj v w) : #(labeled H pc M)ᶜ ≤ 2 * #(barePairs G A H pc M) := by
  have hsub : (labeled H pc M)ᶜ ⊆
      (barePairs G A H pc M).image Prod.fst ∪ (barePairs G A H pc M).image Prod.snd := by
    intro v hv
    have hv' := notMem_labeled.1 (mem_compl.1 hv)
    obtain ⟨w, hw⟩ := hadj v
    by_cases hvA : v ∈ A
    · exact mem_union_left _ (mem_image.2 ⟨(v, w),
        mem_filter.2 ⟨mem_univ _, hvA, hw, .inl hv'⟩, rfl⟩)
    · have hwA : w ∈ A := not_not.1 fun h ↦ hvA ((hG v w hw).2 h)
      exact mem_union_right _ (mem_image.2 ⟨(w, v),
        mem_filter.2 ⟨mem_univ _, hwA, hw.symm, .inr hv'⟩, rfl⟩)
  have h₁ := (card_le_card hsub).trans (card_union_le _ _)
  have h₂ := card_image_le (s := barePairs G A H pc M) (f := Prod.fst)
  have h₃ := card_image_le (s := barePairs G A H pc M) (f := Prod.snd)
  omega

open Classical in
/-- Remove the labels of a cheap set of pieces, so that at least `U` vertices with the property `X`
have no label. -/
theorem exists_remove (hpc : ∀ x y, G.Adj x y → x ∉ H → y ∉ H → pc x = pc y) {k U t : ℕ}
    (hk : ∀ P, #{v | v ∉ H ∧ pc v = P} ≤ k) (X : V → Prop) (ht : 0 < t)
    (h : t * (U + k) + U + #H ≤ #{v | X v}) :
    ∃ M' ⊆ M, U ≤ #{v | v ∉ labeled H pc M' ∧ X v} ∧
      t * #(barePairs G A H pc M') ≤ t * #(barePairs G A H pc M) + #(edgePairs G A) := by
  by_cases hU : U ≤ #{v | v ∉ labeled H pc M ∧ X v}
  · exact ⟨M, subset_rfl, hU, Nat.le_add_right _ _⟩
  -- the numbers of vertices with the property `X` in the pieces, and of edges at the pieces
  obtain ⟨a, ha⟩ : ∃ a : V → ℕ, ∀ P, a P = #{v | (v ∉ H ∧ X v) ∧ pc v = P} := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : V → Finset (V × V), ∀ P, c P =
    {p ∈ edgePairs G A | (p.1 ∉ H ∧ pc p.1 = P) ∨ (p.2 ∉ H ∧ pc p.2 = P)} := ⟨_, fun _ ↦ rfl⟩
  have hsum : ∀ Q : Finset V, ∑ P ∈ Q, a P = #{v | (v ∉ H ∧ X v) ∧ pc v ∈ Q} := by
    intro Q
    rw [card_eq_sum_card_fiberwise (f := pc) (t := Q) fun v hv ↦ (mem_filter.1 hv).2.2]
    refine sum_congr rfl fun P hP ↦ ?_
    rw [ha, filter_filter]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h₁, rfl⟩; exact ⟨⟨h₁, hP⟩, rfl⟩
    · exact fun h ↦ ⟨h.1.1, h.2⟩
  have hlarge : t * (U + k) ≤ ∑ P ∈ M, a P := by
    rw [hsum]
    have hsub : ({v | X v} : Finset V) ⊆ (H ∪ ({v | v ∉ labeled H pc M ∧ X v} : Finset V)) ∪
        ({v | (v ∉ H ∧ X v) ∧ pc v ∈ M} : Finset V) := by
      intro v hv
      simp only [mem_union, mem_filter, mem_univ, true_and, notMem_labeled] at hv ⊢
      tauto
    have h₁ := (card_le_card hsub).trans (card_union_le _ _)
    have h₂ := card_union_le H ({v | v ∉ labeled H pc M ∧ X v} : Finset V)
    omega
  obtain ⟨Q, hQ, hQ₁, hQ₂⟩ := exists_cheap_subset M a (fun P ↦ #(c P)) (fun P _ ↦ ha P ▸
    (card_le_card fun v hv ↦ by
      simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact ⟨hv.1.1, hv.2⟩).trans (hk P))
    hlarge ht
  refine ⟨M \ Q, sdiff_subset, hQ₁.trans ?_, ?_⟩
  · rw [hsum]
    refine card_le_card fun v hv ↦ ?_
    simp only [mem_filter, mem_univ, true_and, notMem_labeled, mem_sdiff, not_and, not_not] at hv ⊢
    exact ⟨⟨hv.1.1, fun _ ↦ hv.2⟩, hv.1.2⟩
  · -- every edge is at no more than one piece
    have hdisj : ∑ P ∈ M, #(c P) ≤ #(edgePairs G A) := by
      rw [← card_biUnion]
      · refine card_le_card (biUnion_subset.2 fun P _ ↦ ?_)
        rw [hc]; exact filter_subset _ _
      · intro P _ P' _ hPP'
        refine disjoint_left.2 fun p hp hp' ↦ hPP' ?_
        rw [hc, mem_filter] at hp hp'
        have hadj := (mem_filter.1 hp.1).2.2
        rcases hp.2 with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;> rcases hp'.2 with ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩
        · rfl
        · exact hpc _ _ hadj h₁ h₂
        · exact (hpc _ _ hadj h₂ h₁).symm
        · rfl
    have hsub : barePairs G A H pc (M \ Q) ⊆ barePairs G A H pc M ∪ Q.biUnion c := by
      intro p hp
      simp only [barePairs, edgePairs, hc, mem_union, mem_biUnion, mem_filter, mem_univ, true_and,
        mem_sdiff, not_and, not_not] at hp ⊢
      obtain ⟨hpA, hpp, h₁ | h₁⟩ := hp
      · by_cases hM : pc p.1 ∈ M
        · exact .inr ⟨pc p.1, h₁.2 hM, ⟨hpA, hpp⟩, .inl ⟨h₁.1, rfl⟩⟩
        · exact .inl ⟨hpA, hpp, .inl ⟨h₁.1, hM⟩⟩
      · by_cases hM : pc p.2 ∈ M
        · exact .inr ⟨pc p.2, h₁.2 hM, ⟨hpA, hpp⟩, .inr ⟨h₁.1, rfl⟩⟩
        · exact .inl ⟨hpA, hpp, .inr ⟨h₁.1, hM⟩⟩
    have h₁ := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    have h₂ := Nat.mul_le_mul_left t h₁
    rw [mul_add] at h₂
    omega

end Pieces

/-! ## The two parts -/

theorem PartialLabeling.mono {V : Type*} {G : SimpleGraph V} {A : Set V} {H S S' : Finset V}
    {N U : ℕ} {f : V → ℕ} (hf : PartialLabeling G A H S N U f) (hH : H ⊆ S') (hS : S' ⊆ S) :
    PartialLabeling G A H S' N U f where
  sub := hH
  injOn u hu v hv := hf.injOn u (hS hu) v (hS hv)
  hub_low := hf.hub_low
  hub_high := hf.hub_high
  piece v hv := hf.piece v (hS hv)
  lt x hx y hy := hf.lt x (hS hx) y (hS hy)
  hub_sum := hf.hub_sum
  length_inj x hx y hy x' hx' y' hy' := hf.length_inj x (hS hx) y (hS hy) x' (hS hx') y' (hS hy')
  length_le x hx y hy := hf.length_le x (hS hx) y (hS hy)

section Parts

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A : Set V} {H M : Finset V} {pc : V → V}
  {N U C : ℕ} {f : V → ℕ}

open Classical in
theorem subset_labeled : H ⊆ labeled H pc M := fun _ hv ↦ mem_filter.2 ⟨mem_univ _, .inl hv⟩

theorem labeled_mono {M' : Finset V} (h : M' ⊆ M) : labeled H pc M' ⊆ labeled H pc M := by
  intro v hv
  simp only [labeled, mem_filter, mem_univ, true_and] at hv ⊢
  exact hv.imp_right fun hv ↦ h hv

open Classical in
theorem mem_hubs_of_adj (hpc : ∀ x y, G.Adj x y → x ∉ H → y ∉ H → pc x = pc y) :
    ∀ v ∉ labeled H pc M, ∀ w ∈ labeled H pc M, G.Adj v w → w ∈ H := by
  intro v hv w hw hvw
  by_contra hwH
  rw [notMem_labeled] at hv
  have hwM := (mem_filter.1 hw).2.resolve_left hwH
  exact hv.2 (hpc v w hvw hv.1 hwH ▸ hwM)

open Classical in
/-- Part 1 for a graph with few vertices outside the labeled pieces. -/
theorem PartialLabeling.exists_part_one (hf : PartialLabeling G A H (labeled H pc M) N U f)
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (hadj : ∀ v, ∃ w, G.Adj v w) (hC : Sparse C G)
    (hpc : ∀ x y, G.Adj x y → x ∉ H → y ∉ H → pc x = pc y)
    (hH : ∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C) (hU : 0 < U) (hN : 20 * U ≤ N)
    (hcap : 2 * ((8 * C ^ 2 + 1) * (#H + 2 * #(barePairs G A H pc M))) ≤ 3 * U) :
    ∃ g : V → ℕ, IsGracious G A g N ∧ (∀ v ∈ H, g v = f v) ∧
      Set.InjOn (length g) G.edgeSet := by
  have hT : #(H ∪ (labeled H pc M)ᶜ) ≤ #H + 2 * #(barePairs G A H pc M) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_compl_labeled_le hG hadj) _)
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := hf.exists_complete hU hN hG hC (mem_hubs_of_adj hpc) hH (by
    refine le_trans (Nat.mul_le_mul_left 2 ?_) hcap
    refine le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hC _)) _) ?_
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ hT)
    ring)
  exact ⟨g, hg₁, fun v hv ↦ hg₂ v (subset_labeled hv), hg₃⟩

open Classical in
/-- Part 2 for a graph with enough vertices without labels on each side. -/
theorem PartialLabeling.exists_part_two (hf : PartialLabeling G A H (labeled H pc M) N U f)
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (hC : Sparse C G)
    (hpc : ∀ x y, G.Adj x y → x ∉ H → y ∉ H → pc x = pc y) (hU : 0 < U) (hN : 20 * U ≤ N)
    (hn : Fintype.card V ≤ N + 1)
    (hA : U + Fintype.card V ≤ #{v | v ∉ labeled H pc M ∧ v ∈ A} + (N + 1))
    (hB : U + Fintype.card V ≤ #{v | v ∉ labeled H pc M ∧ v ∉ A} + (N + 1)) :
    ∃ g : V → ℕ, IsGracious G A g N ∧ (∀ v ∈ H, g v = f v) ∧ G.edgeSet.ncard ≤
      (length g '' G.edgeSet).ncard + #(barePairs G A H pc M) + 2 * (C * #H) := by
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := hf.exists_fill hU hN hG (mem_hubs_of_adj hpc) hn hA hB
  refine ⟨g, hg₁, fun v hv ↦ hg₂ v (subset_labeled hv), hg₃.trans ?_⟩
  rw [add_assoc]
  refine Nat.add_le_add_left (le_trans (card_le_card (t := barePairs G A H pc M ∪
    {p ∈ H ×ˢ H | G.Adj p.1 p.2}) fun p hp ↦ ?_) ((card_union_le _ _).trans
      (Nat.add_le_add_left (hC H) _))) _
  simp only [mem_filter, mem_univ, true_and, notMem_labeled, barePairs, mem_union,
    mem_product] at hp ⊢
  tauto

end Parts

/-! ## Theorem 1 -/

section Final

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A : Set V} {H M : Finset V} {pc : V → V}

open Classical in
/-- Enough vertices without labels on each side, after the labels of a cheap set of pieces were
removed. -/
theorem exists_remove_both (hpc : ∀ x y, G.Adj x y → x ∉ H → y ∉ H → pc x = pc y) {k U t : ℕ}
    (hk : ∀ P, #{v | v ∉ H ∧ pc v = P} ≤ k) (ht : 0 < t)
    (hA : t * (U + k) + U + #H ≤ #{v | v ∈ A}) (hB : t * (U + k) + U + #H ≤ #{v | v ∉ A}) :
    ∃ M' ⊆ M, U ≤ #{v | v ∉ labeled H pc M' ∧ v ∈ A} ∧ U ≤ #{v | v ∉ labeled H pc M' ∧ v ∉ A} ∧
      t * #(barePairs G A H pc M') ≤ t * #(barePairs G A H pc M) + 2 * #(edgePairs G A) := by
  obtain ⟨M₁, hM₁, hA₁, hc₁⟩ := exists_remove (G := G) (A := A) (M := M) hpc hk (· ∈ A) ht hA
  obtain ⟨M₂, hM₂, hB₂, hc₂⟩ := exists_remove (G := G) (A := A) (M := M₁) hpc hk (· ∉ A) ht
    (by convert hB)
  refine ⟨M₂, hM₂.trans hM₁, hA₁.trans (card_le_card fun v hv ↦ ?_), by convert hB₂, by omega⟩
  obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hv
  exact mem_filter.2 ⟨mem_univ _, fun h ↦ h₁ (labeled_mono hM₂ h), h₂⟩

end Final

/-- Theorem 1 for classes of graphs follows from the main step. -/
theorem forClasses_of_partial (h : PartialLabelings) : AsymptoticGraciousLabelingsForClasses := by
  classical
  intro C K ε₀ hε₀
  obtain ⟨ε, hε, hε₁, hεε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ ε₀ :=
    ⟨min ε₀ 1, by positivity, min_le_right _ _, min_le_left _ _⟩
  -- the constants
  obtain ⟨t, ht⟩ := exists_nat_ge (8 / ε)
  have ht₀ : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
  have htε : 8 ≤ ε * t := by rwa [div_le_iff₀' hε] at ht
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 8 * C ^ 2 + 1 := ⟨_, rfl⟩
  have hD₁ : 1 ≤ D := by rw [hD]; nlinarith [sq_nonneg (C : ℝ)]
  have hCD : (C : ℝ) ≤ 2 * D := by rw [hD]; nlinarith [sq_nonneg ((C : ℝ) - 1)]
  have hD₀ : 0 < D := by linarith
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = 1 / (4 * D) := ⟨_, rfl⟩
  have hζ₀ : 0 < ζ := by rw [hζ]; positivity
  have hDζ : D * ζ = 1 / 4 := by rw [hζ]; field_simp
  have hζ₁ : ζ ≤ 1 := by nlinarith
  have hCζ : 2 * C * ζ ≤ 1 := by nlinarith
  obtain ⟨lam, hlam, hlam₁, k, η, hη, m₀, h⟩ := h C K (ε / 4) ζ
    (min (1 / 20) (ε / (8 * (t + 1)))) (by positivity) hζ₀ (by positivity)
  have hlam₂ : lam ≤ 1 / 20 := hlam₁.trans (min_le_left _ _)
  have hlam₃ : 8 * (t + 1) * lam ≤ ε := by
    have := hlam₁.trans (min_le_right _ _)
    rwa [le_div_iff₀' (by positivity)] at this
  have hlam₄ : 8 * lam ≤ ε := by nlinarith
  refine ⟨η, hη, max m₀ ⌈(k + 2) / lam⌉₊, fun V _ G A B hc hAB hC hK hm hcn a₀ ha b₀ hb ↦ ?_⟩
  have hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A) := by
    intro x y hxy
    rcases hAB.mem_of_adj hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact iff_of_true hx fun h ↦ Set.disjoint_left.1 hAB.disjoint h hy
    · exact iff_of_false (fun h ↦ Set.disjoint_left.1 hAB.disjoint h hx) (not_not.2 hy)
  have hbA : b₀ ∉ A := fun h ↦ Set.disjoint_left.1 hAB.disjoint h hb
  have : Nontrivial V := ⟨a₀, b₀, ne_of_mem_of_not_mem ha hbA⟩
  have hadj := hc.preconnected.exists_adj_of_nontrivial
  replace h := h G A hc hG hC hK ((le_max_left _ _).trans hm) hcn a₀ ha b₀ hbA
  have hnm : Fintype.card V ≤ G.edgeSet.ncard + 1 := by
    have := hc.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
  have hmk : k + 2 ≤ lam * G.edgeSet.ncard := by
    have := Nat.ceil_le.1 ((le_max_right _ _).trans hm)
    rwa [div_le_iff₀' hlam] at this
  have hedge := card_edgePairs hG
  obtain ⟨m, hme⟩ : ∃ m, m = G.edgeSet.ncard := ⟨_, rfl⟩
  have hm₀ : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← hme] at hnm hmk hedge
  have hk₀ : (0 : ℝ) ≤ k := k.cast_nonneg
  have hm₁ : lam * m ≤ 1 / 20 * m := mul_le_mul_of_nonneg_right hlam₂ hm₀
  have hm₂ : 8 * (lam * m) ≤ ε * m := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlam₄ hm₀
  have hζm : ζ * lam * m ≤ lam * m := by
    rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hζ₁
  refine ⟨?_, ?_⟩ <;> rw [← hme]
  · -- part 1
    obtain ⟨N, hN⟩ : ∃ N, N = ⌊(1 + ε) * m⌋₊ := ⟨_, rfl⟩
    have hN₁ : (N : ℝ) ≤ (1 + ε) * m := hN ▸ Nat.floor_le (by positivity)
    have hN₂ : (1 + ε) * m < N + 1 := hN ▸ Nat.lt_floor_add_one _
    have hN₃ : (m : ℝ) ≤ N := by linarith
    have hεm : ε * m ≤ m := mul_le_of_le_one_left hm₀ hε₁
    obtain ⟨H, pc, M, f, hf, haH, hbH, hfa, hfb, hpc, -, hH, hHc, hbad⟩ := h N 1 zero_le_one le_rfl
      (by rw [← hme]; linarith) (by rw [← hme]; exact_mod_cast hN₃)
      (by rw [← hme]; exact_mod_cast (by linarith : (N : ℝ) ≤ 2 * m))
    rw [← hme] at hHc hbad
    have hU₁ : (⌊lam * N⌋₊ : ℝ) ≤ lam * N := Nat.floor_le (by positivity)
    have hU₂ : lam * N < ⌊lam * N⌋₊ + 1 := Nat.lt_floor_add_one _
    have hlN : lam * m ≤ lam * N := mul_le_mul_of_nonneg_left hN₃ hlam.le
    have hlN' : lam * N ≤ 1 / 20 * N := mul_le_mul_of_nonneg_right hlam₂ N.cast_nonneg
    obtain ⟨g, hg, hgH, hinj⟩ := PartialLabeling.exists_part_one hf hG hadj hC hpc hH
      (Nat.cast_pos.1 (by linarith : (0 : ℝ) < ⌊lam * N⌋₊))
      (by exact_mod_cast (by linarith : (20 * ⌊lam * N⌋₊ : ℝ) ≤ N)) (by
        have h₁ : (#H + 2 * #(barePairs G A H pc M) : ℝ) ≤ 3 * (ζ * lam * m) := by
          have : (#(barePairs G A H pc M) : ℝ) ≤ (1 - 1 + ζ * lam) * m := hbad
          linarith
        have h₂ : D * (#H + 2 * #(barePairs G A H pc M)) ≤ 3 / 4 * (lam * m) := by
          refine (mul_le_mul_of_nonneg_left h₁ hD₀.le).trans (le_of_eq ?_)
          linear_combination 3 * lam * m * hDζ
        rw [hD] at h₂
        have h₃ : (2 * ((8 * C ^ 2 + 1) * (#H + 2 * #(barePairs G A H pc M))) : ℝ) ≤
            3 * ⌊lam * N⌋₊ := by linarith
        exact_mod_cast h₃)
    exact ⟨N, g, hN₁.trans (mul_le_mul_of_nonneg_right (by linarith) hm₀), hg,
      (hgH _ haH).trans hfa, (hgH _ hbH).trans hfb, hinj⟩
  · -- part 2; first the cases in which nearly all vertices are on one side
    have hgoal : ∀ x : ℝ, m - ε * m ≤ x → (1 - ε₀) * m ≤ x := fun x hx ↦ by
      have := mul_le_mul_of_nonneg_right hεε hm₀
      linarith
    by_cases hA : (m + 1 - Fintype.card V : ℝ) < ε / 4 * m ∧ (#{v | v ∈ A} : ℝ) < ε / 4 * m
    · obtain ⟨g, hg, hga, hgb, hlen⟩ := exists_labeling_of_leaves hG hc ha hbA
      rw [← hme] at hg hgb hlen
      refine ⟨g, hg, hga, hgb, hgoal _ ?_⟩
      have : (2 * Fintype.card V : ℝ) ≤
          (length g '' G.edgeSet).ncard + m + 2 * #{v | v ∈ A} + 1 := by exact_mod_cast hlen
      linarith [hA.1, hA.2]
    by_cases hB : (m + 1 - Fintype.card V : ℝ) < ε / 4 * m ∧ (#{v | v ∉ A} : ℝ) < ε / 4 * m
    · obtain ⟨g, hg, hga, hgb, hlen⟩ := exists_labeling_of_leaves' hG hc ha hbA
      rw [← hme] at hg hgb hlen
      refine ⟨g, hg, hga, hgb, hgoal _ ?_⟩
      have : (2 * Fintype.card V : ℝ) ≤
          (length g '' G.edgeSet).ncard + m + 2 * #{v | v ∉ A} + 1 := by exact_mod_cast hlen
      linarith [hB.1, hB.2]
    have hφ : (1 + ε / 4) * (1 / (1 + ε / 4)) = 1 := by field_simp
    have hφ₁ : 1 - 1 / (1 + ε / 4) ≤ ε / 4 := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith
    obtain ⟨H, pc, M, f, hf, haH, hbH, hfa, hfb, hpc, hk, -, hHc, hbad⟩ := h m (1 / (1 + ε / 4))
      (by positivity) ((div_le_one (by positivity)).2 (by linarith))
      (by rw [← hme, hφ, one_mul]) (by rw [hme]) (by rw [← hme]; omega)
    rw [← hme] at hHc hbad
    replace hbad : (#(barePairs G A H pc M) : ℝ) ≤ ε / 4 * m + lam * m := by
      refine le_trans hbad ?_
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hφ₁ hm₀) hζm
    have hU₁ : (⌊lam * m⌋₊ : ℝ) ≤ lam * m := Nat.floor_le (by positivity)
    have hU₂ : lam * m < ⌊lam * m⌋₊ + 1 := Nat.lt_floor_add_one _
    -- remove some labels if there are few cycles
    obtain ⟨M', hM', hA', hB', hcost⟩ : ∃ M' ⊆ M,
        ⌊lam * m⌋₊ + Fintype.card V ≤ #{v | v ∉ labeled H pc M' ∧ v ∈ A} + (m + 1) ∧
        ⌊lam * m⌋₊ + Fintype.card V ≤ #{v | v ∉ labeled H pc M' ∧ v ∉ A} + (m + 1) ∧
        t * #(barePairs G A H pc M') ≤ t * #(barePairs G A H pc M) + 2 * m := by
      by_cases hcyc : (m + 1 - Fintype.card V : ℝ) < ε / 4 * m
      · have hA₁ := not_lt.1 (not_and.1 hA hcyc)
        have hB₁ := not_lt.1 (not_and.1 hB hcyc)
        have hsmall : (t * (⌊lam * m⌋₊ + k) + ⌊lam * m⌋₊ + #H : ℝ) ≤ ε / 4 * m := by
          have h₁ : (t * (⌊lam * m⌋₊ + k) : ℝ) ≤ t * (2 * (lam * m)) :=
            mul_le_mul_of_nonneg_left (by linarith) ht₀.le
          have h₂ : 8 * (t + 1) * lam * m ≤ ε * m := mul_le_mul_of_nonneg_right hlam₃ hm₀
          linarith
        obtain ⟨M', hM', h₁, h₂, h₃⟩ := exists_remove_both (G := G) (A := A) (M := M)
          (U := ⌊lam * m⌋₊) (t := t) hpc hk (Nat.cast_pos.1 ht₀)
          (by exact_mod_cast hsmall.trans hA₁) (by exact_mod_cast hsmall.trans hB₁)
        exact ⟨M', hM', by omega, by omega, by rwa [hedge] at h₃⟩
      · have h₁ : (⌊lam * m⌋₊ + Fintype.card V : ℝ) ≤ m + 1 := by linarith
        have h₂ : ⌊lam * m⌋₊ + Fintype.card V ≤ m + 1 := by exact_mod_cast h₁
        exact ⟨M, subset_rfl, by omega, by omega, by omega⟩
    obtain ⟨g, hg, hgH, hlen⟩ := PartialLabeling.exists_part_two
      (hf.mono subset_labeled (labeled_mono hM')) hG hC hpc
      (Nat.cast_pos.1 (by linarith : (0 : ℝ) < ⌊lam * m⌋₊))
      (by exact_mod_cast (by linarith : (20 * ⌊lam * m⌋₊ : ℝ) ≤ m)) hnm hA' hB'
    rw [← hme] at hlen
    refine ⟨g, hg, (hgH _ haH).trans hfa, (hgH _ hbH).trans hfb, hgoal _ ?_⟩
    have h₁ : (m : ℝ) ≤ (length g '' G.edgeSet).ncard + #(barePairs G A H pc M') +
        2 * (C * #H) := by exact_mod_cast hlen
    have h₂ : (#(barePairs G A H pc M') : ℝ) ≤ #(barePairs G A H pc M) + ε / 4 * m := by
      have h₃ : (t * #(barePairs G A H pc M') : ℝ) ≤ t * #(barePairs G A H pc M) + 2 * m := by
        exact_mod_cast hcost
      have h₄ : 8 * (m : ℝ) ≤ ε * t * m := mul_le_mul_of_nonneg_right htε hm₀
      refine le_of_mul_le_mul_left (h₃.trans ?_) ht₀
      linarith
    have h₃ : 2 * (C * #H : ℝ) ≤ lam * m := by
      have h₄ : 2 * (C * #H : ℝ) ≤ 2 * (C * (ζ * lam * m)) := by gcongr
      have h₅ : 2 * C * ζ * (lam * m) ≤ lam * m := mul_le_of_le_one_left (by positivity) hCζ
      linarith
    linarith

/-- Theorem 1 for graphs without a fixed complete minor follows from the version for classes. -/
theorem of_forClasses (h : AsymptoticGraciousLabelingsForClasses) :
    AsymptoticGraciousLabelings := by
  intro t ε hε
  obtain ⟨C, hC⟩ := sparse_of_not_isMinor t
  choose K hK using fun (κ : ℝ) (hκ : 0 < κ) ↦ fragments_of_not_isMinor t hκ
  obtain ⟨η, hη, m₀, h⟩ := h C (fun κ ↦ if hκ : 0 < κ then K κ hκ else 0) ε hε
  refine ⟨η, hη, m₀, fun V _ G A B hc hAB hmin hm hcn ↦ ?_⟩
  have := Fintype.ofFinite V
  refine h V G A B hc hAB (hC G hmin) (fun κ hκ ↦ ?_) hm hcn
  rw [dite_eq_left hκ]
  exact hK κ hκ G hmin

end LittleGrasshopper.Gracious
