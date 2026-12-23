/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Ends

/-!
# Completing a partial labeling

A partial labeling contains all the hubs, whose labels are close to the two ends of the range, and
most of the other vertices, whose labels keep a distance from the ends. In part 1 of Theorem 1, the
remaining vertices get labels close to the ends by the greedy algorithm, so that all lengths are
distinct. In part 2, they get the unused labels in their order. A graph in which most vertices on
one side are leaves is labeled directly.
-/

open Finset

namespace LittleGrasshopper.Gracious

/-! ## Edges and ranks -/

/-- Every edge has an end in `A`. -/
theorem exists_eq_mk_of_mem_edgeSet {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ x y, x ∈ A ∧ G.Adj x y ∧ e = s(x, y) := by
  induction e using Sym2.ind with
  | _ x y =>
  have h : G.Adj x y := he
  by_cases hx : x ∈ A
  · exact ⟨x, y, hx, h, rfl⟩
  · exact ⟨y, x, not_not.1 fun hy ↦ hx ((hG x y h).2 hy), h.symm, Sym2.eq_swap⟩

theorem length_mk_of_lt {V : Type*} {g : V → ℕ} {x y : V} (h : g x < g y) :
    length g s(x, y) = g y - g x := by
  rw [length_mk]; omega

/-- The lengths are distinct if they are distinct for the edges with their ends in the order given
by `A`. -/
theorem injOn_length {V : Type*} {G : SimpleGraph V} {A : Set V} {g : V → ℕ}
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (hlt : ∀ x ∈ A, ∀ y, G.Adj x y → g x < g y)
    (hinj : ∀ x ∈ A, ∀ y, ∀ x' ∈ A, ∀ y', G.Adj x y → G.Adj x' y' → g y - g x = g y' - g x' →
      x = x' ∧ y = y') : Set.InjOn (length g) G.edgeSet := by
  intro e he e' he' h
  obtain ⟨x, y, hx, hxy, rfl⟩ := exists_eq_mk_of_mem_edgeSet hG he
  obtain ⟨x', y', hx', hxy', rfl⟩ := exists_eq_mk_of_mem_edgeSet hG he'
  rw [length_mk_of_lt (hlt x hx y hxy), length_mk_of_lt (hlt x' hx' y' hxy')] at h
  obtain ⟨rfl, rfl⟩ := hinj x hx y x' hx' y' hxy hxy' h
  rfl

/-- A lower bound for the number of lengths. -/
theorem card_le_ncard_length {V ι : Type*} [Finite V] {G : SimpleGraph V} {g : V → ℕ} (Q : Finset ι)
    (x y : ι → V) (h : ∀ i ∈ Q, G.Adj (x i) (y i) ∧ g (x i) < g (y i))
    (hinj : Set.InjOn (fun i ↦ g (y i) - g (x i)) Q) : #Q ≤ (length g '' G.edgeSet).ncard := by
  classical
  rw [← card_image_of_injOn hinj, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (G.edgeSet.toFinite.image _)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hj)
  exact ⟨s(x i, y i), (h i hi).1, length_mk_of_lt (h i hi).2⟩

open Classical in
theorem ncard_edgeSet_le {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) :
    G.edgeSet.ncard ≤ #{p : V × V | p.1 ∈ A ∧ G.Adj p.1 p.2} := by
  refine le_trans ?_ (card_image_le (f := fun p : V × V ↦ s(p.1, p.2)))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun e he ↦ ?_) (finite_toSet _)
  obtain ⟨x, y, hx, hxy, rfl⟩ := exists_eq_mk_of_mem_edgeSet hG he
  exact mem_coe.2 (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_univ _, hx, hxy⟩, rfl⟩)

/-- Number the elements of a finite set in an order in which `key` does not decrease. -/
theorem exists_rank {V α : Type*} [LinearOrder α] (key : V → α) (s : Finset V) :
    ∃ r : V → ℕ, (∀ v ∈ s, r v < #s) ∧ (∀ v ∈ s, ∀ w ∈ s, r v = r w → v = w) ∧
      ∀ v ∈ s, ∀ w ∈ s, r v < r w → key v ≤ key w := by
  classical
  induction s using Finset.induction_on_max_value key with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp, by simp⟩
  | insert a s ha hmax ih =>
    obtain ⟨r, hr₁, hr₂, hr₃⟩ := ih
    have hne : ∀ v ∈ s, v ≠ a := fun v hv ↦ ne_of_mem_of_not_mem hv ha
    have hs : ∀ v ∈ s, Function.update r a #s v = r v := fun v hv ↦
      Function.update_of_ne (hne v hv) _ _
    have haa : Function.update r a #s a = #s := Function.update_self _ _ _
    refine ⟨Function.update r a #s, fun v hv ↦ ?_, fun v hv w hw h ↦ ?_, fun v hv w hw h ↦ ?_⟩
    · rw [card_insert_of_notMem ha]
      rcases mem_insert.1 hv with hv' | hv'
      · rw [hv', haa]; omega
      · rw [hs v hv']; exact (hr₁ v hv').trans (Nat.lt_succ_self _)
    · rcases mem_insert.1 hv with hv' | hv' <;> rcases mem_insert.1 hw with hw' | hw'
      · rw [hv', hw']
      · rw [hv', haa, hs w hw'] at h; exact absurd (hr₁ w hw') (by omega)
      · rw [hw', haa, hs v hv'] at h; exact absurd (hr₁ v hv') (by omega)
      · rw [hs v hv', hs w hw'] at h; exact hr₂ v hv' w hw' h
    · rcases mem_insert.1 hv with hv' | hv' <;> rcases mem_insert.1 hw with hw' | hw'
      · rw [hv', hw']
      · rw [hv', haa, hs w hw'] at h; exact absurd (hr₁ w hw') (by omega)
      · rw [hw']; exact hmax v hv'
      · rw [hs v hv', hs w hw'] at h; exact hr₃ v hv' w hw' h

/-! ## Partial labelings -/

/-- A gracious labeling of the subgraph on `S ⊇ H` by `0, …, N`: the hubs have labels within `U` of
the ends, all other labels and lengths keep a distance of `9 U` from them. -/
structure PartialLabeling {V : Type*} (G : SimpleGraph V) (A : Set V) (H S : Finset V) (N U : ℕ)
    (f : V → ℕ) : Prop where
  sub : H ⊆ S
  injOn : ∀ u ∈ S, ∀ v ∈ S, f u = f v → u = v
  hub_low : ∀ h ∈ H, h ∈ A → f h < U
  hub_high : ∀ h ∈ H, h ∉ A → f h ≤ N ∧ N < f h + U
  piece : ∀ v ∈ S, v ∉ H → 9 * U ≤ f v ∧ f v + 9 * U ≤ N
  lt : ∀ x ∈ S, ∀ y ∈ S, x ∈ A → G.Adj x y → f x < f y
  hub_sum : ∀ x ∈ H, ∀ y ∈ H, ∀ x' ∈ H, ∀ y' ∈ H, x ∈ A → x' ∈ A → G.Adj x y → G.Adj x' y' →
    f y - f x = f y' - f x' → x = x' ∧ y = y'
  length_inj : ∀ x ∈ S, ∀ y ∈ S, ∀ x' ∈ S, ∀ y' ∈ S, x ∈ A → x' ∈ A → G.Adj x y → G.Adj x' y' →
    ¬ (x ∈ H ∧ y ∈ H) → ¬ (x' ∈ H ∧ y' ∈ H) → f y - f x = f y' - f x' → x = x' ∧ y = y'
  length_le : ∀ x ∈ S, ∀ y ∈ S, x ∈ A → G.Adj x y → ¬ (x ∈ H ∧ y ∈ H) → f y - f x + 9 * U ≤ N

open Classical in
/-- The distances of the hubs from the ends. -/
theorem PartialLabeling.endLabeling {V : Type*} {G : SimpleGraph V} {A : Set V}
    {H S : Finset V} {N U : ℕ} {f : V → ℕ} (hf : PartialLabeling G A H S N U f)
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) :
    EndLabeling G A H (fun v ↦ if v ∈ A then f v else N - f v) := by
  constructor
  · intro u hu v hv hA h
    refine hf.injOn u (hf.sub hu) v (hf.sub hv) ?_
    by_cases huA : u ∈ A
    · simpa [huA, hA.1 huA] using h
    · have hvA : v ∉ A := fun h ↦ huA (hA.2 h)
      simp only [huA, hvA, ite_false] at h
      have h₁ := hf.hub_high u hu huA
      have h₂ := hf.hub_high v hv hvA
      omega
  · intro x hx y hy x' hx' y' hy' hxA hxA' hxy hxy' h
    have hyA := (hG _ _ hxy).1 hxA
    have hyA' := (hG _ _ hxy').1 hxA'
    refine hf.hub_sum x hx y hy x' hx' y' hy' hxA hxA' hxy hxy' ?_
    simp only [hxA, hxA', hyA, hyA', ite_true, ite_false] at h
    have h₁ := hf.hub_high y hy hyA
    have h₂ := hf.hub_high y' hy' hyA'
    have h₃ := hf.lt x (hf.sub hx) y (hf.sub hy) hxA hxy
    have h₄ := hf.lt x' (hf.sub hx') y' (hf.sub hy') hxA' hxy'
    omega

open Classical in
/-- In every set between `H` and `H ∪ Sᶜ`, some vertex outside `H` has few neighbors. -/
theorem exists_few_neighbors {V : Type*} {G : SimpleGraph V} {H T : Finset V} {C : ℕ}
    (hC : Sparse C G) (hH : ∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C) (hT : H ⊂ T) :
    ∃ v ∈ T \ H, #{w ∈ T | G.Adj v w} ≤ 4 * C := by
  have hne : (T \ H).Nonempty := sdiff_nonempty.2 hT.2
  obtain ⟨v, hv, hdeg⟩ : ∃ v ∈ T \ H, #{w ∈ T \ H | G.Adj v w} ≤ 2 * C := by
    by_contra! h
    have h₁ := sum_lt_sum_of_nonempty hne h
    have h₂ := hC (T \ H)
    rw [card_filter, sum_product] at h₂
    simp_rw [← card_filter] at h₂
    rw [sum_const, smul_eq_mul] at h₁
    rw [(by ring : 2 * (C * #(T \ H)) = #(T \ H) * (2 * C))] at h₂
    exact absurd h₂ (not_le.2 h₁)
  refine ⟨v, hv, ?_⟩
  have hsub : ({w ∈ T | G.Adj v w} : Finset V) ⊆ {w ∈ T \ H | G.Adj v w} ∪ {w ∈ H | G.Adj v w} := by
    intro w hw
    rw [mem_filter] at hw
    by_cases hwH : w ∈ H
    · exact mem_union_right _ (mem_filter.2 ⟨hwH, hw.2⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hw.1, hwH⟩, hw.2⟩)
  have h₁ := (card_le_card hsub).trans (card_union_le _ _)
  have h₂ := hH v (mem_sdiff.1 hv).2
  omega

open Classical in
/-- Part 1: label the remaining vertices near the ends. -/
theorem PartialLabeling.exists_complete {V : Type} [Fintype V] {G : SimpleGraph V} {A : Set V}
    {H S : Finset V} {N U C : ℕ} {f : V → ℕ} (hf : PartialLabeling G A H S N U f)
    (hU : 0 < U) (hN : 20 * U ≤ N)
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (hC : Sparse C G)
    (hS : ∀ v ∉ S, ∀ w ∈ S, G.Adj v w → w ∈ H) (hH : ∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C)
    (hcap : 2 * (4 * C * #{p ∈ (H ∪ Sᶜ) ×ˢ (H ∪ Sᶜ) | G.Adj p.1 p.2} + #(H ∪ Sᶜ)) ≤ 3 * U) :
    ∃ g : V → ℕ, IsGracious G A g N ∧ (∀ v ∈ S, g v = f v) ∧
      Set.InjOn (length g) G.edgeSet := by
  obtain ⟨e, he₁, he₂, he₃, -⟩ := exists_endLabeling (J := Empty) G A hG H (H ∪ Sᶜ)
    subset_union_left _ (hf.endLabeling hG) U (4 * U) 0 (by omega) (fun T hT hT' ↦ by
      obtain ⟨v, hv, hdeg⟩ := exists_few_neighbors hC hH hT
      refine ⟨v, hv, ?_⟩
      have h₁ : #{p ∈ T ×ˢ T | G.Adj p.1 p.2} ≤ #{p ∈ (H ∪ Sᶜ) ×ˢ (H ∪ Sᶜ) | G.Adj p.1 p.2} :=
        card_le_card (filter_subset_filter _ (product_subset_product hT' hT'))
      have h₂ := Nat.mul_le_mul hdeg h₁
      have h₃ := card_le_card hT'
      omega) (fun j ↦ j.elim) (fun j ↦ j.elim) (fun j ↦ j.elim) (fun j ↦ j.elim)
  -- the labels, and their distances `e` from the ends for the hubs and the new vertices
  obtain ⟨g, hgS, hgA, hgB⟩ : ∃ g : V → ℕ, (∀ v ∈ S, g v = f v) ∧
      (∀ v ∉ S, v ∈ A → g v = e v) ∧ ∀ v ∉ S, v ∉ A → g v = N - e v :=
    ⟨fun v ↦ if v ∈ S then f v else if v ∈ A then e v else N - e v, fun v hv ↦ by simp [hv],
      fun v hv hA ↦ by simp [hv, hA], fun v hv hA ↦ by simp [hv, hA]⟩
  have hT : ∀ v, v ∈ H ∪ Sᶜ ↔ v ∈ H ∨ v ∉ S := fun v ↦ by rw [mem_union, mem_compl]
  have hTe : ∀ v ∈ H ∪ Sᶜ, e v < 4 * U ∧ (v ∈ A → g v = e v) ∧ (v ∉ A → g v + e v = N) := by
    intro v hv
    by_cases hvH : v ∈ H
    · rw [hgS v (hf.sub hvH), he₁ v hvH]
      by_cases hvA : v ∈ A
      · have := hf.hub_low v hvH hvA
        simp only [hvA, ite_true, not_true, false_imp_iff, and_true, true_imp_iff]
        omega
      · have := hf.hub_high v hvH hvA
        simp only [hvA, ite_false, not_false_iff, false_imp_iff, true_and, true_imp_iff]
        omega
    · have hvS : v ∉ S := ((hT v).1 hv).resolve_left hvH
      have h₁ := he₂ v (mem_sdiff.2 ⟨hv, hvH⟩)
      refine ⟨h₁.2, hgA v hvS, fun hvA ↦ ?_⟩
      rw [hgB v hvS hvA]
      omega
  have hpiece : ∀ v, v ∉ H ∪ Sᶜ → v ∈ S ∧ 9 * U ≤ g v ∧ g v + 9 * U ≤ N := by
    intro v hv
    rw [hT, not_or, not_not] at hv
    rw [hgS v hv.2]
    exact ⟨hv.2, hf.piece v hv.2 hv.1⟩
  -- an edge joins two vertices in `S`, not both hubs, or two vertices in `H ∪ Sᶜ`
  have hedge : ∀ x y, G.Adj x y → (x ∈ H ∪ Sᶜ ∧ y ∈ H ∪ Sᶜ) ∨
      (x ∈ S ∧ y ∈ S ∧ ¬ (x ∈ H ∧ y ∈ H)) := by
    intro x y hxy
    have h₁ := hS x
    have h₂ := hS y
    simp only [hT]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · tauto
    · exact .inl ⟨.inl (h₂ hy x hx hxy.symm), .inr hy⟩
    · exact .inl ⟨.inr hx, .inl (h₁ hx y hy hxy)⟩
    · exact .inl ⟨.inr hx, .inr hy⟩
  have hlt : ∀ x ∈ A, ∀ y, G.Adj x y → g x < g y := by
    intro x hxA y hxy
    have hyA := (hG _ _ hxy).1 hxA
    rcases hedge x y hxy with ⟨hx, hy⟩ | ⟨hx, hy, -⟩
    · have h₁ := hTe x hx
      have h₂ := hTe y hy
      have h₃ := h₁.2.1 hxA
      have h₄ := h₂.2.2 hyA
      omega
    · rw [hgS x hx, hgS y hy]
      exact hf.lt x hx y hy hxA hxy
  refine ⟨g, ⟨fun u v h ↦ ?_, fun v ↦ ?_, hlt⟩, hgS, injOn_length hG hlt ?_⟩
  · by_cases hu : u ∈ H ∪ Sᶜ <;> by_cases hv : v ∈ H ∪ Sᶜ
    · have h₁ := hTe u hu
      have h₂ := hTe v hv
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
      · exact he₃.injOn u hu v hv (iff_of_true huA hvA)
          (by have := h₁.2.1 huA; have := h₂.2.1 hvA; omega)
      · have := h₁.2.1 huA; have := h₂.2.2 hvA; omega
      · have := h₁.2.2 huA; have := h₂.2.1 hvA; omega
      · exact he₃.injOn u hu v hv (iff_of_false huA hvA)
          (by have := h₁.2.2 huA; have := h₂.2.2 hvA; omega)
    · have h₁ := hTe u hu
      have h₂ := hpiece v hv
      by_cases huA : u ∈ A
      · have := h₁.2.1 huA; omega
      · have := h₁.2.2 huA; omega
    · have h₁ := hTe v hv
      have h₂ := hpiece u hu
      by_cases hvA : v ∈ A
      · have := h₁.2.1 hvA; omega
      · have := h₁.2.2 hvA; omega
    · have h₁ := (hpiece u hu).1
      have h₂ := (hpiece v hv).1
      rw [hgS u h₁, hgS v h₂] at h
      exact hf.injOn u h₁ v h₂ h
  · by_cases hv : v ∈ H ∪ Sᶜ
    · have h₁ := hTe v hv
      by_cases hvA : v ∈ A
      · have := h₁.2.1 hvA; omega
      · have := h₁.2.2 hvA; omega
    · have := hpiece v hv; omega
  · intro x hxA y x' hxA' y' hxy hxy' h
    have hyA := (hG _ _ hxy).1 hxA
    have hyA' := (hG _ _ hxy').1 hxA'
    -- the edges in `H ∪ Sᶜ` are longer than the others
    have hlong : ∀ x ∈ A, ∀ y ∉ A, x ∈ H ∪ Sᶜ → y ∈ H ∪ Sᶜ →
        g y - g x + (e x + e y) = N ∧ e x + e y < 8 * U := by
      intro x hxA y hyA hx hy
      have h₁ := hTe x hx
      have h₂ := hTe y hy
      have h₃ := h₁.2.1 hxA
      have h₄ := h₂.2.2 hyA
      omega
    have hshort : ∀ x ∈ A, ∀ y, G.Adj x y → x ∈ S → y ∈ S → ¬ (x ∈ H ∧ y ∈ H) →
        g y - g x + 9 * U ≤ N := by
      intro x hxA y hxy hx hy hxyH
      rw [hgS x hx, hgS y hy]
      exact hf.length_le x hx y hy hxA hxy hxyH
    rcases hedge x y hxy with ⟨hx, hy⟩ | ⟨hx, hy, hH₁⟩ <;>
      rcases hedge x' y' hxy' with ⟨hx', hy'⟩ | ⟨hx', hy', hH₂⟩
    · have h₁ := hlong x hxA y hyA hx hy
      have h₂ := hlong x' hxA' y' hyA' hx' hy'
      exact he₃.sum_injOn x hx y hy x' hx' y' hy' hxA hxA' hxy hxy' (by omega)
    · have h₁ := hlong x hxA y hyA hx hy
      have h₂ := hshort x' hxA' y' hxy' hx' hy' hH₂
      omega
    · have h₁ := hlong x' hxA' y' hyA' hx' hy'
      have h₂ := hshort x hxA y hxy hx hy hH₁
      omega
    · rw [hgS x hx, hgS y hy, hgS x' hx', hgS y' hy'] at h
      exact hf.length_inj x hx y hy x' hx' y' hy' hxA hxA' hxy hxy' hH₁ hH₂ h

open Classical in
/-- Part 2: use the remaining labels in their order. -/
theorem PartialLabeling.exists_fill {V : Type} [Fintype V] {G : SimpleGraph V} {A : Set V}
    {H S : Finset V} {N U : ℕ} {f : V → ℕ} (hf : PartialLabeling G A H S N U f)
    (hU : 0 < U) (hN : 20 * U ≤ N) (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (hS : ∀ v ∉ S, ∀ w ∈ S, G.Adj v w → w ∈ H) (hn : Fintype.card V ≤ N + 1)
    (hA : U + Fintype.card V ≤ #{v | v ∉ S ∧ v ∈ A} + (N + 1))
    (hB : U + Fintype.card V ≤ #{v | v ∉ S ∧ v ∉ A} + (N + 1)) :
    ∃ g : V → ℕ, IsGracious G A g N ∧ (∀ v ∈ S, g v = f v) ∧
      G.edgeSet.ncard ≤ (length g '' G.edgeSet).ncard +
        #{p : V × V | p.1 ∈ A ∧ G.Adj p.1 p.2 ∧ (p.1 ∉ S ∨ p.2 ∉ S ∨ (p.1 ∈ H ∧ p.2 ∈ H))} := by
  have hfN : ∀ v ∈ S, f v ≤ N := by
    intro v hv
    by_cases hvH : v ∈ H
    · by_cases hvA : v ∈ A
      · have := hf.hub_low v hvH hvA; omega
      · exact (hf.hub_high v hvH hvA).1
    · have := hf.piece v hv hvH; omega
  -- `u i` is the unused label number `i`, and `K` of them are at most `N`
  set P : ℕ → Prop := fun j ↦ ∀ v ∈ S, f v ≠ j with hP
  have hinf : (Set.ofPred P).Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
    have : P (max M N + 1) := fun v hv h ↦ by have := hfN v hv; omega
    have := hM this
    omega
  obtain ⟨K, hK⟩ : ∃ K, K = Nat.count P (N + 1) := ⟨_, rfl⟩
  have hSK : #S + K = N + 1 := by
    have h₁ : S.image f = {j ∈ range (N + 1) | ¬ P j} := by
      ext j
      simp only [hP, mem_image, mem_filter, mem_range, not_forall, not_not, exists_prop]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨by have := hfN v hv; omega, v, hv, rfl⟩
      · exact fun h ↦ h.2
    have h₂ := card_filter_add_card_filter_not (s := range (N + 1)) P
    rw [← h₁, card_image_of_injOn fun u hu v hv h ↦ hf.injOn u hu v hv h, card_range,
      ← Nat.count_eq_card_filter_range, ← hK] at h₂
    omega
  obtain ⟨u, hu⟩ : ∃ u, u = Nat.nth P := ⟨_, rfl⟩
  have hmono : StrictMono u := hu ▸ Nat.nth_strictMono hinf
  have huP : ∀ i, ∀ v ∈ S, f v ≠ u i := fun i ↦ hu ▸ Nat.nth_mem_of_infinite hinf i
  have huN : ∀ i < K, u i ≤ N := fun i hi ↦ by
    have := Nat.nth_lt_of_lt_count (hK ▸ hi)
    rw [← hu] at this
    omega
  have hlow : ∀ i, i ≤ u i := fun i ↦ hmono.le_apply
  have hhigh : ∀ i < K, u i + (K - 1 - i) ≤ N := fun i hi ↦ by
    have h₁ := hmono.add_le_nat (K - 1 - i) i
    rw [Nat.sub_add_cancel (by omega)] at h₁
    have h₂ := huN (K - 1) (by omega)
    omega
  -- the vertices in `A` get the smallest unused labels, and the others the largest ones
  set SA : Finset V := {v | v ∉ S ∧ v ∈ A} with hSA
  set SB : Finset V := {v | v ∉ S ∧ v ∉ A} with hSB
  have hcard : #SA + #SB + #S = Fintype.card V := by
    have h₁ : Disjoint SA SB := disjoint_filter.2 fun v _ h h' ↦ h'.2 h.2
    have h₂ : SA ∪ SB = Sᶜ := by
      ext v; simp only [hSA, hSB, mem_union, mem_filter, mem_univ, true_and, mem_compl]; tauto
    rw [← card_union_of_disjoint h₁, h₂, card_compl_add_card]
  obtain ⟨rA, hrA, hrA', -⟩ := exists_rank (fun _ ↦ 0) SA
  obtain ⟨rB, hrB, hrB', -⟩ := exists_rank (fun _ ↦ 0) SB
  obtain ⟨g, hgS, hgA, hgB⟩ : ∃ g : V → ℕ, (∀ v ∈ S, g v = f v) ∧
      (∀ v ∈ SA, g v = u (rA v)) ∧ ∀ v ∈ SB, g v = u (K - #SB + rB v) := by
    refine ⟨fun v ↦ if v ∈ S then f v else if v ∈ A then u (rA v) else u (K - #SB + rB v),
      fun v hv ↦ by simp [hv], fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · have := (mem_filter.1 hv).2; simp [this.1, this.2]
    · have := (mem_filter.1 hv).2; simp [this.1, this.2]
  have hcases : ∀ v, v ∈ S ∨ v ∈ SA ∨ v ∈ SB := by
    intro v; simp only [hSA, hSB, mem_filter, mem_univ, true_and]; tauto
  have hAN : ∀ v ∈ SA, g v + U ≤ N := fun v hv ↦ by
    have h₁ := hrA v hv
    have h₂ := hhigh (rA v) (by omega)
    rw [hgA v hv]; omega
  have hBU : ∀ v ∈ SB, U ≤ g v ∧ g v ≤ N := fun v hv ↦ by
    have h₁ := hrB v hv
    have h₂ := hlow (K - #SB + rB v)
    have h₃ := huN (K - #SB + rB v) (by omega)
    rw [hgB v hv]; omega
  have hAB : ∀ v ∈ SA, ∀ w ∈ SB, g v < g w := fun v hv w hw ↦ by
    rw [hgA v hv, hgB w hw]
    have h₁ := hrA v hv
    exact hmono (by omega)
  refine ⟨g, ⟨fun v w h ↦ ?_, fun v ↦ ?_, fun x hxA y hxy ↦ ?_⟩, hgS, ?_⟩
  · rcases hcases v with hv | hv | hv <;> rcases hcases w with hw | hw | hw
    · rw [hgS v hv, hgS w hw] at h; exact hf.injOn v hv w hw h
    · rw [hgS v hv, hgA w hw] at h; exact absurd h (huP _ v hv)
    · rw [hgS v hv, hgB w hw] at h; exact absurd h (huP _ v hv)
    · rw [hgA v hv, hgS w hw] at h; exact absurd h.symm (huP _ w hw)
    · rw [hgA v hv, hgA w hw] at h; exact hrA' v hv w hw (hmono.injective h)
    · exact absurd h (hAB v hv w hw).ne
    · rw [hgB v hv, hgS w hw] at h; exact absurd h.symm (huP _ w hw)
    · exact absurd h.symm (hAB w hw v hv).ne
    · rw [hgB v hv, hgB w hw] at h
      exact hrB' v hv w hw (Nat.add_left_cancel (hmono.injective h))
  · rcases hcases v with hv | hv | hv
    · rw [hgS v hv]; exact hfN v hv
    · have := hAN v hv; omega
    · exact (hBU v hv).2
  · have hyA := (hG _ _ hxy).1 hxA
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · rw [hgS x hx, hgS y hy]; exact hf.lt x hx y hy hxA hxy
    · have h₁ := hf.hub_low x (hS y hy x hx hxy.symm) hxA
      have h₂ := hBU y (mem_filter.2 ⟨mem_univ _, hy, hyA⟩)
      rw [hgS x hx]; omega
    · have h₁ := hf.hub_high y (hS x hx y hy hxy) hyA
      have h₂ := hAN x (mem_filter.2 ⟨mem_univ _, hx, hxA⟩)
      rw [hgS y hy]; omega
    · exact hAB x (mem_filter.2 ⟨mem_univ _, hx, hxA⟩) y (mem_filter.2 ⟨mem_univ _, hy, hyA⟩)
  · -- the edges in `S` that do not join two hubs have distinct lengths
    refine (ncard_edgeSet_le hG).trans ?_
    rw [← card_filter_add_card_filter_not
      (fun p : V × V ↦ p.1 ∈ S ∧ p.2 ∈ S ∧ ¬ (p.1 ∈ H ∧ p.2 ∈ H)), filter_filter, filter_filter]
    refine add_le_add (card_le_ncard_length _ Prod.fst Prod.snd (fun p hp ↦ ?_) ?_) ?_
    · obtain ⟨-, ⟨hpA, hpp⟩, h₁, h₂, -⟩ := mem_filter.1 hp
      rw [hgS _ h₁, hgS _ h₂]
      exact ⟨hpp, hf.lt _ h₁ _ h₂ hpA hpp⟩
    · intro p hp q hq h
      obtain ⟨-, ⟨hpA, hpp⟩, h₁, h₂, h₃⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨-, ⟨hqA, hqq⟩, h₁', h₂', h₃'⟩ := mem_filter.1 (mem_coe.1 hq)
      dsimp only at h
      rw [hgS _ h₁, hgS _ h₂, hgS _ h₁', hgS _ h₂'] at h
      exact Prod.ext_iff.2 (hf.length_inj _ h₁ _ h₂ _ h₁' _ h₂' hpA hqA hpp hqq h₃ h₃' h)
    · refine card_le_card fun p hp ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at hp ⊢
      tauto

/-! ## Graphs with many leaves on one side -/

open Classical in
/-- A connected bipartite graph has many leaves on one side, if that side is large compared with the
number of edges. -/
theorem two_mul_card_le_leaves {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (hdeg : ∀ v, 0 < G.degree v) :
    2 * #{v | v ∉ A} ≤ G.edgeSet.ncard + #{v | v ∉ A ∧ G.degree v = 1} := by
  have hbip : G.IsBipartiteWith (({v | v ∈ A} : Finset V) : Set V)
      (({v | v ∉ A} : Finset V) : Set V) := by
    refine ⟨disjoint_coe.2 (disjoint_filter.2 fun _ _ h h' ↦ h' h), fun v w h ↦ ?_⟩
    have := hG v w h
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    tauto
  have hsum : ∑ v with v ∉ A, G.degree v = G.edgeSet.ncard := by
    rw [SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hbip, ← Set.ncard_coe_finset,
      SimpleGraph.coe_edgeFinset]
  rw [← hsum, ← filter_filter, card_filter _ ({v | v ∉ A} : Finset V), ← sum_add_distrib, mul_comm,
    ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun v _ ↦ ?_
  have := hdeg v
  split_ifs <;> omega

open Classical in
/-- Part 2, if nearly all vertices outside `A` are leaves. -/
theorem exists_labeling_of_leaves {V : Type} [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (hc : G.Connected) {a₀ b₀ : V} (ha : a₀ ∈ A)
    (hb : b₀ ∉ A) :
    ∃ g : V → ℕ, IsGracious G A g G.edgeSet.ncard ∧ g a₀ = 0 ∧ g b₀ = G.edgeSet.ncard ∧
      2 * Fintype.card V ≤
        (length g '' G.edgeSet).ncard + G.edgeSet.ncard + 2 * #{v | v ∈ A} + 1 := by
  have hab : a₀ ≠ b₀ := ne_of_mem_of_not_mem ha hb
  have : Nontrivial V := ⟨a₀, b₀, hab⟩
  choose nb hnb using fun y ↦ hc.preconnected.exists_adj_of_nontrivial y
  have hdeg : ∀ v, 0 < G.degree v := fun v ↦ hc.preconnected.degree_pos_of_nontrivial v
  have hleaves := two_mul_card_le_leaves hG hdeg
  obtain ⟨m, hm⟩ : ∃ m, m = G.edgeSet.ncard := ⟨_, rfl⟩
  have hnm : Fintype.card V ≤ m + 1 := by
    have := hc.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← hm] at this
  rw [← hm] at hleaves ⊢
  -- the vertices of `A` get the labels `0, …, #SA - 1`
  set SA : Finset V := {v | v ∈ A} with hSA
  have haS : a₀ ∈ SA := mem_filter.2 ⟨mem_univ _, ha⟩
  have hSA₁ : #(SA.erase a₀) + 1 = #SA := card_erase_add_one haS
  obtain ⟨rA, hrA, hrA', -⟩ := exists_rank (fun _ ↦ 0) (SA.erase a₀)
  obtain ⟨gA, hgA₀, hgA⟩ : ∃ gA : V → ℕ, gA a₀ = 0 ∧ ∀ v, v ≠ a₀ → gA v = rA v + 1 :=
    ⟨fun v ↦ if v = a₀ then 0 else rA v + 1, by simp, fun v hv ↦ by simp [hv]⟩
  have hgA₁ : ∀ v ∈ A, gA v < #SA := by
    intro v hv
    by_cases hva : v = a₀
    · rw [hva, hgA₀]; omega
    · have := hrA v (mem_erase.2 ⟨hva, mem_filter.2 ⟨mem_univ _, hv⟩⟩)
      rw [hgA v hva]; omega
  have hgA₂ : ∀ v ∈ A, ∀ w ∈ A, gA v = gA w → v = w := by
    intro v hv w hw h
    by_cases hva : v = a₀ <;> by_cases hwa : w = a₀
    · rw [hva, hwa]
    · rw [hva, hgA₀, hgA w hwa] at h; omega
    · rw [hwa, hgA₀, hgA v hva] at h; omega
    · rw [hgA v hva, hgA w hwa] at h
      exact hrA' v (mem_erase.2 ⟨hva, mem_filter.2 ⟨mem_univ _, hv⟩⟩) w
        (mem_erase.2 ⟨hwa, mem_filter.2 ⟨mem_univ _, hw⟩⟩) (by omega)
  -- then the leaves, sorted by the labels of their neighbors, and the other vertices except `b₀`
  set W : Finset V := {v | (v ∉ A ∧ v ≠ b₀) ∧ G.degree v = 1} with hW
  set R : Finset V := {v | (v ∉ A ∧ v ≠ b₀) ∧ ¬ G.degree v = 1} with hR
  have hcard₁ : #SA + #{v | v ∉ A} = Fintype.card V := by
    rw [hSA, card_filter_add_card_filter_not, card_univ]
  have hcard₂ : #W + #R + 1 = #{v | v ∉ A} := by
    have hb' : b₀ ∈ ({v | v ∉ A} : Finset V) := mem_filter.2 ⟨mem_univ _, hb⟩
    have h₁ : ({v | v ∉ A ∧ v ≠ b₀} : Finset V) = ({v | v ∉ A} : Finset V).erase b₀ := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
    have h₂ := card_filter_add_card_filter_not (s := ({v | v ∉ A ∧ v ≠ b₀} : Finset V))
      (fun v ↦ G.degree v = 1)
    rw [filter_filter, filter_filter, h₁] at h₂
    rw [hW, hR, h₂, card_erase_add_one hb']
  have hWcard : #{v | v ∉ A ∧ G.degree v = 1} ≤ #W + 1 := by
    refine (card_le_card fun v hv ↦ ?_).trans (card_insert_le b₀ W)
    simp only [hW, mem_insert, mem_filter, mem_univ, true_and] at hv ⊢
    tauto
  obtain ⟨rW, hrW, hrW', hrW''⟩ := exists_rank (fun v ↦ OrderDual.toDual (gA (nb v))) W
  obtain ⟨rR, hrR, hrR', -⟩ := exists_rank (fun _ ↦ 0) R
  obtain ⟨g, hg₁, hg₂, hg₃, hg₄⟩ : ∃ g : V → ℕ, (∀ v ∈ A, g v = gA v) ∧
      (∀ v ∈ W, g v = #SA + rW v) ∧ (∀ v ∈ R, g v = #SA + #W + rR v) ∧ g b₀ = m := by
    refine ⟨fun v ↦ if v ∈ A then gA v else if v = b₀ then m else if G.degree v = 1 then
      #SA + rW v else #SA + #W + rR v, fun v hv ↦ by simp [hv], fun v hv ↦ ?_, fun v hv ↦ ?_,
      by simp [hb]⟩
    · have h := (mem_filter.1 hv).2; simp [h.1.1, h.1.2, h.2]
    · have h := (mem_filter.1 hv).2; simp [h.1.1, h.1.2, h.2]
  have hcases : ∀ v, v ∈ A ∨ v ∈ W ∨ v ∈ R ∨ v = b₀ := by
    intro v; simp only [hW, hR, mem_filter, mem_univ, true_and]; tauto
  have hb₁ : ∀ v ∈ A, g v < #SA := fun v hv ↦ hg₁ v hv ▸ hgA₁ v hv
  have hb₂ : ∀ v ∈ W, #SA ≤ g v ∧ g v < #SA + #W := fun v hv ↦ by
    have := hrW v hv
    rw [hg₂ v hv]; omega
  have hb₃ : ∀ v ∈ R, #SA + #W ≤ g v ∧ g v < #SA + #W + #R := fun v hv ↦ by
    have := hrR v hv
    rw [hg₃ v hv]; omega
  have hlt : ∀ x ∈ A, ∀ y, G.Adj x y → g x < g y := by
    intro x hx y hxy
    have h₁ := hb₁ x hx
    rcases hcases y with hy | hy | hy | rfl
    · exact absurd hy ((hG _ _ hxy).1 hx)
    · have := hb₂ y hy; omega
    · have := hb₃ y hy; omega
    · omega
  have hWnb : ∀ y ∈ W, nb y ∈ A := fun y hy ↦
    not_not.1 fun h ↦ (mem_filter.1 hy).2.1.1 ((hG _ _ (hnb y)).2 h)
  refine ⟨g, ⟨fun v w h ↦ ?_, fun v ↦ ?_, hlt⟩, (hg₁ a₀ ha).trans hgA₀, hg₄, ?_⟩
  · rcases hcases v with hv | hv | hv | hv <;> rcases hcases w with hw | hw | hw | hw
    · exact hgA₂ v hv w hw (by rw [← hg₁ v hv, ← hg₁ w hw, h])
    · have := hb₁ v hv; have := hb₂ w hw; omega
    · have := hb₁ v hv; have := hb₃ w hw; omega
    · have := hb₁ v hv; rw [hw, hg₄] at h; omega
    · have := hb₂ v hv; have := hb₁ w hw; omega
    · rw [hg₂ v hv, hg₂ w hw] at h; exact hrW' v hv w hw (by omega)
    · have := hb₂ v hv; have := hb₃ w hw; omega
    · have := hb₂ v hv; rw [hw, hg₄] at h; omega
    · have := hb₃ v hv; have := hb₁ w hw; omega
    · have := hb₃ v hv; have := hb₂ w hw; omega
    · rw [hg₃ v hv, hg₃ w hw] at h; exact hrR' v hv w hw (by omega)
    · have := hb₃ v hv; rw [hw, hg₄] at h; omega
    · have := hb₁ w hw; rw [hv, hg₄] at h; omega
    · have := hb₂ w hw; rw [hv, hg₄] at h; omega
    · have := hb₃ w hw; rw [hv, hg₄] at h; omega
    · rw [hv, hw]
  · rcases hcases v with hv | hv | hv | rfl
    · have := hb₁ v hv; omega
    · have := hb₂ v hv; omega
    · have := hb₃ v hv; omega
    · exact hg₄.le
  · -- the lengths of the edges at the leaves increase
    have hstep : ∀ y ∈ W, ∀ y' ∈ W, rW y < rW y' → g y - g (nb y) < g y' - g (nb y') := by
      intro y hy y' hy' h
      have h₁ : gA (nb y') ≤ gA (nb y) := hrW'' y hy y' hy' h
      rw [← hg₁ _ (hWnb y hy), ← hg₁ _ (hWnb y' hy')] at h₁
      have h₂ := hb₁ _ (hWnb y hy)
      rw [hg₂ y hy, hg₂ y' hy']
      omega
    have hlen : #W ≤ (length g '' G.edgeSet).ncard := by
      refine card_le_ncard_length W nb id (fun y hy ↦ ⟨(hnb y).symm,
        hlt _ (hWnb y hy) _ (hnb y).symm⟩) fun y hy y' hy' h ↦ ?_
      rcases lt_trichotomy (rW y) (rW y') with h' | h' | h'
      · exact absurd h (hstep y hy y' hy' h').ne
      · exact hrW' y hy y' hy' h'
      · exact absurd h.symm (hstep y' hy' y hy h').ne
    omega

open Classical in
/-- The same for the other side. -/
theorem exists_labeling_of_leaves' {V : Type} [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (hc : G.Connected) {a₀ b₀ : V} (ha : a₀ ∈ A)
    (hb : b₀ ∉ A) :
    ∃ g : V → ℕ, IsGracious G A g G.edgeSet.ncard ∧ g a₀ = 0 ∧ g b₀ = G.edgeSet.ncard ∧
      2 * Fintype.card V ≤
        (length g '' G.edgeSet).ncard + G.edgeSet.ncard + 2 * #{v | v ∉ A} + 1 := by
  obtain ⟨g, hg, hga, hgb, hcard⟩ := exists_labeling_of_leaves (A := Aᶜ) (a₀ := b₀) (b₀ := a₀)
    (fun x y h ↦ by have := hG x y h; simp only [Set.mem_compl_iff]; tauto) hc hb
    (fun h ↦ h ha)
  have hle := hg.le
  refine ⟨fun v ↦ G.edgeSet.ncard - g v, ⟨fun v w h ↦ hg.injective ?_, fun v ↦ Nat.sub_le _ _,
    fun x hx y hxy ↦ ?_⟩, by dsimp only; omega, by dsimp only; omega, ?_⟩
  · have := hle v; have := hle w
    omega
  · have h₁ := hg.lt y ((hG _ _ hxy).1 hx) x hxy.symm
    have h₂ := hle x
    omega
  · have hlen : length (fun v ↦ G.edgeSet.ncard - g v) = length g := by
      funext e
      induction e using Sym2.ind with
      | _ x y =>
      have h₁ := hle x
      have h₂ := hle y
      rw [length_mk, length_mk]
      omega
    rw [hlen]
    simpa only [Set.mem_compl_iff] using hcard

end LittleGrasshopper.Gracious
