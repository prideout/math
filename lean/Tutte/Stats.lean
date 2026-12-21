/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Tutte.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statistics determined by the Tutte polynomial (Lemmas 1 and 2 of Note 0007)

For a simple binary matroid (no circuits of size `1` or `2`):

- **Lemma 1.** The number `c6` of `6`-element circuits satisfies
  `2 c6 + t (t - 1) = 2 Z₆ + 2 N(5, 3)`, where `t` counts the even `3`-sets (the
  triangles) and `Z₆` the even `6`-sets (`Binary.c6_identity`). So equal rank-size tables
  give equal `c6` (`Binary.c6_eq`).
- **Lemma 2.** In a matroid without coloops, a nonempty set `S` lies in one series class if
  and only if `r(E \ S) = r(E) + 1 - |S|` (`Binary.inClass_iff`). Counting such sets gives
  `σ_j = ∑_c C(|c|, j)` over the series classes `c`, and
  `4 p = ∑_{j ≥ 2} (-2)^j σ_j` for `p = ∑_c ⌊|c| / 2⌋`, the largest number of disjoint
  series pairs (`Binary.pSeries_eq`, `IsPairing.card_le`, `exists_pairing`).
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

open Finset
open scoped symmDiff

variable {α : Type*} [DecidableEq α]

/-- The number of circuits with six elements. -/
def c6 (E : Finset α) (ev : Finset α → Prop) [DecidablePred ev] : ℕ :=
  #((E.powersetCard 6).filter (IsCircuit ev))

namespace Binary

variable {E : Finset α} {r : Finset α → ℕ} {ev : Finset α → Prop} [DecidablePred ev]

/-! ### Lemma 1: six-element circuits -/

omit [DecidableEq α] [DecidablePred ev] in
theorem eq_of_card_three (hs : Simple E ev) {T D : Finset α} (hT : T ⊆ E) (hT3 : #T = 3)
    (hD : D ⊆ T) (hev : ev D) (hne : D.Nonempty) : D = T :=
  eq_of_subset_of_card_le hD (by have := hs D (hD.trans hT) hev hne; omega)

/-- Two distinct even `3`-sets share at most one element. -/
theorem card_inter_le_one (hb : Binary E r ev) (hs : Simple E ev) {T T' : Finset α}
    (hT : T ⊆ E) (hT' : T' ⊆ E) (h3 : #T = 3) (h3' : #T' = 3) (hev : ev T) (hev' : ev T')
    (hne : T ≠ T') : #(T ∩ T') ≤ 1 := by
  have h := hs (T ∆ T') (symmDiff_subset_union.trans (union_subset hT hT'))
    (hb.symmDiff hev hev') (symmDiff_nonempty.2 hne)
  have := card_symmDiff_add T T'
  omega

theorem exists_split (hb : Binary E r ev) (hs : Simple E ev) {D : Finset α} (hD : D ⊆ E)
    (h6 : #D = 6) (hev : ev D) (hnc : ¬IsCircuit ev D) :
    ∃ T ⊆ D, ev T ∧ #T = 3 ∧ ev (D \ T) ∧ #(D \ T) = 3 := by
  have hne : D.Nonempty := card_pos.1 (by omega)
  simp only [IsCircuit, hev, hne, true_and, not_forall] at hnc
  obtain ⟨D', hD', hev', hne', hneq⟩ := hnc
  rw [mem_powerset] at hD'
  have hsd := hb.ev_sdiff hev hev' hD'
  have hsdne : (D \ D').Nonempty := by
    rw [sdiff_nonempty]; exact fun h ↦ hneq (subset_antisymm hD' h)
  have c1 := hs D' (hD'.trans hD) hev' hne'
  have c2 := hs (D \ D') (sdiff_subset.trans hD) hsd hsdne
  have c3 := card_sdiff_add_card_eq_card hD'
  exact ⟨D', hD', hev', by omega, hsd, by omega⟩

/-- The even `3`-sets. -/
def tri (E : Finset α) (ev : Finset α → Prop) [DecidablePred ev] : Finset (Finset α) :=
  (E.powersetCard 3).filter ev

omit [DecidableEq α] in
theorem mem_tri {T : Finset α} : T ∈ tri E ev ↔ T ⊆ E ∧ #T = 3 ∧ ev T := by
  simp [tri, and_assoc]

/-- Ordered pairs of disjoint triangles correspond two-to-one to even `6`-sets that are not
circuits. -/
theorem card_disjoint_pairs (hb : Binary E r ev) (hs : Simple E ev) :
    #((tri E ev).offDiag.filter fun p ↦ Disjoint p.1 p.2) =
      2 * #((E.powersetCard 6).filter fun D ↦ ev D ∧ ¬IsCircuit ev D) := by
  rw [card_eq_sum_card_fiberwise (f := fun p ↦ p.1 ∪ p.2)
    (t := (E.powersetCard 6).filter fun D ↦ ev D ∧ ¬IsCircuit ev D)]
  · rw [sum_const_nat (m := 2), mul_comm]
    intro D hD
    rw [mem_filter, mem_powersetCard] at hD
    obtain ⟨⟨hDE, h6⟩, hev, hnc⟩ := hD
    obtain ⟨T, hTD, hevT, hT3, hevT', hT3'⟩ := hb.exists_split hs hDE h6 hev hnc
    have hTE := hTD.trans hDE
    have hT'E : D \ T ⊆ E := sdiff_subset.trans hDE
    have hdisj : Disjoint T (D \ T) := disjoint_sdiff
    have hne : T ≠ D \ T := by
      intro h
      have : (T ∩ (D \ T)) = T := by rw [← h, inter_self]
      rw [disjoint_iff_inter_eq_empty.1 hdisj] at this
      rw [← this] at hT3
      simp at hT3
    rw [card_eq_two]
    refine ⟨(T, D \ T), (D \ T, T), fun h ↦ hne (Prod.ext_iff.1 h).1, ?_⟩
    ext ⟨A, B⟩
    simp only [mem_filter, mem_offDiag, mem_tri, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨⟨hAE, hA3, hevA⟩, ⟨hBE, hB3, hevB⟩, hAB⟩, hdAB⟩, hU⟩
      have hAD : A ⊆ D := hU ▸ subset_union_left
      have hsplit : A ∩ T ∪ A ∩ (D \ T) = A := by
        rw [← inter_union_distrib_left, union_sdiff_of_subset hTD]
        exact inter_eq_left.2 hAD
      have hcard := card_union_of_disjoint (s := A ∩ T) (t := A ∩ (D \ T))
        (disjoint_of_subset_left inter_subset_right
          (disjoint_of_subset_right inter_subset_right hdisj))
      rw [hsplit] at hcard
      have hB : B = D \ A := by
        rw [← hU, union_sdiff_left]
        exact (sdiff_eq_self_of_disjoint hdAB.symm).symm
      by_cases h1 : A = T
      · subst h1
        exact Or.inl ⟨rfl, hB⟩
      · have h2 : A = D \ T := by
          by_contra h2
          have := hb.card_inter_le_one hs hAE hTE hA3 hT3 hevA hevT h1
          have := hb.card_inter_le_one hs hAE hT'E hA3 hT3' hevA hevT' h2
          omega
        subst h2
        refine Or.inr ⟨rfl, ?_⟩
        rw [hB, Finset.sdiff_sdiff_eq_self hTD]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨⟨hTE, hT3, hevT⟩, ⟨hT'E, hT3', hevT'⟩, hne⟩, hdisj⟩,
          union_sdiff_of_subset hTD⟩
      · exact ⟨⟨⟨⟨hT'E, hT3', hevT'⟩, ⟨hTE, hT3, hevT⟩, hne.symm⟩, hdisj.symm⟩,
          by rw [union_comm, union_sdiff_of_subset hTD]⟩
  · rintro ⟨T, T'⟩ hp
    simp only [coe_filter, mem_offDiag, mem_tri, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hTE, hT3, hevT⟩, ⟨hT'E, hT3', hevT'⟩, hne⟩, hdisj⟩ := hp
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨union_subset hTE hT'E, by rw [card_union_of_disjoint hdisj]; omega⟩,
      hb.ev_union hevT hevT' hdisj, fun hc ↦ ?_⟩
    have := hc.eq subset_union_left hevT (card_pos.1 (by omega))
    have h6 : #(T ∪ T') = 6 := by rw [card_union_of_disjoint hdisj]; omega
    rw [← this] at h6
    omega

theorem rank_tri (hb : Binary E r ev) (hs : Simple E ev) {T : Finset α} (hT : T ⊆ E)
    (h3 : #T = 3) (hev : ev T) : r T = 2 := by
  have h : evens ev T = {∅, T} := by
    ext D
    simp only [mem_evens, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hD, hevD⟩
      rcases D.eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr (eq_of_card_three hs hT h3 hD hevD h)
    · rintro (rfl | rfl)
      · exact ⟨empty_subset _, hb.empty⟩
      · exact ⟨subset_rfl, hev⟩
  have hc := hb.count T hT
  rw [h, card_pair (fun h ↦ by rw [← h] at h3; simp at h3), h3] at hc
  have := hb.rank.le_card T
  rw [h3] at this
  have h1 : 3 - r T = 1 := by
    rcases Nat.lt_or_ge (3 - r T) 1 with h' | h'
    · rw [Nat.lt_one_iff.1 h'] at hc; simp at hc
    · rcases Nat.lt_or_ge (3 - r T) 2 with h'' | h''
      · omega
      · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h''; omega
  omega

theorem rank_singleton (hb : Binary E r ev) (hs : Simple E ev) {c : α} (hc : c ∈ E) :
    r {c} = 1 := by
  have h : evens ev {c} = {∅} := by
    ext D
    simp only [mem_evens, mem_singleton]
    constructor
    · rintro ⟨hD, hevD⟩
      rcases D.eq_empty_or_nonempty with h | h
      · exact h
      · have := hs D (hD.trans (singleton_subset_iff.2 hc)) hevD h
        have := card_le_card hD
        simp at this
        omega
    · rintro rfl; exact ⟨empty_subset _, hb.empty⟩
  have h1 := hb.count {c} (singleton_subset_iff.2 hc)
  rw [h, card_singleton, card_singleton] at h1
  have h2 := hb.rank.singleton_le c
  by_contra hne
  rw [show r {c} = 0 by omega] at h1
  simp at h1

/-- Two triangles meeting in one element span a `5`-set of rank `3`. -/
theorem rank_union_tri (hb : Binary E r ev) (hs : Simple E ev) {T T' : Finset α}
    (hT : T ⊆ E) (hT' : T' ⊆ E) (h3 : #T = 3) (h3' : #T' = 3) (hev : ev T) (hev' : ev T')
    (h1 : #(T ∩ T') = 1) : r (T ∪ T') = 3 := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := card_eq_one.1 h1
    have := hb.rank.submod T T'
    rw [hc, rank_singleton hb hs (hT (mem_inter.1 (hc ▸ mem_singleton_self c)).1),
      rank_tri hb hs hT h3 hev, rank_tri hb hs hT' h3' hev'] at this
    omega
  · obtain ⟨d, hd⟩ : (T' \ T).Nonempty := by
      rw [sdiff_nonempty]
      intro h
      rw [inter_eq_right.2 h] at h1
      omega
    rw [mem_sdiff] at hd
    set B := insert d T
    have hBE : B ⊆ E := insert_subset (hT' hd.1) hT
    have hB4 : #B = 4 := by rw [card_insert_of_notMem hd.2, h3]
    have hsub : evens ev B ⊆ {∅, T} := by
      intro D hD
      rw [mem_evens] at hD
      simp only [mem_insert, mem_singleton]
      by_contra hno
      push Not at hno
      have hne : D.Nonempty := hno.1
      have hD3 := hs D (hD.1.trans hBE) hD.2 hne
      have hDT : #(D \ T) ≤ 1 := by
        calc #(D \ T) ≤ #({d} : Finset α) := card_le_card fun x hx ↦ by
              rw [mem_sdiff] at hx
              have := hD.1 hx.1
              rw [mem_insert] at this
              rcases this with rfl | h
              · exact mem_singleton_self _
              · exact absurd h hx.2
          _ = 1 := card_singleton d
      have e1 := card_sdiff_add_card_inter D T
      have e2 := card_symmDiff_add D T
      have hsd := hs (D ∆ T) (symmDiff_subset_union.trans (union_subset (hD.1.trans hBE) hT))
        (hb.symmDiff hD.2 hev) (symmDiff_nonempty.2 hno.2)
      omega
    have hc := hb.count B hBE
    have h2 := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_singleton, hc, hB4] at h2
    have hrB : 3 ≤ r B := by
      by_contra hlt
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 2 ≤ 4 - r B by omega)
      omega
    exact hrB.trans (hb.rank.mono (insert_subset (mem_union_right _ hd.1) subset_union_left))

/-- The structure of a `5`-set of rank `3` in a simple binary matroid: it is the union of
exactly two triangles, which meet in one element. -/
theorem five_structure (hb : Binary E r ev) (hs : Simple E ev) {U : Finset α} (hU : U ⊆ E)
    (h5 : #U = 5) (hr : r U = 3) :
    ∃ T T', T ∈ tri E ev ∧ T' ∈ tri E ev ∧ T ≠ T' ∧ T ∪ T' = U ∧ ¬Disjoint T T' ∧
      ∀ A ∈ tri E ev, A ⊆ U → A = T ∨ A = T' := by
  have hc := hb.count U hU
  rw [h5, hr] at hc
  norm_num at hc
  have hmem : ∅ ∈ evens ev U := mem_evens.2 ⟨empty_subset _, hb.empty⟩
  obtain ⟨D1, hD1, hD1ne⟩ := exists_mem_ne (by omega : 1 < #(evens ev U)) ∅
  obtain ⟨D2, hD2, hD2ne⟩ := exists_mem_ne
    (by rw [card_erase_of_mem hmem]; omega : 1 < #((evens ev U).erase ∅)) D1
  rw [mem_erase] at hD2
  have hD1' := mem_evens.1 hD1
  have hD2' := mem_evens.1 hD2.2
  set D3 := D1 ∆ D2
  have hD3' : D3 ⊆ U ∧ ev D3 :=
    ⟨symmDiff_subset_union.trans (union_subset hD1'.1 hD2'.1), hb.symmDiff hD1'.2 hD2'.2⟩
  have hD3ne : D3 ≠ ∅ := by simpa [D3] using hD2ne.symm
  have h13 : D3 ≠ D1 := by
    intro h; apply hD2.1; simpa [D3] using h
  have h23 : D3 ≠ D2 := by
    intro h; apply hD1ne; simpa [D3] using h
  have hall : ∀ A ∈ evens ev U, A = ∅ ∨ A = D1 ∨ A = D2 ∨ A = D3 := by
    have hsub : ({∅, D1, D2, D3} : Finset (Finset α)) ⊆ evens ev U := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hmem
      · exact hD1
      · exact hD2.2
      · exact mem_evens.2 hD3'
    have hcard : #({∅, D1, D2, D3} : Finset (Finset α)) = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h23.symm]
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hD2ne.symm, h13.symm⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hD1ne.symm, hD2.1.symm, hD3ne.symm⟩
    have := eq_of_subset_of_card_le hsub (by omega)
    intro A hA
    rw [← this] at hA
    simpa using hA
  have s1 := hs D1 (hD1'.1.trans hU) hD1'.2 (ne_empty_iff_nonempty.1 hD1ne)
  have s2 := hs D2 (hD2'.1.trans hU) hD2'.2 (ne_empty_iff_nonempty.1 hD2.1)
  have s3 := hs D3 (hD3'.1.trans hU) hD3'.2 (ne_empty_iff_nonempty.1 hD3ne)
  have u12 := card_le_card (union_subset hD1'.1 hD2'.1)
  have u13 := card_le_card (union_subset hD1'.1 hD3'.1)
  have u23 := card_le_card (union_subset hD2'.1 hD3'.1)
  have i12 := card_union_add_card_inter D1 D2
  have i13 := card_union_add_card_inter D1 D3
  have i23 := card_union_add_card_inter D2 D3
  have d12 : #D3 + 2 * #(D1 ∩ D2) = #D1 + #D2 := card_symmDiff_add D1 D2
  have d13 := card_symmDiff_add D1 D3
  have d23 := card_symmDiff_add D2 D3
  have e13 : D1 ∆ D3 = D2 := by simp [D3]
  have e23 : D2 ∆ D3 = D1 := by simp [D3, symmDiff_comm D1 D2]
  rw [e13] at d13
  rw [e23] at d23
  -- the two triangles among `D1, D2, D3` and the remaining `4`-set
  have key : ∀ T T' W : Finset α, T ⊆ U → T' ⊆ U → ev T → ev T' → #T = 3 → #T' = 3 →
      #W = 4 → #(T ∩ T') = 1 → T ≠ T' →
      (∀ A ∈ evens ev U, A = ∅ ∨ A = T ∨ A = T' ∨ A = W) →
      ∃ T T', T ∈ tri E ev ∧ T' ∈ tri E ev ∧ T ≠ T' ∧ T ∪ T' = U ∧ ¬Disjoint T T' ∧
        ∀ A ∈ tri E ev, A ⊆ U → A = T ∨ A = T' := by
    intro T T' W hT hT' hev hev' h3 h3' hW h1 hne hall'
    refine ⟨T, T', mem_tri.2 ⟨hT.trans hU, h3, hev⟩, mem_tri.2 ⟨hT'.trans hU, h3', hev'⟩,
      hne, ?_, ?_, ?_⟩
    · apply eq_of_subset_of_card_le (union_subset hT hT')
      have := card_union_add_card_inter T T'
      omega
    · rw [disjoint_iff_inter_eq_empty]
      intro h; rw [h] at h1; simp at h1
    · intro A hA hAU
      rw [mem_tri] at hA
      rcases hall' A (mem_evens.2 ⟨hAU, hA.2.2⟩) with h | h | h | h
      · rw [h] at hA; simp at hA
      · exact Or.inl h
      · exact Or.inr h
      · rw [h] at hA; omega
  have hcases : #D3 = 4 ∨ #D1 = 4 ∨ #D2 = 4 := by omega
  rcases hcases with h | h | h
  · refine key D1 D2 D3 hD1'.1 hD2'.1 hD1'.2 hD2'.2 (by omega) (by omega) h (by omega)
      hD2ne.symm ?_
    intro A hA; rcases hall A hA with h' | h' | h' | h' <;> simp [h']
  · refine key D2 D3 D1 hD2'.1 hD3'.1 hD2'.2 hD3'.2 (by omega) (by omega) h (by omega)
      h23.symm ?_
    intro A hA; rcases hall A hA with h' | h' | h' | h' <;> simp [h']
  · refine key D1 D3 D2 hD1'.1 hD3'.1 hD1'.2 hD3'.2 (by omega) (by omega) h (by omega)
      h13.symm ?_
    intro A hA; rcases hall A hA with h' | h' | h' | h' <;> simp [h']

/-- Ordered pairs of triangles meeting in one element correspond two-to-one to `5`-sets of
rank `3`. -/
theorem card_meeting_pairs (hb : Binary E r ev) (hs : Simple E ev) :
    #((tri E ev).offDiag.filter fun p ↦ ¬Disjoint p.1 p.2) = 2 * nTab E r 5 3 := by
  rw [nTab, card_eq_sum_card_fiberwise (f := fun p ↦ p.1 ∪ p.2)
    (t := (E.powersetCard 5).filter fun U ↦ r U = 3)]
  · rw [sum_const_nat (m := 2), mul_comm]
    intro U hU
    rw [mem_filter, mem_powersetCard] at hU
    obtain ⟨T, T', hT, hT', hne, hU', hmeet, hall⟩ := five_structure hb hs hU.1.1 hU.1.2 hU.2
    rw [card_eq_two]
    refine ⟨(T, T'), (T', T), fun h ↦ hne (Prod.ext_iff.1 h).1, ?_⟩
    ext ⟨A, B⟩
    simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hA, hB, hAB⟩, -⟩, hAU⟩
      have hA' := hall A hA (hAU ▸ subset_union_left)
      have hB' := hall B hB (hAU ▸ subset_union_right)
      rcases hA' with rfl | rfl <;> rcases hB' with rfl | rfl
      · exact absurd rfl hAB
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hAB
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨⟨hT, hT', hne⟩, hmeet⟩, hU'⟩
      · exact ⟨⟨⟨hT', hT, hne.symm⟩, fun h ↦ hmeet h.symm⟩, by rw [union_comm, hU']⟩
  · rintro ⟨T, T'⟩ hp
    simp only [coe_filter, mem_offDiag, mem_tri, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨⟨hTE, hT3, hevT⟩, ⟨hT'E, hT3', hevT'⟩, hne⟩, hmeet⟩ := hp
    have h1 : #(T ∩ T') = 1 := by
      have := hb.card_inter_le_one hs hTE hT'E hT3 hT3' hevT hevT' hne
      have : #(T ∩ T') ≠ 0 := by
        rw [Ne, card_eq_zero, ← disjoint_iff_inter_eq_empty]; exact hmeet
      omega
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨union_subset hTE hT'E, ?_⟩, rank_union_tri hb hs hTE hT'E hT3 hT3' hevT hevT' h1⟩
    have := card_union_add_card_inter T T'
    omega

/-- **Lemma 1.** -/
theorem c6_identity (hb : Binary E r ev) (hs : Simple E ev) :
    2 * evCount E ev 6 + 2 * nTab E r 5 3 =
      2 * c6 E ev + (evCount E ev 3 * evCount E ev 3 - evCount E ev 3) := by
  have h1 := card_filter_add_card_filter_not (s := (tri E ev).offDiag)
    (fun p : Finset α × Finset α ↦ Disjoint p.1 p.2)
  rw [card_disjoint_pairs hb hs, card_meeting_pairs hb hs, offDiag_card] at h1
  have h2 := card_filter_add_card_filter_not (s := (E.powersetCard 6).filter ev)
    (IsCircuit ev)
  rw [filter_filter, filter_filter] at h2
  have h3 : (E.powersetCard 6).filter (fun D ↦ ev D ∧ IsCircuit ev D) =
      (E.powersetCard 6).filter (IsCircuit ev) :=
    filter_congr fun D _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  rw [h3] at h2
  rw [evCount, ← h2, c6, evCount, ← tri]
  omega

theorem c6_eq {β : Type*} [DecidableEq β] {E' : Finset β} {r' : Finset β → ℕ}
    {ev' : Finset β → Prop} [DecidablePred ev'] (hb : Binary E r ev) (hs : Simple E ev)
    (hb' : Binary E' r' ev') (hs' : Simple E' ev') (ht : SameTable E r E' r') :
    c6 E ev = c6 E' ev' := by
  have h1 := c6_identity hb hs
  have h2 := c6_identity hb' hs'
  rw [← evCount_eq hb hb' ht, ← evCount_eq hb hb' ht, ← ht.tab] at h2
  omega

end Binary

/-! ### Lemma 2: series classes -/

/-- `e` and `f` are in series: every even set contains both or neither. -/
def Series (E : Finset α) (ev : Finset α → Prop) (e f : α) : Prop :=
  ∀ D ∈ E.powerset, ev D → (e ∈ D ↔ f ∈ D)

instance (E : Finset α) (ev : Finset α → Prop) [DecidablePred ev] (e f : α) :
    Decidable (Series E ev e f) :=
  inferInstanceAs (Decidable (∀ D ∈ E.powerset, ev D → (e ∈ D ↔ f ∈ D)))

/-- All elements of `S` lie in one series class. -/
def InClass (E : Finset α) (ev : Finset α → Prop) (S : Finset α) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, Series E ev e f

instance (E : Finset α) (ev : Finset α → Prop) [DecidablePred ev] :
    DecidablePred (InClass E ev) :=
  fun S ↦ inferInstanceAs (Decidable (∀ e ∈ S, ∀ f ∈ S, Series E ev e f))

/-- The number `σ_j` of `j`-element sets inside one series class. -/
def sigma (E : Finset α) (ev : Finset α → Prop) [DecidablePred ev] (j : ℕ) : ℕ :=
  #((E.powersetCard j).filter (InClass E ev))

/-- The series class of `e`. -/
def seriesClass (E : Finset α) (ev : Finset α → Prop) [DecidablePred ev] (e : α) :
    Finset α :=
  E.filter (Series E ev e)

/-- The series classes. -/
def classes (E : Finset α) (ev : Finset α → Prop) [DecidablePred ev] : Finset (Finset α) :=
  E.image (seriesClass E ev)

/-- `p = ∑_c ⌊|c| / 2⌋`: the largest number of disjoint series pairs. -/
def pSeries (E : Finset α) (ev : Finset α → Prop) [DecidablePred ev] : ℕ :=
  ∑ c ∈ classes E ev, #c / 2

section Series

variable {E : Finset α} {ev : Finset α → Prop} [DecidablePred ev]

omit [DecidableEq α] [DecidablePred ev] in
theorem Series.refl (e : α) : Series E ev e e := fun _ _ _ ↦ Iff.rfl

omit [DecidableEq α] [DecidablePred ev] in
theorem Series.symm {e f : α} (h : Series E ev e f) : Series E ev f e :=
  fun D hD hev ↦ (h D hD hev).symm

omit [DecidableEq α] [DecidablePred ev] in
theorem Series.trans {e f g : α} (h : Series E ev e f) (h' : Series E ev f g) :
    Series E ev e g :=
  fun D hD hev ↦ (h D hD hev).trans (h' D hD hev)

theorem seriesClass_eq {e f : α} (h : Series E ev e f) :
    seriesClass E ev e = seriesClass E ev f := by
  ext x
  simp only [seriesClass, mem_filter]
  exact ⟨fun ⟨hx, h'⟩ ↦ ⟨hx, h.symm.trans h'⟩, fun ⟨hx, h'⟩ ↦ ⟨hx, h.trans h'⟩⟩

theorem disjoint_classes {c c' : Finset α} (hc : c ∈ classes E ev) (hc' : c' ∈ classes E ev)
    (hne : c ≠ c') : Disjoint c c' := by
  simp only [classes, mem_image] at hc hc'
  obtain ⟨e, -, rfl⟩ := hc
  obtain ⟨e', -, rfl⟩ := hc'
  rw [disjoint_left]
  intro x hx hx'
  simp only [seriesClass, mem_filter] at hx hx'
  exact hne (seriesClass_eq (hx.2.trans hx'.2.symm))

theorem inClass_iff_subset {S : Finset α} (hS : S ⊆ E) (hne : S.Nonempty) :
    InClass E ev S ↔ ∃ c ∈ classes E ev, S ⊆ c := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := hne
    refine ⟨seriesClass E ev e, mem_image_of_mem _ (hS he), fun f hf ↦ ?_⟩
    exact mem_filter.2 ⟨hS hf, h e he f hf⟩
  · rintro ⟨c, hc, hSc⟩ f hf g hg
    simp only [classes, mem_image] at hc
    obtain ⟨e, -, rfl⟩ := hc
    have h1 := (mem_filter.1 (hSc hf)).2
    have h2 := (mem_filter.1 (hSc hg)).2
    exact h1.symm.trans h2

theorem subset_of_mem_classes {c : Finset α} (hc : c ∈ classes E ev) : c ⊆ E := by
  simp only [classes, mem_image] at hc
  obtain ⟨e, -, rfl⟩ := hc
  exact filter_subset _ _

theorem sigma_eq_sum {j : ℕ} (hj : 1 ≤ j) :
    sigma E ev j = ∑ c ∈ classes E ev, (#c).choose j := by
  have h : (E.powersetCard j).filter (InClass E ev) =
      (classes E ev).biUnion (fun c ↦ c.powersetCard j) := by
    ext S
    simp only [mem_filter, mem_powersetCard, mem_biUnion]
    constructor
    · rintro ⟨⟨hS, hj'⟩, hin⟩
      obtain ⟨c, hc, hSc⟩ := (inClass_iff_subset hS (card_pos.1 (by omega))).1 hin
      exact ⟨c, hc, hSc, hj'⟩
    · rintro ⟨c, hc, hSc, hj'⟩
      have hS := hSc.trans (subset_of_mem_classes hc)
      exact ⟨⟨hS, hj'⟩, (inClass_iff_subset hS (card_pos.1 (by omega))).2 ⟨c, hc, hSc⟩⟩
  rw [sigma, h, card_biUnion]
  · simp_rw [card_powersetCard]
  · intro c hc c' hc' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro S hS hS'
    rw [mem_powersetCard] at hS hS'
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < #S)
    exact disjoint_left.1 (disjoint_classes hc hc' hne) (hS.1 hx) (hS'.1 hx)

theorem four_mul_half {i m : ℕ} (hi : i ≤ m) (hm : 1 ≤ m) :
    (4 * (i / 2 : ℕ) : ℤ) =
      ∑ j ∈ range (m - 1), (-2 : ℤ) ^ (j + 2) * (i.choose (j + 2) : ℤ) := by
  have hbin : ∑ j ∈ range (m + 1), (-2 : ℤ) ^ j * (i.choose j : ℤ) = (-1) ^ i := by
    have := add_pow (-2 : ℤ) 1 i
    norm_num at this
    rw [this]
    symm
    apply sum_subset (range_subset_range.2 (by omega))
    intro j hj hj'
    simp only [mem_range, not_lt] at hj hj'
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  rw [show m + 1 = m - 1 + 1 + 1 by omega, sum_range_succ', sum_range_succ'] at hbin
  simp only [zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
    Nat.choose_one_right] at hbin
  simp only [show ∀ j : ℕ, j + 1 + 1 = j + 2 from fun _ ↦ rfl] at hbin
  rcases Nat.even_or_odd i with hev | hodd
  · rw [hev.neg_one_pow] at hbin
    obtain ⟨k, rfl⟩ := hev
    have : (k + k) / 2 = k := by omega
    rw [this]
    push_cast at hbin ⊢
    linarith
  · rw [hodd.neg_one_pow] at hbin
    obtain ⟨k, rfl⟩ := hodd
    have : (2 * k + 1) / 2 = k := by omega
    rw [this]
    push_cast at hbin ⊢
    linarith

theorem four_mul_pSeries (hm : 1 ≤ #E) :
    (4 * pSeries E ev : ℤ) =
      ∑ j ∈ range (#E - 1), (-2 : ℤ) ^ (j + 2) * (sigma E ev (j + 2) : ℤ) := by
  rw [pSeries, Nat.cast_sum, mul_sum]
  rw [sum_congr rfl fun c hc ↦ four_mul_half (card_le_card (subset_of_mem_classes hc)) hm]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sigma_eq_sum (by omega), Nat.cast_sum, mul_sum]

end Series

namespace Binary

variable {E : Finset α} {r : Finset α → ℕ} {ev : Finset α → Prop} [DecidablePred ev]

/-- **Lemma 2.** A nonempty set lies in one series class if and only if deleting it halves
the number of even sets. -/
theorem inClass_iff (hb : Binary E r ev) (hbr : Bridgeless E ev) {S : Finset α} (hS : S ⊆ E)
    (hne : S.Nonempty) : InClass E ev S ↔ #(evens ev E) = 2 * #(evens ev (E \ S)) := by
  set K := evens ev (E \ S)
  have hK : ∀ D, D ∈ K ↔ D ∈ evens ev E ∧ Disjoint D S := by
    intro D
    simp only [K, mem_evens, subset_sdiff]
    tauto
  have hKsub : K ⊆ evens ev E := fun D hD ↦ ((hK D).1 hD).1
  have himg : ∀ D0 ∈ evens ev E, K.image (D0 ∆ ·) ⊆ evens ev E := by
    intro D0 hD0 D hD
    obtain ⟨D', hD', rfl⟩ := mem_image.1 hD
    rw [mem_evens] at hD0 ⊢
    have := mem_evens.1 (hKsub hD')
    exact ⟨symmDiff_subset_union.trans (union_subset hD0.1 this.1),
      hb.symmDiff hD0.2 this.2⟩
  have hcardimg : ∀ D0, #(K.image (D0 ∆ ·)) = #K := fun D0 ↦
    card_image_of_injective _ (symmDiff_right_injective D0)
  have hmemimg : ∀ D0 x, x ∈ D0 → x ∈ S → ∀ D ∈ K.image (D0 ∆ ·), x ∈ D := by
    intro D0 x hx hxS D hD
    obtain ⟨D', hD', rfl⟩ := mem_image.1 hD
    have : x ∉ D' := fun h ↦ disjoint_left.1 ((hK D').1 hD').2 h hxS
    rw [mem_symmDiff]; exact Or.inl ⟨hx, this⟩
  constructor
  · intro h
    obtain ⟨e, he⟩ := hne
    obtain ⟨D0, hD0E, hev0, he0⟩ := hbr e (hS he)
    have hD0 : D0 ∈ evens ev E := mem_evens.2 ⟨hD0E, hev0⟩
    have hdisj : Disjoint K (K.image (D0 ∆ ·)) := by
      rw [disjoint_left]
      intro D hD hD'
      exact disjoint_left.1 ((hK D).1 hD).2 (hmemimg D0 e he0 he D hD') he
    have hcover : evens ev E ⊆ K ∪ K.image (D0 ∆ ·) := by
      intro D hD
      by_cases hds : Disjoint D S
      · exact mem_union_left _ ((hK D).2 ⟨hD, hds⟩)
      · rw [not_disjoint_iff] at hds
        obtain ⟨f, hfD, hfS⟩ := hds
        have hSD : ∀ g ∈ S, g ∈ D := fun g hg ↦
          (h f hfS g hg D (mem_powerset.2 (mem_evens.1 hD).1) (mem_evens.1 hD).2).1 hfD
        refine mem_union_right _ (mem_image.2 ⟨D0 ∆ D, (hK _).2 ⟨?_, ?_⟩, ?_⟩)
        · have := mem_evens.1 hD
          exact mem_evens.2 ⟨symmDiff_subset_union.trans (union_subset hD0E this.1),
            hb.symmDiff hev0 this.2⟩
        · rw [disjoint_right]
          intro g hg
          have hgD0 : g ∈ D0 :=
            (h e he g hg D0 (mem_powerset.2 hD0E) hev0).1 he0
          rw [mem_symmDiff]
          have := hSD g hg
          tauto
        · simp
    have := card_le_card hcover
    rw [card_union_of_disjoint hdisj, hcardimg] at this
    have := card_le_card (union_subset hKsub (himg D0 hD0))
    rw [card_union_of_disjoint hdisj, hcardimg] at this
    omega
  · intro h
    by_contra hno
    simp only [InClass, Series, not_forall] at hno
    obtain ⟨e, he, f, hf, D1, hD1, hev1, hiff⟩ := hno
    have key : ∀ e f : α, e ∈ S → f ∈ S → ∀ D1 ∈ evens ev E, e ∈ D1 → f ∉ D1 → False := by
      intro e f he hf D1 hD1 he1 hf1
      obtain ⟨D2, hD2E, hev2, hf2⟩ := hbr f (hS hf)
      have hD2 : D2 ∈ evens ev E := mem_evens.2 ⟨hD2E, hev2⟩
      have d1 : Disjoint K (K.image (D1 ∆ ·)) := by
        rw [disjoint_left]
        intro D hD hD'
        exact disjoint_left.1 ((hK D).1 hD).2 (hmemimg D1 e he1 he D hD') he
      have d2 : Disjoint (K ∪ K.image (D1 ∆ ·)) (K.image (D2 ∆ ·)) := by
        rw [disjoint_union_left]
        constructor
        · rw [disjoint_left]
          intro D hD hD'
          exact disjoint_left.1 ((hK D).1 hD).2 (hmemimg D2 f hf2 hf D hD') hf
        · rw [disjoint_left]
          intro D hD hD'
          have h2 := hmemimg D2 f hf2 hf D hD'
          obtain ⟨D'', hD'', rfl⟩ := mem_image.1 hD
          have : f ∉ D'' := fun h ↦ disjoint_left.1 ((hK D'').1 hD'').2 h hf
          rw [mem_symmDiff] at h2
          tauto
      have hsub := union_subset (union_subset hKsub (himg D1 hD1)) (himg D2 hD2)
      have := card_le_card hsub
      rw [card_union_of_disjoint d2, card_union_of_disjoint d1, hcardimg, hcardimg] at this
      have : 0 < #K := hb.card_evens_pos (E \ S)
      omega
    have hD1' : D1 ∈ evens ev E := mem_evens.2 ⟨mem_powerset.1 hD1, hev1⟩
    by_cases he1 : e ∈ D1
    · exact key e f he hf D1 hD1' he1 (fun h ↦ hiff ⟨fun _ ↦ h, fun _ ↦ he1⟩)
    · exact key f e hf he D1 hD1' (by tauto) he1

theorem card_filter_rank (hr : IsRank r) (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    #((E.powersetCard k).filter fun B ↦ P (r B)) =
      ∑ s ∈ range (#E + 1), if P s then nTab E r k s else 0 := by
  rw [card_eq_sum_card_fiberwise (f := r) (t := range (#E + 1))]
  · refine sum_congr rfl fun s _ ↦ ?_
    rw [filter_filter, nTab]
    split_ifs with hP
    · congr 1
      refine filter_congr fun B _ ↦ ?_
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hP, h⟩⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro B _ ⟨h1, h2⟩
      exact hP (h2 ▸ h1)
  · intro B hB
    simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hB
    simp only [coe_range, Set.mem_Iio]
    have := hr.le_card B
    have := card_le_card hB.1.1
    omega

theorem sigma_eq_filter (hb : Binary E r ev) (hbr : Bridgeless E ev) {j : ℕ} (hj : 1 ≤ j)
    (hjE : j ≤ #E) :
    sigma E ev j = #((E.powersetCard (#E - j)).filter fun B ↦
      2 ^ (#E - r E) = 2 * 2 ^ (#E - j - r B)) := by
  rw [sigma]
  refine card_nbij' (E \ ·) (E \ ·) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨hSE, hSj⟩, hin⟩ := hS
    have hcard : #(E \ S) = #E - j := by rw [card_sdiff_of_subset hSE, hSj]
    refine ⟨⟨sdiff_subset, hcard⟩, ?_⟩
    have h := (hb.inClass_iff hbr hSE (card_pos.1 (by omega))).1 hin
    rw [hb.count E subset_rfl, hb.count _ sdiff_subset, hcard] at h
    exact h
  · intro B hB
    simp only [mem_coe, mem_filter, mem_powersetCard] at hB ⊢
    obtain ⟨⟨hBE, hBj⟩, hP⟩ := hB
    have hcard : #(E \ B) = j := by
      rw [card_sdiff_of_subset hBE, hBj]
      omega
    refine ⟨⟨sdiff_subset, hcard⟩, ?_⟩
    rw [hb.inClass_iff hbr sdiff_subset (card_pos.1 (by omega)), Finset.sdiff_sdiff_eq_self hBE,
      hb.count E subset_rfl, hb.count B hBE, hBj, hP]
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1.1
  · intro B hB
    simp only [mem_coe, mem_filter, mem_powersetCard] at hB
    exact Finset.sdiff_sdiff_eq_self hB.1.1

theorem sigma_eq {β : Type*} [DecidableEq β] {E' : Finset β} {r' : Finset β → ℕ}
    {ev' : Finset β → Prop} [DecidablePred ev'] (hb : Binary E r ev) (hbr : Bridgeless E ev)
    (hb' : Binary E' r' ev') (hbr' : Bridgeless E' ev') (ht : SameTable E r E' r') {j : ℕ}
    (hj : 1 ≤ j) (hjE : j ≤ #E) : sigma E ev j = sigma E' ev' j := by
  have h1 := card_filter_rank (E := E) hb.rank (#E - j)
    (fun s ↦ 2 ^ (#E - r E) = 2 * 2 ^ (#E - j - s))
  have h2 := card_filter_rank (E := E') hb'.rank (#E' - j)
    (fun s ↦ 2 ^ (#E' - r' E') = 2 * 2 ^ (#E' - j - s))
  rw [hb.sigma_eq_filter hbr hj hjE, hb'.sigma_eq_filter hbr' hj (ht.card ▸ hjE), h1, h2]
  simp_rw [ht.card, ht.rank, ht.tab]

theorem pSeries_eq {β : Type*} [DecidableEq β] {E' : Finset β} {r' : Finset β → ℕ}
    {ev' : Finset β → Prop} [DecidablePred ev'] (hb : Binary E r ev) (hbr : Bridgeless E ev)
    (hb' : Binary E' r' ev') (hbr' : Bridgeless E' ev') (ht : SameTable E r E' r')
    (hm : 1 ≤ #E) : pSeries E ev = pSeries E' ev' := by
  have h1 := four_mul_pSeries (ev := ev) hm
  have h2 := four_mul_pSeries (ev := ev') (ht.card ▸ hm)
  rw [← ht.card] at h2
  have : (4 * pSeries E ev : ℤ) = 4 * pSeries E' ev' := by
    rw [h1, h2]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    rw [sigma_eq hb hbr hb' hbr' ht (by omega) (by omega)]
  omega

end Binary

/-! ### Disjoint series pairs -/

/-- A family of pairwise disjoint series pairs. -/
def IsPairing (E : Finset α) (ev : Finset α → Prop) (P : Finset (Finset α)) : Prop :=
  (∀ π ∈ P, π ⊆ E ∧ #π = 2 ∧ InClass E ev π) ∧ (P : Set (Finset α)).PairwiseDisjoint id

section Pairing

variable {E : Finset α} {ev : Finset α → Prop} [DecidablePred ev]

theorem IsPairing.card_le {P : Finset (Finset α)} (h : IsPairing E ev P) :
    #P ≤ pSeries E ev := by
  have hcover : P ⊆ (classes E ev).biUnion fun c ↦ P.filter (· ⊆ c) := by
    intro π hπ
    obtain ⟨hπE, h2, hin⟩ := h.1 π hπ
    obtain ⟨c, hc, hπc⟩ := (inClass_iff_subset hπE (card_pos.1 (by omega))).1 hin
    exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨hπ, hπc⟩⟩
  refine (card_le_card hcover).trans ((card_biUnion_le).trans (sum_le_sum fun c _ ↦ ?_))
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hdisj : ((P.filter (· ⊆ c) : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint id :=
    h.2.subset (by intro x hx; exact (mem_filter.1 hx).1)
  have := card_biUnion hdisj
  simp only [id] at this
  rw [sum_congr rfl fun π hπ ↦ (h.1 π (mem_filter.1 hπ).1).2.1, sum_const, smul_eq_mul] at this
  rw [← this]
  exact card_le_card (biUnion_subset.2 fun π hπ ↦ (mem_filter.1 hπ).2)

omit [DecidableEq α] in
theorem exists_pairs_in (s : Finset α) :
    ∃ Q : Finset (Finset α), (∀ π ∈ Q, π ⊆ s ∧ #π = 2) ∧
      (Q : Set (Finset α)).PairwiseDisjoint id ∧ #Q = #s / 2 := by
  classical
  induction h : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hn : n < 2
    · exact ⟨∅, by simp, by simp, by simp; omega⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < #s)
      set s' := (s.erase a).erase b
      have hs' : #s' = n - 2 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hab, hb⟩), card_erase_of_mem ha]
        omega
      obtain ⟨Q, hQ, hQd, hQc⟩ := ih (n - 2) (by omega) s' hs'
      have hab' : ∀ π ∈ Q, Disjoint ({a, b} : Finset α) π := by
        intro π hπ
        rw [disjoint_left]
        intro x hx hxπ
        have := (hQ π hπ).1 hxπ
        simp only [s', mem_erase] at this
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact this.2.1 rfl
        · exact this.1 rfl
      have hnot : ({a, b} : Finset α) ∉ Q := by
        intro h
        have := hab' _ h
        rw [disjoint_self_iff_empty] at this
        simp at this
      refine ⟨insert {a, b} Q, ?_, ?_, ?_⟩
      · intro π hπ
        rw [mem_insert] at hπ
        rcases hπ with rfl | hπ
        · exact ⟨insert_subset ha (singleton_subset_iff.2 hb), card_pair hab⟩
        · exact ⟨(hQ π hπ).1.trans ((erase_subset _ _).trans (erase_subset _ _)), (hQ π hπ).2⟩
      · rw [coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨hQd, fun π hπ _ ↦ hab' π hπ⟩
      · rw [card_insert_of_notMem hnot, hQc]
        omega

theorem exists_pairing : ∃ P, IsPairing E ev P ∧ #P = pSeries E ev := by
  choose Q hQ hQd hQc using fun c : Finset α ↦ exists_pairs_in c
  have hd : ((classes E ev : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint Q := by
    intro c hc c' hc' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro π hπ hπ'
    obtain ⟨x, hx⟩ := card_pos.1 (by have := (hQ c π hπ).2; omega : 0 < #π)
    exact disjoint_left.1 (disjoint_classes hc hc' hne) ((hQ c π hπ).1 hx) ((hQ c' π hπ').1 hx)
  refine ⟨(classes E ev).biUnion Q, ⟨?_, ?_⟩, ?_⟩
  · intro π hπ
    obtain ⟨c, hc, hπ⟩ := mem_biUnion.1 hπ
    have hπE := (hQ c π hπ).1.trans (subset_of_mem_classes hc)
    refine ⟨hπE, (hQ c π hπ).2, ?_⟩
    exact (inClass_iff_subset hπE (card_pos.1 (by have := (hQ c π hπ).2; omega))).2
      ⟨c, hc, (hQ c π hπ).1⟩
  · intro π hπ π' hπ' hne
    obtain ⟨c, hc, hπ⟩ := mem_biUnion.1 (mem_coe.1 hπ)
    obtain ⟨c', hc', hπ'⟩ := mem_biUnion.1 (mem_coe.1 hπ')
    by_cases hcc : c = c'
    · subst hcc
      exact hQd c hπ hπ' hne
    · exact disjoint_of_subset_left (hQ c π hπ).1
        (disjoint_of_subset_right (hQ c' π' hπ').1 (disjoint_classes hc hc' hcc))
  · rw [card_biUnion hd, pSeries]
    exact sum_congr rfl fun c _ ↦ hQc c

end Pairing

end LittleGrasshopper.Tutte
