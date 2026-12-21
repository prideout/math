/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Tutte.Irreducible
public import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary matroids presented by their even sets

The cycle matroid of a graph is binary: its *even sets* (edge sets in which every vertex has
even degree) form a group under symmetric difference, and the even subsets of `A` number
`2 ^ (|A| - r(A))`. This file works with an abstract rank function `r` and an abstract
predicate `ev` with these properties (`Binary`).

It proves:

- even sets split along a direct sum, so circuits (minimal nonempty even sets) lie on one
  side (`Binary.ev_inter_of_sep`, `Binary.circuit_subset_of_sep`);
- connected matroids with at least two elements have no coloops (`Binary.bridgeless`);
- equal Tutte polynomials give equal tables `N(k, s)` of `k`-element sets of rank `s`
  (`sameTable_of_tp`), and the table determines the number of even sets of each size
  (`Binary.evCount_eq`).
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

open Finset MvPolynomial
open scoped symmDiff

variable {α : Type*} [DecidableEq α]

theorem card_symmDiff_add (s t : Finset α) : #(s ∆ t) + 2 * #(s ∩ t) = #s + #t := by
  rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := card_sdiff_add_card_inter s t
  have h2 := card_sdiff_add_card_inter t s
  rw [inter_comm] at h2
  omega

/-- The even subsets of `A`. -/
def evens (ev : Finset α → Prop) [DecidablePred ev] (A : Finset α) : Finset (Finset α) :=
  A.powerset.filter ev

omit [DecidableEq α] in
theorem mem_evens {ev : Finset α → Prop} [DecidablePred ev] {A D : Finset α} :
    D ∈ evens ev A ↔ D ⊆ A ∧ ev D := by
  simp [evens]

/-- `r` and `ev` are the rank function and the even sets of a binary matroid on `E`. -/
structure Binary (E : Finset α) (r : Finset α → ℕ) (ev : Finset α → Prop) [DecidablePred ev] :
    Prop where
  rank : IsRank r
  empty : ev ∅
  symmDiff : ∀ ⦃D D' : Finset α⦄, ev D → ev D' → ev (D ∆ D')
  count : ∀ A ⊆ E, #(evens ev A) = 2 ^ (#A - r A)

/-- A circuit: a minimal nonempty even set. -/
def IsCircuit (ev : Finset α → Prop) (D : Finset α) : Prop :=
  ev D ∧ D.Nonempty ∧ ∀ D' ∈ D.powerset, ev D' → D'.Nonempty → D' = D

instance (ev : Finset α → Prop) [DecidablePred ev] : DecidablePred (IsCircuit ev) :=
  fun D ↦ inferInstanceAs (Decidable (ev D ∧ D.Nonempty ∧
    ∀ D' ∈ D.powerset, ev D' → D'.Nonempty → D' = D))

omit [DecidableEq α] in
theorem IsCircuit.eq {ev : Finset α → Prop} {D D' : Finset α} (h : IsCircuit ev D)
    (hD' : D' ⊆ D) (hev : ev D') (hne : D'.Nonempty) : D' = D :=
  h.2.2 D' (mem_powerset.2 hD') hev hne

/-- The matroid has no circuits of size `1` or `2`. -/
def Simple (E : Finset α) (ev : Finset α → Prop) : Prop :=
  ∀ D ⊆ E, ev D → D.Nonempty → 3 ≤ #D

/-- Every element lies in an even set. -/
def Bridgeless (E : Finset α) (ev : Finset α → Prop) : Prop :=
  ∀ e ∈ E, ∃ D ⊆ E, ev D ∧ e ∈ D

namespace Binary

variable {E : Finset α} {r : Finset α → ℕ} {ev : Finset α → Prop} [DecidablePred ev]

theorem ev_union (hb : Binary E r ev) {D D' : Finset α} (h : ev D) (h' : ev D')
    (hd : Disjoint D D') : ev (D ∪ D') := by
  rw [← symmDiff_eq_union hd]; exact hb.symmDiff h h'

theorem ev_sdiff (hb : Binary E r ev) {D D' : Finset α} (h : ev D) (h' : ev D')
    (hs : D' ⊆ D) : ev (D \ D') := by
  have : D ∆ D' = D \ D' := by
    rw [Finset.symmDiff_def, sdiff_eq_empty_iff_subset.2 hs, union_empty]
  rw [← this]; exact hb.symmDiff h h'

theorem card_evens_pos (hb : Binary E r ev) (A : Finset α) : 0 < #(evens ev A) :=
  card_pos.2 ⟨∅, mem_evens.2 ⟨empty_subset _, hb.empty⟩⟩

/-- Along a direct sum `Y = X ⊔ (Y \ X)`, the even subsets of `Y` split. -/
theorem ev_inter_of_sep (hb : Binary E r ev) {X Y : Finset α} (hXY : X ⊆ Y) (hY : Y ⊆ E)
    (hsep : r X + r (Y \ X) ≤ r Y) {D : Finset α} (hD : D ⊆ Y) (hev : ev D) :
    ev (D ∩ X) := by
  set P := evens ev X ×ˢ evens ev (Y \ X)
  have hsplit : ∀ p ∈ P, (p.1 ∪ p.2) ∩ X = p.1 ∧ (p.1 ∪ p.2) \ X = p.2 := by
    rintro ⟨a, b⟩ hab
    simp only [P, mem_product, mem_evens] at hab
    obtain ⟨⟨ha, -⟩, ⟨hb', -⟩⟩ := hab
    constructor
    · ext x
      simp only [mem_inter, mem_union]
      have h1 : x ∈ a → x ∈ X := fun h ↦ ha h
      have h2 : x ∈ b → x ∉ X := fun h ↦ (mem_sdiff.1 (hb' h)).2
      tauto
    · ext x
      simp only [mem_sdiff, mem_union]
      have h1 : x ∈ a → x ∈ X := fun h ↦ ha h
      have h2 : x ∈ b → x ∉ X := fun h ↦ (mem_sdiff.1 (hb' h)).2
      tauto
  have hinj : Set.InjOn (fun p : Finset α × Finset α ↦ p.1 ∪ p.2) P := by
    intro p hp q hq heq
    have h1 := hsplit p hp
    have h2 := hsplit q hq
    simp only at heq
    rw [heq] at h1
    exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  have hmaps : ∀ p ∈ P, p.1 ∪ p.2 ∈ evens ev Y := by
    rintro ⟨a, b⟩ hab
    simp only [P, mem_product, mem_evens] at hab ⊢
    refine ⟨union_subset (hab.1.1.trans hXY) (hab.2.1.trans sdiff_subset), ?_⟩
    refine hb.ev_union hab.1.2 hab.2.2 ?_
    exact disjoint_of_subset_left hab.1.1 (disjoint_of_subset_right hab.2.1 disjoint_sdiff)
  have hcard : #(evens ev Y) ≤ #(P.image fun p ↦ p.1 ∪ p.2) := by
    rw [card_image_of_injOn hinj, card_product, hb.count Y hY, hb.count X (hXY.trans hY),
      hb.count _ (sdiff_subset.trans hY), ← pow_add]
    apply Nat.pow_le_pow_right (by norm_num)
    have := hb.rank.le_card X
    have := hb.rank.le_card (Y \ X)
    have := card_sdiff_add_card_eq_card hXY
    omega
  have heq : P.image (fun p ↦ p.1 ∪ p.2) = evens ev Y :=
    eq_of_subset_of_card_le (fun x hx ↦ by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact hmaps p hp) hcard
  have hDY : D ∈ evens ev Y := mem_evens.2 ⟨hD, hev⟩
  rw [← heq, mem_image] at hDY
  obtain ⟨p, hp, rfl⟩ := hDY
  rw [(hsplit p hp).1]
  simp only [P, mem_product, mem_evens] at hp
  exact hp.1.2

/-- A circuit lies on one side of a direct sum. -/
theorem circuit_subset_of_sep (hb : Binary E r ev) {X Y : Finset α} (hXY : X ⊆ Y)
    (hY : Y ⊆ E) (hsep : r X + r (Y \ X) ≤ r Y) {D : Finset α} (hD : D ⊆ Y)
    (hc : IsCircuit ev D) : D ⊆ X ∨ D ⊆ Y \ X := by
  have h1 := hb.ev_inter_of_sep hXY hY hsep hD hc.1
  by_cases hne : (D ∩ X).Nonempty
  · left
    rw [← hc.eq inter_subset_left h1 hne]
    exact inter_subset_right
  · right
    intro x hx
    exact mem_sdiff.2 ⟨hD hx, fun hxX ↦ hne ⟨x, mem_inter.2 ⟨hx, hxX⟩⟩⟩

/-- An even set of nullity at most one is a circuit. -/
theorem isCircuit_of_card_le (hb : Binary E r ev) {D : Finset α} (hD : D ⊆ E) (hev : ev D)
    (hne : D.Nonempty) (h : #D ≤ r D + 1) : IsCircuit ev D := by
  refine ⟨hev, hne, fun D' hD' hev' hne' ↦ ?_⟩
  rw [mem_powerset] at hD'
  have h2 : #(evens ev D) ≤ 2 := by
    rw [hb.count D hD]
    calc 2 ^ (#D - r D) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 := rfl
  by_contra hne2
  have hsub : ({∅, D', D} : Finset (Finset α)) ⊆ evens ev D := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_evens.2 ⟨empty_subset _, hb.empty⟩
    · exact mem_evens.2 ⟨hD', hev'⟩
    · exact mem_evens.2 ⟨subset_rfl, hev⟩
  have h3 : #({∅, D', D} : Finset (Finset α)) = 3 := by
    rw [card_insert_of_notMem, card_pair hne2]
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h ↦ hne'.ne_empty h.symm, fun h ↦ hne.ne_empty h.symm⟩
  have := card_le_card hsub
  omega

/-- In a connected matroid with at least two elements, every element lies in an even set. -/
theorem bridgeless (hb : Binary E r ev) (hc : Conn E r) (h2 : 2 ≤ #E) : Bridgeless E ev := by
  intro e he
  have hE : E = insert e (E.erase e) := (insert_erase he).symm
  have hEn : (E.erase e).Nonempty := card_pos.1 (by rw [card_erase_of_mem he]; omega)
  have hc' : Conn (insert e (E.erase e)) r := hE ▸ hc
  have h1 := hb.rank.conn_not_coloop hc' (notMem_erase e E) hEn
  rw [← hE] at h1
  have c1 := hb.count E subset_rfl
  have c2 := hb.count (E.erase e) (erase_subset e E)
  rw [card_erase_of_mem he, ← h1] at c2
  by_contra hno
  push Not at hno
  have hsub : evens ev E ⊆ evens ev (E.erase e) := by
    intro D hD
    rw [mem_evens] at hD ⊢
    refine ⟨fun x hx ↦ mem_erase.2 ⟨?_, hD.1 hx⟩, hD.2⟩
    rintro rfl
    exact hno D hD.1 hD.2 hx
  have h3 := card_le_card hsub
  rw [c1, c2] at h3
  have h4 := hb.rank.le_card (E.erase e)
  rw [card_erase_of_mem he, ← h1] at h4
  have h5 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h3
  omega

end Binary

/-! ### The rank-size table -/

/-- The number `N(k, s)` of `k`-element subsets of `E` of rank `s`. -/
def nTab (E : Finset α) (r : Finset α → ℕ) (k s : ℕ) : ℕ :=
  #((E.powersetCard k).filter fun A ↦ r A = s)

/-- The number of `k`-element even subsets of `E`. -/
def evCount (E : Finset α) (ev : Finset α → Prop) [DecidablePred ev] (k : ℕ) : ℕ :=
  #((E.powersetCard k).filter ev)

/-- Two matroids with the same size, rank and table `N(k, s)`. -/
structure SameTable {β : Type*} (E : Finset α) (r : Finset α → ℕ) (E' : Finset β)
    (r' : Finset β → ℕ) : Prop where
  card : #E = #E'
  rank : r E = r' E'
  tab : ∀ k s, nTab E r k s = nTab E' r' k s

omit [DecidableEq α] in
theorem SameTable.symm {β : Type*} {E : Finset α} {r : Finset α → ℕ} {E' : Finset β}
    {r' : Finset β → ℕ} (h : SameTable E r E' r') : SameTable E' r' E r :=
  ⟨h.card.symm, h.rank.symm, fun k s ↦ (h.tab k s).symm⟩

omit [DecidableEq α] in
theorem eval_one_rg (E : Finset α) (r : Finset α → ℕ) :
    eval (fun _ ↦ (1 : ℤ)) (rg E r) = 2 ^ #E := by
  simp [rg, eval_monomial]

theorem coeff_rg_eq_nTab {E : Finset α} {r : Finset α → ℕ} (hr : IsRank r) {k s : ℕ}
    (hs : s ≤ r E) (hk : s ≤ k) :
    (rg E r).coeff (mon (r E - s) (k - s)) = (nTab E r k s : ℤ) := by
  rw [coeff_rg, nTab, powersetCard_eq_filter, filter_filter]
  congr 2
  refine filter_congr fun A hA ↦ ?_
  have h1 := hr.mono (mem_powerset.1 hA)
  have h2 := hr.le_card A
  omega

theorem nTab_eq_zero {E : Finset α} {r : Finset α → ℕ} (hr : IsRank r) {k s : ℕ}
    (h : r E < s ∨ k < s) : nTab E r k s = 0 := by
  rw [nTab, card_eq_zero, filter_eq_empty_iff]
  intro A hA
  rw [mem_powersetCard] at hA
  have h1 := hr.mono hA.1
  have h2 := hr.le_card A
  omega

theorem coeff_rg_top_pos {E : Finset α} {r : Finset α → ℕ} (hr : IsRank r) :
    0 < (rg E r).coeff (mon (r E) 0) := by
  rw [coeff_rg]
  have : ∅ ∈ (E.powerset.filter fun A ↦ r E - r A = r E ∧ #A - r A = 0) := by
    simp [hr.empty]
  exact_mod_cast card_pos.2 ⟨_, this⟩

omit [DecidableEq α] in
theorem coeff_rg_eq_zero_of_lt {E : Finset α} {r : Finset α → ℕ} {i : ℕ}
    (hi : r E < i) (j : ℕ) : (rg E r).coeff (mon i j) = 0 := by
  rw [coeff_rg]
  norm_cast
  rw [card_eq_zero, filter_eq_empty_iff]
  intro A _
  omega

/-- Equal Tutte polynomials give equal rank-size tables. -/
theorem sameTable_of_tp {β : Type*} [DecidableEq β] {E : Finset α} {r : Finset α → ℕ}
    {E' : Finset β} {r' : Finset β → ℕ} (hr : IsRank r) (hr' : IsRank r')
    (h : tp E r = tp E' r') : SameTable E r E' r' := by
  have hrg : rg E r = rg E' r' := by rw [← shift_tp, ← shift_tp, h]
  have hcard : #E = #E' := by
    have := congrArg (eval fun _ ↦ (1 : ℤ)) hrg
    rw [eval_one_rg, eval_one_rg] at this
    exact Nat.pow_right_injective le_rfl (by exact_mod_cast this)
  have hrank : r E = r' E' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := coeff_rg_top_pos (E := E') hr'
      rw [← hrg, coeff_rg_eq_zero_of_lt hlt] at h1
      exact lt_irrefl _ h1
    · have h1 := coeff_rg_top_pos (E := E) hr
      rw [hrg, coeff_rg_eq_zero_of_lt hlt] at h1
      exact lt_irrefl _ h1
  refine ⟨hcard, hrank, fun k s ↦ ?_⟩
  by_cases hs : s ≤ r E ∧ s ≤ k
  · have h1 := coeff_rg_eq_nTab hr hs.1 hs.2
    have h2 := coeff_rg_eq_nTab hr' (hrank ▸ hs.1) hs.2
    rw [hrg, hrank, h2] at h1
    exact_mod_cast h1.symm
  · rw [nTab_eq_zero hr (by omega), nTab_eq_zero hr' (by omega)]

/-! ### Counting even sets by size -/

namespace Binary

variable {E : Finset α} {r : Finset α → ℕ} {ev : Finset α → Prop} [DecidablePred ev]

theorem card_supersets {E D : Finset α} (hD : D ⊆ E) {j : ℕ} (hj : #D ≤ j) :
    #((E.powersetCard j).filter (D ⊆ ·)) = (#E - #D).choose (j - #D) := by
  rw [← card_sdiff_of_subset hD, ← card_powersetCard]
  refine card_nbij' (· \ D) (· ∪ D) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_coe, mem_filter, mem_powersetCard] at hA
    simp only [mem_coe, mem_powersetCard]
    refine ⟨sdiff_subset_sdiff hA.1.1 subset_rfl, ?_⟩
    rw [card_sdiff_of_subset hA.2, hA.1.2]
  · intro B hB
    simp only [mem_coe, mem_powersetCard] at hB
    simp only [mem_coe, mem_filter, mem_powersetCard]
    have hdisj : Disjoint B D := disjoint_of_subset_left hB.1 sdiff_disjoint
    refine ⟨⟨union_subset (hB.1.trans sdiff_subset) hD, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hdisj, hB.2]
    omega
  · intro A hA
    simp only [mem_coe, mem_filter, mem_powersetCard] at hA
    exact sdiff_union_of_subset hA.2
  · intro B hB
    simp only [mem_coe, mem_powersetCard] at hB
    exact union_sdiff_cancel_right (disjoint_of_subset_left hB.1 sdiff_disjoint)

theorem sum_card_evens_eq_tab (hb : Binary E r ev) (j : ℕ) :
    ∑ A ∈ E.powersetCard j, #(evens ev A) =
      ∑ s ∈ range (j + 1), nTab E r j s * 2 ^ (j - s) := by
  have hmaps : ∀ A ∈ E.powersetCard j, r A ∈ range (j + 1) := by
    intro A hA
    rw [mem_powersetCard] at hA
    rw [mem_range]
    have := hb.rank.le_card A
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [nTab, card_eq_sum_ones, sum_mul, one_mul]
  refine sum_congr rfl fun A hA ↦ ?_
  rw [mem_filter, mem_powersetCard] at hA
  rw [hb.count A hA.1.1, hA.1.2, hA.2]

omit [DecidableEq α] in
theorem sum_card_evens_eq_ev (j : ℕ) :
    ∑ A ∈ E.powersetCard j, #(evens ev A) =
      ∑ k ∈ range (j + 1), evCount E ev k * (#E - k).choose (j - k) := by
  classical
  have h1 : ∑ A ∈ E.powersetCard j, #(evens ev A) =
      ∑ D ∈ evens ev E, #((E.powersetCard j).filter (D ⊆ ·)) := by
    simp_rw [card_eq_sum_ones]
    refine sum_comm' fun A D ↦ ?_
    simp only [mem_evens, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hA, hj⟩, hD, hev⟩
      exact ⟨⟨⟨hA, hj⟩, hD⟩, hD.trans hA, hev⟩
    · rintro ⟨⟨⟨hA, hj⟩, hD⟩, -, hev⟩
      exact ⟨⟨hA, hj⟩, hD, hev⟩
  rw [h1]
  have h2 : ∀ D ∈ evens ev E, #((E.powersetCard j).filter (D ⊆ ·)) =
      if #D ≤ j then (#E - #D).choose (j - #D) else 0 := by
    intro D hD
    rw [mem_evens] at hD
    split_ifs with hj
    · exact card_supersets hD.1 hj
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro A hA hDA
      rw [mem_powersetCard] at hA
      have := card_le_card hDA
      omega
  rw [sum_congr rfl h2, ← sum_filter]
  have hmaps : ∀ D ∈ (evens ev E).filter (#· ≤ j), #D ∈ range (j + 1) := by
    intro D hD
    rw [mem_filter] at hD
    rw [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [mem_range] at hk
  have : ((evens ev E).filter (#· ≤ j)).filter (fun D ↦ #D = k) =
      (E.powersetCard k).filter ev := by
    ext D
    simp only [mem_filter, mem_evens, mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, -⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨⟨h1, h2⟩, by omega⟩, h3⟩
  rw [evCount, ← this, sum_congr rfl (g := fun _ ↦ (#E - k).choose (j - k)), sum_const,
    smul_eq_mul]
  intro D hD
  rw [mem_filter] at hD
  rw [hD.2]

/-- The table `N(k, s)` determines the number of even sets of each size. -/
theorem evCount_eq {β : Type*} [DecidableEq β] {E' : Finset β} {r' : Finset β → ℕ}
    {ev' : Finset β → Prop} [DecidablePred ev'] (hb : Binary E r ev) (hb' : Binary E' r' ev')
    (ht : SameTable E r E' r') (k : ℕ) : evCount E ev k = evCount E' ev' k := by
  induction k using Nat.strong_induction_on with
  | _ j ih =>
    have h1 := (sum_card_evens_eq_ev (E := E) (ev := ev) j).symm.trans
      (hb.sum_card_evens_eq_tab j)
    have h2 := (sum_card_evens_eq_ev (E := E') (ev := ev') j).symm.trans
      (hb'.sum_card_evens_eq_tab j)
    simp_rw [← ht.tab, ← ht.card] at h2
    rw [← h2, sum_range_succ, sum_range_succ, Nat.sub_self, Nat.choose_zero_right, mul_one,
      mul_one] at h1
    have h3 : ∑ k ∈ range j, evCount E ev k * (#E - k).choose (j - k) =
        ∑ k ∈ range j, evCount E' ev' k * (#E - k).choose (j - k) :=
      sum_congr rfl fun k hk ↦ by rw [ih k (mem_range.1 hk)]
    omega

end Binary

end LittleGrasshopper.Tutte
