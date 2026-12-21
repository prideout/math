/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Tutte.Sufficiency
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# From connected cycle matroids to all graphs

- `long_of_tp_eq`: of two connected cycle matroids with at least two elements and the same
  Tutte polynomial, if one has a circuit of size at least `6` then so does the other. With
  `n` vertices touched, a circuit has at most `n` elements, so `n ≥ 6`. If `c₆ > 0`, Lemma 1
  (`c6_eq`) transfers it. Otherwise Lemma 3 (`necessity`) applied to the second matroid
  gives `m ≥ 2n - 5` and `p ≥ n - 4`, Lemma 2 (`pSeries_eq`) transfers them, and the converse
  (`sufficiency`) gives a circuit of size `6` in the first, a contradiction.
- `hasLongCycle_iff_bad`: a graph has a cycle of length at least `6` exactly when its Tutte
  polynomial has an irreducible factor that is the Tutte polynomial of a connected cycle
  matroid with such a circuit. This replaces the block decomposition of the note: a
  disconnected matroid splits as a direct sum, its Tutte polynomial factors, its circuits lie
  in one part, and irreducible polynomials are prime in `ℤ[x, y]`.
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

open Finset SimpleGraph MvPolynomial

/-- The Tutte polynomial at `x = y = 2` counts the subsets. -/
theorem eval_tp_two {α : Type*} (E : Finset α) (r : Finset α → ℕ) :
    eval (fun _ ↦ (2 : ℤ)) (tp E r) = 2 ^ #E := by
  rw [tp, map_sum]
  simp only [map_mul, map_pow, map_sub, eval_X, map_one]
  norm_num

section Pairwise

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A circuit has at most one more element than its rank. -/
theorem card_circuit_le {E D : Finset (Sym2 V)} (hE : NoLoops E) (hD : D ⊆ E)
    (hc : IsCircuit IsEven D) : #D ≤ grank D + 1 := by
  have hcount := (binary_grank hE).count D hD
  have hsub : evens IsEven D ⊆ {∅, D} := by
    intro D' hD'
    rw [mem_evens] at hD'
    rw [mem_insert, mem_singleton]
    rcases D'.eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (hc.eq hD'.1 hD'.2 h)
  have h1 := (card_le_card hsub).trans (card_le_two (a := ∅) (b := D))
  rw [hcount] at h1
  by_contra h
  have : 2 ≤ #D - grank D := by omega
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) this
  omega

end Pairwise

/-- **The connected case.** Equal Tutte polynomials of connected cycle matroids with at least
two elements transfer a circuit of size at least `6`. -/
theorem long_of_tp_eq {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {E : Finset (Sym2 V)} {E' : Finset (Sym2 W)} (hE : NoLoops E) (hE' : NoLoops E')
    (hc : Conn E grank) (hc' : Conn E' grank) (h2 : 2 ≤ #E)
    (htp : tp E grank = tp E' grank) (hlong : hasLongCycle (gr E)) : hasLongCycle (gr E') := by
  have ht := sameTable_of_tp isRank_grank isRank_grank htp
  have hb := binary_grank hE
  have hb' := binary_grank hE'
  have hs := simple_isEven hE
  have hs' := simple_isEven hE'
  have h2' : 2 ≤ #E' := ht.card ▸ h2
  have hn := grank_conn hE hc (card_pos.1 (by omega))
  have hn' := grank_conn hE' hc' (card_pos.1 (by omega))
  have hrank := ht.rank
  obtain ⟨D, hD, hDc, hD6⟩ := (hasLongCycle_iff hE).1 hlong
  by_cases hc6 : 0 < c6 E IsEven
  · exact hasLongCycle_of_c6 hE' (hb.c6_eq hs hb' hs' ht ▸ hc6)
  · by_contra hno
    have hno' : ∀ D ⊆ E', IsCircuit IsEven D → #D ≤ 5 := by
      intro D hD hDc
      by_contra h
      exact hno ((hasLongCycle_iff hE').2 ⟨D, hD, hDc, by omega⟩)
    have hDle := card_circuit_le hE hD hDc
    have hDE := isRank_grank.mono hD
    obtain ⟨hm, hp⟩ := necessity hE' hc' (by omega) hno'
    have hpE := hb.pSeries_eq (hb.bridgeless hc h2) hb' (hb'.bridgeless hc' h2') ht (by omega)
    have hcard := ht.card
    obtain ⟨D6, hD6, hD6c, hD66⟩ := sufficiency hE (by omega) (by omega) (by omega) hD hDc hD6
    apply hc6
    refine card_pos.2 ⟨D6, ?_⟩
    rw [mem_filter, mem_powersetCard]
    exact ⟨⟨hD6, hD66⟩, hD6c⟩

/-- `g` is the Tutte polynomial of a connected cycle matroid, with at least two elements, that
has a circuit of size at least `6`. -/
def Bad (g : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (B : Finset (Sym2 W)), NoLoops B ∧
    Conn B grank ∧ 2 ≤ #B ∧ tp B grank = g ∧ hasLongCycle (gr B)

section Main

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A graph has a cycle of length at least `6` iff its Tutte polynomial has a bad irreducible
factor. -/
theorem hasLongCycle_iff_bad {E : Finset (Sym2 V)} (hE : NoLoops E) :
    hasLongCycle (gr E) ↔ ∃ g, Irreducible g ∧ g ∣ tp E grank ∧ Bad g := by
  classical
  induction h : #E using Nat.strong_induction_on generalizing E with
  | _ n ih =>
  subst h
  by_cases hcon : Conn E grank ∧ 2 ≤ #E
  · obtain ⟨hc, h2⟩ := hcon
    have hirr := isRank_grank.irreducible_tp hc h2
    constructor
    · intro hlong
      exact ⟨_, hirr, dvd_rfl, V, inferInstance, inferInstance, E, hE, hc, h2, rfl, hlong⟩
    · rintro ⟨g, hg, ⟨q, hq⟩, W, _, _, B, hB, hcB, h2B, rfl, hlong⟩
      have hqu : IsUnit q := (hirr.isUnit_or_isUnit hq).resolve_left hg.not_isUnit
      obtain ⟨c, hcu, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 hqu
      have hev := congrArg (eval (fun _ ↦ (2 : ℤ))) hq
      rw [map_mul, eval_C, eval_tp_two, eval_tp_two] at hev
      have hc1 : c = 1 := by
        rcases Int.isUnit_iff.1 hcu with rfl | rfl
        · rfl
        · have h1 : (0 : ℤ) < 2 ^ #E := by positivity
          have h2 : (0 : ℤ) < 2 ^ #B := by positivity
          nlinarith
      rw [hc1, C_1, mul_one] at hq
      exact long_of_tp_eq hB hE hcB hc h2B hq.symm hlong
  · rcases lt_or_ge #E 2 with h1 | h2
    · -- at most one edge: no long cycle, and `tp` is `1` or `x`
      constructor
      · intro hlong
        obtain ⟨D, hD, -, hD6⟩ := (hasLongCycle_iff hE).1 hlong
        have := card_le_card hD
        omega
      · rintro ⟨g, -, hdvd, W, _, _, B, -, -, h2B, rfl, -⟩
        have := map_dvd (eval (fun _ ↦ (2 : ℤ))) hdvd
        rw [eval_tp_two, eval_tp_two] at this
        have h4 : (4 : ℤ) ∣ 2 ^ #E := by
          refine dvd_trans ?_ this
          rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
          exact pow_dvd_pow 2 h2B
        interval_cases h : #E <;> norm_num at h4
    · -- a separation: the Tutte polynomial factors and circuits lie on one side
      have hnc : ¬Conn E grank := fun hc ↦ hcon ⟨hc, h2⟩
      simp only [Conn, not_forall, not_lt] at hnc
      obtain ⟨A, hA, hAne, hAE, hsep⟩ := hnc
      have hdisj : Disjoint A (E \ A) := disjoint_sdiff
      have hunion : A ∪ (E \ A) = E := union_sdiff_of_subset hA
      have hsep' : grank A + grank (E \ A) ≤ grank (A ∪ (E \ A)) := by rwa [hunion]
      have htp := isRank_grank.tp_union hdisj hsep'
      rw [hunion] at htp
      have hAlt : #A < #E := card_lt_card (lt_of_le_of_ne hA hAE)
      have hBlt : #(E \ A) < #E := card_lt_card (sdiff_ssubset hA hAne)
      have ihA := ih _ hAlt (hE.mono hA) rfl
      have ihB := ih _ hBlt (hE.mono sdiff_subset) rfl
      have hlongA : ∀ {X : Finset (Sym2 V)}, X ⊆ E → hasLongCycle (gr X) → hasLongCycle (gr E) :=
        fun hX hlong ↦ by
          obtain ⟨D, hD, hDc, hD6⟩ := (hasLongCycle_iff (hE.mono hX)).1 hlong
          exact (hasLongCycle_iff hE).2 ⟨D, hD.trans hX, hDc, hD6⟩
      constructor
      · intro hlong
        obtain ⟨D, hD, hDc, hD6⟩ := (hasLongCycle_iff hE).1 hlong
        have hsep'' : grank A + grank (E \ A) ≤ grank E := hsep
        rcases (binary_grank hE).circuit_subset_of_sep hA subset_rfl hsep'' hD hDc with h | h
        · obtain ⟨g, hg, hdvd, hbad⟩ :=
            ihA.1 ((hasLongCycle_iff (hE.mono hA)).2 ⟨D, h, hDc, hD6⟩)
          exact ⟨g, hg, htp ▸ dvd_mul_of_dvd_left hdvd _, hbad⟩
        · obtain ⟨g, hg, hdvd, hbad⟩ :=
            ihB.1 ((hasLongCycle_iff (hE.mono sdiff_subset)).2 ⟨D, h, hDc, hD6⟩)
          exact ⟨g, hg, htp ▸ dvd_mul_of_dvd_right hdvd _, hbad⟩
      · rintro ⟨g, hg, hdvd, hbad⟩
        rw [htp] at hdvd
        rcases hg.prime.dvd_or_dvd hdvd with h | h
        · exact hlongA hA (ihA.2 ⟨g, hg, h, hbad⟩)
        · exact hlongA sdiff_subset (ihB.2 ⟨g, hg, h, hbad⟩)

end Main

end LittleGrasshopper.Tutte
