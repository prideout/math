/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Tutte.Matroid
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Irreducibility of the Tutte polynomial of a connected matroid

Merino, de Mier and Noy proved that the Tutte polynomial of a connected matroid with at
least two elements is irreducible. We follow their argument.

After the shift `x = 1 + u`, `y = 1 + v` the Tutte polynomial becomes the rank generating
polynomial `R = ∑ u^(r(E) - r(A)) v^(|A| - r(A))` (`rg`). Its leading coefficients in `u` and
in `v` are `1`, so the leading coefficients of any factor `P` are constants. On the curve
`v = 1/u`, `R` equals `u^r(E) (1 + 1/u)^m`, which vanishes only at `u = -1`. The polynomial
`t^(deg_v P) P(t, 1/t)` therefore has all its roots at `-1` and degree `deg_u P + deg_v P`,
so a nonconstant factor vanishes at `u = v = -1`, that is, at `x = y = 0`. Two such factors
would kill the linear coefficient of the Tutte polynomial, which is Crapo's positive beta
invariant (`IsRank.beta_pos`).
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

open MvPolynomial Finset

/-- The exponent of the monomial `x ^ i * y ^ j`. -/
noncomputable def mon (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem mon_zero (i j : ℕ) : mon i j 0 = i := by simp [mon]

@[simp] theorem mon_one (i j : ℕ) : mon i j 1 = j := by simp [mon]

theorem eq_mon (s : Fin 2 →₀ ℕ) : s = mon (s 0) (s 1) := by
  ext k; fin_cases k <;> simp

theorem mon_inj {i j i' j' : ℕ} : mon i j = mon i' j' ↔ i = i' ∧ j = j' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem cons_single_eq_mon (i j : ℕ) : Finsupp.cons i (Finsupp.single 0 j) = mon i j := by
  ext k
  fin_cases k
  · simp [Finsupp.cons_zero]
  · exact (Finsupp.cons_succ (0 : Fin 1) i (Finsupp.single 0 j)).trans (by simp)

theorem X_pow_mul_X_pow (i j : ℕ) :
    (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℤ) = monomial (mon i j) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]; rfl

/-- The substitution `x ↦ 1 + x`, `y ↦ 1 + y`. -/
noncomputable def shift : MvPolynomial (Fin 2) ℤ ≃ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ X i + 1) (aeval fun i ↦ X i - 1)
    (algHom_ext fun i ↦ by simp) (algHom_ext fun i ↦ by simp)

theorem aeval_neg_one_comp_shift :
    (aeval ![(-1 : ℂ), -1]).comp (shift : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] _) = aeval 0 := by
  refine algHom_ext fun i ↦ ?_
  fin_cases i <;> simp [shift]

variable {α : Type*} [DecidableEq α]

/-- The rank generating polynomial `∑ x^(r(E) - r(A)) y^(|A| - r(A))`. -/
noncomputable def rg (E : Finset α) (r : Finset α → ℕ) : MvPolynomial (Fin 2) ℤ :=
  ∑ A ∈ E.powerset, monomial (mon (r E - r A) (A.card - r A)) 1

omit [DecidableEq α] in
theorem shift_tp (E : Finset α) (r : Finset α → ℕ) : shift (tp E r) = rg E r := by
  simp only [tp, rg, map_sum, map_mul, map_pow]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← X_pow_mul_X_pow]
  simp [shift]

omit [DecidableEq α] in
theorem coeff_rg (E : Finset α) (r : Finset α → ℕ) (i j : ℕ) :
    (rg E r).coeff (mon i j) =
      ((E.powerset.filter fun A ↦ r E - r A = i ∧ A.card - r A = j).card : ℤ) := by
  simp [rg, coeff_monomial, mon_inj, sum_boole]

theorem aeval_rg (E : Finset α) (r : Finset α → ℕ) (hr : IsRank r) {z : ℂ} (hz : z ≠ 0) :
    aeval ![z, z⁻¹] (rg E r) = z ^ r E * (z⁻¹ + 1) ^ E.card := by
  rw [← sum_pow_mul_eq_add_pow, mul_sum]
  simp only [rg, map_sum, ← X_pow_mul_X_pow, map_mul, map_pow, aeval_X, one_pow, mul_one]
  refine sum_congr rfl fun A hA ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := hr.mono (mem_powerset.1 hA)
  have h2 := hr.le_card A
  have e1 : z ^ r E = z ^ (r E - r A) * z ^ r A := by rw [← pow_add, Nat.sub_add_cancel h1]
  have e2 : z⁻¹ ^ A.card = z⁻¹ ^ (A.card - r A) * z⁻¹ ^ r A := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  have e3 : z ^ r A * z⁻¹ ^ r A = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz, one_pow]
  rw [e1, e2]
  linear_combination (-(z ^ (r E - r A) * z⁻¹ ^ (A.card - r A))) * e3

namespace IsRank

variable {r : Finset α → ℕ}

theorem rank_union_le (hr : IsRank r) (A B : Finset α) : r (A ∪ B) ≤ r A + B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert e B he ih =>
    rw [union_insert, card_insert_of_notMem he]
    have := hr.insert_le (A ∪ B) e
    omega

/-- Nullity is monotone. -/
theorem nullity_mono (hr : IsRank r) {A B : Finset α} (h : A ⊆ B) :
    A.card - r A ≤ B.card - r B := by
  have h1 := hr.rank_union_le A (B \ A)
  rw [union_sdiff_of_subset h, card_sdiff_of_subset h] at h1
  have := hr.le_card A
  have := card_le_card h
  omega

/-- In a connected matroid with at least two elements, the only set of rank `0` is `∅`. -/
theorem eq_empty_of_rank_zero (hr : IsRank r) {E : Finset α} (hc : Conn E r)
    (h2 : 2 ≤ E.card) {A : Finset α} (hA : A ⊆ E) (h0 : r A = 0) : A = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := ne_empty_iff_nonempty.1 hne
  have := conn_singleton_eq_one hr hc (hA he) h2
  have := hr.mono (singleton_subset_iff.2 he)
  omega

/-- In a connected matroid with at least two elements, only `E` has the nullity of `E`. -/
theorem eq_of_nullity (hr : IsRank r) {E : Finset α} (hc : Conn E r)
    (h2 : 2 ≤ E.card) {A : Finset α} (hA : A ⊆ E)
    (hn : A.card - r A = E.card - r E) : A = E := by
  by_contra hne
  obtain ⟨e, he⟩ : (E \ A).Nonempty := by
    rw [sdiff_nonempty]; exact fun h ↦ hne (subset_antisymm hA h)
  have heE := (mem_sdiff.1 he).1
  have heA := (mem_sdiff.1 he).2
  have hE : E = insert e (E.erase e) := (insert_erase heE).symm
  have hEn : (E.erase e).Nonempty := card_pos.1 (by rw [card_erase_of_mem heE]; omega)
  have hc' := hc
  rw [hE] at hc'
  have hcl := conn_not_coloop hr hc' (notMem_erase e E) hEn
  rw [← hE] at hcl
  have hsub : A ⊆ E.erase e := fun x hx ↦ mem_erase.2 ⟨fun h ↦ heA (h ▸ hx), hA hx⟩
  have h1 := hr.nullity_mono hsub
  rw [card_erase_of_mem heE, ← hcl] at h1
  have := hr.le_card (E.erase e)
  rw [card_erase_of_mem heE] at this
  omega

theorem coeff_rg_top (hr : IsRank r) {E : Finset α} (hc : Conn E r) (h2 : 2 ≤ E.card)
    (j : ℕ) : (rg E r).coeff (mon (r E) j) = if j = 0 then 1 else 0 := by
  have h1 := one_le_of_conn hr hc h2
  rw [coeff_rg]
  have : (E.powerset.filter fun A ↦ r E - r A = r E ∧ A.card - r A = j) =
      if j = 0 then {∅} else ∅ := by
    ext A
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hA, h3, h4⟩
      have h0 : r A = 0 := by have := hr.mono hA; omega
      have := hr.eq_empty_of_rank_zero hc h2 hA h0
      subst this
      simp only [card_empty, hr.empty] at h4
      subst h4
      simp
    · intro hA
      split_ifs at hA with hj
      · rw [mem_singleton] at hA
        subst hA hj
        simp [hr.empty]
      · simp at hA
  rw [this]
  split_ifs <;> simp

theorem coeff_rg_right (hr : IsRank r) {E : Finset α} (hc : Conn E r) (h2 : 2 ≤ E.card)
    (i : ℕ) : (rg E r).coeff (mon i (E.card - r E)) = if i = 0 then 1 else 0 := by
  rw [coeff_rg]
  have : (E.powerset.filter fun A ↦ r E - r A = i ∧ A.card - r A = E.card - r E) =
      if i = 0 then {E} else ∅ := by
    ext A
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hA, h3, h4⟩
      have := hr.eq_of_nullity hc h2 hA h4
      subst this
      simp only [Nat.sub_self] at h3
      subst h3
      simp
    · intro hA
      split_ifs at hA with hi
      · rw [mem_singleton] at hA
        subst hA hi
        simp
      · simp at hA
  rw [this]
  split_ifs <;> simp

omit [DecidableEq α] in
theorem coeff_rg_le_left (E : Finset α) {i j : ℕ}
    (h : (rg E r).coeff (mon i j) ≠ 0) : i ≤ r E := by
  rw [coeff_rg] at h
  obtain ⟨A, hA⟩ : (E.powerset.filter fun A ↦ r E - r A = i ∧ A.card - r A = j).Nonempty := by
    rw [← ne_empty_iff_nonempty]; intro h'; rw [h'] at h; simp at h
  rw [mem_filter] at hA
  omega

theorem coeff_rg_le_right (hr : IsRank r) (E : Finset α) {i j : ℕ}
    (h : (rg E r).coeff (mon i j) ≠ 0) : j ≤ E.card - r E := by
  rw [coeff_rg] at h
  obtain ⟨A, hA⟩ : (E.powerset.filter fun A ↦ r E - r A = i ∧ A.card - r A = j).Nonempty := by
    rw [← ne_empty_iff_nonempty]; intro h'; rw [h'] at h; simp at h
  rw [mem_filter, mem_powerset] at hA
  have := hr.nullity_mono hA.1
  omega

end IsRank

/-! ### Leading coefficients of factors -/

/-- If `R = P * Q` has `x`-degree `d` and `x`-leading coefficient `1`, then the `x`-leading
coefficient of `P` is a nonzero constant. -/
theorem lead_const {R P Q : MvPolynomial (Fin 2) ℤ} (h : R = P * Q) (d : ℕ)
    (hR : ∀ i j, R.coeff (mon i j) ≠ 0 → i ≤ d)
    (hRd : ∀ j, R.coeff (mon d j) = if j = 0 then 1 else 0) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ j, P.coeff (mon (P.degreeOf 0) j) = if j = 0 then c else 0 := by
  set f := finSuccEquiv ℤ 1
  have hcoeff : ∀ (S : MvPolynomial (Fin 2) ℤ) i j, ((f S).coeff i).coeff (Finsupp.single 0 j) =
      S.coeff (mon i j) := by
    intro S i j
    rw [finSuccEquiv_coeff_coeff, cons_single_eq_mon]
  have hfin : ∀ m : Fin 1 →₀ ℕ, m = Finsupp.single 0 (m 0) := by
    intro m; exact Finsupp.ext fun k ↦ by fin_cases k; simp
  have hRd' : (f R).coeff d = 1 := by
    ext m
    rw [hfin m, hcoeff, hRd, coeff_one]
    by_cases hm : m 0 = 0
    · simp [hm]
    · rw [ite_eq_right hm, ite_eq_right]
      rw [eq_comm, Finsupp.single_eq_zero]
      exact hm
  have hdeg : (f R).natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      ext m
      rw [hfin m, hcoeff]
      by_contra hne
      have := hR _ _ (by simpa using hne)
      exact absurd hi (not_lt.2 (by exact_mod_cast this))
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hRd']; exact one_ne_zero)
  have hlead : (f R).leadingCoeff = 1 := by rw [Polynomial.leadingCoeff, hdeg, hRd']
  rw [h, map_mul, Polynomial.leadingCoeff_mul] at hlead
  obtain ⟨c, hc, hcP⟩ :=
    isUnit_iff_eq_C_of_isReduced.1 (IsUnit.of_mul_eq_one _ hlead)
  refine ⟨c, hc.ne_zero, fun j ↦ ?_⟩
  have hcP' : (f P).coeff (P.degreeOf 0) = C c := by
    rw [← natDegree_finSuccEquiv]; exact hcP
  rw [← hcoeff, hcP', coeff_C]
  by_cases hj : j = 0 <;> simp [hj, eq_comm]

/-- Swapping the two variables. -/
noncomputable def swapVars : MvPolynomial (Fin 2) ℤ ≃ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
  renameEquiv ℤ (Equiv.swap 0 1)

theorem coeff_swapVars (P : MvPolynomial (Fin 2) ℤ) (i j : ℕ) :
    (swapVars P).coeff (mon i j) = P.coeff (mon j i) := by
  have h := coeff_rename_mapDomain (Equiv.swap (0 : Fin 2) 1) (Equiv.injective _) P (mon j i)
  have hm : Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) (mon j i) = mon i j := by
    simp [mon, Finsupp.mapDomain_add, Finsupp.mapDomain_single, add_comm]
  rw [hm] at h
  exact h

theorem degreeOf_swapVars (P : MvPolynomial (Fin 2) ℤ) :
    (swapVars P).degreeOf 0 = P.degreeOf 1 := by
  have := degreeOf_rename_of_injective (p := P) (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 1
  simpa [swapVars] using this

/-! ### Roots on the curve `y = 1/x` -/

/-- A factor whose leading coefficients in `x` and `y` are constants, and whose zeros on the
curve `y = 1/x` lie only at `x = -1`, vanishes at `(-1, -1)` unless it is constant. -/
theorem aeval_neg_one {P : MvPolynomial (Fin 2) ℤ} {c c' : ℤ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hx : ∀ j, P.coeff (mon (P.degreeOf 0) j) = if j = 0 then c else 0)
    (hy : ∀ i, P.coeff (mon i (P.degreeOf 1)) = if i = 0 then c' else 0)
    (hroots : ∀ z : ℂ, z ≠ 0 → aeval ![z, z⁻¹] P = 0 → z = -1)
    (hab : 1 ≤ P.degreeOf 0 + P.degreeOf 1) : aeval ![(-1 : ℂ), -1] P = 0 := by
  set a := P.degreeOf 0
  set b := P.degreeOf 1
  have hs0 : ∀ s ∈ P.support, s 0 ≤ a := fun s hs ↦ monomial_le_degreeOf 0 hs
  have hs1 : ∀ s ∈ P.support, s 1 ≤ b := fun s hs ↦ monomial_le_degreeOf 1 hs
  set F : Polynomial ℂ :=
    ∑ s ∈ P.support, Polynomial.monomial (s 0 + b - s 1) (P.coeff s : ℂ) with hFdef
  have hF : ∀ z : ℂ, z ≠ 0 → F.eval z = z ^ b * aeval ![z, z⁻¹] P := by
    intro z hz
    rw [hFdef, Polynomial.eval_finsetSum, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq',
      mul_sum]
    refine sum_congr rfl fun s hs ↦ ?_
    have h1 := hs1 s hs
    simp only [Polynomial.eval_monomial, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, algebraMap_int_eq, eq_intCast]
    rw [show s 0 + b - s 1 = s 0 + (b - s 1) by omega, pow_add,
      show b = (b - s 1) + s 1 by omega, pow_add, inv_pow]
    rw [show b - s 1 + s 1 - s 1 = b - s 1 by omega]
    field_simp
  have hmem : ∀ i j, P.coeff (mon i j) ≠ 0 → mon i j ∈ P.support := fun i j h ↦
    mem_support_iff.2 h
  have hFtop : F.coeff (a + b) = c := by
    rw [hFdef, Polynomial.finsetSum_coeff, sum_eq_single (mon a 0)]
    · rw [Polynomial.coeff_monomial, hx 0]; simp
    · intro s hs hne
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right]
      intro heq
      apply hne
      have h0 := hs0 s hs
      have h1 := hs1 s hs
      rw [eq_mon s, mon_inj]
      omega
    · intro hnot
      exact absurd (hmem a 0 (by rw [hx 0]; simpa using hc)) hnot
  have hFzero : F.coeff 0 = c' := by
    rw [hFdef, Polynomial.finsetSum_coeff, sum_eq_single (mon 0 b)]
    · rw [Polynomial.coeff_monomial, hy 0]; simp
    · intro s hs hne
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right]
      intro heq
      apply hne
      have h1 := hs1 s hs
      rw [eq_mon s, mon_inj]
      omega
    · intro hnot
      exact absurd (hmem 0 b (by rw [hy 0]; simpa using hc')) hnot
  have hdeg : 0 < F.degree := by
    have h := Polynomial.le_degree_of_ne_zero (p := F) (n := a + b)
      (by rw [hFtop]; exact_mod_cast hc)
    exact lt_of_lt_of_le (by exact_mod_cast hab) h
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero, hFzero] at hz
    exact hc' (by exact_mod_cast hz)
  rw [Polynomial.IsRoot, hF z hz0] at hz
  have hzP : aeval ![z, z⁻¹] P = 0 :=
    (mul_eq_zero.1 hz).resolve_left (pow_ne_zero _ hz0)
  have := hroots z hz0 hzP
  subst this
  simpa using hzP

/-! ### Irreducibility -/

namespace IsRank

variable {r : Finset α → ℕ}

theorem not_isUnit_tp (hr : IsRank r) {E : Finset α} (hc : Conn E r) (h2 : 2 ≤ E.card) :
    ¬ IsUnit (tp E r) := by
  intro hu
  have hu' : IsUnit (shift (tp E r)) := hu.map shift
  rw [shift_tp] at hu'
  obtain ⟨k, -, hk⟩ := isUnit_iff_eq_C_of_isReduced.1 hu'
  have h1 := hr.coeff_rg_top hc h2 0
  rw [hk, coeff_C, ite_eq_right] at h1
  · simp at h1
  · intro h0
    have := one_le_of_conn hr hc h2
    have := congrArg (· 0) h0
    simp at this
    omega

/-- **Merino–de Mier–Noy.** The Tutte polynomial of a connected matroid with at least two
elements is irreducible. -/
theorem irreducible_tp (hr : IsRank r) {E : Finset α} (hc : Conn E r) (h2 : 2 ≤ E.card) :
    Irreducible (tp E r) := by
  refine irreducible_iff.2 ⟨hr.not_isUnit_tp hc h2, fun PT QT hPQ ↦ ?_⟩
  by_contra hnu
  rw [not_or] at hnu
  set P := shift PT
  set Q := shift QT
  have hR : rg E r = P * Q := by rw [← shift_tp, hPQ, map_mul]
  have hR' : swapVars (rg E r) = swapVars P * swapVars Q := by rw [hR, map_mul]
  -- the curve `y = 1/x`
  have hroots : ∀ S T : MvPolynomial (Fin 2) ℤ, rg E r = S * T →
      ∀ z : ℂ, z ≠ 0 → aeval ![z, z⁻¹] S = 0 → z = -1 := by
    intro S T hST z hz hS
    have := aeval_rg E r hr hz
    rw [hST, map_mul, hS, zero_mul] at this
    have h3 := (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hz)
    have h4 := pow_eq_zero_iff (n := E.card) (by omega) |>.1 h3
    have : z⁻¹ = -1 := by linear_combination h4
    simpa using congrArg (·⁻¹) this
  -- a nonunit factor vanishes at `(-1, -1)`
  have hvanish : ∀ (S T : MvPolynomial (Fin 2) ℤ), rg E r = S * T →
      swapVars (rg E r) = swapVars S * swapVars T → ¬ IsUnit S →
      aeval ![(-1 : ℂ), -1] S = 0 := by
    intro S T hST hST' hS
    obtain ⟨c, hc0, hcx⟩ := lead_const hST (r E) (fun i j h ↦ IsRank.coeff_rg_le_left E h)
      (hr.coeff_rg_top hc h2)
    obtain ⟨c', hc0', hcy⟩ := lead_const hST' (E.card - r E)
      (fun i j h ↦ by
        rw [coeff_swapVars] at h; exact hr.coeff_rg_le_right E h)
      (fun j ↦ by rw [coeff_swapVars]; exact hr.coeff_rg_right hc h2 j)
    rw [degreeOf_swapVars] at hcy
    simp only [coeff_swapVars] at hcy
    refine aeval_neg_one hc0 hc0' hcx hcy (hroots S T hST) ?_
    by_contra hab
    apply hS
    have h0 : S.degreeOf 0 = 0 := by omega
    have h1 : S.degreeOf 1 = 0 := by omega
    have htd : S.totalDegree = 0 := by
      rw [totalDegree_eq_zero_iff]
      intro m hm i
      fin_cases i
      · have := monomial_le_degreeOf 0 hm; simp only [Fin.zero_eta]; omega
      · have := monomial_le_degreeOf 1 hm; simp only [Fin.mk_one]; omega
    rw [totalDegree_eq_zero_iff_eq_C] at htd
    have hk := hr.coeff_rg_top hc h2 0
    rw [hST, htd, coeff_C_mul] at hk
    simp only [↓reduceIte] at hk
    rw [htd]
    exact (IsUnit.of_mul_eq_one _ hk).map C
  have hP := hvanish P Q hR hR' (fun h ↦ hnu.1 ((isUnit_map_iff shift PT).1 h))
  have hQ := hvanish Q P (by rw [hR, mul_comm]) (by rw [hR', mul_comm])
    (fun h ↦ hnu.2 ((isUnit_map_iff shift QT).1 h))
  -- back to the Tutte polynomial
  have hcc : ∀ S, aeval ![(-1 : ℂ), -1] (shift S) = 0 → constantCoeff S = 0 := by
    intro S hS
    have := congrArg (· S) aeval_neg_one_comp_shift
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at this
    rw [hS, aeval_zero, algebraMap_int_eq, eq_intCast] at this
    exact_mod_cast this.symm
  have hPc := hcc PT hP
  have hQc := hcc QT hQ
  have hb := beta_pos E.card E r rfl hr hc (one_le_of_conn hr hc h2)
  rw [beta, hPQ, coeff_mul, Finsupp.antidiagonal_single] at hb
  simp only [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero, map_cons, map_singleton,
    sum_cons, sum_singleton] at hb
  simp [Finsupp.single_zero, ← constantCoeff_eq, hPc, hQc] at hb

end IsRank

end LittleGrasshopper.Tutte
