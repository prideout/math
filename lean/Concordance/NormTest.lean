/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.Reduction
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Lemma 1: the norm test at `ker ρ`

If `P ∈ ℤ[ζ][t]` has nonzero reduction `ρ P` and is associated in `K[t^{±1}, (t - 1)^{-1}]` to a
norm `f · f^*`, then the multiplicity of `t = r` in `ρ P` is even (`norm_test`).

The proof works in the localization `S` of `O = ℤ[ζ]` at the prime `ker ρ`, a discrete valuation
ring: every nonzero element of `K` or its inverse lies in `S`, so `f` can be scaled to a polynomial
over `S` with nonzero reduction, and reduction intertwines `*` with `t ↦ t⁻¹` and the conjugation
of `L`, which sends `r` to `r⁻¹`.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

open Polynomial LaurentPolynomial

/-- The involution `*` of `K[t^{±1}]`: `ζ ↦ ζ⁻¹` on coefficients and `t ↦ t⁻¹`. -/
noncomputable def conjL (f : K[T;T⁻¹]) : K[T;T⁻¹] :=
  invert (AddMonoidAlgebra.mapRingHom ℤ σ f)

/-- `P` is associated in `K[t^{±1}, (t - 1)^{-1}]` to a norm: up to a unit `c t^j (t - 1)^{b - a}`
of that ring, `P = f · f^*` for a Laurent polynomial `f`. -/
def IsNormUpToUnits (P : K[X]) : Prop :=
  ∃ (c : K) (j : ℤ) (a b : ℕ) (f : K[T;T⁻¹]), c ≠ 0 ∧
    (T 1 - 1 : K[T;T⁻¹]) ^ a * toLaurent P =
      LaurentPolynomial.C c * T j * (T 1 - 1) ^ b * (f * conjL f)

section Field

variable {F : Type*} [Field F]

theorem rootMultiplicity_C_mul' {u : F} (hu : u ≠ 0) (p : F[X]) (x : F) :
    rootMultiplicity x (Polynomial.C u * p) = rootMultiplicity x p := by
  by_cases hp : p = 0
  · simp [hp]
  rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hu) hp), rootMultiplicity_C, zero_add]

theorem rootMultiplicity_units {p : F[X]} (hp : p ≠ 0) {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (a N : ℕ) : rootMultiplicity x ((X - 1) ^ a * p * X ^ N) = rootMultiplicity x p := by
  have h1 : ((X : F[X]) - 1) ^ a ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero 1)
  have h2 : (X : F[X]) ^ N ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h1 hp) h2),
    rootMultiplicity_mul (mul_ne_zero h1 hp),
    rootMultiplicity_eq_zero (p := (X - 1) ^ a) (by simp [sub_eq_zero, hx1]),
    rootMultiplicity_eq_zero (p := X ^ N) (by simp [hx0])]
  simp

theorem reflect_X_sub_C_pow {b : F} (hb : b ≠ 0) (m : ℕ) :
    reflect m ((X - Polynomial.C b) ^ m) =
      Polynomial.C ((-b) ^ m) * (X - Polynomial.C b⁻¹) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, reflect_mul _ _ (by rw [natDegree_pow, natDegree_X_sub_C, mul_one])
      (natDegree_X_sub_C_le _), ih, reflect_sub, reflect_C, ← pow_one X, reflect_monomial,
      revAt_le le_rfl]
    simp only [pow_one, tsub_self, pow_zero, map_pow, map_neg]
    have : (1 : F[X]) - Polynomial.C b * X = -Polynomial.C b * (X - Polynomial.C b⁻¹) := by
      rw [neg_mul, mul_sub, ← Polynomial.C_mul, mul_inv_cancel₀ hb, Polynomial.C_1]
      ring
    rw [this]
    ring

/-- Reflection moves roots from `a⁻¹` to `a`. -/
theorem rootMultiplicity_reflect {q : F[X]} (hq : q ≠ 0) {N : ℕ} (hN : q.natDegree ≤ N) {a : F}
    (ha : a ≠ 0) : rootMultiplicity a (reflect N q) = rootMultiplicity a⁻¹ q := by
  obtain ⟨q1, hq1, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq a⁻¹
  set m := rootMultiplicity a⁻¹ q
  have hq1ne : q1 ≠ 0 := by
    rintro rfl
    exact hdvd (dvd_zero _)
  have hdeg : q.natDegree = m + q1.natDegree := by
    rw [hq1, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hq1ne, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hNm : N = m + (N - m) := by omega
  rw [hq1, hNm, reflect_mul _ _ (by rw [natDegree_pow, natDegree_X_sub_C, mul_one])
    (show q1.natDegree ≤ N - m by omega), reflect_X_sub_C_pow (inv_ne_zero ha), inv_inv,
    mul_assoc, rootMultiplicity_C_mul' (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero ha)))]
  have hroot : ¬ IsRoot (reflect (N - m) q1) a := by
    let : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha)
    have := eval₂_reflect_eq_zero_iff (RingHom.id F) a⁻¹ (N - m) q1 (by omega)
    rw [invOf_eq_inv, inv_inv] at this
    rw [IsRoot, ← eval₂_id, this, eval₂_id, ← IsRoot, ← dvd_iff_isRoot]
    exact hdvd
  have hr0 : reflect (N - m) q1 ≠ 0 := by rwa [Ne, reflect_eq_zero_iff]
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hr0),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hroot, add_zero]

end Field

section Local

/-- The prime `𝔭 = ker ρ` of `O`. -/
noncomputable abbrev 𝔭 : Ideal O := RingHom.ker ρ

instance : 𝔭.IsPrime := RingHom.ker_isPrime ρ

/-- The localization of `O` at `𝔭`. -/
abbrev S : Type := Localization.AtPrime 𝔭

theorem 𝔭_ne_bot : 𝔭 ≠ ⊥ := by
  intro h
  have h1 : ((2803 : ℕ) : O) ∈ 𝔭 := by
    rw [RingHom.mem_ker, map_natCast]
    decide +kernel
  rw [h, Ideal.mem_bot] at h1
  exact (Nat.cast_ne_zero.mpr (by norm_num : (2803 : ℕ) ≠ 0)) h1

instance : IsDiscreteValuationRing S :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O 𝔭_ne_bot S

theorem not_mem_𝔭 {y : O} (hy : y ∈ 𝔭.primeCompl) : ρ y ≠ 0 := hy

/-- `S → K`. -/
noncomputable def ιS : S →+* K :=
  IsLocalization.lift (M := 𝔭.primeCompl) (g := algebraMap O K) fun y ↦
    isUnit_iff_ne_zero.mpr fun h ↦ not_mem_𝔭 y.property (by
      rw [(FaithfulSMul.algebraMap_injective O K).eq_iff.mp (h.trans (map_zero _).symm),
        map_zero])

/-- The residue map `S → L`, extending `ρ`. -/
noncomputable def π : S →+* L :=
  IsLocalization.lift (M := 𝔭.primeCompl) (g := ρ) fun y ↦
    isUnit_iff_ne_zero.mpr (not_mem_𝔭 y.property)

/-- The involution of `S`, extending `σ`. -/
noncomputable def σS : S →+* S :=
  IsLocalization.lift (M := 𝔭.primeCompl) (g := (algebraMap O S).comp σO) fun y ↦
    IsLocalization.map_units S (⟨σO y, by
      change ρ (σO y) ≠ 0
      rw [ρ_σO, star_ne_zero]
      exact not_mem_𝔭 y.property⟩ : 𝔭.primeCompl)

@[simp] theorem ιS_alg (a : O) : ιS (algebraMap O S a) = algebraMap O K a :=
  IsLocalization.lift_eq _ _

@[simp] theorem π_alg (a : O) : π (algebraMap O S a) = ρ a :=
  IsLocalization.lift_eq _ _

@[simp] theorem σS_alg (a : O) : σS (algebraMap O S a) = algebraMap O S (σO a) :=
  IsLocalization.lift_eq _ _

theorem ιS_comp : ιS.comp (algebraMap O S) = algebraMap O K := by
  ext a
  simp

theorem π_comp : π.comp (algebraMap O S) = ρ :=
  RingHom.ext fun a ↦ π_alg a

theorem ιS_injective : Function.Injective ιS := by
  rw [ιS, IsLocalization.lift_injective_iff]
  intro x y
  rw [(IsLocalization.injective S 𝔭.primeCompl_le_nonZeroDivisors).eq_iff,
    (FaithfulSMul.algebraMap_injective O K).eq_iff]

theorem ιS_σS (s : S) : ιS (σS s) = σ (ιS s) := by
  have : ιS.comp σS = σ.comp ιS := IsLocalization.ringHom_ext 𝔭.primeCompl (by
    ext a
    simp only [RingHom.comp_apply, σS_alg, ιS_alg]
    rfl)
  exact congrFun (congrArg DFunLike.coe this) s

theorem π_σS (s : S) : π (σS s) = star (π s) := by
  have : π.comp σS = (starRingEnd L).comp π := IsLocalization.ringHom_ext 𝔭.primeCompl
    (RingHom.ext fun a ↦ by simp [ρ_σO, starRingEnd_apply])
  exact congrFun (congrArg DFunLike.coe this) s

/-- Every nonzero element of `K` or its inverse comes from `S`. -/
theorem claimV (x : K) (hx : x ≠ 0) : ∃ s : S, ιS s = x ∨ ιS s = x⁻¹ := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) x
  have hb0 : algebraMap O K b ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O K)).mpr (nonZeroDivisors.ne_zero hb)
  have ha0 : algebraMap O K a ≠ 0 := fun h ↦ hx (by rw [h, zero_div])
  rcases ValuationRing.dvd_total (algebraMap O S a) (algebraMap O S b) with ⟨s, hs⟩ | ⟨s, hs⟩
  · refine ⟨s, Or.inr ?_⟩
    have := congrArg ιS hs
    rw [map_mul, ιS_alg, ιS_alg] at this
    rw [inv_div, this, mul_div_cancel_left₀ _ ha0]
  · refine ⟨s, Or.inl ?_⟩
    have := congrArg ιS hs
    rw [map_mul, ιS_alg, ιS_alg] at this
    rw [this, mul_div_cancel_left₀ _ hb0]

/-- Among finitely many nonzero elements of `K`, one divides all the others in `S`. -/
theorem exists_dom (c : ℕ → K) (s : Finset ℕ) (hs : s.Nonempty) (hc : ∀ i ∈ s, c i ≠ 0) :
    ∃ i ∈ s, ∀ j ∈ s, ∃ t : S, c j = ιS t * c i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    have hca := hc a (Finset.mem_insert_self a s)
    by_cases hs' : s.Nonempty
    · obtain ⟨i, hi, hdom⟩ := ih hs' fun k hk ↦ hc k (Finset.mem_insert_of_mem hk)
      have hci := hc i (Finset.mem_insert_of_mem hi)
      obtain ⟨t, ht | ht⟩ := claimV (c a / c i) (div_ne_zero hca hci)
      · refine ⟨i, Finset.mem_insert_of_mem hi, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨t, by rw [ht, div_mul_cancel₀ _ hci]⟩
        · exact hdom j hj
      · refine ⟨a, Finset.mem_insert_self a s, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨1, by rw [map_one, one_mul]⟩
        · obtain ⟨u, hu⟩ := hdom j hj
          refine ⟨u * t, ?_⟩
          rw [map_mul, ht, inv_div, hu, mul_assoc, div_mul_cancel₀ _ hca]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs'
      subst hs'
      refine ⟨a, Finset.mem_insert_self a ∅, fun j hj ↦ ⟨1, ?_⟩⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hj
      rw [hj, map_one, one_mul]

/-- Every nonzero polynomial over `K` is a scalar times a polynomial over `S` with nonzero
reduction. -/
theorem claimG (g : K[X]) (hg : g ≠ 0) :
    ∃ γ : K, γ ≠ 0 ∧ ∃ g0 : S[X], g = Polynomial.C γ * g0.map ιS ∧ g0.map π ≠ 0 := by
  obtain ⟨i, hi, hdom⟩ := exists_dom g.coeff g.support (nonempty_support_iff.mpr hg)
    fun i hi ↦ mem_support_iff.mp hi
  have hγ := mem_support_iff.mp hi
  have hl : Polynomial.C (g.coeff i)⁻¹ * g ∈ lifts ιS := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_C_mul]
    by_cases hn : n ∈ g.support
    · obtain ⟨t, ht⟩ := hdom n hn
      exact ⟨t, by rw [ht, mul_comm, mul_assoc, mul_inv_cancel₀ hγ, mul_one]⟩
    · rw [notMem_support_iff.mp hn, mul_zero]
      exact ⟨0, map_zero _⟩
  obtain ⟨g0, hg0⟩ := (mem_lifts _).mp hl
  refine ⟨g.coeff i, hγ, g0, ?_, ?_⟩
  · rw [hg0, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hγ, Polynomial.C_1, one_mul]
  · intro h0
    have h1 : ιS (g0.coeff i) = 1 := by
      rw [← coeff_map, hg0, coeff_C_mul, inv_mul_cancel₀ hγ]
    have h2 : g0.coeff i = 1 := ιS_injective (by rw [h1, map_one])
    have := congrArg (fun p : L[X] ↦ p.coeff i) h0
    simp only [coeff_map, h2, map_one, coeff_zero] at this
    exact one_ne_zero this

theorem mapRingHom_toLaurent (g : K[X]) :
    AddMonoidAlgebra.mapRingHom ℤ σ (toLaurent g) = toLaurent (g.map σ) := by
  have : (AddMonoidAlgebra.mapRingHom ℤ σ).comp (toLaurent (R := K)) =
      (toLaurent (R := K)).comp (mapRingHom σ) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, toLaurent_C, coe_mapRingHom, map_C,
        toLaurent_C, ← single_eq_C, ← single_eq_C, AddMonoidAlgebra.mapRingHom_single]
    · rw [RingHom.comp_apply, RingHom.comp_apply, toLaurent_X, coe_mapRingHom, map_X, toLaurent_X,
        T, AddMonoidAlgebra.mapRingHom_single, map_one]
  exact congrArg (fun φ : K[X] →+* K[T;T⁻¹] ↦ φ g) this

theorem mapRingHom_T (n : ℤ) : AddMonoidAlgebra.mapRingHom ℤ σ (T n : K[T;T⁻¹]) = T n := by
  rw [T, AddMonoidAlgebra.mapRingHom_single, map_one]

theorem invert_toLaurent (p : K[X]) :
    invert (toLaurent p) = toLaurent p.reverse * T (-(p.natDegree : ℤ)) := by
  rw [toLaurent_reverse, mul_T_assoc, add_neg_cancel, T_zero, mul_one]

theorem reverse_map_of_injective {A B : Type*} [Semiring A] [Semiring B] {f : A →+* B}
    (hf : Function.Injective f) (p : A[X]) : (p.map f).reverse = p.reverse.map f := by
  rw [reverse, reverse, natDegree_map_eq_of_injective hf, reflect_map]

theorem star_r : star r = r⁻¹ := (eq_inv_of_mul_eq_one_right r_mul_star)

/-- **Lemma 1.** If `P ∈ ℤ[ζ][t]` has nonzero reduction and is a norm up to units of
`K[t^{±1}, (t - 1)^{-1}]`, then `ρ P` vanishes to even order at `r`. -/
theorem norm_test (P : O[X]) (hP : P.map ρ ≠ 0)
    (hN : IsNormUpToUnits (P.map (algebraMap O K))) : Even (rootMultiplicity r (P.map ρ)) := by
  obtain ⟨c, j, a, b, f, hc, h⟩ := hN
  set PK := P.map (algebraMap O K) with hPK
  obtain ⟨n, g, hg⟩ := exists_T_pow f
  have hf : f = toLaurent g * T (-(n : ℤ)) := by
    rw [hg, mul_T_assoc, add_neg_cancel, T_zero, mul_one]
  set gσ := g.map σ with hgσdef
  have hconj : conjL f = toLaurent gσ.reverse * T (-(gσ.natDegree : ℤ)) * T n := by
    rw [conjL, hf, map_mul, mapRingHom_toLaurent, mapRingHom_T, map_mul, invert_T, neg_neg,
      invert_toLaurent]
  set e : ℤ := j - gσ.natDegree with he
  have key : toLaurent ((X - 1) ^ a * PK * X ^ (-e).toNat) =
      toLaurent (Polynomial.C c * (X - 1) ^ b * (g * gσ.reverse) * X ^ e.toNat) := by
    simp only [map_mul, map_pow, map_sub, toLaurent_X, map_one, toLaurent_C]
    rw [h, hconj, hf]
    have hT : (T j * T (-(n : ℤ)) * T (-(gσ.natDegree : ℤ)) * T n * T 1 ^ (-e).toNat :
        K[T;T⁻¹]) = T 1 ^ e.toNat := by
      rw [T_pow, T_pow, ← T_add, ← T_add, ← T_add, ← T_add]
      congr 1
      omega
    rw [← hT]
    ring
  have hpoly := (toLaurent_inj _ _).mp key
  have hPK0 : PK ≠ 0 := by
    intro h0
    apply hP
    have : P = 0 := (Polynomial.map_eq_zero_iff (FaithfulSMul.algebraMap_injective O K)).mp h0
    rw [this, Polynomial.map_zero]
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul, mul_zero, zero_mul] at hpoly
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1)) hPK0)
      (pow_ne_zero (-e).toNat X_ne_zero) hpoly
  obtain ⟨γ, hγ, g0, rfl, hq⟩ := claimG g hg0
  set h1 := g0.map σS with hh1
  have hσι : σ.comp ιS = ιS.comp σS := RingHom.ext fun s ↦ (ιS_σS s).symm
  have hrev : gσ.reverse = Polynomial.C (σ γ) * h1.reverse.map ιS := by
    rw [hgσdef, Polynomial.map_mul, map_C, map_map, hσι, ← map_map, reverse_mul_of_domain,
      reverse_C, reverse_map_of_injective ιS_injective]
  set LHS0 : S[X] := (X - 1) ^ a * P.map (algebraMap O S) * X ^ (-e).toNat
  set RHS0 : S[X] := (X - 1) ^ b * (g0 * h1.reverse) * X ^ e.toNat
  set κ := c * γ * σ γ
  have hid : LHS0.map ιS = Polynomial.C κ * RHS0.map ιS := by
    have hL : LHS0.map ιS = (X - 1) ^ a * PK * X ^ (-e).toNat := by
      simp only [LHS0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
        Polynomial.map_one, map_map, ιS_comp, PK]
    rw [hL, hpoly, hrev]
    simp only [RHS0, κ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one, Polynomial.C_mul]
    ring
  have hκ : κ ≠ 0 := mul_ne_zero (mul_ne_zero hc hγ) ((map_ne_zero σ).mpr hγ)
  -- reductions
  set q := g0.map π
  have hLπ : LHS0.map π = (X - 1) ^ a * P.map ρ * X ^ (-e).toNat := by
    simp only [LHS0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one, map_map, π_comp]
  have hh1π : h1.map π = q.map (starRingEnd L) := by
    rw [hh1, map_map, map_map]
    congr 1
    exact RingHom.ext fun s ↦ by simp [π_σS, starRingEnd_apply]
  have hRπ : RHS0.map π =
      (X - 1) ^ b * (q * reflect h1.natDegree (h1.map π)) * X ^ e.toNat := by
    simp only [RHS0, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X,
      Polynomial.map_one, q, reverse, reflect_map]
  have hstar : Function.Injective (starRingEnd L) := (starRingEnd L).injective
  have hrefl0 : reflect h1.natDegree (h1.map π) ≠ 0 := by
    rw [Ne, reflect_eq_zero_iff, hh1π]
    exact (Polynomial.map_ne_zero_iff hstar).mpr hq
  have hLπ0 : LHS0.map π ≠ 0 := by
    rw [hLπ]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1)) hP)
      (pow_ne_zero _ X_ne_zero)
  have hRπ0 : RHS0.map π ≠ 0 := by
    rw [hRπ]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero 1)) (mul_ne_zero hq hrefl0))
      (pow_ne_zero _ X_ne_zero)
  have hmult : rootMultiplicity r (LHS0.map π) = rootMultiplicity r (RHS0.map π) := by
    obtain ⟨μ, hμ | hμ⟩ := claimV κ hκ
    · have hE : LHS0 = Polynomial.C μ * RHS0 := by
        apply Polynomial.map_injective _ ιS_injective
        have : (Polynomial.C μ * RHS0).map ιS = Polynomial.C κ * RHS0.map ιS := by
          rw [Polynomial.map_mul, map_C, hμ]
        rw [hid, this]
      have hE' : LHS0.map π = Polynomial.C (π μ) * RHS0.map π := by
        rw [hE, Polynomial.map_mul, map_C]
      have hμ0 : π μ ≠ 0 := fun h0 ↦ hLπ0 (by rw [hE', h0, map_zero, zero_mul])
      rw [hE', rootMultiplicity_C_mul' hμ0]
    · have hE : RHS0 = Polynomial.C μ * LHS0 := by
        apply Polynomial.map_injective _ ιS_injective
        have : (Polynomial.C μ * LHS0).map ιS = Polynomial.C κ⁻¹ * LHS0.map ιS := by
          rw [Polynomial.map_mul, map_C, hμ]
        rw [this, hid, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hκ, Polynomial.C_1,
          one_mul]
      have hE' : RHS0.map π = Polynomial.C (π μ) * LHS0.map π := by
        rw [hE, Polynomial.map_mul, map_C]
      have hμ0 : π μ ≠ 0 := fun h0 ↦ hRπ0 (by rw [hE', h0, map_zero, zero_mul])
      rw [hE', rootMultiplicity_C_mul' hμ0]
  rw [hLπ, rootMultiplicity_units hP r_ne_zero r_ne_one, hRπ,
    rootMultiplicity_units (mul_ne_zero hq hrefl0) r_ne_zero r_ne_one,
    rootMultiplicity_mul (mul_ne_zero hq hrefl0),
    rootMultiplicity_reflect (by rw [hh1π]; exact (Polynomial.map_ne_zero_iff hstar).mpr hq)
      natDegree_map_le r_ne_zero,
    hh1π, ← star_r, ← starRingEnd_apply, ← eq_rootMultiplicity_map hstar] at hmult
  exact ⟨_, hmult⟩

end Local

end LittleGrasshopper.Concordance
