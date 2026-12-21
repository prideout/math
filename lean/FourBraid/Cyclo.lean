/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The ring `ℤ[q]` of fifth roots of unity

The ring `𝒪 = 𝓞 ℚ(ζ₅)`, a principal ideal domain with integral power basis `1, q, q², q³`,
and the ring homomorphisms out of it used in the proof of Theorem 2: the complex embeddings,
complex conjugation, and reduction modulo `ρ = 1 - q`.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

namespace Cyclo

open NumberField Polynomial

/-- The fifth cyclotomic field. -/
abbrev K : Type := CyclotomicField 5 ℚ

set_option backward.isDefEq.respectTransparency false in
instance : IsCyclotomicExtension {5} ℚ K := inferInstance

instance : NumberField K := IsCyclotomicExtension.numberField {5} ℚ K

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Its ring of integers `ℤ[q]`. -/
abbrev 𝒪 : Type := 𝓞 K

theorem hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 5 ℚ K) 5 :=
  IsCyclotomicExtension.zeta_spec 5 ℚ K

/-- A primitive fifth root of unity in `𝒪`. -/
noncomputable def q : 𝒪 := hζ.toInteger

theorem q_isPrimitiveRoot : IsPrimitiveRoot q 5 := hζ.toInteger_isPrimitiveRoot

instance : IsPrincipalIdealRing 𝒪 := IsCyclotomicExtension.Rat.five_pid K

/-- The relation `1 + q + q² + q³ + q⁴ = 0` of a primitive fifth root of unity. -/
theorem geom_eq_zero {B : Type*} [CommRing B] [IsDomain B] {y : B} (hy : IsPrimitiveRoot y 5) :
    y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0 := by
  have := hy.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using this

theorem hq : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 = 0 := geom_eq_zero q_isPrimitiveRoot

theorem q_pow_five : q ^ 5 = 1 := q_isPrimitiveRoot.pow_eq_one

/-- The integral power basis `1, q, q², q³` of `𝒪`. -/
noncomputable def pb : PowerBasis ℤ 𝒪 := hζ.integralPowerBasis

theorem pb_gen : pb.gen = q := hζ.integralPowerBasis_gen

theorem pb_dim : pb.dim = 4 := by
  rw [pb, hζ.integralPowerBasis_dim, Nat.totient_prime Nat.prime_five]

theorem minpoly_gen : minpoly ℤ pb.gen = cyclotomic 5 ℤ := by
  rw [pb_gen, q, hζ.minpoly_toInteger]

theorem aeval_cyclotomic {B : Type*} [Ring B] (y : B) :
    aeval y (cyclotomic 5 ℤ) = y ^ 4 + y ^ 3 + y ^ 2 + y + 1 := by
  rw [cyclotomic_prime ℤ 5]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, map_add, map_pow,
    aeval_X, pow_zero, pow_one, zero_add, map_one]
  abel

/-- The ring homomorphism out of `𝒪` sending `q` to a root `y` of the fifth cyclotomic
polynomial. -/
noncomputable def lift {B : Type*} [Ring B] (y : B) (hy : y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0) :
    𝒪 →+* B :=
  (pb.lift y (by rw [minpoly_gen, aeval_cyclotomic, hy])).toRingHom

@[simp] theorem lift_q {B : Type*} [Ring B] (y : B) (hy : y ^ 4 + y ^ 3 + y ^ 2 + y + 1 = 0) :
    lift y hy q = y := by
  rw [lift, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← pb_gen, PowerBasis.lift_gen]

theorem hom_ext {B : Type*} [Ring B] {f g : 𝒪 →+* B} (h : f q = g q) : f = g := by
  have : f.toIntAlgHom = g.toIntAlgHom := pb.algHom_ext (by rw [pb_gen]; exact h)
  ext x
  exact congrArg (fun φ : 𝒪 →ₐ[ℤ] B ↦ φ x) this

/-- Every element of `𝒪` is an integral combination of `1, q, q², q³`. -/
theorem exists_coord (x : 𝒪) :
    ∃ c : Fin 4 → ℤ, x = c 0 + c 1 * q + c 2 * q ^ 2 + c 3 * q ^ 3 := by
  obtain ⟨f, hf, rfl⟩ := pb.exists_eq_aeval x
  rw [pb_dim] at hf
  refine ⟨fun i ↦ f.coeff i, ?_⟩
  rw [aeval_eq_sum_range' hf, pb_gen]
  simp [Finset.sum_range_succ, zsmul_eq_mul]

/-- Linear independence of `1, y, y², y³` for a primitive fifth root of unity `y`. -/
theorem coord_eq_zero {B : Type*} [CommRing B] [IsDomain B] [CharZero B] {y : B}
    (hy : IsPrimitiveRoot y 5) (hmin : minpoly ℤ y = cyclotomic 5 ℤ) (c : Fin 4 → ℤ)
    (h : (c 0 : B) + c 1 * y + c 2 * y ^ 2 + c 3 * y ^ 3 = 0) : c = 0 := by
  let f : ℤ[X] := C (c 0) + C (c 1) * X + C (c 2) * X ^ 2 + C (c 3) * X ^ 3
  have hf : aeval y f = 0 := by simpa [f] using h
  have hint : IsIntegral ℤ y := hy.isIntegral (by norm_num)
  have hdvd := minpoly.isIntegrallyClosed_dvd hint hf
  rw [hmin] at hdvd
  have hdeg : f.natDegree < (cyclotomic 5 ℤ).natDegree := by
    rw [natDegree_cyclotomic, Nat.totient_prime Nat.prime_five]
    have : f.natDegree ≤ 3 := by
      simp only [f]
      compute_degree
    omega
  have h0 := eq_zero_of_dvd_of_natDegree_lt hdvd hdeg
  ext i
  have := congrArg (fun p ↦ p.coeff i) h0
  simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_zero] at this
  fin_cases i <;> simpa using this

/-- A ring homomorphism to a characteristic zero domain sending `q` to a primitive fifth
root of unity is injective. -/
theorem injective_of_isPrimitiveRoot {B : Type*} [CommRing B] [IsDomain B] [CharZero B]
    (f : 𝒪 →+* B) (hf : IsPrimitiveRoot (f q) 5) (hmin : minpoly ℤ (f q) = cyclotomic 5 ℤ) :
    Function.Injective f := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨c, rfl⟩ := exists_coord x
  have h : ((c 0 : ℤ) : B) + c 1 * f q + c 2 * f q ^ 2 + c 3 * f q ^ 3 = 0 := by
    simpa using hx
  have := coord_eq_zero hf hmin c h
  simp [this]

/-! ### Complex embeddings -/

/-- The embedding `𝒪 → ℂ` sending `q` to a primitive fifth root of unity `y`. -/
noncomputable def emb {y : ℂ} (hy : IsPrimitiveRoot y 5) : 𝒪 →+* ℂ :=
  lift y (geom_eq_zero hy)

@[simp] theorem emb_q {y : ℂ} (hy : IsPrimitiveRoot y 5) : emb hy q = y := lift_q _ _

theorem emb_injective {y : ℂ} (hy : IsPrimitiveRoot y 5) : Function.Injective (emb hy) :=
  injective_of_isPrimitiveRoot _ (by rw [emb_q]; exact hy)
    (by rw [emb_q, cyclotomic_eq_minpoly hy (by norm_num)])

theorem minpoly_q : minpoly ℤ q = cyclotomic 5 ℤ := by rw [← pb_gen, minpoly_gen]

/-! ### Complex conjugation -/

theorem conj_root : (q ^ 4) ^ 4 + (q ^ 4) ^ 3 + (q ^ 4) ^ 2 + q ^ 4 + 1 = 0 := by
  linear_combination (q ^ 12 - q ^ 11 + q ^ 8 - q ^ 6 + q ^ 4 - q + 1) * hq

/-- Complex conjugation `q ↦ q⁴ = q⁻¹` on `𝒪`. -/
noncomputable def conj : 𝒪 →+* 𝒪 := lift (q ^ 4) conj_root

@[simp] theorem conj_q : conj q = q ^ 4 := lift_q _ _

theorem conj_conj (x : 𝒪) : conj (conj x) = x := by
  have : conj.comp conj = RingHom.id 𝒪 := hom_ext (by
    simp only [RingHom.comp_apply, conj_q, map_pow, RingHom.id_apply]
    linear_combination (q ^ 12 - q ^ 11 + q ^ 7 - q ^ 6 + q ^ 2 - q) * hq)
  exact congrArg (fun φ : 𝒪 →+* 𝒪 ↦ φ x) this

theorem emb_conj {y : ℂ} (hy : IsPrimitiveRoot y 5) (x : 𝒪) :
    emb hy (conj x) = starRingEnd ℂ (emb hy x) := by
  have : (emb hy).comp conj = (starRingEnd ℂ).comp (emb hy) := hom_ext (by
    have h5 : y ^ 5 = 1 := hy.pow_eq_one
    have hc : starRingEnd ℂ y = y⁻¹ := (Complex.inv_eq_conj (hy.norm'_eq_one (by norm_num))).symm
    have hy0 : y ≠ 0 := hy.ne_zero (by norm_num)
    simp only [RingHom.comp_apply, conj_q, map_pow, emb_q, hc]
    field_simp
    linear_combination h5)
  exact congrArg (fun φ : 𝒪 →+* ℂ ↦ φ x) this

/-! ### Reduction modulo `ρ = 1 - q` -/

/-- Reduction modulo `ρ = 1 - q`, sending `q ↦ 1`. -/
noncomputable def red : 𝒪 →+* ZMod 5 := lift 1 (by decide)

@[simp] theorem red_q : red q = 1 := lift_q _ _

theorem red_conj (x : 𝒪) : red (conj x) = red x := by
  have : red.comp conj = red := hom_ext (by simp)
  exact congrArg (fun φ : 𝒪 →+* ZMod 5 ↦ φ x) this

end Cyclo

end LittleGrasshopper.FourBraid
