/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Tactic.NormNum.Prime

/-!
# The cyclotomic field and its reduction to `𝔽₂₈₀₃[ι]`

The field `E = ℚ(ζ)` with `ζ` a primitive `701`-st root of unity, its ring of integers
`𝒪 = ℤ[ζ]`, complex conjugation `σ : ζ ↦ ζ⁻¹`, and the reduction `ρ : 𝒪 → L` sending `ζ` to
`z = 717 + 924ι` in the field `L = 𝔽₂₈₀₃[ι]/(ι² + 1)`. Under `ρ`, complex conjugation becomes
the conjugation `x + yι ↦ x - yι` of `L` (the Frobenius map).
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

open NumberField Polynomial

instance : Fact (Nat.Prime 701) := ⟨by norm_num⟩

instance : Fact (Nat.Prime 2803) := ⟨by norm_num⟩

instance : Fact (¬ IsSquare (-1 : ZMod 2803)) := ⟨by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  decide⟩

/-- The field `L = 𝔽₂₈₀₃[ι]/(ι² + 1)`. -/
abbrev L : Type := QuadraticAlgebra (ZMod 2803) (-1) 0

/-- The image `z = 717 + 924ι` of `ζ`, a primitive `701`-st root of unity in `L`. -/
def z : L := ⟨717, 924⟩

/-- The norm-one point `r = 1344 + 2763ι` at which multiplicities are counted. -/
def r : L := ⟨1344, 2763⟩

theorem z_pow : z ^ 701 = 1 := by decide +kernel

theorem z_ne_one : z ≠ 1 := by decide +kernel

theorem star_z : star z = z ^ 700 := by decide +kernel

theorem r_mul_star : r * star r = 1 := by decide +kernel

theorem r_ne_zero : r ≠ 0 := by decide +kernel

theorem r_ne_one : r ≠ 1 := by decide +kernel

theorem z_isPrimitiveRoot : IsPrimitiveRoot z 701 :=
  IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime z_pow z_ne_one)

/-- The cyclotomic field `E = ℚ(ζ)`. -/
abbrev K : Type := CyclotomicField 701 ℚ

set_option backward.isDefEq.respectTransparency false in
instance : IsCyclotomicExtension {701} ℚ K := inferInstance

instance : NumberField K := IsCyclotomicExtension.numberField {701} ℚ K

/-- Its ring of integers `ℤ[ζ]`. -/
abbrev O : Type := 𝓞 K

/-- A primitive `701`-st root of unity `ζ ∈ E`. -/
noncomputable def ζ : K := IsCyclotomicExtension.zeta 701 ℚ K

theorem hζ : IsPrimitiveRoot ζ 701 := IsCyclotomicExtension.zeta_spec 701 ℚ K

/-- `ζ` as an element of `𝒪`. -/
noncomputable def ζO : O := hζ.toInteger

@[simp] theorem coe_ζO : (ζO : K) = ζ := rfl

/-- The integral power basis `1, ζ, …, ζ⁶⁹⁹` of `𝒪`. -/
noncomputable def pb : PowerBasis ℤ O := hζ.integralPowerBasis

theorem pb_gen : pb.gen = ζO := hζ.integralPowerBasis_gen

theorem minpoly_gen : minpoly ℤ pb.gen = cyclotomic 701 ℤ := by
  rw [pb_gen, ζO, hζ.minpoly_toInteger]

theorem aeval_cyclotomic {B : Type*} [CommRing B] [IsDomain B] {y : B}
    (hy : IsPrimitiveRoot y 701) : aeval y (cyclotomic 701 ℤ) = 0 := by
  simpa [aeval_def, eval₂_eq_eval_map, IsRoot.def] using hy.isRoot_cyclotomic (by norm_num)

/-- The ring homomorphism `𝒪 → B` sending `ζ` to a primitive `701`-st root of unity `y`. -/
noncomputable def lift {B : Type*} [CommRing B] [IsDomain B] (y : B)
    (hy : IsPrimitiveRoot y 701) : O →+* B :=
  (pb.lift y (by rw [minpoly_gen]; exact aeval_cyclotomic hy)).toRingHom

@[simp] theorem lift_ζO {B : Type*} [CommRing B] [IsDomain B] (y : B)
    (hy : IsPrimitiveRoot y 701) : lift y hy ζO = y := by
  rw [lift, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← pb_gen, PowerBasis.lift_gen]

theorem hom_ext {B : Type*} [Ring B] {f g : O →+* B} (h : f ζO = g ζO) : f = g := by
  have : f.toIntAlgHom = g.toIntAlgHom := pb.algHom_ext (by rw [pb_gen]; exact h)
  ext x
  exact congrArg (fun φ : O →ₐ[ℤ] B ↦ φ x) this

/-- The reduction `ρ : 𝒪 → L`, `ζ ↦ z`. -/
noncomputable def ρ : O →+* L := lift z z_isPrimitiveRoot

@[simp] theorem ρ_ζO : ρ ζO = z := lift_ζO _ _

/-- Complex conjugation `σ : ζ ↦ ζ⁻¹` of `E`. -/
noncomputable def σ : K →+* K :=
  ((IsCyclotomicExtension.autEquivPow K
    (cyclotomic.irreducible_rat (n := 701) (by norm_num))).symm (-1)).toRingEquiv.toRingHom

theorem ζ_pow_700 : ζ ^ 700 = ζ⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζ.pow_eq_one])

theorem σ_ζ : σ ζ = ζ⁻¹ := by
  have h := IsCyclotomicExtension.autEquivPow_symm_apply_zeta K
    (cyclotomic.irreducible_rat (n := 701) (by norm_num)) (-1)
  have h700 : ((-1 : (ZMod 701)ˣ) : ZMod 701).val = 700 := by decide
  rw [h700] at h
  exact h.trans ζ_pow_700

/-- Complex conjugation restricted to `𝒪`. -/
noncomputable def σO : O →+* O := RingOfIntegers.mapRingHom σ

@[simp] theorem coe_σO (x : O) : ((σO x : O) : K) = σ x := rfl

theorem σO_ζO : σO ζO = ζO ^ 700 := by
  apply RingOfIntegers.ext
  rw [coe_σO, coe_ζO, σ_ζ]
  push_cast
  exact ζ_pow_700.symm

/-- Under `ρ`, complex conjugation becomes the conjugation of `L`. -/
theorem ρ_σO (x : O) : ρ (σO x) = star (ρ x) := by
  have : ρ.comp σO = (starRingEnd L).comp ρ := hom_ext (by
    simp only [RingHom.comp_apply, σO_ζO, map_pow, ρ_ζO, starRingEnd_apply, star_z])
  exact congrArg (fun φ : O →+* L ↦ φ x) this

end LittleGrasshopper.Concordance
