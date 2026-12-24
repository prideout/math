/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.Lemma4
public import Concordance.NormTest
public import Concordance.Parity
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Module

/-!
# The obstruction for arbitrary multiplicity

`obstruction` is the algebraic part of the proof of Theorem 1: there is no symmetric, nonsingular,
deck-invariant form `B` on `G_K` together with a deck-invariant isotropic subgroup `A ≤ G_Kᵐ`
(for the orthogonal sum of `m ≥ 1` copies of `B`) such that every nonzero character `χ` vanishing
on `A` with `P_χ = ∏ᵢ D(χᵢ) ≠ 0` has `P_χ` a norm up to units of `K[t^{±1}, (t - 1)^{-1}]`.

The two deck eigenlines `⟨e_U⟩, ⟨e_V⟩` of `G_K` are isotropic, so `B` is a nonzero multiple of the
cross pairing. Hence `A` yields a subspace `U ≤ 𝔽₇₀₁ᵐ` such that the axis characters
`x ↦ ∑ uᵢ V₀(xᵢ)` (`u ∈ U`) and `x ↦ ∑ vᵢ U₀(xᵢ)` (`v ∈ U⊥`) vanish on `A`. Lemmas 4 and 1
make the number of coordinates of `u` and `v` in `H` even, which `no_orthogonal_coset_parity_pair`
rules out.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

open Polynomial

/-- `ℚ/ℤ`, the values of linking forms. -/
abbrev QZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- The twisted polynomial `P_χ = ∏ᵢ D(χᵢ)` of a character `χ` of `G_Kᵐ`, where `χᵢ` is the
restriction of `χ` to the `i`-th summand. -/
noncomputable def Pchi {m : ℕ} (χ : (Fin m → GK) →+ ZMod 701) : O[X] :=
  ∏ i, D (χ.comp (AddMonoidHom.single (fun _ ↦ GK) i))

/-- The axis character `x ↦ ∑ᵢ wᵢ W₀(xᵢ)`. -/
def axisChar {m : ℕ} (W0 : GK →+ ZMod 701) (w : Fin m → ZMod 701) :
    (Fin m → GK) →+ ZMod 701 :=
  ∑ i, (w i • W0).comp (Pi.evalAddMonoidHom (fun _ ↦ GK) i)

theorem axisChar_apply {m : ℕ} (W0 : GK →+ ZMod 701) (w : Fin m → ZMod 701) (x : Fin m → GK) :
    axisChar W0 w x = ∑ i, w i * W0 (x i) := by
  simp [axisChar, AddMonoidHom.finsetSum_apply]

theorem axisChar_comp_single {m : ℕ} (W0 : GK →+ ZMod 701) (w : Fin m → ZMod 701) (i : Fin m) :
    (axisChar W0 w).comp (AddMonoidHom.single (fun _ ↦ GK) i) = w i • W0 := by
  ext y
  rw [AddMonoidHom.comp_apply, AddMonoidHom.single_apply, axisChar_apply,
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

theorem Pchi_axis {m : ℕ} (W0 : GK →+ ZMod 701) (w : Fin m → ZMod 701) :
    Pchi (axisChar W0 w) = ∏ i, D (w i • W0) := by
  simp only [Pchi, axisChar_comp_single]

theorem rootMultiplicity_prod {ι : Type*} (s : Finset ι) (p : ι → L[X])
    (hp : ∀ i ∈ s, p i ≠ 0) (x : L) :
    rootMultiplicity x (∏ i ∈ s, p i) = ∑ i ∈ s, rootMultiplicity x (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, p i ≠ 0 := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      rootMultiplicity_mul (mul_ne_zero (hp a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr hs)), ih hs]

/-- Lemmas 4 and 1 on one axis: if `∏ᵢ D(wᵢ W₀)` is a norm up to units, then `w` has an even
number of coordinates in `H`. -/
theorem even_of_norm {m : ℕ} [DecidablePred (· ∈ H)] (W0 : GK →+ ZMod 701)
    (h4 : ∀ s : ZMod 701, (D (s • W0)).map ρ ≠ 0 ∧
      ((∃ h : (ZMod 701)ˣ, h ∈ H ∧ (h : ZMod 701) = s) →
        rootMultiplicity r ((D (s • W0)).map ρ) = 1) ∧
      (¬ (∃ h : (ZMod 701)ˣ, h ∈ H ∧ (h : ZMod 701) = s) →
        rootMultiplicity r ((D (s • W0)).map ρ) = 0))
    (w : Fin m → ZMod 701) :
    (∏ i, D (w i • W0)).map ρ ≠ 0 ∧
      (IsNormUpToUnits ((∏ i, D (w i • W0)).map (algebraMap O K)) →
        Even (cosetCount H w)) := by
  have hmap : (∏ i, D (w i • W0)).map ρ = ∏ i, (D (w i • W0)).map ρ := Polynomial.map_prod _ _ _
  have hne : ∀ i ∈ Finset.univ, (D (w i • W0)).map ρ ≠ 0 := fun i _ ↦ (h4 (w i)).1
  have hP : (∏ i, D (w i • W0)).map ρ ≠ 0 := by
    rw [hmap]
    exact Finset.prod_ne_zero_iff.mpr hne
  refine ⟨hP, fun hN ↦ ?_⟩
  have := norm_test _ hP hN
  rw [hmap, rootMultiplicity_prod _ _ hne] at this
  convert this using 1
  rw [cosetCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · exact ((h4 (w i)).2.1 h).symm
  · exact ((h4 (w i)).2.2 h).symm

theorem GK_ext {g g' : GK} (h1 : U0 g = U0 g') (h2 : V0 g = V0 g') : g = g' := by
  rw [eq_ΦU_add_ΦV g, eq_ΦU_add_ΦV g', h1, h2]

section Form

variable (B : GK →+ GK →+ QZ) (hsymm : ∀ x y, B x y = B y x)
  (hτB : ∀ x y, B (τ x) (τ y) = B x y)

include hτB in
theorem B_eU_eU : B eU eU = 0 := by
  set b := B eU eU
  have h1 : (44100 : ℤ) • b = b := by
    have := hτB eU eU
    simp only [τ_eU, map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply, smul_smul] at this
    norm_num at this
    exact this
  have h2 : (701 : ℤ) • b = 0 := by
    rw [← AddMonoidHom.smul_apply, ← map_zsmul, zsmul_eU, map_zero, AddMonoidHom.zero_apply]
  have h3 : (44099 : ℤ) • b = 0 := by
    rw [show (44099 : ℤ) = 44100 - 1 by norm_num, sub_smul, h1, one_smul, sub_self]
  calc b = (230 * 44099 + (-14469) * 701 : ℤ) • b := by norm_num
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, h3, h2, smul_zero, smul_zero, add_zero]

include hτB in
theorem B_eV_eV : B eV eV = 0 := by
  set b := B eV eV
  have h1 : (215296 : ℤ) • b = b := by
    have := hτB eV eV
    simp only [τ_eV, map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply, smul_smul] at this
    norm_num at this
    exact this
  have h2 : (701 : ℤ) • b = 0 := by
    rw [← AddMonoidHom.smul_apply, ← map_zsmul, zsmul_eV, map_zero, AddMonoidHom.zero_apply]
  have h3 : (215295 : ℤ) • b = 0 := by
    rw [show (215295 : ℤ) = 215296 - 1 by norm_num, sub_smul, h1, one_smul, sub_self]
  calc b = ((-231) * 215295 + 70946 * 701 : ℤ) • b := by norm_num
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, h3, h2, smul_zero, smul_zero, add_zero]

include hsymm hτB in
/-- The form is a multiple of the cross pairing of the two eigenlines. -/
theorem B_formula (x y : GK) :
    B x y = (((U0 x).val * (V0 y).val + (V0 x).val * (U0 y).val : ℕ) : ℤ) • B eU eV := by
  conv_lhs => rw [eq_ΦU_add_ΦV x, eq_ΦU_add_ΦV y]
  rw [ΦU_apply, ΦV_apply, ΦU_apply, ΦV_apply]
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
    B_eU_eU B hτB, B_eV_eV B hτB, hsymm eV eU]
  push_cast
  module

include hsymm hτB in
theorem B_ΦU (x : GK) (a : ZMod 701) :
    B x (ΦU a) = (((V0 x).val * a.val : ℕ) : ℤ) • B eU eV := by
  rw [B_formula B hsymm hτB, U0_ΦU, V0_ΦU, ZMod.val_zero, mul_zero, zero_add]

theorem natCast_eq_zero_of_smul {κ : QZ} (hκ : κ ≠ 0) (h701 : (701 : ℤ) • κ = 0) {N : ℤ}
    (h : N • κ = 0) : (N : ZMod 701) = 0 := by
  have hord : addOrderOf κ = 701 :=
    addOrderOf_eq_prime (by rw [← natCast_zsmul]; exact_mod_cast h701) hκ
  have := addOrderOf_dvd_iff_zsmul_eq_zero.mpr h
  rw [hord] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd N 701).mpr (by exact_mod_cast this)

end Form

/-- The subspace `U = {u | (ΦU uᵢ)ᵢ ∈ A}` of `𝔽₇₀₁ᵐ`. -/
def UA {m : ℕ} (A : AddSubgroup (Fin m → GK)) : Submodule (ZMod 701) (Fin m → ZMod 701) where
  carrier := {a | (fun i ↦ ΦU (a i)) ∈ A}
  zero_mem' := by
    change (fun i ↦ ΦU ((0 : Fin m → ZMod 701) i)) ∈ A
    have : (fun i ↦ ΦU ((0 : Fin m → ZMod 701) i)) = 0 := by
      funext i
      simp
    rw [this]
    exact A.zero_mem
  add_mem' {a b} ha hb := by
    change (fun i ↦ ΦU ((a + b) i)) ∈ A
    have : (fun i ↦ ΦU ((a + b) i)) = (fun i ↦ ΦU (a i)) + (fun i ↦ ΦU (b i)) := by
      funext i
      simp
    rw [this]
    exact A.add_mem ha hb
  smul_mem' c a ha := by
    change (fun i ↦ ΦU ((c • a) i)) ∈ A
    have : (fun i ↦ ΦU ((c • a) i)) = c.val • (fun i ↦ ΦU (a i)) := by
      funext i
      rw [Pi.smul_apply, smul_eq_mul, Pi.smul_apply, ← map_nsmul, nsmul_eq_mul,
        ZMod.natCast_zmod_val]
    rw [this]
    exact A.nsmul_mem ha _

/-- The `U₀`-component of a deck-invariant subgroup stays in it. -/
theorem proj_mem {m : ℕ} {A : AddSubgroup (Fin m → GK)}
    (hτA : ∀ x ∈ A, (fun i ↦ τ (x i)) ∈ A) {x : Fin m → GK} (hx : x ∈ A) :
    (fun i ↦ U0 (x i)) ∈ UA A := by
  change (fun i ↦ ΦU (U0 (x i))) ∈ A
  set n := ((α - β)⁻¹).val
  have hn : (n : ZMod 701) = (α - β)⁻¹ := ZMod.natCast_zmod_val _
  have hab : (α - β)⁻¹ * (α - β) = 1 := inv_mul_cancel₀ (by decide)
  have h464 : ((464 : ℕ) : ZMod 701) = β := by simp [β]
  have : (fun i ↦ ΦU (U0 (x i))) = n • ((fun i ↦ τ (x i)) - (464 : ℕ) • x) := by
    funext i
    apply GK_ext
    · simp only [U0_ΦU, Pi.smul_apply, Pi.sub_apply, map_nsmul, map_sub, U0_τ, nsmul_eq_mul,
        hn]
      rw [h464]
      linear_combination (-(U0 (x i))) * hab
    · simp only [V0_ΦU, Pi.smul_apply, Pi.sub_apply, map_nsmul, map_sub, V0_τ, nsmul_eq_mul]
      rw [h464, sub_self, mul_zero]
  rw [this]
  exact A.nsmul_mem (A.sub_mem (hτA x hx) (A.nsmul_mem hx _)) _

theorem cosetCount_zero {m : ℕ} [DecidablePred (· ∈ H)] :
    cosetCount H (0 : Fin m → ZMod 701) = 0 := by
  rw [cosetCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨h, -, h0⟩
  exact h.ne_zero h0

theorem axisChar_ne_zero {m : ℕ} {W0 : GK →+ ZMod 701} {g : GK} (hg : W0 g = 1)
    {w : Fin m → ZMod 701} (hw : w ≠ 0) : axisChar W0 w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  intro h0
  have := congrArg
    (fun χ : (Fin m → GK) →+ ZMod 701 ↦ (χ.comp (AddMonoidHom.single (fun _ ↦ GK) i)) g) h0
  simp only [axisChar_comp_single, AddMonoidHom.zero_comp, AddMonoidHom.zero_apply,
    AddMonoidHom.smul_apply, hg, smul_eq_mul, mul_one] at this
  exact hi this

/-- The algebraic obstruction behind Theorem 1. -/
theorem obstruction {m : ℕ} (hm : 1 ≤ m) (B : GK →+ GK →+ QZ) (A : AddSubgroup (Fin m → GK))
    (hsymm : ∀ x y, B x y = B y x) (hnons : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hτB : ∀ x y, B (τ x) (τ y) = B x y) (hτA : ∀ x ∈ A, (fun i ↦ τ (x i)) ∈ A)
    (hiso : ∀ x ∈ A, ∀ y ∈ A, ∑ i, B (x i) (y i) = 0)
    (hnorm : ∀ χ : (Fin m → GK) →+ ZMod 701, χ ≠ 0 → (∀ x ∈ A, χ x = 0) → Pchi χ ≠ 0 →
      IsNormUpToUnits ((Pchi χ).map (algebraMap O K))) : False := by
  classical
  have hκ : B eU eV ≠ 0 := by
    intro h0
    have heU : eU = 0 := hnons eU fun y ↦ by
      rw [eq_ΦU_add_ΦV y, map_add, ΦU_apply, ΦV_apply, map_zsmul, map_zsmul, B_eU_eU B hτB, h0,
        smul_zero, smul_zero, add_zero]
    have := U0_eU
    rw [heU, map_zero] at this
    exact zero_ne_one this
  have h701 : (701 : ℤ) • B eU eV = 0 := by
    rw [← map_zsmul, zsmul_eV, map_zero]
  -- vectors of `U` give even coset counts
  have hU : ∀ u ∈ UA A, Even (cosetCount H u) := by
    intro u hu
    by_cases h0 : u = 0
    · rw [h0, cosetCount_zero]
      exact ⟨0, rfl⟩
    have hχA : ∀ x ∈ A, axisChar V0 u x = 0 := by
      intro x hx
      have := hiso x hx _ hu
      simp only [B_ΦU B hsymm hτB, ← Finset.sum_smul] at this
      have hN := natCast_eq_zero_of_smul hκ h701 this
      push_cast [ZMod.natCast_val, ZMod.cast_id', id] at hN
      rw [axisChar_apply, ← hN]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h4 := even_of_norm V0 lemma4V u
    rw [← Pchi_axis] at h4
    exact h4.2 (hnorm _ (axisChar_ne_zero V0_eV h0) hχA
      fun h ↦ h4.1 (by rw [h, Polynomial.map_zero]))
  -- vectors of `U⊥` give even coset counts
  have hV : ∀ v ∈ dotOrth (UA A), Even (cosetCount H v) := by
    intro v hv
    by_cases h0 : v = 0
    · rw [h0, cosetCount_zero]
      exact ⟨0, rfl⟩
    have hχA : ∀ x ∈ A, axisChar U0 v x = 0 := by
      intro x hx
      have := hv _ (proj_mem hτA hx)
      rw [axisChar_apply, ← this, dot]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h4 := even_of_norm U0 lemma4U v
    rw [← Pchi_axis] at h4
    exact h4.2 (hnorm _ (axisChar_ne_zero U0_eU h0) hχA
      fun h ↦ h4.1 (by rw [h, Polynomial.map_zero]))
  exact no_orthogonal_coset_parity_pair (by rw [ZMod.card]; decide) hm neg_one_notMem_H
    (UA A) hU hV

end LittleGrasshopper.Concordance
