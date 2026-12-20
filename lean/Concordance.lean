/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# The Topological Concordance Order of 12n846

Formalization of Theorem 1 from Note 0008 (`InfiniteTopologicalOrder12n846`), representing
the oriented connected sum `#^m (12n846)` concretely as a polygonal knot in `ℝ³ = ∂(ℝ⁴_+)`
and defining locally flat slice disks in the closed upper half-space of `ℝ⁴`.

The second section gives a complete machine-checked proof of the linear-algebraic heart
of Theorem 1 (`no_orthogonal_coset_parity_pair`): over any finite field `F` of odd order,
for any subgroup `H ≤ Fˣ` with `-1 ∉ H` and any `m ≥ 1`, there is no subspace `U ≤ Fᵐ`
such that every vector in `U` and in its orthogonal complement `U⊥` has an even number of
coordinates in `H`.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

section TopologicalStatement

noncomputable section

abbrev E := Fin 4 → ℝ
abbrev HalfSpace := {p : E // 0 ≤ p 3}
abbrev Disk := {u : ℝ × ℝ // u.1 ^ 2 + u.2 ^ 2 ≤ 1}

/-- Embed a point of `ℝ³` into the boundary hyperplane `p 3 = 0` of `ℝ⁴_+`. -/
def point (x y z : ℝ) : E := ![x, y, z, 0]

/-- One polygonal copy of `12n846` shifted horizontally by `28 * i`. -/
def block (i : ℕ) : List E :=
  let v := fun (x y z : ℝ) ↦ point (28 * (i : ℝ) + x) y z
  [v 0 0 1, v 8 (-7) (-1), v 9 (-8) 1, v 13 (-12) (-1),
   v 15 (-9) 0, v 14 (-8) 1, v 14 (-7) 0, v 16 (-5) (-1),
   v 16 (-4) 0, v 10 (-3) 1, v 9 (-2) 1, v 3 (-1) (-1),
   v 0 0 (-1), v 13 (-13) 1, v 9 (-8) (-1), v 12 (-6) 1,
   v 3 (-1) 1, v 26 0 (-1), v 10 (-3) (-1), v 16 (-5) 1,
   v 14 (-8) (-1), v 13 (-12) 1, v 13 (-13) (-1), v 8 (-7) 1,
   v 12 (-6) (-1), v 9 (-2) (-1), v 26 0 1]

/-- Join `m` copies of `12n846` in series and close along the outside. -/
def vertices (m : ℕ) : List E :=
  (List.range m).flatMap block ++
    [point (28 * (m : ℝ) - 2) 1 1, point 0 1 1, point 0 0 1]

/-- Polygonal representative of `#^m (12n846)` in `∂(ℝ⁴_+)`. -/
def knot (m : ℕ) : Set E :=
  let vs := vertices m
  {p | ∃ e ∈ vs.zip vs.tail, p ∈ segment ℝ e.1 e.2}

/-- Local flatness of a properly embedded surface `S ⊆ ℝ⁴_+`. -/
def LocallyFlat (S : Set HalfSpace) : Prop :=
  ∀ p ∈ S, ∃ h : OpenPartialHomeomorph HalfSpace HalfSpace,
    p ∈ h.source ∧ ∀ q ∈ h.source,
      (q.val 3 = 0 ↔ (h q).val 3 = 0) ∧
      (q ∈ S ↔ (h q).val 1 = 0 ∧ (h q).val 2 = 0)

/-- A locally flat slice disk in the closed upper half-space of `ℝ⁴` bounding
the `m`-fold connected sum of `12n846`. -/
def SliceDisk (m : ℕ) (f : Disk → HalfSpace) : Prop :=
  Topology.IsEmbedding f ∧
  (∀ u : Disk, (f u).val 3 = 0 ↔ u.val.1 ^ 2 + u.val.2 ^ 2 = 1) ∧
  (∀ p : HalfSpace, p.val 3 = 0 → (p ∈ Set.range f ↔ p.val ∈ knot m)) ∧
  LocallyFlat (Set.range f)

/-- **Theorem 1:** No positive connected sum `#^m (12n846)` bounds a locally
flat slice disk in `B⁴`. -/
def InfiniteTopologicalOrder12n846 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ¬ ∃ f : Disk → HalfSpace, SliceDisk m f

end

end TopologicalStatement

section LinearAlgebraObstruction

open Finset Module

/-- Standard dot product on `Fᵐ`. -/
def dot {F : Type*} [Field F] {m : ℕ} (u v : Fin m → F) : F :=
  ∑ i : Fin m, u i * v i

/-- Orthogonal complement of a subspace `U ≤ Fᵐ` under the standard dot product. -/
def dotOrth {F : Type*} [Field F] {m : ℕ} (U : Submodule F (Fin m → F)) :
    Submodule F (Fin m → F) where
  carrier := {v | ∀ u ∈ U, dot u v = 0}
  add_mem' {v₁ v₂} hv₁ hv₂ u hu := by
    change ∑ i, u i * (v₁ i + v₂ i) = 0
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i, u i * v₁ i = 0 := hv₁ u hu
    have h2 : ∑ i, u i * v₂ i = 0 := hv₂ u hu
    rw [h1, h2, add_zero]
  zero_mem' u _ := by simp [dot]
  smul_mem' c {v} hv u hu := by
    change ∑ i, u i * (c * v i) = 0
    have h1 : ∑ i, u i * v i = 0 := hv u hu
    calc
      ∑ i, u i * (c * v i) = ∑ i, c * (u i * v i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = c * ∑ i, u i * v i := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [h1, mul_zero]

/-- Number of coordinates of `w` belonging to a subgroup `H ≤ Fˣ`. -/
def cosetCount {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (H : Subgroup Fˣ) [DecidablePred (· ∈ H)] (w : Fin m → F) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ ∃ h : Fˣ, h ∈ H ∧ (h : F) = w i).card

/-- Support size of a vector `w ∈ Fᵐ`. -/
def suppCard {F : Type*} [Field F] [DecidableEq F] {m : ℕ} (w : Fin m → F) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ w i ≠ 0).card

/-- In a finite field of odd order, any subgroup not containing `-1` has odd order. -/
private lemma odd_card_subgroup_of_neg_one_not_mem {F : Type*} [Field F] [Finite F]
    (H : Subgroup Fˣ) (hneg : (-1 : Fˣ) ∉ H) : Odd (Nat.card H) := by
  classical
  have : Fintype H := Fintype.ofFinite H
  by_contra hnot
  rw [Nat.not_odd_iff_even] at hnot
  have h2 : 2 ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    exact even_iff_two_dvd.mp hnot
  obtain ⟨⟨x, hxH⟩, hxord⟩ := exists_prime_orderOf_dvd_card 2 h2
  have hxsq : x ^ 2 = 1 := by
    have : (⟨x, hxH⟩ : H) ^ 2 = 1 := by rw [← hxord]; exact pow_orderOf_eq_one _
    exact congrArg Subtype.val this
  have hxne : x ≠ 1 := by
    intro h1
    have : (⟨x, hxH⟩ : H) = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hxord
    omega
  have hval : ((x : F) - 1) * ((x : F) + 1) = 0 := by
    have : (x : F) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, hxsq, Units.val_one]
    linear_combination this
  rcases mul_eq_zero.mp hval with h1 | h2'
  · exact hxne (Units.ext (sub_eq_zero.mp h1))
  · have : x = (-1 : Fˣ) := Units.ext (eq_neg_of_add_eq_zero_left h2')
    exact hneg (this ▸ hxH)

/-- If every vector in a subspace `W` has an even number of coordinates in `H`
(where `-1 ∉ H`), then every vector in `W` has even support size. -/
private lemma even_suppCard_of_even_cosetCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {H : Subgroup Fˣ} [DecidablePred (· ∈ H)] (hneg : (-1 : Fˣ) ∉ H)
    {W : Submodule F (Fin m → F)} (heven : ∀ w ∈ W, Even (cosetCount H w))
    {w : Fin m → F} (hw : w ∈ W) : Even (suppCard w) := by
  have hHodd : Odd (Finset.univ.filter fun h : Fˣ ↦ h ∈ H).card := by
    have hcard := odd_card_subgroup_of_neg_one_not_mem H hneg
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  have hsum_even : Even (∑ c : Fˣ, cosetCount H ((c : F) • w)) :=
    Finset.even_sum _ fun c _ ↦ heven _ (W.smul_mem (c : F) hw)
  have hdouble :
      (∑ c : Fˣ, cosetCount H ((c : F) • w)) =
        (Finset.univ.filter fun h : Fˣ ↦ h ∈ H).card * suppCard w := by
    simp only [cosetCount, suppCard, Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp only [hwi, Pi.smul_apply, smul_eq_mul, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right_iff.mpr ?_
      rintro ⟨h, _, h0⟩
      exact absurd h0 h.ne_zero
    · simp only [hwi, ne_eq, not_false_eq_true, ↓reduceIte, mul_one]
      let u : Fˣ := Units.mk0 (w i) hwi
      have hbi : (∑ c : Fˣ, if ∃ h : Fˣ, h ∈ H ∧ (h : F) = (c : F) * w i then 1 else 0) =
          ∑ h : Fˣ, if h ∈ H then 1 else 0 := by
        refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun c ↦ ?_
        have : (∃ h : Fˣ, h ∈ H ∧ (h : F) = (c : F) * w i) ↔ c * u ∈ H := by
          constructor
          · rintro ⟨h, hh, heq⟩
            have : h = c * u := Units.ext (by simpa [u] using heq)
            rwa [← this]
          · intro hcu
            exact ⟨c * u, hcu, by simp [u]⟩
        simp only [this]
        congr 1
      simpa [Pi.smul_apply, smul_eq_mul] using hbi
  rw [hdouble] at hsum_even
  exact (Nat.even_mul.mp hsum_even).resolve_left (Nat.not_even_iff_odd.mpr hHodd)

/-- The `i`-th coordinate functional restricted to `W`. -/
private def coordFun {F : Type*} [Field F] {m : ℕ} (W : Submodule F (Fin m → F))
    (i : Fin m) : Dual F W where
  toFun w := w.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Counting points on an affine hyperplane `{w ∈ W | L₀ w = 1}` where another
functional `L` is nonzero: odd (`q^(d-1)`) when `L` is a nonzero scalar multiple of
`L₀`, and even (`0` or `(q-1)*q^(d-2)`) otherwise. -/
private lemma affine_hyperplane_nonzero_parity {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} (W : Submodule F (Fin m → F)) [Fintype W]
    (L₀ L : Dual F W) (hL₀ : L₀ ≠ 0) :
    Odd (Finset.univ.filter fun w : W ↦ L₀ w = 1 ∧ L w ≠ 0).card ↔
      ∃ c : Fˣ, L = (c : F) • L₀ := by
  classical
  obtain ⟨x₀, hx₀⟩ : ∃ x : W, L₀ x ≠ 0 := by
    by_contra h; push Not at h; exact hL₀ (LinearMap.ext h)
  let w₀ : W := (L₀ x₀)⁻¹ • x₀
  have hw₀ : L₀ w₀ = 1 := by simp [w₀, inv_mul_cancel₀ hx₀]
  let K := LinearMap.ker L₀
  have hcard_K : Odd (Fintype.card K) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := K)]
    exact hodd.pow
  have hbij : (Finset.univ.filter fun w : W ↦ L₀ w = 1 ∧ L w ≠ 0).card =
      (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) ≠ 0).card := by
    refine Finset.card_bij
      (fun w hw ↦ ⟨w - w₀, by
        have h1 : L₀ w = 1 := (Finset.mem_filter.mp hw).2.1
        simp [K, LinearMap.mem_ker, h1, hw₀]⟩)
      ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simpa [add_sub_cancel] using hw.2
    · intro w₁ _ w₂ _ h
      exact sub_left_inj.mp (congrArg Subtype.val h)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨w₀ + k.val, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by simp [hw₀, LinearMap.mem_ker.mp k.property], hk⟩
  rw [hbij]
  by_cases hker : ∀ k : K, L k.val = 0
  · have hL_eq : L = L w₀ • L₀ := by
      ext w
      have hk : w - L₀ w • w₀ ∈ K := by simp [K, LinearMap.mem_ker, hw₀]
      have := hker ⟨w - L₀ w • w₀, hk⟩
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
      simpa [mul_comm] using this
    by_cases hLw₀ : L w₀ = 0
    · have hL0 : L = 0 := by rw [hL_eq, hLw₀, zero_smul]
      have hfilt : (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) ≠ 0) = ∅ := by
        simp [hL0]
      rw [hfilt, Finset.card_empty]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨c, hc⟩
        have : (c : F) • L₀ = 0 := hc.symm.trans hL0
        exact False.elim (hL₀ ((smul_eq_zero.mp this).resolve_left c.ne_zero))
    · have hfilt : (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) ≠ 0) = Finset.univ := by
        ext k
        simp [map_add, hker k, hLw₀]
      rw [hfilt, Finset.card_univ]
      exact ⟨fun _ ↦ ⟨Units.mk0 (L w₀) hLw₀, hL_eq⟩, fun _ ↦ hcard_K⟩
  · push Not at hker
    obtain ⟨k₁, hk₁⟩ := hker
    let f : K →ₗ[F] F := L.comp K.subtype
    have hf_surj : Function.Surjective f := fun y ↦
      ⟨(y * (L k₁.val)⁻¹) • k₁, by simp [f, mul_assoc, inv_mul_cancel₀ hk₁]⟩
    obtain ⟨k₀, hk₀⟩ := hf_surj (-L w₀)
    have hzero_eq : (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) = 0).card =
        Fintype.card (LinearMap.ker f) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun k hk ↦ ⟨k - k₀, by
          have h1 : L (w₀ + k.val) = 0 := (Finset.mem_filter.mp hk).2
          have hfk : f k = -L w₀ := eq_neg_of_add_eq_zero_right (by simpa [f] using h1)
          simp [LinearMap.mem_ker, hfk, hk₀]⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ sub_left_inj.mp (congrArg Subtype.val h))
        ?_
      intro z _
      refine ⟨k₀ + z.val, ?_, by ext; simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hz : L z.val.val = 0 := LinearMap.mem_ker.mp z.property
      have hk0' : L k₀.val = -L w₀ := hk₀
      simp [map_add, hz, hk0']
    have hcard_mul : Fintype.card K = Fintype.card (LinearMap.ker f) * Fintype.card F := by
      have h1 := LinearMap.finrank_range_add_finrank_ker f
      have hr : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf_surj
      rw [hr, finrank_top, Module.finrank_self] at h1
      have hpow : Fintype.card (LinearMap.ker f) * Fintype.card F =
          (Fintype.card F) ^ (Module.finrank F (LinearMap.ker f) + 1) := by
        rw [pow_succ, Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker f)]
      rw [hpow, add_comm, h1, Module.card_eq_pow_finrank (K := F) (V := K)]
    have htot : (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) = 0).card +
        (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) ≠ 0).card = Fintype.card K := by
      have hdis : Disjoint (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) = 0)
          (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) ≠ 0) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      rw [← Finset.card_union_of_disjoint hdis]
      have hunion : (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) = 0) ∪
          (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) ≠ 0) = Finset.univ := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact em _
      rw [hunion, Finset.card_univ]
    have hnz : (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) ≠ 0).card =
        Fintype.card (LinearMap.ker f) * (Fintype.card F - 1) := by
      rw [hzero_eq, hcard_mul] at htot
      have hFpos : 1 ≤ Fintype.card F := Fintype.card_pos
      have : Fintype.card (LinearMap.ker f) * Fintype.card F =
          Fintype.card (LinearMap.ker f) +
            Fintype.card (LinearMap.ker f) * (Fintype.card F - 1) := by
        cases hc : Fintype.card F with
        | zero => omega
        | succ n => simp [Nat.mul_succ, add_comm]
      omega
    have heven_F1 : Even (Fintype.card F - 1) := by
      obtain ⟨a, ha⟩ := hodd
      exact ⟨a, by omega⟩
    have heven_nz : Even (Finset.univ.filter fun k : K ↦ L (w₀ + k.val) ≠ 0).card := by
      rw [hnz]
      exact Even.mul_left heven_F1 _
    constructor
    · intro h; exact absurd h (Nat.not_odd_iff_even.mpr heven_nz)
    · rintro ⟨c, hc⟩
      have : L k₁.val = 0 := by rw [hc]; simp [LinearMap.mem_ker.mp k₁.property]
      exact False.elim (hk₁ this)

/-- Proportionality class of a coordinate `i` among the nonzero coordinate functionals on `W`. -/
private noncomputable def propClass {F : Type*} [Field F] {m : ℕ}
    (W : Submodule F (Fin m → F)) (i : Fin m) : Finset (Fin m) :=
  open Classical in
  (Finset.univ.filter fun k ↦ coordFun W k ≠ 0).filter
    fun j ↦ ∃ c : Fˣ, coordFun W j = (c : F) • coordFun W i

private lemma mem_propClass {F : Type*} [Field F] {m : ℕ}
    (W : Submodule F (Fin m → F)) {i j : Fin m} :
    j ∈ propClass W i ↔ coordFun W j ≠ 0 ∧ ∃ c : Fˣ, coordFun W j = (c : F) • coordFun W i := by
  classical
  simp [propClass]

/-- Each proportionality class of nonzero coordinate functionals on an even-support subspace
has even cardinality (hence at least `2`). -/
private lemma propClass_even {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} (W : Submodule F (Fin m → F))
    (heven : ∀ w ∈ W, Even (suppCard w)) {i : Fin m} (hLi : coordFun W i ≠ 0) :
    Even (propClass W i).card := by
  classical
  let S : Finset W := Finset.univ.filter fun w : W ↦ coordFun W i w = 1
  have hsum_even : Even (∑ w ∈ S, suppCard w.val) :=
    Finset.even_sum (s := S) (f := fun w : W ↦ suppCard w.val) fun w _ ↦ heven w.val w.property
  have hswap : (∑ w ∈ S, suppCard w.val) =
      ∑ j : Fin m, (Finset.univ.filter fun w : W ↦
        coordFun W i w = 1 ∧ coordFun W j w ≠ 0).card := by
    simp only [suppCard, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [S, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h1 : coordFun W i w = 1
    · by_cases h2 : w.val j ≠ 0 <;> simp [coordFun, h2]
    · simp [h1]
  rw [hswap] at hsum_even
  have hmod : (∑ j : Fin m, (Finset.univ.filter fun w : W ↦
      coordFun W i w = 1 ∧ coordFun W j w ≠ 0).card) % 2 = (propClass W i).card % 2 := by
    have h1 : ∀ j : Fin m,
        ((Finset.univ.filter fun w : W ↦
            coordFun W i w = 1 ∧ coordFun W j w ≠ 0).card % 2) =
          if j ∈ propClass W i then 1 else 0 := by
      intro j
      have hiff := affine_hyperplane_nonzero_parity hodd W (coordFun W i) (coordFun W j) hLi
      by_cases hj : j ∈ propClass W i
      · have hoddj := hiff.mpr ((mem_propClass W).mp hj).2
        simp [hj, Nat.odd_iff.mp hoddj]
      · have hnex : ¬ ∃ c : Fˣ, coordFun W j = (c : F) • coordFun W i := by
          rintro ⟨c, hc⟩
          apply hj
          refine (mem_propClass W).mpr ⟨?_, ⟨c, hc⟩⟩
          rw [hc]
          exact smul_ne_zero c.ne_zero hLi
        have hevj := Nat.not_odd_iff_even.mp (mt hiff.mp hnex)
        simp [hj, Nat.even_iff.mp hevj]
    rw [Finset.sum_nat_mod]
    simp_rw [h1]
    rw [← Finset.card_filter]
    congr 2
    ext j; simp
  exact Nat.even_iff.mpr (hmod.symm.trans (Nat.even_iff.mp hsum_even))

/-- Distinct proportionality classes of nonzero coordinates are pairwise disjoint. -/
private lemma propClasses_pairwiseDisjoint {F : Type*} [Field F] {m : ℕ}
    (W : Submodule F (Fin m → F)) (nz : Finset (Fin m)) :
    ((nz.image (propClass W) : Finset (Finset (Fin m))) : Set (Finset (Fin m))).PairwiseDisjoint
      id := by
  intro A hA B hB hAB
  rcases Finset.mem_image.mp hA with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨b, _, rfl⟩
  change Disjoint (propClass W a) (propClass W b)
  rw [Finset.disjoint_left]
  intro x hxa hxb
  apply hAB
  obtain ⟨_, ca, hca⟩ := (mem_propClass W).mp hxa
  obtain ⟨_, cb, hcb⟩ := (mem_propClass W).mp hxb
  ext y
  simp only [mem_propClass]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine ⟨c * ca⁻¹ * cb, ?_⟩
    rw [hc, Units.val_mul, Units.val_mul, mul_smul, ← hcb, hca,
      smul_smul, mul_assoc, Units.inv_mul, mul_one]
  · rintro ⟨c, hc⟩
    refine ⟨c * cb⁻¹ * ca, ?_⟩
    rw [hc, Units.val_mul, Units.val_mul, mul_smul, ← hca, hcb,
      smul_smul, mul_assoc, Units.inv_mul, mul_one]

/-- One representative per proportionality class spans `Dual F W`, so `finrank F W ≤ #classes`. -/
private lemma finrank_le_card_propClasses {F : Type*} [Field F] {m : ℕ}
    (W : Submodule F (Fin m → F)) {classes : Finset (Finset (Fin m))}
    (hclasses : classes = (open Classical in (Finset.univ.filter fun i ↦ coordFun W i ≠ 0)).image
      (propClass W))
    (rep : {C // C ∈ classes} → Fin m)
    (hrep : ∀ C : {C // C ∈ classes}, propClass W (rep C) = C.val) :
    Module.finrank F W ≤ classes.card := by
  classical
  let nz : Finset (Fin m) := Finset.univ.filter fun i ↦ coordFun W i ≠ 0
  let ev : W →ₗ[F] ({C // C ∈ classes} → F) :=
    { toFun := fun w C ↦ coordFun W (rep C) w
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    ext i
    by_cases hi : coordFun W i ≠ 0
    · have him : propClass W i ∈ classes := by
        rw [hclasses]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      let C : {C // C ∈ classes} := ⟨propClass W i, him⟩
      have himem : i ∈ propClass W (rep C) := by
        rw [hrep C]
        exact (mem_propClass W).mpr ⟨hi, ⟨1, by simp⟩⟩
      obtain ⟨_, c, hc⟩ := (mem_propClass W).mp himem
      have hzero : coordFun W (rep C) w = 0 := congrFun (LinearMap.mem_ker.mp hw) C
      have : coordFun W i w = 0 := by rw [hc]; simp [hzero]
      exact this
    · push Not at hi
      exact LinearMap.congr_fun hi w
  have hle := LinearMap.finrank_le_finrank_of_injective hev_inj
  rw [Module.finrank_pi_fintype] at hle
  simpa using hle

/-- Even-support dimension bound: if every vector in `W ≤ Fᵐ` (`|F|` odd) has even
support size, then `2 * finrank F W ≤ m`. Moreover, equality with `finrank F W ≥ 1`
produces a pair of coordinates `i ≠ j` and a scalar `h : Fˣ` such that `u j = h * u i`
for all `u ∈ W`, together with a vector `u₀ ∈ W` supported exclusively on `{i, j}` with
`u₀ i = 1` and `u₀ j = h`. -/
private lemma even_support_dim_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} (W : Submodule F (Fin m → F))
    (heven : ∀ w ∈ W, Even (suppCard w)) :
    2 * Module.finrank F W ≤ m ∧
      (2 * Module.finrank F W = m → 1 ≤ Module.finrank F W →
        ∃ (i j : Fin m) (h : Fˣ) (u₀ : Fin m → F),
          i ≠ j ∧ u₀ ∈ W ∧ u₀ i = 1 ∧ u₀ j = h ∧
          (∀ k, k ≠ i → k ≠ j → u₀ k = 0) ∧
          (∀ u ∈ W, u j = (h : F) * u i)) := by
  classical
  let nz : Finset (Fin m) := Finset.univ.filter fun i ↦ coordFun W i ≠ 0
  let cls (i : Fin m) : Finset (Fin m) := propClass W i
  have hcls_even : ∀ i ∈ nz, Even (cls i).card := fun i hi ↦
    propClass_even hodd W heven (Finset.mem_filter.mp hi).2
  have hcls_ge_two : ∀ i ∈ nz, 2 ≤ (cls i).card := by
    intro i hi
    have hmem : i ∈ cls i := (mem_propClass W).mpr ⟨(Finset.mem_filter.mp hi).2, ⟨1, by simp⟩⟩
    have hpos : 0 < (cls i).card := Finset.card_pos.mpr ⟨i, hmem⟩
    obtain ⟨k, hk⟩ := hcls_even i hi
    omega
  let classes : Finset (Finset (Fin m)) := nz.image cls
  have hdisj := propClasses_pairwiseDisjoint W nz
  have hbiUnion_sub : classes.biUnion id ⊆ nz := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨C, hC, hxC⟩
    rcases Finset.mem_image.mp hC with ⟨a, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, ((mem_propClass W).mp hxC).1⟩
  have hbiUnion_eq : classes.biUnion id = nz := by
    refine Finset.Subset.antisymm hbiUnion_sub fun x hx ↦ ?_
    exact Finset.mem_biUnion.mpr ⟨cls x, Finset.mem_image_of_mem cls hx,
      (mem_propClass W).mpr ⟨(Finset.mem_filter.mp hx).2, ⟨1, by simp⟩⟩⟩
  have hsum_cls : ∑ C ∈ classes, C.card = nz.card := by
    change ∑ C ∈ classes, (id C).card = nz.card
    rw [← Finset.card_biUnion hdisj, hbiUnion_eq]
  have htwo_classes : 2 * classes.card ≤ nz.card := by
    rw [← hsum_cls]
    calc
      2 * classes.card = ∑ _C ∈ classes, 2 := by simp [mul_comm]
      _ ≤ ∑ C ∈ classes, C.card := Finset.sum_le_sum fun C hC ↦ by
        rcases Finset.mem_image.mp hC with ⟨a, ha, rfl⟩
        exact hcls_ge_two a ha
  have hrep_ex : ∀ C ∈ classes, ∃ i ∈ nz, cls i = C := fun C hC ↦ Finset.mem_image.mp hC
  let rep : {C // C ∈ classes} → Fin m := fun C ↦ (hrep_ex C.val C.property).choose
  have hrep_spec : ∀ C : {C // C ∈ classes}, rep C ∈ nz ∧ cls (rep C) = C.val :=
    fun C ↦ (hrep_ex C.val C.property).choose_spec
  have hdim_le : Module.finrank F W ≤ classes.card :=
    finrank_le_card_propClasses W rfl rep (fun C ↦ (hrep_spec C).2)
  have hnz_le : nz.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ nz
  have hbound : 2 * Module.finrank F W ≤ m := by omega
  refine ⟨hbound, fun heq hpos ↦ ?_⟩
  have hclasses_eq : classes.card = Module.finrank F W := by omega
  have hnz_eq : nz.card = m := by omega
  have hnz_univ : nz = Finset.univ :=
    Finset.eq_univ_of_card nz (by simpa [Fintype.card_fin] using hnz_eq)
  have hcls_two : ∀ C ∈ classes, C.card = 2 := by
    intro C hC
    by_contra hne
    have hge : 2 ≤ C.card := by
      rcases Finset.mem_image.mp hC with ⟨a, ha, rfl⟩
      exact hcls_ge_two a ha
    have hgt : 3 ≤ C.card := by omega
    have hstrict : 2 * classes.card < ∑ D ∈ classes, D.card := by
      rw [← Finset.add_sum_erase _ _ hC]
      have hrest : 2 * (classes.erase C).card ≤ ∑ D ∈ classes.erase C, D.card := by
        calc
          2 * (classes.erase C).card = ∑ _D ∈ classes.erase C, 2 := by simp [mul_comm]
          _ ≤ ∑ D ∈ classes.erase C, D.card := Finset.sum_le_sum fun D hD ↦ by
            rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hD) with ⟨a, ha, rfl⟩
            exact hcls_ge_two a ha
      have herase : (classes.erase C).card + 1 = classes.card :=
        Finset.card_erase_add_one hC
      omega
    omega
  obtain ⟨C₀, hC₀⟩ : classes.Nonempty := Finset.card_pos.mp (by omega)
  let C₀sub : {C // C ∈ classes} := ⟨C₀, hC₀⟩
  let i : Fin m := rep C₀sub
  have hi_mem : i ∈ C₀ := by
    change rep C₀sub ∈ C₀sub.val
    rw [← (hrep_spec C₀sub).2]
    exact (mem_propClass W).mpr ⟨(Finset.mem_filter.mp (hrep_spec C₀sub).1).2, ⟨1, by simp⟩⟩
  have hC₀_card : C₀.card = 2 := hcls_two C₀ hC₀
  obtain ⟨j, hj_mem, hji⟩ : ∃ j ∈ C₀, j ≠ i := by
    have : (C₀.erase i).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi_mem]; omega)
    obtain ⟨j, hj⟩ := this
    exact ⟨j, Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj⟩
  have hj_cls : j ∈ cls i := by
    change j ∈ C₀sub.val at hj_mem
    rwa [(hrep_spec C₀sub).2]
  obtain ⟨_, h, hh⟩ := (mem_propClass W).mp hj_cls
  let ev : W →ₗ[F] ({C // C ∈ classes} → F) :=
    { toFun := fun w C ↦ coordFun W (rep C) w
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    ext k
    have hk : k ∈ nz := hnz_univ ▸ Finset.mem_univ k
    let C : {C // C ∈ classes} := ⟨cls k, Finset.mem_image_of_mem cls hk⟩
    have hkmem : k ∈ cls (rep C) := by
      rw [(hrep_spec C).2]
      exact (mem_propClass W).mpr ⟨(Finset.mem_filter.mp hk).2, ⟨1, by simp⟩⟩
    obtain ⟨_, c, hc⟩ := (mem_propClass W).mp hkmem
    have hzero : coordFun W (rep C) w = 0 := congrFun (LinearMap.mem_ker.mp hw) C
    have : coordFun W k w = 0 := by rw [hc]; simp [hzero]
    exact this
  have hfin_eq : Module.finrank F W = Module.finrank F ({C // C ∈ classes} → F) := by
    rw [Module.finrank_pi_fintype]
    simp [hclasses_eq]
  have hev_surj : Function.Surjective ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hev_inj
  obtain ⟨u₀, hu₀⟩ := hev_surj (Pi.single C₀sub 1)
  have hu₀_i : u₀.val i = 1 := by
    have := congrFun hu₀ C₀sub
    simpa [ev, coordFun, i] using this
  have hu₀_j : u₀.val j = h := by
    have := LinearMap.congr_fun hh u₀
    simp only [coordFun, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      hu₀_i, mul_one] at this
    exact this
  have hrel : ∀ u ∈ W, u j = (h : F) * u i := fun u hu ↦ by
    have := LinearMap.congr_fun hh ⟨u, hu⟩
    simpa [coordFun] using this
  have hu₀_zero : ∀ k, k ≠ i → k ≠ j → u₀.val k = 0 := by
    intro k hki hkj
    have hk : k ∈ nz := hnz_univ ▸ Finset.mem_univ k
    let C : {C // C ∈ classes} := ⟨cls k, Finset.mem_image_of_mem cls hk⟩
    have hCne : C ≠ C₀sub := by
      intro hCe
      have hkC₀ : k ∈ C₀ := by
        have : k ∈ C.val := (mem_propClass W).mpr ⟨(Finset.mem_filter.mp hk).2, ⟨1, by simp⟩⟩
        rwa [congrArg Subtype.val hCe] at this
      have hpair : C₀ = {i, j} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hi_mem
          · rwa [Finset.mem_singleton.mp hx']
        · rw [Finset.card_pair hji.symm, hC₀_card]
      rw [hpair] at hkC₀
      rcases Finset.mem_insert.mp hkC₀ with rfl | hk'
      · exact hki rfl
      · exact hkj (Finset.mem_singleton.mp hk')
    have hkmem : k ∈ cls (rep C) := by
      rw [(hrep_spec C).2]
      exact (mem_propClass W).mpr ⟨(Finset.mem_filter.mp hk).2, ⟨1, by simp⟩⟩
    obtain ⟨_, c, hc⟩ := (mem_propClass W).mp hkmem
    have hzero : coordFun W (rep C) u₀ = 0 := by
      have : ev u₀ C = 0 := by rw [hu₀, Pi.single_eq_of_ne hCne]
      exact this
    have : coordFun W k u₀ = 0 := by rw [hc]; simp [hzero]
    exact this
  exact ⟨i, j, h, u₀.val, hji.symm, u₀.property, hu₀_i, hu₀_j, hu₀_zero, hrel⟩

/-- The dimensions of `U` and its dot-product orthogonal complement `dotOrth U` sum to `m`. -/
private lemma finrank_add_dotOrth {F : Type*} [Field F] {m : ℕ}
    (U : Submodule F (Fin m → F)) :
    Module.finrank F U + Module.finrank F (dotOrth U) = m := by
  classical
  let Φ : (Fin m → F) →ₗ[F] Dual F U :=
    { toFun := fun v ↦
        { toFun := fun u ↦ dot u.val v
          map_add' := fun u₁ u₂ ↦ by simp [dot, add_mul, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            simp only [dot, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun v₁ v₂ ↦ by ext u; simp [dot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext u
        simp only [dot, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  have hker : LinearMap.ker Φ = dotOrth U := by
    ext v
    constructor
    · intro hv u hu
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hv) ⟨u, hu⟩
    · intro hv
      rw [LinearMap.mem_ker]
      ext u
      exact hv u.val u.property
  have hsurj : Function.Surjective Φ := by
    intro ψ
    obtain ⟨ψ', hψ'⟩ := LinearMap.exists_extend ψ
    refine ⟨fun i ↦ ψ' (Pi.single i 1), ?_⟩
    ext u
    simp only [Φ, dot, LinearMap.coe_mk, AddHom.coe_mk]
    have hu : u.val = ∑ i : Fin m, u.val i • Pi.single i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hcomp := LinearMap.congr_fun hψ' u
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hcomp
    rw [← hcomp]
    conv_rhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hrt := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
      Module.finrank_pi_fintype] at hrt
  simpa using hrt

/-- **Main linear-algebraic obstruction from Section 6 of Note 0008:**
Over any finite field `F` of odd order and any subgroup `H ≤ Fˣ` not containing `-1`,
there is no `m ≥ 1` and no subspace `U ≤ Fᵐ` such that every vector in `U` and every
vector in `U⊥` has an even number of coordinates in `H`. -/
theorem no_orthogonal_coset_parity_pair {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {m : ℕ} (hm : 1 ≤ m)
    {H : Subgroup Fˣ} [DecidablePred (· ∈ H)] (hneg : (-1 : Fˣ) ∉ H)
    (U : Submodule F (Fin m → F))
    (hU : ∀ u ∈ U, Even (cosetCount H u))
    (hV : ∀ v ∈ dotOrth U, Even (cosetCount H v)) : False := by
  have hU_supp : ∀ u ∈ U, Even (suppCard u) :=
    fun u hu ↦ even_suppCard_of_even_cosetCount hneg hU hu
  have hV_supp : ∀ v ∈ dotOrth U, Even (suppCard v) :=
    fun v hv ↦ even_suppCard_of_even_cosetCount hneg hV hv
  obtain ⟨hU_le, hU_eq⟩ := even_support_dim_bound hodd U hU_supp
  obtain ⟨hV_le, _⟩ := even_support_dim_bound hodd (dotOrth U) hV_supp
  have hsum := finrank_add_dotOrth U
  have hU_exact : 2 * Module.finrank F U = m := by omega
  have hU_pos : 1 ≤ Module.finrank F U := by omega
  obtain ⟨i, j, h, u₀, hij, hu₀U, hu₀i, hu₀j, hu₀zero, hrel⟩ := hU_eq hU_exact hU_pos
  have hhH : h ∈ H := by
    have hev := hU u₀ hu₀U
    by_contra hnot
    have hfilt : (Finset.univ.filter fun k : Fin m ↦ ∃ g : Fˣ, g ∈ H ∧ (g : F) = u₀ k) = {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨g, hgH, hgk⟩
        by_contra hki
        by_cases hkj : k = j
        · subst hkj
          have : g = h := Units.ext (hgk.trans hu₀j)
          exact hnot (this ▸ hgH)
        · have : (g : F) = 0 := hgk.trans (hu₀zero k hki hkj)
          exact g.ne_zero this
      · rintro rfl
        exact ⟨1, H.one_mem, by simp [hu₀i]⟩
    rw [cosetCount, hfilt, Finset.card_singleton] at hev
    exact absurd hev (by decide)
  let v₀ : Fin m → F := fun k ↦ if k = i then 1 else if k = j then -(h⁻¹ : Fˣ) else 0
  have hv₀V : v₀ ∈ dotOrth U := by
    intro u hu
    simp only [dot]
    have hsum_ij : ∑ k : Fin m, u k * v₀ k = u i * v₀ i + u j * v₀ j := by
      rw [← Finset.sum_subset (s₁ := {i, j}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hij]
      · intro k _ hk
        have hki : k ≠ i := fun h1 ↦ hk (h1 ▸ Finset.mem_insert_self i {j})
        have hkj : k ≠ j := fun h1 ↦
          hk (h1 ▸ Finset.mem_insert_of_mem (h1 ▸ Finset.mem_singleton_self j))
        simp [v₀, hki, hkj]
    rw [hsum_ij, hrel u hu]
    simp only [v₀, ↓reduceIte, mul_one, hij.symm, mul_neg]
    rw [mul_comm (h : F), mul_assoc]
    simp
  have hneghH : (-h⁻¹ : Fˣ) ∈ H := by
    have hev := hV v₀ hv₀V
    by_contra hnot
    have hfilt : (Finset.univ.filter fun k : Fin m ↦ ∃ g : Fˣ, g ∈ H ∧ (g : F) = v₀ k) = {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨g, hgH, hgk⟩
        by_contra hki
        by_cases hkj : k = j
        · subst hkj
          have : g = -h⁻¹ := Units.ext (by simpa [v₀, hij.symm] using hgk)
          exact hnot (this ▸ hgH)
        · simp [v₀, hki, hkj] at hgk
      · rintro rfl
        exact ⟨1, H.one_mem, by simp [v₀]⟩
    rw [cosetCount, hfilt, Finset.card_singleton] at hev
    exact absurd hev (by decide)
  have hmul : (-h⁻¹ : Fˣ) * h ∈ H := H.mul_mem hneghH hhH
  have hneg_eq : (-h⁻¹ : Fˣ) * h = (-1 : Fˣ) := by ext; simp
  exact hneg (hneg_eq ▸ hmul)

end LinearAlgebraObstruction

end LittleGrasshopper.Concordance
