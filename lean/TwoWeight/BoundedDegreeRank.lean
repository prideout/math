/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Hypergraph123
import TwoWeight.BoundedDegreeProb

/-!
# Difference matrices of incidence matrices

The edges `F f` of a hypergraph are finsets of vertices. For a set `R` of vertices, the
*difference matrix* has a row for each pair `(u, v)` of vertices of `R` and a column for each
edge `f`, with entry `1_{u ∈ f} - 1_{v ∈ f}`. Its rank is `rk F R`.

Every edge gets one of two labels at random. The event `bad F a b R` that all vertex sums on `R`
are equal is a linear condition on the labels of the columns.

* `card_bad_inter_fiber_le_one`: once the labels outside a set of independent columns are
  fixed, at most one completion is bad.
* `injOn_filter_pivots`: in a twin-free hypergraph, the rows of an edge stay distinct on a set
  of columns spanning the column space.
* `exists_shrink`: deleting the rows that meet a column on a proper nonempty subset lowers the
  rank, so a few deletions leave a set of rows on which every separating column is heavy.
-/

open Finset Module Submodule

namespace LittleGrasshopper.TwoWeight.Bounded

open Hypergraph123

variable {α E : Type} [DecidableEq α] [Fintype E] (F : E → Finset α)

/-- The column of the difference matrix of `R` for the edge `f`. -/
noncomputable def col (R : Finset α) (f : E) : α × α → ℝ := fun p ↦
  if p.1 ∈ R ∧ p.2 ∈ R then (if p.1 ∈ F f then 1 else 0) - (if p.2 ∈ F f then 1 else 0) else 0

/-- The rank of the difference matrix of `R`. -/
noncomputable def rk (R : Finset α) : ℕ := finrank ℝ (span ℝ (Set.range (col F R)))

/-- The edges that meet a proper nonempty subset of `R`. -/
def sep (R : Finset α) : Finset E :=
  univ.filter fun f ↦ ∃ u ∈ R, ∃ v ∈ R, u ∈ F f ∧ v ∉ F f

/-- The label of `f` is `b f` or `a f` according to the coin `ω f`. -/
def lab (a b : E → ℝ) (ω : E → Bool) (f : E) : ℝ := if ω f then b f else a f

/-- The labelings under which all vertex sums on `R` are equal. -/
noncomputable def bad [DecidableEq E] (a b : E → ℝ) (R : Finset α) : Finset (E → Bool) :=
  univ.filter fun ω ↦ ∀ u ∈ R, ∀ v ∈ R,
    incidentSum F (lab a b ω) u = incidentSum F (lab a b ω) v

variable {F}

theorem col_eq_zero_of_notMem_sep {R : Finset α} {f : E} (hf : f ∉ sep F R) :
    col F R f = 0 := by
  funext p
  simp only [sep, mem_filter, mem_univ, true_and, not_exists, not_and] at hf
  by_cases h : p.1 ∈ R ∧ p.2 ∈ R
  · have : p.1 ∈ F f ↔ p.2 ∈ F f :=
      ⟨fun h1 ↦ by_contra fun h2 ↦ hf _ h.1 _ h.2 h1 h2,
        fun h2 ↦ by_contra fun h1 ↦ hf _ h.2 _ h.1 h2 h1⟩
    simp [col, h, this]
  · simp [col, h]

theorem mem_sep_of_col_ne_zero {R : Finset α} {f : E} (hf : col F R f ≠ 0) :
    f ∈ sep F R := by
  by_contra h
  exact hf (col_eq_zero_of_notMem_sep h)

theorem sub_incidentSum (R : Finset α) (x : E → ℝ) {u v : α} (hu : u ∈ R) (hv : v ∈ R) :
    incidentSum F x u - incidentSum F x v = ∑ f, x f * col F R f (u, v) := by
  simp only [incidentSum, col, hu, hv, and_self, ite_true, ← sum_sub_distrib]
  refine sum_congr rfl fun f _ ↦ ?_
  split_ifs <;> ring

theorem mem_bad [DecidableEq E] {a b : E → ℝ} {R : Finset α} {ω : E → Bool} :
    ω ∈ bad F a b R ↔ ∀ u ∈ R, ∀ v ∈ R, ∑ f, lab a b ω f * col F R f (u, v) = 0 := by
  simp only [bad, mem_filter, mem_univ, true_and]
  refine forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ ?_
  rw [← sub_incidentSum R _ hu hv, sub_eq_zero]

/-- The event `bad F a b R` only depends on the labels of the edges separating `R`. -/
theorem dependsOn_bad [DecidableEq E] (a b : E → ℝ) (R : Finset α) :
    DependsOn (bad F a b R) (sep F R) := by
  intro ω ω' h
  simp only [mem_bad]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_
  rw [sum_congr rfl fun f _ ↦ ?_]
  by_cases hf : f ∈ sep F R
  · simp only [lab, h f hf]
  · simp [col_eq_zero_of_notMem_sep hf]

/-- Once the labels outside a set `P` of independent columns are fixed, at most one completion
makes all vertex sums on `R` equal. -/
theorem card_bad_inter_fiber_le_one [DecidableEq E] {a b : E → ℝ} (hab : ∀ f, a f ≠ b f)
    {R : Finset α} {P : Finset E} (hP : LinearIndepOn ℝ (col F R) (P : Set E))
    (ω : E → Bool) : #(bad F a b R ∩ fiber P ω) ≤ 1 := by
  refine card_le_one.mpr fun ω₁ h₁ ω₂ h₂ ↦ ?_
  obtain ⟨hb₁, hf₁⟩ := mem_inter.mp h₁
  obtain ⟨hb₂, hf₂⟩ := mem_inter.mp h₂
  rw [mem_fiber] at hf₁ hf₂
  have hoff : ∀ f ∉ P, ω₁ f = ω₂ f := fun f hf ↦ (hf₁ f hf).trans (hf₂ f hf).symm
  set g : E → ℝ := fun f ↦ lab a b ω₁ f - lab a b ω₂ f
  have hsum : ∑ f ∈ P, g f • col F R f = 0 := by
    rw [sum_subset (subset_univ P) fun f _ hf ↦ by simp [g, lab, hoff f hf]]
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g, sub_mul,
      sum_sub_distrib]
    by_cases hp : p.1 ∈ R ∧ p.2 ∈ R
    · rw [mem_bad.mp hb₁ _ hp.1 _ hp.2, mem_bad.mp hb₂ _ hp.1 _ hp.2, sub_zero]
    · simp [col, hp]
  have hg := linearIndepOn_finset_iff.mp hP g hsum
  funext f
  by_cases hf : f ∈ P
  · have := sub_eq_zero.mp (hg f hf)
    cases h1 : ω₁ f <;> cases h2 : ω₂ f <;> simp only [lab, h1, h2] at this <;>
      first | rfl | exact absurd this (hab f) | exact absurd this.symm (hab f)
  · exact hoff f hf

/-- The restriction of a vector on pairs to the pairs of vertices of `R`. -/
noncomputable def restrict (R : Finset α) : (α × α → ℝ) →ₗ[ℝ] (α × α → ℝ) where
  toFun g p := if p.1 ∈ R ∧ p.2 ∈ R then g p else 0
  map_add' g h := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c g := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

omit [Fintype E] in
theorem restrict_col {R R' : Finset α} (h : R' ⊆ R) (f : E) :
    restrict R' (col F R f) = col F R' f := by
  funext p
  simp only [restrict, LinearMap.coe_mk, AddHom.coe_mk, col]
  split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h h1.1, h h1.2⟩ h2

omit [Fintype E] in
theorem span_col_eq_map {R R' : Finset α} (h : R' ⊆ R) :
    span ℝ (Set.range (col F R')) = (span ℝ (Set.range (col F R))).map (restrict R') := by
  rw [map_span, ← Set.range_comp]
  congr 2
  funext f
  exact (restrict_col h f).symm

omit [Fintype E] in
/-- A spanning set of independent columns. -/
theorem exists_pivots [Finite E] (R : Finset α) :
    ∃ P : Finset E, LinearIndepOn ℝ (col F R) (P : Set E) ∧ #P = rk F R ∧
      ∀ f, col F R f ∈ span ℝ (col F R '' P) := by
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension (K := ℝ) (v := col F R)
    (linearIndepOn_empty ℝ _) (Set.empty_subset Set.univ)
  set P := (Set.toFinite b).toFinset
  have hPb : (P : Set E) = b := Set.Finite.coe_toFinset _
  have hspan' : ∀ f, col F R f ∈ span ℝ (col F R '' P) := by
    intro f
    rw [hPb]
    exact hspan ⟨f, Set.mem_univ f, rfl⟩
  refine ⟨P, hPb ▸ hli, ?_, hspan'⟩
  have heq : span ℝ (Set.range (col F R)) = span ℝ (col F R '' P) := by
    refine le_antisymm (span_le.mpr ?_) (span_mono (Set.image_subset_range _ _))
    rintro _ ⟨f, rfl⟩
    exact hspan' f
  rw [rk, heq, Set.image_eq_range]
  rw [← hPb] at hli
  rw [finrank_span_eq_card hli]
  simp

variable [Finite α]

omit [Fintype E] in
theorem rk_le_of_subset {R R' : Finset α} (h : R' ⊆ R) : rk F R' ≤ rk F R := by
  rw [rk, rk, span_col_eq_map h]
  exact finrank_map_le _ _

/-- Deleting the rows that meet a separating column strictly lowers the rank. -/
theorem rk_filter_lt {R : Finset α} {f : E} (hf : f ∈ sep F R) :
    rk F (R.filter (· ∉ F f)) < rk F R := by
  set R' := R.filter (· ∉ F f)
  set S := span ℝ (Set.range (col F R))
  set φ := (restrict R').domRestrict S
  have hrange : LinearMap.range φ = S.map (restrict R') := LinearMap.range_domRestrict _ _
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange] at hdim
  have hker : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    have hmem : (⟨col F R f, subset_span ⟨f, rfl⟩⟩ : S) ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker]
      change restrict R' (col F R f) = 0
      funext p
      simp only [restrict, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, col, R', mem_filter]
      split_ifs with h1 h2 <;> simp_all
    rw [hbot, mem_bot] at hmem
    obtain ⟨u, hu, v, hv, huf, hvf⟩ := (mem_filter.mp hf).2
    have := congrFun (congrArg Subtype.val hmem) (u, v)
    simp [col, hu, hv, huf, hvf] at this
  have hpos : 0 < finrank ℝ (LinearMap.ker φ) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact hker
  have h1 : rk F R' = finrank ℝ (S.map (restrict R')) := by
    rw [rk, span_col_eq_map (filter_subset _ R)]
  have h2 : rk F R = finrank ℝ S := rfl
  omega

omit [Fintype E] [Finite α] in
/-- In a twin-free hypergraph, the rows of an edge stay distinct on a set of columns spanning
the column space. -/
theorem injOn_filter_pivots {R : Finset α} {e : E} (hR : R ⊆ F e)
    (htwin : ∀ u ∈ F e, ∀ v ∈ F e, (∀ f, u ∈ F f ↔ v ∈ F f) → u = v) {P : Finset E}
    (hspan : ∀ f, col F R f ∈ span ℝ (col F R '' P)) :
    Set.InjOn (fun u ↦ P.filter (u ∈ F ·)) R := by
  intro u hu v hv huv
  have hu' : u ∈ R := hu
  have hv' : v ∈ R := hv
  have hP : ∀ f ∈ P, (u ∈ F f ↔ v ∈ F f) := by
    intro f hf
    have := congrArg (f ∈ ·) huv
    simpa [hf] using this
  set φ : (α × α → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (u, v)
  have hcol : ∀ f, φ (col F R f) = (if u ∈ F f then 1 else 0) - (if v ∈ F f then 1 else 0) := by
    intro f
    simp [φ, col, hu', hv']
  have hle : span ℝ (col F R '' P) ≤ LinearMap.ker φ := by
    refine span_le.mpr ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, hcol]
    have h3 := hP f hf
    by_cases h1 : u ∈ F f <;> by_cases h2 : v ∈ F f <;> simp [h1, h2] at h3 ⊢
  refine htwin u (hR hu') v (hR hv') fun f ↦ ?_
  have := LinearMap.mem_ker.mp (hle (hspan f))
  rw [hcol] at this
  by_cases h1 : u ∈ F f <;> by_cases h2 : v ∈ F f <;> simp_all

/-- A shrinking step: if some separating column has few ones, delete the rows containing them.
After the last step, every separating column has many ones, and the total number of deleted rows
is controlled by the drop in rank. -/
theorem exists_shrink (A B : ℕ) (R : Finset α) :
    ∃ U ⊆ R, A * #R + B * rk F U ≤ A * #U + B * rk F R ∧ rk F U ≤ rk F R ∧
      ∀ f ∈ sep F U, B < A * #(U.filter (· ∈ F f)) := by
  induction R using Finset.strongInduction with
  | H R ih =>
  by_cases hstop : ∀ f ∈ sep F R, B < A * #(R.filter (· ∈ F f))
  · exact ⟨R, subset_rfl, le_rfl, le_rfl, hstop⟩
  push Not at hstop
  obtain ⟨f, hf, hsmall⟩ := hstop
  set R' := R.filter (· ∉ F f)
  have hcard : #R' + #(R.filter (· ∈ F f)) = #R := by
    rw [add_comm]; exact card_filter_add_card_filter_not _
  have hnonempty : (R.filter (· ∈ F f)).Nonempty := by
    obtain ⟨u, hu, -, -, huf, -⟩ := (mem_filter.mp hf).2
    exact ⟨u, mem_filter.mpr ⟨hu, huf⟩⟩
  have hss : R' ⊂ R := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun h ↦ ?_⟩
    have := card_pos.mpr hnonempty
    rw [h] at hcard
    omega
  obtain ⟨U, hU, h1, h2, h3⟩ := ih R' hss
  have hlt := rk_filter_lt hf
  refine ⟨U, hU.trans (filter_subset _ _), ?_, h2.trans hlt.le, h3⟩
  have : A * #R = A * #R' + A * #(R.filter (· ∈ F f)) := by rw [← mul_add, hcard]
  nlinarith

end LittleGrasshopper.TwoWeight.Bounded
