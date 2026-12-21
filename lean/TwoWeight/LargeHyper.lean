/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.Basic
import TwoWeight.LargeBinom
import TwoWeight.LargeClosure

/-!
# Candidate edges

Every edge gets the label `2` or `1`, according to a bit. With such labels, the sum at a vertex
`v` lies between `deg v` and `2 deg v`, so an edge can only be monochromatic if it is a
*candidate*: for some `t ≥ 1`, all its vertices have degrees between `t + 1` and `4 t`
(`cand_of_mono`). The least such `t` is the `size` of the edge.

* `sum_inv_size_le`: for every edge `f`, the inverse sizes of the candidates meeting `f` sum to at
  most `4 r`.
* `card_cand_le` and `card_meet_le`: the resulting counts of candidates meeting `f`, and of edges
  meeting a candidate.
-/

open Finset

namespace LittleGrasshopper.TwoWeight.Large

open Hypergraph123

variable {α : Type} [Fintype α] (H : Hypergraph α)

omit [Fintype α] in
/-- The label of an edge: `2` if its bit is set, and `1` otherwise. -/
noncomputable def lab (ω : H.edgeSet → Bool) (e : H.edgeSet) : ℝ := if ω e = true then 2 else 1

omit [Fintype α] in
theorem lab_eq (ω : H.edgeSet → Bool) (e : H.edgeSet) : lab H ω e = 1 ∨ lab H ω e = 2 := by
  unfold lab; split_ifs <;> simp

open scoped Classical in
/-- The vertices of an edge. -/
noncomputable def vs (e : H.edgeSet) : Finset α := univ.filter fun v ↦ v ∈ e.val

open scoped Classical in
theorem mem_vs {e : H.edgeSet} {v : α} : v ∈ vs H e ↔ v ∈ e.val := by simp [vs]

open scoped Classical in
theorem card_vs {r : ℕ} (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (e : H.edgeSet) : #(vs H e) = r := by
  rw [← hr e.val e.property, Set.ncard_eq_toFinset_card']
  congr 1
  ext v
  simp [vs]

open scoped Classical in
/-- The edges through a vertex. -/
noncomputable def star (v : α) : Finset H.edgeSet := univ.filter fun f ↦ v ∈ f.val

open scoped Classical in
theorem mem_star {v : α} {f : H.edgeSet} : f ∈ star H v ↔ v ∈ f.val := by simp [star]

/-- The degree of a vertex. -/
noncomputable def deg (v : α) : ℕ := #(star H v)

open scoped Classical in
theorem color_lab (ω : H.edgeSet → Bool) (v : α) :
    color H (lab H ω) v = deg H v + #((star H v).filter fun f ↦ ω f = true) := by
  have h1 : color H (lab H ω) v = ∑ f ∈ star H v, lab H ω f := by
    unfold color star
    rw [sum_filter]
  have h2 : ∀ f ∈ star H v, lab H ω f = 1 + if ω f = true then 1 else 0 := by
    intro f _; unfold lab; split_ifs <;> norm_num
  rw [h1, sum_congr rfl h2, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_filter,
    sum_const, nsmul_eq_mul, mul_one, deg]

open scoped Classical in
theorem deg_le_color (ω : H.edgeSet → Bool) (v : α) :
    (deg H v : ℝ) ≤ color H (lab H ω) v := by
  rw [color_lab]
  have : (0 : ℝ) ≤ #((star H v).filter fun f ↦ ω f = true) := Nat.cast_nonneg _
  linarith

open scoped Classical in
theorem color_le (ω : H.edgeSet → Bool) (v : α) :
    color H (lab H ω) v ≤ 2 * deg H v := by
  rw [color_lab]
  have : (#((star H v).filter fun f ↦ ω f = true) : ℝ) ≤ deg H v :=
    Nat.cast_le.mpr (card_filter_le _ _)
  linarith

/-- All vertex sums on `e` agree. -/
def Mono (ω : H.edgeSet → Bool) (e : H.edgeSet) : Prop :=
  ∀ u ∈ e.val, ∀ v ∈ e.val, color H (lab H ω) u = color H (lab H ω) v

/-- `e` is a candidate of size at most `t`. -/
def IsCand (e : H.edgeSet) (t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ v ∈ e.val, t + 1 ≤ deg H v ∧ deg H v ≤ 4 * t

open scoped Classical in
/-- A monochromatic edge that meets another edge is a candidate. -/
theorem cand_of_mono {e : H.edgeSet} (hne : e.val.Nonempty)
    (hni : ∃ f : H.edgeSet, f ≠ e ∧ ∃ u, u ∈ e.val ∧ u ∈ f.val) {ω : H.edgeSet → Bool}
    (h : Mono H ω e) : ∃ t, IsCand H e t := by
  have hvs : (vs H e).Nonempty := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, (mem_vs H).mpr hv⟩
  obtain ⟨v₀, hv₀, hmin⟩ := exists_min_image (vs H e) (deg H) hvs
  have hv₀e := (mem_vs H).mp hv₀
  have hub : ∀ v ∈ e.val, deg H v ≤ 2 * deg H v₀ := by
    intro v hv
    have h1 := deg_le_color H ω v
    rw [h v hv v₀ hv₀e] at h1
    exact_mod_cast h1.trans (color_le H ω v₀)
  have h2 : 2 ≤ deg H v₀ := by
    by_contra hlt
    have hstar : star H v₀ = {e} := by
      have he : e ∈ star H v₀ := (mem_star H).mpr hv₀e
      have h1 : #(star H v₀) ≤ 1 := by unfold deg at hlt; omega
      exact eq_singleton_iff_unique_mem.mpr ⟨he, fun f hf ↦ card_le_one.mp h1 f hf e he⟩
    obtain ⟨f, hfe, u, hue, huf⟩ := hni
    have hc1 : color H (lab H ω) v₀ = lab H ω e := by
      unfold color
      rw [← sum_filter]
      change ∑ f ∈ star H v₀, lab H ω f = _
      rw [hstar, sum_singleton]
    have hc2 : lab H ω e + 1 ≤ color H (lab H ω) u := by
      unfold color
      rw [← sum_filter]
      change _ ≤ ∑ f ∈ star H u, lab H ω f
      have hsub : ({e, f} : Finset H.edgeSet) ⊆ star H u := by
        intro g hg
        rcases mem_insert.mp hg with rfl | hg
        · exact (mem_star H).mpr hue
        · rw [mem_singleton.mp hg]; exact (mem_star H).mpr huf
      have hnn : ∀ g ∈ star H u, 0 ≤ lab H ω g := fun g _ ↦ by
        rcases lab_eq H ω g with h | h <;> (rw [h]; norm_num)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun g hg _ ↦ hnn g hg)
      rw [sum_pair hfe.symm]
      rcases lab_eq H ω f with h | h <;> linarith
    have := h v₀ hv₀e u hue
    linarith
  refine ⟨deg H v₀ - 1, by omega, fun v hv ↦ ⟨?_, ?_⟩⟩
  · have := hmin v ((mem_vs H).mpr hv); omega
  · have := hub v hv; omega

open scoped Classical in
/-- The size of a candidate, and `0` for other edges. -/
noncomputable def size (e : H.edgeSet) : ℕ :=
  if h : ∃ t, IsCand H e t then Nat.find h else 0

open scoped Classical in
/-- The candidates. -/
noncomputable def cands : Finset H.edgeSet := univ.filter fun e ↦ ∃ t, IsCand H e t

theorem mem_cands {e : H.edgeSet} : e ∈ cands H ↔ ∃ t, IsCand H e t := by simp [cands]

open scoped Classical in
theorem size_spec {e : H.edgeSet} (he : e ∈ cands H) : IsCand H e (size H e) := by
  have h := (mem_filter.mp he).2
  unfold size
  rw [dite_eq_left h]
  exact Nat.find_spec h

theorem one_le_size {e : H.edgeSet} (he : e ∈ cands H) : 1 ≤ size H e := (size_spec H he).1

theorem size_lt_deg {e : H.edgeSet} (he : e ∈ cands H) {v : α} (hv : v ∈ e.val) :
    size H e + 1 ≤ deg H v := ((size_spec H he).2 v hv).1

theorem deg_le_size {e : H.edgeSet} (he : e ∈ cands H) {v : α} (hv : v ∈ e.val) :
    deg H v ≤ 4 * size H e := ((size_spec H he).2 v hv).2

open scoped Classical in
/-- The edges meeting `g`. -/
noncomputable def meet (g : H.edgeSet) : Finset H.edgeSet :=
  univ.filter fun f ↦ ∃ v, v ∈ f.val ∧ v ∈ g.val

open scoped Classical in
theorem mem_meet {f g : H.edgeSet} : f ∈ meet H g ↔ ∃ v, v ∈ f.val ∧ v ∈ g.val := by
  simp [meet]

open scoped Classical in
/-- The inverse sizes of the candidates meeting `f` sum to at most `4 r`. -/
theorem sum_inv_size_le {r : ℕ} (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (f : H.edgeSet) :
    ∑ g ∈ cands H with f ∈ meet H g, (1 : ℝ) / size H g ≤ 4 * r := by
  set A := (cands H).filter fun g ↦ f ∈ meet H g
  have hnn : ∀ g, (0 : ℝ) ≤ 1 / size H g := fun g ↦ by positivity
  have h1 : ∑ g ∈ A, (1 : ℝ) / size H g ≤ ∑ v ∈ vs H f, ∑ g ∈ A,
      if v ∈ g.val then (1 : ℝ) / size H g else 0 := by
    rw [sum_comm]
    refine sum_le_sum fun g hg ↦ ?_
    obtain ⟨v, hvf, hvg⟩ := (mem_meet H).mp (mem_filter.mp hg).2
    refine le_trans ?_ (single_le_sum (f := fun v ↦ if v ∈ g.val then (1 : ℝ) / size H g else 0)
      (fun v _ ↦ by split_ifs <;> [exact hnn g; rfl]) ((mem_vs H).mpr hvf))
    simp [hvg]
  refine h1.trans ?_
  have h2 : ∀ v ∈ vs H f, (∑ g ∈ A, if v ∈ g.val then (1 : ℝ) / size H g else 0) ≤ 4 := by
    intro v _
    rw [← sum_filter]
    have hle : ∀ g ∈ A.filter (fun g ↦ v ∈ g.val), (1 : ℝ) / size H g ≤ 4 / deg H v := by
      intro g hg
      obtain ⟨hgA, hvg⟩ := mem_filter.mp hg
      have hgC := (mem_filter.mp hgA).1
      have h1 := deg_le_size H hgC hvg
      have h2 : 0 < size H g := one_le_size H hgC
      have h3 : 0 < deg H v := by have := size_lt_deg H hgC hvg; omega
      rw [div_le_div_iff₀ (by exact_mod_cast h2) (by exact_mod_cast h3)]
      exact_mod_cast (by linarith : 1 * deg H v ≤ 4 * size H g)
    refine (sum_le_sum hle).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard : #(A.filter fun g ↦ v ∈ g.val) ≤ deg H v :=
      card_le_card fun g hg ↦ (mem_star H).mpr (mem_filter.mp hg).2
    rcases Nat.eq_zero_or_pos (deg H v) with h0 | h0
    · rw [h0] at hcard ⊢
      simp [Nat.le_zero.mp hcard]
    · have h0' : (0 : ℝ) < deg H v := by exact_mod_cast h0
      have hc : (#(A.filter fun g ↦ v ∈ g.val) : ℝ) ≤ deg H v := by exact_mod_cast hcard
      calc (#(A.filter fun g ↦ v ∈ g.val) : ℝ) * (4 / deg H v) ≤ deg H v * (4 / deg H v) := by
            gcongr
        _ = 4 := by field_simp
  refine (sum_le_sum h2).trans ?_
  rw [sum_const, nsmul_eq_mul, card_vs H hr f]
  linarith

open scoped Classical in
/-- At most `4 r τ` candidates of size at most `τ` meet `f`. -/
theorem card_cand_le {r : ℕ} (hr : ∀ e ∈ H.edgeSet, e.ncard = r) (f : H.edgeSet) (τ : ℕ) :
    #((cands H).filter fun g ↦ f ∈ meet H g ∧ size H g ≤ τ) ≤ 4 * r * τ := by
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · have : (cands H).filter (fun g ↦ f ∈ meet H g ∧ size H g ≤ 0) = ∅ := by
      refine filter_eq_empty_iff.mpr fun g hg h ↦ ?_
      have := one_le_size H hg
      omega
    rw [this, card_empty, mul_zero]
  have hτ' : (0 : ℝ) < τ := by exact_mod_cast hτ
  have h1 : (#((cands H).filter fun g ↦ f ∈ meet H g ∧ size H g ≤ τ) : ℝ) * (1 / τ) ≤
      4 * r := by
    calc (#((cands H).filter fun g ↦ f ∈ meet H g ∧ size H g ≤ τ) : ℝ) * (1 / τ)
        = ∑ _g ∈ (cands H).filter fun g ↦ f ∈ meet H g ∧ size H g ≤ τ, (1 : ℝ) / τ := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ (cands H).filter fun g ↦ f ∈ meet H g ∧ size H g ≤ τ, (1 : ℝ) / size H g := by
          refine sum_le_sum fun g hg ↦ ?_
          obtain ⟨hgC, _, hgτ⟩ := mem_filter.mp hg
          exact one_div_le_one_div_of_le (by exact_mod_cast one_le_size H hgC)
            (by exact_mod_cast hgτ)
      _ ≤ ∑ g ∈ cands H with f ∈ meet H g, (1 : ℝ) / size H g := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ ↦ by positivity
          exact fun g hg ↦ mem_filter.mpr ⟨(mem_filter.mp hg).1, (mem_filter.mp hg).2.1⟩
      _ ≤ 4 * r := sum_inv_size_le H hr f
  rw [mul_one_div, div_le_iff₀ hτ'] at h1
  exact_mod_cast h1

open scoped Classical in
/-- A candidate `g` meets at most `4 r · size g` edges. -/
theorem card_meet_le {r : ℕ} (hr : ∀ e ∈ H.edgeSet, e.ncard = r) {g : H.edgeSet}
    (hg : g ∈ cands H) : #(meet H g) ≤ 4 * r * size H g := by
  have hsub : meet H g ⊆ (vs H g).biUnion (star H) := by
    intro f hf
    obtain ⟨v, hvf, hvg⟩ := (mem_meet H).mp hf
    exact mem_biUnion.mpr ⟨v, (mem_vs H).mpr hvg, (mem_star H).mpr hvf⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ v ∈ vs H g, #(star H v) ≤ ∑ _v ∈ vs H g, 4 * size H g :=
        sum_le_sum fun v hv ↦ deg_le_size H hg ((mem_vs H).mp hv)
    _ = 4 * r * size H g := by rw [sum_const, smul_eq_mul, card_vs H hr g]; ring

open scoped Classical in
/-- The bad event of an edge: it is monochromatic. -/
noncomputable def monoEvent (e : H.edgeSet) : Finset (H.edgeSet → Bool) :=
  univ.filter fun ω ↦ Mono H ω e

open scoped Classical in
theorem mem_monoEvent {e : H.edgeSet} {ω : H.edgeSet → Bool} :
    ω ∈ monoEvent H e ↔ Mono H ω e := by simp [monoEvent]

open scoped Classical in
theorem monoEvent_dep (e : H.edgeSet) {ω ω' : H.edgeSet → Bool}
    (h : ∀ i ∈ meet H e, ω i = ω' i) : ω ∈ monoEvent H e ↔ ω' ∈ monoEvent H e := by
  have key : ∀ v ∈ e.val, color H (lab H ω) v = color H (lab H ω') v := by
    intro v hv
    have : (star H v).filter (fun f ↦ ω f = true) = (star H v).filter (fun f ↦ ω' f = true) :=
      filter_congr fun f hf ↦ by rw [h f ((mem_meet H).mpr ⟨v, (mem_star H).mp hf, hv⟩)]
    rw [color_lab, color_lab, this]
  rw [mem_monoEvent, mem_monoEvent]
  refine forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ ?_
  rw [key u hu, key v hv]

end LittleGrasshopper.TwoWeight.Large
