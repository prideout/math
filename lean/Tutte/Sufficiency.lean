/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Tutte.Necessity
import Mathlib.Tactic.IntervalCases

/-!
# Lemma 4 (Series contraction) and the converse of Lemma 3

A cycle matroid that touches `n ≥ 4` vertices, with at least `2n - 5` edges, at least `n - 4`
disjoint series pairs and a circuit of size at least `6`, has a circuit of size exactly `6`
(`sufficiency`). Connectivity is not needed.

Choose `n - 4` disjoint series pairs `{e π, f π}` and let `F` be the set of first edges. The
graph `(V, F)` is a forest whose components meet the touched vertices in at most four classes
(`exists_pairs`), so `φ : V → Fin 4` labels the classes. Instead of contracting `F`, the proof
works with the edge sets that avoid `F`:

- for an even set `D`, the set `D \ F` crosses every class an even number of times
  (`Pairs.qeven_sdiff`);
- conversely such a set `D'` lifts to the even set `lift D' = D' ∪ {e π : f π ∈ D'}`, found
  as a `T`-join in `F` (`tjoin`, `Pairs.lift_even`);
- so circuits correspond to minimal such sets (`Pairs.qmin_of_circuit`,
  `Pairs.circuit_of_qmin`), and a circuit's size is the weight of its image when `f π` has
  weight `2` (`Pairs.card_lift`).

The images in `Fin 4` of the edges off `F` form the weighted multigraph of Lemma 4, and
`four_vertex_weight_six` (Lemma 5) finishes the proof.
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

open Finset SimpleGraph
open scoped symmDiff

variable {V : Type} [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)}

/-! ### Parity -/

omit [Fintype V] [DecidableEq V] in
theorem even_sum_iff_card (S : Finset V) (g : V → ℕ) :
    Even (∑ v ∈ S, g v) ↔ Even #(S.filter fun v ↦ ¬Even (g v)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, filter_insert]
    by_cases h : Even (g a)
    · simp only [h, not_true_eq_false, ↓reduceIte, Nat.even_add, ih, true_iff]
    · simp only [h, not_false_eq_true, ↓reduceIte, Nat.even_add, ih, false_iff]
      rw [card_insert_of_notMem (by simp [ha]), Nat.even_add_one]

omit [Fintype V] in
theorem sum_deg_eq_cut (S : Finset V) (D : Finset (Sym2 V)) :
    ∑ v ∈ S, deg D v = #(D.filter fun e ↦ #(S.filter (· ∈ e)) = 1) +
      2 * #(D.filter fun e ↦ #(S.filter (· ∈ e)) = 2) := by
  rw [sum_deg, card_filter, card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  have := card_filter_mem_le_two S e
  generalize #(S.filter (· ∈ e)) = k at this ⊢
  interval_cases k <;> simp

omit [Fintype V] in
/-- A `T`-join: if every class of `φ` meets `T` evenly and the vertices of a class are joined
by paths in `F`, then some `X ⊆ F` has odd degree exactly on `T`. -/
theorem tjoin {F : Finset (Sym2 V)} {φ : V → Fin 4} {Sv : Finset V}
    (hreach : ∀ u ∈ Sv, ∀ v ∈ Sv, φ u = φ v → (gr F).Reachable u v) (T : Finset V) :
    T ⊆ Sv → (∀ c, Even #(T.filter (φ · = c))) → ∃ X ⊆ F, ∀ v, ¬Even (deg X v) ↔ v ∈ T := by
  induction T using Finset.strongInduction with
  | H T ih =>
  intro hT hev
  rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact ⟨∅, empty_subset _, fun v ↦ by simp [deg]⟩
  have htmem : t ∈ T.filter (φ · = φ t) := mem_filter.2 ⟨ht, rfl⟩
  obtain ⟨t', ht', htt'⟩ : ∃ t' ∈ T.filter (φ · = φ t), t' ≠ t := by
    by_contra h
    push Not at h
    have h1 := hev (φ t)
    rw [eq_singleton_iff_unique_mem.2 ⟨htmem, h⟩, card_singleton] at h1
    exact Nat.not_even_one h1
  rw [mem_filter] at ht'
  obtain ⟨p, hp⟩ := (hreach t (hT ht) t' (hT ht'.1) ht'.2.symm).exists_isPath
  have hX0F : p.edges.toFinset ⊆ F := edges_subset p
  have hX0 : ∀ v, ¬Even (deg p.edges.toFinset v) ↔ v = t ∨ v = t' := by
    intro v
    rw [deg_edges hp.isTrail, hp.isTrail.even_countP_edges_iff]
    have : t ≠ t' := htt'.symm
    tauto
  set T' := (T.erase t).erase t'
  have hT'T : T' ⊂ T := by
    refine (erase_ssubset (mem_erase.2 ⟨htt', ht'.1⟩)).trans (erase_ssubset ht)
  have hT'ev : ∀ c, Even #(T'.filter (φ · = c)) := by
    intro c
    have h1 := hev c
    simp only [T', filter_erase]
    by_cases hc : φ t = c
    · rw [card_erase_of_mem (mem_erase.2 ⟨htt', mem_filter.2 ⟨ht'.1, ht'.2.trans hc⟩⟩),
        card_erase_of_mem (mem_filter.2 ⟨ht, hc⟩)]
      have : 2 ≤ #(T.filter (φ · = c)) := by
        refine one_lt_card.2 ⟨t, mem_filter.2 ⟨ht, hc⟩, t', mem_filter.2
          ⟨ht'.1, ht'.2.trans hc⟩, htt'.symm⟩
      rw [Nat.even_iff] at h1 ⊢
      omega
    · have h1' : t ∉ T.filter (φ · = c) := fun h ↦ hc (mem_filter.1 h).2
      have h2' : t' ∉ (T.filter (φ · = c)).erase t := fun h ↦
        hc (ht'.2.symm.trans (mem_filter.1 (mem_of_mem_erase h)).2)
      rw [erase_eq_of_notMem h2', erase_eq_of_notMem h1']
      exact h1
  obtain ⟨X', hX'F, hX'⟩ := ih T' hT'T ((erase_subset _ _).trans ((erase_subset _ _).trans hT))
    hT'ev
  refine ⟨X' ∆ p.edges.toFinset, symmDiff_subset_union.trans (union_subset hX'F hX0F),
    fun v ↦ ?_⟩
  have hsd := deg_symmDiff X' p.edges.toFinset v
  have e1 := hX' v
  have e2 := hX0 v
  have hpar : Even (deg (X' ∆ p.edges.toFinset) v) ↔
      (Even (deg X' v) ↔ Even (deg p.edges.toFinset v)) := by
    rw [← Nat.even_add, ← hsd, Nat.even_add]
    have : Even (2 * deg (X' ∩ p.edges.toFinset) v) := even_two_mul _
    tauto
  rw [hpar]
  have hT'mem : v ∈ T' ↔ v ≠ t' ∧ v ≠ t ∧ v ∈ T := by simp [T']
  rw [hT'mem] at e1
  by_cases hvt : v = t
  · have hvT : v ∈ T := hvt ▸ ht
    have hP : ¬Even (deg p.edges.toFinset v) := e2.2 (Or.inl hvt)
    have hX : Even (deg X' v) := by
      by_contra hc
      exact (e1.1 hc).2.1 hvt
    exact ⟨fun _ ↦ hvT, fun _ h ↦ hP (h.1 hX)⟩
  · by_cases hvt' : v = t'
    · have hvT : v ∈ T := hvt' ▸ ht'.1
      have hP : ¬Even (deg p.edges.toFinset v) := e2.2 (Or.inr hvt')
      have hX : Even (deg X' v) := by
        by_contra hc
        exact (e1.1 hc).1 hvt'
      exact ⟨fun _ ↦ hvT, fun _ h ↦ hP (h.1 hX)⟩
    · have hP : Even (deg p.edges.toFinset v) := by
        by_contra hc
        rcases e2.1 hc with h | h
        exacts [hvt h, hvt' h]
      constructor
      · intro h
        exact (e1.1 fun hx ↦ h ⟨fun _ ↦ hP, fun _ ↦ hx⟩).2.2
      · intro hvT h
        exact e1.2 ⟨hvt', hvt, hvT⟩ (h.2 hP)

/-! ### Disjoint series pairs and their lifts -/

/-- Disjoint series pairs `{e π, f π}`, `π ∈ P`. -/
structure Pairs (E : Finset (Sym2 V)) (P : Finset (Finset (Sym2 V)))
    (e f : Finset (Sym2 V) → Sym2 V) : Prop where
  mem_e : ∀ π ∈ P, e π ∈ E
  mem_f : ∀ π ∈ P, f π ∈ E
  series : ∀ π ∈ P, Series E IsEven (e π) (f π)
  ne : ∀ π ∈ P, ∀ π' ∈ P, e π ≠ f π'
  inj_e : Set.InjOn e P
  inj_f : Set.InjOn f P

omit [Fintype V] in
/-- Put back the first edge of every pair whose second edge is present. -/
def lift (P : Finset (Finset (Sym2 V))) (e f : Finset (Sym2 V) → Sym2 V)
    (D : Finset (Sym2 V)) : Finset (Sym2 V) :=
  D ∪ (P.filter (f · ∈ D)).image e

/-- The vertices of class `c`. -/
def cls (φ : V → Fin 4) (c : Fin 4) : Finset V := univ.filter (φ · = c)

/-- Every class has an even number of edges of `D` leaving it. -/
def QEven (φ : V → Fin 4) (D : Finset (Sym2 V)) : Prop :=
  ∀ c, Even #(D.filter fun g ↦ #((cls φ c).filter (· ∈ g)) = 1)

/-- `D` avoids `F` and is minimal among the nonempty sets with `QEven`. -/
def QMin (φ : V → Fin 4) (F E D : Finset (Sym2 V)) : Prop :=
  D ⊆ E \ F ∧ QEven φ D ∧ D.Nonempty ∧ ∀ S ⊆ D, QEven φ S → S.Nonempty → S = D

section Pairs

variable {P : Finset (Finset (Sym2 V))} {e f : Finset (Sym2 V) → Sym2 V}

omit [Fintype V] in
theorem Pairs.F_subset (h : Pairs E P e f) : P.image e ⊆ E := by
  intro g hg
  obtain ⟨π, hπ, rfl⟩ := mem_image.1 hg
  exact h.mem_e π hπ

omit [Fintype V] in
theorem Pairs.f_notMem (h : Pairs E P e f) {π : Finset (Sym2 V)} (hπ : π ∈ P) :
    f π ∉ P.image e := by
  intro hm
  obtain ⟨π', hπ', heq⟩ := mem_image.1 hm
  exact h.ne π' hπ' π hπ heq

omit [Fintype V] in
/-- `F` contains no nonempty even set. -/
theorem Pairs.eq_empty (h : Pairs E P e f) {D : Finset (Sym2 V)} (hDF : D ⊆ P.image e)
    (hev : IsEven D) : D = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro g hg
  obtain ⟨π, hπ, rfl⟩ := mem_image.1 (hDF hg)
  have := (h.series π hπ D (mem_powerset.2 (hDF.trans h.F_subset)) hev).1 hg
  exact h.f_notMem hπ (hDF this)

omit [Fintype V] in
theorem Pairs.lift_sdiff (h : Pairs E P e f) {D : Finset (Sym2 V)} (hD : D ⊆ E)
    (hev : IsEven D) : lift P e f (D \ P.image e) = D := by
  have hs := fun π hπ ↦ h.series π hπ D (mem_powerset.2 hD) hev
  ext g
  simp only [lift, mem_union, mem_sdiff, mem_image, mem_filter]
  constructor
  · rintro (⟨hg, -⟩ | ⟨π, ⟨hπ, hf, -⟩, rfl⟩)
    · exact hg
    · exact (hs π hπ).2 hf
  · intro hg
    by_cases hgF : ∃ π ∈ P, e π = g
    · obtain ⟨π, hπ, rfl⟩ := hgF
      exact Or.inr ⟨π, ⟨hπ, (hs π hπ).1 hg, fun ⟨π', hπ', heq⟩ ↦ h.ne π' hπ' π hπ heq⟩, rfl⟩
    · exact Or.inl ⟨hg, hgF⟩

omit [Fintype V] in
theorem Pairs.lift_subset (h : Pairs E P e f) {D : Finset (Sym2 V)} (hD : D ⊆ E \ P.image e) :
    lift P e f D ⊆ E :=
  union_subset (hD.trans sdiff_subset) ((image_subset_image (filter_subset _ _)).trans h.F_subset)

omit [Fintype V] in
theorem lift_mono {D D' : Finset (Sym2 V)} (hD : D ⊆ D') : lift P e f D ⊆ lift P e f D' := by
  refine union_subset_union hD (image_subset_image fun π hπ ↦ ?_)
  rw [mem_filter] at hπ ⊢
  exact ⟨hπ.1, hD hπ.2⟩

omit [Fintype V] in
theorem lift_sdiff_image {D : Finset (Sym2 V)} (hD : D ⊆ E \ P.image e) :
    lift P e f D \ P.image e = D := by
  ext g
  simp only [lift, mem_sdiff, mem_union]
  constructor
  · rintro ⟨hg | hg, hgF⟩
    · exact hg
    · exact absurd ((image_subset_image (filter_subset _ _)) hg) hgF
  · intro hg
    exact ⟨Or.inl hg, (mem_sdiff.1 (hD hg)).2⟩

omit [Fintype V] in
theorem Pairs.card_lift (h : Pairs E P e f) {D : Finset (Sym2 V)} (hD : D ⊆ E \ P.image e) :
    #(lift P e f D) = #D + #(D.filter (· ∈ P.image f)) := by
  rw [lift, card_union_of_disjoint, card_image_of_injOn (h.inj_e.mono (filter_subset _ _))]
  · congr 1
    rw [← card_image_of_injOn (h.inj_f.mono (filter_subset _ _))]
    congr 1
    ext g
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨π, ⟨hπ, hf⟩, rfl⟩
      exact ⟨hf, π, hπ, rfl⟩
    · rintro ⟨hg, π, hπ, rfl⟩
      exact ⟨π, ⟨hπ, hg⟩, rfl⟩
  · rw [Finset.disjoint_left]
    intro g hg hg'
    exact (mem_sdiff.1 (hD hg)).2 ((image_subset_image (filter_subset _ _)) hg')

/-- The edges of `F` do not leave their class. -/
theorem Pairs.qeven_sdiff (h : Pairs E P e f) (hE : NoLoops E) {φ : V → Fin 4}
    (hφ : ∀ u ∈ supp E, ∀ v ∈ supp E, (gr (P.image e)).Reachable u v → φ u = φ v)
    {D : Finset (Sym2 V)} (hev : IsEven D) : QEven φ (D \ P.image e) := by
  intro c
  have hF : ∀ g ∈ P.image e, #((cls φ c).filter (· ∈ g)) ≠ 1 := by
    intro g hg
    obtain ⟨u, v, rfl⟩ := sym2_cases g
    have hgE := h.F_subset hg
    have huv : u ≠ v := hE.ne hgE
    have hr : (gr (P.image e)).Reachable u v := (gr_adj.2 ⟨hg, huv⟩).reachable
    have := hφ u (mem_supp.2 ⟨_, hgE, Sym2.mem_mk_left _ _⟩) v
      (mem_supp.2 ⟨_, hgE, Sym2.mem_mk_right _ _⟩) hr
    rw [card_filter_mem_mk _ huv]
    simp only [cls, mem_filter, mem_univ, true_and, this]
    split_ifs <;> simp
  have := hev.even_cut (cls φ c)
  convert this using 2
  ext g
  simp only [mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨hg, -⟩, h1⟩
    exact ⟨hg, h1⟩
  · rintro ⟨hg, h1⟩
    exact ⟨⟨hg, fun hgF ↦ hF g hgF h1⟩, h1⟩

/-- A set off `F` that meets every class evenly lifts to an even set. -/
theorem Pairs.lift_even (h : Pairs E P e f) {φ : V → Fin 4}
    (hφ : ∀ u ∈ supp E, ∀ v ∈ supp E, φ u = φ v → (gr (P.image e)).Reachable u v)
    {D : Finset (Sym2 V)} (hD : D ⊆ E \ P.image e) (hq : QEven φ D) :
    IsEven (lift P e f D) := by
  set T := univ.filter fun v ↦ ¬Even (deg D v)
  have hT : T ⊆ supp E := by
    intro v hv
    rw [mem_filter] at hv
    obtain ⟨g, hg⟩ : (D.filter (v ∈ ·)).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro h0
      exact hv.2 (by rw [deg, h0, card_empty]; exact ⟨0, rfl⟩)
    rw [mem_filter] at hg
    exact mem_supp.2 ⟨g, (mem_sdiff.1 (hD hg.1)).1, hg.2⟩
  have hTc : ∀ c, Even #(T.filter (φ · = c)) := by
    intro c
    have h1 := sum_deg_eq_cut (cls φ c) D
    have h2 : Even (∑ v ∈ cls φ c, deg D v) := by
      rw [h1]
      exact (hq c).add (even_two_mul _)
    rw [even_sum_iff_card] at h2
    convert h2 using 2
    ext v
    simp only [T, cls, mem_filter, mem_univ, true_and]
    tauto
  obtain ⟨X, hXF, hX⟩ := tjoin hφ T hT hTc
  have hDX : Disjoint D X := by
    rw [Finset.disjoint_left]
    intro g hg hgX
    exact (mem_sdiff.1 (hD hg)).2 (hXF hgX)
  have hev : IsEven (D ∪ X) := by
    intro v
    rw [deg_union hDX, Nat.even_add]
    have := hX v
    simp only [T, mem_filter, mem_univ, true_and] at this
    tauto
  have hsub : D ∪ X ⊆ E := union_subset (hD.trans sdiff_subset) (hXF.trans h.F_subset)
  have hs := fun π hπ ↦ h.series π hπ (D ∪ X) (mem_powerset.2 hsub) hev
  have heq : D ∪ X = lift P e f D := by
    ext g
    simp only [lift, mem_union, mem_image, mem_filter]
    constructor
    · rintro (hg | hg)
      · exact Or.inl hg
      · right
        obtain ⟨π, hπ, rfl⟩ := mem_image.1 (hXF hg)
        refine ⟨π, ⟨hπ, ?_⟩, rfl⟩
        rcases mem_union.1 ((hs π hπ).1 (mem_union_right _ hg)) with h1 | h1
        · exact h1
        · exact absurd (hXF h1) (h.f_notMem hπ)
    · rintro (hg | ⟨π, ⟨hπ, hfD⟩, rfl⟩)
      · exact Or.inl hg
      · exact mem_union.1 ((hs π hπ).2 (mem_union_left _ hfD))
  rw [← heq]
  exact hev

theorem Pairs.qmin_of_circuit (h : Pairs E P e f) (hE : NoLoops E) {φ : V → Fin 4}
    (hφ : ∀ u ∈ supp E, ∀ v ∈ supp E, φ u = φ v ↔ (gr (P.image e)).Reachable u v)
    {C : Finset (Sym2 V)} (hC : C ⊆ E) (hcc : IsCircuit IsEven C) :
    QMin φ (P.image e) E (C \ P.image e) := by
  have hq := h.qeven_sdiff hE (fun u hu v hv ↦ (hφ u hu v hv).2) hcc.1
  refine ⟨sdiff_subset_sdiff hC subset_rfl, hq, ?_, fun S hS hSq hSne ↦ ?_⟩
  · rw [← ne_empty_iff_nonempty]
    intro h0
    have := h.eq_empty (sdiff_eq_empty_iff_subset.1 h0) hcc.1
    exact hcc.2.1.ne_empty this
  · have hSD : S ⊆ E \ P.image e := hS.trans (sdiff_subset_sdiff hC subset_rfl)
    have hev := h.lift_even (fun u hu v hv ↦ (hφ u hu v hv).1) hSD hSq
    have hsub : lift P e f S ⊆ C := by
      rw [← h.lift_sdiff hC hcc.1]
      exact lift_mono hS
    have := hcc.eq hsub hev (hSne.mono subset_union_left)
    rw [← lift_sdiff_image hSD, this]

theorem Pairs.circuit_of_qmin (h : Pairs E P e f) (hE : NoLoops E) {φ : V → Fin 4}
    (hφ : ∀ u ∈ supp E, ∀ v ∈ supp E, φ u = φ v ↔ (gr (P.image e)).Reachable u v)
    {D : Finset (Sym2 V)} (hq : QMin φ (P.image e) E D) :
    lift P e f D ⊆ E ∧ IsCircuit IsEven (lift P e f D) := by
  obtain ⟨hD, hDq, hDne, hmin⟩ := hq
  have hev := h.lift_even (fun u hu v hv ↦ (hφ u hu v hv).1) hD hDq
  refine ⟨h.lift_subset hD, hev, hDne.mono subset_union_left, fun D₀ hD₀ hev₀ hne₀ ↦ ?_⟩
  have hD₀E : D₀ ⊆ E := (mem_powerset.1 hD₀).trans (h.lift_subset hD)
  have hq₀ := h.qeven_sdiff hE (fun u hu v hv ↦ (hφ u hu v hv).2) hev₀
  have hsub : D₀ \ P.image e ⊆ D := by
    rw [← lift_sdiff_image (P := P) (f := f) hD]
    exact sdiff_subset_sdiff (mem_powerset.1 hD₀) subset_rfl
  have hne : (D₀ \ P.image e).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro h0
    exact hne₀.ne_empty (h.eq_empty (sdiff_eq_empty_iff_subset.1 h0) hev₀)
  rw [← h.lift_sdiff hD₀E hev₀, hmin _ hsub hq₀ hne]

/-! ### Images in `Fin 4` -/

omit [DecidableEq V] in
theorem card_cls_eq_one_iff {φ : V → Fin 4} {u v : V} [DecidableEq V] (huv : u ≠ v)
    (hφ : φ u ≠ φ v) (c : Fin 4) : #((cls φ c).filter (· ∈ s(u, v))) = 1 ↔ c ∈ s(φ u, φ v) := by
  rw [card_filter_mem_mk _ huv]
  simp only [cls, mem_filter, mem_univ, true_and, Sym2.mem_iff]
  by_cases h1 : φ u = c
  · subst h1
    simp [Ne.symm hφ]
  · by_cases h2 : φ v = c
    · subst h2
      simp [h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem filter_cut_eq {φ : V → Fin 4} {D : Finset (Sym2 V)} (hDl : NoLoops D)
    (hnl : ∀ g ∈ D, ¬(g.map φ).IsDiag) (c : Fin 4) :
    D.filter (fun g ↦ #((cls φ c).filter (· ∈ g)) = 1) = D.filter (fun g ↦ c ∈ g.map φ) := by
  refine filter_congr fun g hg ↦ ?_
  obtain ⟨u, v, rfl⟩ := sym2_cases g
  have hφ : φ u ≠ φ v := by
    have := hnl _ hg
    rwa [Sym2.map_mk, Sym2.mk_isDiag_iff] at this
  rw [Sym2.map_mk]
  exact card_cls_eq_one_iff (hDl.ne hg) hφ c

/-- Every vertex of `Fin 4` has even degree in `I`. -/
def EvenK (I : Finset (Sym2 (Fin 4))) : Prop := ∀ c : Fin 4, Even #(I.filter (c ∈ ·))

instance : DecidablePred EvenK :=
  fun I ↦ inferInstanceAs (Decidable (∀ c : Fin 4, Even #(I.filter (c ∈ ·))))

theorem qeven_iff {φ : V → Fin 4} {D : Finset (Sym2 V)} (hDl : NoLoops D)
    (hnl : ∀ g ∈ D, ¬(g.map φ).IsDiag) (hinj : Set.InjOn (Sym2.map φ) D) :
    QEven φ D ↔ EvenK (D.image (Sym2.map φ)) := by
  refine forall_congr' fun c ↦ ?_
  rw [filter_cut_eq hDl hnl c, filter_image, card_image_of_injOn (hinj.mono (filter_subset _ _))]

theorem qmin_to_K {φ : V → Fin 4} {F D : Finset (Sym2 V)} (hq : QMin φ F E D)
    (hDl : NoLoops D) (hnl : ∀ g ∈ D, ¬(g.map φ).IsDiag) (hinj : Set.InjOn (Sym2.map φ) D) :
    EvenK (D.image (Sym2.map φ)) ∧ ∀ S ⊆ D.image (Sym2.map φ), EvenK S → S.Nonempty →
      S = D.image (Sym2.map φ) := by
  obtain ⟨-, hDq, -, hmin⟩ := hq
  refine ⟨(qeven_iff hDl hnl hinj).1 hDq, fun S hS hSK hSne ↦ ?_⟩
  set S' := D.filter fun g ↦ g.map φ ∈ S
  have hS'D : S' ⊆ D := filter_subset _ _
  have himg : S'.image (Sym2.map φ) = S := by
    ext x
    simp only [mem_image, mem_filter, S']
    constructor
    · rintro ⟨g, ⟨-, hg⟩, rfl⟩
      exact hg
    · intro hx
      obtain ⟨g, hg, rfl⟩ := mem_image.1 (hS hx)
      exact ⟨g, ⟨hg, hx⟩, rfl⟩
  have hS'q : QEven φ S' := by
    rw [qeven_iff (hDl.mono hS'D) (fun g hg ↦ hnl g (hS'D hg)) (hinj.mono hS'D), himg]
    exact hSK
  have hS'ne : S'.Nonempty := by
    obtain ⟨x, hx⟩ := hSne
    rw [← himg] at hx
    obtain ⟨g, hg, -⟩ := mem_image.1 hx
    exact ⟨g, hg⟩
  rw [← himg, hmin S' hS'D hS'q hS'ne]

theorem qmin_of_K {φ : V → Fin 4} {F D : Finset (Sym2 V)} (hD : D ⊆ E \ F)
    (hDl : NoLoops D) (hnl : ∀ g ∈ D, ¬(g.map φ).IsDiag) (hinj : Set.InjOn (Sym2.map φ) D)
    (hK : EvenK (D.image (Sym2.map φ))) (hne : D.Nonempty)
    (hmin : ∀ S ⊆ D.image (Sym2.map φ), EvenK S → S.Nonempty → S = D.image (Sym2.map φ)) :
    QMin φ F E D := by
  refine ⟨hD, (qeven_iff hDl hnl hinj).2 hK, hne, fun S hS hSq hSne ↦ ?_⟩
  have hSK := (qeven_iff (hDl.mono hS) (fun g hg ↦ hnl g (hS hg)) (hinj.mono hS)).1 hSq
  have := hmin _ (image_subset_image hS) hSK (hSne.image _)
  refine subset_antisymm hS fun g hg ↦ ?_
  have hx : g.map φ ∈ S.image (Sym2.map φ) := this ▸ mem_image_of_mem _ hg
  obtain ⟨g', hg', heq⟩ := mem_image.1 hx
  rwa [← hinj (hS hg') hg heq]

theorem qeven_pair {φ : V → Fin 4} {g g' : Sym2 V} (hgl : ¬g.IsDiag) (hgl' : ¬g'.IsDiag)
    (hnl : ¬(g.map φ).IsDiag) (hnl' : ¬(g'.map φ).IsDiag) (hne : g ≠ g')
    (heq : g.map φ = g'.map φ) : QEven φ {g, g'} := by
  have hDl : NoLoops ({g, g'} : Finset (Sym2 V)) := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hgl
    · rw [mem_singleton] at hx; subst hx; exact hgl'
  intro c
  rw [filter_cut_eq hDl (fun x hx ↦ by
    rcases mem_insert.1 hx with rfl | hx
    · exact hnl
    · rw [mem_singleton] at hx; subst hx; exact hnl') c]
  by_cases hc : c ∈ g.map φ
  · rw [filter_true_of_mem fun x hx ↦ by
      rcases mem_insert.1 hx with rfl | hx
      · exact hc
      · rw [mem_singleton] at hx; subst hx; rwa [← heq], card_pair hne]
    exact even_two
  · rw [filter_false_of_mem fun x hx ↦ by
      rcases mem_insert.1 hx with rfl | hx
      · exact hc
      · rw [mem_singleton] at hx; subst hx; rwa [← heq], card_empty]
    exact ⟨0, rfl⟩

/-- The edges off `F` are not loops after contraction. -/
theorem Pairs.not_isDiag (h : Pairs E P e f) (hE : NoLoops E) {φ : V → Fin 4}
    (hφ : ∀ u ∈ supp E, ∀ v ∈ supp E, φ u = φ v ↔ (gr (P.image e)).Reachable u v)
    {g : Sym2 V} (hg : g ∈ E \ P.image e) : ¬(g.map φ).IsDiag := by
  intro hdiag
  obtain ⟨u, v, rfl⟩ := sym2_cases g
  rw [Sym2.map_mk, Sym2.mk_isDiag_iff] at hdiag
  have hgE := (mem_sdiff.1 hg).1
  have huv := hE.ne hgE
  have hq : QEven φ {s(u, v)} := by
    intro c
    rw [filter_singleton]
    have : #((cls φ c).filter (· ∈ s(u, v))) ≠ 1 := by
      rw [card_filter_mem_mk _ huv]
      simp only [cls, mem_filter, mem_univ, true_and, hdiag]
      split_ifs <;> simp
    simp only [this, ↓reduceIte, card_empty]
    exact ⟨0, rfl⟩
  have hD : ({s(u, v)} : Finset (Sym2 V)) ⊆ E \ P.image e := singleton_subset_iff.2 hg
  have hev := h.lift_even (fun u hu v hv ↦ (hφ u hu v hv).1) hD hq
  have h3 := simple_isEven hE _ (h.lift_subset hD) hev
    ((singleton_nonempty _).mono subset_union_left)
  rw [h.card_lift hD] at h3
  have := card_le_card (filter_subset (· ∈ P.image f) ({s(u, v)} : Finset (Sym2 V)))
  simp at h3 this
  omega

/-- Two weight-`1` edges off `F` with the same image would form an even set of size `2`. -/
theorem Pairs.inj_light (h : Pairs E P e f) (hE : NoLoops E) {φ : V → Fin 4}
    (hφ : ∀ u ∈ supp E, ∀ v ∈ supp E, φ u = φ v ↔ (gr (P.image e)).Reachable u v)
    {g g' : Sym2 V} (hg : g ∈ E \ P.image e) (hg' : g' ∈ E \ P.image e)
    (hl : g ∉ P.image f) (hl' : g' ∉ P.image f) (heq : g.map φ = g'.map φ) : g = g' := by
  by_contra hne
  have hD : ({g, g'} : Finset (Sym2 V)) ⊆ E \ P.image e := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hg
    · rw [mem_singleton] at hx; subst hx; exact hg'
  have hq := qeven_pair (hE _ (mem_sdiff.1 hg).1) (hE _ (mem_sdiff.1 hg').1)
    (h.not_isDiag hE hφ hg) (h.not_isDiag hE hφ hg') hne heq
  have hev := h.lift_even (fun u hu v hv ↦ (hφ u hu v hv).1) hD hq
  have h3 := simple_isEven hE _ (h.lift_subset hD) hev
    ((insert_nonempty _ _).mono subset_union_left)
  rw [h.card_lift hD, card_pair hne] at h3
  have : ({g, g'} : Finset (Sym2 V)).filter (· ∈ P.image f) = ∅ := by
    rw [filter_eq_empty_iff]
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hl
    · rw [mem_singleton] at hx; subst hx; exact hl'
  rw [this, card_empty] at h3
  omega

/-- In a minimal set of weight more than `4`, the edges have distinct images. -/
theorem Pairs.injOn_of_qmin (h : Pairs E P e f) (hE : NoLoops E) {φ : V → Fin 4}
    (hφ : ∀ u ∈ supp E, ∀ v ∈ supp E, φ u = φ v ↔ (gr (P.image e)).Reachable u v)
    {D : Finset (Sym2 V)} (hq : QMin φ (P.image e) E D)
    (hw : 4 < #D + #(D.filter (· ∈ P.image f))) : Set.InjOn (Sym2.map φ) D := by
  intro g hg g' hg' heq
  by_contra hne
  obtain ⟨hD, -, -, hmin⟩ := hq
  have hsub : ({g, g'} : Finset (Sym2 V)) ⊆ D := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hg
    · rw [mem_singleton] at hx; subst hx; exact hg'
  have := hmin _ hsub (qeven_pair (hE _ (mem_sdiff.1 (hD hg)).1) (hE _ (mem_sdiff.1 (hD hg')).1)
    (h.not_isDiag hE hφ (hD hg)) (h.not_isDiag hE hφ (hD hg')) hne heq) (insert_nonempty _ _)
  rw [← this, card_pair hne] at hw
  have := card_le_card (filter_subset (· ∈ P.image f) ({g, g'} : Finset (Sym2 V)))
  rw [card_pair hne] at this
  omega

end Pairs

/-! ### Four vertices -/

set_option maxRecDepth 100000 in
/-- A minimal nonempty even set of at least four edges of `K₄` is a `4`-cycle. -/
theorem k4_min : ∀ I : Finset (Sym2 (Fin 4)), (∀ x ∈ I, ¬x.IsDiag) → EvenK I →
    (∀ S ⊆ I, EvenK S → S.Nonempty → S = I) → 4 ≤ #I →
    ∃ a b c d : Fin 4, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      I = {s(a, b), s(b, c), s(c, d), s(d, a)} := by
  decide

/-- A `4`-cycle of `K₄` is a minimal nonempty even set. -/
theorem k4_cycle : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (s(a, b) ≠ s(b, c) ∧ s(a, b) ≠ s(c, d) ∧ s(a, b) ≠ s(d, a) ∧ s(b, c) ≠ s(c, d) ∧
      s(b, c) ≠ s(d, a) ∧ s(c, d) ≠ s(d, a)) ∧
    EvenK {s(a, b), s(b, c), s(c, d), s(d, a)} ∧
    ∀ S ⊆ ({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 4))), EvenK S →
      S.Nonempty → S = {s(a, b), s(b, c), s(c, d), s(d, a)} := by
  decide

/-! ### Choosing the pairs and the classes -/

/-- `n - 4` disjoint series pairs, whose first edges form a forest with at most four classes
on the touched vertices. -/
theorem exists_pairs (hE : NoLoops E) (h4 : 4 ≤ #(supp E))
    (hp : #(supp E) ≤ pSeries E IsEven + 4) :
    ∃ (P : Finset (Finset (Sym2 V))) (e f : Finset (Sym2 V) → Sym2 V) (φ : V → Fin 4),
      Pairs E P e f ∧ #P = #(supp E) - 4 ∧
      ∀ u ∈ supp E, ∀ v ∈ supp E, φ u = φ v ↔ (gr (P.image e)).Reachable u v := by
  classical
  obtain ⟨P0, hP0, hP0card⟩ := exists_pairing (E := E) (ev := IsEven)
  obtain ⟨P, hPP0, hPcard⟩ := exists_subset_card_eq (show #(supp E) - 4 ≤ #P0 by omega)
  have hpair : ∀ π ∈ P, π ⊆ E ∧ #π = 2 ∧ InClass E IsEven π :=
    fun π hπ ↦ hP0.1 π (hPP0 hπ)
  obtain ⟨v₀, -⟩ := card_pos.1 (show 0 < #(supp E) by omega)
  have : Nonempty (Sym2 V) := ⟨s(v₀, v₀)⟩
  have hch : ∀ π ∈ P, ∃ x y : Sym2 V, x ≠ y ∧ π = {x, y} :=
    fun π hπ ↦ card_eq_two.1 (hpair π hπ).2.1
  choose! e f hef using hch
  have hmem : ∀ π ∈ P, e π ∈ π ∧ f π ∈ π := fun π hπ ↦ by
    have h2 := Finset.ext_iff.1 (hef π hπ).2
    exact ⟨(h2 _).2 (by simp), (h2 _).2 (by simp)⟩
  have hsame : ∀ π ∈ P, ∀ π' ∈ P, ∀ g, g ∈ π → g ∈ π' → π = π' := by
    intro π hπ π' hπ' g hg hg'
    by_contra hne
    exact Finset.disjoint_left.1 (hP0.2 (hPP0 hπ) (hPP0 hπ') hne) hg hg'
  have h : Pairs E P e f :=
    { mem_e := fun π hπ ↦ (hpair π hπ).1 (hmem π hπ).1
      mem_f := fun π hπ ↦ (hpair π hπ).1 (hmem π hπ).2
      series := fun π hπ ↦ (hpair π hπ).2.2 _ (hmem π hπ).1 _ (hmem π hπ).2
      ne := fun π hπ π' hπ' heq ↦ by
        have := hsame π hπ π' hπ' (e π) (hmem π hπ).1 (heq ▸ (hmem π' hπ').2)
        subst this
        exact (hef π hπ).1 heq
      inj_e := fun π hπ π' hπ' heq ↦
        hsame π hπ π' hπ' _ (hmem π hπ).1 (heq ▸ (hmem π' hπ').1)
      inj_f := fun π hπ π' hπ' heq ↦
        hsame π hπ π' hπ' _ (hmem π hπ).2 (heq ▸ (hmem π' hπ').2) }
  -- the forest `F` has rank `|F|`
  set F := P.image e
  set H := gr F
  have hFE : F ⊆ E := h.F_subset
  have hFcard : #F = #P := card_image_of_injOn h.inj_e
  have hrank : grank F = #F := by
    have hcount := (binary_grank hE).count F hFE
    have hev : evens IsEven F = {∅} := by
      ext D
      simp only [mem_evens, mem_singleton]
      constructor
      · rintro ⟨hD, hev⟩
        exact h.eq_empty hD hev
      · rintro rfl
        exact ⟨empty_subset _, isEven_empty⟩
    rw [hev, card_singleton] at hcount
    have := isRank_grank.le_card F
    have h0 : #F - grank F = 0 := by
      by_contra h0
      have := Nat.one_lt_two_pow h0
      omega
    omega
  have hcc : Nat.card H.ConnectedComponent + #F = Nat.card V := by
    have h1 := card_cc_le H
    have h2 : grank F = Nat.card V - Nat.card H.ConnectedComponent := rfl
    omega
  -- at most four classes meet the touched vertices
  have hFsupp : ∀ x, x ∉ supp E → x ∉ supp F := fun x hx hxF ↦ by
    obtain ⟨g, hg, hxg⟩ := mem_supp.1 hxF
    exact hx (mem_supp.2 ⟨g, hFE hg, hxg⟩)
  set Cs := (supp E).image H.connectedComponentMk
  set Out := (univ \ supp E).image H.connectedComponentMk
  have hOut : #Out = #(univ \ supp E) := card_image_of_injOn fun x hx y _ hxy ↦
    eq_of_reachable_of_notMem_supp (hFsupp x (mem_sdiff.1 hx).2) (ConnectedComponent.exact hxy)
  have hdisj : Disjoint Cs Out := by
    rw [Finset.disjoint_left]
    intro C hC hC'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hC
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hC'
    have := eq_of_reachable_of_notMem_supp (hFsupp y (mem_sdiff.1 hy).2)
      (ConnectedComponent.exact hyx)
    exact (mem_sdiff.1 hy).2 (this ▸ hx)
  have hle : #(Cs ∪ Out) ≤ Nat.card H.ConnectedComponent := by
    have : Fintype H.ConnectedComponent := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact card_le_univ _
  rw [card_union_of_disjoint hdisj, hOut, card_sdiff_of_subset (subset_univ _), card_univ,
    ← Nat.card_eq_fintype_card] at hle
  have hsuppV : #(supp E) ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]
    exact card_le_univ _
  have hCs : #Cs ≤ 4 := by omega
  refine ⟨P, e, f, fun v ↦ if hv : H.connectedComponentMk v ∈ Cs then
    Fin.castLE hCs (Cs.equivFin ⟨_, hv⟩) else 0, h, hPcard, fun u hu v hv ↦ ?_⟩
  have hu' : H.connectedComponentMk u ∈ Cs := mem_image_of_mem _ hu
  have hv' : H.connectedComponentMk v ∈ Cs := mem_image_of_mem _ hv
  simp only [hu', hv', dite_true]
  rw [(Fin.castLE_injective hCs).eq_iff, Cs.equivFin.injective.eq_iff, Subtype.mk.injEq,
    ConnectedComponent.eq]

omit [Fintype V] in
theorem sum_weight {Fs D : Finset (Sym2 V)} :
    ∑ g ∈ D, (if g ∈ Fs then 2 else 1) = #D + #(D.filter (· ∈ Fs)) := by
  rw [card_eq_sum_ones, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun g _ ↦ ?_
  split_ifs <;> rfl

/-- **Converse of Lemma 3.** A cycle matroid that touches `n ≥ 4` vertices, with at least
`2n - 5` elements, at least `n - 4` disjoint series pairs and a circuit of size at least `6`,
has a circuit of size exactly `6`. -/
theorem sufficiency (hE : NoLoops E) (h4 : 4 ≤ #(supp E)) (hm : 2 * #(supp E) ≤ #E + 5)
    (hp : #(supp E) ≤ pSeries E IsEven + 4) {C : Finset (Sym2 V)} (hC : C ⊆ E)
    (hcc : IsCircuit IsEven C) (hC6 : 6 ≤ #C) : ∃ D ⊆ E, IsCircuit IsEven D ∧ #D = 6 := by
  classical
  rcases eq_or_lt_of_le hC6 with h6 | h7
  · exact ⟨C, hC, hcc, h6.symm⟩
  obtain ⟨P, e, f, φ, h, hPcard, hφ⟩ := exists_pairs hE h4 hp
  set F := P.image e
  set Fs := P.image f
  have hFsF : Fs ⊆ E \ F := fun g hg ↦ by
    obtain ⟨π, hπ, rfl⟩ := mem_image.1 hg
    exact mem_sdiff.2 ⟨h.mem_f π hπ, h.f_notMem hπ⟩
  have hFcard : #F = #P := card_image_of_injOn h.inj_e
  have hFscard : #Fs = #P := card_image_of_injOn h.inj_f
  have hFE : F ⊆ E := h.F_subset
  set wt : Sym2 V → ℕ := fun g ↦ if g ∈ Fs then 2 else 1
  -- the image of the long circuit
  set C' := C \ F
  have hq := h.qmin_of_circuit hE hφ hC hcc
  have hwt : #C = #C' + #(C'.filter (· ∈ Fs)) := by
    rw [← h.card_lift hq.1, h.lift_sdiff hC hcc.1]
  have hfl : #(C'.filter (· ∈ Fs)) ≤ #C' := card_filter_le _ _
  have hinj := h.injOn_of_qmin hE hφ hq (by
    change 4 < #C' + #(C'.filter (· ∈ Fs))
    omega)
  have hnl : ∀ g ∈ C', ¬(g.map φ).IsDiag := fun g hg ↦ h.not_isDiag hE hφ (hq.1 hg)
  have hC'l : NoLoops C' := hE.mono (hq.1.trans sdiff_subset)
  obtain ⟨hK, hKmin⟩ := qmin_to_K hq hC'l hnl hinj
  have hIcard : #(C'.image (Sym2.map φ)) = #C' := card_image_of_injOn hinj
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hI⟩ := k4_min _ (fun x hx ↦ by
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
    exact hnl g hg) hK hKmin (by
      change 4 ≤ #(C'.image (Sym2.map φ))
      omega)
  -- the weighted multigraph on `Fin 4`
  set w1 : SimpleGraph (Fin 4) := fromEdgeSet ↑(((E \ F) \ Fs).image (Sym2.map φ))
  set w2 : SimpleGraph (Fin 4) := fromEdgeSet ↑(Fs.image (Sym2.map φ))
  have hside : ∀ g ∈ E \ F, ∀ x y, g.map φ = s(x, y) → HasWeight w1 w2 x y (wt g) := by
    intro g hg x y hxy
    have hxy' : x ≠ y := by
      intro h'
      apply h.not_isDiag hE hφ hg
      rw [hxy, h']
      exact Sym2.mk_isDiag_iff.2 rfl
    by_cases hgs : g ∈ Fs
    · right
      exact ⟨by simp [wt, hgs],
        (fromEdgeSet_adj _).2 ⟨mem_coe.2 (mem_image.2 ⟨g, hgs, hxy⟩), hxy'⟩⟩
    · left
      exact ⟨by simp [wt, hgs], (fromEdgeSet_adj _).2
        ⟨mem_coe.2 (mem_image.2 ⟨g, mem_sdiff.2 ⟨hg, hgs⟩, hxy⟩), hxy'⟩⟩
  have hback : ∀ x y s, HasWeight w1 w2 x y s → ∃ g ∈ E \ F, g.map φ = s(x, y) ∧ wt g = s := by
    rintro x y s (⟨rfl, hadj⟩ | ⟨rfl, hadj⟩)
    · rw [fromEdgeSet_adj, mem_coe, mem_image] at hadj
      obtain ⟨⟨g, hg, hgxy⟩, -⟩ := hadj
      rw [mem_sdiff] at hg
      exact ⟨g, hg.1, hgxy, by simp [wt, hg.2]⟩
    · rw [fromEdgeSet_adj, mem_coe, mem_image] at hadj
      obtain ⟨⟨g, hg, hgxy⟩, -⟩ := hadj
      exact ⟨g, hFsF hg, hgxy, by simp [wt, hg]⟩
  have hw1 : 3 ≤ #w1.edgeFinset := by
    have hsub : ((E \ F) \ Fs).image (Sym2.map φ) ⊆ w1.edgeFinset := by
      intro x hx
      rw [mem_edgeFinset, edgeSet_fromEdgeSet]
      refine ⟨mem_coe.2 hx, ?_⟩
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hx
      rw [Sym2.mem_diagSet]
      exact h.not_isDiag hE hφ (mem_sdiff.1 hg).1
    have hinj1 : Set.InjOn (Sym2.map φ) (((E \ F) \ Fs : Finset (Sym2 V)) : Set (Sym2 V)) :=
      fun g hg g' hg' heq ↦
      h.inj_light hE hφ (mem_sdiff.1 hg).1 (mem_sdiff.1 hg').1 (mem_sdiff.1 hg).2
        (mem_sdiff.1 hg').2 heq
    have h0 := card_le_card hsub
    rw [card_image_of_injOn hinj1] at h0
    have h1 : #((E \ F) \ Fs) + #Fs = #(E \ F) := card_sdiff_add_card_eq_card hFsF
    have h2 : #(E \ F) + #F = #E := card_sdiff_add_card_eq_card hFE
    omega
  -- the long circuit gives a heavy `4`-cycle
  obtain ⟨hne4, -, -⟩ := k4_cycle a b c d hab hac had hbc hbd hcd
  have hpre : ∀ x ∈ C'.image (Sym2.map φ), ∃ g ∈ C', g.map φ = x := fun x hx ↦ mem_image.1 hx
  obtain ⟨g₁, hg₁, e₁⟩ := hpre (s(a, b)) (by rw [hI]; simp)
  obtain ⟨g₂, hg₂, e₂⟩ := hpre (s(b, c)) (by rw [hI]; simp)
  obtain ⟨g₃, hg₃, e₃⟩ := hpre (s(c, d)) (by rw [hI]; simp)
  obtain ⟨g₄, hg₄, e₄⟩ := hpre (s(d, a)) (by rw [hI]; simp)
  have hgne : ∀ {g g' : Sym2 V} {x x' : Sym2 (Fin 4)}, g.map φ = x → g'.map φ = x' → x ≠ x' →
      g ≠ g' := fun h1 h2 hx hg ↦ hx (h1 ▸ h2 ▸ hg ▸ rfl)
  obtain ⟨n12, n13, n14, n23, n24, n34⟩ := hne4
  have hI4 : #({s(a, b), s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin 4))) = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair n34]
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨n23, n24⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨n12, n13, n14⟩
  rw [hI, hI4] at hIcard
  have hC'eq : C' = {g₁, g₂, g₃, g₄} := by
    symm
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff, hg₁, hg₂, hg₃, hg₄]) ?_
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · omega
    · exact hgne e₃ e₄ n34
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hgne e₂ e₃ n23, hgne e₂ e₄ n24⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hgne e₁ e₂ n12, hgne e₁ e₃ n13, hgne e₁ e₄ n14⟩
  have hsum : wt g₁ + wt g₂ + wt g₃ + wt g₄ = #C := by
    rw [hwt, ← sum_weight, hC'eq, sum_insert, sum_insert, sum_pair]
    · simp only [wt]
      ring
    · exact hgne e₃ e₄ n34
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hgne e₂ e₃ n23, hgne e₂ e₄ n24⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hgne e₁ e₂ n12, hgne e₁ e₃ n13, hgne e₁ e₄ n14⟩
  have hcyc : HasFourCycleOfWeight w1 w2 #C :=
    ⟨a, b, c, d, wt g₁, wt g₂, wt g₃, wt g₄, hab, hac, had, hbc, hbd, hcd,
      hside g₁ (hq.1 hg₁) a b e₁, hside g₂ (hq.1 hg₂) b c e₂, hside g₃ (hq.1 hg₃) c d e₃,
      hside g₄ (hq.1 hg₄) d a e₄, hsum⟩
  -- Lemma 5 gives a `4`-cycle of weight `6`, which lifts to a circuit of size `6`
  obtain ⟨a', b', c', d', s₁, s₂, s₃, s₄, hab', hac', had', hbc', hbd', hcd', f₁, f₂, f₃, f₄,
    hs⟩ := four_vertex_weight_six w1 w2 (by convert hw1) (by omega) hcyc
  obtain ⟨hne4', hK', hmin'⟩ := k4_cycle a' b' c' d' hab' hac' had' hbc' hbd' hcd'
  obtain ⟨m12, m13, m14, m23, m24, m34⟩ := hne4'
  obtain ⟨h₁, hh₁, k₁, w₁⟩ := hback _ _ _ f₁
  obtain ⟨h₂, hh₂, k₂, w₂⟩ := hback _ _ _ f₂
  obtain ⟨h₃, hh₃, k₃, w₃⟩ := hback _ _ _ f₃
  obtain ⟨h₄, hh₄, k₄, w₄⟩ := hback _ _ _ f₄
  set D' : Finset (Sym2 V) := {h₁, h₂, h₃, h₄}
  have hn₁ : h₁ ∉ ({h₂, h₃, h₄} : Finset (Sym2 V)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hgne k₁ k₂ m12, hgne k₁ k₃ m13, hgne k₁ k₄ m14⟩
  have hn₂ : h₂ ∉ ({h₃, h₄} : Finset (Sym2 V)) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hgne k₂ k₃ m23, hgne k₂ k₄ m24⟩
  have hn₃ : h₃ ≠ h₄ := hgne k₃ k₄ m34
  have hD'card : #D' = 4 := by
    rw [card_insert_of_notMem hn₁, card_insert_of_notMem hn₂, card_pair hn₃]
  have hD' : D' ⊆ E \ F := by simp [D', insert_subset_iff, hh₁, hh₂, hh₃, hh₄]
  have himg : D'.image (Sym2.map φ) = {s(a', b'), s(b', c'), s(c', d'), s(d', a')} := by
    simp [D', image_insert, k₁, k₂, k₃, k₄]
  have hinj' : Set.InjOn (Sym2.map φ) D' := by
    rw [← card_image_iff, himg, hD'card, card_insert_of_notMem,
      card_insert_of_notMem, card_pair m34]
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨m23, m24⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨m12, m13, m14⟩
  have hq' : QMin φ F E D' := qmin_of_K hD' (hE.mono (hD'.trans sdiff_subset))
    (fun g hg ↦ h.not_isDiag hE hφ (hD' hg)) hinj' (himg ▸ hK') ⟨h₁, by simp [D']⟩
    (himg ▸ hmin')
  obtain ⟨hsub, hcirc⟩ := h.circuit_of_qmin hE hφ hq'
  refine ⟨_, hsub, hcirc, ?_⟩
  rw [h.card_lift hD', ← sum_weight, sum_insert hn₁, sum_insert hn₂, sum_pair hn₃]
  change wt h₁ + (wt h₂ + (wt h₃ + wt h₄)) = 6
  omega

end LittleGrasshopper.Tutte
