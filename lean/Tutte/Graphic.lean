/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Tutte.Basic
public import Tutte.Stats
public import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The cycle matroid of a graph

For an edge set `A` of a simple graph on `V`, `grank A` is the rank of the graph
`(V, A)` and `IsEven D` says that every vertex has even degree in `D`. This file proves that
they form a binary matroid (`binary_grank`) with no circuits of size `1` or `2`
(`simple_isEven`), and that `tutte` is its Tutte polynomial (`tutte_eq_tp`).

The key step is the effect of one edge `uv` on the rank (`grank_insert`): it raises the rank
by one when `u` and `v` lie in different components, and otherwise leaves it unchanged. In
the first case no even set uses `uv` (a cut argument, `IsEven.even_cut`); in the second a
path from `u` to `v` closes up with `uv` to an even set, which doubles the number of even
sets (`card_evens`).
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

open Finset SimpleGraph
open scoped symmDiff

variable {V : Type} [DecidableEq V]

/-- The degree of `v` in the edge set `D`. -/
def deg (D : Finset (Sym2 V)) (v : V) : ℕ := #(D.filter (v ∈ ·))

/-- Every vertex has even degree in `D`. -/
def IsEven (D : Finset (Sym2 V)) : Prop := ∀ v, Even (deg D v)

instance [Fintype V] : DecidablePred (IsEven (V := V)) :=
  fun D ↦ inferInstanceAs (Decidable (∀ v, Even (deg D v)))

omit [DecidableEq V] in
/-- An edge set without loops. -/
def NoLoops (E : Finset (Sym2 V)) : Prop := ∀ e ∈ E, ¬e.IsDiag

omit [DecidableEq V] in
/-- The rank of the graph `(V, A)`. -/
noncomputable def grank [Fintype V] (A : Finset (Sym2 V)) : ℕ :=
  rank (fromEdgeSet (A : Set (Sym2 V)))

omit [DecidableEq V] in
theorem sym2_cases (e : Sym2 V) : ∃ u v, e = s(u, v) :=
  e.ind fun u v ↦ ⟨u, v, rfl⟩

omit [DecidableEq V] in
theorem NoLoops.ne {E : Finset (Sym2 V)} (h : NoLoops E) {u v : V} (huv : s(u, v) ∈ E) :
    u ≠ v := by
  have := h _ huv
  rwa [Sym2.mk_isDiag_iff] at this

omit [DecidableEq V] in
theorem NoLoops.mono {E F : Finset (Sym2 V)} (h : NoLoops E) (hF : F ⊆ E) : NoLoops F :=
  fun e he ↦ h e (hF he)

/-! ### Degrees -/

theorem deg_union {D D' : Finset (Sym2 V)} (h : Disjoint D D') (v : V) :
    deg (D ∪ D') v = deg D v + deg D' v := by
  rw [deg, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  rfl

theorem deg_symmDiff (D D' : Finset (Sym2 V)) (v : V) :
    deg (D ∆ D') v + 2 * deg (D ∩ D') v = deg D v + deg D' v := by
  have h1 : (D ∆ D').filter (v ∈ ·) = D.filter (v ∈ ·) ∆ D'.filter (v ∈ ·) := by
    ext e
    simp only [mem_filter, mem_symmDiff]
    tauto
  have h2 : (D ∩ D').filter (v ∈ ·) = D.filter (v ∈ ·) ∩ D'.filter (v ∈ ·) :=
    filter_inter_distrib _ _ _
  rw [deg, deg, deg, deg, h1, h2]
  exact card_symmDiff_add _ _

theorem IsEven.symmDiff {D D' : Finset (Sym2 V)} (h : IsEven D) (h' : IsEven D') :
    IsEven (D ∆ D') := by
  intro v
  have := deg_symmDiff D D' v
  have a := h v
  have b := h' v
  rw [Nat.even_iff] at a b ⊢
  omega

theorem IsEven.union {D D' : Finset (Sym2 V)} (h : IsEven D) (h' : IsEven D')
    (hd : Disjoint D D') : IsEven (D ∪ D') := by
  rw [← symmDiff_eq_union hd]; exact h.symmDiff h'

theorem isEven_empty : IsEven (∅ : Finset (Sym2 V)) := fun v ↦ by simp [deg]

theorem deg_singleton (u w v : V) :
    deg {s(u, w)} v = if v = u ∨ v = w then 1 else 0 := by
  rw [deg, filter_singleton]
  simp only [Sym2.mem_iff]
  split_ifs <;> simp_all

theorem sum_deg (S : Finset V) (D : Finset (Sym2 V)) :
    ∑ v ∈ S, deg D v = ∑ e ∈ D, #(S.filter (· ∈ e)) := by
  simp only [deg, card_filter]
  exact sum_comm

theorem card_filter_mem_mk (S : Finset V) {a b : V} (hab : a ≠ b) :
    #(S.filter (· ∈ s(a, b))) = (if a ∈ S then 1 else 0) + (if b ∈ S then 1 else 0) := by
  have : S.filter (· ∈ s(a, b)) = S.filter (· = a) ∪ S.filter (· = b) := by
    ext x; simp [Sym2.mem_iff, and_or_left]
  rw [this, card_union_of_disjoint, filter_eq', filter_eq']
  · split_ifs <;> simp
  · rw [disjoint_filter]
    rintro x - rfl rfl
    exact hab rfl

theorem card_filter_mem_le_two (S : Finset V) (e : Sym2 V) : #(S.filter (· ∈ e)) ≤ 2 := by
  obtain ⟨a, b, rfl⟩ := sym2_cases e
  calc #(S.filter (· ∈ s(a, b))) ≤ #({a, b} : Finset V) :=
        card_le_card fun x hx ↦ by
          simp only [mem_filter, Sym2.mem_iff] at hx
          simp only [mem_insert, mem_singleton]
          exact hx.2
    _ ≤ 2 := card_le_two

theorem sum_deg_univ [Fintype V] {D : Finset (Sym2 V)} (hD : NoLoops D) :
    ∑ v, deg D v = 2 * #D := by
  rw [sum_deg, sum_congr rfl fun e he ↦ ?_, sum_const, smul_eq_mul, mul_comm]
  obtain ⟨a, b, rfl⟩ := sym2_cases e
  rw [card_filter_mem_mk _ (hD.ne he)]
  simp

/-- Every cut of an even set has even size. -/
theorem IsEven.even_cut {D : Finset (Sym2 V)} (h : IsEven D) (S : Finset V) :
    Even #(D.filter fun e ↦ #(S.filter (· ∈ e)) = 1) := by
  have h1 : Even (∑ v ∈ S, deg D v) := even_sum _ fun v _ ↦ h v
  rw [sum_deg] at h1
  have h2 : ∑ e ∈ D, #(S.filter (· ∈ e)) =
      #(D.filter fun e ↦ #(S.filter (· ∈ e)) = 1) +
        2 * #(D.filter fun e ↦ #(S.filter (· ∈ e)) = 2) := by
    rw [card_filter, card_filter, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    have := card_filter_mem_le_two S e
    generalize #(S.filter (· ∈ e)) = k at this ⊢
    interval_cases k <;> simp
  rw [h2, Nat.even_add] at h1
  exact h1.2 (even_two_mul _)

/-- At a vertex of degree `2`, the two edges are in series. -/
theorem deg_eq_two_series {E D : Finset (Sym2 V)} {x : V} (hx : deg E x = 2) (hD : D ⊆ E)
    (hev : IsEven D) {e f : Sym2 V} (he : e ∈ E) (hf : f ∈ E) (hxe : x ∈ e) (hxf : x ∈ f) :
    e ∈ D ↔ f ∈ D := by
  have hsub : D.filter (x ∈ ·) ⊆ E.filter (x ∈ ·) := filter_subset_filter _ hD
  have hev' := hev x
  rw [deg] at hx hev'
  have hcases : #(D.filter (x ∈ ·)) = 0 ∨ #(D.filter (x ∈ ·)) = 2 := by
    have := card_le_card hsub
    rw [Nat.even_iff] at hev'
    omega
  rcases hcases with h | h
  · rw [card_eq_zero, filter_eq_empty_iff] at h
    exact ⟨fun h' ↦ absurd hxe (h h'), fun h' ↦ absurd hxf (h h')⟩
  · have := eq_of_subset_of_card_le hsub (by omega)
    have he' : e ∈ D.filter (x ∈ ·) := this ▸ mem_filter.2 ⟨he, hxe⟩
    have hf' : f ∈ D.filter (x ∈ ·) := this ▸ mem_filter.2 ⟨hf, hxf⟩
    exact ⟨fun _ ↦ (mem_filter.1 hf').1, fun _ ↦ (mem_filter.1 he').1⟩

/-- The degree of `x` in the edge set of a trail. -/
theorem deg_edges {G : SimpleGraph V} {u w : V} {p : G.Walk u w} (hp : p.IsTrail) (x : V) :
    deg p.edges.toFinset x = p.edges.countP (x ∈ ·) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hp.edges_nodup.filter _),
    deg]
  congr 1
  ext e
  simp

/-- The edge set of a path from `u` to `w ≠ u`, closed up by the edge `uw`, is even. -/
theorem isEven_insert_path {G : SimpleGraph V} {u w : V} {p : G.Walk u w} (hp : p.IsTrail)
    (huw : u ≠ w) (hnot : s(u, w) ∉ p.edges) : IsEven (insert s(u, w) p.edges.toFinset) := by
  intro x
  rw [insert_eq, deg_union (disjoint_singleton_left.2 (by simpa using hnot)), deg_singleton,
    deg_edges hp]
  have := hp.even_countP_edges_iff x
  split_ifs with hx
  · rw [add_comm, Nat.even_add_one]
    intro h
    have := this.1 h huw
    tauto
  · rw [zero_add, this]
    intro _
    tauto

/-! ### The rank of a graph -/

section Rank

variable [Fintype V]

omit [Fintype V] [DecidableEq V] in
variable [Finite V] in
theorem card_cc_le (G : SimpleGraph V) : Nat.card G.ConnectedComponent ≤ Nat.card V :=
  Nat.card_le_card_of_surjective G.connectedComponentMk fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩

omit [DecidableEq V] in
theorem grank_empty : grank (∅ : Finset (Sym2 V)) = 0 := by
  rw [grank, rank, coe_empty, fromEdgeSet_empty]
  have : Nat.card (⊥ : SimpleGraph V).ConnectedComponent = Nat.card V := by
    refine (Nat.card_eq_of_bijective (⊥ : SimpleGraph V).connectedComponentMk ⟨?_, ?_⟩).symm
    · intro x y h
      exact reachable_bot.1 (ConnectedComponent.exact h)
    · exact fun c ↦ c.ind fun v ↦ ⟨v, rfl⟩
  omega

omit [Fintype V] in
/-- Reachability after adding the edge `uv`. -/
theorem reachable_insert {A : Finset (Sym2 V)} {u v x y : V} :
    (fromEdgeSet (↑(insert s(u, v) A) : Set (Sym2 V))).Reachable x y ↔
      (fromEdgeSet (A : Set (Sym2 V))).Reachable x y ∨
      ((fromEdgeSet (A : Set (Sym2 V))).Reachable x u ∧
        (fromEdgeSet (A : Set (Sym2 V))).Reachable v y) ∨
      ((fromEdgeSet (A : Set (Sym2 V))).Reachable x v ∧
        (fromEdgeSet (A : Set (Sym2 V))).Reachable u y) := by
  set G := fromEdgeSet (A : Set (Sym2 V))
  set G' := fromEdgeSet (↑(insert s(u, v) A) : Set (Sym2 V))
  have hle : G ≤ G' := fromEdgeSet_mono (by simp)
  have huv : G'.Reachable u v := by
    by_cases h : u = v
    · rw [h]
    · exact ((fromEdgeSet_adj _).2 ⟨by simp, h⟩).reachable
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Or.inl (Reachable.refl _)
    | @tail b c _ hbc ih =>
      rw [fromEdgeSet_adj, coe_insert, Set.mem_insert_iff] at hbc
      obtain ⟨hmem | hmem, hne⟩ := hbc
      · rw [Sym2.eq_iff] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h | ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inr (Or.inl ⟨h, Reachable.refl _⟩)
          · exact Or.inr (Or.inl ⟨h1, Reachable.refl _⟩)
          · exact Or.inl h1
        · rcases ih with h | ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inr (Or.inr ⟨h, Reachable.refl _⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, Reachable.refl _⟩)
      · have hadj : G.Adj b c := (fromEdgeSet_adj _).2 ⟨hmem, hne⟩
        rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h.trans hadj.reachable)
        · exact Or.inr (Or.inl ⟨h1, h2.trans hadj.reachable⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.trans hadj.reachable⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono hle
    · exact ((h1.mono hle).trans huv).trans (h2.mono hle)
    · exact ((h1.mono hle).trans huv.symm).trans (h2.mono hle)

omit [Fintype V] in
variable [Finite V] in
open scoped Classical in
theorem card_cc_insert (A : Finset (Sym2 V)) (u v : V) :
    Nat.card (fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent =
      Nat.card (fromEdgeSet (↑(insert s(u, v) A) : Set (Sym2 V))).ConnectedComponent +
        if (fromEdgeSet (A : Set (Sym2 V))).Reachable u v then 0 else 1 := by
  set G := fromEdgeSet (A : Set (Sym2 V))
  set G' := fromEdgeSet (↑(insert s(u, v) A) : Set (Sym2 V))
  have hle : G ≤ G' := fromEdgeSet_mono (by simp)
  set f := ConnectedComponent.map (Hom.ofLE hle)
  have hf : ∀ x, f (G.connectedComponentMk x) = G'.connectedComponentMk x := fun x ↦ rfl
  have hsurj : Function.Surjective f := fun c ↦ c.ind fun x ↦ ⟨_, hf x⟩
  split_ifs with hr
  · rw [add_zero]
    refine Nat.card_eq_of_bijective f ⟨fun c₁ c₂ h ↦ ?_, hsurj⟩
    induction c₁ using ConnectedComponent.ind with | _ x =>
    induction c₂ using ConnectedComponent.ind with | _ y =>
    rw [hf, hf, ConnectedComponent.eq, reachable_insert] at h
    apply ConnectedComponent.sound
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact (h1.trans hr).trans h2
    · exact (h1.trans hr.symm).trans h2
  · have huv : u ≠ v := fun h ↦ hr (h ▸ Reachable.refl _)
    set a := G.connectedComponentMk v
    let g : {c : G.ConnectedComponent // c ≠ a} → G'.ConnectedComponent := fun c ↦ f c.val
    have hg : Function.Bijective g := by
      constructor
      · rintro ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ h
        simp only [g] at h
        induction c₁ using ConnectedComponent.ind with | _ x =>
        induction c₂ using ConnectedComponent.ind with | _ y =>
        rw [hf, hf, ConnectedComponent.eq, reachable_insert] at h
        rw [Subtype.mk.injEq]
        apply ConnectedComponent.sound
        rcases h with h | ⟨-, h2⟩ | ⟨h1, -⟩
        · exact h
        · exact absurd (ConnectedComponent.sound h2.symm) h₂
        · exact absurd (ConnectedComponent.sound h1) h₁
      · intro c
        induction c using ConnectedComponent.ind with | _ z =>
        by_cases hz : G.connectedComponentMk z = a
        · refine ⟨⟨G.connectedComponentMk u, fun h ↦ hr (ConnectedComponent.exact h)⟩, ?_⟩
          simp only [g, hf]
          apply ConnectedComponent.sound
          have h1 : G'.Reachable z v := (ConnectedComponent.exact hz).mono hle
          have h2 : G'.Reachable u v := ((fromEdgeSet_adj _).2 ⟨by simp, huv⟩).reachable
          exact h2.trans h1.symm
        · exact ⟨⟨_, hz⟩, hf z⟩
    rw [← Nat.card_eq_of_bijective g hg, ← Finite.card_option,
      Nat.card_congr (Equiv.optionSubtypeNe a)]

open scoped Classical in
theorem grank_insert (A : Finset (Sym2 V)) (u v : V) :
    grank (insert s(u, v) A) =
      grank A + if (fromEdgeSet (A : Set (Sym2 V))).Reachable u v then 0 else 1 := by
  have h1 := card_cc_insert A u v
  have h2 := card_cc_le (fromEdgeSet (A : Set (Sym2 V)))
  unfold grank rank
  split_ifs at h1 ⊢ <;> omega

theorem grank_insert_le (A : Finset (Sym2 V)) (e : Sym2 V) :
    grank (insert e A) ≤ grank A + 1 := by
  obtain ⟨u, v, rfl⟩ := sym2_cases e
  rw [grank_insert]
  split_ifs <;> omega

theorem grank_le_insert (A : Finset (Sym2 V)) (e : Sym2 V) : grank A ≤ grank (insert e A) := by
  obtain ⟨u, v, rfl⟩ := sym2_cases e
  rw [grank_insert]
  omega

omit [DecidableEq V] in
theorem grank_mono {A B : Finset (Sym2 V)} (h : A ⊆ B) : grank A ≤ grank B := by
  classical
  rw [← union_sdiff_of_subset h]
  generalize B \ A = X
  induction X using Finset.induction_on with
  | empty => simp
  | insert e X _ ih =>
    rw [union_insert]
    exact ih.trans (grank_le_insert _ _)

theorem grank_dim {A B : Finset (Sym2 V)} (h : A ⊆ B) (e : Sym2 V) :
    grank (insert e B) + grank A ≤ grank (insert e A) + grank B := by
  obtain ⟨u, v, rfl⟩ := sym2_cases e
  rw [grank_insert, grank_insert]
  have hm : (fromEdgeSet (A : Set (Sym2 V))).Reachable u v →
      (fromEdgeSet (B : Set (Sym2 V))).Reachable u v :=
    Reachable.mono (fromEdgeSet_mono (coe_subset.2 h))
  split_ifs with h1 h2 h2
  · omega
  · omega
  · exact absurd (hm h2) h1
  · omega

theorem grank_submod (A B : Finset (Sym2 V)) :
    grank (A ∪ B) + grank (A ∩ B) ≤ grank A + grank B := by
  have key : ∀ X C : Finset (Sym2 V), C ⊆ A →
      grank (A ∪ X) + grank C ≤ grank (C ∪ X) + grank A := by
    intro X C hC
    induction X using Finset.induction_on with
    | empty => simp only [union_empty]; omega
    | insert e X _ ih =>
      rw [union_insert, union_insert]
      have := grank_dim (union_subset_union hC (subset_refl X)) e
      omega
  have := key B (A ∩ B) inter_subset_left
  rw [union_eq_right.2 inter_subset_right] at this
  omega

theorem isRank_grank : IsRank (grank (V := V)) :=
  ⟨grank_empty, fun _ _ h ↦ grank_mono h, grank_insert_le, grank_submod⟩

/-! ### Even sets of a graph -/

/-- The even sets of `A` number `2 ^ (|A| - r(A))`. -/
theorem card_evens (A : Finset (Sym2 V)) (hA : NoLoops A) :
    #(evens IsEven A) = 2 ^ (#A - grank A) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [grank_empty]
    have : evens IsEven (∅ : Finset (Sym2 V)) = {∅} := by
      ext D
      simp only [mem_evens, subset_empty, mem_singleton, and_iff_left_iff_imp]
      rintro rfl
      exact isEven_empty
    simp [this]
  | insert e A he ih =>
    have hA' : NoLoops A := hA.mono (subset_insert e A)
    have hle := isRank_grank.le_card A
    obtain ⟨u, v, rfl⟩ := sym2_cases e
    have huv : u ≠ v := hA.ne (mem_insert_self _ _)
    rw [card_insert_of_notMem he, grank_insert]
    split_ifs with hr
    · obtain ⟨p, hp⟩ := hr.exists_isPath
      have hPA : p.edges.toFinset ⊆ A := by
        intro e' he'
        have := p.edges_subset_edgeSet (List.mem_toFinset.1 he')
        rw [edgeSet_fromEdgeSet] at this
        exact this.1
      have hnot : s(u, v) ∉ p.edges := fun h ↦ he (hPA (List.mem_toFinset.2 h))
      set P0 := insert s(u, v) p.edges.toFinset
      have hP0 : IsEven P0 := isEven_insert_path hp.isTrail huv hnot
      have hP0e : s(u, v) ∈ P0 := mem_insert_self _ _
      have hsplit : evens IsEven (insert s(u, v) A) =
          evens IsEven A ∪ (evens IsEven A).image (P0 ∆ ·) := by
        ext D
        simp only [mem_union, mem_image, mem_evens]
        constructor
        · rintro ⟨hD, hev⟩
          by_cases heD : s(u, v) ∈ D
          · right
            refine ⟨P0 ∆ D, ⟨fun x hx ↦ ?_, hP0.symmDiff hev⟩, by simp⟩
            rw [mem_symmDiff] at hx
            rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
            · rw [mem_insert] at hx1
              rcases hx1 with rfl | hx1
              · exact absurd heD hx2
              · exact hPA hx1
            · have := hD hx1
              rw [mem_insert] at this
              rcases this with rfl | h
              · exact absurd hP0e hx2
              · exact h
          · left
            refine ⟨fun x hx ↦ ?_, hev⟩
            have := hD hx
            rw [mem_insert] at this
            rcases this with rfl | h
            · exact absurd hx heD
            · exact h
        · rintro (⟨hD, hev⟩ | ⟨D', ⟨hD', hev'⟩, rfl⟩)
          · exact ⟨hD.trans (subset_insert _ _), hev⟩
          · refine ⟨symmDiff_subset_union.trans (union_subset ?_ ?_), hP0.symmDiff hev'⟩
            · exact insert_subset_insert _ hPA
            · exact hD'.trans (subset_insert _ _)
      have hdisj : Disjoint (evens IsEven A) ((evens IsEven A).image (P0 ∆ ·)) := by
        rw [Finset.disjoint_left]
        intro D hD hD'
        obtain ⟨D', hD'', rfl⟩ := mem_image.1 hD'
        have h1 : s(u, v) ∉ D' := fun h ↦ he ((mem_evens.1 hD'').1 h)
        have h2 : s(u, v) ∈ P0 ∆ D' := mem_symmDiff.2 (Or.inl ⟨hP0e, h1⟩)
        exact he ((mem_evens.1 hD).1 h2)
      rw [hsplit, card_union_of_disjoint hdisj,
        card_image_of_injective _ (symmDiff_right_injective _), ih hA', add_zero,
        show #A + 1 - grank A = (#A - grank A) + 1 by omega, pow_succ]
      ring
    · have hsame : evens IsEven (insert s(u, v) A) = evens IsEven A := by
        ext D
        simp only [mem_evens]
        constructor
        · rintro ⟨hD, hev⟩
          refine ⟨fun x hx ↦ ?_, hev⟩
          have := hD hx
          rw [mem_insert] at this
          rcases this with rfl | h
          · exfalso
            classical
            set S := univ.filter fun y ↦ (fromEdgeSet (A : Set (Sym2 V))).Reachable u y
            have hcut := hev.even_cut S
            have hone : D.filter (fun e ↦ #(S.filter (· ∈ e)) = 1) = {s(u, v)} := by
              ext e
              simp only [mem_filter, mem_singleton]
              constructor
              · rintro ⟨heD, h1⟩
                by_contra hne
                have heA : e ∈ A := by
                  have := hD heD
                  rw [mem_insert] at this
                  exact this.resolve_left hne
                obtain ⟨a, b, rfl⟩ := sym2_cases e
                have hab : a ≠ b := hA'.ne heA
                have hadj : (fromEdgeSet (A : Set (Sym2 V))).Adj a b :=
                  (fromEdgeSet_adj _).2 ⟨heA, hab⟩
                rw [card_filter_mem_mk S hab] at h1
                simp only [S, mem_filter, mem_univ, true_and] at h1
                have : (fromEdgeSet (A : Set (Sym2 V))).Reachable u a ↔
                    (fromEdgeSet (A : Set (Sym2 V))).Reachable u b :=
                  ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.reachable.symm⟩
                split_ifs at h1 <;> tauto
              · rintro rfl
                refine ⟨hx, ?_⟩
                rw [card_filter_mem_mk S huv]
                simp [S, hr]
            rw [hone, card_singleton] at hcut
            exact Nat.not_even_one hcut
          · exact h
        · rintro ⟨hD, hev⟩
          exact ⟨hD.trans (subset_insert _ _), hev⟩
      rw [hsame, ih hA']
      congr 1
      omega

theorem binary_grank {E : Finset (Sym2 V)} (hE : NoLoops E) : Binary E grank IsEven where
  rank := isRank_grank
  empty := isEven_empty
  symmDiff := fun _ _ h h' ↦ h.symmDiff h'
  count := fun A hA ↦ card_evens A (hE.mono hA)

omit [Fintype V] in
/-- A simple graph has no even sets of size `1` or `2`. -/
theorem simple_isEven {E : Finset (Sym2 V)} (hE : NoLoops E) : Simple E IsEven := by
  intro D hD hev hne
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he⟩ := hne
  obtain ⟨a, b, rfl⟩ := sym2_cases e
  have hab : a ≠ b := hE.ne (hD he)
  have hother : ∀ x, x = a ∨ x = b → ∃ f ∈ D, f ≠ s(a, b) ∧ x ∈ f := by
    intro x hx
    have hx' : s(a, b) ∈ D.filter (x ∈ ·) := mem_filter.2 ⟨he, by rcases hx with rfl | rfl <;> simp⟩
    have h2 : 2 ≤ deg D x := by
      have h1 : 1 ≤ deg D x := card_pos.2 ⟨_, hx'⟩
      have := hev x
      rw [Nat.even_iff] at this
      omega
    obtain ⟨f, hf, hfne⟩ := exists_mem_ne (s := D.filter (x ∈ ·)) (by rw [deg] at h2; omega)
      (s(a, b))
    rw [mem_filter] at hf
    exact ⟨f, hf.1, hfne, hf.2⟩
  obtain ⟨f, hf, hfne, haf⟩ := hother a (Or.inl rfl)
  obtain ⟨g, hg, hgne, hbg⟩ := hother b (Or.inr rfl)
  have hfg : f = g := by
    have h1 : #(D.erase s(a, b)) ≤ 1 := by rw [card_erase_of_mem he]; omega
    exact card_le_one.1 h1 f (mem_erase.2 ⟨hfne, hf⟩) g (mem_erase.2 ⟨hgne, hg⟩)
  subst hfg
  exact hfne ((Sym2.mem_and_mem_iff hab).1 ⟨haf, hbg⟩)

omit [DecidableEq V] in
/-- The Tutte polynomial of a graph is that of its cycle matroid. -/
theorem tutte_eq_tp (G : SimpleGraph V) (E : Finset (Sym2 V))
    (hE : (E : Set (Sym2 V)) = G.edgeSet) : tutte G = tp E grank := by
  have hG : fromEdgeSet (E : Set (Sym2 V)) = G := by rw [hE, fromEdgeSet_edgeSet]
  unfold tutte tp
  simp only
  have hfin : (letI : Fintype G.edgeSet := Fintype.ofFinite _; G.edgeFinset) = E := by
    ext e
    simp [← hE]
  rw [hfin]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [grank, hG]
  rfl

end Rank

end LittleGrasshopper.Tutte
