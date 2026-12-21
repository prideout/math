/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Tutte.Graphic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cycles, circuits and connectivity of graphs

- The edge set of a cycle is a circuit (a minimal nonempty even set), and every circuit is
  the edge set of a cycle (`isCircuit_of_isCycle`, `exists_isCycle_of_isCircuit`). So a
  graph has a cycle of length at least `6` exactly when its cycle matroid has a circuit with
  at least `6` elements (`hasLongCycle_iff`).
- Splitting the edges at one vertex splits the rank (`grank_add_le_of_cut`), so in a
  connected cycle matroid any nonempty proper edge set shares two vertices with its
  complement (`exists_two_shared`).
- A connected cycle matroid has rank one less than the number of vertices that it touches
  (`grank_conn`).
-/

@[expose] public section

namespace LittleGrasshopper.Tutte

open Finset SimpleGraph
open scoped symmDiff

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The vertices touched by `E`. -/
def supp (E : Finset (Sym2 V)) : Finset V := univ.filter fun v ↦ ∃ e ∈ E, v ∈ e

omit [Fintype V] [DecidableEq V] in
theorem edges_subset {E : Finset (Sym2 V)} {u w : V} [DecidableEq V]
    (p : (fromEdgeSet (E : Set (Sym2 V))).Walk u w) : p.edges.toFinset ⊆ E := by
  intro e he
  have := p.edges_subset_edgeSet (List.mem_toFinset.1 he)
  rw [edgeSet_fromEdgeSet] at this
  exact this.1

omit [Fintype V] [DecidableEq V] in
variable [Finite V] in
/-- A set of vertices that are reachable from each other lies in one component. -/
theorem card_cc_add_card_le (G : SimpleGraph V) (S : Finset V) (hne : S.Nonempty)
    (hS : ∀ x ∈ S, ∀ y ∈ S, G.Reachable x y) :
    Nat.card G.ConnectedComponent + #S ≤ Nat.card V + 1 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨s0, hs0⟩ := hne
  set T := (univ \ S) ∪ {s0}
  have hsurj : Function.Surjective fun x : T ↦ G.connectedComponentMk x.val := by
    intro c
    induction c using ConnectedComponent.ind with | _ y =>
    by_cases hy : y ∈ S
    · exact ⟨⟨s0, mem_union_right _ (mem_singleton_self _)⟩,
        ConnectedComponent.sound (hS s0 hs0 y hy)⟩
    · exact ⟨⟨y, mem_union_left _ (mem_sdiff.2 ⟨mem_univ _, hy⟩)⟩, rfl⟩
  have h1 := Nat.card_le_card_of_surjective _ hsurj
  rw [Nat.card_eq_fintype_card (α := T), Fintype.card_coe] at h1
  have h2 : #T ≤ #(univ \ S) + 1 := (card_union_le _ _).trans (by rw [card_singleton])
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at h2
  have h3 := card_le_univ S
  rw [Nat.card_eq_fintype_card (α := V)]
  omega

/-! ### Cycles and circuits -/

omit [Fintype V] in
variable [Finite V] in
/-- The edge set of a cycle is a circuit. -/
theorem isCircuit_of_isCycle {E : Finset (Sym2 V)} (hE : NoLoops E) {v : V}
    {p : (fromEdgeSet (E : Set (Sym2 V))).Walk v v} (hp : p.IsCycle) :
    p.edges.toFinset ⊆ E ∧ #p.edges.toFinset = p.length ∧ IsCircuit IsEven p.edges.toFinset := by
  have := Fintype.ofFinite V
  set D := p.edges.toFinset
  have hDE : D ⊆ E := edges_subset p
  have hcard : #D = p.length := by
    rw [List.toFinset_card_of_nodup hp.isCircuit.isTrail.edges_nodup, Walk.length_edges]
  have hev : IsEven D := by
    intro x
    rw [deg_edges hp.isCircuit.isTrail, hp.isCircuit.isTrail.even_countP_edges_iff]
    intro h; exact absurd rfl h
  have h3 := hp.isCircuit.three_le_length
  refine ⟨hDE, hcard, (binary_grank hE).isCircuit_of_card_le hDE hev
    (card_pos.1 (by omega)) ?_⟩
  -- the cycle's vertices are connected by its edges
  set H := fromEdgeSet (D : Set (Sym2 V))
  have htr : ∀ e ∈ p.edges, e ∈ H.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    exact ⟨List.mem_toFinset.2 he, (fromEdgeSet _).not_isDiag_of_mem_edgeSet
      (p.edges_subset_edgeSet he)⟩
  set q := p.transfer H htr
  set S := p.support.tail.toFinset
  have hS : #S = p.length := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail, Walk.length_support]
    rfl
  have hreach : ∀ x ∈ S, H.Reachable v x := by
    intro x hx
    have : x ∈ q.support := by
      rw [Walk.support_transfer]
      exact List.mem_of_mem_tail (List.mem_toFinset.1 hx)
    exact (q.takeUntil x this).reachable
  have hle := card_cc_add_card_le H S (card_pos.1 (by omega)) fun x hx y hy ↦
    (hreach x hx).symm.trans (hreach y hy)
  have hcc := card_cc_le H
  have : grank D = Nat.card V - Nat.card H.ConnectedComponent := rfl
  omega

omit [Fintype V] in
variable [Finite V] in
/-- Every circuit is the edge set of a cycle. -/
theorem exists_isCycle_of_isCircuit {E : Finset (Sym2 V)} (hE : NoLoops E) {D : Finset (Sym2 V)}
    (hD : D ⊆ E) (hc : IsCircuit IsEven D) :
    ∃ (v : V) (p : (fromEdgeSet (E : Set (Sym2 V))).Walk v v), p.IsCycle ∧
      p.edges.toFinset = D := by
  have := Fintype.ofFinite V
  set H := fromEdgeSet (D : Set (Sym2 V))
  have hDl : NoLoops D := hE.mono hD
  have hcyc : ¬H.IsAcyclic := by
    intro hac
    have h1 := hac.ncard_edgeSet_add_card_connectedComponent
    have hedge : H.edgeSet = D := by
      rw [edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, mem_coe, Sym2.mem_diagSet]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hDl e h⟩⟩
    rw [hedge, Set.ncard_coe_finset] at h1
    have h2 : grank D = #D := by
      have : grank D = Nat.card V - Nat.card H.ConnectedComponent := rfl
      omega
    have h3 := (binary_grank hE).count D hD
    rw [h2, Nat.sub_self, pow_zero] at h3
    have h4 : ({∅, D} : Finset (Finset (Sym2 V))) ⊆ evens IsEven D := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_evens.2 ⟨empty_subset _, isEven_empty⟩
      · exact mem_evens.2 ⟨subset_rfl, hc.1⟩
    have := card_le_card h4
    rw [card_pair (Ne.symm hc.2.1.ne_empty), h3] at this
    omega
  obtain ⟨w, c, hc'⟩ := not_isAcyclic_iff_exists_isCycle.1 hcyc
  have htr : ∀ e ∈ c.edges, e ∈ (fromEdgeSet (E : Set (Sym2 V))).edgeSet := by
    intro e he
    have := c.edges_subset_edgeSet he
    rw [edgeSet_fromEdgeSet] at this ⊢
    exact ⟨hD this.1, this.2⟩
  refine ⟨w, c.transfer _ htr, hc'.transfer htr, ?_⟩
  have h := isCircuit_of_isCycle hE (hc'.transfer htr)
  rw [Walk.edges_transfer] at h ⊢
  refine hc.eq (edges_subset c) h.2.2.1 h.2.2.2.1

omit [Fintype V] in
variable [Finite V] in
theorem hasLongCycle_iff {E : Finset (Sym2 V)} (hE : NoLoops E) :
    hasLongCycle (fromEdgeSet (E : Set (Sym2 V))) ↔ ∃ D ⊆ E, IsCircuit IsEven D ∧ 6 ≤ #D := by
  constructor
  · rintro ⟨v, p, hp, hlen⟩
    obtain ⟨h1, h2, h3⟩ := isCircuit_of_isCycle hE hp
    exact ⟨_, h1, h3, h2 ▸ hlen⟩
  · rintro ⟨D, hD, hc, h6⟩
    obtain ⟨v, p, hp, hpD⟩ := exists_isCycle_of_isCircuit hE hD hc
    obtain ⟨-, h2, -⟩ := isCircuit_of_isCycle hE hp
    rw [hpD] at h2
    exact ⟨v, p, hp, h2 ▸ h6⟩

theorem hasLongCycle_of_c6 {E : Finset (Sym2 V)} (hE : NoLoops E) (h : 0 < c6 E IsEven) :
    hasLongCycle (fromEdgeSet (E : Set (Sym2 V))) := by
  obtain ⟨D, hD⟩ := card_pos.1 h
  rw [mem_filter, mem_powersetCard] at hD
  exact (hasLongCycle_iff hE).2 ⟨D, hD.1.1, hD.2, hD.1.2.ge⟩

/-! ### Separations at a vertex -/

/-- If the edges `A` and `E \ A` share at most the vertex `w`, the rank splits. -/
theorem grank_add_le_of_cut {E A : Finset (Sym2 V)} (hE : NoLoops E) (hA : A ⊆ E) (w : V)
    (hw : ∀ v, (∃ e ∈ A, v ∈ e) → (∃ e ∈ E \ A, v ∈ e) → v = w) :
    grank A + grank (E \ A) ≤ grank E := by
  have hb := binary_grank hE
  have hsplit : ∀ D ∈ evens IsEven E, IsEven (D ∩ A) := by
    intro D hD
    rw [mem_evens] at hD
    have hoff : ∀ x, x ≠ w → Even (deg (D ∩ A) x) := by
      intro x hx
      by_cases hxA : ∃ e ∈ A, x ∈ e
      · have : (D ∩ A).filter (x ∈ ·) = D.filter (x ∈ ·) := by
          ext e
          simp only [mem_filter, mem_inter]
          constructor
          · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨⟨h1, ?_⟩, h2⟩
            by_contra heA
            exact hx (hw x hxA ⟨e, mem_sdiff.2 ⟨hD.1 h1, heA⟩, h2⟩)
        rw [deg, this]
        exact hD.2 x
      · have : (D ∩ A).filter (x ∈ ·) = ∅ := by
          rw [filter_eq_empty_iff]
          intro e he hxe
          exact hxA ⟨e, (mem_inter.1 he).2, hxe⟩
        rw [deg, this, card_empty]
        exact ⟨0, rfl⟩
    intro x
    by_cases hx : x = w
    · subst hx
      have h1 := sum_deg_univ (hE.mono (inter_subset_right.trans hA) : NoLoops (D ∩ A))
      rw [← add_sum_erase _ _ (mem_univ x)] at h1
      have h2 : Even (∑ y ∈ univ.erase x, deg (D ∩ A) y) :=
        even_sum _ fun y hy ↦ hoff y (ne_of_mem_erase hy)
      have h3 : Even (deg (D ∩ A) x + ∑ y ∈ univ.erase x, deg (D ∩ A) y) := by
        rw [h1]; exact even_two_mul _
      exact (Nat.even_add.1 h3).2 h2
    · exact hoff x hx
  have hsub : evens IsEven E ⊆ (evens IsEven A ×ˢ evens IsEven (E \ A)).image
      (fun p ↦ p.1 ∪ p.2) := by
    intro D hD
    have h1 := hsplit D hD
    have hD' := mem_evens.1 hD
    refine mem_image.2 ⟨(D ∩ A, D \ A), mem_product.2 ⟨mem_evens.2 ⟨inter_subset_right, h1⟩,
      mem_evens.2 ⟨sdiff_subset_sdiff hD'.1 subset_rfl, ?_⟩⟩, ?_⟩
    · have : D \ A = D ∆ (D ∩ A) := by
        ext e; simp only [mem_sdiff, mem_symmDiff, mem_inter]; tauto
      rw [this]
      exact hD'.2.symmDiff h1
    · simp only
      ext e; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h1 := (card_le_card hsub).trans card_image_le
  rw [card_product, hb.count E subset_rfl, hb.count A hA, hb.count _ sdiff_subset,
    ← pow_add] at h1
  have h2 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h1
  have h3 := card_sdiff_add_card_eq_card hA
  have := isRank_grank.le_card A
  have := isRank_grank.le_card (E \ A)
  have := isRank_grank.le_card E
  have := isRank_grank.submod A (E \ A)
  rw [union_sdiff_of_subset hA, inter_sdiff_self, grank_empty] at this
  omega

/-- In a connected cycle matroid, a nonempty proper set of edges shares two vertices with
the other edges. -/
theorem exists_two_shared {E A : Finset (Sym2 V)} (hE : NoLoops E) (hc : Conn E grank)
    (hA : A ⊆ E) (hne : A.Nonempty) (hne' : A ≠ E) (w : V) :
    ∃ v, v ≠ w ∧ (∃ e ∈ A, v ∈ e) ∧ (∃ e ∈ E \ A, v ∈ e) := by
  by_contra h
  push Not at h
  have h1 := grank_add_le_of_cut hE hA w fun v hv hv' ↦ by
    by_contra hvw
    obtain ⟨e, he, hve⟩ := hv'
    exact h v hvw hv e he hve
  have h2 := hc A hA hne hne'
  omega

omit [Fintype V] in
theorem eq_of_reachable_of_notMem_supp [Fintype V] {E : Finset (Sym2 V)} {x y : V}
    (hx : x ∉ supp E) (h : (fromEdgeSet (E : Set (Sym2 V))).Reachable x y) : x = y := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ =>
    exfalso
    rw [fromEdgeSet_adj] at hadj
    exact hx (mem_filter.2 ⟨mem_univ _, _, hadj.1, Sym2.mem_mk_left _ _⟩)

omit [Fintype V] in
theorem mem_supp [Fintype V] {E : Finset (Sym2 V)} {v : V} :
    v ∈ supp E ↔ ∃ e ∈ E, v ∈ e := by
  simp [supp]

/-- A connected cycle matroid has rank one less than the number of vertices it touches. -/
theorem grank_conn {E : Finset (Sym2 V)} (hE : NoLoops E) (hc : Conn E grank)
    (hne : E.Nonempty) : grank E + 1 = #(supp E) := by
  set H := fromEdgeSet (E : Set (Sym2 V))
  have hadj : ∀ e ∈ E, ∀ a b, e = s(a, b) → H.Reachable a b := by
    rintro e he a b rfl
    exact ((fromEdgeSet_adj _).2 ⟨he, hE.ne he⟩).reachable
  have hconn : ∀ x ∈ supp E, ∀ y ∈ supp E, H.Reachable x y := by
    intro x hx y hy
    by_contra hxy
    classical
    set S := univ.filter fun z ↦ H.Reachable x z
    have hclosed : ∀ e ∈ E, ∀ a ∈ e, ∀ b ∈ e, a ∈ S → b ∈ S := by
      intro e he a ha b hb haS
      obtain ⟨c, d, rfl⟩ := sym2_cases e
      simp only [S, mem_filter, mem_univ, true_and] at haS ⊢
      have hcd := hadj _ he c d rfl
      rw [Sym2.mem_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact haS
      · exact haS.trans hcd
      · exact haS.trans hcd.symm
      · exact haS
    set A := E.filter fun e ↦ ∃ v ∈ e, v ∈ S
    obtain ⟨ex, hex, hxe⟩ := mem_supp.1 hx
    obtain ⟨ey, hey, hye⟩ := mem_supp.1 hy
    have hxS : x ∈ S := by simp [S]
    have hyS : y ∉ S := by simpa [S] using hxy
    have hA : A ⊆ E := filter_subset _ _
    have hAne : A.Nonempty := ⟨ex, mem_filter.2 ⟨hex, x, hxe, hxS⟩⟩
    have hAE : A ≠ E := by
      intro h
      have : ey ∈ A := h ▸ hey
      obtain ⟨v, hv, hvS⟩ := (mem_filter.1 this).2
      exact hyS (hclosed ey hey v hv y hye hvS)
    obtain ⟨v, -, ⟨e1, he1, hv1⟩, ⟨e2, he2, hv2⟩⟩ := exists_two_shared hE hc hA hAne hAE x
    obtain ⟨u, hu, huS⟩ := (mem_filter.1 he1).2
    have hvS : v ∈ S := hclosed e1 (mem_filter.1 he1).1 u hu v hv1 huS
    rw [mem_sdiff] at he2
    exact he2.2 (mem_filter.2 ⟨he2.1, v, hv2, hvS⟩)
  obtain ⟨e0, he0⟩ := hne
  obtain ⟨a, b, rfl⟩ := sym2_cases e0
  have ha : a ∈ supp E := mem_supp.2 ⟨_, he0, Sym2.mem_mk_left _ _⟩
  have hsne : (supp E).Nonempty := ⟨a, ha⟩
  have h1 := card_cc_add_card_le H (supp E) hsne hconn
  -- the components of the untouched vertices are singletons
  have h2 : Nat.card V - #(supp E) + 1 ≤ Nat.card H.ConnectedComponent := by
    let f : Option {x // x ∈ univ \ supp E} → H.ConnectedComponent := fun o ↦
      match o with
      | none => H.connectedComponentMk a
      | some x => H.connectedComponentMk x.val
    have hf : Function.Injective f := by
      rintro (_ | ⟨x, hx⟩) (_ | ⟨y, hy⟩) h
      · rfl
      · exfalso
        have := eq_of_reachable_of_notMem_supp (mem_sdiff.1 hy).2
          (ConnectedComponent.exact h).symm
        exact (mem_sdiff.1 hy).2 (this ▸ ha)
      · exfalso
        have := eq_of_reachable_of_notMem_supp (mem_sdiff.1 hx).2 (ConnectedComponent.exact h)
        exact (mem_sdiff.1 hx).2 (this ▸ ha)
      · have := eq_of_reachable_of_notMem_supp (mem_sdiff.1 hx).2 (ConnectedComponent.exact h)
        subst this
        rfl
    have := Nat.card_le_card_of_injective f hf
    rw [Finite.card_option, Nat.card_eq_fintype_card, Fintype.card_coe,
      card_sdiff_of_subset (subset_univ _), card_univ, ← Nat.card_eq_fintype_card] at this
    exact this
  have h3 := card_le_univ (supp E)
  rw [← Nat.card_eq_fintype_card] at h3
  have : grank E = Nat.card V - Nat.card H.ConnectedComponent := rfl
  have := card_pos.2 hsne
  omega

end LittleGrasshopper.Tutte
