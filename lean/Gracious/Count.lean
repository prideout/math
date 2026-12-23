/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Linkage
import Gracious.HubLabels

/-!
# Counting roles and near-coincidences

The numbers of roles, of pairs of roles, and of near-coincidences between the labels of the hubs,
in terms of the graph.
-/

open Finset Function

set_option linter.style.openClassical false -- all sets of vertices are arbitrary
open scoped Classical

namespace LittleGrasshopper.Gracious.Frame

variable {V Pc Ω : Type} [Fintype V] [Fintype Pc] [Fintype Ω]

/-- The hub of a role that is determined by one vertex. -/
noncomputable def hubOf (F : Frame V Pc Ω) : Role V → Option V
  | .inl _ => none
  | .inr (x, y) => if x ∈ F.H then some x else some y

variable {F : Frame V Pc Ω}

theorem off_eq (r : Role V) : F.off r = offset F.hat (F.hubOf r) := by
  rcases r with w | ⟨x, y⟩
  · rfl
  · simp only [off, hubOf]; split_ifs <;> rfl

/-- The role that is determined by a vertex and a hub, or by a vertex. -/
noncomputable def roleOf (F : Frame V Pc Ω) (w : V) : Option V → Role V
  | none => .inl w
  | some h => if w ∈ F.A then .inr (w, h) else .inr (h, w)

theorem hubOf_spec {P : Pc} {r : Role V} (hr : r ∈ F.roles P) {w : V} (hw : F.supp r = {w}) :
    r = F.roleOf w (F.hubOf r) ∧
      ∀ h, F.hubOf r = some h → h ∈ F.H ∧ h ∉ F.L ∧ F.G.Adj w h := by
  rcases r with v | ⟨x, y⟩
  · rw [supp, singleton_inj] at hw
    exact ⟨by rw [hw]; rfl, fun h hh ↦ by simp [hubOf] at hh⟩
  · obtain ⟨hA, hxy, hxL, hyL, -⟩ := mem_roles_inr.1 hr
    have hyA := (F.bip _ _ hxy).1 hA
    have hwm : w ∈ F.supp (.inr (x, y)) := by simp [hw]
    simp only [supp, mem_filter, mem_insert, mem_singleton] at hwm
    by_cases hx : x ∈ F.H
    · obtain rfl : w = y := hwm.1.resolve_left fun e ↦ hwm.2 (e ▸ hx)
      refine ⟨by simp [hubOf, roleOf, hx, hyA], fun h hh ↦ ?_⟩
      obtain rfl : x = h := by simpa [hubOf, hx] using hh
      exact ⟨hx, hxL, hxy.symm⟩
    · have hy : y ∈ F.H := by
        by_contra hy
        have hx' : x ∈ F.supp (.inr (x, y)) := by simp [supp, hx]
        have hy' : y ∈ F.supp (.inr (x, y)) := by simp [supp, hy]
        rw [hw, mem_singleton] at hx' hy'
        exact hxy.ne (hx'.trans hy'.symm)
      obtain rfl : w = x := hwm.1.resolve_right fun e ↦ hwm.2 (e ▸ hy)
      refine ⟨by simp [hubOf, roleOf, hx, hA], fun h hh ↦ ?_⟩
      obtain rfl : y = h := by simpa [hubOf, hx] using hh
      exact ⟨hy, hyL, hxy⟩

theorem isPair {P : Pc} {r s : Role V} (hr : r ∈ F.roles P) (hs : s ∈ F.roles P) (hrs : r ≠ s)
    {w : V} (hw : F.supp r = {w}) (hw' : F.supp s = {w}) :
    IsPair F.G F.H F.L (w, F.hubOf r, F.hubOf s) := by
  obtain ⟨h₁, h₂⟩ := hubOf_spec hr hw
  obtain ⟨h₃, h₄⟩ := hubOf_spec hs hw'
  refine ⟨(mem_supp_of_mem_roles hr (v := w) (by simp [hw])).1, fun h ↦ hrs ?_, fun h hh ↦ ?_⟩
  · simp only at h
    rw [h₁, h₃, h]
  · exact hh.elim (h₂ h) (h₄ h)

theorem card_closePairs_le : #F.closePairs ≤
    #{t : (V × Option V × Option V) × (V × Option V × Option V) |
      IsPair F.G F.H F.L t.1 ∧ IsPair F.G F.H F.L t.2 ∧
      (|(offset F.hat t.1.2.1 - offset F.hat t.1.2.2) -
          (offset F.hat t.2.2.1 - offset F.hat t.2.2.2)| < F.ℓ ∨
        |(offset F.hat t.1.2.1 - offset F.hat t.1.2.2) +
          (offset F.hat t.2.2.1 - offset F.hat t.2.2.2)| < F.ℓ)} := by
  refine le_trans (card_le_card (t := Finset.image (fun t ↦
    ((F.roleOf t.1.1 t.1.2.1, F.roleOf t.1.1 t.1.2.2),
      (F.roleOf t.2.1 t.2.2.1, F.roleOf t.2.1 t.2.2.2))) _) ?_) card_image_le
  rintro ⟨⟨r, s⟩, ⟨r', s'⟩⟩ ht
  obtain ⟨ht, ⟨w, hr, hs⟩, ⟨w', hr', hs'⟩, hc⟩ := mem_filter.1 ht
  obtain ⟨h, h'⟩ := mem_product.1 ht
  obtain ⟨P, hrP, hsP, hne⟩ := mem_pairs.1 h
  obtain ⟨P', hrP', hsP', hne'⟩ := mem_pairs.1 h'
  simp only at hr hs hr' hs' hc
  refine mem_image.2 ⟨((w, F.hubOf r, F.hubOf s), (w', F.hubOf r', F.hubOf s')),
    mem_filter.2 ⟨mem_univ _, isPair hrP hsP hne hr hs, isPair hrP' hsP' hne' hr' hs', ?_⟩, ?_⟩
  · simpa only [off_eq] using hc
  · simp only
    rw [← (hubOf_spec hrP hr).1, ← (hubOf_spec hsP hs).1, ← (hubOf_spec hrP' hr').1,
      ← (hubOf_spec hsP' hs').1]

theorem card_badPairs_le : #F.badPairs ≤
    #{t : V × V × V | t.1 ∉ F.H ∧ (t.2.1 ∈ F.H ∧ t.2.1 ∉ F.L ∧ F.G.Adj t.1 t.2.1) ∧
      (t.2.2 ∈ F.H ∧ t.2.2 ∉ F.L ∧ F.G.Adj t.1 t.2.2) ∧ t.2.1 ≠ t.2.2 ∧
      |(F.hat t.2.1 : ℤ) - F.hat t.2.2| < F.ℓ} := by
  refine le_trans (card_le_card (t := Finset.image (fun t ↦
    (F.roleOf t.1 (some t.2.1), F.roleOf t.1 (some t.2.2))) _) ?_) card_image_le
  rintro ⟨r, s⟩ ht
  obtain ⟨ht, hsupp, hc⟩ := mem_filter.1 ht
  obtain ⟨P, hr, hs, hne⟩ := mem_pairs.1 ht
  simp only at hsupp hc
  obtain ⟨w, hw⟩ := supp_eq_singleton hr hs hne hsupp
  have hw' : F.supp s = {w} := hsupp ▸ hw
  obtain ⟨h₀, h₁, h₂⟩ := isPair hr hs hne hw hw'
  simp only at h₀ h₁ h₂
  obtain ⟨e, -⟩ := hubOf_spec hr hw
  obtain ⟨e', -⟩ := hubOf_spec hs hw'
  have hℓ := F.ℓ_pos
  rw [off_eq, off_eq, abs_lt] at hc
  cases ha : F.hubOf r with
  | none =>
    cases hb : F.hubOf s with
    | none => exact absurd (ha.trans hb.symm) h₁
    | some b =>
      have := F.hat_small b (h₂ b (.inr hb)).1 (h₂ b (.inr hb)).2.1
      rw [ha, hb] at hc
      simp only [offset] at hc
      omega
  | some a =>
    cases hb : F.hubOf s with
    | none =>
      have := F.hat_small a (h₂ a (.inl ha)).1 (h₂ a (.inl ha)).2.1
      rw [ha, hb] at hc
      simp only [offset] at hc
      omega
    | some b =>
      rw [ha, hb] at hc
      refine mem_image.2 ⟨(w, a, b), mem_filter.2 ⟨mem_univ _, h₀, h₂ a (.inl ha), h₂ b (.inr hb),
        fun e ↦ h₁ (by rw [ha, hb]; exact congrArg some e), ?_⟩, ?_⟩
      · simpa only [offset, abs_lt] using hc
      · simp only
        rw [← ha, ← hb, ← e, ← e']

/-- The edges at the piece `P`. -/
noncomputable def atPiece (F : Frame V Pc Ω) (P : Pc) : Finset (V × V) :=
  F.edges.filter fun e ↦ F.own (.inr e) = P

theorem sum_atPiece : ∑ P, #(F.atPiece P) = #F.edges :=
  (card_eq_sum_card_fiberwise (f := fun e ↦ F.own (.inr e)) (t := univ) fun _ _ ↦
    mem_coe.2 (mem_univ _)).symm

theorem card_edges_le : #F.edges ≤ F.G.edgeSet.ncard := by
  rw [Set.ncard_eq_toFinset_card']
  refine card_le_card_of_injOn (fun e ↦ s(e.1, e.2)) (fun e he ↦ ?_) fun e he e' he' h ↦ ?_
  · simp only [edges, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he
    simpa using he.2.1
  · simp only [edges, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at he he'
    rcases Sym2.eq_iff.1 h with h | h
    · exact Prod.ext h.1 h.2
    · exact absurd he.1 (h.1 ▸ (F.bip _ _ he'.2.1).1 he'.1)

section

variable {K C : ℕ} (hK : ∀ P, #{v | v ∉ F.H ∧ F.pc v = P} ≤ K)
  (hC : ∀ v ∉ F.H, #{w ∈ F.H | F.G.Adj v w} ≤ 2 * C)

include hK hC

theorem card_atPiece_le (P : Pc) : #(F.atPiece P) ≤ K * (2 * C + K) := by
  let S : Finset V := univ.filter fun v ↦ v ∉ F.H ∧ F.pc v = P
  let T : Finset (V × V) := S.biUnion fun w ↦
    ((F.H.filter fun v ↦ F.G.Adj w v) ∪ S).image fun v ↦ if w ∈ F.A then (w, v) else (v, w)
  have hT : #T ≤ K * (2 * C + K) := by
    refine (card_biUnion_le_card_mul _ _ (2 * C + K) fun w hw ↦ ?_).trans
      (Nat.mul_le_mul_right _ (hK P))
    refine card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add ?_ (hK P)))
    exact hC w (mem_filter.1 hw).2.1
  refine (card_le_card ?_).trans hT
  rintro ⟨x, y⟩ he
  obtain ⟨he, ho⟩ := mem_filter.1 he
  simp only [edges, mem_filter, mem_univ, true_and] at he
  obtain ⟨hA, hxy, hH⟩ := he
  have hyA := (F.bip _ _ hxy).1 hA
  by_cases hx : x ∈ F.H
  · have hy : y ∉ F.H := fun h ↦ hH ⟨hx, h⟩
    simp only [own, hx, not_true_eq_false, ite_false] at ho
    refine mem_biUnion.2 ⟨y, by simp [S, hy, ho], mem_image.2 ⟨x, ?_, by simp [hyA]⟩⟩
    exact mem_union_left _ (mem_filter.2 ⟨hx, hxy.symm⟩)
  · simp only [own, hx, not_false_eq_true, ite_true] at ho
    refine mem_biUnion.2 ⟨x, by simp [S, hx, ho], mem_image.2 ⟨y, ?_, by simp [hA]⟩⟩
    by_cases hy : y ∈ F.H
    · exact mem_union_left _ (mem_filter.2 ⟨hy, hxy⟩)
    · exact mem_union_right _ (by simp [S, hy, ← F.pc_adj _ _ hxy hx hy, ho])

theorem card_roles_le (P : Pc) : #(F.roles P) ≤ K + K * (2 * C + K) := by
  refine le_trans (card_le_card (t := (univ.filter fun v ↦ v ∉ F.H ∧ F.pc v = P).image Sum.inl ∪
    (F.atPiece P).image Sum.inr) fun r hr ↦ ?_) ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (hK P)) (card_image_le.trans (card_atPiece_le hK hC P))))
  have ho := own_of_mem hr
  rcases r with w | ⟨x, y⟩
  · exact mem_union_left _ (mem_image_of_mem _ (by simpa using mem_roles_inl.1 hr))
  · obtain ⟨hA, hxy, -, -, h⟩ := mem_roles_inr.1 hr
    refine mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨?_, ho⟩))
    simp only [edges, mem_filter, mem_univ, true_and]
    exact ⟨hA, hxy, fun h' ↦ h.elim (fun h ↦ h.1 h'.1) fun h ↦ h.1 h'.2⟩

end

theorem card_allRoles_le : #F.allRoles ≤ Fintype.card V + F.G.edgeSet.ncard := by
  refine le_trans (card_le_card (t := (univ : Finset V).image Sum.inl ∪
    F.edges.image Sum.inr) fun r hr ↦ ?_) ((card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans card_univ.le) (card_image_le.trans card_edges_le)))
  rcases r with w | ⟨x, y⟩
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  · obtain ⟨hA, hxy, -, -, h⟩ := mem_roles_inr.1 (mem_roles_iff.2 ⟨hr, rfl⟩)
    refine mem_union_right _ (mem_image_of_mem _ ?_)
    simp only [edges, mem_filter, mem_univ, true_and]
    exact ⟨hA, hxy, fun h' ↦ h.elim (fun h ↦ h.1 h'.1) fun h ↦ h.1 h'.2⟩

/-- The edges at the pieces that are not in `M`. -/
theorem card_unmatched_le (M : Finset Pc) :
    #{p : V × V | p.1 ∈ F.A ∧ F.G.Adj p.1 p.2 ∧ ((p.1 ∉ F.H ∧ F.pc p.1 ∉ M) ∨
      (p.2 ∉ F.H ∧ F.pc p.2 ∉ M))} + ∑ P ∈ M, #(F.atPiece P) ≤ #F.edges := by
  refine le_trans ?_ sum_atPiece.le
  rw [← sum_compl_add_sum M]
  refine Nat.add_le_add_right ?_ _
  refine le_trans (card_le_card (t := Mᶜ.biUnion F.atPiece) ?_) card_biUnion_le
  rintro ⟨x, y⟩ he
  simp only [mem_filter, mem_univ, true_and] at he
  obtain ⟨hA, hxy, h⟩ := he
  have hE : (x, y) ∈ F.edges := by
    simp only [edges, mem_filter, mem_univ, true_and]
    exact ⟨hA, hxy, fun h' ↦ h.elim (fun h ↦ h.1 h'.1) fun h ↦ h.1 h'.2⟩
  refine mem_biUnion.2 ⟨F.own (.inr (x, y)), mem_compl.2 ?_, mem_filter.2 ⟨hE, rfl⟩⟩
  by_cases hx : x ∈ F.H
  · simp only [own, hx, not_true_eq_false, ite_false]
    exact (h.resolve_left fun h ↦ h.1 hx).2
  · simp only [own, hx, not_false_eq_true, ite_true]
    rcases h with h | h
    · exact h.2
    · rw [F.pc_adj _ _ hxy hx h.1]; exact h.2

end LittleGrasshopper.Gracious.Frame
