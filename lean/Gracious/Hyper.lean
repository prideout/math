/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Owner

/-!
# The hypergraph of the placements

A placement of a piece is an edge of a hypergraph, whose vertices are the labels and the lengths
that the piece uses. Only *generic* placements are used, in which all these values are in different
blocks. Every value has a *demand* on the state of its block, which ensures that the edges at big
hubs get new lengths. Here we prove that all labels and lengths have total weight at most one, for
every state of the blocks (`capacity`).
-/

open Finset Function

set_option linter.style.openClassical false -- all sets of vertices are arbitrary
open scoped Classical

namespace LittleGrasshopper.Gracious.Frame

variable {V Pc Ω : Type} [Fintype V] [Fintype Pc] [Fintype Ω]

/-- The piece of a role. -/
noncomputable def own (F : Frame V Pc Ω) : Role V → Pc
  | .inl w => F.pc w
  | .inr (x, y) => if x ∉ F.H then F.pc x else F.pc y

/-- The roles of all pieces. -/
noncomputable def allRoles (F : Frame V Pc Ω) : Finset (Role V) :=
  univ.filter fun r ↦ r ∈ F.roles (F.own r)

/-- All values of the piece `P` are in different blocks. -/
def Gen (F : Frame V Pc Ω) (P : Pc) (p : V → Fin (F.N + 1)) : Prop :=
  ∀ r ∈ F.roles P, ∀ s ∈ F.roles P, r ≠ s →
    blk F.N F.ℓ (F.val p r).2 ≠ blk F.N F.ℓ (F.val p s).2

/-- The labels and lengths that a generic placement uses. -/
noncomputable def el (F : Frame V Pc Ω) (i : Pc × Ω × (V → Fin (F.N + 1))) :
    Finset (Bool × Fin (F.N + 1)) :=
  if F.Gen i.1 i.2.2 then (F.roles i.1).image (F.val i.2.2) else ∅

/-- The weight of a placement. -/
noncomputable def wq (F : Frame V Pc Ω) (i : Pc × Ω × (V → Fin (F.N + 1))) : ℝ :=
  if F.Gen i.1 i.2.2 then F.φ * F.wt i.1 i.2 else 0

/-- The block of a label or a length. -/
def block (F : Frame V Pc Ω) (g : Bool × Fin (F.N + 1)) : Fin (F.N + 1) :=
  ⟨blk F.N F.ℓ g.2, Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans
    ((min_le_left _ _).trans (Nat.lt_succ_iff.1 g.2.isLt)))⟩

/-- The demand of a role with a value in the cell `Q`. -/
noncomputable def need {F : Frame V Pc Ω} {D : ℕ} (Z : F.Owners D) :
    Role V → Bool × ℕ → Finset (Fin D)
  | .inl w, Q => univ.filter fun u ↦ ∀ x ∈ F.L, (u ∈ Z.O x Q ↔ F.G.Adj w x)
  | .inr _, Q => univ.filter fun u ↦ ∀ x ∈ F.L, u ∉ Z.O x (F.turn x Q)

/-- The demand of a placement for one of its values. -/
noncomputable def dem {F : Frame V Pc Ω} {D : ℕ} (Z : F.Owners D)
    (i : Pc × Ω × (V → Fin (F.N + 1))) (g : Bool × Fin (F.N + 1)) : Finset (Fin D) :=
  univ.filter fun u ↦ ∀ r ∈ F.roles i.1, F.val i.2.2 r = g → u ∈ need Z r (cell F.N F.ℓ g.2)

variable {F : Frame V Pc Ω}

theorem own_of_mem {P : Pc} {r : Role V} (hr : r ∈ F.roles P) : F.own r = P := by
  rcases r with w | ⟨x, y⟩
  · exact (mem_roles_inl.1 hr).2
  · obtain ⟨-, hxy, -, -, h⟩ := mem_roles_inr.1 hr
    by_cases hx : x ∈ F.H
    · simp only [own, hx, not_true_eq_false, ite_false]
      exact (h.resolve_left fun h' ↦ h'.1 hx).2
    · simp only [own, hx, not_false_eq_true, ite_true]
      rcases h with h | h
      · exact h.2
      · rw [F.pc_adj _ _ hxy hx h.1, h.2]

theorem mem_roles_iff {P : Pc} {r : Role V} : r ∈ F.roles P ↔ r ∈ F.allRoles ∧ F.own r = P := by
  refine ⟨fun h ↦ ⟨?_, own_of_mem h⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  · simp only [allRoles, mem_filter, mem_univ, true_and]
    rwa [own_of_mem h]
  · simp only [allRoles, mem_filter, mem_univ, true_and] at h
    rwa [h'] at h

theorem sum_roles (f : Pc → Role V → ℝ) :
    ∑ P, ∑ r ∈ F.roles P, f P r = ∑ r ∈ F.allRoles, f (F.own r) r := by
  rw [← sum_fiberwise F.allRoles F.own]
  refine sum_congr rfl fun P _ ↦ sum_congr ?_ fun r hr ↦ by rw [(mem_filter.1 hr).2]
  ext r
  rw [mem_filter, mem_roles_iff]

theorem mem_el {i : Pc × Ω × (V → Fin (F.N + 1))} {g : Bool × Fin (F.N + 1)} :
    g ∈ F.el i ↔ F.Gen i.1 i.2.2 ∧ ∃ r ∈ F.roles i.1, F.val i.2.2 r = g := by
  unfold el
  split_ifs with h <;> simp [h]

theorem wq_nonneg (i : Pc × Ω × (V → Fin (F.N + 1))) : 0 ≤ F.wq i := by
  unfold wq
  split_ifs
  · exact mul_nonneg F.φ_nonneg (wt_nonneg _)
  · exact le_rfl

theorem wq_le (i : Pc × Ω × (V → Fin (F.N + 1))) : F.wq i ≤ F.φ * F.wt i.1 i.2 := by
  unfold wq
  split_ifs
  · exact le_rfl
  · exact mul_nonneg F.φ_nonneg (wt_nonneg _)

theorem wq_le' (i : Pc × Ω × (V → Fin (F.N + 1))) : F.wq i ≤ F.wt i.1 i.2 :=
  (wq_le i).trans (mul_le_of_le_one_left (wt_nonneg _) F.φ_le)

theorem dem_eq {D : ℕ} (Z : F.Owners D) {i : Pc × Ω × (V → Fin (F.N + 1))}
    (hi : F.Gen i.1 i.2.2) {r : Role V} (hr : r ∈ F.roles i.1) :
    dem Z i (F.val i.2.2 r) = need Z r (cell F.N F.ℓ (F.val i.2.2 r).2) := by
  ext u
  simp only [dem, mem_filter, mem_univ, true_and]
  refine ⟨fun h ↦ h r hr rfl, fun h s hs hsr ↦ ?_⟩
  by_cases e : s = r
  · rwa [e]
  · exact absurd (by rw [hsr]) (hi s hs r hr e)

theorem block_injOn (i : Pc × Ω × (V → Fin (F.N + 1))) :
    Set.InjOn F.block (F.el i : Set (Bool × Fin (F.N + 1))) := by
  intro g hg g' hg' h
  obtain ⟨hi, r, hr, rfl⟩ := mem_el.1 (mem_coe.1 hg)
  obtain ⟨-, s, hs, rfl⟩ := mem_el.1 (mem_coe.1 hg')
  by_cases e : r = s
  · rw [e]
  · exact absurd (congrArg Fin.val h) (hi r hr s hs e)

theorem card_el_le (i : Pc × Ω × (V → Fin (F.N + 1))) : #(F.el i) ≤ #(F.roles i.1) := by
  unfold el
  split_ifs
  · exact card_image_le
  · simp

theorem sum_wq_le (P : Pc) : ∑ i with i.1 = P, F.wq i ≤ 1 := by
  refine le_trans (le_of_eq ?_) (sum_wt_le (F := F) (P := P))
    |>.trans' (sum_le_sum fun i _ ↦ wq_le' i)
  rw [sum_filter, Fintype.sum_prod_type]
  rw [sum_eq_single P (fun P' _ h ↦ by simp [h]) (by simp)]
  simp

section Capacity

variable {D : ℕ} (Z : F.Owners D)

theorem Owners.disjoint {x y : V} (hx : x ∈ F.L) (hy : y ∈ F.L) (hxy : x ≠ y) (Q : Bool × ℕ) :
    Disjoint (Z.O x Q) (Z.O y Q) := by
  by_cases h : x ∈ F.A <;> by_cases h' : y ∈ F.A
  · exact Z.disj x hx y hy hxy (by tauto) Q
  · exact Z.disj' x hx y hy h h' Q Q rfl
  · exact (Z.disj' y hy x hx h' h Q Q rfl).symm
  · exact Z.disj x hx y hy hxy (by tauto) Q

theorem need_of_adj {w x : V} (hw : w ∉ F.H) (hx : x ∈ F.L) (h : F.G.Adj w x) (Q : Bool × ℕ) :
    need Z (.inl w) Q = Z.O x Q := by
  ext u
  simp only [need, mem_filter, mem_univ, true_and]
  refine ⟨fun hu ↦ (hu x hx).2 h, fun hu y hy ↦ ?_⟩
  by_cases e : y = x
  · subst e; exact iff_of_true hu h
  · exact iff_of_false (fun hu' ↦ disjoint_left.1 (Z.disjoint hy hx e Q) hu' hu)
      fun h' ↦ e (F.one_big w hw y hy x hx h' h)

private theorem card_free (T : V → Finset (Fin D)) :
    (D : ℝ) ≤ #{u : Fin D | ∀ x ∈ F.L, u ∉ T x} + ∑ x ∈ F.L, (#(T x) : ℝ) := by
  have h : (univ : Finset (Fin D)) ⊆ univ.filter (fun u ↦ ∀ x ∈ F.L, u ∉ T x) ∪ F.L.biUnion T := by
    intro u _
    by_cases hu : ∀ x ∈ F.L, u ∉ T x
    · exact mem_union_left _ (by simpa using hu)
    · push Not at hu
      exact mem_union_right _ (mem_biUnion.2 hu)
  have := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  rw [card_univ, Fintype.card_fin] at this
  exact_mod_cast this

variable {ρ : ℝ}

/-- The states that are not owned by a hub suffice for a total weight `t`. -/
private theorem free_lt (hL : (#F.L : ℝ) < ρ * D) (c : V → Bool × ℕ) {t : ℝ}
    (h : ∑ x ∈ F.L, F.α x (c x) + t ≤ 1 - ρ) :
    D * t < #{u : Fin D | ∀ x ∈ F.L, u ∉ Z.O x (c x)} := by
  have h₁ := card_free (F := F) fun x ↦ Z.O x (c x)
  have h₂ : ∑ x ∈ F.L, (#(Z.O x (c x)) : ℝ) ≤ D * ∑ x ∈ F.L, F.α x (c x) + #F.L := by
    refine (sum_le_sum fun x hx ↦ Z.card_le x hx (c x)).trans_eq ?_
    rw [sum_add_distrib, ← mul_sum]; simp
  have h₃ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) D)
  nlinarith

private theorem mul_div_le {a t : ℝ} {n : ℕ} (h : D * t ≤ n) (ha : a ≤ t) :
    a * (D / n) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← mul_div_assoc, div_le_one hn']
    exact le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg D)) h

private theorem need_eq_free {w : V} (h : ∀ x ∈ F.L, ¬ F.G.Adj w x) (Q : Bool × ℕ) :
    need Z (.inl w) Q = univ.filter fun u ↦ ∀ x ∈ F.L, u ∉ Z.O x Q := by
  ext u
  simp only [need, mem_filter, mem_univ, true_and]
  exact forall₂_congr fun x hx ↦ by simp [h x hx]

variable (hL : (#F.L : ℝ) < ρ * D) (h₁ : ∀ Q, ∑ w with w ∉ F.H, F.β w Q ≤ 1 - ρ)
  (h₂ : ∀ Q, ∑ e ∈ F.edges, F.γ e Q ≤ 1 - ρ)

include hL h₁

theorem label_le (u : Fin D) (Q : Bool × ℕ) :
    ∑ w with w ∉ F.H ∧ u ∈ need Z (.inl w) Q, F.β w Q * (D / #(need Z (.inl w) Q)) ≤ 1 := by
  by_cases hu : ∃ x ∈ F.L, u ∈ Z.O x Q
  · obtain ⟨x, hx, hu⟩ := hu
    have h : ∀ w, w ∉ F.H ∧ u ∈ need Z (.inl w) Q → w ∉ F.H ∧ F.G.Adj w x := fun w hw ↦ by
      refine ⟨hw.1, ?_⟩
      have := hw.2
      simp only [need, mem_filter, mem_univ, true_and] at this
      exact (this x hx).1 hu
    calc _ = ∑ w with w ∉ F.H ∧ u ∈ need Z (.inl w) Q, F.β w Q * (D / #(Z.O x Q)) :=
          sum_congr rfl fun w hw ↦ by
            have hw := h w (mem_filter.1 hw).2
            rw [need_of_adj Z hw.1 hx hw.2]
      _ ≤ ∑ w with w ∉ F.H ∧ F.G.Adj w x, F.β w Q * (D / #(Z.O x Q)) :=
          sum_le_sum_of_subset_of_nonneg (fun w hw ↦ by
            simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact h w hw)
            fun w _ _ ↦ mul_nonneg (β_nonneg w Q) (by positivity)
      _ = F.α x Q * (D / #(Z.O x Q)) := by rw [← sum_mul]; rfl
      _ ≤ 1 := mul_div_le (Z.le_card x hx Q) le_rfl
  · push Not at hu
    have h : ∀ w, w ∉ F.H ∧ u ∈ need Z (.inl w) Q →
        w ∉ F.H ∧ ∀ x ∈ F.L, ¬ F.G.Adj w x := fun w hw ↦ by
      refine ⟨hw.1, fun x hx hwx ↦ hu x hx ?_⟩
      have := hw.2
      simp only [need, mem_filter, mem_univ, true_and] at this
      exact (this x hx).2 hwx
    set T := univ.filter fun u : Fin D ↦ ∀ x ∈ F.L, u ∉ Z.O x Q
    calc _ = ∑ w with w ∉ F.H ∧ u ∈ need Z (.inl w) Q, F.β w Q * (D / #T) :=
          sum_congr rfl fun w hw ↦ by
            rw [need_eq_free Z (h w (mem_filter.1 hw).2).2]
      _ = (∑ w with w ∉ F.H ∧ u ∈ need Z (.inl w) Q, F.β w Q) * (D / #T) := by rw [sum_mul]
      _ ≤ 1 := by
          refine mul_div_le (free_lt Z hL (fun _ ↦ Q) ((sum_label_le Q).trans (h₁ Q))).le ?_
          exact sum_le_sum_of_subset_of_nonneg (fun w hw ↦ by
            simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact h w hw)
            fun w _ _ ↦ β_nonneg w Q

include h₂

omit h₁ in
theorem length_le (u : Fin D) (Q : Bool × ℕ) :
    ∑ e ∈ F.edges with (e.1 ∉ F.L ∧ e.2 ∉ F.L) ∧ u ∈ need Z (.inr e) Q,
      F.γ e Q * (D / #(need Z (.inr e) Q)) ≤ 1 := by
  set T := univ.filter fun u : Fin D ↦ ∀ x ∈ F.L, u ∉ Z.O x (F.turn x Q)
  calc _ = (∑ e ∈ F.edges with (e.1 ∉ F.L ∧ e.2 ∉ F.L) ∧ u ∈ need Z (.inr e) Q, F.γ e Q) *
        (D / #T) := by rw [sum_mul]; rfl
    _ ≤ 1 := by
        refine mul_div_le (free_lt Z hL (F.turn · Q) ((sum_length_le Q).trans (h₂ Q))).le ?_
        exact sum_le_sum_of_subset_of_nonneg (fun e he ↦ by
          rw [mem_filter] at he ⊢; exact ⟨he.1, he.2.1⟩) fun e _ _ ↦ γ_nonneg e Q

theorem need_nonempty {P : Pc} {r : Role V} (hr : r ∈ F.roles P) (Q : Bool × ℕ) :
    (need Z r Q).Nonempty := by
  have key : ∀ (c : V → Bool × ℕ) (t : ℝ), 0 ≤ t → ∑ x ∈ F.L, F.α x (c x) + t ≤ 1 - ρ →
      (univ.filter fun u : Fin D ↦ ∀ x ∈ F.L, u ∉ Z.O x (c x)).Nonempty := fun c t ht h ↦ by
    have := (mul_nonneg (Nat.cast_nonneg (α := ℝ) D) ht).trans_lt (free_lt Z hL c h)
    exact card_pos.1 (by exact_mod_cast this)
  rcases r with w | e
  · have hw := (mem_roles_inl.1 hr).1
    by_cases h : ∃ x ∈ F.L, F.G.Adj w x
    · obtain ⟨x, hx, h⟩ := h
      rw [need_of_adj Z hw hx h]
      exact card_pos.1 (Z.card_pos x hx Q)
    · push Not at h
      rw [need_eq_free Z h]
      exact key (fun _ ↦ Q) _ (sum_nonneg fun w _ ↦ β_nonneg w Q) ((sum_label_le Q).trans (h₁ Q))
  · exact key (F.turn · Q) _ (sum_nonneg fun e _ ↦ γ_nonneg e Q)
      ((sum_length_le Q).trans (h₂ Q))

/-- For every state of a block, each of its labels and lengths has total weight at most one. -/
theorem capacity (g : Bool × Fin (F.N + 1)) (u : Fin D) :
    ∑ i with g ∈ F.el i ∧ u ∈ dem Z i g, F.wq i * (D / #(dem Z i g)) ≤ 1 := by
  set Q := cell F.N F.ℓ g.2 with hQ
  let c : Role V → ℝ := fun r ↦ if u ∈ need Z r Q then (D : ℝ) / #(need Z r Q) else 0
  have hc : ∀ r, 0 ≤ c r := fun r ↦ by simp only [c]; split_ifs <;> positivity
  have s₁ : ∑ i with g ∈ F.el i ∧ u ∈ dem Z i g, F.wq i * (D / #(dem Z i g)) ≤
      ∑ i : Pc × Ω × (V → Fin (F.N + 1)), ∑ r ∈ F.roles i.1,
        if F.val i.2.2 r = g then F.φ * F.wt i.1 i.2 * c r else 0 := by
    rw [sum_filter]
    refine sum_le_sum fun i _ ↦ ?_
    have h₀ : ∀ r ∈ F.roles i.1,
        0 ≤ if F.val i.2.2 r = g then F.φ * F.wt i.1 i.2 * c r else 0 := fun r _ ↦ by
      split_ifs
      · exact mul_nonneg (mul_nonneg F.φ_nonneg (wt_nonneg _)) (hc r)
      · exact le_rfl
    split_ifs with h
    · obtain ⟨hi, r, hr, hrg⟩ := mem_el.1 h.1
      refine le_trans ?_ (single_le_sum h₀ hr)
      have hd := dem_eq Z hi hr
      rw [hrg] at hd
      have hu := h.2
      rw [hd] at hu ⊢
      simp only [hrg, ite_true, c, ← hQ] at hu ⊢
      rw [ite_eq_left hu]
      exact mul_le_mul_of_nonneg_right (wq_le i) (by positivity)
    · exact sum_nonneg h₀
  have s₂ : ∑ i : Pc × Ω × (V → Fin (F.N + 1)), ∑ r ∈ F.roles i.1,
        (if F.val i.2.2 r = g then F.φ * F.wt i.1 i.2 * c r else 0) =
      ∑ r ∈ F.allRoles, F.φ * F.pr (F.own r) (fun _ p ↦ F.val p r = g) * c r := by
    rw [← sum_roles fun P r ↦ F.φ * F.pr P (fun _ p ↦ F.val p r = g) * c r, Fintype.sum_prod_type]
    refine sum_congr rfl fun P _ ↦ ?_
    simp only
    rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [pr_eq (fun p ↦ F.val p r = g), mul_sum, sum_mul]
    exact sum_congr rfl fun o _ ↦ by split_ifs <;> ring
  refine (s₁.trans_eq s₂).trans ?_
  have hmem : ∀ r, r ∈ F.allRoles → r ∈ F.roles (F.own r) := fun r hr ↦
    mem_roles_iff.2 ⟨hr, rfl⟩
  have zero : ∀ r, (∀ p, F.val p r ≠ g) →
      F.φ * F.pr (F.own r) (fun _ p ↦ F.val p r = g) * c r = 0 := fun r hr ↦ by
    rw [show (fun (_ : Ω) p ↦ F.val p r = g) = fun _ _ ↦ False by
      ext _ p; exact iff_of_false (hr p) id, pr_false, mul_zero, zero_mul]
  rw [← Fintype.sum_ite_mem, Fintype.sum_sum_type]
  obtain ⟨_ | _, z⟩ := g
  · rw [sum_eq_zero fun w _ ↦ by rw [zero _ fun p ↦ by simp [val]]; simp, zero_add]
    refine le_trans ?_ (length_le Z hL h₂ u Q)
    rw [sum_filter, ← Fintype.sum_ite_mem F.edges]
    refine sum_le_sum fun e _ ↦ ?_
    by_cases he : Sum.inr e ∈ F.allRoles
    · have hr := hmem _ he
      obtain ⟨hA, hxy, hxL, hyL, h⟩ := mem_roles_inr.1 hr
      have he' : e ∈ F.edges := by
        simp only [edges, mem_filter, mem_univ, true_and]
        exact ⟨hA, hxy, fun h' ↦ h.elim (fun h ↦ h.1 h'.1) fun h ↦ h.1 h'.2⟩
      rw [ite_eq_left he, ite_eq_left he']
      simp only [c]
      by_cases hu : u ∈ need Z (.inr e) Q
      · rw [ite_eq_left hu, ite_eq_left ⟨⟨hxL, hyL⟩, hu⟩]
        exact mul_le_mul_of_nonneg_right (pr_length_le_γ hr z) (by positivity)
      · rw [ite_eq_right hu, mul_zero, ite_eq_right fun h ↦ hu h.2]
    · rw [ite_eq_right he]
      split_ifs
      · exact mul_nonneg (γ_nonneg _ _) (by positivity)
      · exact le_rfl
      · exact le_rfl
  · rw [add_comm, sum_eq_zero fun e _ ↦ by rw [zero _ fun p ↦ by simp [val]]; simp, zero_add]
    refine le_trans ?_ (label_le Z hL h₁ u Q)
    rw [sum_filter]
    refine sum_le_sum fun w _ ↦ ?_
    by_cases he : Sum.inl w ∈ F.allRoles
    · have hw := (mem_roles_inl.1 (hmem _ he)).1
      rw [ite_eq_left he]
      simp only [c]
      by_cases hu : u ∈ need Z (.inl w) Q
      · rw [ite_eq_left hu, ite_eq_left ⟨hw, hu⟩]
        refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (pr_label_le_β hw z))
          (by positivity)
        congr 2
        ext _ p
        simp [val]
      · rw [ite_eq_right hu, mul_zero, ite_eq_right fun h ↦ hu h.2]
    · rw [ite_eq_right he]
      split_ifs
      · exact mul_nonneg (β_nonneg _ _) (by positivity)
      · exact le_rfl

end Capacity

end LittleGrasshopper.Gracious.Frame
