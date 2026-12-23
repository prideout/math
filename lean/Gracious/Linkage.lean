/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Hyper

/-!
# The linkage sums

The two sums over pairs of linked placements in the hypotheses of the matching theorem, and the
total weight that is lost since only generic placements are used. All bounds are in terms of the
numbers of roles and of near-coincidences between the labels of the hubs.
-/

open Finset Function

set_option linter.style.openClassical false -- all sets of vertices are arbitrary
open scoped Classical

namespace LittleGrasshopper.Gracious.Frame

variable {V Pc Ω : Type} [Fintype V] [Fintype Pc] [Fintype Ω]

/-- Pairs of different roles of the same piece. -/
noncomputable def pairs (F : Frame V Pc Ω) : Finset (Role V × Role V) :=
  (F.allRoles ×ˢ F.allRoles).filter fun t ↦ F.own t.1 = F.own t.2 ∧ t.1 ≠ t.2

/-- The near-coincidences between the labels of the hubs at two vertices. -/
noncomputable def closePairs (F : Frame V Pc Ω) :
    Finset ((Role V × Role V) × (Role V × Role V)) :=
  (F.pairs ×ˢ F.pairs).filter fun t ↦ F.Close t.1.1 t.1.2 t.2.1 t.2.2

/-- The near-coincidences between the labels of the hubs at one vertex. -/
noncomputable def badPairs (F : Frame V Pc Ω) : Finset (Role V × Role V) :=
  F.pairs.filter fun t ↦ F.supp t.1 = F.supp t.2 ∧ |F.off t.1 - F.off t.2| < F.ℓ

variable {F : Frame V Pc Ω}

theorem mem_pairs {r s : Role V} :
    (r, s) ∈ F.pairs ↔ ∃ P, r ∈ F.roles P ∧ s ∈ F.roles P ∧ r ≠ s := by
  simp only [pairs, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hr, hs⟩, h, hne⟩
    exact ⟨F.own r, mem_roles_iff.2 ⟨hr, rfl⟩, mem_roles_iff.2 ⟨hs, h.symm⟩, hne⟩
  · rintro ⟨P, hr, hs, hne⟩
    exact ⟨⟨(mem_roles_iff.1 hr).1, (mem_roles_iff.1 hs).1⟩,
      (own_of_mem hr).trans (own_of_mem hs).symm, hne⟩

theorem of_mem_pairs {P : Pc} {t : Role V × Role V}
    (ht : t ∈ F.pairs.filter fun t ↦ F.own t.1 = P) :
    t.1 ∈ F.roles P ∧ t.2 ∈ F.roles P ∧ t.1 ≠ t.2 := by
  obtain ⟨r, s⟩ := t
  obtain ⟨ht, h⟩ := mem_filter.1 ht
  obtain ⟨P', hr, hs, hne⟩ := mem_pairs.1 ht
  rw [own_of_mem hr] at h
  exact h ▸ ⟨hr, hs, hne⟩

theorem card_pairs_le {k : ℕ} (hk : ∀ P, #(F.roles P) ≤ k) : #F.pairs ≤ k * #F.allRoles := by
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := F.allRoles) (fun t ht ↦ ?_) k
    fun r _ ↦ ?_
  · simp only [pairs, mem_filter, mem_product] at ht
    exact ht.1.1
  · refine le_trans (card_le_card_of_injOn Prod.snd (t := F.roles (F.own r)) ?_ ?_) (hk (F.own r))
    · rintro ⟨r', s⟩ ht
      obtain ⟨ht, h⟩ := mem_filter.1 (mem_coe.1 ht)
      simp only at h
      rw [h] at ht
      obtain ⟨P, hr, hs, -⟩ := mem_pairs.1 ht
      rw [own_of_mem hr]
      exact mem_coe.2 hs
    · rintro ⟨r₁, s₁⟩ h₁ ⟨r₂, s₂⟩ h₂ h
      have h₁ := (mem_filter.1 (mem_coe.1 h₁)).2
      have h₂ := (mem_filter.1 (mem_coe.1 h₂)).2
      exact Prod.ext (h₁.trans h₂.symm) h

/-- Sums over pairs of placements. -/
private theorem sum_sum_le {c : Pc → Pc → (V → Fin (F.N + 1)) → (V → Fin (F.N + 1)) → ℝ}
    (hc : ∀ P P' p p', 0 ≤ c P P' p p') :
    ∑ i : Pc × Ω × (V → Fin (F.N + 1)), ∑ j : Pc × Ω × (V → Fin (F.N + 1)),
        F.wq i * F.wq j * c i.1 j.1 i.2.2 j.2.2 ≤
      ∑ P, ∑ P', ∑ o, ∑ o', F.wt P o * F.wt P' o' * c P P' o.2 o'.2 := by
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun P _ ↦ ?_
  rw [sum_comm]
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun P' _ ↦ ?_
  rw [sum_comm]
  refine sum_le_sum fun o _ ↦ sum_le_sum fun o' _ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (wq_le' _) (wq_le' _) (wq_nonneg _) (wt_nonneg _)) (hc _ _ _ _)

private theorem sum_pr₂ {α β : Type*} (S : Finset α) (S' : Finset β) {P P' : Pc}
    (E : α → β → (V → Fin (F.N + 1)) → (V → Fin (F.N + 1)) → Prop) :
    ∑ o, ∑ o', F.wt P o * F.wt P' o' *
        ∑ t ∈ S, ∑ t' ∈ S', (if E t t' o.2 o'.2 then (1 : ℝ) else 0) =
      ∑ t ∈ S, ∑ t' ∈ S', F.pr₂ P P' (E t t') := by
  have h : ∑ o, ∑ o', F.wt P o * F.wt P' o' *
        ∑ x ∈ S ×ˢ S', (if E x.1 x.2 o.2 o'.2 then (1 : ℝ) else 0) =
      ∑ x ∈ S ×ˢ S', F.pr₂ P P' (E x.1 x.2) := by
    simp only [mul_sum, pr₂]
    refine ((sum_congr rfl fun o _ ↦ sum_comm).trans sum_comm).trans ?_
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun o _ ↦ sum_congr rfl fun o' _ ↦ by
      rw [mul_ite, mul_one, mul_zero]
  simpa only [sum_product] using h

/-- Two pairs of roles are linked. -/
private def Lk (F : Frame V Pc Ω) (t t' : Role V × Role V) (p p' : V → Fin (F.N + 1)) : Prop :=
  F.val p t.1 = F.val p' t'.1 ∧
    blk F.N F.ℓ (F.val p t.2).2 = blk F.N F.ℓ (F.val p' t'.2).2

/-- The number of linked pairs of roles. -/
private noncomputable def lk₁ (F : Frame V Pc Ω) (P P' : Pc) (p p' : V → Fin (F.N + 1)) : ℝ :=
  ∑ t ∈ F.pairs with F.own t.1 = P, ∑ t' ∈ F.pairs with F.own t'.1 = P',
    if F.Lk t t' p p' then 1 else 0

private theorem card_le_lk₁ (i j : Pc × Ω × (V → Fin (F.N + 1))) :
    (#{g ∈ F.el i ∩ F.el j |
      ∃ g₁ ∈ F.el i, ∃ g₂ ∈ F.el j, g₁ ≠ g ∧ g₂ ≠ g ∧ F.block g₁ = F.block g₂} : ℝ) ≤
      F.lk₁ i.1 j.1 i.2.2 j.2.2 := by
  let S := ((F.pairs.filter fun t ↦ F.own t.1 = i.1) ×ˢ
    (F.pairs.filter fun t ↦ F.own t.1 = j.1)).filter fun t ↦ F.Lk t.1 t.2 i.2.2 j.2.2
  have h : F.lk₁ i.1 j.1 i.2.2 j.2.2 = #S := by
    rw [lk₁, ← sum_product', card_filter]
    push_cast
    rfl
  rw [h]
  refine Nat.cast_le.2 (le_trans (card_le_card (t := S.image fun t ↦ F.val i.2.2 t.1.1) ?_)
    card_image_le)
  intro g hg
  obtain ⟨hg, g₁, hg₁, g₂, hg₂, h₁, h₂, hb⟩ := mem_filter.1 hg
  obtain ⟨hgi, hgj⟩ := mem_inter.1 hg
  obtain ⟨-, r, hr, hrg⟩ := mem_el.1 hgi
  obtain ⟨-, r', hr', hrg'⟩ := mem_el.1 hgj
  obtain ⟨-, s, hs, hsg⟩ := mem_el.1 hg₁
  obtain ⟨-, s', hs', hsg'⟩ := mem_el.1 hg₂
  refine mem_image.2 ⟨((r, s), (r', s')), mem_filter.2 ⟨mem_product.2 ⟨mem_filter.2 ⟨?_, ?_⟩,
    mem_filter.2 ⟨?_, ?_⟩⟩, ?_, ?_⟩, hrg⟩
  · exact mem_pairs.2 ⟨_, hr, hs, fun e ↦ h₁ (by rw [← hsg, ← hrg, e])⟩
  · exact own_of_mem hr
  · exact mem_pairs.2 ⟨_, hr', hs', fun e ↦ h₂ (by rw [← hsg', ← hrg', e])⟩
  · exact own_of_mem hr'
  · exact hrg.trans hrg'.symm
  · rw [← hsg, ← hsg'] at hb
    exact congrArg Fin.val hb

private theorem lk₁_nonneg (P P' : Pc) (p p' : V → Fin (F.N + 1)) : 0 ≤ F.lk₁ P P' p p' :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-- The bound for two pairs of roles. -/
private noncomputable def cost (F : Frame V Pc Ω) (t t' : Role V × Role V) : ℝ :=
  4 * F.ℓ / F.s₀ ^ 2 + if F.Close t.1 t.2 t'.1 t'.2 then 2 / (F.s₀ : ℝ) else 0

private theorem sum_lk₁_le (P P' : Pc) :
    ∑ o, ∑ o', F.wt P o * F.wt P' o' * F.lk₁ P P' o.2 o'.2 ≤
      ∑ t ∈ F.pairs with F.own t.1 = P, ∑ t' ∈ F.pairs with F.own t'.1 = P', F.cost t t' := by
  unfold lk₁
  rw [sum_pr₂ _ _ F.Lk]
  refine sum_le_sum fun t ht ↦ sum_le_sum fun t' ht' ↦ ?_
  obtain ⟨hr, hs, hne⟩ := of_mem_pairs ht
  obtain ⟨hr', hs', hne'⟩ := of_mem_pairs ht'
  exact link_le hr hs hne hr' hs' hne'

private theorem sum_cost : ∑ t ∈ F.pairs, ∑ t' ∈ F.pairs, F.cost t t' =
    (#F.pairs : ℝ) ^ 2 * (4 * F.ℓ / F.s₀ ^ 2) + #F.closePairs * (2 / F.s₀) := by
  have h : (#F.closePairs : ℝ) * (2 / F.s₀) = ∑ t ∈ F.pairs, ∑ t' ∈ F.pairs,
      if F.Close t.1 t.2 t'.1 t'.2 then 2 / (F.s₀ : ℝ) else 0 := by
    rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul]
    rfl
  rw [h]
  simp only [cost, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

/-- The first linkage sum. -/
theorem linkage₁ :
    ∑ i, ∑ j, F.wq i * F.wq j * #{g ∈ F.el i ∩ F.el j |
        ∃ g₁ ∈ F.el i, ∃ g₂ ∈ F.el j, g₁ ≠ g ∧ g₂ ≠ g ∧ F.block g₁ = F.block g₂} ≤
      (#F.pairs : ℝ) ^ 2 * (4 * F.ℓ / F.s₀ ^ 2) + #F.closePairs * (2 / F.s₀) := by
  refine le_trans (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (card_le_lk₁ i j) (mul_nonneg (wq_nonneg i) (wq_nonneg j))) ?_
  refine (sum_sum_le lk₁_nonneg).trans ?_
  refine (sum_le_sum fun P _ ↦ sum_le_sum fun P' _ ↦ sum_lk₁_le P P').trans_eq ?_
  rw [← sum_cost, ← sum_fiberwise F.pairs fun t ↦ F.own t.1]
  refine sum_congr rfl fun P _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ ↦ ?_
  exact sum_fiberwise F.pairs (fun t ↦ F.own t.1) (F.cost t)

/-- Two roles have values in the same block. -/
private def SameBlk (F : Frame V Pc Ω) (r r' : Role V) (p p' : V → Fin (F.N + 1)) : Prop :=
  blk F.N F.ℓ (F.val p r).2 = blk F.N F.ℓ (F.val p' r').2

/-- The number of pairs of roles of the same piece with values in the same block. -/
private noncomputable def lk₂ (F : Frame V Pc Ω) (P P' : Pc) (p p' : V → Fin (F.N + 1)) : ℝ :=
  if P' = P then ∑ r ∈ F.roles P, ∑ r' ∈ F.roles P,
    if F.SameBlk r r' p p' then 1 else 0 else 0

private theorem lk₂_nonneg (P P' : Pc) (p p' : V → Fin (F.N + 1)) : 0 ≤ F.lk₂ P P' p p' := by
  unfold lk₂
  split_ifs
  · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  · exact le_rfl

private theorem one_le_lk₂ {i j : Pc × Ω × (V → Fin (F.N + 1))} (hij : j.1 = i.1)
    {g₁ g₂ : Bool × Fin (F.N + 1)} (hg₁ : g₁ ∈ F.el i) (hg₂ : g₂ ∈ F.el j)
    (hb : F.block g₁ = F.block g₂) : 1 ≤ F.lk₂ i.1 j.1 i.2.2 j.2.2 := by
  obtain ⟨-, r, hr, hrg⟩ := mem_el.1 hg₁
  obtain ⟨-, r', hr', hrg'⟩ := mem_el.1 hg₂
  rw [hij] at hr'
  rw [← hrg, ← hrg'] at hb
  have hE : F.SameBlk r r' i.2.2 j.2.2 := congrArg Fin.val hb
  rw [lk₂, ite_eq_left hij, ← sum_product']
  refine le_trans ?_ (single_le_sum (a := (r, r')) (f := fun t : Role V × Role V ↦
    if F.SameBlk t.1 t.2 i.2.2 j.2.2 then (1 : ℝ) else 0)
    (fun _ _ ↦ by split_ifs <;> norm_num) (mem_product.2 ⟨hr, hr'⟩))
  simp [hE]

private theorem sum_lk₂_le {k : ℕ} (hk : ∀ P, #(F.roles P) ≤ k) (P : Pc) :
    ∑ P', ∑ o, ∑ o', F.wt P o * F.wt P' o' * F.lk₂ P P' o.2 o'.2 ≤
      ∑ _r ∈ F.roles P, (k : ℝ) * (2 * F.ℓ / F.s₀) := by
  rw [sum_eq_single P (fun P' _ h ↦ by simp [lk₂, h]) (by simp)]
  simp only [lk₂, ite_true]
  rw [sum_pr₂ (F.roles P) (F.roles P) F.SameBlk]
  refine sum_le_sum fun r hr ↦ ?_
  refine (sum_le_card_nsmul _ _ (2 * (F.ℓ : ℝ) / F.s₀) fun r' _ ↦ ?_).trans ?_
  · exact pr₂_le (by positivity) fun o' _ ↦ pr_blk_le hr _
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk P) (by positivity)

/-- The second linkage sum. -/
theorem linkage₂ {k : ℕ} (hk : ∀ P, #(F.roles P) ≤ k) :
    ∑ i, ∑ j with j.1 = i.1 ∧ ∃ g₁ ∈ F.el i, ∃ g₂ ∈ F.el j, F.block g₁ = F.block g₂,
        F.wq i * F.wq j ≤ k * #F.allRoles * (2 * F.ℓ / F.s₀) := by
  have h : ∀ i j : Pc × Ω × (V → Fin (F.N + 1)),
      (if j.1 = i.1 ∧ ∃ g₁ ∈ F.el i, ∃ g₂ ∈ F.el j, F.block g₁ = F.block g₂
        then F.wq i * F.wq j else 0) ≤ F.wq i * F.wq j * F.lk₂ i.1 j.1 i.2.2 j.2.2 := by
    intro i j
    have h₀ := mul_nonneg (wq_nonneg i) (wq_nonneg j)
    split_ifs with h
    · obtain ⟨hij, g₁, hg₁, g₂, hg₂, hb⟩ := h
      exact le_mul_of_one_le_right h₀ (one_le_lk₂ hij hg₁ hg₂ hb)
    · exact mul_nonneg h₀ (lk₂_nonneg _ _ _ _)
  simp only [sum_filter]
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h i j).trans ((sum_sum_le lk₂_nonneg).trans ?_)
  refine (sum_le_sum fun P _ ↦ sum_lk₂_le hk P).trans_eq ?_
  rw [sum_roles fun _ _ ↦ (k : ℝ) * (2 * F.ℓ / F.s₀), sum_const, nsmul_eq_mul]
  ring

theorem sum_wt (P : Pc) : ∑ o, F.wt P o = 1 := by
  rw [Fintype.sum_prod_type, ← F.π_sum P]
  refine sum_congr rfl fun ω _ ↦ ?_
  simp only [wt]
  rw [← mul_sum]
  by_cases hω : F.π P ω = 0
  · simp [hω]
  · rw [sum_mass _ (win_nonempty hω), mul_one]

theorem pr_exists_le {α : Type*} (S : Finset α) (P : Pc)
    (E : α → (V → Fin (F.N + 1)) → Prop) :
    F.pr P (fun _ p ↦ ∃ t ∈ S, E t p) ≤ ∑ t ∈ S, F.pr P fun _ p ↦ E t p := by
  simp only [fun t ↦ pr_eq (F := F) (P := P) (E t)]
  rw [pr_eq (fun p ↦ ∃ t ∈ S, E t p), sum_comm]
  refine sum_le_sum fun o _ ↦ ?_
  have h₀ : ∀ t ∈ S, (0 : ℝ) ≤ if E t o.2 then F.wt P o else 0 := fun t _ ↦ by
    split_ifs
    · exact wt_nonneg o
    · exact le_rfl
  split_ifs with h
  · obtain ⟨t, ht, h⟩ := h
    refine le_trans ?_ (single_le_sum h₀ ht)
    simp [h]
  · exact sum_nonneg h₀

/-- The bound for a pair of roles with values in the same block. -/
private noncomputable def loss (F : Frame V Pc Ω) (t : Role V × Role V) : ℝ :=
  2 * F.ℓ / F.s₀ + if F.supp t.1 = F.supp t.2 ∧ |F.off t.1 - F.off t.2| < F.ℓ then 1 else 0

private theorem pr_not_gen_le (P : Pc) : F.pr P (fun _ p ↦ ¬ F.Gen P p) ≤
    ∑ t ∈ F.pairs with F.own t.1 = P, F.loss t := by
  let S := F.pairs.filter fun t ↦ F.own t.1 = P
  have h₁ : F.pr P (fun _ p ↦ ¬ F.Gen P p) ≤
      F.pr P (fun _ p ↦ ∃ t ∈ S, F.SameBlk t.1 t.2 p p) := by
    refine pr_mono fun _ p _ _ h ↦ ?_
    simp only [Gen] at h
    push Not at h
    obtain ⟨r, hr, s, hs, hne, h⟩ := h
    exact ⟨(r, s), mem_filter.2 ⟨mem_pairs.2 ⟨P, hr, hs, hne⟩, own_of_mem hr⟩, h⟩
  refine h₁.trans ((pr_exists_le S P fun t p ↦ F.SameBlk t.1 t.2 p p).trans
    (sum_le_sum fun t ht ↦ ?_))
  obtain ⟨hr, hs, hne⟩ := of_mem_pairs ht
  exact pr_nongeneric_le hr hs hne

private theorem sum_loss : ∑ t ∈ F.pairs, F.loss t =
    #F.pairs * (2 * F.ℓ / F.s₀) + #F.badPairs := by
  simp only [loss, sum_add_distrib, sum_const, nsmul_eq_mul, badPairs, card_filter]
  push_cast
  rfl

/-- The weight of the generic placements. -/
theorem le_sum_wq (c : Pc → ℝ) (hc₀ : ∀ P, 0 ≤ c P) (hc₁ : ∀ P, c P ≤ 1) :
    F.φ * ∑ P, c P - (#F.pairs * (2 * F.ℓ / F.s₀) + #F.badPairs) ≤ ∑ i, F.wq i * c i.1 := by
  have h₂ : ∑ i, F.wq i * c i.1 =
      ∑ P, F.φ * c P * (1 - F.pr P (fun _ p ↦ ¬ F.Gen P p)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun P _ ↦ ?_
    rw [pr_eq (fun p ↦ ¬ F.Gen P p), ← sum_wt (F := F) P, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun o _ ↦ ?_
    by_cases h : F.Gen P o.2
    · simp only [wq, h, ite_true, not_true_eq_false, ite_false]; ring
    · simp only [wq, h, ite_false, not_false_eq_true, ite_true]; ring
  have h₃ : ∑ P, F.pr P (fun _ p ↦ ¬ F.Gen P p) ≤
      #F.pairs * (2 * F.ℓ / F.s₀) + #F.badPairs := by
    refine (sum_le_sum fun P _ ↦ pr_not_gen_le P).trans_eq ?_
    rw [← sum_loss]
    exact sum_fiberwise F.pairs (fun t ↦ F.own t.1) F.loss
  rw [h₂, mul_sum]
  refine le_trans (sub_le_sub_left h₃ _) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun P _ ↦ ?_
  have h₄ := pr_nonneg P (fun _ p ↦ ¬ F.Gen P p)
  have h₅ : F.φ * c P ≤ 1 := (mul_le_of_le_one_left (hc₀ P) F.φ_le).trans (hc₁ P)
  nlinarith

end LittleGrasshopper.Gracious.Frame
