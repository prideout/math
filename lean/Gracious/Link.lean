/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Density

/-!
# Links between two placements

Two independent placements are *linked* if they use the same label or length, and if two other
values are in the same block. This is unlikely, except if the roles are determined by one vertex on
each side, and if the labels of the hubs at these vertices satisfy one of a few near-coincidences
(`Close`).
-/

open Finset Function

set_option linter.style.openClassical false -- all sets of vertices are arbitrary
open scoped Classical

namespace LittleGrasshopper.Gracious.Frame

variable {V Pc Ω : Type} [Fintype V] [Fintype Pc] [Fintype Ω]

/-- The probability of the outcome `o` for the piece `P`. -/
noncomputable def wt (F : Frame V Pc Ω) (P : Pc) (o : Ω × (V → Fin (F.N + 1))) : ℝ :=
  F.π P o.1 * mass (F.win P o.1) o.2

/-- The probability of an event for two independent placements of `P` and `P'`. -/
noncomputable def pr₂ (F : Frame V Pc Ω) (P P' : Pc)
    (E : (V → Fin (F.N + 1)) → (V → Fin (F.N + 1)) → Prop) : ℝ :=
  ∑ o, ∑ o', if E o.2 o'.2 then F.wt P o * F.wt P' o' else 0

/-- The distance of the hub from its end of the range, for a role with a single vertex outside `H`,
and `0` for a label. -/
noncomputable def off (F : Frame V Pc Ω) : Role V → ℤ
  | .inl _ => 0
  | .inr (x, y) => if x ∈ F.H then F.hat x else F.hat y

/-- The roles are determined by one vertex on each side, and the labels of the hubs nearly
coincide. -/
def Close (F : Frame V Pc Ω) (r s r' s' : Role V) : Prop :=
  (∃ w, F.supp r = {w} ∧ F.supp s = {w}) ∧ (∃ w, F.supp r' = {w} ∧ F.supp s' = {w}) ∧
    (|(F.off r - F.off s) - (F.off r' - F.off s')| < F.ℓ ∨
      |(F.off r - F.off s) + (F.off r' - F.off s')| < F.ℓ)

variable {F : Frame V Pc Ω} {P P' : Pc}

theorem wt_nonneg (o : Ω × (V → Fin (F.N + 1))) : 0 ≤ F.wt P o :=
  mul_nonneg (F.π_nonneg P _) (mass_nonneg _ _)

theorem pr_eq (E : (V → Fin (F.N + 1)) → Prop) :
    F.pr P (fun _ p ↦ E p) = ∑ o, if E o.2 then F.wt P o else 0 := by
  rw [Fintype.sum_prod_type, pr]
  refine sum_congr rfl fun ω _ ↦ ?_
  rw [sum_filter, mul_sum]
  exact sum_congr rfl fun p _ ↦ by simp only [wt]; split_ifs <;> simp

theorem sum_wt_le : ∑ o, F.wt P o ≤ 1 := by
  have h := pr_le_one (F := F) P (fun _ _ ↦ True)
  rw [pr_eq (fun _ ↦ True)] at h
  simpa using h

theorem of_wt_ne_zero {o : Ω × (V → Fin (F.N + 1))} (h : F.wt P o ≠ 0) :
    F.π P o.1 ≠ 0 ∧ ∀ v, o.2 v ∈ F.win P o.1 v :=
  ⟨left_ne_zero_of_mul h, mem_of_mass_ne_zero _ (right_ne_zero_of_mul h)⟩

theorem pr₂_comm (E : (V → Fin (F.N + 1)) → (V → Fin (F.N + 1)) → Prop) :
    F.pr₂ P P' E = F.pr₂ P' P (fun p' p ↦ E p p') := by
  rw [pr₂, pr₂, sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [mul_comm]

/-- A bound for every fixed placement of the second piece, on average. -/
theorem pr₂_le_sum {E : (V → Fin (F.N + 1)) → (V → Fin (F.N + 1)) → Prop}
    (M : Ω × (V → Fin (F.N + 1)) → ℝ)
    (h : ∀ o', F.wt P' o' ≠ 0 → F.pr P (fun _ p ↦ E p o'.2) ≤ M o') :
    F.pr₂ P P' E ≤ ∑ o', F.wt P' o' * M o' := by
  rw [pr₂, sum_comm]
  refine sum_le_sum fun o' _ ↦ ?_
  by_cases ho : F.wt P' o' = 0
  · simp [ho]
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h o' ho) (wt_nonneg o'))
    rw [pr_eq (fun p ↦ E p o'.2), mul_sum]
    exact sum_congr rfl fun o _ ↦ by split_ifs <;> ring

theorem pr₂_le {E : (V → Fin (F.N + 1)) → (V → Fin (F.N + 1)) → Prop} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ o', F.wt P' o' ≠ 0 → F.pr P (fun _ p ↦ E p o'.2) ≤ M) : F.pr₂ P P' E ≤ M := by
  refine (pr₂_le_sum (fun _ ↦ M) h).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left hM sum_wt_le

theorem pr₂_mono {E E' : (V → Fin (F.N + 1)) → (V → Fin (F.N + 1)) → Prop}
    (h : ∀ o o', F.wt P o ≠ 0 → F.wt P' o' ≠ 0 → E o.2 o'.2 → E' o.2 o'.2) :
    F.pr₂ P P' E ≤ F.pr₂ P P' E' := by
  refine sum_le_sum fun o _ ↦ sum_le_sum fun o' _ ↦ ?_
  have h₀ : 0 ≤ F.wt P o * F.wt P' o' := mul_nonneg (wt_nonneg o) (wt_nonneg o')
  by_cases ho : F.wt P o * F.wt P' o' = 0
  · simp [ho]
  · have := h o o' (left_ne_zero_of_mul ho) (right_ne_zero_of_mul ho)
    split_ifs with h₁ h₂ <;> first | exact le_rfl | exact h₀ | exact absurd (this h₁) h₂

theorem pr₂_or_le (E E' : (V → Fin (F.N + 1)) → (V → Fin (F.N + 1)) → Prop) :
    F.pr₂ P P' (fun p p' ↦ E p p' ∨ E' p p') ≤ F.pr₂ P P' E + F.pr₂ P P' E' := by
  simp only [pr₂, ← sum_add_distrib]
  refine sum_le_sum fun o _ ↦ sum_le_sum fun o' _ ↦ ?_
  have h₀ : 0 ≤ F.wt P o * F.wt P' o' := mul_nonneg (wt_nonneg o) (wt_nonneg o')
  by_cases h : E o.2 o'.2 <;> by_cases h' : E' o.2 o'.2 <;> simp [h, h', h₀]

/-- The label of `w`, measured from the end of the range that is far from the lower or upper
side. -/
noncomputable def far (F : Frame V Pc Ω) (p : V → Fin (F.N + 1)) (w : V) : ℤ :=
  if w ∈ F.A then F.N - (p w : ℕ) else (p w : ℕ)

theorem far_injective (p : V → Fin (F.N + 1)) (w : V) :
    Injective fun z ↦ F.far (update p w z) w := by
  intro z z' h
  simp only [far, update_self] at h
  have := z.isLt; have := z'.isLt
  ext
  split_ifs at h <;> omega

/-- The value of a role that is determined by a single vertex. -/
theorem val_of_supp {r : Role V} (hr : r ∈ F.roles P) {w : V} (hw : F.supp r = {w})
    {o : Ω × (V → Fin (F.N + 1))} (ho : F.wt P o ≠ 0) :
    (((F.val o.2 r).2 : ℕ) : ℤ) = F.far o.2 w - F.off r ∨
      (((F.val o.2 r).2 : ℕ) : ℤ) = F.N - (F.far o.2 w - F.off r) := by
  obtain ⟨hω, hp⟩ := of_wt_ne_zero ho
  have hwP := mem_supp_of_mem_roles hr (v := w) (by simp [hw])
  have hN := F.N_ge
  have h₁ := (mem_win hwP).1 (hp w)
  have h₂ := F.X_ge P _ hω
  have h₃ := F.XY P _ hω
  have h₄ := F.Y_le P _ hω
  rcases r with v | ⟨x, y⟩
  · rw [supp, singleton_inj] at hw
    subst hw
    simp only [val, far, off]
    split_ifs <;> omega
  · obtain ⟨hxA, hxy, -⟩ := mem_roles_inr.1 hr
    have hyA := (F.bip _ _ hxy).1 hxA
    have hwmem : w ∈ F.supp (.inr (x, y)) := by simp [hw]
    simp only [supp, mem_filter, mem_insert, mem_singleton] at hwmem
    left
    by_cases hx : x ∈ F.H
    · have hwy : w = y := hwmem.1.resolve_left fun e ↦ hwmem.2 (e ▸ hx)
      subst hwy
      have hh := hub_val_of_mem hx hxA
      have hh' := F.hat_lt x hx
      simp only [hyA, ite_false] at h₁
      simp only [val, far, off, hyA, hx, ite_true, ite_false, lab_of_mem hx,
        lab_of_notMem hwmem.2]
      rw [val_sub_of_le (by omega), hh]
      omega
    · have hy : y ∈ F.H := by
        by_contra hy
        have hx' : x ∈ F.supp (.inr (x, y)) := by simp [supp, hx]
        have hy' : y ∈ F.supp (.inr (x, y)) := by simp [supp, hy]
        rw [hw, mem_singleton] at hx' hy'
        exact hxy.ne (hx'.trans hy'.symm)
      have hwx : w = x := hwmem.1.resolve_right fun e ↦ hwmem.2 (e ▸ hy)
      subst hwx
      have hh := hub_val_of_notMem (F := F) hyA
      have hh' := F.hat_lt y hy
      simp only [hxA, ite_true] at h₁
      simp only [val, far, off, hxA, hx, ite_true, ite_false, lab_of_mem hy, lab_of_notMem hx]
      rw [val_sub_of_le (by omega), hh]
      omega

/-- If at most `n` positions of `w` are possible, the probability is at most `n / s₀`. -/
theorem pr_far_le {w : V} (hw : w ∉ F.H ∧ F.pc w = P) (T : Finset ℤ) :
    F.pr P (fun _ p ↦ F.far p w ∈ T) ≤ #T / F.s₀ := by
  refine pr_le_of_card_le hw (Nat.cast_nonneg _) fun _ p ↦ ?_
  norm_cast
  exact card_le_card_of_injOn (fun z ↦ F.far (update p w z) w) (fun z hz ↦ by simpa using hz)
    (far_injective p w).injOn

private theorem card_near (c : ℤ) :
    #((Ioo (c - F.ℓ) (c + F.ℓ)).filter fun t ↦ ∃ u, 2 * u = t) ≤ 2 * F.ℓ := by
  refine (card_filter_le _ _).trans ?_
  rw [Int.card_Ioo]; omega

/-- The far label is nearly determined by an approximate equation. -/
theorem pr_two_far_le {w : V} (hw : w ∉ F.H ∧ F.pc w = P) (c : ℤ) :
    F.pr P (fun _ p ↦ |2 * F.far p w - c| < F.ℓ) ≤ 2 * F.ℓ / F.s₀ := by
  refine pr_le_of_card_le hw (by positivity) fun _ p ↦ ?_
  norm_cast
  refine le_trans (card_le_card_of_injOn (fun z ↦ 2 * F.far (update p w z) w)
    (t := (Ioo (c - F.ℓ) (c + F.ℓ)).filter fun t ↦ ∃ u, 2 * u = t) (fun z hz ↦ ?_) ?_)
    (card_near c)
  · have hz : |2 * F.far (update p w z) w - c| < F.ℓ := by simpa using hz
    rw [abs_lt] at hz
    simp only [coe_filter, mem_Ioo, Set.mem_ofPred_eq]
    exact ⟨by omega, _, rfl⟩
  · intro z _ z' _ h
    exact far_injective p w (by simpa using h)

private theorem link_arith {l N t t' a b a' b' u u' v v' : ℤ}
    (h₁ : v = t - a ∨ v = N - (t - a)) (h₂ : u = t - b ∨ u = N - (t - b))
    (h₃ : v' = t' - a' ∨ v' = N - (t' - a')) (h₄ : u' = t' - b' ∨ u' = N - (t' - b'))
    (h₅ : v = v') (h₆ : |u - u'| < l ∨ |u + u' - N| < l) :
    ((|(a - b) - (a' - b')| < l ∨ |(a - b) + (a' - b')| < l) ∧
        (t = t' - a' + a ∨ t = N + a + a' - t')) ∨
      (|2 * t' - (N + a' - a + b + b')| < l ∧ t = t' - a' + a) ∨
      (|2 * t' - (N + a + a' - b + b')| < l ∧ t = N + a + a' - t') := by
  simp only [abs_lt] at *
  have h₇ : t = t' - a' + a ∨ t = N + a + a' - t' := by omega
  have h₈ : (-l < (t - b) - (t' - b') ∧ (t - b) - (t' - b') < l) ∨
      (-l < (t - b) + (t' - b') - N ∧ (t - b) + (t' - b') - N < l) := by
    clear h₁ h₃ h₅ h₇
    rcases h₂ with rfl | rfl <;> rcases h₄ with rfl | rfl <;> omega
  clear h₁ h₂ h₃ h₄ h₅ h₆
  rcases h₇ with rfl | rfl <;> rcases h₈ with h₈ | h₈
  · exact .inl ⟨.inl (by omega), .inl rfl⟩
  · exact .inr (.inl ⟨by omega, rfl⟩)
  · exact .inr (.inr ⟨by omega, rfl⟩)
  · exact .inl ⟨.inr (by omega), .inr rfl⟩

private theorem mixed_le {w w' : V} (hw : w ∉ F.H ∧ F.pc w = P) (hw' : w' ∉ F.H ∧ F.pc w' = P')
    (c : ℤ) (g : ℤ → ℤ) :
    F.pr₂ P P' (fun p p' ↦ |2 * F.far p' w' - c| < F.ℓ ∧ F.far p w = g (F.far p' w')) ≤
      2 * F.ℓ / F.s₀ ^ 2 := by
  have hs := F.s₀_cast_pos
  calc _ ≤ ∑ o', F.wt P' o' * (if |2 * F.far o'.2 w' - c| < F.ℓ then 1 / (F.s₀ : ℝ) else 0) := by
        refine pr₂_le_sum _ fun o' _ ↦ ?_
        split_ifs with h
        · refine le_trans (pr_mono fun _ _ _ _ h ↦ ?_)
            ((pr_far_le hw {g (F.far o'.2 w')}).trans_eq (by simp))
          exact mem_singleton.2 h.2
        · exact (pr_mono fun _ _ _ _ h' ↦ h h'.1).trans_eq (by simp [pr])
    _ = F.pr P' (fun _ p ↦ |2 * F.far p w' - c| < F.ℓ) / F.s₀ := by
        rw [pr_eq (fun p ↦ |2 * F.far p w' - c| < F.ℓ), sum_div]
        exact sum_congr rfl fun o _ ↦ by split_ifs <;> ring
    _ ≤ 2 * F.ℓ / F.s₀ / F.s₀ := by gcongr; exact pr_two_far_le hw' c
    _ = _ := by rw [div_div, sq]

variable {r s r' s' : Role V}

/-- What a link means for roles that are determined by one vertex on each side. -/
private theorem link_cases {w w' : V} (hr : r ∈ F.roles P) (hs : s ∈ F.roles P)
    (hr' : r' ∈ F.roles P') (hs' : s' ∈ F.roles P') (hw : F.supp r = {w}) (hws : F.supp s = {w})
    (hw' : F.supp r' = {w'}) (hws' : F.supp s' = {w'}) {o o' : Ω × (V → Fin (F.N + 1))}
    (ho : F.wt P o ≠ 0) (ho' : F.wt P' o' ≠ 0) (hE : F.val o.2 r = F.val o'.2 r')
    (hE' : blk F.N F.ℓ (F.val o.2 s).2 = blk F.N F.ℓ (F.val o'.2 s').2) :
    (F.Close r s r' s' ∧ F.far o.2 w ∈ ({F.far o'.2 w' - F.off r' + F.off r,
        F.N + F.off r + F.off r' - F.far o'.2 w'} : Finset ℤ)) ∨
      (|2 * F.far o'.2 w' - (F.N + F.off r' - F.off r + F.off s + F.off s')| < F.ℓ ∧
        F.far o.2 w = F.far o'.2 w' - F.off r' + F.off r) ∨
      (|2 * F.far o'.2 w' - (F.N + F.off r + F.off r' - F.off s + F.off s')| < F.ℓ ∧
        F.far o.2 w = F.N + F.off r + F.off r' - F.far o'.2 w') := by
  have h₅ : (((F.val o.2 r).2 : ℕ) : ℤ) = ((F.val o'.2 r').2 : ℕ) := by rw [hE]
  have h₆ := close_of_blk_eq F.ℓ_pos (Nat.lt_succ_iff.1 (F.val o.2 s).2.isLt)
    (Nat.lt_succ_iff.1 (F.val o'.2 s').2.isLt) hE'
  rcases link_arith (val_of_supp hr hw ho) (val_of_supp hs hws ho) (val_of_supp hr' hw' ho')
    (val_of_supp hs' hws' ho') h₅ h₆ with ⟨h, h'⟩ | h | h
  · refine .inl ⟨⟨⟨w, hw, hws⟩, ⟨w', hw', hws'⟩, h⟩, ?_⟩
    rw [mem_insert, mem_singleton]
    exact h'
  · exact .inr (.inl h)
  · exact .inr (.inr h)

private theorem close_le {w : V} (hw : w ∉ F.H ∧ F.pc w = P) (c c' : ℤ → ℤ) (w' : V)
    (Q : Prop) :
    F.pr₂ P P' (fun p p' ↦ Q ∧ F.far p w ∈ ({c (F.far p' w'), c' (F.far p' w')} : Finset ℤ)) ≤
      if Q then 2 / (F.s₀ : ℝ) else 0 := by
  split_ifs with hQ
  · refine pr₂_le (by positivity) fun o' _ ↦ ?_
    refine le_trans (pr_mono fun _ _ _ _ h ↦ h.2) ((pr_far_le hw _).trans ?_)
    gcongr
    exact_mod_cast card_le_two
  · refine pr₂_le le_rfl fun o' _ ↦ ?_
    exact (pr_mono fun _ _ _ _ h' ↦ hQ h'.1).trans_eq (pr_false P)

/-- The probability of a link between two pairs of different roles. -/
theorem link_le (hr : r ∈ F.roles P) (hs : s ∈ F.roles P) (hrs : r ≠ s) (hr' : r' ∈ F.roles P')
    (hs' : s' ∈ F.roles P') (hrs' : r' ≠ s') :
    F.pr₂ P P' (fun p p' ↦ F.val p r = F.val p' r' ∧
        blk F.N F.ℓ (F.val p s).2 = blk F.N F.ℓ (F.val p' s').2) ≤
      4 * F.ℓ / F.s₀ ^ 2 + if F.Close r s r' s' then 2 / (F.s₀ : ℝ) else 0 := by
  have hs₀ := F.s₀_cast_pos
  have hc : (0 : ℝ) ≤ if F.Close r s r' s' then 2 / (F.s₀ : ℝ) else 0 := by
    split_ifs <;> positivity
  have h24 : 2 * (F.ℓ : ℝ) / F.s₀ ^ 2 ≤ 4 * F.ℓ / F.s₀ ^ 2 := by gcongr; norm_num
  by_cases h : F.supp r = F.supp s
  swap
  · refine le_trans (pr₂_le (by positivity) fun o' _ ↦ pr_val_eq_blk_le hr hs h _ _) ?_
    linarith
  by_cases h' : F.supp r' = F.supp s'
  swap
  · rw [pr₂_comm]
    refine le_trans (pr₂_le (by positivity) fun o' _ ↦ ?_)
      (le_trans h24 (le_add_of_nonneg_right hc))
    refine le_trans (pr_mono fun _ _ _ _ h ↦ ?_)
      (pr_val_eq_blk_le hr' hs' h' (F.val o'.2 r) (blk F.N F.ℓ (F.val o'.2 s).2))
    exact ⟨h.1.symm, h.2.symm⟩
  obtain ⟨w, hw⟩ := supp_eq_singleton hr hs hrs h
  obtain ⟨w', hw'⟩ := supp_eq_singleton hr' hs' hrs' h'
  have hwP := mem_supp_of_mem_roles hr (v := w) (by simp [hw])
  have hwP' := mem_supp_of_mem_roles hr' (v := w') (by simp [hw'])
  refine (pr₂_mono (E' := fun p p' ↦
    (F.Close r s r' s' ∧ F.far p w ∈ ({F.far p' w' - F.off r' + F.off r,
        F.N + F.off r + F.off r' - F.far p' w'} : Finset ℤ)) ∨
      (|2 * F.far p' w' - (F.N + F.off r' - F.off r + F.off s + F.off s')| < F.ℓ ∧
        F.far p w = F.far p' w' - F.off r' + F.off r) ∨
      (|2 * F.far p' w' - (F.N + F.off r + F.off r' - F.off s + F.off s')| < F.ℓ ∧
        F.far p w = F.N + F.off r + F.off r' - F.far p' w')) fun o o' ho ho' hE ↦
    link_cases hr hs hr' hs' hw (h ▸ hw) hw' (h' ▸ hw') ho ho' hE.1 hE.2).trans
    ((pr₂_or_le _ _).trans ?_)
  have h₂ := close_le (P' := P') hwP (fun t ↦ t - F.off r' + F.off r)
    (fun t ↦ F.N + F.off r + F.off r' - t) w' (F.Close r s r' s')
  have h₃ := mixed_le hwP hwP' (F.N + F.off r' - F.off r + F.off s + F.off s')
    (fun t ↦ t - F.off r' + F.off r)
  have h₄ := mixed_le hwP hwP' (F.N + F.off r + F.off r' - F.off s + F.off s')
    (fun t ↦ F.N + F.off r + F.off r' - t)
  have h₅ : 4 * (F.ℓ : ℝ) / F.s₀ ^ 2 = 2 * F.ℓ / F.s₀ ^ 2 + 2 * F.ℓ / F.s₀ ^ 2 := by ring
  refine (add_le_add h₂ ((pr₂_or_le _ _).trans (add_le_add h₃ h₄))).trans_eq ?_
  rw [h₅, add_comm]

/-- Two different roles of a piece have values in the same block with small probability, except if
they are determined by the same vertex, and the labels of the hubs are close. -/
theorem pr_nongeneric_le (hr : r ∈ F.roles P) (hs : s ∈ F.roles P) (hrs : r ≠ s) :
    F.pr P (fun _ p ↦ blk F.N F.ℓ (F.val p r).2 = blk F.N F.ℓ (F.val p s).2) ≤
      2 * F.ℓ / F.s₀ +
        if F.supp r = F.supp s ∧ |F.off r - F.off s| < F.ℓ then 1 else 0 := by
  have hs₀ := F.s₀_cast_pos
  by_cases h : F.supp r = F.supp s
  swap
  · refine (pr_blk_eq_le hr hs h).trans ?_
    simp [h]
  by_cases hc : |F.off r - F.off s| < F.ℓ
  · rw [ite_eq_left ⟨h, hc⟩]
    exact (pr_le_one P _).trans (le_add_of_nonneg_left (by positivity))
  · rw [ite_eq_right fun h ↦ hc h.2, add_zero]
    obtain ⟨w, hw⟩ := supp_eq_singleton hr hs hrs h
    have hwP := mem_supp_of_mem_roles hr (v := w) (by simp [hw])
    rw [pr_eq]
    refine le_trans ?_ (pr_two_far_le hwP (F.N + F.off r + F.off s))
    rw [pr_eq (fun p ↦ |2 * F.far p w - (F.N + F.off r + F.off s)| < F.ℓ)]
    refine sum_le_sum fun o _ ↦ ?_
    by_cases ho : F.wt P o = 0
    · simp [ho]
    have h₁ := val_of_supp hr hw ho
    have h₂ := val_of_supp hs (h ▸ hw) ho
    split_ifs with h₃ h₄
    · exact le_rfl
    · have h₆ := close_of_blk_eq F.ℓ_pos (Nat.lt_succ_iff.1 (F.val o.2 r).2.isLt)
        (Nat.lt_succ_iff.1 (F.val o.2 s).2.isLt) h₃
      exfalso
      rw [abs_lt] at hc h₄ h₆
      rw [abs_lt] at h₆
      omega
    · exact wt_nonneg o
    · exact le_rfl

end LittleGrasshopper.Gracious.Frame
