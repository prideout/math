/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Chance

/-!
# Densities

The probabilities that a vertex has a given label, and that an edge has a given length, in terms of
the density bounds `gX`, `gY` and `gD` of the positions.
-/

open Finset Function

set_option linter.style.openClassical false -- all sets of vertices are arbitrary
open scoped Classical

namespace LittleGrasshopper.Gracious.Frame

variable {V Pc Ω : Type} [Fintype V] [Fintype Pc] [Fintype Ω]

/-- The density bound for the label of `w`. -/
noncomputable def gV (F : Frame V Pc Ω) (w : V) (z : ℤ) : ℝ :=
  if w ∈ F.A then F.gX (F.pc w) z else F.gY (F.pc w) z

/-- The density bound for the length of the edge `(x, y)` at a piece, where `x ∈ A`. -/
noncomputable def gE (F : Frame V Pc Ω) (e : V × V) (z : ℤ) : ℝ :=
  if e.1 ∈ F.H then F.gY (F.pc e.2) z else if e.2 ∈ F.H then F.gX (F.pc e.1) (F.N - z)
    else F.gD (F.pc e.1) z

variable {F : Frame V Pc Ω}

theorem gV_nonneg (w : V) (z : ℤ) : 0 ≤ F.gV w z := by
  unfold gV; split_ifs <;> simp [F.gX_nonneg, F.gY_nonneg]

theorem gE_nonneg (e : V × V) (z : ℤ) : 0 ≤ F.gE e z := by
  unfold gE; split_ifs <;> simp [F.gX_nonneg, F.gY_nonneg, F.gD_nonneg]

theorem mem_win {P : Pc} {ω : Ω} {v : V} (hv : v ∉ F.H ∧ F.pc v = P) {z : Fin (F.N + 1)} :
    z ∈ F.win P ω v ↔ (if v ∈ F.A then F.X P ω else F.Y P ω) ≤ (z : ℕ) ∧
      ((z : ℕ) : ℤ) < (if v ∈ F.A then F.X P ω else F.Y P ω) + F.U ∧
      ((∃ x ∈ F.L, F.G.Adj v x) → Central F.N F.ℓ F.q z) := by
  rw [win, ite_eq_left hv, mem_filter]; simp

private theorem label_aux {w : V} (hw : w ∉ F.H) (z : Fin (F.N + 1)) {z' : ℤ}
    (hz : |((z : ℕ) : ℤ) - z'| ≤ 5 * F.U) :
    F.N * (F.s₀ * F.pr (F.pc w) (fun _ p ↦ p w = z)) ≤ F.U * F.gV w z' := by
  let x : Ω → ℤ := fun ω ↦ if w ∈ F.A then F.X (F.pc w) ω else F.Y (F.pc w) ω
  have h₁ : F.pr (F.pc w) (fun _ p ↦ p w = z) ≤
      ∑ ω, F.π (F.pc w) ω * if x ω ≤ (z : ℕ) ∧ ((z : ℕ) : ℤ) < x ω + F.U then 1 / (F.s₀ : ℝ)
        else 0 := by
    refine pr_le_sum _ fun ω hω ↦ ?_
    split_ifs with h
    · rw [le_div_iff₀' s₀_cast_pos]
      refine le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_win hω ⟨hw, rfl⟩)
        (sum_nonneg fun p _ ↦ mass_nonneg _ p))
        (sum_mass_le_of_card_le _ w _ zero_le_one fun p ↦ ?_)
      norm_cast
      refine card_le_one.2 fun u hu u' hu' ↦ ?_
      simp only [update_self, mem_filter] at hu hu'
      rw [hu.2, hu'.2]
    · refine (sum_eq_zero fun p hp ↦ ?_).le
      by_contra h₀
      have h₁ := (mem_win ⟨hw, rfl⟩).1 (mem_of_mass_ne_zero _ h₀ w)
      have h₂ : p w = z := by simpa using hp
      rw [h₂] at h₁
      exact h ⟨h₁.1, h₁.2.1⟩
  have h₂ : (F.N : ℝ) * ∑ ω with x ω ≤ (z : ℕ) ∧ ((z : ℕ) : ℤ) < x ω + F.U, F.π (F.pc w) ω ≤
      F.U * F.gV w z' := by
    by_cases hA : w ∈ F.A
    · simpa [x, gV, hA] using F.X_window (F.pc w) z z' hz
    · simpa [x, gV, hA] using F.Y_window (F.pc w) z z' hz
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h₂
  rw [← le_div_iff₀' s₀_cast_pos]
  refine h₁.trans (le_of_eq ?_)
  rw [sum_filter, sum_div]
  exact sum_congr rfl fun ω _ ↦ by split_ifs <;> ring

theorem s₀_mul_le {a : ℝ} (ha : 0 ≤ a) : (F.s₀ : ℝ) * (F.U * a) ≤ F.U ^ 2 * a := by
  have : (F.s₀ : ℝ) ≤ F.U := by exact_mod_cast F.s₀_le
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) F.U) ha]

/-- The probability that `w` has the label `z`. -/
theorem pr_label_le {w : V} (hw : w ∉ F.H) (z : Fin (F.N + 1)) {z' : ℤ}
    (hz : |((z : ℕ) : ℤ) - z'| ≤ 5 * F.U) :
    F.N * (F.s₀ ^ 2 * F.pr (F.pc w) (fun _ p ↦ p w = z)) ≤ F.U ^ 2 * F.gV w z' := by
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (label_aux hw z hz)
    s₀_cast_pos.le).trans (s₀_mul_le (gV_nonneg w z')))
  ring

theorem val_sub_of_le {a b : Fin (F.N + 1)} (h : (a : ℕ) ≤ b) : ((b - a : Fin _) : ℕ) = b - a :=
  Fin.sub_val_of_le h

private theorem inner_aux {P : Pc} {x y : V} (hr : .inr (x, y) ∈ F.roles P) (hx : x ∉ F.H)
    (hy : y ∉ F.H) (d : Fin (F.N + 1)) {z' : ℤ} (hd : |((d : ℕ) : ℤ) - z'| ≤ 4 * F.U) :
    F.N * (F.s₀ ^ 2 * F.pr P (fun _ p ↦ F.val p (.inr (x, y)) = (false, d))) ≤
      F.U ^ 2 * F.gD P z' := by
  obtain ⟨hxA, hxy, -⟩ := mem_roles_inr.1 hr
  have hyA := (F.bip _ _ hxy).1 hxA
  have hxP := mem_supp_of_mem_roles hr (v := x) (by simp [supp, hx])
  have hyP := mem_supp_of_mem_roles hr (v := y) (by simp [supp, hy])
  let C : Ω → Finset ℕ := fun ω ↦
    {u ∈ range F.U | (d : ℕ) + u - F.U < F.Y P ω - F.X P ω ∧ F.Y P ω - F.X P ω ≤ (d : ℕ) + u}
  have h₁ : F.pr P (fun _ p ↦ F.val p (.inr (x, y)) = (false, d)) ≤
      ∑ ω, F.π P ω * (#(C ω) / (F.s₀ : ℝ) ^ 2) := by
    refine pr_le_sum _ fun ω hω ↦ ?_
    rw [le_div_iff₀' (by have := F.s₀_cast_pos; positivity), sq, mul_assoc]
    have hx₀ : (F.s₀ : ℝ) ≤ #(F.win P ω x) := by exact_mod_cast card_win hω hxP
    have hy₀ : (F.s₀ : ℝ) ≤ #(F.win P ω y) := by exact_mod_cast card_win hω hyP
    refine le_trans (mul_le_mul hx₀ (mul_le_mul_of_nonneg_right hy₀
      (sum_nonneg fun p _ ↦ mass_nonneg _ p)) (mul_nonneg (by positivity)
      (sum_nonneg fun p _ ↦ mass_nonneg _ p)) (by positivity))
      (sum_mass_le_of_card_le₂ _ x y _ (by positivity) fun p ↦ ?_)
    norm_cast
    have h₂ := F.X_ge P ω hω
    have h₃ := F.XY P ω hω
    have key : ∀ z ∈ {z ∈ F.win P ω x ×ˢ F.win P ω y |
        F.val (update (update p x z.1) y z.2) (.inr (x, y)) = (false, d)},
        F.X P ω ≤ (z.1 : ℕ) ∧ ((z.1 : ℕ) : ℤ) < F.X P ω + F.U ∧ F.Y P ω ≤ (z.2 : ℕ) ∧
          ((z.2 : ℕ) : ℤ) < F.Y P ω + F.U ∧ (z.2 : ℕ) = z.1 + d := by
      rintro ⟨z, t⟩ hz
      obtain ⟨hz, hzd⟩ := mem_filter.1 hz
      obtain ⟨hz₁, hz₂⟩ := mem_product.1 hz
      have hz₁ := (mem_win hxP).1 hz₁
      have hz₂ := (mem_win hyP).1 hz₂
      simp only [hxA, hyA, ite_true, ite_false] at hz₁ hz₂
      simp only [val, lab_of_notMem hx, lab_of_notMem hy, update_self, update_of_ne hxy.ne,
        Prod.mk.injEq, true_and] at hzd
      have h₄ := congrArg Fin.val hzd
      rw [val_sub_of_le (by omega)] at h₄
      exact ⟨hz₁.1, hz₁.2.1, hz₂.1, hz₂.2.1, by dsimp only; omega⟩
    refine card_le_card_of_injOn (fun z ↦ ((z.1 : ℕ) - F.X P ω).toNat) ?_ ?_
    · intro z hz
      have := key z (by convert mem_coe.1 hz)
      simp only [C, coe_filter, mem_range, Set.mem_ofPred_eq]
      omega
    · intro z hz t ht h
      have h₄ := key z (by convert mem_coe.1 hz)
      have h₅ := key t (by convert mem_coe.1 ht)
      simp only at h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have h₂ : (F.N : ℝ) * ∑ ω, F.π P ω * #(C ω) ≤ F.U ^ 2 * F.gD P z' := by
    calc (F.N : ℝ) * ∑ ω, F.π P ω * #(C ω)
        = ∑ u ∈ range F.U, F.N * ∑ ω with (d : ℕ) + (u : ℤ) - F.U < F.Y P ω - F.X P ω ∧
            F.Y P ω - F.X P ω ≤ (d : ℕ) + (u : ℤ), F.π P ω := by
          rw [← mul_sum]
          congr 1
          simp only [sum_filter, C, card_filter]
          rw [sum_comm]
          refine sum_congr rfl fun ω _ ↦ ?_
          push_cast
          rw [mul_sum]
          exact sum_congr rfl fun u _ ↦ by split_ifs <;> simp
      _ ≤ ∑ u ∈ range F.U, F.U * F.gD P z' := by
          refine sum_le_sum fun u hu ↦ F.D_window P _ z' ?_
          rw [mem_range] at hu
          rw [abs_le] at hd ⊢
          omega
      _ = F.U ^ 2 * F.gD P z' := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h₂
  rw [← le_div_iff₀' (by have := F.s₀_cast_pos; positivity)]
  refine h₁.trans (le_of_eq ?_)
  rw [sum_div]
  exact sum_congr rfl fun ω _ ↦ by ring

theorem pr_false (P : Pc) : F.pr P (fun _ _ ↦ False) = 0 := by simp [pr]

/-- The probability that an edge has the length `d`. -/
theorem pr_length_le {P : Pc} {e : V × V} (hr : .inr e ∈ F.roles P) (d : Fin (F.N + 1)) {z' : ℤ}
    (hd : |((d : ℕ) : ℤ) - z'| ≤ 4 * F.U) :
    F.N * (F.s₀ ^ 2 * F.pr P (fun _ p ↦ F.val p (.inr e) = (false, d))) ≤
      F.U ^ 2 * F.gE e z' := by
  obtain ⟨x, y⟩ := e
  obtain ⟨hxA, hxy, -, -, hH⟩ := mem_roles_inr.1 hr
  have hyA := (F.bip _ _ hxy).1 hxA
  have hN := F.N_ge
  have zero : F.pr P (fun _ p ↦ F.val p (.inr (x, y)) = (false, d)) ≤ F.pr P (fun _ _ ↦ False) →
      F.N * (F.s₀ ^ 2 * F.pr P (fun _ p ↦ F.val p (.inr (x, y)) = (false, d))) ≤
        F.U ^ 2 * F.gE (x, y) z' := fun h ↦ by
    rw [pr_false] at h
    rw [le_antisymm h (pr_nonneg P _), mul_zero, mul_zero]
    exact mul_nonneg (by positivity) (gE_nonneg _ _)
  by_cases hx : x ∈ F.H
  · have hy : y ∉ F.H := by tauto
    have hyP := mem_supp_of_mem_roles hr (v := y) (by simp [supp, hy])
    have hh := hub_val_of_mem hx hxA
    have hh' := F.hat_lt x hx
    by_cases hle : (d : ℕ) + F.hat x ≤ F.N
    · have hz : ((d + F.hub x : Fin (F.N + 1)) : ℕ) = d + F.hat x := by
        rw [Fin.val_add, hh]; exact Nat.mod_eq_of_lt (by omega)
      have h := pr_label_le hy (d + F.hub x) (z' := z') (by rw [hz]; rw [abs_le] at hd ⊢; omega)
      rw [hyP.2] at h
      simp only [gE, hx, ite_true]
      simp only [gV, hyA, ite_false] at h
      refine le_trans ?_ h
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pr_mono fun ω p _ _ h ↦ ?_)
        (by positivity)) (by positivity)
      simp only [val, lab_of_mem hx, lab_of_notMem hy, Prod.mk.injEq, true_and] at h
      rw [← h, sub_add_cancel]
    · refine zero (pr_mono fun ω p hω hp h ↦ ?_)
      have h₁ := (mem_win hyP).1 (hp y)
      have h₂ := F.X_ge P ω hω
      have h₃ := F.XY P ω hω
      simp only [hyA, ite_false] at h₁
      simp only [val, lab_of_mem hx, lab_of_notMem hy, Prod.mk.injEq, true_and] at h
      have h₄ := congrArg Fin.val h
      rw [val_sub_of_le (by omega)] at h₄
      have := (p y).isLt
      omega
  by_cases hy : y ∈ F.H
  · have hxP := mem_supp_of_mem_roles hr (v := x) (by simp [supp, hx])
    have hh := hub_val_of_notMem (F := F) hyA
    have hh' := F.hat_lt y hy
    by_cases hle : (d : ℕ) + F.hat y ≤ F.N
    · have hz : ((F.hub y - d : Fin (F.N + 1)) : ℕ) = F.N - F.hat y - d := by
        rw [val_sub_of_le (by omega), hh]
      have h := pr_label_le hx (F.hub y - d) (z' := F.N - z')
        (by rw [hz]; rw [abs_le] at hd ⊢; omega)
      rw [hxP.2] at h
      simp only [gE, hx, hy, ite_true, ite_false]
      simp only [gV, hxA, ite_true] at h
      refine le_trans ?_ h
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pr_mono fun ω p _ _ h ↦ ?_)
        (by positivity)) (by positivity)
      simp only [val, lab_of_mem hy, lab_of_notMem hx, Prod.mk.injEq, true_and] at h
      rw [← h, sub_sub_cancel]
    · refine zero (pr_mono fun ω p hω hp h ↦ ?_)
      have h₁ := (mem_win hxP).1 (hp x)
      have h₂ := F.XY P ω hω
      have h₃ := F.Y_le P ω hω
      simp only [hxA, ite_true] at h₁
      simp only [val, lab_of_mem hy, lab_of_notMem hx, Prod.mk.injEq, true_and] at h
      have h₄ := congrArg Fin.val h
      rw [val_sub_of_le (by omega)] at h₄
      omega
  · have hxP := mem_supp_of_mem_roles hr (v := x) (by simp [supp, hx])
    simp only [gE, hx, hy, ite_false, hxP.2]
    exact inner_aux hr hx hy d hd

end LittleGrasshopper.Gracious.Frame
