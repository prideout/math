/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Frame

/-!
# Probabilities for a single piece

Upper bounds for the probabilities that roles of a piece have given values, or values in a given
block, and that two roles with different supports do so at the same time.
-/

open Finset Function

set_option linter.style.openClassical false -- all sets of vertices are arbitrary
open scoped Classical

namespace LittleGrasshopper.Gracious.Frame

variable {V Pc Ω : Type} [Fintype V] [Fintype Pc] [Fintype Ω] {F : Frame V Pc Ω}

theorem card_win {P : Pc} {ω : Ω} (hω : F.π P ω ≠ 0) {v : V} (hv : v ∉ F.H ∧ F.pc v = P) :
    F.s₀ ≤ #(F.win P ω v) := by
  have h₁ := F.X_ge P ω hω
  have h₂ := F.XY P ω hω
  have h₃ := F.Y_le P ω hω
  have h₄ := F.q_le
  have h₅ := F.ℓ_le
  obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = if v ∈ F.A then F.X P ω else F.Y P ω :=
    ⟨(if v ∈ F.A then F.X P ω else F.Y P ω).toNat, Int.toNat_of_nonneg (by split_ifs <;> omega)⟩
  have h₆ : F.q ≤ x ∧ x + F.U + F.q ≤ F.N := by split_ifs at hx <;> omega
  refine (F.central_card x h₆.1 h₆.2).trans ?_
  refine card_le_card_of_injOn (fun z ↦ Fin.ofNat (F.N + 1) z) ?_ ?_
  · intro z hz
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hz
    have hz' : ((Fin.ofNat (F.N + 1) z : Fin (F.N + 1)) : ℕ) = z := by
      rw [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [mem_coe, win, ite_eq_left hv, mem_filter, hz', ← hx]
    exact ⟨mem_univ _, by omega, by omega, fun _ ↦ hz.2⟩
  · intro z hz z' hz' h
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hz hz'
    have := congrArg Fin.val h
    simp only [Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

theorem win_nonempty {P : Pc} {ω : Ω} (hω : F.π P ω ≠ 0) (v : V) : (F.win P ω v).Nonempty := by
  by_cases hv : v ∉ F.H ∧ F.pc v = P
  · exact card_pos.1 (F.s₀_pos.trans_le (card_win hω hv))
  · rw [win, ite_eq_right hv]; exact singleton_nonempty _

theorem pr_nonneg (P : Pc) (E : Ω → (V → Fin (F.N + 1)) → Prop) : 0 ≤ F.pr P E :=
  sum_nonneg fun ω _ ↦ mul_nonneg (F.π_nonneg P ω) (sum_nonneg fun p _ ↦ mass_nonneg _ p)

/-- Only the outcomes of positive probability matter. -/
theorem pr_mono {P : Pc} {E E' : Ω → (V → Fin (F.N + 1)) → Prop}
    (h : ∀ ω p, F.π P ω ≠ 0 → (∀ v, p v ∈ F.win P ω v) → E ω p → E' ω p) :
    F.pr P E ≤ F.pr P E' := by
  refine sum_le_sum fun ω _ ↦ ?_
  by_cases hω : F.π P ω = 0
  · simp [hω]
  · exact mul_le_mul_of_nonneg_left (sum_mass_mono _ _ _ fun p ↦ h ω p hω) (F.π_nonneg P ω)

/-- An average of bounds for the single positions. -/
theorem pr_le_sum {P : Pc} {E : Ω → (V → Fin (F.N + 1)) → Prop} (M : Ω → ℝ)
    (h : ∀ ω, F.π P ω ≠ 0 → ∑ p with E ω p, mass (F.win P ω) p ≤ M ω) :
    F.pr P E ≤ ∑ ω, F.π P ω * M ω := by
  refine sum_le_sum fun ω _ ↦ ?_
  by_cases hω : F.π P ω = 0
  · simp [hω]
  · exact mul_le_mul_of_nonneg_left (h ω hω) (F.π_nonneg P ω)

/-- A bound that holds for every position holds on average. -/
theorem pr_le_of_forall {P : Pc} {E : Ω → (V → Fin (F.N + 1)) → Prop} {M : ℝ}
    (h : ∀ ω, F.π P ω ≠ 0 → ∑ p with E ω p, mass (F.win P ω) p ≤ M) : F.pr P E ≤ M :=
  (pr_le_sum (fun _ ↦ M) h).trans_eq (by rw [← sum_mul, F.π_sum, one_mul])

theorem pr_le_one (P : Pc) (E : Ω → (V → Fin (F.N + 1)) → Prop) : F.pr P E ≤ 1 :=
  pr_le_of_forall fun _ _ ↦ (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun p _ _ ↦ mass_nonneg _ p).trans (sum_mass_le _)

theorem s₀_cast_pos : (0 : ℝ) < F.s₀ := by exact_mod_cast F.s₀_pos

/-- If an event happens for at most `M` labels of `v`, whatever the other labels are. -/
theorem pr_le_of_card_le {P : Pc} {E : Ω → (V → Fin (F.N + 1)) → Prop} {v : V}
    (hv : v ∉ F.H ∧ F.pc v = P) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ ω p, (#{z | E ω (update p v z)} : ℝ) ≤ M) : F.pr P E ≤ M / F.s₀ := by
  refine pr_le_of_forall fun ω hω ↦ ?_
  rw [le_div_iff₀' s₀_cast_pos]
  refine le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_win hω hv)
    (sum_nonneg fun p _ ↦ mass_nonneg _ p)) (sum_mass_le_of_card_le _ v _ hM₀ fun p ↦ ?_)
  exact le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))) (hM ω p)

/-- If an event happens for at most `M` pairs of labels of `v` and `w`. -/
theorem pr_le_of_card_le₂ {P : Pc} {E : Ω → (V → Fin (F.N + 1)) → Prop} {v w : V}
    (hv : v ∉ F.H ∧ F.pc v = P) (hw : w ∉ F.H ∧ F.pc w = P) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ ω p, (#{z : Fin (F.N + 1) × Fin (F.N + 1) |
      E ω (update (update p v z.1) w z.2)} : ℝ) ≤ M) : F.pr P E ≤ M / F.s₀ ^ 2 := by
  refine pr_le_of_forall fun ω hω ↦ ?_
  rw [le_div_iff₀' (by have := F.s₀_cast_pos; positivity), sq, mul_assoc]
  have h₀ : 0 ≤ ∑ p with E ω p, mass (F.win P ω) p := sum_nonneg fun p _ ↦ mass_nonneg _ p
  have h₁ : (F.s₀ : ℝ) ≤ #(F.win P ω v) := by exact_mod_cast card_win hω hv
  have h₂ : (F.s₀ : ℝ) ≤ #(F.win P ω w) := by exact_mod_cast card_win hω hw
  refine le_trans (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂ h₀) (by positivity)
    (by positivity)) (sum_mass_le_of_card_le₂ _ v w _ hM₀ fun p ↦ ?_)
  exact le_trans (by exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))) (hM ω p)

private theorem card_blk (j : ℕ) {g : Fin (F.N + 1) → Fin (F.N + 1)} (hg : Injective g)
    [DecidablePred fun z ↦ blk F.N F.ℓ (g z) = j] :
    #{z | blk F.N F.ℓ (g z) = j} ≤ 2 * F.ℓ := by
  refine le_trans ?_ (card_blk_le (N := F.N) F.ℓ_pos j)
  exact card_le_card_of_injOn g (fun z hz ↦ by simpa using hz) hg.injOn

variable {P : Pc} {r s : Role V}

/-- A role has a given value with probability at most `1 / s₀`. -/
theorem pr_val_eq_le (hr : r ∈ F.roles P) (g : Bool × Fin (F.N + 1)) :
    F.pr P (fun _ p ↦ F.val p r = g) ≤ 1 / F.s₀ := by
  obtain ⟨v, hv⟩ := supp_nonempty hr
  refine pr_le_of_card_le (mem_supp_of_mem_roles hr hv) zero_le_one fun _ p ↦ ?_
  norm_cast
  refine card_le_one.2 fun z hz z' hz' ↦ val_injective hr hv p ?_
  simp only [mem_filter, mem_univ, true_and] at hz hz'
  simp only [hz, hz']

/-- A role has a value in a given block with probability at most `2 ℓ / s₀`. -/
theorem pr_blk_le (hr : r ∈ F.roles P) (j : ℕ) :
    F.pr P (fun _ p ↦ blk F.N F.ℓ (F.val p r).2 = j) ≤ 2 * F.ℓ / F.s₀ := by
  obtain ⟨v, hv⟩ := supp_nonempty hr
  refine pr_le_of_card_le (mem_supp_of_mem_roles hr hv) (by positivity) fun _ p ↦ ?_
  norm_cast
  convert card_blk j (val_injective hr hv p)

/-- Two roles with different supports have values in the same block with probability at most
`2 ℓ / s₀`. -/
theorem pr_blk_eq_le (hr : r ∈ F.roles P) (hs : s ∈ F.roles P) (h : F.supp r ≠ F.supp s) :
    F.pr P (fun _ p ↦ blk F.N F.ℓ (F.val p r).2 = blk F.N F.ℓ (F.val p s).2) ≤
      2 * F.ℓ / F.s₀ := by
  wlog h' : ∃ v ∈ F.supp r, v ∉ F.supp s generalizing r s
  · refine le_trans (pr_mono fun _ _ _ _ ↦ Eq.symm) (this hs hr h.symm ?_)
    by_contra hcon
    push Not at h' hcon
    exact h (Subset.antisymm h' hcon)
  obtain ⟨v, hv, hv'⟩ := h'
  refine pr_le_of_card_le (mem_supp_of_mem_roles hr hv) (by positivity) fun _ p ↦ ?_
  have : ∀ z, F.val (update p v z) s = F.val p s := fun z ↦
    val_congr fun w hw ↦ update_of_ne (fun e ↦ hv' (by rwa [← e])) _ _
  simp only [this]
  norm_cast
  convert card_blk _ (val_injective hr hv p)

/-- If two roles have different supports, then the first has a given value, and the second a value
in a given block, with probability at most `2 ℓ / s₀ ^ 2`. -/
theorem pr_val_eq_blk_le (hr : r ∈ F.roles P) (hs : s ∈ F.roles P) (h : F.supp r ≠ F.supp s)
    (g : Bool × Fin (F.N + 1)) (j : ℕ) :
    F.pr P (fun _ p ↦ F.val p r = g ∧ blk F.N F.ℓ (F.val p s).2 = j) ≤ 2 * F.ℓ / F.s₀ ^ 2 := by
  by_cases h' : ∃ v ∈ F.supp r, v ∉ F.supp s
  · obtain ⟨v, hv, hv'⟩ := h'
    obtain ⟨w, hw⟩ := supp_nonempty hs
    have hvw : w ≠ v := fun e ↦ hv' (e ▸ hw)
    refine pr_le_of_card_le₂ (mem_supp_of_mem_roles hr hv) (mem_supp_of_mem_roles hs hw)
      (by positivity) fun _ p ↦ ?_
    norm_cast
    refine le_trans (card_le_card_of_injOn (t := {z | blk F.N F.ℓ (F.val (update p w z) s).2 = j})
      Prod.snd ?_ ?_) (card_blk _ (val_injective hs hw p))
    · rintro ⟨z, z'⟩ hz
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
      rw [← hz.2]
      congr 3
      exact val_congr fun u hu ↦ by
        by_cases huw : u = w
        · subst huw; simp
        · rw [update_of_ne huw, update_of_ne huw, update_of_ne fun e ↦ hv' (by rwa [← e])]
    · rintro ⟨z, z'⟩ hz ⟨y, y'⟩ hy (rfl : z' = y')
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz hy
      have := hz.1.trans hy.1.symm
      rw [update_comm hvw.symm, update_comm hvw.symm] at this
      rw [val_injective hr hv _ (congrArg Prod.snd this)]
  · push Not at h'
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ F.supp s, v ∉ F.supp r := by
      by_contra hcon
      push Not at hcon
      exact h (Subset.antisymm h' hcon)
    obtain ⟨w, hw⟩ := supp_nonempty hr
    have hvw : w ≠ v := fun e ↦ hv' (e ▸ hw)
    refine pr_le_of_card_le₂ (mem_supp_of_mem_roles hr hw) (mem_supp_of_mem_roles hs hv)
      (by positivity) fun _ p ↦ ?_
    norm_cast
    have hval : ∀ z z', F.val (update (update p w z) v z') r = F.val (update p w z) r :=
      fun z z' ↦ val_congr fun u hu ↦ update_of_ne (fun e ↦ hv' (by rwa [← e])) _ _
    simp only [hval]
    by_cases hz₀ : ∃ z₀, F.val (update p w z₀) r = g
    · obtain ⟨z₀, hz₀⟩ := hz₀
      refine le_trans (card_le_card_of_injOn
        (t := {z | blk F.N F.ℓ (F.val (update (update p w z₀) v z) s).2 = j}) Prod.snd ?_ ?_)
        (card_blk _ (val_injective hs hv _))
      · rintro ⟨z, z'⟩ hz
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz ⊢
        rw [← val_injective hr hw p (congrArg Prod.snd (hz.1.trans hz₀.symm))]
        exact hz.2
      · rintro ⟨z, z'⟩ hz ⟨y, y'⟩ hy (rfl : z' = y')
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz hy
        rw [val_injective hr hw p (congrArg Prod.snd (hz.1.trans hy.1.symm))]
    · push Not at hz₀
      rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ h ↦ hz₀ _ h.1)]
      exact Nat.zero_le _

end LittleGrasshopper.Gracious.Frame
