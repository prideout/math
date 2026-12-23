/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# Averages over random choices in blocks

For every block `β : Bl` an element `u β : Fin D` is chosen uniformly and independently. All
averages are written as sums over `u : Bl → Fin D`. A factor whose average is `1` can be left out of
such a sum, if the other factors do not depend on its block (`Nibble.sum_mul_prod_eq`). So the
products `Nibble.wt` of such factors have average `1`, and they are uncorrelated unless they share a
block. `Nibble.sum_sq_le` is the resulting bound for a second moment.
-/

open Finset Function

namespace LittleGrasshopper.Gracious

namespace Nibble

variable {ι El Bl : Type*} [DecidableEq Bl] {D : ℕ}

theorem sum_update [Fintype Bl] (H : (Bl → Fin D) → ℝ) (β : Bl) :
    ∑ u, ∑ t, H (update u β t) = D * ∑ u, H u := by
  let σ : (Bl → Fin D) × Fin D → (Bl → Fin D) × Fin D := fun p ↦ (update p.1 β p.2, p.1 β)
  have hσ : Involutive σ := fun p ↦ by simp [σ]
  calc ∑ u, ∑ t, H (update u β t) = ∑ p, H (hσ.toPerm σ p).1 := by
        rw [← Fintype.sum_prod_type']; rfl
    _ = ∑ p : (Bl → Fin D) × Fin D, H p.1 := Equiv.sum_comp (hσ.toPerm σ) fun p ↦ H p.1
    _ = _ := by rw [Fintype.sum_prod_type]; simp [mul_sum]

/-- Factors with average `1` can be left out if the other factors do not depend on their blocks. -/
theorem sum_mul_prod_eq [Fintype Bl] (hD : 0 < D) {b : El → Bl} {s : Finset El}
    (hb : Set.InjOn b s) (φ : El → Fin D → ℝ) (hφ : ∀ g ∈ s, ∑ t, φ g t = D)
    (G : (Bl → Fin D) → ℝ) (hG : ∀ g ∈ s, ∀ u t, G (update u (b g) t) = G u) :
    ∑ u, G u * ∏ g ∈ s, φ g (u (b g)) = ∑ u, G u := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty => simp
  | insert g s hg ih =>
    have h1 : ∀ g' ∈ s, b g ≠ b g' := fun g' hg' h ↦
      hg (hb (mem_insert_self g s) (mem_insert_of_mem hg') h ▸ hg')
    calc ∑ u, G u * ∏ g' ∈ insert g s, φ g' (u (b g'))
        = ∑ u, G u * φ g (u (b g)) * ∏ g' ∈ s, φ g' (u (b g')) :=
          sum_congr rfl fun u _ ↦ by rw [prod_insert hg, mul_assoc]
      _ = ∑ u, G u * φ g (u (b g)) :=
          ih (hb.mono (by simp)) (fun g' hg' ↦ hφ g' (mem_insert_of_mem hg')) _
            fun g' hg' u t ↦ by rw [hG g' (mem_insert_of_mem hg'), update_of_ne (h1 g' hg')]
      _ = ∑ u, G u := by
          have hD' : (D : ℝ) ≠ 0 := by positivity
          refine mul_left_cancel₀ hD' ?_
          rw [← sum_update _ (b g), mul_sum]
          refine sum_congr rfl fun u _ ↦ ?_
          simp only [hG g (mem_insert_self g s), update_self]
          rw [← mul_sum, hφ g (mem_insert_self g s), mul_comm]

/-- The factor that restricts the choice `t` to the set `s`, and whose average is `1`. -/
noncomputable def factor (s : Finset (Fin D)) (t : Fin D) : ℝ := if t ∈ s then (D : ℝ) / #s else 0

/-- The product of the factors of the vertices in `s`. -/
noncomputable def wt (b : El → Bl) (dem : El → Finset (Fin D)) (s : Finset El) (u : Bl → Fin D) :
    ℝ := ∏ g ∈ s, factor (dem g) (u (b g))

theorem sum_factor {s : Finset (Fin D)} (hs : s.Nonempty) : ∑ t, factor s t = D := by
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp only [factor, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

theorem factor_nonneg (s : Finset (Fin D)) (t : Fin D) : 0 ≤ factor s t := by
  unfold factor; split_ifs <;> positivity

theorem factor_le (s : Finset (Fin D)) (t : Fin D) : factor s t ≤ D := by
  unfold factor
  split_ifs with ht
  · exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast card_pos.2 ⟨t, ht⟩)
  · positivity

section

variable {b : El → Bl} {dem dem' : El → Finset (Fin D)} {s s' : Finset El}

omit [DecidableEq Bl] in
theorem wt_nonneg (u : Bl → Fin D) : 0 ≤ wt b dem s u := prod_nonneg fun _ _ ↦ factor_nonneg _ _

omit [DecidableEq Bl] in
theorem wt_le (hD : 0 < D) {k : ℕ} (hs : #s ≤ k) (u : Bl → Fin D) : wt b dem s u ≤ D ^ k := by
  calc wt b dem s u ≤ ∏ g ∈ s, (D : ℝ) :=
        prod_le_prod₀ (fun _ _ ↦ factor_nonneg _ _) fun _ _ ↦ factor_le _ _
    _ = D ^ #s := by simp
    _ ≤ D ^ k := pow_le_pow_right₀ (by exact_mod_cast hD) hs

omit [DecidableEq Bl] in
theorem abs_wt_sub_one_le (hD : 0 < D) {k : ℕ} (hs : #s ≤ k) (u : Bl → Fin D) :
    |wt b dem s u - 1| ≤ D ^ k := by
  have h1 : (1 : ℝ) ≤ D ^ k := one_le_pow₀ (by exact_mod_cast hD)
  exact abs_le.2 ⟨by linarith [wt_nonneg (b := b) (dem := dem) (s := s) u],
    by linarith [wt_le (b := b) (dem := dem) hD hs u]⟩

omit [DecidableEq Bl] in
theorem mem_of_wt_ne_zero {u : Bl → Fin D} (h : wt b dem s u ≠ 0) {g : El} (hg : g ∈ s) :
    u (b g) ∈ dem g := by
  by_contra h0
  exact h (prod_eq_zero hg (by simp [factor, h0]))

theorem wt_update {β : Bl} (h : ∀ g ∈ s, b g ≠ β) (u : Bl → Fin D) (t : Fin D) :
    wt b dem s (update u β t) = wt b dem s u :=
  prod_congr rfl fun g hg ↦ by rw [update_of_ne (h g hg)]

theorem sum_mul_wt_sub_one [Fintype Bl] (hD : 0 < D) (hb : Set.InjOn b s)
    (hdem : ∀ g ∈ s, (dem g).Nonempty) (G : (Bl → Fin D) → ℝ)
    (hG : ∀ g ∈ s, ∀ u t, G (update u (b g) t) = G u) :
    ∑ u, G u * (wt b dem s u - 1) = 0 := by
  simp only [mul_sub, mul_one, sum_sub_distrib, sub_eq_zero]
  exact sum_mul_prod_eq hD hb (fun g ↦ factor (dem g)) (fun g hg ↦ sum_factor (hdem g hg)) G hG

/-- Products without a common block are uncorrelated. -/
theorem sum_wt_mul_wt [Fintype Bl] (hD : 0 < D) (hb : Set.InjOn b s)
    (hdem : ∀ g ∈ s, (dem g).Nonempty) (h : ∀ g ∈ s, ∀ g' ∈ s', b g ≠ b g') :
    ∑ u, (wt b dem s u - 1) * (wt b dem' s' u - 1) = 0 := by
  simp only [mul_comm (wt b dem s _ - 1)]
  refine sum_mul_wt_sub_one hD hb hdem _ fun g hg u t ↦ ?_
  rw [wt_update fun g' hg' ↦ (h g hg g' hg').symm]

/-- The same as `sum_wt_mul_wt`, with additional factors that depend on one other block. -/
theorem sum_factor_mul_wt [Fintype Bl] (hD : 0 < D) (hb : Set.InjOn b s)
    (hdem : ∀ g ∈ s, (dem g).Nonempty) (h : ∀ g ∈ s, ∀ g' ∈ s', b g ≠ b g') {β : Bl}
    (hβ : ∀ g ∈ s, b g ≠ β) (a a' : Finset (Fin D)) :
    ∑ u, (factor a (u β) * (wt b dem s u - 1)) * (factor a' (u β) * (wt b dem' s' u - 1)) = 0 := by
  rw [← sum_mul_wt_sub_one hD hb hdem
    (fun u ↦ factor a (u β) * factor a' (u β) * (wt b dem' s' u - 1)) fun g hg u t ↦ ?_]
  · exact sum_congr rfl fun u _ ↦ by ring
  · rw [wt_update fun g' hg' ↦ (h g hg g' hg').symm, update_of_ne (hβ g hg).symm]

end

/-- If the functions `F i` are bounded by `B` and uncorrelated except for the pairs in `L`, then
only these pairs contribute to the second moment of a weighted sum. -/
theorem sum_sq_le {Ω : Type*} [Fintype Ω] (I : Finset ι) (a : ι → ℝ) (F : ι → Ω → ℝ) {B : ℝ}
    (L : ι → ι → Prop) [∀ i j, Decidable (L i j)] (ha : ∀ i, 0 ≤ a i)
    (hF : ∀ i ∈ I, ∀ u, |F i u| ≤ B)
    (hL : ∀ i ∈ I, ∀ j ∈ I, ¬ L i j → ∑ u, F i u * F j u = 0) :
    ∑ u, (∑ i ∈ I, a i * F i u) ^ 2 ≤
      Fintype.card Ω * (B ^ 2 * ∑ i ∈ I, ∑ j ∈ I with L i j, a i * a j) := by
  calc ∑ u, (∑ i ∈ I, a i * F i u) ^ 2
      = ∑ i ∈ I, ∑ j ∈ I, a i * a j * ∑ u, F i u * F j u := by
        simp only [sq, sum_mul_sum]
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_congr rfl fun u _ ↦ by ring
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, if L i j then a i * a j * (Fintype.card Ω * B ^ 2) else 0 := by
        refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
        split_ifs with h
        · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (ha i) (ha j))
          calc ∑ u, F i u * F j u ≤ ∑ u : Ω, B ^ 2 := by
                refine sum_le_sum fun u _ ↦ (le_abs_self _).trans ?_
                rw [abs_mul, sq]
                exact mul_le_mul (hF i hi u) (hF j hj u) (abs_nonneg _)
                  ((abs_nonneg _).trans (hF i hi u))
            _ = _ := by simp
        · rw [hL i hi j hj h, mul_zero]
    _ = _ := by
        simp only [← sum_filter, mul_sum]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

end Nibble

end LittleGrasshopper.Gracious
