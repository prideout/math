/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.LargeProb

/-!
# Anticoncentration of sums of fair labels

* `choose_sq_mul_le` and `two_mul_choose_le`: a binomial coefficient `n.choose j` is at most
  `2 ^ n / √n` and at most `2 ^ n / 2`, for `n ≥ 1`.
* `card_equal_sums_le`: in a product set of labelings where every block keeps at least `k` fair
  labels, the sums over the blocks are all equal with probability at most `β ^ (m - 1)`, where `m`
  is the number of blocks and `β` bounds the point probabilities of a sum of `n ≥ k` fair labels.
-/

open Finset

namespace LittleGrasshopper.TwoWeight.Large

/-- `centralBinom m ≤ 4 ^ m / √(3 m + 1)`. -/
theorem centralBinom_sq_mul_le (m : ℕ) : m.centralBinom ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    set b := m.centralBinom
    set c := (m + 1).centralBinom
    have h1 : (m + 1) ^ 2 * (c ^ 2 * (3 * (m + 1) + 1)) =
        4 * (2 * m + 1) ^ 2 * (3 * m + 4) * b ^ 2 := by
      have : (m + 1) ^ 2 * c ^ 2 = (2 * (2 * m + 1) * b) ^ 2 := by rw [← h]; ring
      calc (m + 1) ^ 2 * (c ^ 2 * (3 * (m + 1) + 1)) = ((m + 1) ^ 2 * c ^ 2) * (3 * m + 4) := by
            ring
        _ = _ := by rw [this]; ring
    have h2 : (2 * m + 1) ^ 2 * (3 * m + 4) ≤ (2 * m + 2) ^ 2 * (3 * m + 1) := by nlinarith
    have h3 : (m + 1) ^ 2 * (c ^ 2 * (3 * (m + 1) + 1)) ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
      rw [h1]
      calc 4 * (2 * m + 1) ^ 2 * (3 * m + 4) * b ^ 2
          = 4 * ((2 * m + 1) ^ 2 * (3 * m + 4)) * b ^ 2 := by ring
        _ ≤ 4 * ((2 * m + 2) ^ 2 * (3 * m + 1)) * b ^ 2 := by gcongr
        _ = 16 * (m + 1) ^ 2 * (b ^ 2 * (3 * m + 1)) := by ring
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := by gcongr
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- `n.choose j ≤ 2 ^ n / √n`. -/
theorem choose_sq_mul_le (n j : ℕ) : n.choose j ^ 2 * n ≤ 4 ^ n := by
  have hmid := Nat.choose_le_middle j n
  refine (Nat.mul_le_mul_right n (Nat.pow_le_pow_left hmid 2)).trans ?_
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := centralBinom_sq_mul_le m
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have : 2 * m / 2 = m := by omega
    rw [this, pow_mul]
    refine le_trans ?_ h
    gcongr
    omega
  · have h := centralBinom_sq_mul_le m
    have hhalf : (2 * m + 1) / 2 = m := by omega
    rw [hhalf]
    have hc : (2 * m + 1).choose m * (m + 1) = (2 * m + 1) * m.centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.choose_symm_half,
        Nat.add_one_mul_choose_eq (2 * m) m]
    set c := (2 * m + 1).choose m
    set b := m.centralBinom
    have h1 : (m + 1) ^ 2 * (3 * m + 1) * (c ^ 2 * (2 * m + 1)) =
        (2 * m + 1) ^ 3 * (b ^ 2 * (3 * m + 1)) := by
      have : (c * (m + 1)) ^ 2 = ((2 * m + 1) * b) ^ 2 := by rw [hc]
      calc (m + 1) ^ 2 * (3 * m + 1) * (c ^ 2 * (2 * m + 1))
          = (c * (m + 1)) ^ 2 * ((3 * m + 1) * (2 * m + 1)) := by ring
        _ = _ := by rw [this]; ring
    have h2 : (2 * m + 1) ^ 3 ≤ 4 * (m + 1) ^ 2 * (3 * m + 1) := by nlinarith
    have h3 : (m + 1) ^ 2 * (3 * m + 1) * (c ^ 2 * (2 * m + 1)) ≤
        (m + 1) ^ 2 * (3 * m + 1) * 4 ^ (2 * m + 1) := by
      rw [h1]
      calc (2 * m + 1) ^ 3 * (b ^ 2 * (3 * m + 1)) ≤ 4 * (m + 1) ^ 2 * (3 * m + 1) * 16 ^ m := by
            gcongr
        _ = (m + 1) ^ 2 * (3 * m + 1) * 4 ^ (2 * m + 1) := by
            rw [pow_succ 4 (2 * m), pow_mul]; norm_num; ring
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- `n.choose j ≤ 2 ^ n / 2` for `n ≥ 1`. -/
theorem two_mul_choose_le {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 2 * n.choose j ≤ 2 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  cases j with
  | zero =>
    rw [Nat.choose_zero_right, pow_succ]
    have := Nat.one_le_two_pow (n := m)
    omega
  | succ j =>
    rw [Nat.choose_succ_succ, pow_succ, mul_comm]
    refine Nat.mul_le_mul_right 2 ?_
    rw [← Nat.sum_range_choose m]
    by_cases hj : j + 1 ≤ m
    · calc m.choose j + m.choose (j + 1) = ∑ i ∈ {j, j + 1}, m.choose i := by
            rw [sum_pair (by omega)]
        _ ≤ ∑ i ∈ range (m + 1), m.choose i := by
            refine sum_le_sum_of_subset fun i hi ↦ ?_
            simp only [mem_insert, mem_singleton] at hi
            exact mem_range.mpr (by omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega : m < j + 1), add_zero]
      by_cases hj' : j ≤ m
      · exact single_le_sum (f := fun i ↦ m.choose i) (fun _ _ ↦ Nat.zero_le _)
          (mem_range.mpr (by omega))
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        exact Nat.zero_le _

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- In a product set of labelings, on a fiber over the coordinates outside `B`, the labelings are
in bijection with the subsets of the fair coordinates of `B`. -/
theorem card_fiber_piFinset {A : ι → Finset Bool} {B : Finset ι} {ω : ι → Bool}
    (hω : ω ∈ Fintype.piFinset A) :
    #(Fintype.piFinset A ∩ fiber B ω) = 2 ^ #(B.filter fun i ↦ A i = univ) ∧
      ∀ j, #((Fintype.piFinset A ∩ fiber B ω).filter fun ω' ↦
        #((B.filter fun i ↦ A i = univ).filter fun i ↦ ω' i = true) = j) =
          (#(B.filter fun i ↦ A i = univ)).choose j := by
  set Fr := B.filter fun i ↦ A i = univ
  rw [Fintype.mem_piFinset] at hω
  set ψ : Finset ι → ι → Bool := fun S i ↦ if i ∈ Fr then decide (i ∈ S) else ω i
  have hout : ∀ ω' ∈ Fintype.piFinset A ∩ fiber B ω, ∀ i ∉ Fr, ω' i = ω i := by
    intro ω' hω' i hi
    obtain ⟨hω'A, hω'B⟩ := mem_inter.mp hω'
    rw [Fintype.mem_piFinset] at hω'A
    rw [mem_fiber] at hω'B
    by_cases hiB : i ∈ B
    · by_contra hne
      refine hi (mem_filter.mpr ⟨hiB, eq_univ_iff_forall.mpr fun c ↦ ?_⟩)
      by_cases hc : c = ω i
      · exact hc ▸ hω i
      · have : c = ω' i := by cases c <;> cases h : ω i <;> cases h' : ω' i <;> simp_all
        exact this ▸ hω'A i
    · exact hω'B i hiB
  have hψ : ∀ S ⊆ Fr, ψ S ∈ Fintype.piFinset A ∩ fiber B ω := by
    intro S hS
    refine mem_inter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, mem_fiber.mpr fun i hi ↦ ?_⟩
    · by_cases hi : i ∈ Fr
      · rw [(mem_filter.mp hi).2]; exact mem_univ _
      · simp only [ψ, hi, ite_false]; exact hω i
    · have : i ∉ Fr := fun h ↦ hi (mem_filter.mp h).1
      simp only [ψ, this, ite_false]
  have hφψ : ∀ S ⊆ Fr, Fr.filter (fun i ↦ ψ S i = true) = S := by
    intro S hS
    ext i
    simp only [mem_filter, ψ]
    constructor
    · rintro ⟨hi, h⟩; simpa [hi] using h
    · intro hi; exact ⟨hS hi, by simp [hS hi, hi]⟩
  have hψφ : ∀ ω' ∈ Fintype.piFinset A ∩ fiber B ω,
      ψ (Fr.filter fun i ↦ ω' i = true) = ω' := by
    intro ω' hω'
    ext i
    by_cases hi : i ∈ Fr
    · simp [ψ, hi]
    · simp only [ψ, hi, ite_false]; exact (hout ω' hω' i hi).symm
  constructor
  · rw [← card_powerset]
    exact card_nbij' (fun ω' ↦ Fr.filter fun i ↦ ω' i = true) ψ
      (fun ω' _ ↦ mem_coe.mpr (mem_powerset.mpr (filter_subset _ _)))
      (fun S hS ↦ mem_coe.mpr (hψ S (mem_powerset.mp (mem_coe.mp hS))))
      (fun ω' hω' ↦ hψφ ω' (mem_coe.mp hω'))
      (fun S hS ↦ hφψ S (mem_powerset.mp (mem_coe.mp hS)))
  · intro j
    rw [← card_powersetCard]
    refine card_nbij' (fun ω' ↦ Fr.filter fun i ↦ ω' i = true) ψ ?_ ?_ ?_ ?_
    · intro ω' hω'
      obtain ⟨hω', hj⟩ := mem_filter.mp (mem_coe.mp hω')
      exact mem_coe.mpr (mem_powersetCard.mpr ⟨filter_subset _ _, hj⟩)
    · intro S hS
      obtain ⟨hS, hj⟩ := mem_powersetCard.mp (mem_coe.mp hS)
      refine mem_coe.mpr (mem_filter.mpr ⟨hψ S hS, ?_⟩)
      rw [hφψ S hS, hj]
    · intro ω' hω'
      exact hψφ ω' (mem_filter.mp (mem_coe.mp hω')).1
    · intro S hS
      exact hφψ S (mem_powersetCard.mp (mem_coe.mp hS)).1

/-- **Anticoncentration.** In a product set of labelings, consider the sums `s v` over disjoint
blocks `B v`, `v ∈ V`, plus terms that do not depend on the blocks. If every block keeps at least
`k ≥ 1` fair labels, all sums agree with probability at most `β ^ (#V - 1)`, where `β` bounds the
point probabilities of a sum of `n ≥ k` fair labels. -/
theorem card_equal_sums_le {γ : Type*} {A : ι → Finset Bool} {V : Finset γ}
    {B : γ → Finset ι} {s g : γ → (ι → Bool) → ℝ} {v₀ : γ} {k : ℕ} {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : ∀ n ≥ k, ∀ j, (n.choose j : ℝ) ≤ β * 2 ^ n)
    (hv₀ : v₀ ∈ V)
    (hs : ∀ v ∈ V, ∀ ω, s v ω = g v ω + #((B v).filter fun i ↦ ω i = true))
    (hg : ∀ v ∈ V, ∀ ω ω' : ι → Bool, (∀ i ∉ B v, ω i = ω' i) → g v ω = g v ω')
    (hs' : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ ω ω' : ι → Bool, (∀ i ∉ B v, ω i = ω' i) →
      s u ω = s u ω')
    (hk : ∀ v ∈ V, v ≠ v₀ → k ≤ #((B v).filter fun i ↦ A i = univ)) :
    (#((Fintype.piFinset A).filter fun ω ↦ ∀ v ∈ V, s v ω = s v₀ ω) : ℝ) ≤
      β ^ (#V - 1) * #(Fintype.piFinset A) := by
  classical
  suffices H : ∀ U ⊆ V.erase v₀, (#((Fintype.piFinset A).filter fun ω ↦
      ∀ v ∈ U, s v ω = s v₀ ω) : ℝ) ≤ β ^ #U * #(Fintype.piFinset A) by
    have h := H (V.erase v₀) subset_rfl
    rw [card_erase_of_mem hv₀] at h
    refine le_trans (Nat.cast_le.mpr (card_le_card fun ω hω ↦ ?_)) h
    obtain ⟨hω, h'⟩ := mem_filter.mp hω
    exact mem_filter.mpr ⟨hω, fun v hv ↦ h' v (mem_of_mem_erase hv)⟩
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp
  | insert u U huU ih =>
    intro hU
    have huV := mem_erase.mp (hU (mem_insert_self u U))
    have hUV : U ⊆ V.erase v₀ := (subset_insert u U).trans hU
    have h1 := ih hUV
    have hset : (Fintype.piFinset A).filter (fun ω ↦ ∀ v ∈ insert u U, s v ω = s v₀ ω) =
        ((Fintype.piFinset A).filter fun ω ↦ ∀ v ∈ U, s v ω = s v₀ ω).filter
          (fun ω ↦ s u ω = s v₀ ω) := by
      ext ω
      simp only [mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    rw [hset, card_insert_of_notMem huU, pow_succ']
    have hfib := card_filter_le_of_fiber (Y := Fintype.piFinset A) (P := B u)
      (fun ω ↦ s u ω = s v₀ ω) (fun ω ↦ ∀ v ∈ U, s v ω = s v₀ ω) (c := β) ?_ ?_
    · calc _ ≤ β * #((Fintype.piFinset A).filter fun ω ↦ ∀ v ∈ U, s v ω = s v₀ ω) := hfib
        _ ≤ β * (β ^ #U * #(Fintype.piFinset A)) := mul_le_mul_of_nonneg_left h1 hβ0
        _ = _ := by ring
    · intro ω ω' h
      refine forall₂_congr fun v hv ↦ ?_
      have hvV := mem_erase.mp (hUV hv)
      have hvu : v ≠ u := fun h ↦ huU (h ▸ hv)
      rw [hs' v hvV.2 u huV.2 hvu ω ω' h, hs' v₀ hv₀ u huV.2 huV.1.symm ω ω' h]
    · intro ω hω _
      obtain ⟨hc1, hc2⟩ := card_fiber_piFinset (B := B u) hω
      rw [hc1]
      set Fr := (B u).filter fun i ↦ A i = univ
      have hFrk : k ≤ #Fr := hk u huV.2 huV.1
      -- On the fiber, the condition fixes the number of fair labels that are `true`.
      set y : ℝ := s v₀ ω - g u ω - #(((B u).filter fun i ↦ ¬ A i = univ).filter
        fun i ↦ ω i = true)
      have hiff : ∀ ω' ∈ Fintype.piFinset A ∩ fiber (B u) ω,
          (s u ω' = s v₀ ω' ↔ (#(Fr.filter fun i ↦ ω' i = true) : ℝ) = y) := by
        intro ω' hω'
        obtain ⟨hω'A, hω'B⟩ := mem_inter.mp hω'
        rw [mem_fiber] at hω'B
        have hagr : ∀ i ∉ B u, ω' i = ω i := hω'B
        rw [hs u huV.2, hg u huV.2 ω' ω hagr, hs' v₀ hv₀ u huV.2 huV.1.symm ω' ω hagr]
        have hsplit : (B u).filter (fun i ↦ ω' i = true) = (Fr.filter fun i ↦ ω' i = true) ∪
            (((B u).filter fun i ↦ ¬ A i = univ).filter fun i ↦ ω' i = true) := by
          rw [← filter_union, filter_union_filter_not_eq]
        have hdis : Disjoint (Fr.filter fun i ↦ ω' i = true)
            (((B u).filter fun i ↦ ¬ A i = univ).filter fun i ↦ ω' i = true) :=
          disjoint_filter_filter (disjoint_filter_filter_not _ _ _)
        have hforced : ((B u).filter fun i ↦ ¬ A i = univ).filter (fun i ↦ ω' i = true) =
            ((B u).filter fun i ↦ ¬ A i = univ).filter (fun i ↦ ω i = true) := by
          refine filter_congr fun i hi ↦ ?_
          obtain ⟨hiB, hiA⟩ := mem_filter.mp hi
          have hiFr : i ∉ Fr := fun h ↦ hiA (mem_filter.mp h).2
          have h' := (card_fiber_piFinset (B := B u) hω).1
          -- `ω' i = ω i` for a forced coordinate `i`.
          have : ω' i = ω i := by
            by_contra hne
            refine hiA (eq_univ_iff_forall.mpr fun c ↦ ?_)
            rw [Fintype.mem_piFinset] at hω hω'A
            by_cases hc : c = ω i
            · exact hc ▸ hω i
            · have : c = ω' i := by cases c <;> cases h : ω i <;> cases h' : ω' i <;> simp_all
              exact this ▸ hω'A i
          rw [this]
        rw [hsplit, card_union_of_disjoint hdis, hforced]
        push_cast
        simp only [y]
        constructor
        · intro h; linarith
        · intro h; linarith
      have hcongr : (Fintype.piFinset A ∩ fiber (B u) ω).filter (fun ω' ↦ s u ω' = s v₀ ω') =
          (Fintype.piFinset A ∩ fiber (B u) ω).filter
            (fun ω' ↦ (#(Fr.filter fun i ↦ ω' i = true) : ℝ) = y) :=
        filter_congr fun ω' hω' ↦ hiff ω' hω'
      rw [hcongr]
      by_cases hy : ∃ j : ℕ, (j : ℝ) = y
      · obtain ⟨j, hj⟩ := hy
        have : (Fintype.piFinset A ∩ fiber (B u) ω).filter
            (fun ω' ↦ (#(Fr.filter fun i ↦ ω' i = true) : ℝ) = y) =
            (Fintype.piFinset A ∩ fiber (B u) ω).filter
              (fun ω' ↦ #(Fr.filter fun i ↦ ω' i = true) = j) := by
          refine filter_congr fun ω' _ ↦ ?_
          rw [← hj]
          exact Nat.cast_inj
        rw [this, hc2 j]
        exact_mod_cast hβ _ hFrk j
      · have : (Fintype.piFinset A ∩ fiber (B u) ω).filter
            (fun ω' ↦ (#(Fr.filter fun i ↦ ω' i = true) : ℝ) = y) = ∅ := by
          refine filter_eq_empty_iff.mpr fun ω' _ h ↦ hy ⟨_, h⟩
        rw [this, card_empty, Nat.cast_zero]
        positivity

end LittleGrasshopper.TwoWeight.Large
