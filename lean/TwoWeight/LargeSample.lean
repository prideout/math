/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# Sampling vertices with few collisions

`exists_sample`: suppose that nonnegative weights `b u v` on ordered pairs of a set `s` have
column sums `∑_{u ≠ v} b u v ≤ γ`. Averaging over all subsets of `2 M` elements gives `M`
elements `V` such that `∑_{u ∈ V, u ≠ v} b u v ≤ 1 / 2` for every `v ∈ V`, provided that
`4 (2 M - 1) γ ≤ #s - 1` and `2 M ≤ #s`.
-/

open Finset

namespace LittleGrasshopper.TwoWeight.Large

variable {α : Type*} [DecidableEq α]

/-- The number of `N`-element subsets of `s` that contain two given elements. -/
theorem card_powersetCard_two {s : Finset α} {u v : α} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≠ v)
    {N : ℕ} (hN : 2 ≤ N) :
    #((powersetCard N s).filter fun S ↦ u ∈ S ∧ v ∈ S) = (#s - 2).choose (N - 2) := by
  have hcard : #((s.erase u).erase v) = #s - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩), card_erase_of_mem hu]
    omega
  rw [← hcard, ← card_powersetCard]
  refine (card_nbij' (fun S ↦ insert u (insert v S)) (fun S ↦ (S.erase u).erase v) ?_ ?_ ?_ ?_).symm
  · intro S hS
    obtain ⟨hS, hSN⟩ := mem_powersetCard.mp (mem_coe.mp hS)
    have hvS : v ∉ S := fun h ↦ (mem_erase.mp (hS h)).1 rfl
    have huS : u ∉ insert v S := by
      simp only [mem_insert, not_or]
      exact ⟨huv, fun h ↦ (mem_erase.mp (mem_of_mem_erase (hS h))).1 rfl⟩
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, by simp, by simp⟩)
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hu
      rcases mem_insert.mp hx with rfl | hx
      · exact hv
      · exact mem_of_mem_erase (mem_of_mem_erase (hS hx))
    · rw [card_insert_of_notMem huS, card_insert_of_notMem hvS, hSN]; omega
  · intro S hS
    obtain ⟨hS, huS, hvS⟩ := mem_filter.mp (mem_coe.mp hS)
    obtain ⟨hS, hSN⟩ := mem_powersetCard.mp hS
    refine mem_coe.mpr (mem_powersetCard.mpr ⟨?_, ?_⟩)
    · intro x hx
      obtain ⟨hxv, hx⟩ := mem_erase.mp hx
      obtain ⟨hxu, hx⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hS hx⟩⟩
    · rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm, hvS⟩), card_erase_of_mem huS, hSN]
      omega
  · intro S hS
    obtain ⟨hS, _⟩ := mem_powersetCard.mp (mem_coe.mp hS)
    have hvS : v ∉ S := fun h ↦ (mem_erase.mp (hS h)).1 rfl
    have huS : u ∉ insert v S := by
      simp only [mem_insert, not_or]
      exact ⟨huv, fun h ↦ (mem_erase.mp (mem_of_mem_erase (hS h))).1 rfl⟩
    change ((insert u (insert v S)).erase u).erase v = S
    rw [erase_insert huS, erase_insert hvS]
  · intro S hS
    obtain ⟨_, huS, hvS⟩ := mem_filter.mp (mem_coe.mp hS)
    change insert u (insert v ((S.erase u).erase v)) = S
    rw [insert_erase (mem_erase.mpr ⟨huv.symm, hvS⟩), insert_erase huS]

/-- Averaging the total weight within `N`-element subsets. -/
theorem sum_powersetCard_weight (s : Finset α) (b : α → α → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ S ∈ powersetCard N s, ∑ v ∈ S, ∑ u ∈ S.erase v, b u v =
      ((#s - 2).choose (N - 2) : ℝ) * ∑ v ∈ s, ∑ u ∈ s.erase v, b u v := by
  have h1 : ∀ S ∈ powersetCard N s, ∑ v ∈ S, ∑ u ∈ S.erase v, b u v =
      ∑ v ∈ s, ∑ u ∈ s.erase v, if u ∈ S ∧ v ∈ S then b u v else 0 := by
    intro S hS
    have hSs := (mem_powersetCard.mp hS).1
    rw [← sum_subset hSs (f := fun v ↦ ∑ u ∈ s.erase v, if u ∈ S ∧ v ∈ S then b u v else 0)]
    · refine sum_congr rfl fun v hv ↦ ?_
      rw [← sum_subset (erase_subset_erase v hSs)
        (f := fun u ↦ if u ∈ S ∧ v ∈ S then b u v else 0)]
      · refine sum_congr rfl fun u hu ↦ ?_
        rw [ite_eq_left ⟨mem_of_mem_erase hu, hv⟩]
      · intro u hu hu'
        rw [ite_eq_right fun h ↦ hu' (mem_erase.mpr ⟨(mem_erase.mp hu).1, h.1⟩)]
    · intro v _ hv
      exact sum_eq_zero fun u _ ↦ ite_eq_right fun h ↦ hv h.2
  rw [sum_congr rfl h1, sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun v hv ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u hu ↦ ?_
  obtain ⟨huv, hu⟩ := mem_erase.mp hu
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_powersetCard_two hu hv huv hN]

/-- **Sampling.** Nonnegative weights with small column sums admit `M` elements whose mutual
weights are at most `1 / 2`. -/
theorem exists_sample {s : Finset α} {b : α → α → ℝ} {M : ℕ} {γ : ℝ} (hM : 1 ≤ M)
    (hMs : 2 * M ≤ #s) (hb : ∀ u v, 0 ≤ b u v) (hcol : ∀ v ∈ s, ∑ u ∈ s.erase v, b u v ≤ γ)
    (hγ : 4 * (2 * M - 1) * γ ≤ #s - 1) :
    ∃ V ⊆ s, #V = M ∧ ∀ v ∈ V, ∑ u ∈ V.erase v, b u v ≤ 1 / 2 := by
  set r := #s
  set Φ : Finset α → ℝ := fun S ↦ ∑ v ∈ S, ∑ u ∈ S.erase v, b u v
  have hr2 : 2 ≤ r := by omega
  have hr1 : (1 : ℝ) ≤ r - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    linarith
  -- Some `2 M`-element subset has total weight at most the average.
  obtain ⟨S, hS, hSΦ⟩ : ∃ S ∈ powersetCard (2 * M) s, Φ S * (r - 1) ≤ 2 * M * (2 * M - 1) * γ := by
    have hne : (powersetCard (2 * M) s).Nonempty := powersetCard_nonempty.mpr hMs
    have hsum := sum_powersetCard_weight s b (N := 2 * M) (by omega)
    have htot : ∑ v ∈ s, ∑ u ∈ s.erase v, b u v ≤ r * γ := by
      calc ∑ v ∈ s, ∑ u ∈ s.erase v, b u v ≤ ∑ _v ∈ s, γ := sum_le_sum hcol
        _ = r * γ := by rw [sum_const, nsmul_eq_mul]
    have hchoose : ((r - 2).choose (2 * M - 2) : ℝ) * (r * (r - 1)) =
        (r.choose (2 * M) : ℝ) * (2 * M * (2 * M - 1)) := by
      obtain ⟨r', hr'⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
      obtain ⟨m', hm'⟩ : ∃ m', 2 * M = m' + 2 := ⟨2 * M - 2, by omega⟩
      have h1 := Nat.add_one_mul_choose_eq (r' + 1) (m' + 1)
      have h2 := Nat.add_one_mul_choose_eq r' m'
      rw [hr', hm']
      have h1' : ((r' + 2 : ℕ) : ℝ) * ((r' + 1).choose (m' + 1) : ℝ) =
          ((r' + 2).choose (m' + 2) : ℝ) * ((m' + 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h2' : ((r' + 1 : ℕ) : ℝ) * (r'.choose m' : ℝ) =
          ((r' + 1).choose (m' + 1) : ℝ) * ((m' + 1 : ℕ) : ℝ) := by exact_mod_cast h2
      have e1 : r' + 2 - 2 = r' := by omega
      have e2 : m' + 2 - 2 = m' := by omega
      rw [e1, e2]
      push_cast at h1' h2' ⊢
      have hm : (2 * (M : ℝ)) = m' + 2 := by exact_mod_cast hm'
      rw [hm]
      linear_combination (r' + 2 : ℝ) * h2' + (m' + 1 : ℝ) * h1'
    have hP : (0 : ℝ) < r.choose (2 * M) := by exact_mod_cast Nat.choose_pos hMs
    obtain ⟨S, hS, h⟩ := exists_le_of_sum_le (g := fun _ ↦ 2 * M * (2 * M - 1) * γ / (r - 1)) hne
      (by
        rw [hsum, sum_const, nsmul_eq_mul, card_powersetCard]
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        have hC : (0 : ℝ) ≤ ((r - 2).choose (2 * M - 2) : ℝ) := Nat.cast_nonneg _
        calc ((r - 2).choose (2 * M - 2) : ℝ) * (∑ v ∈ s, ∑ u ∈ s.erase v, b u v) * (r - 1)
            ≤ ((r - 2).choose (2 * M - 2) : ℝ) * (r * γ) * (r - 1) := by gcongr
          _ = ((r - 2).choose (2 * M - 2) : ℝ) * (r * (r - 1)) * γ := by ring
          _ = _ := by rw [hchoose]; ring)
    refine ⟨S, hS, ?_⟩
    rwa [le_div_iff₀ (by linarith)] at h
  obtain ⟨hSs, hSM⟩ := mem_powersetCard.mp hS
  -- At most `M` elements of `S` collide too often.
  set Bad := S.filter fun v ↦ 1 / 2 < ∑ u ∈ S.erase v, b u v
  have hBad : (#Bad : ℝ) ≤ M := by
    have h1 : (#Bad : ℝ) * (1 / 2) ≤ Φ S := by
      calc (#Bad : ℝ) * (1 / 2) = ∑ _v ∈ Bad, (1 / 2 : ℝ) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Bad, ∑ u ∈ S.erase v, b u v :=
            sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le
        _ ≤ Φ S := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun v _ _ ↦ sum_nonneg fun u _ ↦ hb u v
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h2 : Φ S * (r - 1) ≤ M / 2 * (r - 1) := by
      calc Φ S * (r - 1) ≤ 2 * M * (2 * M - 1) * γ := hSΦ
        _ = M / 2 * (4 * (2 * M - 1) * γ) := by ring
        _ ≤ M / 2 * (r - 1) := mul_le_mul_of_nonneg_left hγ (by linarith)
    have h3 := le_of_mul_le_mul_right h2 (by linarith)
    linarith
  have hcard : M ≤ #(S \ Bad) := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun v ↦
      1 / 2 < ∑ u ∈ S.erase v, b u v) S)
    have h2 : #Bad ≤ M := by exact_mod_cast hBad
    change #(S \ Bad) + #Bad = #S at h1
    omega
  obtain ⟨V, hV, hVM⟩ := exists_subset_card_eq hcard
  refine ⟨V, fun v hv ↦ hSs (mem_sdiff.mp (hV hv)).1, hVM, fun v hv ↦ ?_⟩
  obtain ⟨hvS, hvB⟩ := mem_sdiff.mp (hV hv)
  have h1 : ∑ u ∈ S.erase v, b u v ≤ 1 / 2 := by
    by_contra h
    exact hvB (mem_filter.mpr ⟨hvS, not_le.mp h⟩)
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun u _ _ ↦ hb u v) h1
  exact erase_subset_erase v fun u hu ↦ (mem_sdiff.mp (hV hu)).1

end LittleGrasshopper.TwoWeight.Large
