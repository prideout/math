/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.LargeSystem

/-!
# Theorem 2, second part: nearly linear hypergraphs

Every candidate edge `e` is treated as large, with the weight `r ^ (-5) * size e ^ (-2)`,
`M = ⌈20 log₂ r⌉` chosen vertices, and `root8 (size e)` reserved edges at each of them.
-/

open Finset

namespace LittleGrasshopper.TwoWeight.Large

open Hypergraph123

variable {α : Type} [Fintype α] (H : Hypergraph α)

/-- The weight of a candidate. -/
noncomputable def linWeight (r : ℕ) (e : H.edgeSet) : ℝ :=
  1 / ((r : ℝ) ^ 5 * (size H e : ℝ) ^ 2)

open scoped Classical in
theorem sum_linWeight_le {r : ℕ} (hr256 : 256 ≤ r) (hr : ∀ e ∈ H.edgeSet, e.ncard = r)
    (f : H.edgeSet) (s : ℝ) (hs : 0 ≤ s) (p : H.edgeSet → Prop)
    (hp : ∀ g ∈ cands H, p g → (1 : ℝ) / size H g ≤ s) :
    ∑ g ∈ cands H with f ∈ meet H g ∧ p g, linWeight H r g ≤ 4 * s / r ^ 4 := by
  have hr0 : (0 : ℝ) < r := by positivity
  calc ∑ g ∈ cands H with f ∈ meet H g ∧ p g, linWeight H r g
      ≤ ∑ g ∈ cands H with f ∈ meet H g ∧ p g, s / r ^ 5 * (1 / size H g) := by
        refine sum_le_sum fun g hg ↦ ?_
        obtain ⟨hgC, -, hgp⟩ := mem_filter.mp hg
        have h1 : (0 : ℝ) < size H g := by exact_mod_cast one_le_size H hgC
        have h2 := hp g hgC hgp
        calc linWeight H r g = (1 / size H g) / r ^ 5 * (1 / size H g) := by
              unfold linWeight; field_simp
          _ ≤ s / r ^ 5 * (1 / size H g) := by gcongr
    _ ≤ ∑ g ∈ cands H with f ∈ meet H g, s / r ^ 5 * (1 / size H g) := by
        refine sum_le_sum_of_subset_of_nonneg (fun g hg ↦ ?_) fun g _ _ ↦ by positivity
        exact mem_filter.mpr ⟨(mem_filter.mp hg).1, (mem_filter.mp hg).2.1⟩
    _ ≤ s / r ^ 5 * (4 * r) := by
        rw [← mul_sum]
        gcongr
        exact sum_inv_size_le H hr f
    _ = 4 * s / r ^ 4 := by field_simp

open scoped Classical in
/-- The constraints that are not low for `e` have small total weight at every edge. -/
theorem linear_dropped {r M : ℕ} (hr256 : 256 ≤ r) (hr : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hMr : M ≤ r) {e : H.edgeSet} (he : e ∈ cands H) (f : H.edgeSet) :
    (M * root8 (size H e) : ℝ) * ∑ g ∈ cands H with
      f ∈ meet H g ∧ ¬ (4 * r * size H g) ^ 8 ≤ size H e, linWeight H r g ≤ 1 / 2 := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hr256' : (256 : ℝ) ≤ r := by exact_mod_cast hr256
  have hMr' : (M : ℝ) ≤ r := by exact_mod_cast hMr
  have hh0 : (1 : ℝ) ≤ root8 (size H e) := by exact_mod_cast one_le_root8 (one_le_size H he)
  have hpow := root8_pow_le (size H e)
  generalize root8 (size H e) = h at *
  have h1 := sum_linWeight_le H hr256 hr f (4 * r / h) (by positivity)
    (fun g ↦ ¬ (4 * r * size H g) ^ 8 ≤ size H e) (fun g hg hlow ↦ by
      have h2 : h < 4 * r * size H g :=
        lt_of_pow_lt_pow_left₀ 8 (Nat.zero_le _) (hpow.trans_lt (not_le.mp hlow))
      have h3 : (h : ℝ) ≤ 4 * r * size H g := by exact_mod_cast h2.le
      have h4 : (1 : ℝ) ≤ size H g := by exact_mod_cast one_le_size H hg
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith)
  calc _ ≤ (M * h : ℝ) * (4 * (4 * r / h) / r ^ 4) :=
        mul_le_mul_of_nonneg_left (by convert h1) (by positivity)
    _ = 16 * M / r ^ 3 := by field_simp; ring
    _ ≤ 16 * r / r ^ 3 := by gcongr
    _ = 16 / r ^ 2 := by field_simp
    _ ≤ 16 / 256 ^ 2 := by gcongr
    _ ≤ 1 / 2 := by norm_num

/-- The bound for the total weight of the low constraints at any edge. -/
noncomputable def linRho (r t : ℕ) : ℝ := if (4 * r) ^ 8 ≤ t then 4 / (r : ℝ) ^ 4 else 0

open scoped Classical in
theorem linear_low {r : ℕ} (hr256 : 256 ≤ r) (hr : ∀ e ∈ H.edgeSet, e.ncard = r)
    (e f : H.edgeSet) :
    ∑ g ∈ cands H with f ∈ meet H g ∧ (4 * r * size H g) ^ 8 ≤ size H e, linWeight H r g ≤
      linRho r (size H e) := by
  unfold linRho
  split_ifs with h4r
  · have h1 := sum_linWeight_le H hr256 hr f 1 zero_le_one
      (fun g ↦ (4 * r * size H g) ^ 8 ≤ size H e) fun g hg _ ↦ by
        have h1 : (1 : ℝ) ≤ size H g := by exact_mod_cast one_le_size H hg
        exact (div_le_one (by linarith)).mpr h1
    rw [mul_one] at h1
    convert h1
  · refine (sum_eq_zero fun g hg ↦ absurd ?_ h4r).le
    obtain ⟨hg, -, hlow⟩ := mem_filter.mp hg
    exact (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (one_le_size H hg)) 8).trans hlow

theorem linear_numeric {r M t : ℕ} (hr256 : 256 ≤ r) (hM : 34 ≤ M) (hMr : M ≤ r)
    (hrM : r ^ 20 ≤ 2 ^ M) (ht : 1 ≤ t) :
    2 * (pointBound ((root8 t + 1) / 2) ^ (M - 1) +
      M * ((root8 t).choose (root8 t + 1 - (root8 t + 1) / 2) : ℝ) *
        linRho r t ^ (root8 t + 1 - (root8 t + 1) / 2)) ≤ 1 / ((r : ℝ) ^ 5 * (t : ℝ) ^ 2) := by
  have hh := one_le_root8 ht
  have hlt := lt_root8_succ_pow t
  generalize root8 t = h at *
  have h1 := fair_numeric (k := (h + 1) / 2) hr256 hrM hM ht hlt (by omega) (by omega)
  have h2 : 4 * M * (h.choose (h + 1 - (h + 1) / 2) : ℝ) *
      linRho r t ^ (h + 1 - (h + 1) / 2) ≤ 1 / ((r : ℝ) ^ 5 * (t : ℝ) ^ 2) := by
    unfold linRho
    split_ifs with h4r
    · exact forced_numeric hr256 hMr ht hlt h4r (by omega)
    · rw [zero_pow (by omega), mul_zero]; positivity
  linarith

/-- **Theorem 2, second part**, for labelings by bits. -/
theorem exists_not_mono_linear {r M : ℕ} (hr256 : 256 ≤ r) (hr : ∀ e ∈ H.edgeSet, e.ncard = r)
    (hM : 34 ≤ M) (hMr : M ≤ r) (hrM : r ^ 20 ≤ 2 ^ M)
    (hinter : InterAtMost H (1 + ((r : ℝ) - 2) / (8 * M))) :
    ∃ ω : H.edgeSet → Bool, ∀ e ∈ cands H, ¬ Mono H ω e := by
  classical
  have hr256' : (256 : ℝ) ≤ r := by exact_mod_cast hr256
  have hVex : ∀ e, ∃ V : Finset α, e ∈ cands H → V ⊆ vs H e ∧ #V = M ∧
      ∀ v ∈ V, size H e ≤ 2 * #(priv H V e v) := by
    intro e
    by_cases he : e ∈ cands H
    · obtain ⟨V, hV⟩ := exists_chosen H hr (by omega) hMr hinter he
      exact ⟨V, fun _ ↦ hV⟩
    · exact ⟨∅, fun h ↦ absurd h he⟩
  choose V hV using hVex
  have hh1 : ∀ e ∈ cands H, 1 ≤ root8 (size H e) := fun e he ↦ one_le_root8 (one_le_size H he)
  refine exists_not_mono H hr256 hr (by omega) hMr ∅ (W := meet H) (P := fun _ ↦ ∅)
    (T := monoEvent H) (q := linWeight H r) (ρ := fun e ↦ linRho r (size H e))
    (h := fun e ↦ root8 (size H e)) (k := fun e ↦ (root8 (size H e) + 1) / 2) (V := V)
    ?_ ?_ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun e he _ ↦ hV e he) (fun _ _ _ ↦ le_rfl) ?_ ?_
    (fun e he _ f ↦ linear_dropped H hr256 hr hMr he f) ?_
    (fun e _ _ f ↦ linear_low H hr256 hr e f)
    (fun e he _ ↦ linear_numeric hr256 hM hMr hrM (one_le_size H he))
  · intro e _
    unfold linWeight; positivity
  · intro e he
    have h1 : (1 : ℝ) ≤ size H e := by exact_mod_cast one_le_size H he
    unfold linWeight
    rw [div_lt_one (by positivity)]
    have h2 : (1 : ℝ) < r ^ 5 := one_lt_pow₀ (by linarith) (by norm_num)
    nlinarith [one_le_pow₀ (n := 2) h1]
  · intro e he _
    have := hh1 e he
    omega
  · intro e he _
    have := hh1 e he
    omega
  · intro e _ _
    unfold linRho
    split_ifs <;> positivity

/-- **Theorem 2, second part.** -/
theorem nearlyLinear : NearlyLinear := by
  intro r hr256 α _ H hr hni hinter
  obtain ⟨hrM, hMr, hM⟩ := sampleCount_facts hr256
  obtain ⟨ω, hω⟩ := exists_not_mono_linear H hr256 hr (by omega) hMr hrM hinter
  refine ⟨lab H ω, lab_eq H ω, fun e he ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hmono : Mono H ω ⟨e, he⟩ := hcon
  have hne : e.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hr e he]; omega)
  obtain ⟨f, hef, -, hf, u, hue, huf⟩ := hni e he
  refine hω ⟨e, he⟩ ((mem_cands H).mpr ?_) hmono
  exact cand_of_mono H hne ⟨⟨f, hf⟩, fun h ↦ hef (congrArg Subtype.val h).symm, u, hue, huf⟩ hmono

end LittleGrasshopper.TwoWeight.Large
