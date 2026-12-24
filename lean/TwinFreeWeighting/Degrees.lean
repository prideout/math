/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.Main

/-!
# Polynomial degrees

The proof of Theorem 3 of Note 0013 for a family `F : E → Finset V` of edges
(`exists_labeling_degrees`). All tests have class A or B, and there are no undecided edges.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

/-- **Theorem 3** for a family of edges. -/
theorem exists_labeling_degrees (D : ℕ) : ∃ r₀, ∀ r ≥ r₀, ∀ {V E : Type} [DecidableEq V]
    [Fintype V] [Fintype E] [DecidableEq E] {F : E → Finset V} (a b : E → ℝ) (c : V → ℝ),
    (∀ e, #(F e) = r) →
    (∀ e, ∀ u ∈ F e, ∀ v ∈ F e, (∀ f, u ∈ F f ↔ v ∈ F f) → u = v) →
    (∀ f, a f < b f) → (∀ v, #(inc F v) ≤ r ^ D) →
    ∃ ω : E → Bool, ∀ e, ¬ Mono F a b c (F e) ω := by
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℕ, 21 * (D + 1) = κ₀ := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, κ₀ + 1401 ≤ s := ⟨_, le_rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, 2 * s + 2 ≤ M := ⟨_, le_rfl⟩
  obtain ⟨m₁, h₁⟩ := classify M s 1
  obtain ⟨m₂, h₂⟩ := first_stage M s κ₀ hM hs 1
  obtain ⟨r₀, hr₀⟩ := exists_power (m₁ + m₂ + 1)
  refine ⟨r₀, fun r hr V E _ _ _ _ F a b c hF twin hab hdeg ↦ ?_⟩
  classical
  obtain ⟨m, hm, hlo, hhi⟩ := hr₀ r hr
  replace h₁ := @h₁ m (by omega) V E _ _ _ F
  replace h₂ := @h₂ m (by omega) V E _ _ _ F
  set n := 2 ^ m
  have hn : 2 ≤ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ n := Nat.pow_le_pow_right two_pos (by omega)
  -- The smallest gap.
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ f, δ ≤ b f - a f := by
    rcases isEmpty_or_nonempty E with h | h
    · exact ⟨1, one_pos, fun f ↦ h.elim f⟩
    · obtain ⟨f₀, hf₀⟩ := Finite.exists_min fun f ↦ b f - a f
      exact ⟨b f₀ - a f₀, sub_pos.mpr (hab f₀), hf₀⟩
  -- One test for every edge.
  have htest : ∀ e, ∃ (k : Bool) (U : Finset V), U ⊆ F e ∧ (k = true → TestA F s m r U) ∧
      (k = false → s * m + 5 ≤ rk F U ∨ Nonempty (BlockTest F U M n)) := by
    intro e
    rcases h₁ (F e) (by rwa [one_mul, hF e]) with
      ⟨U, hU, -, hT⟩ | ⟨U, hU, hrk, -⟩ | ⟨U, hU, h1, h2, h3, h4⟩
    · exact ⟨false, U, hU, by simp, fun _ ↦ Or.inr hT⟩
    · exact ⟨false, U, hU, by simp, fun _ ↦ Or.inl hrk⟩
    · refine ⟨true, U, hU, fun _ ↦ ⟨h1, h2, h3, fun f hf ↦ ?_⟩, by simp⟩
      calc r = #(F e) := (hF e).symm
        _ ≤ n * #(U.filter (· ∈ F f)) := h4 f hf
        _ ≤ n ^ 2 * #(U.filter (· ∈ F f)) :=
            Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero n)
  choose k U hU hA hB using htest
  obtain ⟨SA, hSA, hcov, hfew⟩ := exists_prune (F := F) (T := univ.filter (k · = true)) (U := U)
    fun e _ ↦ hU e
  have hSA' : ∀ e ∈ SA, k e = true := fun e he ↦ (mem_filter.mp (hSA he)).2
  let SB : Finset E := univ.filter (k · = false)
  have hSB : ∀ e ∈ SB, k e = false := fun e he ↦ (mem_filter.mp he).2
  obtain ⟨ω, hω⟩ := h₂ a b c δ ∅ U SA SB ∅ hδ hgap (by simp)
    (disjoint_left.mpr fun e h h' ↦ by simpa [hSA' e h] using hSB e h')
    (disjoint_empty_right _) (disjoint_empty_right _)
    (fun g _ u hu v hv ↦ twin g u (hU g hu) v (hU g hv))
    (fun g hg ↦ (hA g (hSA' g hg)).1) (fun g hg ↦ (hA g (hSA' g hg)).2.1)
    (fun g hg ↦ (hA g (hSA' g hg)).2.2.1) (by simp) (fun g hg ↦ hB g (hSB g hg)) (by simp)
    (fun f ↦ card_touching_A hn (hfew _ fun g hg ↦ (hA g (hSA' g hg)).2.1) f
      (by rw [hF f]; exact lt_of_lt_of_le (by positivity) hlo)
      fun e he hf ↦ (hF f).le.trans ((hA e (hSA' e he)).2.2.2 f hf))
    (fun f ↦ by
      -- The edges in question share a vertex with `f`.
      have hsub : {g ∈ SB ∪ ∅ | f ∈ sep F (U g)} ⊆ (F f).biUnion (inc F) := by
        intro g hg
        obtain ⟨u, hu, -, -, huf, -⟩ := mem_sep.mp (mem_filter.mp hg).2
        exact mem_biUnion.mpr ⟨u, huf, mem_inc.mpr (hU g hu)⟩
      calc _ ≤ _ := card_le_card hsub
        _ ≤ ∑ v ∈ F f, #(inc F v) := card_biUnion_le
        _ ≤ #(F f) * r ^ D := sum_le_card_nsmul _ _ _ fun v _ ↦ hdeg v
        _ = r ^ (D + 1) := by rw [hF f, pow_succ']
        _ ≤ (n ^ 21) ^ (D + 1) := Nat.pow_le_pow_left hhi _
        _ = n ^ κ₀ := by rw [← pow_mul, hκ₀])
  refine ⟨ω, fun e hmono ↦ ?_⟩
  cases hk : k e with
  | true =>
    obtain ⟨g, hg, hgU⟩ := hcov e (mem_filter.mpr ⟨mem_univ _, hk⟩)
    exact hω ω (fun _ _ ↦ rfl) g (by simp [hg]) (hmono.anti hgU)
  | false =>
    exact hω ω (fun _ _ ↦ rfl) e (by simp [SB, hk]) (hmono.anti (hU e))

end LittleGrasshopper.TwinFreeWeighting
