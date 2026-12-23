/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Main
import Gracious.Hubs
import Gracious.Pieces
import Gracious.Numbers

/-!
# The main step

We choose the constants, and prove `PartialLabelings`: most of the graph has a gracious labeling
with distinct lengths. The constants are chosen in the order `ε₁, lam, κ, K, k, ζ₁`; then, for every
possible number `Λ` of big hubs, `D, δ, q, ℓ, Θ`; and finally the number of edges is large.
-/

open Finset Filter

namespace LittleGrasshopper.Gracious

/-- The number of edges is large in terms of the other constants. -/
structure Large (lam ε₁ ζ δ : ℝ) (C k Λ q ℓ m : ℕ) : Prop where
  n₁ : 576 * k ^ 2 * ℓ / lam ^ 2 + 8 * (16 * ℓ * (2 * (2 * C + 1) ^ 2 +
    2 * (2 * (2 * C + 1) ^ 2) ^ 2) / lam) / lam ≤ δ * m
  n₂ : 24 * k * ℓ / lam ≤ δ * m
  n₃ : k * (24 * k * ℓ / lam + 16 * ℓ * (2 * (2 * C + 1) ^ 2 +
    2 * (2 * (2 * C + 1) ^ 2) ^ 2) / lam) ≤ ζ * lam / 2 * m
  n₄ : 16 * (6 * q + 1) / ε₁ + 1 ≤ lam * m
  n₅ : 2 * ℓ + 1 ≤ lam / 2 * m
  n₆ : 2 * ((Λ : ℝ) ^ 3 + Λ) ≤ lam / 2 * m

theorem eventually_large {lam ε₁ ζ δ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) (hδ : 0 < δ)
    (C k Λ q ℓ : ℕ) : ∀ᶠ m : ℕ in atTop, Large lam ε₁ ζ δ C k Λ q ℓ m := by
  filter_upwards [eventually_le_mul _ hδ, eventually_le_mul _ hδ,
    eventually_le_mul _ (show 0 < ζ * lam / 2 by positivity), eventually_le_mul _ hlam,
    eventually_le_mul _ (half_pos hlam), eventually_le_mul _ (half_pos hlam)]
    with m h₁ h₂ h₃ h₄ h₅ h₆ using ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩

open Classical in
/-- The main step for one graph and given constants. -/
theorem exists_partial_of_constants {V : Type} [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {C : ℕ} (hC : Sparse C G) {m : ℕ}
    (hm : G.edgeSet.ncard = m) (hm₀ : 0 < m) (hn : Fintype.card V ≤ 2 * m)
    {L L₁ H : Finset V} {a₀ b₀ : V} (ha : a₀ ∈ L) (hb : b₀ ∈ L) (haA : a₀ ∈ A) (hbA : b₀ ∉ A)
    (hL : L ⊆ L₁) (hL₁ : L₁ ⊆ H) {Λ : ℕ} (hΛ : #L₁ ≤ Λ)
    (hC₁ : ∀ v ∉ L₁, #{w ∈ L₁ | G.Adj v w} ≤ 2 * C)
    (hC₂ : ∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C)
    (one_big : ∀ w ∉ H, ∀ x ∈ L, ∀ x' ∈ L, G.Adj w x → G.Adj w x' → x = x')
    {lam ε ε₁ ζ δ φ : ℝ} {K k D ℓ N : ℕ} (hlam : 0 < lam) (hlam' : lam ≤ 1 / 25)
    (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 8) (hε : 8 * ε₁ ≤ ε) (hδ : 0 < δ) (hζ : 0 < ζ)
    (hH : (16 * C ^ 2 + 2) * (#H : ℝ) ≤ lam / 2 * m) (hk : k = K + K * (2 * C + K)) (hk₀ : 0 < k)
    (hD : (Λ : ℝ) < ε₁ / 2 * D) (hM : MatchingProperty k D (ζ * lam / (16 * k)) δ)
    (hℓ : 64 * (((Λ + 1) ^ 2 : ℕ) : ℝ) ≤ ε₁ * ℓ)
    (hdeg : ∀ h ∈ H, h ∉ L → (#{w | w ∉ H ∧ G.Adj h w} : ℝ) ≤
      δ * lam / (8 * ((2 * C + 1) ^ 4 * (4 * C) + 1)) * m)
    (hlarge : Large lam ε₁ ζ δ C k Λ ((Λ + 1) ^ 2) ℓ m)
    (hφ : 0 ≤ φ) (hφ' : φ ≤ 1) (hN : (1 + ε) * φ * m ≤ N) (hmN : m ≤ N) (hNm : N ≤ 2 * m)
    (Z : Placed G A H N lam ε₁ K) :
    ∃ (M : Finset V) (f : V → ℕ),
      PartialLabeling G A H (univ.filter fun v ↦ v ∈ H ∨ Z.pc v ∈ M) N ⌊lam * N⌋₊ f ∧
      f a₀ = 0 ∧ f b₀ = N ∧
      (#{p : V × V | p.1 ∈ A ∧ G.Adj p.1 p.2 ∧ ((p.1 ∉ H ∧ Z.pc p.1 ∉ M) ∨
        (p.2 ∉ H ∧ Z.pc p.2 ∉ M))} : ℝ) ≤ (1 - φ) * m + ζ * lam * m := by
  obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := hlarge
  set q := (Λ + 1) ^ 2 with hq
  set U := ⌊lam * N⌋₊ with hU
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hlm : 0 < lam * m := mul_pos hlam hm'
  have hUm : lam * m - 1 ≤ U := by
    have := (Nat.sub_one_lt_floor (lam * N)).le
    have : lam * m ≤ lam * N := by gcongr
    linarith
  have hq₀ : 0 < q := by positivity
  have hqℓ : q ≤ ℓ := by
    have : (q : ℝ) ≤ ℓ := by nlinarith [Nat.cast_nonneg (α := ℝ) ℓ, Nat.cast_nonneg (α := ℝ) q]
    exact_mod_cast this
  have hℓ₀ : 0 < ℓ := hq₀.trans_le hqℓ
  have hW : lam / 2 * m ≤ ((U - 2 * ℓ : ℕ) : ℝ) := by
    refine le_trans ?_ (sub_le_cast_sub _ _)
    push_cast
    linarith
  have hW' : lam / 4 * m ≤ ((U - 2 * ℓ : ℕ) : ℝ) := by linarith
  have hℓU : 2 * ℓ < U := by
    have : (0 : ℝ) < ((U - 2 * ℓ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hW
    have : 0 < U - 2 * ℓ := by exact_mod_cast this
    omega
  have hU₀ : (0 : ℝ) < U := by exact_mod_cast (Nat.zero_le _).trans_lt hℓU
  have hs : (1 - ε₁ / 8) * U ≤ central U ℓ q := by
    refine le_central hε₁ hq₀ hℓ ?_
    have : 16 * (6 * (q : ℝ) + 1) / ε₁ ≤ U := by linarith
    rwa [div_le_iff₀' hε₁] at this
  have hs' : lam / 4 * m ≤ central U ℓ q := by
    refine le_trans ?_ hs
    have h1 : (1 : ℝ) ≤ lam / 2 * m := by linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    nlinarith
  have hs₀ : 0 < central U ℓ q := by
    have : (0 : ℝ) < central U ℓ q := lt_of_lt_of_le (by positivity) hs'
    exact_mod_cast this
  -- the labels of the hubs
  set θ : ℝ := δ * lam / (8 * ((2 * C + 1) ^ 4 * (4 * C) + 1)) with hθ
  have hU₁ : 2 * (4 * C * (2 * (C * #H)) + #H) ≤ U - 2 * ℓ := by
    have : ((2 * (4 * C * (2 * (C * #H)) + #H) : ℕ) : ℝ) ≤ ((U - 2 * ℓ : ℕ) : ℝ) := by
      refine le_trans (le_of_eq ?_) (hH.trans hW)
      push_cast; ring
    exact_mod_cast this
  have hU₂ : 2 * (#L₁ ^ 3 + #L₁) ≤ U - 2 * ℓ := by
    have : ((2 * (Λ ^ 3 + Λ) : ℕ) : ℝ) ≤ ((U - 2 * ℓ : ℕ) : ℝ) := by
      push_cast
      exact n₆.trans hW
    have : 2 * (Λ ^ 3 + Λ) ≤ U - 2 * ℓ := by exact_mod_cast this
    refine le_trans ?_ this
    gcongr
  obtain ⟨hat, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_hub_labels hG hC hL hL₁ ha hb haA hbA hC₁ hC₂
    (d := ⌊θ * m⌋₊) (fun h hh hhL ↦ Nat.le_floor (hdeg h hh hhL)) hℓU hU₁ hU₂ m
  have hd : (⌊θ * m⌋₊ : ℝ) ≤ θ * m := Nat.floor_le (by positivity)
  have hLΛ : #L ≤ Λ := (card_le_card hL).trans hΛ
  -- the frame
  let F := Z.frame (φ := φ) (hat := hat) hG (hL.trans hL₁) one_big hlam hlam' hℓ₀ (by omega) hqℓ hs₀
    (fun x hx ↦ (h₄ x hx).trans_le (by rw [hq]; gcongr)) h₅ hφ hφ'
  have hdens : F.fac * ((1 + ε₁) * m) ≤ 1 - ε₁ / 2 :=
    density_le hε₁ hε₁' hε hφ hm' (hm'.trans_le hmN') hU₀ hs hN
  have hB := bad_le hlam hm₀ hn hW' h₆
  have hE := close_le' hlam hm₀ hn hd hW' h₇
  obtain ⟨e₁, e₂, e₃⟩ := final_le (c := (2 * C + 1) ^ 4 * (4 * C)) (ζ := ζ) hm'
    (show (0 : ℝ) < k by exact_mod_cast hk₀) (Nat.cast_nonneg ℓ) (by positivity) (by positivity)
    hδ hlam hs' n₁ n₂ n₃
  obtain ⟨M, f, hf, hf', hcount⟩ := F.exists_partial_of_bounds (m := m) (C := C) (K := K) hm hm₀
    hn hn hmN hNm hM hδ.le (by positivity) hk hk₀
    (lt_of_le_of_lt (by exact_mod_cast hLΛ) hD)
    (fun Q ↦ (F.sum_β_le (hm ▸ Z.sum_label) Q).trans hdens)
    (fun Q ↦ (F.sum_γ_le (hm ▸ Z.sum_length) Q).trans hdens) Z.card_le hC₂ h₁
    (le_trans (by exact_mod_cast F.card_badPairs_le) hB)
    (le_trans (by exact_mod_cast F.card_closePairs_le) hE) e₁ e₂ e₃
  have haH := hL₁ (hL ha)
  have hbH := hL₁ (hL hb)
  refine ⟨M, f, hf, ?_, ?_, hcount⟩
  · rw [hf' a₀ haH, Frame.hub_val_of_mem haH haA]
    exact h₂
  · rw [hf' b₀ hbH, Frame.hub_val_of_notMem hbA]
    change N - hat b₀ = N
    rw [h₃, Nat.sub_zero]

/-- **The main step.** -/
theorem partialLabelings : PartialLabelings := by
  classical
  intro C K ε ζ lam₁ hε hζ hlam₁
  set ε₁ : ℝ := min ε 1 / 8 with hε₁
  have hε₁₀ : 0 < ε₁ := by positivity
  have hε₁' : ε₁ ≤ 1 / 8 := by rw [hε₁]; linarith [min_le_right ε 1]
  have hε₁'' : 8 * ε₁ ≤ ε := by rw [hε₁]; linarith [min_le_left ε 1]
  obtain ⟨lam₀, hlam₀, hplace⟩ := exists_placements hε₁₀
  set lam : ℝ := min lam₁ (min lam₀ (1 / 25)) with hlam
  have hlam₀' : 0 < lam := by positivity
  have hl₁ : lam ≤ lam₁ := min_le_left _ _
  have hl₂ : lam ≤ lam₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hl₃ : lam ≤ 1 / 25 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₀, hplace⟩ := hplace lam hlam₀' hl₂
  set κ : ℝ := min (ζ * lam) (lam / 2 / (16 * C ^ 2 + 2)) with hκ
  have hκ₀ : 0 < κ := by positivity
  set K₀ := K (κ / 8) + 1 with hK₀
  set k := K₀ + K₀ * (2 * C + K₀) with hk
  have hk₀ : 0 < k := by omega
  have hζ₁ : 0 < ζ * lam / (16 * k) := by positivity
  let D : ℕ → ℕ := fun Λ ↦ ⌈(Λ : ℝ) / (ε₁ / 2)⌉₊ + 1
  have hD : ∀ Λ : ℕ, (Λ : ℝ) < ε₁ / 2 * D Λ := fun Λ ↦ by
    have h : (Λ : ℝ) / (ε₁ / 2) < D Λ := by
      refine (Nat.le_ceil _).trans_lt ?_
      simp only [D]; push_cast; linarith
    rwa [div_lt_iff₀' (by positivity)] at h
  choose δ hδ hM using fun Λ ↦ exists_matchingProperty k (D Λ) (Nat.succ_pos _) hζ₁
  let ℓ : ℕ → ℕ := fun Λ ↦ ⌈64 * (((Λ + 1) ^ 2 : ℕ) : ℝ) / ε₁⌉₊
  have hℓ : ∀ Λ : ℕ, 64 * (((Λ + 1) ^ 2 : ℕ) : ℝ) ≤ ε₁ * ℓ Λ := fun Λ ↦
    (div_le_iff₀' hε₁₀).1 (Nat.le_ceil _)
  obtain ⟨Λ₀, η, hη, m₁, hhubs⟩ := exists_hubs C (K (κ / 8)) hκ₀
    (fun Λ ↦ δ Λ * lam / (8 * ((2 * C + 1) ^ 4 * (4 * C) + 1)))
    fun Λ ↦ by have := hδ Λ; positivity
  obtain ⟨m₂, hm₂⟩ := eventually_atTop.1 ((range (Λ₀ + 1)).eventually_all.2 fun Λ _ ↦
    eventually_large (ε₁ := ε₁) hlam₀' hζ (hδ Λ) C k Λ ((Λ + 1) ^ 2) (ℓ Λ))
  refine ⟨lam, hlam₀', hl₁, K₀, η, hη, max (max m₁ m₂) (max N₀ 1), ?_⟩
  intro V _ G A hc hG hC hfr hm hcodeg a₀ ha₀ b₀ hb₀ N φ hφ hφ' hN hmN hNm
  have hm₁ : m₁ ≤ G.edgeSet.ncard := ((le_max_left _ _).trans (le_max_left _ _)).trans hm
  have hm₂' : m₂ ≤ G.edgeSet.ncard := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hN₀ : N₀ ≤ G.edgeSet.ncard := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm₀ : 0 < G.edgeSet.ncard := ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hn : Fintype.card V ≤ 2 * G.edgeSet.ncard := by
    have := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
    omega
  obtain ⟨Λ, hΛ, L, L₁, H, ha, hb, hL, hL₁, hL₁Λ, hH, hC₁, hC₂, one_big, hdeg, hK⟩ :=
    hhubs G hc hC (hfr _ (by positivity)) hm₁ hcodeg a₀ b₀
  obtain ⟨pc, π, X, Y, gX, gY, gD, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂, p₁₃⟩ :=
    hplace N (hN₀.trans hmN) G A H K₀ hc hG ⟨a₀, hL₁ (hL ha)⟩
      fun S hS hS' ↦ (hK S hS hS').trans (Nat.le_succ _)
  let Z : Placed G A H N lam ε₁ K₀ :=
    ⟨pc, π, X, Y, gX, gY, gD, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂, p₁₃⟩
  have hH' : (16 * C ^ 2 + 2) * (#H : ℝ) ≤ lam / 2 * G.edgeSet.ncard := by
    have h₁ : (16 * (C : ℝ) ^ 2 + 2) * κ ≤ lam / 2 := by
      rw [← le_div_iff₀' (by positivity)]
      exact min_le_right _ _
    calc (16 * C ^ 2 + 2) * (#H : ℝ) ≤ (16 * C ^ 2 + 2) * (κ * G.edgeSet.ncard) := by gcongr
      _ = (16 * (C : ℝ) ^ 2 + 2) * κ * G.edgeSet.ncard := by ring
      _ ≤ _ := by gcongr
  obtain ⟨M, f, hf, hfa, hfb, hcount⟩ := exists_partial_of_constants hG hC rfl hm₀ hn ha hb ha₀ hb₀
    hL hL₁ hL₁Λ hC₁ hC₂ one_big hlam₀' hl₃ hε₁₀ hε₁' hε₁'' (hδ Λ) hζ hH' hk hk₀ (hD Λ) (hM Λ) (hℓ Λ)
    hdeg (hm₂ _ hm₂' Λ (mem_range.2 (Nat.lt_succ_of_le hΛ))) hφ hφ' hN hmN hNm Z
  refine ⟨H, pc, M, f, ?_, hL₁ (hL ha), hL₁ (hL hb), hfa, hfb, p₁, ?_, ?_, ?_, ?_⟩
  · convert hf
  · intro P; convert p₂ P
  · intro v hv; convert hC₂ v hv
  · refine hH.trans ?_
    gcongr
    exact min_le_left _ _
  · refine le_trans (le_of_eq ?_) (hcount.trans_eq (by ring))
    congr!

/-- **Theorem 1 for general classes of graphs.** -/
theorem asymptoticGraciousLabelingsForClasses : AsymptoticGraciousLabelingsForClasses :=
  forClasses_of_partial partialLabelings

/-- **Theorem 1.** -/
theorem asymptoticGraciousLabelings : AsymptoticGraciousLabelings :=
  of_forClasses asymptoticGraciousLabelingsForClasses

end LittleGrasshopper.Gracious
