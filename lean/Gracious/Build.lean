/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Assemble

/-!
# Building a frame

We build a `Frame` from the hubs, their labels, and the placements of the pieces, and bound all
error terms. The hypotheses of `exists_partial_of_hubs` are inequalities between the constants.
-/

open Finset Function

set_option linter.style.openClassical false -- all sets of vertices are arbitrary
open scoped Classical

namespace LittleGrasshopper.Gracious

/-- The placements of the pieces, as they come from `exists_placements`. -/
structure Placed {V : Type} [Fintype V] (G : SimpleGraph V) (A : Set V) (H : Finset V)
    (N : ℕ) (lam ε : ℝ) (K : ℕ) where
  /-- the piece of a vertex -/
  pc : V → V
  /-- the probabilities -/
  π : V → Fin 3 × Fin N → ℝ
  /-- the position of the lower vertices -/
  X : V → Fin 3 × Fin N → ℤ
  /-- the position of the upper vertices -/
  Y : V → Fin 3 × Fin N → ℤ
  /-- density bounds -/
  gX : V → ℤ → ℝ
  /-- density bounds -/
  gY : V → ℤ → ℝ
  /-- density bounds -/
  gD : V → ℤ → ℝ
  pc_adj : ∀ x y, G.Adj x y → x ∉ H → y ∉ H → pc x = pc y
  card_le : ∀ P, #{v | v ∉ H ∧ pc v = P} ≤ K
  π_nonneg : ∀ P ω, 0 ≤ π P ω
  π_sum : ∀ P, ∑ ω, π P ω = 1
  range : ∀ P ω, π P ω ≠ 0 → 10 * lam * N ≤ X P ω ∧ X P ω + 10 * lam * N ≤ Y P ω ∧
    Y P ω ≤ (1 - 10 * lam) * N
  gX_nonneg : ∀ P z, 0 ≤ gX P z
  gY_nonneg : ∀ P z, 0 ≤ gY P z
  gD_nonneg : ∀ P z, 0 ≤ gD P z
  X_window : ∀ P (z z' : ℤ), |(z - z' : ℝ)| ≤ 5 * lam * N →
    N * ∑ ω with X P ω ≤ z ∧ z < X P ω + ⌊lam * N⌋₊, π P ω ≤ ⌊lam * N⌋₊ * gX P z'
  Y_window : ∀ P (z z' : ℤ), |(z - z' : ℝ)| ≤ 5 * lam * N →
    N * ∑ ω with Y P ω ≤ z ∧ z < Y P ω + ⌊lam * N⌋₊, π P ω ≤ ⌊lam * N⌋₊ * gY P z'
  D_window : ∀ P (z z' : ℤ), |(z - z' : ℝ)| ≤ 5 * lam * N →
    N * ∑ ω with z - ⌊lam * N⌋₊ < Y P ω - X P ω ∧ Y P ω - X P ω ≤ z, π P ω ≤
      ⌊lam * N⌋₊ * gD P z'
  sum_label : ∀ z : ℤ, ∑ w with w ∉ H, (if w ∈ A then gX (pc w) z else gY (pc w) z) ≤
    (1 + ε) * G.edgeSet.ncard
  sum_length : ∀ z : ℤ, ∑ e : V × V with e.1 ∈ A ∧ G.Adj e.1 e.2 ∧ ¬ (e.1 ∈ H ∧ e.2 ∈ H),
    (if e.1 ∈ H then gY (pc e.2) z else if e.2 ∈ H then gX (pc e.1) (N - z)
      else gD (pc e.1) z) ≤ (1 + ε) * G.edgeSet.ncard

/-- The number of labels in a window that are certainly central. -/
def central (U ℓ q : ℕ) : ℕ := U - (4 * q * (U / ℓ + 1) + (2 * q + 1))

variable {V : Type} [Fintype V] {G : SimpleGraph V} {A : Set V} {L H : Finset V}
  {N ℓ q K : ℕ} {lam ε φ : ℝ} {hat : V → ℕ}

/-- The frame. -/
noncomputable def Placed.frame (Z : Placed G A H N lam ε K)
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) (hL : L ⊆ H)
    (one_big : ∀ w ∉ H, ∀ x ∈ L, ∀ x' ∈ L, G.Adj w x → G.Adj w x' → x = x')
    (hlam : 0 < lam) (hlam' : lam ≤ 1 / 25) (hℓ : 0 < ℓ) (hℓU : ℓ ≤ ⌊lam * N⌋₊) (hq : q ≤ ℓ)
    (hs : 0 < central ⌊lam * N⌋₊ ℓ q) (hat_big : ∀ x ∈ L, hat x < q)
    (hat_small : ∀ h ∈ H, h ∉ L → 2 * ℓ ≤ hat h ∧ hat h < ⌊lam * N⌋₊)
    (hφ : 0 ≤ φ) (hφ' : φ ≤ 1) : Frame V V (Fin 3 × Fin N) :=
  have hUN : (⌊lam * N⌋₊ : ℝ) ≤ lam * N := Nat.floor_le (by positivity)
  have hw : ∀ z z' : ℤ, |z - z'| ≤ 5 * (⌊lam * N⌋₊ : ℕ) → |(z - z' : ℝ)| ≤ 5 * lam * N := by
    intro z z' h
    have : |(z - z' : ℝ)| ≤ 5 * (⌊lam * N⌋₊ : ℕ) := by exact_mod_cast h
    linarith
  { G := G
    A := A
    H := H
    L := L
    pc := Z.pc
    N := N
    ℓ := ℓ
    q := q
    U := ⌊lam * N⌋₊
    s₀ := central ⌊lam * N⌋₊ ℓ q
    hat := hat
    φ := φ
    π := Z.π
    X := Z.X
    Y := Z.Y
    gX := Z.gX
    gY := Z.gY
    gD := Z.gD
    bip := hG
    L_sub := hL
    pc_adj := Z.pc_adj
    one_big := one_big
    ℓ_pos := hℓ
    ℓ_le := hℓU
    q_le := hq
    N_ge := by
      have : (25 * ⌊lam * N⌋₊ : ℝ) ≤ N := by
        have := mul_le_mul_of_nonneg_right hlam' (Nat.cast_nonneg (α := ℝ) N)
        linarith
      exact_mod_cast this
    s₀_pos := hs
    s₀_le := Nat.sub_le _ _
    central_card := fun x hx hxN ↦ by
      have h₁ := card_not_central_le hℓ hx hxN
      have h₂ := card_filter_add_card_filter_not (s := Ico x (x + ⌊lam * N⌋₊))
        fun z ↦ Central N ℓ q z
      rw [Nat.card_Ico] at h₂
      unfold central
      omega
    hat_big := hat_big
    hat_small := fun h hh hhL ↦ (hat_small h hh hhL).1
    hat_lt := fun h hh ↦ by
      by_cases hhL : h ∈ L
      · exact (hat_big h hhL).trans_le (hq.trans hℓU)
      · exact (hat_small h hh hhL).2
    φ_nonneg := hφ
    φ_le := hφ'
    π_nonneg := Z.π_nonneg
    π_sum := Z.π_sum
    X_ge := fun P ω h ↦ by
      have := (Z.range P ω h).1
      have : (10 * ⌊lam * N⌋₊ : ℝ) ≤ Z.X P ω := by linarith
      exact_mod_cast this
    XY := fun P ω h ↦ by
      have := (Z.range P ω h).2.1
      have : (Z.X P ω + 10 * ⌊lam * N⌋₊ : ℝ) ≤ Z.Y P ω := by linarith
      exact_mod_cast this
    Y_le := fun P ω h ↦ by
      have := (Z.range P ω h).2.2
      have : (Z.Y P ω + 10 * ⌊lam * N⌋₊ : ℝ) ≤ N := by linarith
      exact_mod_cast this
    gX_nonneg := Z.gX_nonneg
    gY_nonneg := Z.gY_nonneg
    gD_nonneg := Z.gD_nonneg
    X_window := fun P z z' h ↦ Z.X_window P z z' (hw z z' h)
    Y_window := fun P z z' h ↦ Z.Y_window P z z' (hw z z' h)
    D_window := fun P z z' h ↦ Z.D_window P z z' (hw z z' h) }

section

variable (F : Frame V V (Fin 3 × Fin N))

/-- The total density of the labels. -/
theorem Frame.sum_β_le {t : ℝ} (h : ∀ z : ℤ, ∑ w with w ∉ F.H,
    (if w ∈ F.A then F.gX (F.pc w) z else F.gY (F.pc w) z) ≤ t) (Q : Bool × ℕ) :
    ∑ w with w ∉ F.H, F.β w Q ≤ F.fac * t := by
  simp only [Frame.β, Frame.gV]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h _) Frame.fac_nonneg

/-- The total density of the lengths. -/
theorem Frame.sum_γ_le {t : ℝ} (h : ∀ z : ℤ, ∑ e : V × V with e.1 ∈ F.A ∧ F.G.Adj e.1 e.2 ∧
    ¬ (e.1 ∈ F.H ∧ e.2 ∈ F.H), (if e.1 ∈ F.H then F.gY (F.pc e.2) z else if e.2 ∈ F.H
      then F.gX (F.pc e.1) (F.N - z) else F.gD (F.pc e.1) z) ≤ t) (Q : Bool × ℕ) :
    ∑ e ∈ F.edges, F.γ e Q ≤ F.fac * t := by
  simp only [Frame.γ, Frame.gE]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h _) Frame.fac_nonneg

end

/-- All error terms for a frame with `m` edges and at most `2 m` vertices. -/
theorem Frame.exists_partial_of_bounds {Pc Ω : Type} [Fintype Pc] [Fintype Ω] (F : Frame V Pc Ω)
    {m C k D : ℕ} {ζ δ ρ B E t : ℝ} (hm : F.G.edgeSet.ncard = m) (hm₀ : 0 < m)
    (hn : Fintype.card V ≤ 2 * m) (hP : Fintype.card Pc ≤ 2 * m) (hmN : m ≤ F.N)
    (hNm : F.N ≤ 2 * m) (hM : MatchingProperty k D ζ δ) (hδ : 0 ≤ δ) (hζ : 0 ≤ ζ)
    (hk : k = K + K * (2 * C + K)) (hk₀ : 0 < k) (hL : (#F.L : ℝ) < ρ * D)
    (h₁ : ∀ Q, ∑ w with w ∉ F.H, F.β w Q ≤ 1 - ρ) (h₂ : ∀ Q, ∑ e ∈ F.edges, F.γ e Q ≤ 1 - ρ)
    (hK : ∀ P, #{v | v ∉ F.H ∧ F.pc v = P} ≤ K)
    (hC : ∀ v ∉ F.H, #{w ∈ F.H | F.G.Adj v w} ≤ 2 * C)
    (hhat : EndLabeling F.G F.A F.H F.hat) (hB : (#F.badPairs : ℝ) ≤ B)
    (hE : (#F.closePairs : ℝ) ≤ E)
    (e₁ : (3 * k * m : ℝ) ^ 2 * (4 * F.ℓ / F.s₀ ^ 2) + E * (2 / F.s₀) ≤ δ * (2 * m))
    (e₂ : (k * (3 * m) : ℝ) * (2 * F.ℓ / F.s₀) ≤ δ * (2 * m))
    (e₃ : k * (3 * k * m * (2 * F.ℓ / F.s₀) + B + ζ * (8 * m)) ≤ t) :
    ∃ (M : Finset Pc) (f : V → ℕ),
      PartialLabeling F.G F.A F.H (univ.filter fun v ↦ v ∈ F.H ∨ F.pc v ∈ M) F.N F.U f ∧
      (∀ v ∈ F.H, f v = F.hub v) ∧
      (#{p : V × V | p.1 ∈ F.A ∧ F.G.Adj p.1 p.2 ∧ ((p.1 ∉ F.H ∧ F.pc p.1 ∉ M) ∨
        (p.2 ∉ F.H ∧ F.pc p.2 ∉ M))} : ℝ) ≤ (1 - F.φ) * m + t := by
  have hs := F.s₀_cast_pos
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm₀
  have hr : ∀ P, #(F.roles P) ≤ k := fun P ↦ hk ▸ Frame.card_roles_le hK hC P
  have ha : ∀ P, #(F.atPiece P) ≤ k := fun P ↦
    (Frame.card_atPiece_le hK hC P).trans (hk ▸ Nat.le_add_left _ _)
  have hall : (#F.allRoles : ℝ) ≤ 3 * m := by
    have h := F.card_allRoles_le
    rw [hm] at h
    have : #F.allRoles ≤ 3 * m := by omega
    exact_mod_cast this
  have hpairs : (#F.pairs : ℝ) ≤ 3 * k * m := by
    have h : (#F.pairs : ℝ) ≤ k * #F.allRoles := by exact_mod_cast Frame.card_pairs_le hr
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hmN' : (m : ℝ) ≤ F.N := by exact_mod_cast hmN
  have hNm' : (F.N : ℝ) ≤ 2 * m := by exact_mod_cast hNm
  have hP' : (Fintype.card Pc : ℝ) ≤ 2 * m := by exact_mod_cast hP
  have hP₀ : (0 : ℝ) ≤ Fintype.card Pc := Nat.cast_nonneg _
  have hδ' : δ * (2 * m) ≤ δ * (Fintype.card Pc + 2 * (F.N + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ
  obtain ⟨M, f, hf, hf', hcount⟩ := F.exists_partial hM hk₀ hL h₁ h₂ hr ha
    (le_trans (by gcongr) (e₁.trans hδ')) (le_trans (by gcongr) (e₂.trans hδ')) hhat
  refine ⟨M, f, hf, hf', ?_⟩
  have h₃ : (#{p : V × V | p.1 ∈ F.A ∧ F.G.Adj p.1 p.2 ∧ ((p.1 ∉ F.H ∧ F.pc p.1 ∉ M) ∨
      (p.2 ∉ F.H ∧ F.pc p.2 ∉ M))} : ℝ) + ∑ P ∈ M, (#(F.atPiece P) : ℝ) ≤ #F.edges := by
    exact_mod_cast F.card_unmatched_le M
  have h₄ : (#F.edges : ℝ) ≤ m := by exact_mod_cast hm ▸ F.card_edges_le
  have h₅ : k * (#F.pairs * (2 * F.ℓ / F.s₀) + #F.badPairs +
      ζ * (Fintype.card Pc + 2 * (F.N + 1))) ≤ t := by
    refine le_trans ?_ e₃
    have : ζ * (Fintype.card Pc + 2 * (F.N + 1)) ≤ ζ * (8 * m) :=
      mul_le_mul_of_nonneg_left (by linarith) hζ
    gcongr
  have h₆ := mul_le_mul_of_nonneg_left h₄ (sub_nonneg.2 F.φ_le)
  linarith

end LittleGrasshopper.Gracious
