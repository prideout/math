/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Count
import Gracious.Decode
import Gracious.Matching

/-!
# A labeling of most pieces

We apply the matching theorem to the hypergraph of a `Frame`. The hypotheses that remain are bounds
for the total density and for the error terms.
-/

open Finset Function

namespace LittleGrasshopper.Gracious

/-- The conclusion of the matching theorem for given constants. -/
def MatchingProperty (k D : ℕ) (ζ δ : ℝ) : Prop :=
  ∀ {ι Pc El Bl : Type} [Fintype ι] [Fintype Pc] [Fintype El] [Fintype Bl] [DecidableEq ι]
    [DecidableEq Pc] [DecidableEq El] [DecidableEq Bl] (pc : ι → Pc) (el : ι → Finset El)
    (b : El → Bl) (dem : ι → El → Finset (Fin D)) (q c : ι → ℝ),
    (∀ i, #(el i) ≤ k) → (∀ i, Set.InjOn b (el i : Set El)) →
    (∀ i, ∀ g ∈ el i, (dem i g).Nonempty) → (∀ i, 0 ≤ q i) → (∀ i, 0 ≤ c i) → (∀ i, c i ≤ 1) →
    (∀ P, ∑ i with pc i = P, q i ≤ 1) →
    (∀ g u, ∑ i with g ∈ el i ∧ u ∈ dem i g, q i * (D / #(dem i g)) ≤ 1) →
    ∑ i, ∑ j, q i * q j * #{g ∈ el i ∩ el j |
      ∃ g₁ ∈ el i, ∃ g₂ ∈ el j, g₁ ≠ g ∧ g₂ ≠ g ∧ b g₁ = b g₂} ≤
        δ * (Fintype.card Pc + Fintype.card El) →
    ∑ i, ∑ j with pc j = pc i ∧ ∃ g₁ ∈ el i, ∃ g₂ ∈ el j, b g₁ = b g₂, q i * q j ≤
        δ * (Fintype.card Pc + Fintype.card El) →
    ∃ (u : Bl → Fin D) (M : Finset ι), (∀ i ∈ M, 0 < q i) ∧
      (∀ i ∈ M, ∀ j ∈ M, i ≠ j → pc i ≠ pc j ∧ Disjoint (el i) (el j)) ∧
      (∀ i ∈ M, ∀ g ∈ el i, u (b g) ∈ dem i g) ∧
      ∑ i, q i * c i - ζ * (Fintype.card Pc + Fintype.card El) ≤ ∑ i ∈ M, c i

theorem exists_matchingProperty (k D : ℕ) (hD : 0 < D) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ δ > 0, MatchingProperty k D ζ δ :=
  exists_restricted_matching k D hD hζ

namespace Frame

variable {V Pc Ω : Type} [Fintype V] [Fintype Pc] [Fintype Ω]

open scoped Classical in
theorem exists_partial (F : Frame V Pc Ω) {k D : ℕ} {ζ δ ρ : ℝ} (hM : MatchingProperty k D ζ δ)
    (hk : 0 < k) (hL : (#F.L : ℝ) < ρ * D) (h₁ : ∀ Q, ∑ w with w ∉ F.H, F.β w Q ≤ 1 - ρ)
    (h₂ : ∀ Q, ∑ e ∈ F.edges, F.γ e Q ≤ 1 - ρ) (hr : ∀ P, #(F.roles P) ≤ k)
    (ha : ∀ P, #(F.atPiece P) ≤ k)
    (hl₁ : (#F.pairs : ℝ) ^ 2 * (4 * F.ℓ / F.s₀ ^ 2) + #F.closePairs * (2 / F.s₀) ≤
      δ * (Fintype.card Pc + 2 * (F.N + 1)))
    (hl₂ : k * #F.allRoles * (2 * F.ℓ / F.s₀ : ℝ) ≤ δ * (Fintype.card Pc + 2 * (F.N + 1)))
    (hhat : EndLabeling F.G F.A F.H F.hat) :
    ∃ (M : Finset Pc) (f : V → ℕ),
      PartialLabeling F.G F.A F.H (univ.filter fun v ↦ v ∈ F.H ∨ F.pc v ∈ M) F.N F.U f ∧
      (∀ v ∈ F.H, f v = F.hub v) ∧
      F.φ * #F.edges - k * (#F.pairs * (2 * F.ℓ / F.s₀) + #F.badPairs +
        ζ * (Fintype.card Pc + 2 * (F.N + 1))) ≤ ∑ P ∈ M, (#(F.atPiece P) : ℝ) := by
  obtain ⟨Z⟩ := exists_owners' hL.le h₁ h₂
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let c : Pc → ℝ := fun P ↦ #(F.atPiece P) / k
  have hc₀ : ∀ P, 0 ≤ c P := fun P ↦ by positivity
  have hc₁ : ∀ P, c P ≤ 1 := fun P ↦ (div_le_one hk').2 (by exact_mod_cast ha P)
  have hEl : (Fintype.card (Bool × Fin (F.N + 1)) : ℝ) = 2 * (F.N + 1) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; push_cast; ring
  obtain ⟨u, M, m₁, m₂, m₃, m₄⟩ := hM (fun i : Pc × Ω × (V → Fin (F.N + 1)) ↦ i.1) F.el F.block
    (dem Z) F.wq (fun i ↦ c i.1) (fun i ↦ (card_el_le i).trans (hr _)) block_injOn
    (fun i g hg ↦ by
      obtain ⟨hi, r, hr, rfl⟩ := mem_el.1 hg
      rw [dem_eq Z hi hr]
      exact need_nonempty Z hL h₁ h₂ hr _)
    wq_nonneg (fun i ↦ hc₀ _) (fun i ↦ hc₁ _) (fun P ↦ by convert sum_wq_le (F := F) P)
    (fun g u ↦ by convert capacity Z hL h₁ h₂ g u)
    (by rw [hEl]; refine le_trans (le_of_eq ?_) (linkage₁.trans hl₁); congr!)
    (by rw [hEl]; refine le_trans (le_of_eq ?_) ((linkage₂ hr).trans hl₂); congr!)
  obtain ⟨g, hg⟩ := exists_decoded Z m₁ m₂ m₃
  refine ⟨M.image Prod.fst, F.out g, hg.partialLabeling hhat, fun v hv ↦ out_of_mem hv, ?_⟩
  have hinj : Set.InjOn Prod.fst (M : Set (Pc × Ω × (V → Fin (F.N + 1)))) := fun i hi j hj h ↦ by
    by_contra hne
    exact (m₂ i hi j hj hne).1 h
  have h₃ : ∑ P ∈ M.image Prod.fst, (#(F.atPiece P) : ℝ) = k * ∑ i ∈ M, c i.1 := by
    rw [sum_image hinj, mul_sum]
    exact sum_congr rfl fun i _ ↦ by simp only [c]; field_simp
  have h₄ : (#F.edges : ℝ) = k * ∑ P, c P := by
    rw [mul_sum, ← sum_atPiece (F := F)]
    push_cast
    exact sum_congr rfl fun i _ ↦ by simp only [c]; field_simp
  have h₅ := le_sum_wq (F := F) c hc₀ hc₁
  rw [hEl] at m₄
  rw [h₃, h₄]
  have h₆ := mul_le_mul_of_nonneg_left ((sub_le_sub_right h₅ _).trans m₄) hk'.le
  linarith

end Frame

end LittleGrasshopper.Gracious
