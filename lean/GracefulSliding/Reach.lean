/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Count
import GracefulSliding.Parents
import GracefulSliding.Path

/-!
# Every long edge is the end of a chain

The first edge of a chain separates a label near many different roots. We show by counting that all
long edges are reached in this way, if at most one long length is missing.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

variable {c N q κ b : ℕ} {E : Edges}

/-- The long edges that are not frozen. -/
def Mid (c N : ℕ) (E : Edges) (e : ℕ × ℕ) : Prop := e ∈ E ∧ c ≤ e.1 ∧ e.1 ≤ N - c

/-- The edge `e` separates a label near many roots. -/
def Source (c N q κ : ℕ) (E : Edges) (e : ℕ × ℕ) : Prop :=
  Mid c N E e ∧ ∃ s y, s + q ≤ N ∧ s ≤ y ∧ y ≤ s + q ∧ ¬ Rt c (E.erase e) y ∧
    κ ≤ #(rts c q E s)

/-- An edge with the length of `e` can attach a label that is separated by `e'`. -/
def Next (c N q : ℕ) (E : Edges) (e e' : ℕ × ℕ) : Prop :=
  Mid c N E e' ∧ ∃ w ≤ q, ¬ Rin E q e.1 w ∧ ¬ Rt c (E.erase e') (e.1 + w)

/-- Reached from a source. -/
def Reached (c N q κ : ℕ) (E : Edges) (e : ℕ × ℕ) : Prop :=
  ∃ e₀, Source c N q κ E e₀ ∧ ReflTransGen (Next c N q E) e₀ e

/-- All edges are reached. -/
theorem reached (h : Bas c N b E) (hb : b ≤ 1) (hcN : 2 * c ≤ N) (hqc : q < c)
    (hq : 10 * κ + 2 ≤ q) (e : ℕ × ℕ) (he : Mid c N E e) : Reached c N q κ E e := by
  classical
  by_contra hne
  set A : Finset ℕ := {f ∈ Icc c (N - c) | ∃ e ∈ E, e.1 = f ∧ Reached c N q κ E e} with hA
  set B : Finset ℕ := {y ∈ Icc c (N - c) |
    ∃ e, Mid c N E e ∧ ¬ Reached c N q κ E e ∧ ¬ Rt c (E.erase e) y} with hB
  set U : Edges := {e ∈ E | Mid c N E e ∧ ¬ Reached c N q κ E e} with hU
  -- few roots near a label in `B`
  have few : ∀ v ∈ B, ∀ s, s + q ≤ N → s ≤ v → v ≤ s + q → #(rts c q E s) < κ := by
    intro v hv s h1 h2 h3
    obtain ⟨-, e₀, m₀, r₀, o₀⟩ := mem_filter.1 hv
    by_contra h4
    exact r₀ ⟨e₀, ⟨m₀, s, v, h1, h2, h3, o₀, by omega⟩, .refl⟩
  -- no step from a reached edge
  have near : ∀ v ∈ B, ∀ f ∈ A, f ≤ v → v ≤ f + q → v - f < c ∧ Rin E q f (v - f) := by
    intro v hv f hf h1 h2
    obtain ⟨-, e₀, m₀, r₀, o₀⟩ := mem_filter.1 hv
    obtain ⟨-, e₁, -, rfl, e₂, s₂, r₂⟩ := mem_filter.1 hf
    refine ⟨by omega, ?_⟩
    by_contra h3
    refine r₀ ⟨e₂, s₂, r₂.tail ⟨m₀, v - e₁.1, by omega, h3, ?_⟩⟩
    rwa [Nat.add_sub_cancel' h1]
  have hsp : Sparse c (N - c) q κ A B := by
    refine ⟨filter_subset _ _, filter_subset _ _, fun v hv ↦ ?_, fun f hf ↦ ?_, fun v hv ↦ ?_⟩
    · have hv1 := mem_Icc.1 (mem_filter.1 hv).1
      have h1 : #({f ∈ A | v ≤ f + q ∧ f ≤ v}) ≤ #(rts c q E (v - q) ∪ rts c q E v) := by
        refine card_le_card_of_injOn (v - ·) (fun f hf ↦ ?_) fun f hf f' hf' hff ↦ ?_
        · obtain ⟨h2, h3, h4⟩ := mem_filter.1 (mem_coe.1 hf)
          obtain ⟨h5, z, h6, h7, h8⟩ := near v hv f h2 h4 h3
          rw [mem_coe, mem_union, mem_rts, mem_rts]
          by_cases h9 : z ≤ v
          · exact .inl ⟨h5, z, by omega, by omega, h8⟩
          · exact .inr ⟨h5, z, by omega, by omega, h8⟩
        · have := (mem_filter.1 (mem_coe.1 hf)).2
          have := (mem_filter.1 (mem_coe.1 hf')).2
          dsimp only at hff; omega
      have h2 := card_union_le (rts c q E (v - q)) (rts c q E v)
      have h3 := few v hv (v - q) (by omega) (by omega) (by omega)
      have h4 := few v hv v (by omega) (by omega) (by omega)
      omega
    · have hf1 := mem_Icc.1 (mem_filter.1 hf).1
      rcases ({y ∈ B | f ≤ y ∧ y ≤ f + q} : Finset ℕ).eq_empty_or_nonempty with h1 | ⟨y, hy⟩
      · rw [h1, card_empty]; exact Nat.zero_le _
      · obtain ⟨h2, h3, h4⟩ := mem_filter.1 hy
        refine le_trans ?_ (few y h2 f (by omega) h3 h4).le
        refine card_le_card_of_injOn (· - f) (fun v hv ↦ ?_) fun v hv v' hv' hvv ↦ ?_
        · obtain ⟨h5, h6, h7⟩ := mem_filter.1 (mem_coe.1 hv)
          exact mem_coe.2 (mem_rts.2 (near v h5 f hf h6 h7))
        · have := (mem_filter.1 (mem_coe.1 hv)).2
          have := (mem_filter.1 (mem_coe.1 hv')).2
          dsimp only at hvv; omega
    · have hv1 := mem_Icc.1 (mem_filter.1 hv).1
      have h1 := few v hv (v - q) (by omega) (by omega) (by omega)
      have h2 : Ico (v - q) c ⊆ rts c q E (v - q) := by
        intro p hp
        rw [mem_Ico] at hp
        exact mem_rts.2 ⟨hp.2, p, hp.1, by omega, .refl _⟩
      have h3 := card_le_card h2
      rw [Nat.card_Ico] at h3
      omega
  -- the lower ends of the edges that are not reached
  have h3 := fun e (he : e ∈ E) ↦ h.exists_child he
  choose! ch pa hc using h3
  have hUB : ∀ e ∈ U, ch e ∈ B := by
    intro e he
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 he
    obtain ⟨h4, h5, -⟩ := hc e h1
    have h6 : ch e ≤ N := by
      have := (h.bd e h1).2
      rcases h4 with h4 | h4 <;> omega
    exact mem_filter.2 ⟨mem_Icc.2 (h.off_range h2.2.2 h6 h5), e, h2, h3, h5⟩
  have h1 : #U ≤ #B := by
    refine card_le_card_of_injOn ch (fun e he ↦ hUB e he) fun e he e' he' hee ↦ ?_
    have a1 := (mem_filter.1 (mem_coe.1 he)).1
    obtain ⟨h5, h6, h7⟩ := hc e a1
    obtain ⟨h5', h6', -⟩ := hc e' (mem_filter.1 (mem_coe.1 he')).1
    rw [← hee] at h5' h6'
    exact child_unique a1 h5 h6 h7 h5' h6'
  have h2 : Icc c (N - c) \ A ⊆ lens U ∪ (Icc c N \ lens E) := by
    intro f hf
    rw [mem_sdiff, mem_Icc] at hf
    rw [mem_union, mem_sdiff, mem_Icc]
    by_cases hfE : f ∈ lens E
    · obtain ⟨e', he', rfl⟩ := mem_lens.1 hfE
      refine .inl (mem_lens.2 ⟨e', mem_filter.2 ⟨he', ⟨he', hf.1⟩, fun h3 ↦ hf.2 ?_⟩, rfl⟩)
      exact mem_filter.2 ⟨mem_Icc.2 hf.1, e', he', rfl, h3⟩
    · exact .inr ⟨by omega, hfE⟩
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 : #(lens U) ≤ #U := card_image_le
  have h5 := h.miss
  have h6 := hsp.card_lt hq ⟨_, hUB e (mem_filter.2 ⟨he.1, he, hne⟩)⟩
  omega

/-- **Every long edge is the last edge of a chain.** -/
theorem exists_chain (h : Bas c N b E) (hb : b ≤ 1) (hcN : 2 * c ≤ N) (hqc : q < c)
    (hq : 10 * κ + 2 ≤ q) (e₁ : ℕ × ℕ) (he : Mid c N E e₁) :
    ∃ l s e y w, 1 ≤ l ∧ e l = e₁ ∧ Chain c N q κ E l s e y w := by
  classical
  obtain ⟨e₀, h0, h1⟩ := reached h hb hcN hqc hq e₁ he
  obtain ⟨l, g, ⟨hS, hP, hg⟩, -, h3, h4, -⟩ :=
    exists_shortest (S := Source c N q κ E) (P := (· = e₁)) h0 rfl h1
  have hm0 := hS.1
  obtain ⟨-, s, y₁, s1, s2, s3, s4, s5⟩ := hS
  have hmid : ∀ i ≤ l, Mid c N E (g i) := by
    intro i hi
    rcases i with - | i
    · exact hm0
    · exact (hg i (by omega)).1
  have hw : ∀ i, ∃ w, i < l → w ≤ q ∧ ¬ Rin E q (g i).1 w ∧
      ¬ Rt c (E.erase (g (i + 1))) ((g i).1 + w) := by
    intro i
    by_cases hi : i < l
    · obtain ⟨-, w, w1, w2, w3⟩ := hg i hi; exact ⟨w, fun _ ↦ ⟨w1, w2, w3⟩⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose w hw using hw
  -- no shortcuts
  have cut : ∀ i j w', i + 1 < j → j ≤ l → w' ≤ q → ¬ Rin E q (g i).1 w' →
      Rt c (E.erase (g j)) ((g i).1 + w') := by
    intro i j w' h5 h6 h7 h8
    by_contra h9
    exact h4 i j h5 h6 ⟨hmid j h6, w', h7, h8, h9⟩
  have nos : ∀ j, 0 < j → j ≤ l → ∀ z s, s + q ≤ N → s ≤ z → z ≤ s + q → κ ≤ #(rts c q E s) →
      Rt c (E.erase (g j)) z := by
    intro j h5 h6 z s h7 h8 h9 h10
    by_contra h11
    exact h3 j h5 h6 ⟨hmid j h6, s, z, h7, h8, h9, h11, h10⟩
  refine ⟨l + 1, s, fun m ↦ g (m - 1), fun m ↦ if m = 1 then y₁ else (g (m - 2)).1 + w (m - 2),
    fun m ↦ w (m - 2), by omega, by simpa using hP, ?_⟩
  have e2 : ∀ m, m - 1 - 1 = m - 2 := fun m ↦ by omega
  refine ⟨fun m h5 h6 ↦ (hmid _ (by omega)).1, fun m h5 h6 ↦ (hmid _ (by omega)).2.1,
    fun m h5 h6 ↦ (hmid _ (by omega)).2.2, fun m h5 h6 ↦ ?_, fun m j h5 h6 h7 ↦ ?_,
    fun m h5 h6 ↦ ?_, fun m h5 h6 ↦ (hw (m - 2) (by omega)).1, fun m h5 h6 ↦ ?_,
    fun m j w' h5 h6 h7 h8 h9 ↦ ?_, fun m h5 h6 ↦ ?_, s1, ?_, s5,
    fun z h5 h6 j h7 h8 ↦ nos _ (by omega) (by omega) z s s1 h5 h6 s5⟩
  · by_cases hm : m = 1
    · subst hm; simpa using s4
    · have h7 := (hw (m - 2) (by omega)).2.2
      have h8 : m - 2 + 1 = m - 1 := by omega
      rw [h8] at h7
      simpa [hm] using h7
  · by_cases hm : m = 1
    · subst hm
      simpa using nos (j - 1) (by omega) (by omega) y₁ s s1 s2 s3 s5
    · simpa [hm] using cut (m - 2) (j - 1) _ (by omega) (by omega) (hw (m - 2) (by omega)).1
        (hw (m - 2) (by omega)).2.1
  · have hm : m ≠ 1 := by omega
    simp [hm, e2]
  · rw [e2]; exact (hw (m - 2) (by omega)).2.1
  · rw [e2] at h9 ⊢
    exact cut (m - 2) (j - 1) w' (by omega) (by omega) h8 h9
  · rw [e2]
    obtain ⟨h7, -, h8⟩ := hw (m - 2) (by omega)
    have h10 : m - 2 + 1 = m - 1 := by omega
    rw [h10] at h8
    by_contra h9
    have h11 := (hmid (m - 2) (by omega)).2.2
    exact h8 (nos (m - 1) (by omega) (by omega) _ (g (m - 2)).1 (by omega) (by omega) (by omega)
      (by omega))
  · simpa using ⟨s2, s3⟩

end LittleGrasshopper.Sliding
