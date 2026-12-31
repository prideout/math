/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Replace
import GracefulSliding.ValueSucc

/-!
# Gaining a spoke

A graceful tree that contains the spokes of lengths `1, …, c - 1`, where `c` is large, is connected
by slides to one that also contains the spoke of length `c`. By induction, it is connected to the
star.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

variable {c N q κ k b' : ℕ} {E : Edges} {T : ℕ → ℕ} {v : Pos → Cls N}

/-- Replace edges by spokes until the length `c` is free. -/
theorem gain_loop (hv : Val c N k b' v) (hk' : 6 ≤ k) (hb : 7 ≤ b') (Z : Size c N q κ 1)
    (hq : 10 * κ + 2 ≤ q) {σ : ℕ} (h2 : 2 ≤ σ) (hσ : σ < c) (n : ℕ) :
    ∀ (E : Edges) (x : ℕ), Bas c N 1 E → (σ, c - σ) ∈ E → (∀ f ∈ E, f.1 ≠ x) → c ≤ x →
      x ≤ N - c → N + 2 ≤ n + #{f ∈ E | f.2 = 0} →
      ∃ E', Bas c N 0 E' ∧ (c, 0) ∈ E' ∧ valE v E = valE v E' := by
  have hcN := Z.hcN
  induction n with
  | zero =>
    intro E x H _ _ _ _ hn
    have h1 := card_filter_le E (·.2 = 0)
    have h3 := H.card
    omega
  | succ n ih =>
    intro E x H hσE hx hcx hxN hn
    have only : ∀ f ∈ E, f.1 < c → f = (σ, c - σ) := fun f hf hfc ↦
      card_le_one.1 H.short f (mem_filter.2 ⟨hf, hfc⟩) _ (mem_filter.2 ⟨hσE, hσ⟩)
    by_cases hxc : x = c
    · -- the length `c` is free
      subst hxc
      have h0 : #{f ∈ insert (x, 0) (E.erase (σ, x - σ)) | f.1 < x} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro f hf h3
        rcases mem_insert.1 hf with rfl | hf
        · exact lt_irrefl _ h3
        · exact (mem_erase.1 hf).1 (only f (mem_erase.1 hf).2 h3)
      obtain ⟨B, h3⟩ := H.rehang hv (by omega) (by omega) hσE (x := x) (y := x - σ)
        (.inl ⟨by dsimp only; omega, rfl⟩) (e' := (x, 0)) (z := x) (z' := 0) (p := x - σ) (p' := 0)
        (.inl ⟨by simp, rfl⟩) (by omega) (by omega) (.refl _) (.refl _) (.refl _) (by omega)
        (by omega) (fun f hf _ ↦ hx f hf) (by dsimp only; omega) (by dsimp only; omega)
        (by omega) (.inl (by omega))
      exact ⟨_, ⟨B.inj, B.bd, B.frozen, h0.le, B.card, B.top⟩, mem_insert_self _ _, h3⟩
    · obtain ⟨e₁, he, a', h3, h4, h5⟩ := H.exists_parent hcx (by omega)
      have h6 : c ≤ e₁.1 := by
        by_contra h7
        have := only e₁ he (by omega)
        subst this
        rcases h3 with h3 | h3 <;> dsimp only at h3 <;> omega
      have h7 : e₁.1 ≤ N - c := by
        by_contra h8
        have h9 := H.bd e₁ he
        have := H.inj e₁ he _ (H.frozen e₁.1 (by omega) (by omega)) rfl
        have h10 : e₁.2 = 0 := by rw [this]
        rcases h3 with h3 | h3 <;> omega
      have h8 : e₁.2 ≠ 0 := by
        intro h8
        have h9 := hx e₁ he
        rcases h3 with h3 | h3 <;> omega
      obtain ⟨B, h9⟩ := replace hv hk' hb H Z hq hx hcx (by omega) ⟨he, h6, h7⟩ h3 h4 h5
      have hx0 : (x, 0) ∉ E := fun h ↦ hx _ h rfl
      obtain ⟨E', h10, h11, h12⟩ := ih _ e₁.1 B
        (mem_insert_of_mem (mem_erase.2 ⟨by rintro rfl; dsimp only at h6; omega, hσE⟩))
        (fun f hf h10 ↦ by
          rcases mem_insert.1 hf with rfl | hf
          · exact hx e₁ he h10.symm
          · obtain ⟨h11, h12⟩ := mem_erase.1 hf; exact h11 (H.inj f h12 e₁ he h10)) h6 h7 (by
          have h10 : insert (x, 0) ({f ∈ E | f.2 = 0} : Edges) ⊆
              ({f ∈ insert (x, 0) (E.erase e₁) | f.2 = 0} : Edges) := by
            intro f hf
            rcases mem_insert.1 hf with rfl | hf
            · exact mem_filter.2 ⟨mem_insert_self _ _, rfl⟩
            · obtain ⟨h11, h12⟩ := mem_filter.1 hf
              exact mem_filter.2 ⟨mem_insert_of_mem (mem_erase.2
                ⟨by rintro rfl; exact h8 h12, h11⟩), h12⟩
          have h11 := card_le_card h10
          rw [card_insert_of_notMem fun h ↦ hx0 (mem_filter.1 h).1] at h11
          omega)
      exact ⟨E', h10, h11, h9.trans h12⟩

/-! ### Between trees and states -/

/-- The long edges of a tree. -/
def longE (c N : ℕ) (T : ℕ → ℕ) : Edges := (Icc c N).image fun d ↦ (d, T d)

theorem mem_longE {f : ℕ × ℕ} : f ∈ longE c N T ↔ (c ≤ f.1 ∧ f.1 ≤ N) ∧ f.2 = T f.1 := by
  rw [longE, mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨mem_Icc.1 hd, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨f.1, mem_Icc.2 h1, by rw [← h2]⟩

theorem bas_longE (hT : Tree N T) (hc : 2 ≤ c) (hcN : 2 * c ≤ N)
    (h0 : ∀ j, 1 ≤ j → j < c → T j = 0) : Bas c N 0 (longE c N T) := by
  refine ⟨fun e he e' he' hee ↦ ?_, fun e he ↦ ?_, fun f h1 h2 ↦ ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · have h1 := (mem_longE.1 he).2
    have h2 := (mem_longE.1 he').2
    exact Prod.ext hee (by rw [h1, h2, hee])
  · obtain ⟨h1, h2⟩ := mem_longE.1 he
    have := hT.bound' (d := e.1) (by omega) h1.2
    omega
  · exact mem_longE.2 ⟨by dsimp only; omega, (hT.frozen hcN h0 f h1 h2).symm⟩
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro e he; have := (mem_longE.1 he).1; omega
  · rw [longE, card_image_of_injective _ fun d d' h ↦ congrArg Prod.fst h, Nat.card_Icc]; omega
  · have hle : Sp (Icc 1 N : Finset ℕ) T ≤ spE (longE c N T) ⊔ Lab (Set.Iio c) := by
      refine Sp_le fun d hd ↦ ?_
      rw [mem_coe, mem_Icc] at hd
      by_cases hdc : d < c
      · rw [h0 d hd.1 hdc, vec, zero_add]
        exact mem_sup_right (sub_mem (δ_mem_Lab hdc) (δ_mem_Lab (show 0 < c by omega)))
      · exact mem_sup_left (mem_spE (e := (d, T d)) (mem_coe.2 (mem_longE.2 ⟨by
          dsimp only; omega, rfl⟩)))
    have h1 : δ x ∈ spE (longE c N T) ⊔ Lab (Set.Iio c) := by
      rw [← sub_add_cancel (δ x) (δ 0)]
      exact add_mem (hle (hT.join hx)) (mem_sup_right (δ_mem_Lab (show 0 < c by omega)))
    exact exists_join_of_mem (graphic_spE _) h1

/-- A state without short edges has the value of the tree with these long edges. -/
theorem valE_eq (hv : Val c N k b' v) (H : Bas c N 0 E) (hT : Tree N T) (hc : 2 ≤ c)
    (hcN : 2 * c ≤ N) (h0 : ∀ j, 1 ≤ j → j < c → T j = 0) (hE : ∀ e ∈ E, T e.1 = e.2) :
    valE v E = Quot.mk _ T := by
  have hl : lens E = Icc c N := by
    refine Subset.antisymm (fun d hd ↦ ?_) ?_
    · have h1 := mem_Icc.1 (H.sub_lens hd)
      rw [mem_Icc]
      refine ⟨?_, h1.2⟩
      by_contra h2
      have h3 := H.short_lens
      rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at h3
      exact h3 hd (by omega)
    · rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]; exact Nat.le_zero.1 H.miss
  rw [← hv.star T hT h0]
  refine hv.adj _ _ (H.st.mono (Nat.zero_le _) (Nat.zero_le _))
    ((hT.st hc hcN h0).mono (Nat.zero_le _) (Nat.zero_le _)) ⟨0, ?_, fun d hd ↦ ?_⟩
  · change (lens E).erase 0 = _; rw [hl]
  · obtain ⟨e, he, rfl⟩ := mem_lens.1 (mem_of_mem_erase hd)
    rw [Bas.pos_eq H.inj he]; exact (hE e he).symm

/-- A state without short edges comes from a tree. -/
theorem exists_tree (H : Bas c N 0 E) :
    ∃ T, Tree N T ∧ (∀ j, 1 ≤ j → j < c → T j = 0) ∧ ∀ e ∈ E, T e.1 = e.2 := by
  classical
  set T : ℕ → ℕ := fun d ↦ if d < c then 0 else (toPos E).2 d with hT
  have t1 : ∀ d < c, T d = 0 := fun d hd ↦ ite_eq_left hd
  have hcE : ∀ e ∈ E, c ≤ e.1 := by
    intro e he
    by_contra h2
    have h3 := H.short
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at h3
    exact h3 he (by omega)
  have t2 : ∀ e ∈ E, T e.1 = e.2 := fun e he ↦ by
    have := hcE e he
    rw [← Bas.pos_eq H.inj he]; exact ite_eq_right (by omega)
  have hl : Icc c N ⊆ lens E := by
    rw [← sdiff_eq_empty_iff_subset, ← card_eq_zero]; exact Nat.le_zero.1 H.miss
  have hj : ∀ d, 1 ≤ d → d ≤ N → vec d (T d) ∈ Sp (Icc 1 N : Finset ℕ) T := fun d h1 h2 ↦
    vec_mem_Sp (by simp; omega)
  refine ⟨T, tree_of_join (fun d h1 h2 ↦ ?_) fun x hx ↦ ?_, fun j _ h ↦ t1 j h, t2⟩
  · by_cases hdc : d < c
    · rw [t1 d hdc]; omega
    · obtain ⟨e, he, rfl⟩ := mem_lens.1 (hl (mem_Icc.2 ⟨by omega, h2⟩))
      rw [t2 e he]; exact (H.bd e he).2
  · obtain ⟨p, hp, h1⟩ := H.top x hx
    have h2 : spE E ≤ Sp (Icc 1 N : Finset ℕ) T := by
      refine spE_le fun e he ↦ ?_
      have h3 := H.bd e he
      have h4 := hj e.1 (by omega) (by omega)
      rwa [t2 e he] at h4
    refine (h1.mono h2).trans ?_
    have hcN := H.c_le
    by_cases hp0 : p = 0
    · subst hp0; exact .refl _
    · have h4 := hj p (by omega) (by omega)
      rw [t1 p hp, vec_mem_iff, zero_add] at h4
      exact h4

/-- **Gaining a spoke.** -/
theorem exists_gain : ∃ M, ∀ c ≥ M, ∀ N ≥ 2 * c, ∀ T, Tree N T →
    (∀ j, 1 ≤ j → j < c → T j = 0) →
    ∃ T', Linked N T T' ∧ Tree N T' ∧ ∀ j, 1 ≤ j → j < c + 1 → T' j = 0 := by
  obtain ⟨M, hM⟩ := exists_val 6 7
  refine ⟨max M 133, fun c hc N hN T hT h0 ↦ ?_⟩
  obtain ⟨v, hv⟩ := hM c (by omega) N hN
  have Z : Size c N 132 13 1 := ⟨hN, by omega, le_rfl, by omega⟩
  have H₀ := bas_longE hT (by omega) hN h0
  have H := H₀.mono (b' := 1) (by omega)
  have hE : ∀ e ∈ longE c N T, c ≤ e.1 := fun e he ↦ (mem_longE.1 he).1.1
  obtain ⟨e₁, he, a', h3, -, p, hp, h5⟩ := H.exists_parent (x := c) le_rfl (by omega)
  have h7 : e₁.1 ≤ N - c := by
    by_contra h8
    have h9 := H.bd e₁ he
    have := H.inj e₁ he _ (H.frozen e₁.1 (by omega) (by omega)) rfl
    have h10 : e₁.2 = 0 := by rw [this]
    rcases h3 with h3 | h3 <;> omega
  -- hold the label `c` with a short edge
  obtain ⟨σ, h2, hσ, hσp⟩ : ∃ σ, 2 ≤ σ ∧ σ ≤ 3 ∧ p ≠ c - σ := by
    by_cases h : p = c - 2
    · exact ⟨3, by omega, le_rfl, by omega⟩
    · exact ⟨2, le_rfl, by omega, h⟩
  obtain ⟨B, h8⟩ := H.rehang hv (by omega) (by omega) he h3 (e' := (σ, c - σ)) (z := c)
    (z' := c - σ) (p' := c - σ) (.inl ⟨by dsimp only; omega, rfl⟩) (by omega) (by omega) (.refl _)
    h5 (.refl _) hp (by omega) (fun f hf _ ↦ by have := hE f hf; dsimp only; omega) h2 h7 (by
      refine (card_le_card (t := {(σ, c - σ)}) fun f hf ↦ ?_).trans (by simp)
      obtain ⟨h9, h10⟩ := mem_filter.1 hf
      rcases mem_insert.1 h9 with rfl | h9
      · exact mem_singleton_self _
      · have := hE f (mem_of_mem_erase h9); omega) (.inl hσp)
  obtain ⟨E', h9, h10, h11⟩ := gain_loop hv le_rfl le_rfl Z le_rfl h2 (by omega) (N + 2) _ e₁.1 B
    (mem_insert_self _ _) (fun f hf h9 ↦ by
      rcases mem_insert.1 hf with rfl | hf
      · have := hE e₁ he; dsimp only at h9; omega
      · obtain ⟨h11, h12⟩ := mem_erase.1 hf; exact h11 (H.inj f h12 e₁ he h9)) (hE e₁ he) h7
    (by omega)
  obtain ⟨T', t1, t2, t3⟩ := exists_tree h9
  refine ⟨T', linked_of_mk_eq ?_, t1, fun j j1 j2 ↦ ?_⟩
  · rw [← valE_eq hv H₀ hT (by omega) hN h0 fun e he ↦ (mem_longE.1 he).2.symm,
      ← valE_eq hv h9 t1 (by omega) hN t2 t3, h8, h11]
  · by_cases hj : j = c
    · subst hj; exact t3 _ h10
    · exact t2 j j1 (by omega)

/-- A tree with more than half of the spokes is the star. -/
theorem Tree.eq_star (h : Tree N T) (hcN : N < 2 * c) (h0 : ∀ j, 1 ≤ j → j < c → T j = 0) (e : ℕ)
    (h1 : 1 ≤ e) (heN : e ≤ N) : T e = 0 := by
  induction hi : N - e using Nat.strong_induction_on generalizing e with
  | _ i ih =>
    by_contra hq
    have hec : c ≤ e := by by_contra h2; exact hq (h0 e h1 (by omega))
    have hb := h.bound' h1 heN
    have h2 : Join (Sp ((Icc 1 N).erase e : Finset ℕ) T) (T e) 0 :=
      join_spoke (by simp; omega) (h0 _ (by omega) (by omega))
    have h3 : Join (Sp ((Icc 1 N).erase e : Finset ℕ) T) (T e + e) 0 :=
      join_spoke (by simp; omega) (ih (N - (T e + e)) (by omega) _ (by omega) hb rfl)
    exact h.not_mem_erase (d := e) (by simp; omega) (h3.trans h2.symm)

/-- **The consecutive spokes theorem**, for trees given by the lower endpoints of their edges. -/
theorem exists_linked_star : ∃ M, ∀ N T, Tree N T → (∀ j, 1 ≤ j → j < M → T j = 0) →
    Linked N T 0 := by
  obtain ⟨M, hM⟩ := exists_gain
  suffices key : ∀ N n c, M + 1 ≤ c → N ≤ c + n → ∀ T, Tree N T →
      (∀ j, 1 ≤ j → j < c → T j = 0) → Linked N T 0 from
    ⟨M + 1, fun N T hT h0 ↦ key N N (M + 1) le_rfl (by omega) T hT h0⟩
  intro N n
  induction n with
  | zero =>
    intro c hc hcN T hT h0
    have h1 := hT.eq_star (c := c) (by omega) h0
    refine .single ⟨hT, tree_of_join (fun d _ h ↦ by simpa using h) fun x hx ↦ ?_, 0,
      fun e he _ ↦ h1 e (mem_Icc.1 he).1 (mem_Icc.1 he).2⟩
    rw [Sp_congr (p := 0) (p' := T) fun d hd ↦ (h1 d (mem_Icc.1 hd).1 (mem_Icc.1 hd).2).symm]
    exact hT.join hx
  | succ n ih =>
    intro c hc hcN T hT h0
    by_cases h2 : 2 * c ≤ N
    · obtain ⟨T', t1, t2, t3⟩ := hM c (by omega) N h2 T hT h0
      exact t1.trans (ih (c + 1) (by omega) (by omega) T' t2 t3)
    · have h1 := hT.eq_star (c := c) (by omega) h0
      refine .single ⟨hT, tree_of_join (fun d _ h ↦ by simpa using h) fun x hx ↦ ?_, 0,
        fun e he _ ↦ h1 e (mem_Icc.1 he).1 (mem_Icc.1 he).2⟩
      rw [Sp_congr (p := 0) (p' := T) fun d hd ↦ (h1 d (mem_Icc.1 hd).1 (mem_Icc.1 hd).2).symm]
      exact hT.join hx

end LittleGrasshopper.Sliding
