/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Hyper
import Gracious.Complete

/-!
# From a matching to a labeling

A matching in the hypergraph of placements, together with states of the blocks that satisfy all
demands, gives a partial labeling: the labels of the vertices and the lengths of the edges are
distinct. For the edges at big hubs, this follows from the demands.
-/

open Finset Function

set_option linter.style.openClassical false -- all sets of vertices are arbitrary
open scoped Classical

namespace LittleGrasshopper.Gracious.Frame

variable {V Pc Ω : Type} [Fintype V] [Fintype Pc] [Fintype Ω] {F : Frame V Pc Ω}

/-- What we need to know about a placement of positive weight. -/
structure Good (F : Frame V Pc Ω) (P : Pc) (p : V → Fin (F.N + 1)) : Prop where
  gen : F.Gen P p
  low : ∀ v, v ∉ F.H → F.pc v = P → 10 * F.U ≤ (p v : ℕ)
  high : ∀ v, v ∉ F.H → F.pc v = P → (p v : ℕ) + 9 * F.U ≤ F.N
  lt : ∀ v w, v ∉ F.H → w ∉ F.H → F.pc v = P → F.pc w = P → v ∈ F.A → w ∉ F.A →
    (p v : ℕ) < p w
  central : ∀ v, v ∉ F.H → F.pc v = P → (∃ x ∈ F.L, F.G.Adj v x) →
    Central F.N F.ℓ F.q (p v)

theorem good_of_wq_pos {i : Pc × Ω × (V → Fin (F.N + 1))} (hi : 0 < F.wq i) :
    F.Good i.1 i.2.2 := by
  have hgen : F.Gen i.1 i.2.2 := by
    by_contra h
    simp [wq, h] at hi
  have hwt : F.wt i.1 i.2 ≠ 0 := fun h ↦ by simp [wq, h] at hi
  obtain ⟨hω, hp⟩ := of_wt_ne_zero hwt
  have h₁ := F.X_ge _ _ hω
  have h₂ := F.XY _ _ hω
  have h₃ := F.Y_le _ _ hω
  have hU : 0 < F.U := F.ℓ_pos.trans_le F.ℓ_le
  refine ⟨hgen, fun v hv hP ↦ ?_, fun v hv hP ↦ ?_, fun v w hv hw hP hP' hA hA' ↦ ?_,
    fun v hv hP h ↦ ?_⟩
  · have := (mem_win ⟨hv, hP⟩).1 (hp v)
    split_ifs at this <;> omega
  · have := (mem_win ⟨hv, hP⟩).1 (hp v)
    split_ifs at this <;> omega
  · have h₄ := (mem_win ⟨hv, hP⟩).1 (hp v)
    have h₅ := (mem_win ⟨hw, hP'⟩).1 (hp w)
    rw [ite_eq_left hA] at h₄
    rw [ite_eq_right hA'] at h₅
    omega
  · exact ((mem_win ⟨hv, hP⟩).1 (hp v)).2.2 h

/-- A matching with states that satisfy all demands. The piece `P ∈ M` has the labels `g P`. -/
structure Decoded (F : Frame V Pc Ω) {D : ℕ} (Z : F.Owners D) (M : Finset Pc)
    (g : Pc → V → Fin (F.N + 1)) (u : Fin (F.N + 1) → Fin D) : Prop where
  good : ∀ P ∈ M, F.Good P (g P)
  disj : ∀ P ∈ M, ∀ P' ∈ M, ∀ r ∈ F.roles P, ∀ r' ∈ F.roles P',
    F.val (g P) r = F.val (g P') r' → P = P'
  need : ∀ P ∈ M, ∀ r ∈ F.roles P,
    u (F.block (F.val (g P) r)) ∈ need Z r (cell F.N F.ℓ (F.val (g P) r).2)

theorem exists_decoded {D : ℕ} (Z : F.Owners D) {M : Finset (Pc × Ω × (V → Fin (F.N + 1)))}
    {u : Fin (F.N + 1) → Fin D} (h₁ : ∀ i ∈ M, 0 < F.wq i)
    (h₂ : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → i.1 ≠ j.1 ∧ Disjoint (F.el i) (F.el j))
    (h₃ : ∀ i ∈ M, ∀ g ∈ F.el i, u (F.block g) ∈ dem Z i g) :
    ∃ g : Pc → V → Fin (F.N + 1), F.Decoded Z (M.image Prod.fst) g u := by
  have key : ∀ P, ∃ p : V → Fin (F.N + 1), ∀ i ∈ M, i.1 = P → p = i.2.2 := by
    intro P
    by_cases h : ∃ i ∈ M, i.1 = P
    · obtain ⟨i, hi, hP⟩ := h
      refine ⟨i.2.2, fun j hj hP' ↦ ?_⟩
      by_cases e : i = j
      · rw [e]
      · exact absurd (hP.trans hP'.symm) (h₂ i hi j hj e).1
    · push Not at h
      exact ⟨fun _ ↦ 0, fun i hi hP ↦ absurd hP (h i hi)⟩
  choose g hg using key
  have mem : ∀ i ∈ M, ∀ r ∈ F.roles i.1, F.val i.2.2 r ∈ F.el i := fun i hi r hr ↦
    mem_el.2 ⟨(good_of_wq_pos (h₁ i hi)).gen, r, hr, rfl⟩
  refine ⟨g, ⟨?_, ?_, ?_⟩⟩
  · intro P hP
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hP
    rw [hg _ i hi rfl]
    exact good_of_wq_pos (h₁ i hi)
  · intro P hP P' hP' r hr r' hr' h
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hP
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hP'
    rw [hg _ i hi rfl, hg _ j hj rfl] at h
    by_contra e
    have hij : i ≠ j := fun e' ↦ e (by rw [e'])
    exact disjoint_left.1 (h₂ i hi j hj hij).2 (mem i hi r hr) (h ▸ mem j hj r' hr')
  · intro P hP r hr
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hP
    rw [hg _ i hi rfl, ← dem_eq Z (good_of_wq_pos (h₁ i hi)).gen hr]
    exact h₃ i hi _ (mem i hi r hr)

section

variable {D : ℕ} {Z : F.Owners D} {M : Finset Pc} {g : Pc → V → Fin (F.N + 1)}
  {u : Fin (F.N + 1) → Fin D}

/-- The labeling. -/
noncomputable def out (F : Frame V Pc Ω) (g : Pc → V → Fin (F.N + 1)) (v : V) : ℕ :=
  F.lab (g (F.pc v)) v

theorem out_of_mem {v : V} (hv : v ∈ F.H) : F.out g v = F.hub v := by rw [out, lab_of_mem hv]

theorem out_low {v : V} (hv : v ∈ F.H) (hA : v ∈ F.A) : F.out g v = F.hat v := by
  rw [out_of_mem hv, hub_val_of_mem hv hA]

theorem out_high {v : V} (hv : v ∈ F.H) (hA : v ∉ F.A) : F.out g v = F.N - F.hat v := by
  rw [out_of_mem hv, hub_val_of_notMem hA]

theorem out_of_notMem {v : V} (hv : v ∉ F.H) : F.out g v = g (F.pc v) v := by
  rw [out, lab_of_notMem hv]

/-- Values in the same block that belong to roles of matched pieces are values of one role. -/
theorem Decoded.role_eq (h : F.Decoded Z M g u) {P P' : Pc} (hP : P ∈ M) (hP' : P' ∈ M)
    {r r' : Role V} (hr : r ∈ F.roles P) (hr' : r' ∈ F.roles P')
    (e : F.val (g P) r = F.val (g P') r') : r = r' := by
  have := h.disj P hP P' hP' r hr r' hr' e
  subst this
  by_contra hne
  exact (h.good P hP).gen r hr r' hr' hne (by rw [e])

/-- An edge at a matched piece is a role, or it has an end in `L`. -/
theorem Decoded.edge (h : F.Decoded Z M g u) {x y : V} (hx : x ∈ F.H ∨ F.pc x ∈ M)
    (hy : y ∈ F.H ∨ F.pc y ∈ M) (hA : x ∈ F.A) (hxy : F.G.Adj x y) (hH : ¬ (x ∈ F.H ∧ y ∈ F.H)) :
    F.out g x < F.out g y ∧ F.out g y - F.out g x + 9 * F.U ≤ F.N ∧
    ((∃ P ∈ M, .inr (x, y) ∈ F.roles P ∧
        ((F.val (g P) (.inr (x, y))).2 : ℕ) = F.out g y - F.out g x) ∨
      ∃ b ∈ F.L, ∃ w, w ∉ F.H ∧ F.pc w ∈ M ∧ F.G.Adj w b ∧
        ((x = b ∧ y = w) ∨ (y = b ∧ x = w)) ∧
        cell F.N F.ℓ (F.out g y - F.out g x) = F.turn b (cell F.N F.ℓ (g (F.pc w) w))) := by
  have hN := F.N_ge
  have hU : 0 < F.U := F.ℓ_pos.trans_le F.ℓ_le
  have hyA := (F.bip _ _ hxy).1 hA
  -- a vertex of a matched piece at a big hub
  by_cases hxH : x ∈ F.H
  · have hyH : y ∉ F.H := fun h ↦ hH ⟨hxH, h⟩
    have hyM := hy.resolve_left hyH
    have hg := h.good _ hyM
    have h₁ := hg.low y hyH rfl
    have h₂ := hg.high y hyH rfl
    have h₃ := F.hat_lt x hxH
    rw [out_low hxH hA, out_of_notMem hyH]
    refine ⟨by omega, by omega, ?_⟩
    by_cases hxL : x ∈ F.L
    · refine .inr ⟨x, hxL, y, hyH, hyM, hxy.symm, .inl ⟨rfl, rfl⟩, ?_⟩
      rw [turn, ite_eq_left hA]
      exact (hg.central y hyH rfl ⟨x, hxL, hxy.symm⟩ _ (F.hat_big x hxL)).2.2.1
    · refine .inl ⟨F.pc y, hyM, mem_roles_inr.2 ⟨hA, hxy, hxL, fun h ↦ hyH (F.L_sub h),
        .inr ⟨hyH, rfl⟩⟩, ?_⟩
      have hh := hub_val_of_mem hxH hA
      simp only [val]
      rw [lab_of_mem hxH, lab_of_notMem hyH, val_sub_of_le (by omega), hh]
  · have hxM := hx.resolve_left hxH
    have hg := h.good _ hxM
    have h₁ := hg.low x hxH rfl
    have h₂ := hg.high x hxH rfl
    rw [out_of_notMem hxH]
    by_cases hyH : y ∈ F.H
    · have h₃ := F.hat_lt y hyH
      rw [out_high hyH hyA]
      refine ⟨by omega, by omega, ?_⟩
      by_cases hyL : y ∈ F.L
      · refine .inr ⟨y, hyL, x, hxH, hxM, hxy, .inr ⟨rfl, rfl⟩, ?_⟩
        rw [turn, ite_eq_right hyA, show F.N - F.hat y - (g (F.pc x) x : ℕ) =
          F.N - (g (F.pc x) x : ℕ) - F.hat y by omega]
        exact (hg.central x hxH rfl ⟨y, hyL, hxy⟩ _ (F.hat_big y hyL)).2.2.2
      · refine .inl ⟨F.pc x, hxM, mem_roles_inr.2 ⟨hA, hxy, fun h ↦ hxH (F.L_sub h), hyL,
          .inl ⟨hxH, rfl⟩⟩, ?_⟩
        have hh := hub_val_of_notMem (F := F) hyA
        simp only [val]
        rw [lab_of_mem hyH, lab_of_notMem hxH, val_sub_of_le (by omega), hh]
    · have hpc := F.pc_adj x y hxy hxH hyH
      have h₄ := hg.lt x y hxH hyH rfl hpc.symm hA hyA
      have h₅ := hg.high y hyH hpc.symm
      rw [out_of_notMem hyH, ← hpc]
      refine ⟨h₄, by omega, .inl ⟨F.pc x, hxM, mem_roles_inr.2 ⟨hA, hxy,
        fun h ↦ hxH (F.L_sub h), fun h ↦ hyH (F.L_sub h), .inl ⟨hxH, rfl⟩⟩, ?_⟩⟩
      simp only [val]
      rw [lab_of_notMem hyH, lab_of_notMem hxH, val_sub_of_le h₄.le]

theorem Decoded.partialLabeling (h : F.Decoded Z M g u) (hhat : EndLabeling F.G F.A F.H F.hat) :
    PartialLabeling F.G F.A F.H (univ.filter fun v ↦ v ∈ F.H ∨ F.pc v ∈ M) F.N F.U
      (F.out g) := by
  have hN := F.N_ge
  have hU : 0 < F.U := F.ℓ_pos.trans_le F.ℓ_le
  have hS : ∀ {v}, v ∈ (univ.filter fun v ↦ v ∈ F.H ∨ F.pc v ∈ M) ↔ v ∈ F.H ∨ F.pc v ∈ M := by
    simp
  have piece : ∀ v, v ∉ F.H → F.pc v ∈ M → 9 * F.U ≤ F.out g v ∧ F.out g v + 9 * F.U ≤ F.N := by
    intro v hv hM
    have h₁ := (h.good _ hM).low v hv rfl
    have h₂ := (h.good _ hM).high v hv rfl
    rw [out_of_notMem hv]; omega
  have low : ∀ v ∈ F.H, v ∈ F.A → F.out g v = F.hat v ∧ F.hat v < F.U := fun v hv hA ↦
    ⟨out_low hv hA, F.hat_lt v hv⟩
  have high : ∀ v ∈ F.H, v ∉ F.A → F.out g v = F.N - F.hat v ∧ F.hat v < F.U := fun v hv hA ↦
    ⟨out_high hv hA, F.hat_lt v hv⟩
  refine ⟨fun v hv ↦ hS.2 (.inl hv), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv w hw e
    rw [hS] at hv hw
    by_cases hvH : v ∈ F.H <;> by_cases hwH : w ∈ F.H
    · by_cases hvA : v ∈ F.A <;> by_cases hwA : w ∈ F.A
      · exact hhat.injOn v hvH w hwH (by tauto) (by
          have := low v hvH hvA; have := low w hwH hwA; omega)
      · have := low v hvH hvA; have := high w hwH hwA; omega
      · have := high v hvH hvA; have := low w hwH hwA; omega
      · exact hhat.injOn v hvH w hwH (by tauto) (by
          have := high v hvH hvA; have := high w hwH hwA; omega)
    · have := piece w hwH (hw.resolve_left hwH)
      by_cases hvA : v ∈ F.A
      · have := low v hvH hvA; omega
      · have := high v hvH hvA; omega
    · have := piece v hvH (hv.resolve_left hvH)
      by_cases hwA : w ∈ F.A
      · have := low w hwH hwA; omega
      · have := high w hwH hwA; omega
    · rw [out_of_notMem hvH, out_of_notMem hwH] at e
      have := h.role_eq (hv.resolve_left hvH) (hw.resolve_left hwH)
        (mem_roles_inl.2 ⟨hvH, rfl⟩) (mem_roles_inl.2 ⟨hwH, rfl⟩)
        (by simp only [val]; rw [Fin.ext e])
      exact Sum.inl_injective this
  · intro v hv hA
    have := low v hv hA; omega
  · intro v hv hA
    have := high v hv hA; omega
  · intro v hv hvH
    exact piece v hvH ((hS.1 hv).resolve_left hvH)
  · intro x hx y hy hA hxy
    by_cases hH : x ∈ F.H ∧ y ∈ F.H
    · have := low x hH.1 hA; have := high y hH.2 ((F.bip _ _ hxy).1 hA); omega
    · exact (h.edge (hS.1 hx) (hS.1 hy) hA hxy hH).1
  · intro x hx y hy x' hx' y' hy' hA hA' hxy hxy' e
    have h₁ := low x hx hA
    have h₂ := low x' hx' hA'
    have h₃ := high y hy ((F.bip _ _ hxy).1 hA)
    have h₄ := high y' hy' ((F.bip _ _ hxy').1 hA')
    exact hhat.sum_injOn x hx y hy x' hx' y' hy' hA hA' hxy hxy' (by omega)
  · intro x hx y hy x' hx' y' hy' hA hA' hxy hxy' hH hH' e
    obtain ⟨h₁, h₂, h₃⟩ := h.edge (hS.1 hx) (hS.1 hy) hA hxy hH
    obtain ⟨h₁', h₂', h₃'⟩ := h.edge (hS.1 hx') (hS.1 hy') hA' hxy' hH'
    -- the state of the block of a role
    have role : ∀ {x y : V} {P : Pc} {d : ℕ}, P ∈ M → .inr (x, y) ∈ F.roles P →
        ((F.val (g P) (.inr (x, y))).2 : ℕ) = d → ∀ hd : blk F.N F.ℓ d < F.N + 1,
        ∀ b ∈ F.L, u ⟨blk F.N F.ℓ d, hd⟩ ∉ Z.O b (F.turn b (cell F.N F.ℓ d)) := by
      intro x y P d hP hr hd hd' b hb
      subst hd
      have := h.need P hP _ hr
      simp only [Frame.need, mem_filter, mem_univ, true_and] at this
      exact this b hb
    have big : ∀ {b w : V} {d : ℕ}, b ∈ F.L → w ∉ F.H → F.pc w ∈ M → F.G.Adj w b →
        cell F.N F.ℓ d = F.turn b (cell F.N F.ℓ (g (F.pc w) w)) →
        ∀ hd : blk F.N F.ℓ d < F.N + 1,
        u ⟨blk F.N F.ℓ d, hd⟩ ∈ Z.O b (F.turn b (cell F.N F.ℓ d)) := by
      intro b w d hb hw hM hwb hd hd'
      have := h.need _ hM _ (mem_roles_inl.2 ⟨hw, rfl⟩)
      simp only [Frame.need, mem_filter, mem_univ, true_and] at this
      have := (this b hb).2 hwb
      rw [hd, turn_turn]
      have hblk : blk F.N F.ℓ d = blk F.N F.ℓ (g (F.pc w) w) := by
        have h₁ : (cell F.N F.ℓ d).2 = (cell F.N F.ℓ (g (F.pc w) w)).2 := by
          rw [hd, turn]; split_ifs <;> rfl
        exact h₁
      have hb' : (⟨blk F.N F.ℓ d, hd'⟩ : Fin (F.N + 1)) =
          F.block (F.val (g (F.pc w)) (.inl w)) := Fin.ext hblk
      rw [hb']
      exact this
    set d := F.out g y - F.out g x with hd
    rw [← e] at h₃'
    have hdN : blk F.N F.ℓ d < F.N + 1 := Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans
      ((min_le_left _ _).trans (by omega)))
    rcases h₃ with ⟨P, hP, hr, hv⟩ | ⟨b, hb, w, hw, hwM, hwb, hcase, hcell⟩ <;>
      rcases h₃' with ⟨P', hP', hr', hv'⟩ | ⟨b', hb', w', hw', hwM', hwb', hcase', hcell'⟩
    · have := h.role_eq hP hP' hr hr' (Prod.ext rfl (Fin.ext (hv.trans hv'.symm)))
      simpa using this
    · exact absurd (big hb' hw' hwM' hwb' hcell' hdN) (role hP hr hv hdN b' hb')
    · exact absurd (big hb hw hwM hwb hcell hdN) (role hP' hr' hv' hdN b hb)
    · have m₁ := big hb hw hwM hwb hcell hdN
      have m₂ := big hb' hw' hwM' hwb' hcell' hdN
      have hbb : b = b' := by
        by_contra hne
        have hdis : Disjoint (Z.O b (F.turn b (cell F.N F.ℓ d)))
            (Z.O b' (F.turn b' (cell F.N F.ℓ d))) := by
          by_cases hbA : b ∈ F.A <;> by_cases hbA' : b' ∈ F.A
          · rw [turn, turn, ite_eq_left hbA, ite_eq_left hbA']
            exact Z.disj b hb b' hb' hne (by tauto) _
          · rw [turn, turn, ite_eq_left hbA, ite_eq_right hbA']
            exact Z.disj' b hb b' hb' hbA hbA' _ _ rfl
          · rw [turn, turn, ite_eq_right hbA, ite_eq_left hbA']
            refine Disjoint.symm ?_
            exact Z.disj' b' hb' b hb hbA' hbA _ _ rfl
          · rw [turn, turn, ite_eq_right hbA, ite_eq_right hbA']
            exact Z.disj b hb b' hb' hne (by tauto) _
        exact disjoint_left.1 hdis m₁ m₂
      subst hbb
      have inj : ∀ {w w' : V}, w ∉ F.H → w' ∉ F.H → F.pc w ∈ M → F.pc w' ∈ M →
          F.out g w = F.out g w' → w = w' := by
        intro w w' hw hw' hM hM' e
        rw [out_of_notMem hw, out_of_notMem hw'] at e
        exact Sum.inl_injective (h.role_eq hM hM' (mem_roles_inl.2 ⟨hw, rfl⟩)
          (mem_roles_inl.2 ⟨hw', rfl⟩) (by simp only [val]; rw [Fin.ext e]))
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcase' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, inj hw hw' hwM hwM' (by omega)⟩
      · exact absurd hA ((F.bip _ _ hxy').1 hA')
      · exact absurd hA' ((F.bip _ _ hxy).1 hA)
      · exact ⟨inj hw hw' hwM hwM' (by omega), rfl⟩
  · intro x hx y hy hA hxy hH
    exact (h.edge (hS.1 hx) (hS.1 hy) hA hxy hH).2.1

end

end LittleGrasshopper.Gracious.Frame
