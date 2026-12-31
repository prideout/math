/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Swap
import GracefulSliding.Crossing

/-!
# Moving edges in forests that are almost stars

`Forest N D p` says that the edges with lengths in `D` form a forest on `[0, N]`. If it contains
almost all short spokes and is not connected, then two of its spokes can be moved so that a given
length `d` has a position between two different trees.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

/-- The edges with lengths in `D` form a forest on `[0, N]`. -/
abbrev Forest (N : ℕ) (D : Finset ℕ) (p : ℕ → ℕ) : Prop := Rooted N (Set.Iic N) D p

variable {N : ℕ} {D : Finset ℕ} {p : ℕ → ℕ}

theorem Rooted.forest {W : Set ℕ} (h : Rooted N W D p) : Forest N D p :=
  ⟨h.bound, h.indep, fun _ hx ↦ mem_sup_right (δ_mem_Lab hx)⟩

theorem Forest.subset (h : Forest N D p) {D' : Finset ℕ} (hD : D' ⊆ D) : Forest N D' p :=
  ⟨fun d hd ↦ h.bound d (hD hd), h.indep.mono (by exact_mod_cast hD),
    fun _ hx ↦ mem_sup_right (δ_mem_Lab hx)⟩

/-- Move one edge. -/
theorem Forest.move (h : Forest N D p) {d q : ℕ} (hd : d ∈ D) (hq : q + d ≤ N)
    (hn : ¬ Join (Sp (D.erase d : Finset ℕ) p) (q + d) q) :
    Forest N D (Function.update p d q) := by
  have := Rooted.insert (h.subset (erase_subset d D)) (notMem_erase d D) (h.bound d hd).1 hq hn
  rwa [insert_erase hd] at this

theorem Sp_update_le {d q : ℕ} :
    Sp D (Function.update p d q) ≤ Sp (D.erase d : Finset ℕ) p ⊔ span ℚ {vec d q} := by
  refine Sp_le fun e he ↦ ?_
  by_cases hed : e = d
  · subst hed; rw [Function.update_self]; exact mem_sup_right (mem_span_singleton_self _)
  · rw [Function.update_of_ne hed]
    exact mem_sup_left (vec_mem_Sp (by simpa [hed] using he))

theorem Sp_erase_le {d q : ℕ} : Sp (D.erase d : Finset ℕ) p ≤ Sp D (Function.update p d q) := by
  refine Sp_le fun e he ↦ ?_
  have he' := mem_erase.1 (mem_coe.1 he)
  have := vec_mem_Sp (p := Function.update p d q) (D := (D : Set ℕ)) (mem_coe.2 he'.2)
  rwa [Function.update_of_ne he'.1] at this

/-- `N` independent edges form a tree. -/
theorem Forest.tree {T : ℕ → ℕ} (h : Forest N (Icc 1 N) T) : Tree N T := by
  obtain ⟨R, -, hc, ht⟩ := h.exists_reps fun _ h ↦ h
  have hR : #R = 1 := by rw [Nat.card_Icc] at hc; omega
  obtain ⟨r, rfl⟩ := card_eq_one.1 hR
  have hj : ∀ x ≤ N, Join (Sp (Icc 1 N : Finset ℕ) T) x r := fun x hx ↦ by
    obtain ⟨w, hw, h'⟩ := exists_join_of_mem (graphic_Sp _ _) (ht x hx)
    have : w = r := by simpa using hw
    exact this ▸ h'
  exact tree_of_join (fun d h1 hd ↦ (h.bound d (by simp; omega)).2) fun x hx ↦
    (hj x hx).trans (hj 0 (Nat.zero_le _)).symm

/-- A forest with too few edges is not connected. -/
theorem exists_not_join (hD : #D < N) : ∃ x, 1 ≤ x ∧ x ≤ N ∧ ¬ Join (Sp D p) x 0 := by
  by_contra! hc
  have := card_le_of_star (D := D) (p := p) (Y := Icc 1 N) (a := 0) (by simp)
    fun y hy ↦ hc y (mem_Icc.1 hy).1 (mem_Icc.1 hy).2
  rw [Nat.card_Icc] at this
  omega

/-- A forest without an edge of length 1 can be completed. -/
theorem Forest.exists_unit (hN : 1 ≤ N) (h : Forest N (Icc 2 N) p) :
    ∃ T, Tree N T ∧ ∀ e ∈ Icc 2 N, T e = p e := by
  have h1 : ∃ x, x + 1 ≤ N ∧ ¬ Join (Sp (Icc 2 N : Finset ℕ) p) (x + 1) x := by
    by_contra! hc
    obtain ⟨x, -, hx, hx'⟩ := exists_not_join (D := Icc 2 N) (p := p) (N := N)
      (by rw [Nat.card_Icc]; omega)
    refine hx' ?_
    clear hx'
    induction x with
    | zero => exact .refl 0
    | succ x ih => exact (hc x hx).trans (ih (by omega))
  obtain ⟨x, hx, hx'⟩ := h1
  refine ⟨Function.update p 1 x, ?_, fun e he ↦ Function.update_of_ne (by simp at he; omega) _ _⟩
  have h2 := Rooted.insert h (d := 1) (by simp) le_rfl hx hx'
  have h3 : insert 1 (Icc 2 N) = Icc 1 N := by ext e; simp; omega
  rw [h3] at h2
  exact Forest.tree h2

/-- Move one edge of a tree, and the edge of length 1 if necessary. -/
theorem Tree.exists_move {T : ℕ → ℕ} (h : Tree N T) {d q : ℕ} (hd : 2 ≤ d) (hq : q + d ≤ N)
    (hn : ¬ Join (Sp ((Icc 2 N).erase d : Finset ℕ) T) (q + d) q) :
    ∃ T', Tree N T' ∧ T' d = q ∧ ∀ e ∈ Icc 2 N, e ≠ d → T' e = T e := by
  have h1 : Forest N (Icc 2 N) T := (Rooted.forest h).subset (Icc_subset_Icc (by omega) le_rfl)
  have hdN : d ∈ Icc 2 N := by simp; omega
  obtain ⟨T', t, h2⟩ := (h1.move hdN hq hn).exists_unit (by omega)
  refine ⟨T', t, ?_, fun e he hed ↦ ?_⟩
  · rw [h2 d hdN, Function.update_self]
  · rw [h2 e he, Function.update_of_ne hed]

/-! ### Isolating the branch of a spoke -/

/-- All lengths in `[2, c)` outside `E` are lengths of spokes. -/
def Spokes (c : ℕ) (D E : Finset ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ j, 2 ≤ j → j < c → j ∉ E → j ∈ D ∧ p j = 0

/-- The spoke `j` can be moved so that it joins `z` to the label `s`, and the spoke `i` can be moved
to `{j, j + i}`. -/
structure Movable (c : ℕ) (E : Finset ℕ) (z i j q s : ℕ) : Prop where
  j2 : 2 ≤ j
  jc : j < c
  jE : j ∉ E
  s2 : 2 ≤ s
  sc : s < c
  sE : s ∉ E
  sj : s ≠ j
  hq : (q = z ∧ s = z + j) ∨ (q = s ∧ z = s + j)
  i2 : 2 ≤ i
  iE : i ∉ E
  ij : i ≠ j
  jic : j + i < c
  jiE : j + i ∉ E

variable {c z i j q s : ℕ} {E : Finset ℕ}

theorem spoke_join (hs : Spokes c D E p) (h2 : 2 ≤ s) (hc : s < c) (hE : s ∉ E) {d : ℕ}
    (hd : s ≠ d) : Join (Sp (D.erase d : Finset ℕ) p) s 0 := by
  obtain ⟨h1, h0⟩ := hs s h2 hc hE
  exact join_spoke (by simp [h1, hd]) h0

theorem span_eq_of_hq {L : Submodule ℚ V} (hq : (q = z ∧ s = z + j) ∨ (q = s ∧ z = s + j)) :
    Join L (q + j) q ↔ Join L z s := by
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact join_comm
  · rfl

theorem Movable.first (hm : Movable c E z i j q s) (hs : Spokes c D E p) (h : Forest N D p)
    (hc : 2 * c ≤ N) (hz : z ≤ c) (hz0 : ¬ Join (Sp D p) z 0) :
    Forest N D (Function.update p j q) ∧ ¬ Join (Sp D (Function.update p j q)) j 0 := by
  have hjD := hs j hm.j2 hm.jc hm.jE
  have hle : Sp (D.erase j : Finset ℕ) p ≤ Sp D p := Sp_mono (by simp)
  have hs0 := spoke_join hs hm.s2 hm.sc hm.sE hm.sj
  have hzs : ¬ Join (Sp (D.erase j : Finset ℕ) p) z s := fun h' ↦ hz0 ((h'.trans hs0).mono hle)
  have hj0 : Join (Sp D p) j 0 := join_spoke (by simpa using hjD.1) hjD.2
  have hj0' : ¬ Join (Sp (D.erase j : Finset ℕ) p) j 0 := by
    have := h.not_mem_erase hjD.1
    rwa [hjD.2, zero_add] at this
  refine ⟨h.move hjD.1 ?_ (by rwa [span_eq_of_hq hm.hq]), fun h' ↦ ?_⟩
  · have := hm.jc; have := hm.sc; have := hm.hq; omega
  · have h1 : Join (Sp (D.erase j : Finset ℕ) p ⊔ span ℚ {δ z - δ s}) j 0 := by
      refine h'.mono (Sp_update_le.trans (sup_le le_sup_left ?_))
      rw [span_le, Set.singleton_subset_iff]
      exact (span_eq_of_hq hm.hq).2 (mem_sup_right (mem_span_singleton_self _))
    rcases join_sup_pair (graphic_Sp _ _) h1 with h | h | h
    · exact hj0' h
    · exact hz0 ((h.1.mono hle).symm.trans hj0)
    · exact hz0 (h.2.mono hle)

theorem Movable.second (hm : Movable c E z i j q s) (hs : Spokes c D E p) (h : Forest N D p)
    (hc : 2 * c ≤ N) (hz : z ≤ c) (hz0 : ¬ Join (Sp D p) z 0) :
    ¬ Join (Sp (D.erase i : Finset ℕ) (Function.update p j q)) (j + i) j := by
  obtain ⟨-, h2⟩ := hm.first hs h hc hz hz0
  have hi := hm.i2
  have hs' := hs (j + i) (by omega) hm.jic hm.jiE
  have h3 : Join (Sp (D.erase i : Finset ℕ) (Function.update p j q)) (j + i) 0 :=
    join_spoke (by simp [hs'.1]; have := hm.j2; omega)
      (by rw [Function.update_of_ne (by omega)]; exact hs'.2)
  intro h'
  exact h2 ((h'.symm.trans h3).mono (Sp_mono (by simp)))

/-- Choose the spokes to move, and the position of the edge of length `d`. -/
theorem exists_isolate (R : ℕ) : ∃ M, ∀ c ≥ M, ∀ N ≥ 2 * c,
    ∀ (D E : Finset ℕ) (p : ℕ → ℕ) (z d : ℕ),
    #E ≤ R → Forest N D p → Spokes c D E p → z ≤ c → ¬ Join (Sp D p) z 0 → 2 ≤ d → d < c →
    ∃ i j q s x, Movable c E z i j q s ∧ x + d ≤ N ∧
      ¬ Join (Sp D (Function.update (Function.update p j q) i j)) (x + d) x := by
  classical
  refine ⟨20 * R + 100, fun c hcM N hN D E p z d hE h hs hz hz0 hd hdc ↦ ?_⟩
  -- the spoke `j`
  have hj : ∃ j q s, 2 ≤ j ∧ j ≤ 2 * R + 5 ∧ j ∉ E ∧ 2 ≤ s ∧ s < c ∧ s ∉ E ∧ s ≠ j ∧
      ((q = z ∧ s = z + j) ∨ (q = s ∧ z = s + j)) := by
    by_cases hzc : 2 * z ≤ c
    · obtain ⟨j, hj, hjb⟩ := exists_mem_notMem_of_card_lt_card
        (s := E ∪ E.image (· - z)) (t := Icc 2 (2 * R + 5)) (by
          rw [Nat.card_Icc]
          have := card_union_le E (E.image (· - z))
          have := card_image_le (s := E) (f := (· - z))
          omega)
      rw [mem_union, not_or] at hjb
      rw [mem_Icc] at hj
      have hz1 : z ≠ 0 := by rintro rfl; exact hz0 (.refl 0)
      refine ⟨j, z, z + j, hj.1, hj.2, hjb.1, by omega, by omega, fun h' ↦ hjb.2 ?_, by omega,
        .inl ⟨rfl, rfl⟩⟩
      exact mem_image.2 ⟨z + j, h', by simp⟩
    · obtain ⟨j, hj, hjb⟩ := exists_mem_notMem_of_card_lt_card
        (s := insert (z / 2) (E ∪ E.image (z - ·))) (t := Icc 2 (2 * R + 5)) (by
          rw [Nat.card_Icc]
          have := card_insert_le (z / 2) (E ∪ E.image (z - ·))
          have := card_union_le E (E.image (z - ·))
          have := card_image_le (s := E) (f := (z - ·))
          omega)
      rw [mem_insert, mem_union, not_or, not_or] at hjb
      rw [mem_Icc] at hj
      refine ⟨j, z - j, z - j, hj.1, hj.2, hjb.2.1, by omega, by omega, fun h' ↦ hjb.2.2 ?_,
        by omega, .inr ⟨rfl, by omega⟩⟩
      exact mem_image.2 ⟨z - j, h', by omega⟩
  obtain ⟨j, q, s, hj2, hjR, hjE, hs2, hsc, hsE, hsj, hq⟩ := hj
  set p₁ := Function.update p j q with hp₁
  -- the candidates for `i`
  set P : Finset ℕ := (Icc 2 (c - 1 - j)).filter fun i ↦ i ∉ E ∧ j + i ∉ E ∧ i ≠ j with hP
  have hPm : ∀ i ∈ P, Movable c E z i j q s := by
    intro i hi
    obtain ⟨h1, h2, h3, h4⟩ := mem_filter.1 hi
    rw [mem_Icc] at h1
    exact ⟨hj2, by omega, hjE, hs2, hsc, hsE, hsj, hq, h1.1, h2, h4, by omega, h3⟩
  have hPc : c ≤ #P + j + 2 * R + 3 := by
    have h1 : Icc 2 (c - 1 - j) ⊆ P ∪ (insert j (E ∪ E.image (· - j))) := by
      intro i hi
      by_cases hiP : i ∈ P
      · exact mem_union_left _ hiP
      refine mem_union_right _ ?_
      rw [hP, mem_filter, not_and] at hiP
      have := hiP hi
      by_cases h1 : i ∈ E
      · simp [h1]
      by_cases h2 : j + i ∈ E
      · exact mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨j + i, h2, by simp⟩))
      · have : i = j := by by_contra h3; exact this ⟨h1, h2, h3⟩
        simp [this]
    have h2 := card_le_card h1
    rw [Nat.card_Icc] at h2
    have := card_union_le P (insert j (E ∪ E.image (· - j)))
    have := card_insert_le j (E ∪ E.image (· - j))
    have := card_union_le E (E.image (· - j))
    have := card_image_le (s := E) (f := (· - j))
    omega
  have hPspoke : ∀ i ∈ P, i ∈ D ∧ p₁ i = 0 := by
    intro i hi
    have hm := hPm i hi
    have := hs i hm.i2 (by have := hm.jic; omega) hm.iE
    exact ⟨this.1, by rw [hp₁, Function.update_of_ne hm.ij]; exact this.2⟩
  obtain ⟨i₀, hi₀⟩ : P.Nonempty := card_pos.1 (by omega)
  obtain ⟨hf₁, hj0⟩ : Forest N D p₁ ∧ ¬ Join (Sp D p₁) j 0 := (hPm i₀ hi₀).first hs h hN hz hz0
  -- different spokes have different branches
  have hdis₀ : ∀ i ∈ P, ¬ Join (Sp (D \ P : Finset ℕ) p₁) i 0 := by
    intro i hi h'
    have h1 := hf₁.not_mem_erase (hPspoke i hi).1
    rw [(hPspoke i hi).2, zero_add] at h1
    refine h1 (h'.mono (Sp_mono ?_))
    intro g hg
    rw [mem_coe, mem_sdiff] at hg
    rw [mem_coe, mem_erase]
    exact ⟨by rintro rfl; exact hg.2 hi, hg.1⟩
  have hdis : ∀ i ∈ P, ∀ i' ∈ P, Join (Sp (D \ P : Finset ℕ) p₁) i i' → i = i' := by
    intro i hi i' hi' h'
    by_contra hne
    have h1 := hf₁.not_mem_erase (hPspoke i hi).1
    rw [(hPspoke i hi).2, zero_add] at h1
    refine h1 ((h'.mono (Sp_mono ?_)).trans (join_spoke ?_ (hPspoke i' hi').2))
    · intro g hg
      rw [mem_coe, mem_sdiff] at hg
      rw [mem_coe, mem_erase]
      exact ⟨by rintro rfl; exact hg.2 hi, hg.1⟩
    · rw [mem_coe, mem_erase]; exact ⟨fun h ↦ hne h.symm, (hPspoke i' hi').1⟩
  -- leave out the branch that contains the edge of length `d`
  set Q := P.filter fun i ↦ ¬ Join (Sp (D \ P : Finset ℕ) p₁) (p₁ d) i with hQ
  have hQc : #P ≤ #Q + 1 := by
    have h1 : #Q + #(P.filter fun i ↦ ¬ ¬ Join (Sp (D \ P : Finset ℕ) p₁) (p₁ d) i) = #P :=
      card_filter_add_card_filter_not _
    have h2 : #(P.filter fun i ↦ ¬ ¬ Join (Sp (D \ P : Finset ℕ) p₁) (p₁ d) i) ≤ 1 := by
      refine card_le_one.2 fun a ha b hb ↦ ?_
      rw [mem_filter, not_not] at ha hb
      exact hdis a ha.1 b hb.1 (ha.2.symm.trans hb.2)
    omega
  obtain ⟨i, hi, x, hx, hcr⟩ := exists_crossing (N := N) (d := d) (D := D \ P) (p := p₁) (S := Q)
    (by omega) (by omega) (fun g hg ↦ hf₁.bound g (mem_sdiff.1 hg).1)
    (fun i hi ↦ by have := mem_Icc.1 (mem_filter.1 (mem_filter.1 hi).1).1; omega)
    (fun i hi i' hi' ↦ hdis i (mem_filter.1 hi).1 i' (mem_filter.1 hi').1)
    (fun i hi ↦ (mem_filter.1 hi).2) (by omega)
  have hiP := (mem_filter.1 hi).1
  have hm := hPm i hiP
  refine ⟨i, j, q, s, x, hm, hx, ?_⟩
  -- the branch of `i` is a tree of its own
  set L := Sp (D \ P : Finset ℕ) p₁ with hL
  have hLle : L ≤ Sp D p₁ := Sp_mono (by simp)
  have hi0 : Join (Sp D p₁) i 0 := join_spoke (by simpa using (hPspoke i hiP).1) (hPspoke i hiP).2
  have n0 : ¬ Join L i 0 := hdis₀ i hiP
  have nj : ¬ Join L i j := fun h' ↦ hj0 ((h'.mono hLle).symm.trans hi0)
  have nji : ¬ Join L i (j + i) := by
    intro h'
    by_cases hjP : j + i ∈ P
    · have := hdis i hiP _ hjP h'; omega
    · have hs' := hs (j + i) (by have := hm.i2; omega) hm.jic hm.jiE
      refine n0 (h'.trans (join_spoke (by simp [hs'.1, hjP]) ?_))
      rw [hp₁, Function.update_of_ne (by have := hm.i2; omega)]; exact hs'.2
  have hker : Sp D (Function.update p₁ i j) ≤ LinearMap.ker (ind (Join L i)) := by
    refine Sp_le fun g hg ↦ ?_
    by_cases hgi : g = i
    · subst hgi
      rw [Function.update_self]
      exact pair_le_ker (iff_of_false nji nj) (mem_span_singleton_self _)
    rw [Function.update_of_ne hgi]
    by_cases hgP : g ∈ P
    · rw [(hPspoke g hgP).2]
      refine pair_le_ker (iff_of_false ?_ n0) (mem_span_singleton_self _)
      rw [zero_add]; exact fun h' ↦ hgi (hdis i hiP g hgP h').symm
    · exact le_ker_ind (graphic_Sp _ _) i (vec_mem_Sp (by simpa using ⟨hg, hgP⟩))
  rw [join_comm (x := x), join_comm (x := x + d)] at hcr
  by_cases hxi : Join L i x
  · exact fun h' ↦ not_join_of_ind hker hxi (fun h'' ↦ hcr (iff_of_true hxi h'')) h'.symm
  · by_cases hxd : Join L i (x + d)
    · exact not_join_of_ind hker hxd hxi
    · exact absurd (iff_of_false hxi hxd) hcr

end LittleGrasshopper.Sliding
