/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Compare
import GracefulSliding.ValueZero

/-!
# The omission theorem

States with a bounded number of missing long lengths have a value, too: the value of any repair.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

variable {c N k b : ℕ} {D : Finset ℕ} {p p' : ℕ → ℕ}

/-- `x` is the value of a repair. -/
def RepairClass (c N : ℕ) (v : Pos → Cls N) (F : Pos) (x : Cls N) : Prop :=
  ∃ X t a l g q, #X ≤ 4 ∧ Repair c N F.1 F.2 X t a l g q ∧ x = v (fix F.1 F.2 t a l g q)

theorem Repair.compare {b' : ℕ} {v : Pos → Cls N} (hv : Val c N k b' v) (hb : b + 4 ≤ b')
    (hs : St c N (k + 1) b (D, p)) (hcN : 2 * c ≤ N) (hc : 6 * b + 100 ≤ c) {X X' : Finset ℕ}
    {t a l q t' a' l' q' : ℕ} {g g' : ℕ → ℕ} (hX : #X ≤ 4) (hX' : #X' ≤ 6)
    (h : Repair c N D p X t a l g q) (h' : Repair c N D p X' t' a' l' g' q')
    (hne : ¬ Join (Sp D p) a a')
    (ind : ¬ Join (Sp D p ⊔ span ℚ {δ (q + g l) - δ q}) (q' + g' l') q') :
    v (fix D p t a l g q) = v (fix D p t' a' l' g' q') := by
  classical
  set Y := (X ∪ X') ∪ {0, a, a', q, q', q + g l, q' + g' l'} with hY
  have hYc : #Y ≤ 17 := by
    refine (card_union_le _ _).trans (add_le_add (b := 10) (d := 7)
      ((card_union_le _ _).trans (by omega)) ?_)
    repeat refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  obtain ⟨J, hJ, -, hJ2⟩ := exists_cont hs (by omega) h.ac Y ∅ (by simp; omega)
  obtain ⟨J', hJ', hJL, -⟩ := exists_cont hs (by omega) h'.ac Y
    {J 0, J 1, a + J 0 - a', a + J 1 - a'} (by
      have : #({J 0, J 1, a + J 0 - a', a + J 1 - a'} : Finset ℕ) ≤ 4 := card_le_four
      omega)
  have h1 : ∀ j, J' j ≠ J 0 ∧ J' j ≠ J 1 ∧ J' j ≠ a + J 0 - a' ∧ J' j ≠ a + J 1 - a' := by
    intro j; have := hJL j; simpa [not_or] using this
  refine Two.fix_eq_fix (Y := Y) (J := J) (J' := J') ⟨hs, hcN, by omega, h, h', hne, ind, hJ, hJ',
    fun i j hij ↦ ?_, fun i j hij ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ hv hb
  · obtain ⟨h2, h3, -, -⟩ := h1 j
    rcases hJ2 i with h4 | h4
    exacts [h2 (hij.symm.trans h4), h3 (hij.symm.trans h4)]
  · obtain ⟨-, -, h2, h3⟩ := h1 j
    rcases hJ2 i with h4 | h4
    · rw [h4] at hij; omega
    · rw [h4] at hij; omega
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left
  all_goals simp [hY]

/-- The value of a repair does not depend on the repair. -/
theorem RepairClass.unique {b' : ℕ} {v : Pos → Cls N} (hv : Val c N k b' v) (hb : b + 4 ≤ b')
    {F : Pos} (hs : St c N (k + 1) b F) (hcN : 2 * c ≤ N) (hc : 6 * b + 100 ≤ c) {x y : Cls N}
    (hx : RepairClass c N v F x) (hy : RepairClass c N v F y) : x = y := by
  classical
  obtain ⟨D, p⟩ := F
  obtain ⟨X, t, a, l, g, q, hX, h, rfl⟩ := hx
  obtain ⟨X', t', a', l', g', q', hX', h', rfl⟩ := hy
  dsimp only at h h' ⊢
  -- a third repair
  set X₀ : Finset ℕ := {a, a', q, q + g l, q', q' + g' l'} with hX₀
  have hX₀c : #X₀ ≤ 6 := card_le_six
  obtain ⟨a₀, l₀, g₀, q₀, h₀, hoff⟩ :=
    exists_repair hs hcN h.tD h.tc h.tN X₀ (by omega)
  have key : ∀ u w : ℕ, u ∈ X₀ → w ∈ X₀ →
      ¬ Join (Sp D p ⊔ span ℚ {δ u - δ w}) (q₀ + g₀ l₀) q₀ := by
    intro u w hu hw hj
    refine h₀.fin (hj.mono (sup_le_sup le_rfl ?_))
    rw [span_le, Set.singleton_subset_iff]
    have h1 : Join (tie (X₀ : Set ℕ)) u w :=
      (join_tie (mem_coe.2 hu)).trans (join_tie (mem_coe.2 hw)).symm
    exact h1
  rw [h.compare hv hb hs hcN hc hX hX₀c h₀ (fun hj ↦ hoff a (by simp [hX₀]) hj.symm)
      (key _ _ (by simp [hX₀]) (by simp [hX₀])),
    h'.compare hv hb hs hcN hc hX' hX₀c h₀ (fun hj ↦ hoff a' (by simp [hX₀]) hj.symm)
      (key _ _ (by simp [hX₀]) (by simp [hX₀]))]

/-- A repair also works after a move that does not touch it. -/
theorem Repair.transfer {D' : Finset ℕ} {X : Finset ℕ} {t a l q d : ℕ} {g : ℕ → ℕ}
    (h : Repair c N D p X t a l g q) (hoff : ∀ x ∈ X, ¬ Join (Sp D p) a x) (htD : t ∉ D')
    (he : D.erase d = D'.erase d) (hp : ∀ e ∈ D.erase d, p e = p' e)
    (h1 : d ∈ D → p d + d ∈ X ∧ p d ∈ X) (h2 : d ∈ D' → p' d + d ∈ X ∧ p' d ∈ X) :
    Repair c N D' p' X t a l g q := by
  classical
  set K := Sp (D.erase d : Finset ℕ) p with hK
  have hK' : K = Sp (D'.erase d : Finset ℕ) p' := by
    rw [hK, Sp_congr (p' := p') fun e h ↦ hp e (mem_coe.1 h), he]
  have hKg : Graphic K := graphic_Sp _ _
  have hKD : K ≤ Sp D p := Sp_mono (by simp)
  have hKD' : K ≤ Sp D' p' := hK' ▸ Sp_mono (by simp)
  have up : ∀ (E : Finset ℕ) (r : ℕ → ℕ), K = Sp (E.erase d : Finset ℕ) r →
      (d ∈ E → r d + d ∈ X ∧ r d ∈ X) → Sp E r ≤ K ⊔ tie X := by
    intro E r hE hX
    refine Sp_le fun e heE ↦ ?_
    by_cases hed : e = d
    · subst hed
      obtain ⟨h3, h4⟩ := hX (mem_coe.1 heE)
      exact mem_sup_right ((join_tie (mem_coe.2 h3)).trans (join_tie (mem_coe.2 h4)).symm)
    · rw [hE]; exact mem_sup_left (vec_mem_Sp (by simpa [hed] using heE))
  have hL : Sp D p ⊔ tie X = Sp D' p' ⊔ tie X := by
    apply le_antisymm
    · exact sup_le ((up D p rfl h1).trans (sup_le_sup hKD' le_rfl)) le_sup_right
    · exact sup_le ((up D' p' hK' h2).trans (sup_le_sup hKD le_rfl)) le_sup_right
  -- the tree of `a` is not affected
  have ha0 : ¬ Join (Sp D p) a 0 := h.alone.not_join (Nat.zero_le _) (by have := h.a1; omega)
  have back : ∀ (E : Finset ℕ) (r : ℕ → ℕ), K = Sp (E.erase d : Finset ℕ) r →
      (d ∈ E → r d + d ∈ X ∧ r d ∈ X) → ∀ u, Join (Sp E r) u a → Join K u a := by
    intro E r hE hX u hu
    refine (join_sup_tie (X := X) hKg (fun h3 ↦ ha0 (h3.mono hKD))
      (fun x hx h3 ↦ hoff x (by simpa using hx) (h3.mono hKD)) (hu.mono (up E r hE hX)).symm).symm
  have htr : tr D' p' a = tr D p a := by
    ext e
    rw [mem_tr, mem_tr]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 := back D' p' hK' h2 _ h4
      have hed : e ≠ d := by
        rintro rfl; exact hoff _ (h2 h3).2 (h5.mono hKD).symm
      have h6 : e ∈ D.erase d := by rw [he]; exact mem_erase.2 ⟨hed, h3⟩
      rw [← hp e h6] at h5
      exact ⟨mem_of_mem_erase h6, h5.mono hKD⟩
    · rintro ⟨h3, h4⟩
      have h5 := back D p rfl h1 _ h4
      have hed : e ≠ d := by rintro rfl; exact hoff _ (h1 h3).2 h4.symm
      have h6 : e ∈ D.erase d := mem_erase.2 ⟨hed, h3⟩
      rw [hp e h6] at h5
      rw [he] at h6
      exact ⟨mem_of_mem_erase h6, h5.mono hKD'⟩
  refine ⟨h.g0, htD, h.tc, h.tN, h.a1, h.ac, fun w hw hj ↦ ?_, ?_, ?_, h.hq, ?_⟩
  · exact h.alone w hw ((back D' p' hK' h2 w hj).mono hKD)
  · rw [htr]
    refine h.loc.congr fun e he' ↦ hp e (mem_erase.2 ⟨?_, (mem_tr.1 he').1⟩)
    rintro rfl
    have h3 := mem_tr.1 he'
    exact hoff _ (h1 h3.1).2 h3.2.symm
  · rw [← hL]; exact h.per
  · rw [← hL]; exact h.fin

theorem missing_eq {D D' : Finset ℕ} {d : ℕ} (he : D.erase d = D'.erase d)
    (hc : #(Icc c N \ D) = #(Icc c N \ D')) : Icc c N \ D = Icc c N \ D' := by
  classical
  have key : ∀ E E' : Finset ℕ, E.erase d = E'.erase d → d ∈ E → d ∉ E' →
      #(Icc c N \ E) = #(Icc c N \ E') → Icc c N \ E = Icc c N \ E' := by
    intro E E' he hE hE' hc
    refine eq_of_subset_of_card_le (fun e h ↦ ?_) hc.ge
    rw [mem_sdiff] at h ⊢
    refine ⟨h.1, fun h1 ↦ h.2 ?_⟩
    have h2 : e ≠ d := by rintro rfl; exact hE' h1
    exact mem_of_mem_erase (he ▸ mem_erase.2 ⟨h2, h1⟩ : e ∈ E.erase d)
  by_cases hd : d ∈ D <;> by_cases hd' : d ∈ D'
  · rw [← insert_erase hd, he, insert_erase hd']
  · exact key D D' he hd hd' hc
  · exact (key D' D he.symm hd' hd hc.symm).symm
  · rw [← erase_eq_of_notMem hd, he, erase_eq_of_notMem hd']

/-- One more missing length. -/
theorem exists_val_succ {b' : ℕ} {v : Pos → Cls N} (hv : Val c N k b' v) (hb : b + 4 ≤ b')
    (hcN : 2 * c ≤ N) (hc : 6 * b + 100 ≤ c) : ∃ w, Val c N (k + 1) b w := by
  classical
  set w : Pos → Cls N := fun F ↦ if #(Icc c N \ F.1) ≤ k then v F else
    if h : ∃ x, RepairClass c N v F x then h.choose else v F with hw
  have w1 : ∀ F, #(Icc c N \ F.1) ≤ k → w F = v F := fun F hF ↦ ite_eq_left hF
  have w2 : ∀ F x, St c N (k + 1) b F → ¬ #(Icc c N \ F.1) ≤ k → RepairClass c N v F x →
      w F = x := by
    intro F x hs hF hx
    have h : ∃ x, RepairClass c N v F x := ⟨x, hx⟩
    have h1 : w F = h.choose := by rw [hw]; dsimp only; rw [ite_eq_right hF, dite_eq_left h]
    rw [h1]
    exact h.choose_spec.unique hv hb hs hcN hc hx
  have low : ∀ F, St c N (k + 1) b F → #(Icc c N \ F.1) ≤ k → St c N k b F := fun F hs hF ↦
    ⟨hs.sub, hs.rooted, hF, hs.short, hs.frozen⟩
  -- the case where the numbers of missing lengths differ
  have mixed : ∀ F F', St c N (k + 1) b F → St c N (k + 1) b F' → Adj F F' →
      ¬ #(Icc c N \ F.1) ≤ k → #(Icc c N \ F'.1) ≤ k → w F = w F' := by
    rintro ⟨D, p⟩ ⟨D', p'⟩ hs hs' ⟨d, he, hp⟩ hF hF'
    dsimp only at he hp hF hF'
    have hd' : d ∈ D' := by
      by_contra hd'
      refine hF ((card_le_card fun e h ↦ ?_).trans hF')
      rw [mem_sdiff] at h ⊢
      refine ⟨h.1, fun h1 ↦ h.2 ?_⟩
      rw [erase_eq_of_notMem hd'] at he
      exact mem_of_mem_erase (he ▸ h1 : e ∈ D.erase d)
    have hd : d ∉ D := by
      intro hd
      rw [← insert_erase hd, he, insert_erase hd'] at hF
      exact hF hF'
    have hD' : D' = insert d D := by
      rw [← insert_erase hd', ← he, erase_eq_of_notMem hd]
    rw [erase_eq_of_notMem hd] at hp
    have hdc : c ≤ d := by
      by_contra hdc
      refine hF ((card_le_card fun e h ↦ ?_).trans hF')
      rw [mem_sdiff, mem_Icc] at h
      rw [mem_sdiff, mem_Icc, hD', mem_insert, not_or]
      exact ⟨h.1, by omega, h.2⟩
    have hdN := (mem_Icc.1 (hs'.sub hd')).2
    obtain ⟨a, l, g, q, h, -⟩ := exists_repair hs hcN hd hdc hdN ∅ (by simp; omega)
    have h0 : Repair c N D p ∅ d a 0 (fun _ ↦ d) (p' d) := by
      refine ⟨rfl, hd, hdc, hdN, h.a1, h.ac, h.alone, ⟨h.loc.tree, fun m h1 h2 ↦ by omega,
        fun m m' h1 h2 ↦ by omega, fun i hi ↦ by omega, fun i hi ↦ by omega⟩,
        fun i hi ↦ by omega, (hs'.rooted.bound d hd').2, ?_⟩
      have h1 := hs'.rooted.not_mem_erase hd'
      dsimp only at h1
      rw [← he, erase_eq_of_notMem hd, ← Sp_congr (p := p) fun e h ↦ hp e (mem_coe.1 h)] at h1
      simpa [tie] using h1
    rw [w1 (D', p') hF', w2 (D, p) _ hs hF ⟨∅, d, a, 0, _, _, by simp, h0, rfl⟩]
    refine hv.adj _ _ ((h0.st hs hcN (by omega)).mono le_rfl (by omega))
      ((low _ hs' hF').mono le_rfl (by omega)) ⟨d, by simp [fix, hD'], fun e h1 ↦ ?_⟩
    have h2 := mem_erase.1 h1
    have h3 : e ∈ D := (mem_insert.1 h2.2).resolve_left h2.1
    change inst (fun _ ↦ d) 0 a (p' d) 0 p e = p' e
    rw [inst_self, Function.update_of_ne h2.1]
    exact hp e h3
  refine ⟨w, fun F F' hs hs' ha ↦ ?_, fun T hT h0 ↦ ?_⟩
  · by_cases hF : #(Icc c N \ F.1) ≤ k <;> by_cases hF' : #(Icc c N \ F'.1) ≤ k
    · rw [w1 F hF, w1 F' hF']
      exact hv.adj _ _ ((low F hs hF).mono le_rfl (by omega))
        ((low F' hs' hF').mono le_rfl (by omega)) ha
    · exact (mixed F' F hs' hs ha.symm hF' hF).symm
    · exact mixed F F' hs hs' ha hF hF'
    · obtain ⟨D, p⟩ := F
      obtain ⟨D', p'⟩ := F'
      obtain ⟨d, he, hp⟩ := ha
      have m1 := hs.miss; have m2 := hs'.miss
      dsimp only at he hp hF hF' m1 m2
      have hmis := missing_eq (c := c) (N := N) he (by omega)
      obtain ⟨t, ht⟩ := card_pos.1 (show 0 < #(Icc c N \ D) by omega)
      have ht' := ht
      rw [hmis] at ht'
      rw [mem_sdiff, mem_Icc] at ht ht'
      set X : Finset ℕ := {p d + d, p d, p' d + d, p' d} with hX
      have hXc : #X ≤ 4 := card_le_four
      obtain ⟨a, l, g, q, h, hoff⟩ := exists_repair hs hcN ht.2 ht.1.1 ht.1.2 X (by omega)
      have h' := h.transfer (p' := p') hoff ht'.2 he hp (fun _ ↦ by simp [hX])
        (fun _ ↦ by simp [hX])
      rw [w2 (D, p) _ hs hF ⟨X, t, a, l, g, q, hXc, h, rfl⟩,
        w2 (D', p') _ hs' hF' ⟨X, t, a, l, g, q, hXc, h', rfl⟩]
      refine hv.adj _ _ ((h.st hs hcN (by omega)).mono le_rfl (by omega))
        ((h'.st hs' hcN (by omega)).mono le_rfl (by omega)) ⟨d, ?_, fun e h1 ↦ ?_⟩
      · ext e
        have h2 : e ∈ D.erase d ↔ e ∈ D'.erase d := by rw [he]
        simp only [fix, mem_erase, mem_insert] at h2 ⊢
        tauto
      · have h2 := mem_erase.1 h1
        change inst g l a q 0 p e = inst g l a q 0 p' e
        by_cases h3 : e ∈ D
        · exact inst_congr (hp e (mem_erase.2 ⟨h2.1, h3⟩))
        · obtain rfl : e = t := (mem_insert.1 h2.2).resolve_right h3
          exact inst_congr_mem (mem_gs.2 ⟨0, le_rfl, Nat.zero_le _, h.g0⟩)
  · rw [w1 _ (by simp)]; exact hv.star T hT h0

/-- **The omission theorem**: every state with a bounded number of missing long lengths and a
bounded number of short edges has a value. -/
theorem exists_val (k : ℕ) : ∀ b, ∃ M, ∀ c ≥ M, ∀ N ≥ 2 * c, ∃ v, Val c N k b v := by
  induction k with
  | zero => exact exists_val_zero
  | succ k ih =>
    intro b
    obtain ⟨M, hM⟩ := ih (b + 4)
    refine ⟨max M (6 * b + 100), fun c hc N hN ↦ ?_⟩
    obtain ⟨v, hv⟩ := hM c (by omega) N hN
    exact exists_val_succ hv le_rfl hN (by omega)

end LittleGrasshopper.Sliding
