/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Install
import GracefulSliding.Generic
import GracefulSliding.Path

/-!
# Repairing a missing length

If the length `t` is missing in a state, we put it at a label `a`. This closes a cycle in the tree
of `a`, so we remove an edge from this cycle, put its length at `a` as well, and so on, until some
length has a position between two different trees.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

variable {c N k b : ℕ} {D A : Finset ℕ} {p p' : ℕ → ℕ}

/-- The lengths of the edges in the tree of `a`. -/
def tr (D : Finset ℕ) (p : ℕ → ℕ) (a : ℕ) : Finset ℕ :=
  open scoped Classical in {d ∈ D | Join (Sp D p) (p d) a}

theorem mem_tr {d a : ℕ} : d ∈ tr D p a ↔ d ∈ D ∧ Join (Sp D p) (p d) a := by
  classical exact mem_filter

theorem tr_sub {a : ℕ} : tr D p a ⊆ D := fun _ hd ↦ (mem_tr.1 hd).1

/-- A way to insert the missing length `t`. -/
structure Repair (c N : ℕ) (D : Finset ℕ) (p : ℕ → ℕ) (X : Finset ℕ) (t a l : ℕ) (g : ℕ → ℕ)
    (q : ℕ) : Prop where
  g0 : g 0 = t
  tD : t ∉ D
  tc : c ≤ t
  tN : t ≤ N
  a1 : 1 ≤ a
  ac : 2 * a ≤ c
  alone : Alone c D p a
  loc : Local (tr D p a) p a l g
  per : ∀ i < l, ∀ x, x + g i ≤ N → Join (Sp D p ⊔ tie X) (x + g i) x
  hq : q + g l ≤ N
  fin : ¬ Join (Sp D p ⊔ tie X) (q + g l) q

/-- The repaired state. -/
def fix (D : Finset ℕ) (p : ℕ → ℕ) (t a l : ℕ) (g : ℕ → ℕ) (q : ℕ) : Pos :=
  (insert t D, inst g l a q 0 p)

/-! ### Existence -/

theorem Alone.not_join {a w : ℕ} (h : Alone c D p a) (hw : w ≤ c) (hne : w ≠ a) :
    ¬ Join (Sp D p) a w := fun h' ↦ hne (h w hw h'.symm)

theorem exists_repair (h : St c N k b (D, p)) (hcN : 2 * c ≤ N) {t : ℕ} (htD : t ∉ D) (htc : c ≤ t)
    (htN : t ≤ N) (X : Finset ℕ) (hc : 4 * b + 2 * #X + 20 ≤ c) :
    ∃ a l g q, Repair c N D p X t a l g q ∧ ∀ x ∈ X, ¬ Join (Sp D p) a x := by
  classical
  obtain ⟨a, haA, -, hal, haX⟩ := exists_generic (by omega) h.rooted h.sub h.short X ∅
    (Icc 1 (c / 2)) (fun x hx ↦ by simp at hx ⊢; omega) (by rw [Nat.card_Icc, card_empty]; omega)
  dsimp only at hal haX
  rw [mem_Icc] at haA
  have ha0 : ¬ Join (Sp D p) a 0 := hal.not_join (Nat.zero_le _) (by omega)
  have hKg : Graphic (Sp D p) := graphic_Sp _ _
  set P : ℕ → Prop := fun f ↦ ∃ x, x + f ≤ N ∧ ¬ Join (Sp D p ⊔ tie X) (x + f) x with hP
  set r : ℕ → ℕ → Prop := fun f f' ↦ f' ∈ D ∧
    ¬ Join (Sp (D.erase f' : Finset ℕ) p) (a + f) a with hr
  -- periods stay in the tree of `a`
  have hper : ∀ f, a + f ≤ N → ¬ P f → Join (Sp D p) (a + f) a := by
    intro f hf hPf
    have h1 : Join (Sp D p ⊔ tie X) (a + f) a := by
      by_contra h1; exact hPf ⟨a, hf, h1⟩
    exact (join_sup_tie hKg ha0 (fun x hx ↦ haX x (by simpa using hx)) h1.symm).symm
  -- edges on paths are in the tree of `a`
  have hon : ∀ f f', Join (Sp D p) (a + f) a → r f f' → Join (Sp D p) (p f') a := by
    intro f f' h1 h2
    by_contra h3
    refine h2.2 (join_restrict (fun d hd hda ↦ mem_erase.2 ⟨?_, hd⟩) h1.symm).symm
    rintro rfl; exact h3 hda
  have hfr : ∀ f ∈ D, Join (Sp D p) (p f) a → f ≤ N - c := by
    intro f hf hfa
    by_contra hfN
    have h1 := h.frozen f (by omega) (mem_Icc.1 (h.sub hf)).2
    dsimp only at h1
    rw [h1.2] at hfa
    exact ha0 hfa.symm
  have htN' : t ≤ N - c := by
    by_contra h1; exact htD (h.frozen t (by omega) htN).1
  have hreach : ∃ f, P f ∧ ReflTransGen r t f := by
    by_contra! hcon
    have hall : ∀ f, ReflTransGen r t f → (f = t ∨ f ∈ D) ∧ a + f ≤ N ∧
        Join (Sp D p) (a + f) a := by
      intro f hf
      induction hf with
      | refl => exact ⟨.inl rfl, by omega, hper t (by omega) fun h' ↦ hcon t h' .refl⟩
      | @tail b' f hb hbf ih =>
        have h1 := hfr f hbf.1 (hon b' f ih.2.2 hbf)
        exact ⟨.inr hbf.1, by omega, hper f (by omega) fun h' ↦ hcon f h' (hb.tail hbf)⟩
    set Q : Finset ℕ := {f ∈ insert t D | ReflTransGen r t f} with hQ
    have htQ : t ∈ Q := mem_filter.2 ⟨mem_insert_self _ _, .refl⟩
    have h1 : #(Q.image (a + ·)) ≤ #(Q.erase t) := by
      refine card_le_of_star (p := p) (a := a) (fun h1 ↦ ?_) fun y hy ↦ ?_
      · obtain ⟨f, hf, hfa⟩ := mem_image.1 h1
        have hfa' : a + f = a := hfa
        rcases mem_insert.1 (mem_filter.1 hf).1 with rfl | h2
        · omega
        · have := (mem_Icc.1 (h.sub h2)).1; omega
      · obtain ⟨f, hf, rfl⟩ := mem_image.1 hy
        have hf' := (mem_filter.1 hf).2
        have h2 := mem_span_sdiff (T := ((D \ Q : Finset ℕ) : Set ℕ)) h.rooted.indep
          (hall f hf').2.2 fun d hd ↦ ?_
        · refine (span_mono (Set.image_mono fun d hd ↦ ?_) : _ ≤ Sp (Q.erase t : Finset ℕ) p) h2
          rw [Set.mem_sdiff, mem_coe, mem_coe, mem_sdiff, not_and, not_not] at hd
          exact mem_erase.2 ⟨by rintro rfl; exact htD hd.1, hd.2 hd.1⟩
        · rw [mem_coe, mem_sdiff] at hd
          by_contra h3
          refine hd.2 (mem_filter.2 ⟨mem_insert_of_mem hd.1, hf'.tail ⟨hd.1, fun h4 ↦ h3 ?_⟩⟩)
          have h5 : ((D.erase d : Finset ℕ) : Set ℕ) = (D : Set ℕ) \ {d} := by simp
          unfold Join Sp at h4
          rwa [h5] at h4
    rw [card_image_of_injective _ (add_right_injective a), card_erase_of_mem htQ] at h1
    have := card_pos.2 ⟨t, htQ⟩
    omega
  obtain ⟨f, hf, hrf⟩ := hreach
  obtain ⟨l, g, ⟨h0, hPl, hstep⟩, hnP, -, hshort, hinj⟩ :=
    exists_shortest (S := (· = t)) rfl hf hrf
  have hgD : ∀ m, 1 ≤ m → m ≤ l → g m ∈ D := fun m h1 h2 ↦ by
    have := (hstep (m - 1) (by omega)).1; rwa [Nat.sub_add_cancel h1] at this
  have hga : ∀ m < l, a + g m ≤ N ∧ Join (Sp D p) (a + g m) a := by
    intro m
    induction m with
    | zero => intro hm; rw [h0]; exact ⟨by omega, hper t (by omega) (h0 ▸ hnP 0 hm)⟩
    | succ m ih =>
      intro hm
      have h1 := hfr _ (hgD (m + 1) (by omega) hm.le)
        (hon _ _ (ih (by omega)).2 (hstep m (by omega)))
      exact ⟨by omega, hper _ (by omega) (hnP _ hm)⟩
  have hgt : ∀ m, 1 ≤ m → m ≤ l → g m ∈ tr D p a := fun m h1 h2 ↦ by
    refine mem_tr.2 ⟨hgD m h1 h2, hon (g (m - 1)) _ (hga (m - 1) (by omega)).2 ?_⟩
    have := hstep (m - 1) (by omega); rwa [Nat.sub_add_cancel h1] at this
  have hpath : ∀ i < l, Join (Sp (tr D p a \ gs g (i + 2) l : Finset ℕ) p) (a + g i) a := by
    intro i hi
    have h2 := mem_span_sdiff (T := (gs g (i + 2) l : Set ℕ)) h.rooted.indep (hga i hi).2
      fun d hd ↦ ?_
    · have h3 : Join (Sp (D \ gs g (i + 2) l : Finset ℕ) p) (a + g i) a := by
        unfold Join Sp; rw [coe_sdiff]; exact h2
      refine (join_restrict (fun d hd hda ↦ ?_) h3.symm).symm
      rw [mem_sdiff] at hd ⊢
      exact ⟨mem_tr.2 ⟨hd.1, hda.mono (Sp_mono (by simp))⟩, hd.2⟩
    · obtain ⟨m, h3, h4, rfl⟩ := mem_gs.1 (mem_coe.1 hd)
      have h5 := hshort i m (by omega) h4
      rw [hr] at h5
      have h6 : Join (Sp (D.erase (g m) : Finset ℕ) p) (a + g i) a := by
        by_contra h6; exact h5 ⟨hgD m (by omega) h4, h6⟩
      have h7 : ((D.erase (g m) : Finset ℕ) : Set ℕ) = (D : Set ℕ) \ {g m} := by simp
      unfold Join Sp at h6
      rwa [h7] at h6
  obtain ⟨q, hq, hqn⟩ := hPl
  refine ⟨a, l, g, q, ⟨h0, htD, htc, htN, haA.1, by omega, hal, ⟨fun d hd ↦ ?_, hgt,
    fun m m' _ h2 _ h4 h5 ↦ hinj m m' h2 h4 h5, hpath, fun i hi ↦ ?_⟩, fun i hi x hx ↦ ?_, hq,
    hqn⟩, haX⟩
  · have hd' := mem_tr.1 hd
    refine join_restrict (D := D) (fun e he hea ↦ mem_tr.2 ⟨he, hea.trans hd'.2⟩) hd'.2
  · -- the edge on the path is spanned by the others and the new edge
    refine mem_sup_span_exchange (x := δ (a + g i) - δ a) ?_ fun h1 ↦ ?_
    · refine (Sp_le (L := Sp (tr D p a \ gs g (i + 1) l : Finset ℕ) p ⊔
        span ℚ {vec (g (i + 1)) (p (g (i + 1)))}) fun d hd ↦ ?_) (hpath i hi)
      rw [mem_coe, mem_sdiff, mem_gs] at hd
      by_cases hdg : d = g (i + 1)
      · subst hdg; exact mem_sup_right (mem_span_singleton_self _)
      · refine mem_sup_left (vec_mem_Sp ?_)
        rw [mem_coe, mem_sdiff, mem_gs]
        refine ⟨hd.1, fun ⟨m, h3, h4, h5⟩ ↦ hd.2 ⟨m, ?_, h4, h5⟩⟩
        have : m ≠ i + 1 := by rintro rfl; exact hdg h5.symm
        omega
    · refine (hstep i hi).2 (Join.mono (Sp_mono fun d hd ↦ ?_) h1)
      rw [mem_coe, mem_sdiff, mem_gs] at hd
      refine mem_erase.2 ⟨fun h2 ↦ hd.2 ⟨i + 1, le_rfl, hi, h2.symm⟩, (mem_tr.1 hd.1).1⟩
  · by_contra h1; exact hnP i hi ⟨x, hx, h1⟩

/-! ### The repaired state -/

/-- Put the length `g 0` at `a` and move the chain. -/
theorem rooted_fix {t a l q : ℕ} {g : ℕ → ℕ} (h : Rooted N (Set.Iic c) D p) (hcN : c ≤ N)
    (hl : Local A p a l g) (hA : A ⊆ D) (g0 : g 0 = t) (ht : t ∉ D) (ht1 : 1 ≤ t)
    (ha : ∀ m < l, a + g m ≤ N) (hq : q + g l ≤ N) (he : ¬ Join (Sp D p) (q + g l) q) :
    Rooted N (Set.Iic c) (insert t D) (inst g l a q 0 p) ∧
      Sp D p ≤ Sp (insert t D : Finset ℕ) (inst g l a q 0 p) := by
  classical
  obtain ⟨R, hR, hc, hw⟩ := h.exists_drop hcN {q} (by simp; omega) (by simp)
  rw [card_singleton] at hc
  have hinj : ∀ m < l, g m ≠ g l := by
    intro m hm h1
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exact ht (g0 ▸ h1 ▸ hA (hl.mem l (by omega) le_rfl))
    · have := hl.inj m l hm0 hm.le (by omega) le_rfl h1; omega
  have hmem : ∀ m ≤ l, g m ∈ insert t D := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [g0]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (hA (hl.mem m hm0 hm))
  set P := inst g l a q 0 p with hP
  have h1 : ∀ m < l, Join (Sp (insert t D : Finset ℕ) P) (a + g m) a := fun m hm ↦ by
    have := vec_mem_Sp (p := P) (mem_coe.2 (hmem m hm.le))
    rwa [hP, inst_mid (Nat.zero_le _) hm] at this
  have h2 : Join (Sp (insert t D : Finset ℕ) P) (q + g l) q := by
    have := vec_mem_Sp (p := P) (mem_coe.2 (hmem l le_rfl))
    rwa [hP, inst_last (Nat.zero_le _) fun m _ hm ↦ hinj m hm] at this
  have h3 : ∀ d ∈ D, d ∉ gs g 1 l → vec d (p d) ∈ Sp (insert t D : Finset ℕ) P := by
    intro d hd hdg
    have := vec_mem_Sp (p := P) (mem_coe.2 (mem_insert_of_mem (b := t) hd))
    rwa [hP, inst_other] at this
    rw [mem_gs] at hdg ⊢
    rintro ⟨m, -, h4, h5⟩
    refine hdg ⟨m, Nat.one_le_iff_ne_zero.2 ?_, h4, h5⟩
    rintro rfl; exact ht (g0 ▸ h5 ▸ hd)
  have h4 : Sp A p ≤ Sp (insert t D : Finset ℕ) P := by
    refine hl.le_of_chain le_rfl (Sp_le fun d hd ↦ ?_) fun m _ hm ↦ h1 m hm
    have hd' := mem_sdiff.1 (mem_coe.1 hd)
    exact h3 d (hA hd'.1) hd'.2
  have h5 : Sp D p ≤ Sp (insert t D : Finset ℕ) P := Sp_le fun d hd ↦ by
    by_cases hdg : d ∈ gs g 1 l
    · obtain ⟨m, h6, h7, rfl⟩ := mem_gs.1 hdg
      exact h4 (vec_mem_Sp (hl.mem m h6 h7))
    · exact h3 d hd hdg
  refine ⟨rooted_of_card (R := R) (fun d hd ↦ ?_) hR ?_ ?_, h5⟩
  · rcases mem_insert.1 hd with rfl | hd'
    · refine ⟨ht1, ?_⟩
      by_cases hl0 : l = 0
      · subst hl0; rw [hP, inst_self, ← g0, Function.update_self]; exact hq
      · rw [hP, ← g0, inst_mid le_rfl (by omega)]; exact ha 0 (by omega)
    · exact ⟨(h.bound d hd').1, inst_bound (h.bound d hd').2 ha hq⟩
  · rw [card_insert_of_notMem ht]; omega
  · have h6 : ∀ x ≤ N, ¬ Join (Sp D p) x q →
        δ x ∈ Sp (insert t D : Finset ℕ) P ⊔ Lab (R : Set ℕ) := by
      intro x hx hxq
      obtain ⟨r, hr, h7⟩ := hw x hx (by simpa using hxq)
      exact mem_of_join (mem_coe.2 hr) (h7.mono h5)
    intro x hx
    by_cases hxq : Join (Sp D p) x q
    · have h7 := h6 _ hq he
      have h8 := (hxq.mono h5).trans h2.symm
      have h9 := add_mem (mem_sup_left h8 : _ ∈ Sp (insert t D : Finset ℕ) P ⊔ Lab (R : Set ℕ)) h7
      rwa [sub_add_cancel] at h9
    · exact h6 x hx hxq

theorem fix_le {t a l q : ℕ} {g : ℕ → ℕ} (h : ∀ m < l, Join (Sp D p) (a + g m) a) (g0 : g 0 = t) :
    Sp (insert t D : Finset ℕ) (inst g l a q 0 p) ≤ Sp D p ⊔ span ℚ {δ (q + g l) - δ q} := by
  refine Sp_le fun d hd ↦ ?_
  have h2 : Join (Sp D p ⊔ span ℚ {δ (q + g l) - δ q}) (q + g l) q :=
    mem_sup_right (mem_span_singleton_self _)
  rcases mem_insert.1 (mem_coe.1 hd) with rfl | hd'
  · by_cases hl0 : l = 0
    · subst hl0; rw [inst_self, ← g0, Function.update_self]; exact h2
    · rw [← g0, inst_mid le_rfl (by omega)]; exact (h 0 (by omega)).mono le_sup_left
  · exact inst_mem (mem_sup_left (vec_mem_Sp hd')) (fun m hm ↦ (h m hm).mono le_sup_left) h2

namespace Repair

variable {X : Finset ℕ} {t a l q : ℕ} {g : ℕ → ℕ} (h : Repair c N D p X t a l g q)

include h

theorem join {m : ℕ} (hm : m < l) : Join (Sp D p) (a + g m) a :=
  (h.loc.path m hm).mono (Sp_mono fun _ hd ↦ (mem_tr.1 (mem_sdiff.1 (mem_coe.1 hd)).1).1)

theorem fin' : ¬ Join (Sp D p) (q + g l) q := fun h' ↦ h.fin (h'.mono le_sup_left)

theorem g_le (hs : St c N k b (D, p)) {m : ℕ} (hm : m ≤ l) : g m ≤ N - c := by
  by_contra hcon
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [h.g0] at hcon; exact h.tD (hs.frozen t (by omega) h.tN).1
  · have h1 := mem_tr.1 (h.loc.mem m hm0 hm)
    have h2 := hs.frozen (g m) (by omega) (mem_Icc.1 (hs.sub h1.1)).2
    dsimp only at h2
    rw [h2.2] at h1
    have := h.alone 0 (Nat.zero_le _) h1.2
    have := h.a1; omega

theorem rooted (hs : St c N k b (D, p)) (hcN : 2 * c ≤ N) (hc : 1 ≤ c) :
    Rooted N (Set.Iic c) (insert t D) (inst g l a q 0 p) ∧
      Sp D p ≤ Sp (insert t D : Finset ℕ) (inst g l a q 0 p) :=
  rooted_fix hs.rooted (by omega) h.loc tr_sub h.g0 h.tD (by have := h.tc; omega)
    (fun m hm ↦ by have := h.g_le hs hm.le; have := h.ac; omega) h.hq h.fin'

/-- The repaired state has one missing length less. -/
theorem st (hs : St c N (k + 1) b (D, p)) (hcN : 2 * c ≤ N) (hc : 2 ≤ c) :
    St c N k b (fix D p t a l g q) := by
  have htc := h.tc; have htN := h.tN
  refine ⟨insert_subset (by rw [mem_Icc]; omega) hs.sub, (h.rooted hs hcN (by omega)).1, ?_, ?_,
    fun e h1 h2 ↦ ?_⟩
  · have h1 : Icc c N \ insert t D ⊆ (Icc c N \ D).erase t := by
      intro e he
      rw [mem_sdiff, mem_insert, not_or] at he
      exact mem_erase.2 ⟨he.2.1, mem_sdiff.2 ⟨he.1, he.2.2⟩⟩
    have h2 := card_le_card h1
    rw [card_erase_of_mem (by rw [mem_sdiff, mem_Icc]; exact ⟨⟨htc, htN⟩, h.tD⟩)] at h2
    have := hs.miss
    dsimp only [fix] at this ⊢
    omega
  · have h1 : ({e ∈ insert t D | e < c} : Finset ℕ) ⊆ {e ∈ D | e < c} := by
      intro e he
      rw [mem_filter, mem_insert] at he
      rcases he.1 with rfl | h1
      · omega
      · exact mem_filter.2 ⟨h1, he.2⟩
    exact (card_le_card h1).trans hs.short
  · obtain ⟨h3, h4⟩ := hs.frozen e h1 h2
    refine ⟨mem_insert_of_mem h3, ?_⟩
    change inst g l a q 0 p e = 0
    rw [inst_other]
    · exact h4
    · rw [mem_gs]; rintro ⟨m, -, h5, rfl⟩
      have := h.g_le hs h5; omega

end Repair

end LittleGrasshopper.Sliding
