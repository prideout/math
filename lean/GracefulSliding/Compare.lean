/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Repair

/-!
# Two repairs give the same value
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

variable {c N k b : ℕ} {D : Finset ℕ} {p p' : ℕ → ℕ}

/-! ### Short edges at a label -/

/-- Lengths of short edges that lead from `a` to labels that are alone in their trees, and whose
trees do not contain any label in `Y`. -/
structure Cont (c : ℕ) (D : Finset ℕ) (p : ℕ → ℕ) (a : ℕ) (Y : Finset ℕ) (J : ℕ → ℕ) : Prop where
  two : ∀ i, 2 ≤ J i
  le : ∀ i, a + J i ≤ c
  nD : ∀ i, J i ∉ D
  ne : ∀ i, J i ≠ J (i + 1)
  alone : ∀ i, Alone c D p (a + J i)
  off : ∀ i, ∀ y ∈ Y, ¬ Join (Sp D p) (a + J i) y

theorem exists_contact (h : St c N k b (D, p)) (hcN : c ≤ N) {a : ℕ} (ha : 2 * a ≤ c)
    (Y L : Finset ℕ) (hc : 6 * b + 2 * #Y + 2 * #L + 10 ≤ c) :
    ∃ J, 2 ≤ J ∧ a + J ≤ c ∧ J ∉ D ∧ J ∉ L ∧ Alone c D p (a + J) ∧
      ∀ y ∈ Y, ¬ Join (Sp D p) (a + J) y := by
  classical
  have h1 : #(({e ∈ D | e < c} ∪ L).image (a + ·)) ≤ b + #L :=
    card_image_le.trans ((card_union_le _ _).trans (add_le_add h.short le_rfl))
  obtain ⟨w, hw, hwB, hal, hY⟩ := exists_generic hcN h.rooted h.sub h.short Y
    (insert (a + c) (({e ∈ D | e < c} ∪ L).image (a + ·))) ((Icc 2 (c / 2)).image (a + ·))
    (fun x hx ↦ by
      obtain ⟨J, hJ, rfl⟩ := mem_image.1 hx
      rw [mem_Icc] at hJ; rw [mem_Iic]; omega)
    (by
      rw [card_image_of_injective _ (add_right_injective a), Nat.card_Icc]
      have := card_insert_le (a + c) (({e ∈ D | e < c} ∪ L).image (a + ·))
      omega)
  obtain ⟨J, hJ, rfl⟩ := mem_image.1 hw
  rw [mem_Icc] at hJ
  rw [mem_insert, not_or] at hwB
  have h2 : J ∉ {e ∈ D | e < c} ∪ L := fun h2 ↦ hwB.2 (mem_image_of_mem _ h2)
  rw [mem_union, mem_filter, not_or, not_and] at h2
  exact ⟨J, hJ.1, by omega, fun h3 ↦ h2.1 h3 (by omega), h2.2, hal, hY⟩

theorem exists_cont (h : St c N k b (D, p)) (hcN : c ≤ N) {a : ℕ} (ha : 2 * a ≤ c)
    (Y L : Finset ℕ) (hc : 6 * b + 2 * #Y + 2 * #L + 12 ≤ c) :
    ∃ J, Cont c D p a Y J ∧ (∀ i, J i ∉ L) ∧ ∀ i, J i = J 0 ∨ J i = J 1 := by
  classical
  obtain ⟨J₀, a1, a2, a3, a4, a5, a6⟩ := exists_contact h hcN ha Y L (by omega)
  obtain ⟨J₁, b1, b2, b3, b4, b5, b6⟩ := exists_contact h hcN ha Y (insert J₀ L)
    (by have := card_insert_le J₀ L; omega)
  rw [mem_insert, not_or] at b4
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℕ, ∀ i, J i = if i % 2 = 0 then J₀ else J₁ := ⟨_, fun _ ↦ rfl⟩
  have h0 : ∀ i, J i = J₀ ∨ J i = J₁ := by
    intro i; rw [hJ]; split_ifs <;> simp
  refine ⟨J, ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun i ↦ ?_,
    fun i ↦ ?_⟩
  · rcases h0 i with h | h <;> rw [h] <;> assumption
  · rcases h0 i with h | h <;> rw [h] <;> assumption
  · rcases h0 i with h | h <;> rw [h] <;> assumption
  · rw [hJ, hJ]
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]; exact fun h' ↦ b4.1 h'.symm
    · rw [ite_eq_right (by omega), ite_eq_left (by omega)]; exact b4.1
  · rcases h0 i with h | h <;> rw [h] <;> assumption
  · rcases h0 i with h | h <;> rw [h] <;> assumption
  · rcases h0 i with h | h <;> rw [h]
    exacts [a4, b4.2]
  · have h1 : J 0 = J₀ := by rw [hJ]; simp
    have h2 : J 1 = J₁ := by rw [hJ]; simp
    rw [h1, h2]; exact h0 i

/-! ### More about moved chains -/

section inst

variable {a l q i a' l' q' i' d : ℕ} {g g' : ℕ → ℕ}

theorem inst_congr (h : p d = p' d) : inst g l a q i p d = inst g l a q i p' d := by
  unfold inst; rw [h]

theorem inst_congr_mem (h : d ∈ gs g i l) : inst g l a q i p d = inst g l a q i p' d := by
  obtain ⟨m, h1, h2, rfl⟩ := mem_gs.1 h
  unfold inst
  by_cases h3 : ∃ m', i ≤ m' ∧ m' < l ∧ g m' = g m
  · rw [ite_eq_left h3, ite_eq_left h3]
  · obtain rfl : m = l := by by_contra h4; exact h3 ⟨m, h1, by omega, rfl⟩
    rw [ite_eq_right h3, ite_eq_right h3, ite_eq_left ⟨rfl, h1⟩, ite_eq_left ⟨rfl, h1⟩]

theorem inst_comm (h : Disjoint (gs g i l) (gs g' i' l')) :
    inst g' l' a' q' i' (inst g l a q i p) = inst g l a q i (inst g' l' a' q' i' p) := by
  funext d
  by_cases hd : d ∈ gs g i l
  · rw [inst_other (Finset.disjoint_left.1 h hd)]; exact inst_congr_mem hd
  · rw [inst_other (g := g) hd]; exact inst_congr (inst_other hd)

theorem inst_zero (h : d ≠ g 0) : inst g l a q 0 p d = inst g l a q 1 p d := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [inst_of_lt (Nat.lt_succ_self 0), inst_self, Function.update_of_ne h]
  · rw [inst_succ hl, Function.update_of_ne h]

end inst

/-- Add a short edge, unless the chain is trivial. -/
def ext (l J z : ℕ) (F : Pos) : Pos :=
  if l = 0 then F else (insert J F.1, Function.update F.2 J z)

theorem adj_ext {l J z : ℕ} {F : Pos} : Adj F (ext l J z F) := by
  unfold ext
  split_ifs
  · exact ⟨0, rfl, fun _ _ ↦ rfl⟩
  · exact adj_insert

/-- Two repairs of the same state, that can be compared. -/
structure Two (c N k b : ℕ) (D : Finset ℕ) (p : ℕ → ℕ) (Y X : Finset ℕ) (t a l : ℕ) (g : ℕ → ℕ)
    (q : ℕ) (J : ℕ → ℕ) (X' : Finset ℕ) (t' a' l' : ℕ) (g' : ℕ → ℕ) (q' : ℕ) (J' : ℕ → ℕ) :
    Prop where
  hs : St c N (k + 1) b (D, p)
  hcN : 2 * c ≤ N
  hc : 2 ≤ c
  h : Repair c N D p X t a l g q
  h' : Repair c N D p X' t' a' l' g' q'
  hne : ¬ Join (Sp D p) a a'
  ind : ¬ Join (Sp D p ⊔ span ℚ {δ (q + g l) - δ q}) (q' + g' l') q'
  cont : Cont c D p a Y J
  cont' : Cont c D p a' Y J'
  hJ : ∀ i j, J i ≠ J' j
  hw : ∀ i j, a + J i ≠ a' + J' j
  hX : X ⊆ Y
  hX' : X' ⊆ Y
  y0 : 0 ∈ Y
  ya : a ∈ Y
  ya' : a' ∈ Y
  yq : q ∈ Y
  yq' : q' ∈ Y
  yg : q + g l ∈ Y
  yg' : q' + g' l' ∈ Y

namespace Two

variable {Y X X' : Finset ℕ} {t a l q t' a' l' q' : ℕ} {g J g' J' : ℕ → ℕ}
  (T : Two c N k b D p Y X t a l g q J X' t' a' l' g' q' J')

include T

theorem symm : Two c N k b D p Y X' t' a' l' g' q' J' X t a l g q J :=
  ⟨T.hs, T.hcN, T.hc, T.h', T.h, fun h ↦ T.hne h.symm, fun h ↦ T.ind (pair_exchange h T.h.fin'),
    T.cont', T.cont, fun i j h ↦ T.hJ j i h.symm, fun i j h ↦ T.hw j i h.symm, T.hX', T.hX, T.y0,
    T.ya', T.ya, T.yq', T.yq, T.yg', T.yg⟩

theorem notMem_gs {d : ℕ} (hd : d ∈ tr D p a') : d ∉ gs g 0 l := by
  rw [mem_gs]; rintro ⟨m, -, h1, rfl⟩
  have h2 := mem_tr.1 hd
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [T.h.g0] at h2; exact T.h.tD h2.1
  · exact T.hne ((mem_tr.1 (T.h.loc.mem m hm h1)).2.symm.trans h2.2)

theorem Jlt (i : ℕ) : J i < c := by have := T.cont.le i; have := T.h.a1; omega

theorem contact_per {i : ℕ} (hi : i < l) (j : ℕ) :
    Join (Sp D p) (a + J j) (a + J j + g i) := by
  have h1 := T.cont.off j
  refine join_sup_tie (X := X) (graphic_Sp _ _) (h1 0 T.y0)
    (fun x hx ↦ h1 x (T.hX (by simpa using hx))) (T.h.per i hi _ ?_).symm
  have := T.h.g_le T.hs hi.le; have := T.cont.le j; have := T.hcN; omega

theorem fix_not_join (j : ℕ) {y : ℕ} (hy : ¬ Join (Sp D p) (a' + J' j) y) :
    ¬ Join (Sp (insert t D : Finset ℕ) (inst g l a q 0 p)) (a' + J' j) y := fun h' ↦
  not_join_pair (graphic_Sp _ _) hy (T.cont'.off j _ T.yg) (T.cont'.off j _ T.yq)
    (h'.mono (fix_le (fun _ hm ↦ T.h.join hm) T.h.g0))

/-- The second chain can be installed after the first one. -/
theorem ready : Ready c N k b (insert t D) (tr D p a') (inst g l a q 0 p) a' l' g' q' J' := by
  classical
  have T' := T.symm
  refine ⟨T.h.st T.hs T.hcN T.hc, T.hcN, tr_sub.trans (subset_insert _ _),
    T.h'.loc.congr fun d hd ↦ (inst_other (T.notMem_gs hd)).symm, by have := T.h'.ac; omega,
    fun h' ↦ T.ind (h'.mono (fix_le (fun _ hm ↦ T.h.join hm) T.h.g0)), T.h'.hq,
    fun m hm ↦ T.h'.g_le T.hs hm, fun j ↦ ?_, T.cont'.ne, fun i ↦ T.fix_not_join i ?_⟩
  · refine ⟨T.cont'.two j, T'.Jlt j, ?_, T.cont'.le j, fun i hi ↦ ?_,
      T.fix_not_join j (T.cont'.off j _ T.ya'), T.fix_not_join j (T.cont'.off j _ T.yq'),
      T.fix_not_join j (T.cont'.off j _ T.yg')⟩
    · rw [mem_insert, not_or]
      refine ⟨?_, T.cont'.nD j⟩
      have := T'.Jlt j; have := T.h.tc; omega
    · have h1 := join_restrict (D₀ := tr D p (a' + J' j)) (fun d hd h ↦ mem_tr.2 ⟨hd, h⟩)
        (T'.contact_per hi j)
      have h2 : a' + g' i + J' j = a' + J' j + g' i := by omega
      rw [h2]
      refine h1.symm.mono (Sp_le fun d hd ↦ ?_)
      have hd' := mem_tr.1 (mem_coe.1 hd)
      have h3 : d ∉ gs g 0 l := by
        rw [mem_gs]; rintro ⟨m, -, h3, rfl⟩
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [T.h.g0] at hd'; exact T.h.tD hd'.1
        · exact T.cont'.off j _ T.ya (hd'.2.symm.trans (mem_tr.1 (T.h.loc.mem m hm h3)).2)
      rw [← inst_other (g := g) (l := l) (a := a) (q := q) (i := 0) (p := p) h3]
      refine vec_mem_Sp ?_
      rw [mem_coe, mem_sdiff, mem_insert]
      exact ⟨.inr hd'.1, fun h4 ↦ T.cont'.off j _ T.ya' (hd'.2.symm.trans (mem_tr.1 h4).2)⟩
  · intro h1
    have := (T.cont'.alone i) _ (T.cont'.le (i + 1)) h1.symm
    exact T.cont'.ne i (by omega)

/-- The first repair, followed by the second chain without its first length. -/
def mid (_ : Two c N k b D p Y X t a l g q J X' t' a' l' g' q' J') : Pos :=
  ext l' (J' 1) (a' + g' 0) (insert t D, inst g' l' a' q' 1 (inst g l a q 0 p))

variable {b' : ℕ} {v : Pos → Cls N} (hv : Val c N k b' v) (hb : b + 4 ≤ b')

theorem st_mid : St c N k (b + 1) T.mid := by
  unfold mid ext
  split_ifs with h0
  · subst h0
    rw [inst_of_lt (Nat.lt_succ_self 0)]
    exact (T.h.st T.hs T.hcN T.hc).mono le_rfl (by omega)
  · exact T.ready.st_one le_rfl (by omega)

include hv hb

theorem fix_eq_mid : v (fix D p t a l g q) = v T.mid := by
  unfold mid ext
  split_ifs with h0
  · subst h0
    rw [inst_of_lt (Nat.lt_succ_self 0)]; rfl
  · exact T.ready.install hv (by omega) (by omega)

/-- Repairs for different lengths. -/
theorem fix_eq_both (htt : t' ≠ t) : v (fix D p t a l g q) =
    v (insert t' (insert t D), inst g' l' a' q' 0 (inst g l a q 0 p)) := by
  classical
  have T' := T.symm
  have R := T.ready
  have hcN := T.hcN
  have htc := T.h'.tc; have htN := T.h'.tN
  have ht' : t' ∉ insert t D := by rw [mem_insert, not_or]; exact ⟨htt, T.h'.tD⟩
  set P := inst g l a q 0 p with hP
  set Z : Pos := (insert t' (insert t D), inst g' l' a' q' 0 P) with hZ
  have sG := T.h.st T.hs T.hcN T.hc
  have hj : ∀ m < l', Join (Sp (insert t D : Finset ℕ) P) (a' + g' m) a' := fun m hm ↦
    (T.h'.join hm).mono (T.h.rooted T.hs T.hcN (by have := T.hc; omega)).2
  have sZ : St c N k b Z := by
    refine ⟨insert_subset (by rw [mem_Icc]; have := T.hc; omega) sG.sub,
      (rooted_fix sG.rooted (by omega) R.loc R.sub T.h'.g0 ht' (by have := T.hc; omega)
        (fun m hm ↦ by have := R.hg m hm.le; have := T.h'.ac; omega) R.hq R.he).1, ?_, ?_,
      fun e h1 h2 ↦ ?_⟩
    · exact (card_le_card (sdiff_subset_sdiff subset_rfl (subset_insert _ _))).trans sG.miss
    · refine (card_le_card fun e he ↦ ?_).trans sG.short
      rw [mem_filter, mem_insert] at he
      rcases he.1 with rfl | h1
      · omega
      · exact mem_filter.2 ⟨h1, he.2⟩
    · obtain ⟨h3, h4⟩ := sG.frozen e h1 h2
      refine ⟨mem_insert_of_mem h3, ?_⟩
      change inst g' l' a' q' 0 P e = 0
      rw [R.frozen_inst h1]; exact h4
  have sZ' : St c N k (b + 1) (ext l' (J' 1) (a' + g' 0) Z) := by
    unfold ext
    split_ifs with h0
    · exact sZ.mono le_rfl (by omega)
    · have h1 := T'.Jlt 1
      have h2 := T.cont'.le 1
      refine sZ.insert_short (T.cont'.two 1) ?_ h1 ?_ fun h3 ↦ ?_
      · rw [mem_insert, not_or, mem_insert, not_or]
        exact ⟨by omega, by have := T.h.tc; omega, T.cont'.nD 1⟩
      · have := R.hg 0 (by omega); omega
      · have h4 := not_join_pair ((graphic_Sp _ _).sup (graphic_pair _ _))
          (not_join_pair (graphic_Sp D p) (T.cont'.off 1 _ T.ya') (T.cont'.off 1 _ T.yg)
            (T.cont'.off 1 _ T.yq))
          (not_join_pair (graphic_Sp D p) (T.cont'.off 1 _ T.yg') (T.cont'.off 1 _ T.yg)
            (T.cont'.off 1 _ T.yq))
          (not_join_pair (graphic_Sp D p) (T.cont'.off 1 _ T.yq') (T.cont'.off 1 _ T.yg)
            (T.cont'.off 1 _ T.yq))
        have h5 := h3.mono ((fix_le hj T.h'.g0).trans
          (sup_le_sup (fix_le (fun _ hm ↦ T.h.join hm) T.h.g0) le_rfl))
        refine h4 (((T'.contact_per (i := 0) (by omega) 1).mono
          (le_sup_left.trans le_sup_left)).trans (Join.trans ?_
            ((T.h'.join (m := 0) (by omega)).mono (le_sup_left.trans le_sup_left))))
        have h6 : a' + J' 1 + g' 0 = a' + g' 0 + J' 1 := by omega
        rwa [h6]
  rw [T.fix_eq_mid hv hb]
  rw [hv.adj _ _ (T.st_mid.mono le_rfl (by omega)) (sZ'.mono le_rfl (by omega)) ?_]
  · exact (hv.adj _ _ (sZ.mono le_rfl (by omega)) (sZ'.mono le_rfl (by omega)) adj_ext).symm
  · refine ⟨t', ?_, fun e he ↦ ?_⟩
    · unfold mid ext
      split_ifs
      · simp [hZ, erase_insert_eq_erase]
      · ext e; simp only [hZ, mem_erase, mem_insert]; tauto
    · have he' : e ≠ g' 0 := by rw [T.h'.g0]; exact (mem_erase.1 he).1
      unfold mid ext
      split_ifs
      · exact (inst_zero he').symm
      · dsimp only [hZ]
        by_cases h1 : e = J' 1
        · subst h1; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h1, Function.update_of_ne h1]; exact (inst_zero he').symm

omit hv hb in
/-- Both short edges. -/
theorem st_mid_ext : St c N k (b + 2) (ext l (J 1) (a + g 0) T.mid) := by
  classical
  have T' := T.symm
  unfold ext
  split_ifs with h0
  · exact T.st_mid.mono le_rfl (by omega)
  have h1 := T.Jlt 1
  have h2 := T.cont.le 1
  have hJA : J 1 ∉ T.mid.1 := by
    have h3 : J 1 ∉ insert t D := by
      rw [mem_insert, not_or]; exact ⟨by have := T.h.tc; omega, T.cont.nD 1⟩
    unfold mid ext
    split_ifs
    · exact h3
    · exact fun h4 ↦ (mem_insert.1 h4).elim (T.hJ 1 1) h3
  refine T.st_mid.insert_short (T.cont.two 1) hJA h1 ?_ fun h3 ↦ ?_
  · have := T.h.g_le T.hs (m := 0) (by omega); have := T.hcN; omega
  set K := Sp D p with hK
  set U := K ⊔ span ℚ {δ (q + g l) - δ q} ⊔ span ℚ {δ (q' + g' l') - δ q'} ⊔
    span ℚ {δ (a' + J' 1) - δ a'} with hU
  have hKU : K ≤ U := (le_sup_left.trans le_sup_left).trans le_sup_left
  have hE' : Join U (q' + g' l') q' :=
    mem_sup_left (mem_sup_right (mem_span_singleton_self _))
  have hmid : Sp T.mid.1 T.mid.2 ≤ U := by
    have h4 : ∀ d ∈ insert t D, vec d (inst g' l' a' q' 1 (inst g l a q 0 p) d) ∈ U := by
      intro d hd
      refine inst_mem ?_ (fun m hm ↦ (T.h'.join hm).mono hKU) hE'
      exact (le_sup_left.trans le_sup_left : _ ≤ U)
        (fix_le (fun _ hm ↦ T.h.join hm) T.h.g0 (vec_mem_Sp (mem_coe.2 hd)))
    unfold mid ext
    split_ifs with hl'
    · exact Sp_le fun d hd ↦ h4 d (mem_coe.1 hd)
    · refine Sp_le fun d hd ↦ ?_
      dsimp only at hd ⊢
      by_cases hdJ : d = J' 1
      · subst hdJ
        rw [Function.update_self, vec_mem_iff]
        have h5 : a' + g' 0 + J' 1 = a' + J' 1 + g' 0 := by omega
        rw [h5]
        exact ((T'.contact_per (i := 0) (by omega) 1).symm.mono hKU).trans
          (Join.trans (mem_sup_right (mem_span_singleton_self _))
            ((T.h'.join (m := 0) (by omega)).symm.mono hKU))
      · rw [Function.update_of_ne hdJ]
        exact h4 d ((mem_insert.1 (mem_coe.1 hd)).resolve_left hdJ)
  have h5 : ¬ Join U (a + J 1) a := by
    have key : ∀ y, ¬ Join K (a + J 1) y → ¬ Join (K ⊔ span ℚ {δ (q + g l) - δ q} ⊔
        span ℚ {δ (q' + g' l') - δ q'}) (a + J 1) y := fun y hy ↦
      not_join_pair ((graphic_Sp _ _).sup (graphic_pair _ _))
        (not_join_pair (graphic_Sp D p) hy (T.cont.off 1 _ T.yg) (T.cont.off 1 _ T.yq))
        (not_join_pair (graphic_Sp D p) (T.cont.off 1 _ T.yg') (T.cont.off 1 _ T.yg)
          (T.cont.off 1 _ T.yq))
        (not_join_pair (graphic_Sp D p) (T.cont.off 1 _ T.yq') (T.cont.off 1 _ T.yg)
          (T.cont.off 1 _ T.yq))
    refine not_join_pair (((graphic_Sp _ _).sup (graphic_pair _ _)).sup (graphic_pair _ _))
      (key _ (T.cont.off 1 _ T.ya)) (key _ fun h6 ↦ ?_) (key _ (T.cont.off 1 _ T.ya'))
    exact T.hw 1 1 (T.cont.alone 1 _ (T.cont'.le 1) h6.symm).symm
  refine h5 (((T.contact_per (i := 0) (by omega) 1).mono hKU).trans
    (Join.trans ?_ ((T.h.join (m := 0) (by omega)).mono hKU)))
  have h6 : a + J 1 + g 0 = a + g 0 + J 1 := by omega
  rw [h6]
  exact h3.mono hmid

/-- Any two of these repairs give the same value. -/
theorem fix_eq_fix : v (fix D p t a l g q) = v (fix D p t' a' l' g' q') := by
  classical
  have T' := T.symm
  have hdis : Disjoint (gs g 1 l) (gs g' 1 l') := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨m, h3, h4, rfl⟩ := mem_gs.1 h1
    obtain ⟨m', h5, h6, h7⟩ := mem_gs.1 h2
    refine T'.notMem_gs (T.h.loc.mem m h3 h4) (mem_gs.2 ⟨m', Nat.zero_le _, h6, h7⟩)
  by_cases htt : t' = t
  · subst htt
    rw [T.fix_eq_mid hv hb, T'.fix_eq_mid hv hb]
    have s1 := T.st_mid.mono (b' := b') le_rfl (by omega)
    have s2 := T.st_mid_ext.mono (b' := b') le_rfl (by omega)
    have s1' := T'.st_mid.mono (b' := b') le_rfl (by omega)
    have s2' := T'.st_mid_ext.mono (b' := b') le_rfl (by omega)
    rw [hv.adj _ _ s1 s2 adj_ext, hv.adj _ _ s1' s2' adj_ext]
    refine hv.adj _ _ s2 s2' ⟨t', ?_, fun e he ↦ ?_⟩
    · congr 1
      unfold mid ext
      split_ifs <;> first | rfl | exact Finset.insert_comm _ _ _
    · have he' := (mem_erase.1 he).1
      have h1 : inst g' l' a' q' 1 (inst g l a q 0 p) e =
          inst g l a q 1 (inst g' l' a' q' 0 p) e := by
        rw [inst_congr (inst_zero (by rw [T.h.g0]; exact he')), inst_comm hdis]
        exact inst_congr (inst_zero (by rw [T.h'.g0]; exact he')).symm
      have h2 := T.hJ 1 1
      unfold mid ext
      split_ifs <;> dsimp only
      · exact h1
      · by_cases h3 : e = J' 1
        · subst h3; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h3, Function.update_of_ne h3, h1]
      · by_cases h3 : e = J 1
        · subst h3; rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h3, Function.update_of_ne h3, h1]
      · by_cases h3 : e = J 1
        · subst h3
          rw [Function.update_self, Function.update_of_ne h2, Function.update_self]
        · by_cases h4 : e = J' 1
          · subst h4
            rw [Function.update_of_ne h3, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h4,
              Function.update_of_ne h3, h1]
  · rw [T.fix_eq_both hv hb htt, T'.fix_eq_both hv hb fun h ↦ htt h.symm]
    congr 1
    refine Prod.ext (Finset.insert_comm _ _ _) (inst_comm ?_)
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨m, -, h4, rfl⟩ := mem_gs.1 h1
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨m', -, h6, h7⟩ := mem_gs.1 h2
      rcases Nat.eq_zero_or_pos m' with rfl | hm'
      · exact htt (T.h'.g0.symm.trans (h7.trans T.h.g0))
      · refine T.h.tD ?_
        rw [← T.h.g0, ← h7]; exact (mem_tr.1 (T.h'.loc.mem m' hm' h6)).1
    · exact T'.notMem_gs (T.h.loc.mem m hm h4) h2

end Two

end LittleGrasshopper.Sliding
