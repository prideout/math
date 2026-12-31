/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Chain
import GracefulSliding.Reach

/-!
# Replacing an edge by a spoke

If the length `x` is missing, then the parent edge of the label `x` can be replaced by the spoke of
length `x` without changing the value.
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

variable {c N q κ b l s : ℕ} {E : Edges} {e : ℕ → ℕ × ℕ} {y w : ℕ → ℕ}

/-- A chain has a first hook. -/
theorem Chain.exists_hang (C : Chain c N q κ E l s e y w) (H : Bas c N b E)
    (Z : Size c N q κ b) (hl : 1 ≤ l) :
    ∃ w' u β, (∀ m, 2 ≤ m → w' m = w m) ∧ Chain c N q κ E l s e y w' ∧
      Hang c q E s e y w' u β := by
  classical
  have z1 := Z.h1
  have hqc := Z.hq
  set D : Finset ℕ := ({f ∈ E | f.1 < c} : Edges).image Prod.fst ∪ {0, 1} with hD
  have hDc : #D ≤ b + 2 := (card_union_le _ _).trans
    (add_le_add (card_image_le.trans H.short) card_le_two)
  obtain ⟨r, hr, hr'⟩ := H.top (y 1) (C.yN Z le_rfl hl)
  have h4 : ∀ p, ∃ z, p ∈ rts c q E s → s ≤ z ∧ z ≤ s + q ∧ Join (spE E) z p := by
    intro p
    by_cases hp : p ∈ rts c q E s
    · obtain ⟨-, z, hz⟩ := mem_rts.1 hp; exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h ↦ absurd h hp⟩
  choose g hg using h4
  set P := (rts c q E s \ {r}) with hP
  have hPc : 2 * #D < #(P.image g) := by
    rw [card_image_of_injOn]
    · have h5 := le_card_sdiff {r} (rts c q E s)
      have h7 := C.many
      rw [← hP, card_singleton] at h5
      omega
    · intro p hp p' hp' hpp
      have h5 := (mem_sdiff.1 (mem_coe.1 hp)).1
      have h5' := (mem_sdiff.1 (mem_coe.1 hp')).1
      exact H.root_unique (mem_rts.1 h5).1 (mem_rts.1 h5').1 (hg p h5).2.2 (hpp ▸ (hg p' h5').2.2)
  obtain ⟨z, hz, h5⟩ := exists_len_notMem D _ (y 1) hPc
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
  obtain ⟨h6, h7⟩ := mem_sdiff.1 hp
  rw [mem_singleton] at h7
  obtain ⟨g1, g2, g3⟩ := hg p h6
  have hpc := (mem_rts.1 h6).1
  rw [hD, mem_union, not_or, mem_insert, mem_singleton] at h5
  have hlen := len_le C.y1.1 C.y1.2 g1 g2
  set w' : ℕ → ℕ := fun m ↦ if m = 1 then p else w m with hw'
  have w2 : ∀ m, 2 ≤ m → w' m = w m := fun m hm ↦ ite_eq_right (by omega)
  have w1 : w' 1 = p := ite_eq_left rfl
  refine ⟨w', fun m ↦ if m = 1 then (len (y 1) (g p), min (y 1) (g p)) else
    ((e (m - 1)).1, w m), fun m ↦ if m = 1 then g p else w m, w2, ?_, ?_⟩
  · refine ⟨C.mem, C.lo, C.hi, C.off, C.on, fun m h1 h2 ↦ ?_, fun m h1 h2 ↦ ?_, fun m h1 h2 ↦ ?_,
      C.free, C.few, C.sN, C.y1, C.many, C.free1⟩
    · rw [w2 m h1]; exact C.yeq m h1 h2
    · rw [w2 m h1]; exact C.wq m h1 h2
    · rw [w2 m h1]; exact C.wr m h1 h2
  · refine ⟨?_, ⟨?_, ?_⟩, ?_, fun f hf ↦ ?_, w1 ▸ hpc, ?_, ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · simpa using ends_len (y 1) (g p)
    · simpa using g1
    · simpa using g2
    · simp only [ite_true]; omega
    · simp only [ite_true]
      intro h8
      exact h5.1 (mem_image.2 ⟨f, mem_filter.2 ⟨hf, by omega⟩, h8⟩)
    · rw [w1]; simpa using g3
    · rw [w1]; exact fun h8 ↦ h7 (H.root_unique hpc hr h8 hr')
    · have : m ≠ 1 := by omega
      simp [this, w2 m hm]
    · have : m ≠ 1 := by omega
      simp [this, w2 m hm]

section

variable {x a' : ℕ} (C : Chain c N q κ E l s e y w) (H : Bas c N b E) (Z : Size c N q κ b)
  (hl : 1 ≤ l) (hx : ∀ f ∈ E, f.1 ≠ x) (hcx : c ≤ x) (hxN : x ≤ N) (hxe : Ends (e l) x a')
  (hxr : ¬ Rt c (E.erase (e l)) x) (ha' : Rt c (E.erase (e l)) a') (hx0 : Join (spE E) x 0)

include H Z hx hcx hxN hxe ha'

/-- The state after the replacement. -/
theorem bas_spoke {e₁ : ℕ × ℕ} (he₁ : e₁ = e l) (hm : e₁ ∈ E) (hN : e₁.1 ≤ N - c) :
    Bas c N b (insert (x, 0) (E.erase e₁)) := by
  subst he₁
  have hqc := Z.hq
  obtain ⟨p, hp, h1⟩ := ha'
  refine H.swap hm hxe (z := x) (z' := 0) (.inl ⟨by simp, rfl⟩) hxN (by omega) (.refl _) h1
    (.refl 0) hp (by omega) (fun f hf _ ↦ hx f hf) (by dsimp only; have := Z.h2; omega) hN ?_
  refine (card_le_card fun f hf ↦ ?_).trans H.short
  obtain ⟨h2, h3⟩ := mem_filter.1 hf
  rcases mem_insert.1 h2 with rfl | h2
  · dsimp only at h3; omega
  · exact mem_filter.2 ⟨mem_of_mem_erase h2, h3⟩

include C hl hxr hx0

omit hxr in
theorem join_spoke_iff {z p : ℕ} (hz : z ≤ N) (hp : p < c) :
    Join (spE (insert (x, 0) (E.erase (e l)) : Edges)) z p ↔ Join (spE E) z p := by
  have hB := bas_spoke H Z hx hcx hxN hxe ha' rfl (C.mem l hl le_rfl) (C.hi l hl le_rfl)
  have hle : spE (insert (x, 0) (E.erase (e l)) : Edges) ≤ spE E := by
    refine spE_le fun f hf ↦ ?_
    rcases mem_insert.1 (mem_coe.1 hf) with rfl | hf
    · exact (Ends.join (e := (x, 0)) (.inl ⟨by simp, rfl⟩)).2 hx0
    · exact mem_spE (mem_coe.2 (mem_of_mem_erase hf))
  refine ⟨fun h ↦ h.mono hle, fun h ↦ ?_⟩
  obtain ⟨p', hp', h1⟩ := hB.top z hz
  rwa [H.root_unique hp hp' h (h1.mono hle)]

/-- A chain without its last edge is a chain in the new state. -/
theorem chain_spoke :
    Chain c N q κ (insert (x, 0) (E.erase (e l))) (l - 1) s e y w := by
  have hqc := Z.hq
  have hcN := Z.hcN
  set E' : Edges := insert (x, 0) (E.erase (e l)) with hE'
  have hj : ∀ {z p}, z ≤ N → p < c → (Join (spE E') z p ↔ Join (spE E) z p) :=
    fun hz hp ↦ join_spoke_iff C H Z hl hx hcx hxN hxe ha' hx0 hz hp
  have hR : ∀ {f p}, f + q ≤ N → p < c → (Rin E' q f p ↔ Rin E q f p) := by
    intro f p hf hp
    refine exists_congr fun z ↦ and_congr_right fun _ ↦ and_congr_right fun hz ↦
      hj (by omega) hp
  have hr : ∀ {f}, f + q ≤ N → rts c q E' f = rts c q E f := by
    intro f hf
    ext p
    rw [mem_rts, mem_rts]
    exact and_congr_right fun hp ↦ hR hf hp
  have hlN : ∀ m, 1 ≤ m → m ≤ l → (e m).1 + q ≤ N := fun m h1 h2 ↦ by
    have := C.hi m h1 h2; omega
  have hne : ∀ j, 1 ≤ j → j ≤ l → e j ≠ (x, 0) := fun j h1 h2 h3 ↦
    hx _ (C.mem j h1 h2) (by rw [h3])
  have hne' : ∀ j, 1 ≤ j → j < l → e j ≠ e l := fun j h1 h2 h3 ↦ by
    have := C.inj h1 h2.le hl le_rfl h3; omega
  -- the common part
  have hEj : ∀ j, 1 ≤ j → j < l → (E.erase (e j)).erase (e l) ⊆ E'.erase (e j) := by
    intro j h1 h2 f hf
    rw [mem_erase, mem_erase] at hf
    rw [mem_erase, hE', mem_insert, mem_erase]
    exact ⟨hf.2.1, .inr ⟨hf.1, hf.2.2⟩⟩
  have hEl : ∀ j, (E.erase (e j)).erase (e l) ⊆ E.erase (e l) := fun j ↦
    erase_subset_erase _ (erase_subset _ _)
  have hon : ∀ z j, 1 ≤ j → j < l → Rt c (E.erase (e j)) z → Rt c (E.erase (e l)) z →
      Rt c (E'.erase (e j)) z := by
    intro z j h1 h2 h3 h4
    obtain ⟨p, hp, h5⟩ := h3
    rcases join_sup_pair (graphic_spE _) (h5.mono (spE_erase_le hxe)) with h6 | h6 | h6
    · exact Rt.mono ⟨p, hp, h6⟩ (hEj j h1 h2)
    · exact absurd (h4.congr (h6.1.symm.mono (spE_mono (coe_subset.2 (hEl j))))) hxr
    · exact absurd (Rt.mono ⟨p, hp, h6.2⟩ (hEl j)) hxr
  have hoff : ∀ j, 1 ≤ j → j < l → ¬ Rt c (E'.erase (e j)) (y j) := by
    rintro j h1 h2 ⟨p, hp, h3⟩
    have h4 : spE (E'.erase (e j) : Edges) ≤
        spE ((E.erase (e j)).erase (e l) : Edges) ⊔ span ℚ {δ x - δ 0} := by
      refine spE_le fun f hf ↦ ?_
      obtain ⟨h5, h6⟩ := mem_erase.1 (mem_coe.1 hf)
      rcases mem_insert.1 h6 with rfl | h6
      · exact (Ends.join (e := (x, 0)) (.inl ⟨by simp, rfl⟩)).2
          (mem_sup_right (mem_span_singleton_self _))
      · obtain ⟨h7, h8⟩ := mem_erase.1 h6
        exact mem_sup_left (mem_spE (mem_coe.2 (mem_erase.2 ⟨h7, mem_erase.2 ⟨h5, h8⟩⟩)))
    have h7 : (E.erase (e j)).erase (e l) ⊆ E.erase (e j) := erase_subset _ _
    rcases join_sup_pair (graphic_spE _) (h3.mono h4) with h5 | h5 | h5
    · exact C.off j h1 h2.le (Rt.mono ⟨p, hp, h5⟩ h7)
    · exact hxr ((C.on j l h1 h2 le_rfl).congr
        (h5.1.symm.mono (spE_mono (coe_subset.2 (hEl j)))))
    · exact C.off j h1 h2.le (Rt.mono ⟨0, by omega, h5.1⟩ h7)
  refine ⟨fun m h1 h2 ↦ ?_, fun m h1 h2 ↦ C.lo m h1 (by omega), fun m h1 h2 ↦ C.hi m h1 (by omega),
    fun m h1 h2 ↦ hoff m h1 (by omega), fun m j h1 h2 h3 ↦ ?_, fun m h1 h2 ↦ C.yeq m h1 (by omega),
    fun m h1 h2 ↦ C.wq m h1 (by omega), fun m h1 h2 ↦ ?_, fun m j w' h1 h2 h3 h4 h5 ↦ ?_,
    fun m h1 h2 ↦ ?_, C.sN, C.y1, ?_, fun z h1 h2 j h3 h4 ↦ ?_⟩
  · exact mem_insert_of_mem (mem_erase.2 ⟨hne' m h1 (by omega), C.mem m h1 (by omega)⟩)
  · exact hon _ j (by omega) (by omega) (C.on m j h1 h2 (by omega))
      (C.on m l h1 (by omega) le_rfl)
  · have := C.wq m h1 (by omega)
    rw [hR (hlN _ (by omega) (by omega)) (by omega)]; exact C.wr m h1 (by omega)
  · rw [hR (hlN _ (by omega) (by omega)) (by omega)] at h5
    exact hon _ j (by omega) (by omega) (C.free m j w' h1 h2 (by omega) h4 h5)
      (C.free m l w' h1 (by omega) le_rfl h4 h5)
  · rw [hr (hlN _ (by omega) (by omega))]; exact C.few m h1 (by omega)
  · rw [hr C.sN]; exact C.many
  · exact hon _ j (by omega) (by omega) (C.free1 z h1 h2 j h3 (by omega))
      (C.free1 z h1 h2 l (by omega) le_rfl)

/-- The replacement does not change the value, if the root is 0. -/
theorem val_spoke {k b' : ℕ} {v : Pos → Cls N} (hv : Val c N k b' v) (hk' : b + 5 ≤ k)
    (hb : b + 6 ≤ b') : valE v E = valE v (insert (x, 0) (E.erase (e l))) := by
  obtain ⟨w', u, β, hw', C', G⟩ := C.exists_hang H Z hl
  have hqc := Z.hq
  have hcN := Z.hcN
  have hB := bas_spoke H Z hx hcx hxN hxe ha' rfl (C.mem l hl le_rfl) (C.hi l hl le_rfl)
  have C₁ := chain_spoke C' H Z hl hx hcx hxN hxe hxr ha' hx0
  have hj : ∀ {z p}, z ≤ N → p < c →
      (Join (spE (insert (x, 0) (E.erase (e l)) : Edges)) z p ↔ Join (spE E) z p) :=
    fun hz hp ↦ join_spoke_iff C H Z hl hx hcx hxN hxe ha' hx0 hz hp
  have hu1 := C'.short_one Z G
  have hyN := C'.yN Z le_rfl hl
  have hβN := C'.βN Z G le_rfl hl
  have G₁ : Hang c q (insert (x, 0) (E.erase (e l))) s e y w' u β := by
    refine ⟨G.ends, G.β1, G.two, fun f hf ↦ ?_, G.w1, (hj hβN G.w1).2 G.root,
      fun h ↦ G.ne ((hj hyN G.w1).1 h), G.um, G.βm⟩
    rcases mem_insert.1 hf with rfl | hf
    · dsimp only; omega
    · exact G.new f (mem_of_mem_erase hf)
  rw [C'.val_eq Z H G hv hk' hb l le_rfl, C₁.val_eq Z hB G₁ hv hk' hb (l - 1) le_rfl]
  -- the last hook
  obtain ⟨a, a'', h1, h2⟩ := (C'.pieces Z H l le_rfl).2 hl
  have hle : spE (cut E e l) ≤ spE (E.erase (e l) : Edges) :=
    spE_mono (coe_subset.2 (cut_sub_erase hl le_rfl))
  have hax : a = x := by
    by_contra h3
    have h4 : a = a' := by
      rcases h1 with h1 | h1 <;> rcases hxe with h5 | h5 <;> omega
    subst h4
    exact C'.off l hl le_rfl (ha'.congr (h2.symm.mono hle))
  subst hax
  have hy0 : Join (spE E) (y l) 0 :=
    (h2.symm.mono (spE_mono (coe_subset.2 cut_sub))).trans hx0
  have hwl : w' l ≠ 0 := by
    intro h3
    by_cases hl1 : l = 1
    · subst hl1; exact G.ne (h3 ▸ hy0)
    · have h4 := C'.yeq l (by omega) le_rfl
      have h5 := C'.wq l (by omega) le_rfl
      exact C'.wr l (by omega) le_rfl ⟨y l, by omega, by omega, h3 ▸ hy0⟩
  have hK : spE (cut E e l) ≤ spE ((cut E e l : Set (ℕ × ℕ)) ∪ u '' {m | 1 ≤ m ∧ m ≤ l ∧ m ≠ l}) :=
    spE_mono Set.subset_union_left
  have hsh : #{f ∈ cut E e l | f.1 < c} ≤ #{f ∈ E | f.1 < c} :=
    card_le_card (filter_subset_filter _ cut_sub)
  have hsh' := H.short
  have z2 := Z.h2
  have key := ((C'.hook Z H G le_rfl (b' := b + 5) (by omega)).rehang hv hk' (by omega) hl le_rfl
    (C'.uends G hl le_rfl) (e' := (a, 0)) (z := a) (z' := 0) (.inl ⟨by simp, rfl⟩) hxN (by omega)
    (h2.symm.mono hK) ((C'.β_root Z H G hl le_rfl le_rfl).mono hK) (.refl 0)
    (C'.wc Z G hl le_rfl) (by omega) (fun f hf ↦ hx f (cut_sub hf)) (fun m h3 h4 h5 h6 ↦ ?_)
    (by dsimp only; omega) (C'.u_hi Z G hl le_rfl) (by omega) {1} (by simp)
    (fun m h3 h4 h5 ↦ ?_) (.inl hwl)).2
  · rw [key]
    congr 1
    ext f
    rw [mem_hk, mem_hk, mem_cut, mem_cut]
    constructor
    · rintro (⟨h3, h4⟩ | ⟨m, h3, h4, rfl⟩)
      · refine .inl ⟨mem_insert_of_mem (mem_erase.2 ⟨(h4 l hl le_rfl).symm, h3⟩), fun m h5 h6 ↦
          h4 m h5 (by omega)⟩
      · by_cases hm : m = l
        · subst hm
          rw [Function.update_self]
          refine .inl ⟨mem_insert_self _ _, fun j h5 h6 h7 ↦ hx _ (C.mem j h5 (by omega)) ?_⟩
          rw [h7]
        · rw [Function.update_of_ne hm]; exact .inr ⟨m, h3, by omega, rfl⟩
    · rintro (⟨h3, h4⟩ | ⟨m, h3, h4, rfl⟩)
      · rcases mem_insert.1 h3 with rfl | h3
        · exact .inr ⟨l, hl, le_rfl, Function.update_self _ _ _⟩
        · obtain ⟨h5, h6⟩ := mem_erase.1 h3
          refine .inl ⟨h6, fun m h7 h8 ↦ ?_⟩
          by_cases hm : m = l
          · subst hm; exact h5.symm
          · exact h4 m h7 (by omega)
      · exact .inr ⟨m, h3, by omega, Function.update_of_ne (by omega) _ _⟩
  · dsimp only at h6
    by_cases hm : m = 1
    · subst hm; omega
    · rw [G.um m (by omega)] at h6
      exact hx _ (C.mem (m - 1) (by omega) (by omega)) h6
  · by_cases hm : m = l
    · subst hm; rw [Function.update_self] at h5; dsimp only at h5; omega
    · rw [Function.update_of_ne hm] at h5
      rw [mem_singleton]
      by_contra h6
      have := C'.u_long G (m := m) (by omega) h4
      omega

end

/-- **Replacing an edge by a spoke.** -/
theorem replace {k b' x a' : ℕ} {v : Pos → Cls N} {e₁ : ℕ × ℕ} (hv : Val c N k b' v) (hk' : 6 ≤ k)
    (hb : 7 ≤ b') (H : Bas c N 1 E) (Z : Size c N q κ 1) (hq : 10 * κ + 2 ≤ q)
    (hx : ∀ f ∈ E, f.1 ≠ x) (hcx : c ≤ x) (hxN : x ≤ N) (he : Mid c N E e₁)
    (hxe : Ends e₁ x a') (hxr : ¬ Rt c (E.erase e₁) x) (ha' : Rt c (E.erase e₁) a') :
    Bas c N 1 (insert (x, 0) (E.erase e₁)) ∧
      valE v E = valE v (insert (x, 0) (E.erase e₁)) := by
  obtain ⟨l, s, e, y, w, hl, rfl, C⟩ := exists_chain H le_rfl Z.hcN Z.hq hq e₁ he
  refine ⟨bas_spoke H Z hx hcx hxN hxe ha' rfl he.1 he.2.2, ?_⟩
  by_cases hx0 : Join (spE E) x 0
  · exact val_spoke C H Z hl hx hcx hxN hxe hxr ha' hx0 hv hk' hb
  · obtain ⟨p, hp, h1⟩ := ha'
    have z2 := Z.h2
    have hqc := Z.hq
    refine (H.rehang hv (by omega) (by omega) he.1 hxe (z := x) (z' := 0) (p' := 0)
      (.inl ⟨by simp, rfl⟩) hxN (by omega) (.refl _) h1 (.refl 0) hp (by omega)
      (fun f hf _ ↦ hx f hf) (by dsimp only; omega) he.2.2 ?_ (.inl ?_)).2
    · refine (card_le_card fun f hf ↦ ?_).trans H.short
      obtain ⟨h2, h3⟩ := mem_filter.1 hf
      rcases mem_insert.1 h2 with rfl | h2
      · dsimp only at h3; omega
      · exact mem_filter.2 ⟨mem_of_mem_erase h2, h3⟩
    · rintro rfl
      exact hx0 ((hxe.join.1 (mem_spE (mem_coe.2 he.1))).trans (h1.mono (spE_mono (by simp))))

end LittleGrasshopper.Sliding
