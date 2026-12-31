/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Parents
import GracefulSliding.Walk

/-!
# The chain theorem

We attach the label `y 1` of a chain by a short edge, and replace the edges of the chain one by one,
where the edge with the length of `e (m - 1)` now attaches `y m`. The value does not change.
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

variable {c N q κ b l s i : ℕ} {R : Edges} {e u : ℕ → ℕ × ℕ} {y β w : ℕ → ℕ}

/-! ### Choosing a length -/

theorem ends_len (x y : ℕ) : Ends (len x y, min x y) x y := by
  unfold Ends len; dsimp only; omega

theorem exists_len_notMem (D Z : Finset ℕ) (x : ℕ) (h : 2 * #D < #Z) : ∃ z ∈ Z, len x z ∉ D := by
  by_contra! hc
  have h1 : Z ⊆ D.image (x + ·) ∪ D.image (x - ·) := by
    intro z hz
    rw [mem_union, mem_image, mem_image]
    rcases le_total x z with h1 | h1
    · exact .inl ⟨_, hc z hz, by unfold len; omega⟩
    · exact .inr ⟨_, hc z hz, by unfold len; omega⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : #(D.image (x + ·)) ≤ #D := card_image_le
  have h4 : #(D.image (x - ·)) ≤ #D := card_image_le
  omega

theorem len_le {x y s q : ℕ} (h1 : s ≤ x) (h2 : x ≤ s + q) (h3 : s ≤ y) (h4 : y ≤ s + q) :
    len x y ≤ q := by unfold len; omega

/-! ### The state without the first edges of the chain -/

/-- The state `R` without the edges `e 1, …, e i`. -/
def cut (R : Edges) (e : ℕ → ℕ × ℕ) (i : ℕ) : Edges := R \ (Icc 1 i).image e

theorem mem_cut {f : ℕ × ℕ} : f ∈ cut R e i ↔ f ∈ R ∧ ∀ m, 1 ≤ m → m ≤ i → e m ≠ f := by
  simp [cut]

theorem cut_sub : cut R e i ⊆ R := sdiff_subset

theorem cut_zero : cut R e 0 = R := by ext f; rw [mem_cut]; simp

theorem cut_succ : cut R e (i + 1) = (cut R e i).erase (e (i + 1)) := by
  ext f
  rw [mem_erase, mem_cut, mem_cut]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(h2 _ (by omega) le_rfl).symm, h1, fun m h3 h4 ↦ h2 m h3 (by omega)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, fun m h4 h5 ↦ ?_⟩
    rcases Nat.le_succ_iff.1 h5 with h6 | rfl
    exacts [h3 m h4 h6, h1.symm]

theorem cut_sub_erase {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ i) : cut R e i ⊆ R.erase (e m) := by
  intro f hf
  obtain ⟨h3, h4⟩ := mem_cut.1 hf
  exact mem_erase.2 ⟨(h4 m h1 h2).symm, h3⟩

/-- The hooks of a chain. The first one is a short edge to a label with a different root. -/
structure Hang (c q : ℕ) (R : Edges) (s : ℕ) (e : ℕ → ℕ × ℕ) (y w : ℕ → ℕ) (u : ℕ → ℕ × ℕ)
    (β : ℕ → ℕ) : Prop where
  ends : Ends (u 1) (y 1) (β 1)
  β1 : s ≤ β 1 ∧ β 1 ≤ s + q
  two : 2 ≤ (u 1).1
  new : ∀ f ∈ R, f.1 ≠ (u 1).1
  w1 : w 1 < c
  root : Join (spE R) (β 1) (w 1)
  ne : ¬ Join (spE R) (y 1) (w 1)
  um : ∀ m, 2 ≤ m → u m = ((e (m - 1)).1, w m)
  βm : ∀ m, 2 ≤ m → β m = w m

/-- The target of a label: a root or the label of an earlier piece. -/
def Tgt (c : ℕ) (y : ℕ → ℕ) (i t : ℕ) : Prop := t < c ∨ ∃ m, 1 ≤ m ∧ m ≤ i ∧ t = y m

theorem Tgt.succ {t : ℕ} (h : Tgt c y i t) : Tgt c y (i + 1) t := by
  rcases h with h | ⟨m, h1, h2, h3⟩
  exacts [.inl h, .inr ⟨m, h1, by omega, h3⟩]

namespace Chain

variable (C : Chain c N q κ R l s e y w)

include C

theorem inj {m j : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ l) (h3 : 1 ≤ j) (h4 : j ≤ l) (h : e m = e j) :
    m = j := by
  rcases lt_trichotomy m j with h5 | h5 | h5
  · exact absurd (h ▸ C.on m j h1 h5 h4) (C.off m h1 h2)
  · exact h5
  · exact absurd (h ▸ C.on j m h3 h5 h2) (C.off j h3 h4)

theorem not_join_y {m z : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ i) (h3 : i ≤ l)
    (h : Rt c (R.erase (e m)) z) : ¬ Join (spE (cut R e i)) z (y m) := fun h4 ↦
  C.off m h1 (by omega) (h.congr (h4.symm.mono (spE_mono (coe_subset.2 (cut_sub_erase h1 h2)))))

variable (Z : Size c N q κ b)

include Z

theorem yN {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ l) : y m ≤ N := by
  have a1 := Z.hcN; have a2 := Z.hq
  by_cases hm : m = 1
  · subst hm; have := C.sN; have := C.y1; omega
  · rw [C.yeq m (by omega) h2]
    have := C.hi (m - 1) (by omega) (by omega); have := C.wq m (by omega) h2; omega

variable (H : Bas c N b R)

include H

/-- The state without the first `i` edges of the chain has one more piece for each of them. -/
theorem pieces (i : ℕ) (hi : i ≤ l) :
    (∀ z ≤ N, ∃ t, Tgt c y i t ∧ Join (spE (cut R e i)) z t) ∧
    (1 ≤ i → ∃ a a', Ends (e i) a a' ∧ Join (spE (cut R e i)) a (y i)) := by
  induction i with
  | zero =>
    refine ⟨fun z hz ↦ ?_, by simp⟩
    obtain ⟨p, hp, h1⟩ := H.top z hz
    exact ⟨p, .inl hp, by rwa [cut_zero]⟩
  | succ i ih =>
    have ih := (ih (by omega)).1
    have hle : ∀ {a a'}, Ends (e (i + 1)) a a' →
        spE (cut R e i) ≤ spE (cut R e (i + 1)) ⊔ span ℚ {δ a - δ a'} := by
      intro a a' h; rw [cut_succ]; exact spE_erase_le h
    obtain ⟨t', ht', h1⟩ := ih (y (i + 1)) (C.yN Z (by omega) hi)
    have hsub : cut R e (i + 1) ⊆ R.erase (e (i + 1)) := cut_sub_erase (by omega) le_rfl
    have h2 : ¬ Join (spE (cut R e (i + 1))) (y (i + 1)) t' := by
      intro h2
      refine C.off (i + 1) (by omega) hi ?_
      rcases ht' with ht' | ⟨m, m1, m2, rfl⟩
      · exact Rt.mono ⟨t', ht', h2⟩ hsub
      · exact (C.on m (i + 1) m1 (by omega) hi).congr (h2.mono (spE_mono (coe_subset.2 hsub)))
    have h3 : ∃ a a', Ends (e (i + 1)) a a' ∧ Join (spE (cut R e (i + 1))) a (y (i + 1)) ∧
        Join (spE (cut R e (i + 1))) a' t' := by
      rcases join_sup_pair (graphic_spE _) (h1.mono (hle (.inl ⟨rfl, rfl⟩))) with h4 | h4 | h4
      · exact absurd h4 h2
      · exact ⟨_, _, .inl ⟨rfl, rfl⟩, h4.1.symm, h4.2⟩
      · exact ⟨_, _, .inr ⟨rfl, rfl⟩, h4.1.symm, h4.2⟩
    obtain ⟨a, a', h4, h5, h6⟩ := h3
    refine ⟨fun z hz ↦ ?_, fun _ ↦ ⟨a, a', h4, h5⟩⟩
    obtain ⟨t, ht, h7⟩ := ih z hz
    rcases join_sup_pair (graphic_spE _) (h7.mono (hle h4)) with h8 | h8 | h8
    · exact ⟨t, ht.succ, h8⟩
    · exact ⟨y (i + 1), .inr ⟨i + 1, by omega, le_rfl, rfl⟩, h8.1.trans h5⟩
    · exact ⟨t', ht'.succ, h8.1.trans h6⟩

variable (G : Hang c q R s e y w u β)

include G

omit H in
theorem short_one : (u 1).1 < c := by
  have h1 := G.ends; have h2 := G.β1; have h3 := C.y1; have h4 := Z.hq
  rcases h1 with h1 | h1 <;> omega

omit H in
theorem wc {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ l) : w m < c := by
  by_cases hm : m = 1
  · subst hm; exact G.w1
  · have := C.wq m (by omega) h2; have := Z.hq; omega

omit H in
theorem βN {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ l) : β m ≤ N := by
  by_cases hm : m = 1
  · subst hm; have := C.sN; have := G.β1; omega
  · rw [G.βm m (by omega)]; have := C.wc Z G h1 h2; have := Z.hcN; omega

omit Z H in
theorem uends {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ l) : Ends (u m) (y m) (β m) := by
  by_cases hm : m = 1
  · subst hm; exact G.ends
  · rw [G.um m (by omega), G.βm m (by omega), C.yeq m (by omega) h2]
    exact .inl ⟨by dsimp only; omega, rfl⟩

omit Z in
/-- The hooks have lengths that are not in the remaining state. -/
theorem u_new {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ i) (h3 : i ≤ l) : ∀ f ∈ cut R e i, f.1 ≠ (u m).1 := by
  intro f hf h4
  obtain ⟨h5, h6⟩ := mem_cut.1 hf
  by_cases hm : m = 1
  · subst hm; exact G.new f h5 h4
  · rw [G.um m (by omega)] at h4
    exact h6 (m - 1) (by omega) (by omega)
      (H.inj f h5 _ (C.mem (m - 1) (by omega) (by omega)) h4).symm

omit Z in
theorem u_inj {m j : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ l) (h3 : 1 ≤ j) (h4 : j ≤ l)
    (h : (u m).1 = (u j).1) : m = j := by
  by_cases hm : m = 1 <;> by_cases hj : j = 1
  · omega
  · subst hm; rw [G.um j (by omega)] at h
    exact (G.new (e (j - 1)) (C.mem _ (by omega) (by omega)) h.symm).elim
  · subst hj; rw [G.um m (by omega)] at h
    exact (G.new (e (m - 1)) (C.mem _ (by omega) (by omega)) h).elim
  · rw [G.um m (by omega), G.um j (by omega)] at h
    have := C.inj (m := m - 1) (j := j - 1) (by omega) (by omega) (by omega) (by omega)
      (H.inj _ (C.mem (m - 1) (by omega) (by omega)) _ (C.mem (j - 1) (by omega) (by omega)) h)
    omega

theorem β_root {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ i) (h3 : i ≤ l) :
    Join (spE (cut R e i)) (β m) (w m) := by
  by_cases hm : m = 1
  · subst hm
    obtain ⟨t, ht, h4⟩ := (C.pieces Z H i h3).1 (β 1) (C.βN Z G h1 (by omega))
    have hle : spE (cut R e i) ≤ spE R := spE_mono (coe_subset.2 cut_sub)
    rcases ht with ht | ⟨j, h5, h6, rfl⟩
    · have := H.root_unique ht G.w1 (h4.mono hle) G.root
      rwa [this] at h4
    · exfalso
      by_cases hj : j = 1
      · subst hj; exact G.ne ((h4.mono hle).symm.trans G.root)
      · exact C.not_join_y h5 h6 h3 (C.free1 _ G.β1.1 G.β1.2 j (by omega) (by omega)) h4
  · rw [G.βm m (by omega)]; exact .refl _

omit Z H in
theorem u_long {m : ℕ} (h1 : 2 ≤ m) (h2 : m ≤ l) : c ≤ (u m).1 := by
  rw [G.um m h1]; exact C.lo (m - 1) (by omega) (by omega)

omit H in
theorem u_hi {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ l) : (u m).1 ≤ N - c := by
  by_cases hm : m = 1
  · subst hm; have := C.short_one Z G; have := Z.hcN; omega
  · rw [G.um m (by omega)]; exact C.hi (m - 1) (by omega) (by omega)

/-- The states are trees with one root each. -/
theorem bas_hk (hi : i ≤ l) : Bas c N (b + 1) (hk (cut R e i) u i) := by
  have hc := C.short_one Z G
  refine ⟨fun f hf f' hf' hff ↦ ?_, fun f hf ↦ ?_, fun f h1 h2 ↦ ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · rcases mem_hk.1 hf with h1 | ⟨m, h1, h2, h3⟩ <;>
      rcases mem_hk.1 hf' with h1' | ⟨m', h1', h2', h3'⟩
    · exact H.inj f (cut_sub h1) f' (cut_sub h1') hff
    · subst h3'; exact absurd hff (C.u_new H G h1' h2' hi f h1)
    · subst h3; exact absurd hff.symm (C.u_new H G h1 h2 hi f' h1')
    · subst h3 h3'
      rw [C.u_inj H G h1 (by omega) h1' (by omega) hff]
  · rcases mem_hk.1 hf with h1 | ⟨m, h1, h2, h3⟩
    · exact H.bd f (cut_sub h1)
    · subst h3
      refine ⟨?_, (C.uends G h1 (by omega)).le (C.yN Z h1 (by omega))
        (C.βN Z G h1 (by omega))⟩
      by_cases hm : m = 1
      · subst hm; exact G.two
      · have := C.u_long G (m := m) (by omega) (by omega); have := G.two; omega
  · refine mem_hk.2 (.inl (mem_cut.2 ⟨H.frozen f h1 h2, fun m h3 h4 h5 ↦ ?_⟩))
    have := C.hi m h3 (by omega); rw [h5] at this; dsimp only at this; omega
  · have h1 : ({f ∈ hk (cut R e i) u i | f.1 < c} : Edges) ⊆ insert (u 1) {f ∈ R | f.1 < c} := by
      intro f hf
      obtain ⟨h1, h2⟩ := mem_filter.1 hf
      rcases mem_hk.1 h1 with h1 | ⟨m, h1, h3, rfl⟩
      · exact mem_insert_of_mem (mem_filter.2 ⟨cut_sub h1, h2⟩)
      · by_cases hm : m = 1
        · subst hm; exact mem_insert_self _ _
        · have := C.u_long G (m := m) (by omega) (by omega); omega
    exact (card_le_card h1).trans ((card_insert_le _ _).trans (Nat.succ_le_succ H.short))
  · have h1 : #(hk (cut R e i) u i) = #(cut R e i) + #((Icc 1 i).image u) := by
      refine card_union_of_disjoint (Finset.disjoint_left.2 fun f hf hf' ↦ ?_)
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hf'
      rw [mem_Icc] at hm
      exact C.u_new H G hm.1 hm.2 hi _ hf rfl
    have h2 : #((Icc 1 i).image u) = i := by
      rw [card_image_of_injOn, Nat.card_Icc]; · omega
      intro m hm j hj h
      rw [mem_coe, mem_Icc] at hm hj
      exact C.u_inj H G hm.1 (by omega) hj.1 (by omega) (congrArg Prod.fst h)
    have h3 : #((Icc 1 i).image e) = i := by
      rw [card_image_of_injOn, Nat.card_Icc]; · omega
      intro m hm j hj h
      rw [mem_coe, mem_Icc] at hm hj
      exact C.inj hm.1 (by omega) hj.1 (by omega) h
    have h4 : (Icc 1 i).image e ⊆ R := by
      intro f hf
      obtain ⟨m, hm, rfl⟩ := mem_image.1 hf
      rw [mem_Icc] at hm; exact C.mem m hm.1 (by omega)
    have h5 : #(cut R e i) = #R - #((Icc 1 i).image e) := card_sdiff_of_subset h4
    have h6 := card_le_card h4
    have h7 := H.card
    omega
  · have hle : spE (cut R e i) ≤ spE (hk (cut R e i) u i) :=
      spE_mono fun f hf ↦ mem_coe.2 (mem_hk.2 (.inl hf))
    obtain ⟨t, ht, h1⟩ := (C.pieces Z H i hi).1 x hx
    rcases ht with ht | ⟨m, h2, h3, rfl⟩
    · exact ⟨t, ht, h1.mono hle⟩
    · refine ⟨w m, C.wc Z G h2 (by omega), (h1.mono hle).trans (Join.trans (y := β m) ?_
        ((C.β_root Z H G h2 h3 hi).mono hle))⟩
      exact (C.uends G h2 (by omega)).join.1 (mem_spE (mem_coe.2 (mem_hk.2
        (.inr ⟨m, h2, h3, rfl⟩))))

/-- Each piece can be attached in another way. -/
theorem opt {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ i) (h3 : i ≤ l) (φ : ℕ) :
    Opt c N (cut R e i) u i y w m φ := by
  classical
  have hcN := Z.hcN
  have hqc := Z.hq
  have z1 := Z.h1
  have z2 := Z.h2
  have hc := C.short_one Z G
  have hle : spE (cut R e i) ≤ spE R := spE_mono (coe_subset.2 cut_sub)
  set D : Finset ℕ := ({f ∈ R | f.1 < c} : Edges).image Prod.fst ∪ {0, 1, φ, (u 1).1} with hD
  have hDc : #D ≤ b + 4 := (card_union_le _ _).trans
    (add_le_add (card_image_le.trans H.short) card_le_four)
  have hsh : ∀ x z, len x z ∉ D → len x z ≤ q →
      Short c (cut R e i) u i (len x z, min x z) φ := by
    intro x z h4 h5
    rw [hD, mem_union, not_or, mem_insert, mem_insert, mem_insert, mem_singleton] at h4
    obtain ⟨h6, h7⟩ := h4
    push Not at h7
    refine ⟨by dsimp only; omega, by dsimp only; omega, h7.2.2.1, fun f hf h8 ↦ ?_,
      fun j j1 j2 h8 ↦ ?_⟩
    · exact h6 (mem_image.2 ⟨f, mem_filter.2 ⟨cut_sub hf, by rw [h8]; dsimp only; omega⟩, h8⟩)
    · by_cases hj : j = 1
      · subst hj; exact h7.2.2.2 h8.symm
      · have := C.u_long G (m := j) (by omega) (by omega)
        rw [h8] at this; dsimp only at this; omega
  by_cases hm : m = 1
  · -- the first piece
    subst hm
    obtain ⟨r, hr, hr'⟩ := H.top (y 1) (C.yN Z le_rfl (by omega))
    have h4 : ∀ p, ∃ z, p ∈ rts c q R s → s ≤ z ∧ z ≤ s + q ∧ Join (spE R) z p := by
      intro p
      by_cases hp : p ∈ rts c q R s
      · obtain ⟨-, z, hz⟩ := mem_rts.1 hp; exact ⟨z, fun _ ↦ hz⟩
      · exact ⟨0, fun h ↦ absurd h hp⟩
    choose g hg using h4
    set P := (rts c q R s \ {w 1, r}) with hP
    have hPc : 2 * #D < #(P.image g) := by
      rw [card_image_of_injOn]
      · have h5 := le_card_sdiff {w 1, r} (rts c q R s)
        have h6 : #({w 1, r} : Finset ℕ) ≤ 2 := card_le_two
        have h7 := C.many
        rw [← hP] at h5
        omega
      · intro p hp p' hp' hpp
        have h5 := (mem_sdiff.1 (mem_coe.1 hp)).1
        have h5' := (mem_sdiff.1 (mem_coe.1 hp')).1
        exact H.root_unique (mem_rts.1 h5).1 (mem_rts.1 h5').1 (hg p h5).2.2
          (hpp ▸ (hg p' h5').2.2)
    obtain ⟨z, hz, h5⟩ := exists_len_notMem D _ (y 1) hPc
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨h6, h7⟩ := mem_sdiff.1 hp
    rw [mem_insert, mem_singleton, not_or] at h7
    obtain ⟨g1, g2, g3⟩ := hg p h6
    have hpc := (mem_rts.1 h6).1
    have gN : g p ≤ N := g2.trans C.sN
    refine .inr (.inl ⟨_, g p, p, hsh _ _ h5 (len_le C.y1.1 C.y1.2 g1 g2), ends_len _ _, gN, hpc,
      h7.1, ?_⟩)
    obtain ⟨t, ht, h8⟩ := (C.pieces Z H i h3).1 (g p) gN
    rcases ht with ht | ⟨j, h9, h10, rfl⟩
    · have := H.root_unique ht hpc (h8.mono hle) g3
      rwa [this] at h8
    · exfalso
      by_cases hj : j = 1
      · subst hj
        exact h7.2 (H.root_unique hpc hr g3 ((h8.mono hle).trans hr'))
      · exact C.not_join_y h9 h10 h3 (C.free1 _ g1 g2 j (by omega) (by omega)) h8
  · -- a later piece
    set f := (e (m - 1)).1 with hf
    have hfN : f ≤ N - c := C.hi (m - 1) (by omega) (by omega)
    set W := range (q + 1) \ insert (w m) (rts c q R f) with hW
    have hWc : 2 * #D < #(W.image (f + ·)) := by
      rw [card_image_of_injective _ (add_right_injective f)]
      have h5 := le_card_sdiff (insert (w m) (rts c q R f)) (range (q + 1))
      have h6 := card_insert_le (w m) (rts c q R f)
      have h7 := C.few m (by omega) (by omega)
      rw [← hf] at h7
      rw [card_range, ← hW] at h5
      omega
    obtain ⟨z, hz, h5⟩ := exists_len_notMem D _ (y m) hWc
    obtain ⟨w', hw', rfl⟩ := mem_image.1 hz
    rw [hW, mem_sdiff, mem_range, mem_insert, not_or, mem_rts] at hw'
    obtain ⟨h6, h7, h8⟩ := hw'
    have h9 : ¬ Rin R q f w' := fun h ↦ h8 ⟨by omega, h⟩
    have hy := C.yeq m (by omega) (by omega)
    have hwq := C.wq m (by omega) (by omega)
    rw [← hf] at hy
    have hum : (u m).1 = f := by rw [G.um m (by omega)]
    have hs := hsh _ _ h5 (len_le (s := f) (q := q) (by omega) (by omega) (by omega) (by omega))
    have hF : Ends (f, w') (f + w') w' := .inl ⟨by dsimp only; omega, rfl⟩
    obtain ⟨t, ht, h10⟩ := (C.pieces Z H i h3).1 (f + w') (by omega)
    rcases ht with ht | ⟨j, h11, h12, rfl⟩
    · refine .inr (.inl ⟨_, f + w', t, hs, ends_len _ _, by omega, ht, ?_, h10⟩)
      rintro rfl
      exact C.wr m (by omega) (by omega) ⟨f + w', by omega, by omega, h10.mono hle⟩
    · rcases lt_trichotomy j m with hj | rfl | hj
      · exact .inr (.inr ⟨_, f + w', j, (f, w'), w', hs, ends_len _ _, by omega, h11, hj, h10, hF,
          by omega, h7, hum.symm⟩)
      · exact .inl ⟨(f, w'), f + w', w', hF, by omega, by omega, h7, hum.symm, h10⟩
      · exact absurd h10 (C.not_join_y h11 h12 h3
          (C.free m j w' (by omega) hj (by omega) (by omega) h9))

theorem hook (hi : i ≤ l) {b' : ℕ} (hb : b + 1 ≤ b') : Hook c N b' (cut R e i) u i :=
  ⟨(C.bas_hk Z H G hi).mono hb, fun _ h1 h2 ↦ C.u_new H G h1 h2 hi,
    fun _ _ h1 h2 h3 h4 ↦ C.u_inj H G h1 (by omega) h3 (by omega)⟩

/-- **The chain theorem.** -/
theorem val_eq {k b' : ℕ} {v : Pos → Cls N} (hv : Val c N k b' v) (hk' : b + 5 ≤ k)
    (hb : b + 6 ≤ b') (i : ℕ) (hi : i ≤ l) : valE v R = valE v (hk (cut R e i) u i) := by
  induction i with
  | zero =>
    congr 1
    ext f
    rw [mem_hk, cut_zero]
    constructor
    · exact .inl
    · rintro (h | ⟨m, h1, h2, -⟩)
      exacts [h, by omega]
  | succ i ih =>
    rw [ih (by omega)]
    have h1 : hk (cut R e i) u i =
        hk (cut R e (i + 1)) (Function.update u (i + 1) (e (i + 1))) (i + 1) := by
      ext f
      rw [mem_hk, mem_hk, cut_succ, mem_erase]
      constructor
      · rintro (h | ⟨m, h1, h2, rfl⟩)
        · by_cases hf : f = e (i + 1)
          · exact .inr ⟨i + 1, by omega, le_rfl, by rw [Function.update_self, hf]⟩
          · exact .inl ⟨hf, h⟩
        · exact .inr ⟨m, h1, by omega, Function.update_of_ne (by omega) _ _⟩
      · rintro (h | ⟨m, h1, h2, rfl⟩)
        · exact .inl h.2
        · by_cases hm : m = i + 1
          · subst hm
            rw [Function.update_self]
            exact .inl (mem_cut.2 ⟨C.mem _ h1 hi, fun j h3 h4 h5 ↦ by
              have := C.inj h3 (by omega) h1 hi h5; omega⟩)
          · rw [Function.update_of_ne hm]; exact .inr ⟨m, h1, by omega, rfl⟩
    obtain ⟨a, a', h2, h3⟩ := (C.pieces Z H (i + 1) hi).2 (by omega)
    have heb := H.bd _ (C.mem (i + 1) (by omega) hi)
    have haN : a ≤ N ∧ a' ≤ N := by rcases h2 with h2 | h2 <;> omega
    have sys : Sys c N (b + 5) (cut R e (i + 1)) (i + 1) u y β w (e (i + 1)) a a' := by
      refine ⟨by omega, Z.hcN, ⟨?_, ?_, ?_⟩, C.hook Z H G hi (by omega), ?_,
        fun m a1 a2 ↦ C.uends G a1 (by omega), fun m a1 a2 ↦ C.yN Z a1 (by omega),
        fun m a1 a2 ↦ C.βN Z G a1 (by omega), fun m a1 a2 ↦ C.wc Z G a1 (by omega),
        fun m a1 a2 ↦ C.β_root Z H G a1 a2 hi, fun m a1 a2 ↦ C.u_long G a1 (by omega),
        fun m a1 a2 ↦ C.u_hi Z G a1 (by omega), C.lo _ (by omega) hi, C.hi _ (by omega) hi, h2,
        haN.1, haN.2, h3, fun m a1 a2 φ ↦ C.opt Z H G a1 a2 hi φ⟩
      · rw [← h1]; exact (C.bas_hk Z H G (by omega)).mono (by omega)
      · intro m a1 a2 f hf
        by_cases hm : m = i + 1
        · subst hm
          rw [Function.update_self]
          obtain ⟨h4, h5⟩ := mem_cut.1 hf
          exact fun h6 ↦ h5 _ a1 a2 (H.inj f h4 _ (C.mem _ a1 hi) h6).symm
        · rw [Function.update_of_ne hm]; exact C.u_new H G a1 a2 hi f hf
      · have key : ∀ m, 1 ≤ m → m ≤ i → (u m).1 ≠ (e (i + 1)).1 := by
          intro m a1 a2 h4
          by_cases hm : m = 1
          · subst hm; exact G.new _ (C.mem _ (by omega) hi) h4.symm
          · rw [G.um m (by omega)] at h4
            have := C.inj (m := m - 1) (j := i + 1) (by omega) (by omega) (by omega) hi
              (H.inj _ (C.mem _ (by omega) (by omega)) _ (C.mem _ (by omega) hi) h4)
            omega
        intro m j a1 a2 a3 a4 h4
        by_cases hm : m = i + 1 <;> by_cases hj : j = i + 1
        · omega
        · subst hm; rw [Function.update_self, Function.update_of_ne hj] at h4
          exact absurd h4.symm (key j a3 (by omega))
        · subst hj; rw [Function.update_self, Function.update_of_ne hm] at h4
          exact absurd h4 (key m a1 (by omega))
        · rw [Function.update_of_ne hm, Function.update_of_ne hj] at h4
          exact C.u_inj H G a1 (by omega) a3 (by omega) h4
      · have h4 : #{f ∈ cut R e (i + 1) | f.1 < c} ≤ #{f ∈ R | f.1 < c} :=
          card_le_card (filter_subset_filter _ cut_sub)
        have := H.short; omega
    rw [h1]
    exact sys.step hv hk' (by omega)

end Chain

end LittleGrasshopper.Sliding
