/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.ValueZero

/-!
# States as sets of edges

For the last part of the proof, a state is a finite set of edges, each given by its length and its
lower endpoint. We consider states in which each tree contains exactly one of the labels
`0, …, c - 1`, which we call its root.
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

/-- Edges as pairs of a length and a lower endpoint. -/
abbrev Edges : Type := Finset (ℕ × ℕ)

/-- The span of a set of edges. -/
def spE (E : Set (ℕ × ℕ)) : Submodule ℚ V := span ℚ ((fun e ↦ vec e.1 e.2) '' E)

variable {c N b : ℕ} {E E' : Edges} {e e' : ℕ × ℕ}

theorem graphic_spE (E : Set (ℕ × ℕ)) : Graphic (spE E) :=
  ⟨(fun e ↦ (e.2 + e.1, e.2)) '' E, by rw [Set.image_image]; rfl⟩

theorem spE_mono {A B : Set (ℕ × ℕ)} (h : A ⊆ B) : spE A ≤ spE B := span_mono (Set.image_mono h)

theorem mem_spE {A : Set (ℕ × ℕ)} (h : e ∈ A) : vec e.1 e.2 ∈ spE A := subset_span ⟨e, h, rfl⟩

theorem spE_le {A : Set (ℕ × ℕ)} {L : Submodule ℚ V} (h : ∀ e ∈ A, vec e.1 e.2 ∈ L) :
    spE A ≤ L := by
  rw [spE, span_le]; rintro _ ⟨e, he, rfl⟩; exact h e he

/-- The ends of an edge, in either order. -/
def Ends (e : ℕ × ℕ) (x y : ℕ) : Prop := (x = e.2 + e.1 ∧ y = e.2) ∨ (x = e.2 ∧ y = e.2 + e.1)

theorem Ends.join (h : Ends e x y) {L : Submodule ℚ V} : vec e.1 e.2 ∈ L ↔ Join L x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact join_comm

theorem Ends.symm {x y : ℕ} (h : Ends e x y) : Ends e y x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]

theorem Ends.le {x y : ℕ} (h : Ends e x y) (hx : x ≤ N) (hy : y ≤ N) : e.2 + e.1 ≤ N := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption

/-- The lengths. -/
def lens (E : Edges) : Finset ℕ := E.image Prod.fst

theorem mem_lens {d : ℕ} : d ∈ lens E ↔ ∃ e ∈ E, e.1 = d := mem_image

/-- The state of a set of edges. -/
def toPos (E : Edges) : Pos :=
  open scoped Classical in
  (lens E, fun d ↦ if h : ∃ q, (d, q) ∈ E then h.choose else 0)

/-- States in which each tree has exactly one root in `[0, c)`. -/
structure Bas (c N b : ℕ) (E : Edges) : Prop where
  inj : ∀ e ∈ E, ∀ e' ∈ E, e.1 = e'.1 → e = e'
  bd : ∀ e ∈ E, 2 ≤ e.1 ∧ e.2 + e.1 ≤ N
  frozen : ∀ f, N - c < f → f ≤ N → (f, 0) ∈ E
  short : #{e ∈ E | e.1 < c} ≤ b
  card : #E + c = N + 1
  top : ∀ x ≤ N, ∃ p < c, Join (spE E) x p

namespace Bas

theorem mono {b' : ℕ} (h : Bas c N b E) (hb : b ≤ b') : Bas c N b' E :=
  ⟨h.inj, h.bd, h.frozen, h.short.trans hb, h.card, h.top⟩

theorem pos_eq (h : ∀ e ∈ E, ∀ e' ∈ E, e.1 = e'.1 → e = e') (he : e ∈ E) :
    (toPos E).2 e.1 = e.2 := by
  classical
  have h1 : ∃ q, (e.1, q) ∈ E := ⟨e.2, he⟩
  have h2 : (toPos E).2 e.1 = h1.choose := dite_eq_left h1
  rw [h2]
  exact congrArg Prod.snd (h _ h1.choose_spec e he rfl)

theorem Sp_toPos (h : ∀ e ∈ E, ∀ e' ∈ E, e.1 = e'.1 → e = e') :
    Sp (toPos E).1 (toPos E).2 = spE E := by
  apply le_antisymm
  · refine Sp_le fun d hd ↦ ?_
    obtain ⟨e, he, rfl⟩ := mem_lens.1 (mem_coe.1 hd)
    rw [pos_eq h he]; exact mem_spE (mem_coe.2 he)
  · refine spE_le fun e he ↦ ?_
    rw [← pos_eq h (mem_coe.1 he)]
    exact vec_mem_Sp (mem_coe.2 (mem_lens.2 ⟨e, he, rfl⟩))

theorem card_lens (h : ∀ e ∈ E, ∀ e' ∈ E, e.1 = e'.1 → e = e') : #(lens E) = #E :=
  card_image_of_injOn fun e he e' he' ↦ h e he e' he'

variable (h : Bas c N b E)

include h

theorem c_le : c ≤ N + 1 := by have := h.card; omega

/-- The labels in `[0, c)` are representatives. -/
theorem reps : #(toPos E).1 + #(range c) ≤ N + 1 ∧
    ∀ x ≤ N, δ x ∈ Sp (toPos E).1 (toPos E).2 ⊔ Lab (range c : Set ℕ) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have h1 : #(toPos E).1 = #E := card_lens h.inj
    rw [h1, card_range, h.card]
  · obtain ⟨p, hp, h1⟩ := h.top x hx
    rw [Sp_toPos h.inj]
    exact mem_of_join (by simpa using hp) h1

theorem rooted : Rooted N (Set.Iio c) (toPos E).1 (toPos E).2 := by
  refine rooted_of_card (R := range c) (fun d hd ↦ ?_) (by intro x; simp) h.reps.1 h.reps.2
  obtain ⟨e, he, rfl⟩ := mem_lens.1 hd
  rw [pos_eq h.inj he]
  exact ⟨by have := (h.bd e he).1; omega, (h.bd e he).2⟩

/-- The root is unique. -/
theorem root_unique {x p p' : ℕ} (hp : p < c) (hp' : p' < c) (h1 : Join (spE E) x p)
    (h2 : Join (spE E) x p') : p = p' := by
  refine not_join_reps h.reps.1 h.reps.2 (mem_range.2 hp) (mem_range.2 hp') ?_
  rw [Sp_toPos h.inj]; exact h1.symm.trans h2

theorem indep (he : e ∈ E) : vec e.1 e.2 ∉ spE (E.erase e : Edges) := by
  have h1 := h.rooted.not_mem_erase (d := e.1) (mem_lens.2 ⟨e, he, rfl⟩)
  rw [pos_eq h.inj he] at h1
  refine fun h2 ↦ h1 (spE_le (L := Sp ((toPos E).1.erase e.1 : Finset ℕ) (toPos E).2)
    (fun e' he' ↦ ?_) h2)
  have h3 := mem_erase.1 (mem_coe.1 he')
  rw [← pos_eq h.inj h3.2]
  refine vec_mem_Sp (mem_coe.2 (mem_erase.2 ⟨fun h4 ↦ h3.1 (h.inj _ h3.2 _ he h4), ?_⟩))
  exact mem_lens.2 ⟨e', h3.2, rfl⟩

theorem sub_lens : lens E ⊆ Icc 2 N := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := mem_lens.1 hd
  have := h.bd e he
  rw [mem_Icc]; omega

theorem short_lens : #{d ∈ lens E | d < c} ≤ b := by
  refine le_trans ?_ h.short
  have : ({d ∈ lens E | d < c} : Finset ℕ) ⊆ ({e ∈ E | e.1 < c} : Edges).image Prod.fst := by
    intro d hd
    obtain ⟨h1, h2⟩ := mem_filter.1 hd
    obtain ⟨e, he, rfl⟩ := mem_lens.1 h1
    exact mem_image.2 ⟨e, mem_filter.2 ⟨he, h2⟩, rfl⟩
  exact (card_le_card this).trans card_image_le

/-- There are as many missing long lengths as short edges. -/
theorem miss : #(Icc c N \ lens E) ≤ b := by
  have h1 := h.short_lens
  have h2 : #(lens E) = #E := card_lens h.inj
  have h3 := h.card
  have h4 : lens E ⊆ (Icc c N ∩ lens E) ∪ {d ∈ lens E | d < c} := by
    intro d hd
    have := mem_Icc.1 (h.sub_lens hd)
    rw [mem_union, mem_inter, mem_Icc, mem_filter]
    by_cases hdc : d < c
    · exact .inr ⟨hd, hdc⟩
    · exact .inl ⟨by omega, hd⟩
  have h5 := (card_le_card h4).trans (card_union_le _ _)
  have h6 := card_sdiff_add_card_inter (Icc c N) (lens E)
  rw [Nat.card_Icc] at h6
  omega

theorem st : St c N b b (toPos E) := by
  refine ⟨h.sub_lens, h.rooted.mono fun x hx ↦ ?_, h.miss, h.short_lens, fun f h1 h2 ↦ ?_⟩
  · simp only [Set.mem_Iio, Set.mem_Iic] at hx ⊢; omega
  · have h3 := h.frozen f h1 h2
    exact ⟨mem_lens.2 ⟨_, h3, rfl⟩, pos_eq h.inj h3⟩

end Bas

/-- Sets of edges that differ only at the length `d`. -/
theorem adj_toPos {d : ℕ} (h : ∀ e ∈ E, ∀ e' ∈ E, e.1 = e'.1 → e = e')
    (h' : ∀ e ∈ E', ∀ e' ∈ E', e.1 = e'.1 → e = e') (hd : ∀ e : ℕ × ℕ, e.1 ≠ d → (e ∈ E ↔ e ∈ E')) :
    Adj (toPos E) (toPos E') := by
  refine ⟨d, ?_, fun f hf ↦ ?_⟩
  · ext f
    change f ∈ (lens E).erase d ↔ f ∈ (lens E').erase d
    rw [mem_erase, mem_erase, mem_lens, mem_lens]
    refine and_congr_right fun hfd ↦ ⟨?_, ?_⟩ <;> rintro ⟨e, he, rfl⟩
    exacts [⟨e, (hd e hfd).1 he, rfl⟩, ⟨e, (hd e hfd).2 he, rfl⟩]
  · obtain ⟨h1, h2⟩ := mem_erase.1 hf
    obtain ⟨e, he, rfl⟩ := mem_lens.1 h2
    rw [Bas.pos_eq h he, Bas.pos_eq h' ((hd e h1).1 he)]

/-- The value of a set of edges. -/
def valE (v : Pos → Cls N) (E : Edges) : Cls N := v (toPos E)

/-- Replace the edge `e` between `x` and `y`, where `y` is on the side of a root, by an edge `e'`
from the part of `x` to another part. -/
theorem Bas.swap {x y z z' p p' : ℕ} (h : Bas c N b E) (he : e ∈ E) (hxy : Ends e x y)
    (hzz : Ends e' z z') (hzN : z ≤ N) (hzN' : z' ≤ N)
    (h1 : Join (spE (E.erase e : Edges)) x z) (h2 : Join (spE (E.erase e : Edges)) y p)
    (h3 : Join (spE (E.erase e : Edges)) z' p') (hp : p < c) (hp' : p' < c)
    (hn : ∀ f ∈ E, f ≠ e → f.1 ≠ e'.1) (h2' : 2 ≤ e'.1) (he0 : e.1 ≤ N - c)
    (hs : #{f ∈ insert e' (E.erase e) | f.1 < c} ≤ b) : Bas c N b (insert e' (E.erase e)) := by
  set K := E.erase e with hK
  have hKE : (K : Set (ℕ × ℕ)) ⊆ E := by rw [hK]; simp
  have hKn : e' ∉ K := fun h4 ↦ hn e' (mem_of_mem_erase h4) (mem_erase.1 h4).1 rfl
  have hinj : ∀ f ∈ insert e' K, ∀ f' ∈ insert e' K, f.1 = f'.1 → f = f' := by
    intro f hf f' hf' hff
    rcases mem_insert.1 hf with h4 | h4 <;> rcases mem_insert.1 hf' with h5 | h5
    · rw [h4, h5]
    · rw [h4] at hff; exact absurd hff.symm (hn f' (mem_of_mem_erase h5) (mem_erase.1 h5).1)
    · rw [h5] at hff; exact absurd hff (hn f (mem_of_mem_erase h4) (mem_erase.1 h4).1)
    · exact h.inj f (mem_of_mem_erase h4) f' (mem_of_mem_erase h5) hff
  refine ⟨hinj, fun f hf ↦ ?_, fun f h4 h5 ↦ ?_, hs, ?_, fun w hw ↦ ?_⟩
  · rcases mem_insert.1 hf with rfl | hf
    · exact ⟨h2', hzz.le hzN hzN'⟩
    · exact h.bd f (mem_of_mem_erase hf)
  · refine mem_insert_of_mem (mem_erase.2 ⟨?_, h.frozen f h4 h5⟩)
    rintro rfl; dsimp only at he0; omega
  · rw [card_insert_of_notMem hKn, hK, card_erase_of_mem he]
    have := card_pos.2 ⟨e, he⟩; have := h.card; omega
  · have hle : spE K ≤ spE (insert e' K : Edges) := spE_mono (by simp)
    have ho : ∀ {u r}, r < c → Join (spE (insert e' K : Edges)) u r →
        δ u ∈ spE (insert e' K : Edges) ⊔ Lab (Set.Iio c) := fun hr h ↦ mem_of_join hr h
    have h4 : Join (spE (insert e' K : Edges)) x p' :=
      (h1.mono hle).trans ((hzz.join.1 (mem_spE (by simp))).trans (h3.mono hle))
    have h5 : spE E ≤ spE (insert e' K : Edges) ⊔ Lab (Set.Iio c) := by
      refine spE_le fun f hf ↦ ?_
      by_cases hfe : f = e
      · subst hfe
        exact hxy.join.2 (sub_mem (ho hp' h4) (ho hp (h2.mono hle)))
      · exact mem_sup_left (hle (mem_spE (mem_coe.2 (mem_erase.2 ⟨hfe, hf⟩))))
    obtain ⟨r, hr, h6⟩ := h.top w hw
    have h7 : δ w ∈ spE (insert e' K : Edges) ⊔ Lab (Set.Iio c) := by
      have := add_mem (h5 h6) (mem_sup_right (δ_mem_Lab (W := Set.Iio c) hr) :
        δ r ∈ spE (insert e' K : Edges) ⊔ Lab (Set.Iio c))
      rwa [sub_add_cancel] at this
    exact exists_join_of_mem (graphic_spE _) h7

/-- **Rehang** a part of a tree: replace the edge `e` between `x` and `y`, where `y` is on the side
of a root, by an edge `e'` from the part of `x` to another tree. -/
theorem Bas.rehang {k b' x y z z' p p' : ℕ} {v : Pos → Cls N} (hv : Val c N k b' v) (hk : b ≤ k)
    (hb : b + 1 ≤ b') (h : Bas c N b E) (he : e ∈ E) (hxy : Ends e x y)
    (hzz : Ends e' z z') (hzN : z ≤ N) (hzN' : z' ≤ N)
    (h1 : Join (spE (E.erase e : Edges)) x z) (h2 : Join (spE (E.erase e : Edges)) y p)
    (h3 : Join (spE (E.erase e : Edges)) z' p') (hp : p < c) (hp' : p' < c)
    (hn : ∀ f ∈ E, f ≠ e → f.1 ≠ e'.1) (h2' : 2 ≤ e'.1) (he0 : e.1 ≤ N - c)
    (hs : #{f ∈ insert e' (E.erase e) | f.1 < c} ≤ b) (hor : p ≠ p' ∨ e'.1 = e.1) :
    Bas c N b (insert e' (E.erase e)) ∧ valE v E = valE v (insert e' (E.erase e)) := by
  have hB := h.swap he hxy hzz hzN hzN' h1 h2 h3 hp hp' hn h2' he0 hs
  have hinj := hB.inj
  set K := E.erase e with hK
  have hKE : (K : Set (ℕ × ℕ)) ⊆ E := by rw [hK]; simp
  refine ⟨hB, ?_⟩
  by_cases hee : e'.1 = e.1
  · refine hv.adj _ _ (h.st.mono hk (by omega)) (hB.st.mono hk (by omega))
      (adj_toPos (d := e.1) h.inj hinj fun f hf ↦ ?_)
    have h4 : f ≠ e' := by rintro rfl; exact hf hee
    have h5 : f ≠ e := by rintro rfl; exact hf rfl
    rw [mem_insert, hK, mem_erase]; tauto
  have hpp := hor.resolve_right hee
  -- first insert the new edge
  have hnE : ∀ f ∈ E, f.1 ≠ e'.1 := by
    intro f hf
    by_cases hfe : f = e
    · subst hfe; exact fun h ↦ hee h.symm
    · exact hn f hf hfe
  have hinj' : ∀ f ∈ insert e' E, ∀ f' ∈ insert e' E, f.1 = f'.1 → f = f' := by
    intro f hf f' hf' hff
    rcases mem_insert.1 hf with h4 | h4 <;> rcases mem_insert.1 hf' with h5 | h5
    · rw [h4, h5]
    · rw [h4] at hff; exact absurd hff.symm (hnE f' h5)
    · rw [h5] at hff; exact absurd hff (hnE f h4)
    · exact h.inj f h4 f' h5 hff
  have hnj : ¬ Join (spE E) (e'.2 + e'.1) e'.2 := by
    intro h4
    have h5 : Join (spE E) z z' := hzz.join.1 h4
    have h6 : Join (spE E) x y := hxy.join.1 (mem_spE (mem_coe.2 he))
    have hle := spE_mono hKE
    exact hpp (h.root_unique hp hp' (h2.mono hle)
      (h6.symm.trans ((h1.mono hle).trans (h5.trans (h3.mono hle)))))
  have hd' : e'.1 ∉ (toPos E).1 := fun h4 ↦ by
    obtain ⟨f, hf, h5⟩ := mem_lens.1 h4; exact hnE f hf h5
  have hr := Rooted.insert h.st.rooted hd' (by omega) (hzz.le hzN hzN')
    (by rwa [Bas.Sp_toPos h.inj])
  have hpos : ∀ f ∈ insert e'.1 (toPos E).1,
      Function.update (toPos E).2 e'.1 e'.2 f = (toPos (insert e' E)).2 f := by
    intro f hf
    rcases mem_insert.1 hf with rfl | hf
    · rw [Function.update_self, Bas.pos_eq hinj' (mem_insert_self _ _)]
    · obtain ⟨g, hg, rfl⟩ := mem_lens.1 hf
      rw [Function.update_of_ne (hnE g hg), Bas.pos_eq h.inj hg,
        Bas.pos_eq hinj' (mem_insert_of_mem hg)]
  have hl : (toPos (insert e' E)).1 = insert e'.1 (toPos E).1 := image_insert _ _ _
  have hS : St c N b (b + 1) (toPos (insert e' E)) := by
    refine ⟨?_, ?_, ?_, ?_, fun f h4 h5 ↦ ?_⟩
    · rw [hl]
      refine insert_subset ?_ h.st.sub
      have := hzz.le hzN hzN'
      rw [mem_Icc]; omega
    · have := hr.congr hpos; rwa [← hl] at this
    · rw [hl]
      exact (card_le_card (sdiff_subset_sdiff subset_rfl (subset_insert _ _))).trans h.st.miss
    · rw [hl]
      refine (card_le_card (t := insert e'.1 {d ∈ (toPos E).1 | d < c}) fun d hd ↦ ?_).trans
        ((card_insert_le _ _).trans (Nat.succ_le_succ h.st.short))
      rw [mem_filter, mem_insert] at hd
      rw [mem_insert, mem_filter]; tauto
    · have h6 : (f, 0) ∈ insert e' E := mem_insert_of_mem (h.frozen f h4 h5)
      exact ⟨mem_lens.2 ⟨_, h6, rfl⟩, Bas.pos_eq hinj' h6⟩
  have a1 := hv.adj _ _ (h.st.mono hk (by omega)) (hS.mono hk hb)
    (adj_toPos (d := e'.1) h.inj hinj' fun f hf ↦ by
      have h4 : f ≠ e' := by rintro rfl; exact hf rfl
      rw [mem_insert]; tauto)
  have a2 := hv.adj _ _ (hS.mono hk hb) (hB.st.mono hk (by omega))
    (adj_toPos (d := e.1) hinj' hinj fun f hf ↦ by
      have h5 : f ≠ e := by rintro rfl; exact hf rfl
      rw [mem_insert, mem_insert, hK, mem_erase]; tauto)
  exact a1.trans a2

end LittleGrasshopper.Sliding
