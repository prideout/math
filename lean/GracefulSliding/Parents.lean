/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Edges

/-!
# Parent edges

Every label from `c` on has a parent edge, which is the first edge on the path to its root. We also
define the chains of edges that are used to replace an edge by a spoke.
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

variable {c N b : ℕ} {E E' : Edges} {e e' : ℕ × ℕ}

/-- The label `z` is joined to a root. -/
def Rt (c : ℕ) (E : Edges) (z : ℕ) : Prop := ∃ p < c, Join (spE E) z p

theorem Rt.mono {z : ℕ} (h : Rt c E z) (hE : E ⊆ E') : Rt c E' z :=
  h.imp fun _ hp ↦ ⟨hp.1, hp.2.mono (spE_mono (coe_subset.2 hE))⟩

theorem Rt.congr {z z' : ℕ} (h : Rt c E z) (hz : Join (spE E) z' z) : Rt c E z' :=
  h.imp fun _ hp ↦ ⟨hp.1, hz.trans hp.2⟩

theorem spE_erase_le {a a' : ℕ} (h : Ends e a a') :
    spE E ≤ spE (E.erase e : Edges) ⊔ span ℚ {δ a - δ a'} := by
  refine spE_le fun f hf ↦ ?_
  by_cases hfe : f = e
  · subst hfe; exact h.join.2 (mem_sup_right (mem_span_singleton_self _))
  · exact mem_sup_left (mem_spE (mem_coe.2 (mem_erase.2 ⟨hfe, hf⟩)))

/-- Each label is the lower end of at most one edge. -/
theorem child_unique {a a' a'' : ℕ} (he : e ∈ E) (h1 : Ends e a a') (h2 : ¬ Rt c (E.erase e) a)
    (h3 : Rt c (E.erase e) a') (h1' : Ends e' a a'') (h2' : ¬ Rt c (E.erase e') a) : e = e' := by
  by_contra hne
  obtain ⟨p, hp, h4⟩ := h3
  have hK : (E.erase e).erase e' ⊆ E.erase e' := erase_subset_erase _ (erase_subset _ _)
  have hj : Join (spE (E.erase e' : Edges)) a a' :=
    h1.join.1 (mem_spE (mem_coe.2 (mem_erase.2 ⟨hne, he⟩)))
  rcases join_sup_pair (graphic_spE _) (h4.mono (spE_erase_le h1')) with h5 | h5 | h5
  · exact h2' (Rt.congr (Rt.mono ⟨p, hp, h5⟩ hK) hj)
  · exact h2 (Rt.congr ⟨p, hp, h4⟩ (h5.1.symm.mono (spE_mono (by simp))))
  · exact h2 (Rt.mono ⟨p, hp, h5.2⟩ (erase_subset _ _))

namespace Bas

variable (h : Bas c N b E)

include h

/-- One end of an edge is separated from the roots without this edge, and the other is not. -/
theorem exists_child (he : e ∈ E) :
    ∃ a a', Ends e a a' ∧ ¬ Rt c (E.erase e) a ∧ Rt c (E.erase e) a' := by
  have hle := spE_erase_le (E := E) (e := e) (.inl ⟨rfl, rfl⟩)
  have hi : ¬ Join (spE (E.erase e : Edges)) (e.2 + e.1) e.2 := h.indep he
  have hj : Join (spE E) (e.2 + e.1) e.2 := mem_spE (mem_coe.2 he)
  have key : Rt c (E.erase e) (e.2 + e.1) → Rt c (E.erase e) e.2 → False := by
    rintro ⟨p, hp, h1⟩ ⟨p', hp', h2⟩
    have hm : spE (E.erase e : Edges) ≤ spE E := spE_mono (by simp)
    have := h.root_unique hp hp' (h1.mono hm) (hj.trans (h2.mono hm))
    subst this
    exact hi (h1.trans h2.symm)
  obtain ⟨p, hp, h1⟩ := h.top (e.2 + e.1) (h.bd e he).2
  by_cases h2 : Rt c (E.erase e) e.2
  · exact ⟨_, _, .inl ⟨rfl, rfl⟩, fun h3 ↦ key h3 h2, h2⟩
  · refine ⟨_, _, .inr ⟨rfl, rfl⟩, h2, ?_⟩
    rcases join_sup_pair (graphic_spE _) (h1.mono hle) with h3 | h3 | h3
    · exact ⟨p, hp, h3⟩
    · exact absurd ⟨p, hp, h3.2⟩ h2
    · exact absurd h3.1 hi

theorem off_range {y : ℕ} (he0 : e.1 ≤ N - c) (hy : y ≤ N) (h1 : ¬ Rt c (E.erase e) y) :
    c ≤ y ∧ y ≤ N - c := by
  constructor
  · by_contra h2; exact h1 ⟨y, by omega, .refl _⟩
  · by_contra h2
    refine h1 ⟨0, by omega, ?_⟩
    have h3 := h.frozen y (by omega) hy
    have h4 : (y, 0) ∈ E.erase e := mem_erase.2 ⟨by rintro rfl; exact h2 he0, h3⟩
    exact Ends.join (e := (y, 0)) (.inl ⟨by simp, rfl⟩) |>.1 (mem_spE (mem_coe.2 h4))

/-- Every label from `c` on has a parent edge. -/
theorem exists_parent {x : ℕ} (h1 : c ≤ x) (h2 : x ≤ N) :
    ∃ e ∈ E, ∃ a', Ends e x a' ∧ ¬ Rt c (E.erase e) x ∧ Rt c (E.erase e) a' := by
  classical
  have h3 := fun e (he : e ∈ E) ↦ h.exists_child he
  choose! ch pa hc using h3
  have h4 : E.image ch = Icc c N := by
    refine eq_of_subset_of_card_le (fun a ha ↦ ?_) ?_
    · obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      obtain ⟨h5, h6, -⟩ := hc e he
      rw [mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra h7; exact h6 ⟨ch e, by omega, .refl _⟩
      · have := (h.bd e he).2
        rcases h5 with h5 | h5 <;> omega
    · rw [card_image_of_injOn, Nat.card_Icc]
      · have := h.card; omega
      · intro e he e' he' hee
        obtain ⟨h5, h6, h7⟩ := hc e he
        obtain ⟨h5', h6', -⟩ := hc e' he'
        rw [← hee] at h5' h6'
        exact child_unique he h5 h6 h7 h5' h6'
  have h5 : x ∈ E.image ch := by rw [h4, mem_Icc]; exact ⟨h1, h2⟩
  obtain ⟨e, he, rfl⟩ := mem_image.1 h5
  exact ⟨e, he, pa e, hc e he⟩

end Bas

/-! ### Roots of intervals -/

/-- `p` is the root of a label in `[f, f + q]`. -/
def Rin (E : Edges) (q f p : ℕ) : Prop := ∃ z, f ≤ z ∧ z ≤ f + q ∧ Join (spE E) z p

/-- The roots of the labels in `[f, f + q]`. -/
def rts (c q : ℕ) (E : Edges) (f : ℕ) : Finset ℕ :=
  open scoped Classical in {p ∈ range c | Rin E q f p}

theorem mem_rts {q f p : ℕ} : p ∈ rts c q E f ↔ p < c ∧ Rin E q f p := by
  classical simp [rts]

/-! ### Chains -/

/-- A chain of edges `e 1, …, e l`. The label `y m` is separated from the roots without `e m`, but
not without a later edge. From `m = 2` on, it can be attached to the label `w m` by an edge that has
the length of `e (m - 1)`. -/
structure Chain (c N q κ : ℕ) (R : Edges) (l s : ℕ) (e : ℕ → ℕ × ℕ) (y w : ℕ → ℕ) : Prop where
  mem : ∀ m, 1 ≤ m → m ≤ l → e m ∈ R
  lo : ∀ m, 1 ≤ m → m ≤ l → c ≤ (e m).1
  hi : ∀ m, 1 ≤ m → m ≤ l → (e m).1 ≤ N - c
  off : ∀ m, 1 ≤ m → m ≤ l → ¬ Rt c (R.erase (e m)) (y m)
  on : ∀ m j, 1 ≤ m → m < j → j ≤ l → Rt c (R.erase (e j)) (y m)
  yeq : ∀ m, 2 ≤ m → m ≤ l → y m = (e (m - 1)).1 + w m
  wq : ∀ m, 2 ≤ m → m ≤ l → w m ≤ q
  wr : ∀ m, 2 ≤ m → m ≤ l → ¬ Rin R q (e (m - 1)).1 (w m)
  free : ∀ m j w', 2 ≤ m → m < j → j ≤ l → w' ≤ q → ¬ Rin R q (e (m - 1)).1 w' →
    Rt c (R.erase (e j)) ((e (m - 1)).1 + w')
  few : ∀ m, 2 ≤ m → m ≤ l → #(rts c q R (e (m - 1)).1) ≤ κ
  sN : s + q ≤ N
  y1 : s ≤ y 1 ∧ y 1 ≤ s + q
  many : κ ≤ #(rts c q R s)
  free1 : ∀ z, s ≤ z → z ≤ s + q → ∀ j, 2 ≤ j → j ≤ l → Rt c (R.erase (e j)) z

/-- The sizes of the constants. -/
structure Size (c N q κ b : ℕ) : Prop where
  hcN : 2 * c ≤ N
  hq : q < c
  h1 : 2 * b + 11 ≤ κ
  h2 : κ + 2 * b + 11 ≤ q

end LittleGrasshopper.Sliding
