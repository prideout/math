/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-! # Shortest paths for a relation -/

open Relation

namespace LittleGrasshopper.Sliding

variable {α : Type*} {r : α → α → Prop} {S P : α → Prop}

/-- A path of length `l` from `S` to `P`. -/
def IsPath (r : α → α → Prop) (S P : α → Prop) (l : ℕ) (g : ℕ → α) : Prop :=
  S (g 0) ∧ P (g l) ∧ ∀ i < l, r (g i) (g (i + 1))

theorem exists_isPath {x y : α} (hx : S x) (hy : P y) (h : ReflTransGen r x y) :
    ∃ l g, IsPath r S P l g := by
  have key : ∀ y, ReflTransGen r x y → ∃ (l : ℕ) (g : ℕ → α), g 0 = x ∧ g l = y ∧
      ∀ i < l, r (g i) (g (i + 1)) := by
    intro y h
    induction h with
    | refl => exact ⟨0, fun _ ↦ x, rfl, rfl, by simp⟩
    | @tail b z _ hbz ih =>
      obtain ⟨l, g, h0, hl, hg⟩ := ih
      refine ⟨l + 1, fun i ↦ if i ≤ l then g i else z, by simp [h0], by simp, fun i hi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · simpa [h.le, Nat.succ_le_of_lt h] using hg i h
      · subst h; simpa [hl] using hbz
  obtain ⟨l, g, h0, hl, hg⟩ := key y h
  exact ⟨l, g, h0 ▸ hx, hl ▸ hy, hg⟩

/-- Leave out `s` elements after `g i`. -/
theorem IsPath.splice {l i s : ℕ} {g : ℕ → α} (h : IsPath r S P l g) (hi : i + s ≤ l)
    (h1 : i + s < l → r (g i) (g (i + 1 + s))) (h2 : i + s = l → P (g i)) :
    IsPath r S P (l - s) fun m ↦ if m ≤ i then g m else g (m + s) := by
  refine ⟨by simpa using h.1, ?_, fun m hm ↦ ?_⟩
  · by_cases he : i + s = l
    · have : l - s = i := by omega
      simpa [this] using h2 he
    · have h3 : ¬ l - s ≤ i := by omega
      have h4 : l - s + s = l := by omega
      simpa [h3, h4] using h.2.1
  · rcases lt_trichotomy m i with hmi | rfl | hmi
    · have h3 : m + 1 ≤ i := hmi
      simpa [h3, hmi.le] using h.2.2 m (by omega)
    · simpa using h1 (by omega)
    · have h3 : ¬ m ≤ i := by omega
      have h4 : ¬ m + 1 ≤ i := by omega
      have h5 := h.2.2 (m + s) (by omega)
      have h6 : m + s + 1 = m + 1 + s := by omega
      simpa [h3, h4, h6] using h5

/-- A shortest path has no shortcuts. -/
theorem exists_shortest {x y : α} (hx : S x) (hy : P y) (h : ReflTransGen r x y) :
    ∃ l g, IsPath r S P l g ∧ (∀ i < l, ¬ P (g i)) ∧ (∀ i, 0 < i → i ≤ l → ¬ S (g i)) ∧
      (∀ i j, i + 1 < j → j ≤ l → ¬ r (g i) (g j)) ∧
      ∀ i j, i ≤ l → j ≤ l → g i = g j → i = j := by
  classical
  have hex : ∃ l, ∃ g, IsPath r S P l g := exists_isPath hx hy h
  obtain ⟨g, hg⟩ := Nat.find_spec hex
  set l := Nat.find hex with hl
  have hmin : ∀ m < l, ∀ g', ¬ IsPath r S P m g' := fun m hm g' h' ↦ Nat.find_min hex hm ⟨g', h'⟩
  have hinj : ∀ i j, i < j → j ≤ l → g i ≠ g j := by
    intro i j hij hj he
    refine hmin (l - (j - i)) (by omega) _
      (hg.splice (i := i) (s := j - i) (by omega) (fun h1 ↦ ?_) fun h1 ↦ ?_)
    · have h2 : i + 1 + (j - i) = j + 1 := by omega
      rw [h2, he]; exact hg.2.2 j (by omega)
    · have h2 : j = l := by omega
      rw [he, h2]; exact hg.2.1
  refine ⟨l, g, hg, fun i hi h1 ↦ ?_, fun i h0 hi h1 ↦ ?_, fun i j hij hj h1 ↦ ?_,
    fun i j hi hj he ↦ ?_⟩
  · exact hmin i hi g ⟨hg.1, h1, fun m hm ↦ hg.2.2 m (by omega)⟩
  · refine hmin (l - i) (by omega) (fun m ↦ g (m + i)) ⟨by simpa using h1, ?_, fun m hm ↦ ?_⟩
    · have : l - i + i = l := by omega
      simpa [this] using hg.2.1
    · have h2 := hg.2.2 (m + i) (by omega)
      have h3 : m + i + 1 = m + 1 + i := by omega
      rwa [h3] at h2
  · refine hmin (l - (j - i - 1)) (by omega) _
      (hg.splice (i := i) (s := j - i - 1) (by omega) (fun _ ↦ ?_) fun h2 ↦ by omega)
    have h2 : i + 1 + (j - i - 1) = j := by omega
    rwa [h2]
  · rcases lt_trichotomy i j with h1 | h1 | h1
    exacts [absurd he (hinj i j h1 hj), h1, absurd he.symm (hinj j i h1 hi)]

end LittleGrasshopper.Sliding
