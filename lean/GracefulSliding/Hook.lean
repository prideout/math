/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Edges

/-!
# Pieces and hooks

A state consists of a fixed set `K₀` of edges and of `i` further edges `h 1, …, h i`, the hooks.
Each hook attaches one piece to the rest.
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

variable {c N b i : ℕ} {K₀ : Edges} {h : ℕ → ℕ × ℕ}

/-- The state with the hooks `h 1, …, h i`. -/
def hk (K₀ : Edges) (h : ℕ → ℕ × ℕ) (i : ℕ) : Edges := K₀ ∪ (Icc 1 i).image h

theorem mem_hk {e : ℕ × ℕ} : e ∈ hk K₀ h i ↔ e ∈ K₀ ∨ ∃ m, 1 ≤ m ∧ m ≤ i ∧ h m = e := by
  simp [hk, and_assoc]

/-- The edges in `K₀` and the hooks except for `h j` and `h i`. -/
def low (K₀ : Edges) (h : ℕ → ℕ × ℕ) (i j : ℕ) : Set (ℕ × ℕ) :=
  (K₀ : Set (ℕ × ℕ)) ∪ h '' {m | 1 ≤ m ∧ m < i ∧ m ≠ j}

/-- The hooks have different lengths. -/
structure Hook (c N b : ℕ) (K₀ : Edges) (h : ℕ → ℕ × ℕ) (i : ℕ) : Prop where
  bas : Bas c N b (hk K₀ h i)
  new : ∀ j, 1 ≤ j → j ≤ i → ∀ e ∈ K₀, e.1 ≠ (h j).1
  inj : ∀ j j', 1 ≤ j → j ≤ i → 1 ≤ j' → j' ≤ i → (h j).1 = (h j').1 → j = j'

theorem K₀_le_low {j : ℕ} : spE K₀ ≤ spE (low K₀ h i j) := spE_mono Set.subset_union_left

theorem mem_low {j m : ℕ} (h1 : 1 ≤ m) (h2 : m < i) (h3 : m ≠ j) : h m ∈ low K₀ h i j :=
  .inr ⟨m, ⟨h1, h2, h3⟩, rfl⟩

namespace Hook

variable (H : Hook c N b K₀ h i)

include H

theorem erase_eq {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ i) :
    (((hk K₀ h i).erase (h j) : Edges) : Set (ℕ × ℕ)) =
      (K₀ : Set (ℕ × ℕ)) ∪ h '' {m | 1 ≤ m ∧ m ≤ i ∧ m ≠ j} := by
  ext e
  rw [mem_coe, mem_erase, mem_hk]
  constructor
  · rintro ⟨h3, h4 | ⟨m, h4, h5, rfl⟩⟩
    · exact .inl h4
    · exact .inr ⟨m, ⟨h4, h5, by rintro rfl; exact h3 rfl⟩, rfl⟩
  · rintro (h3 | ⟨m, ⟨h3, h4, h5⟩, rfl⟩)
    · exact ⟨by rintro rfl; exact H.new j h1 h2 _ h3 rfl, .inl h3⟩
    · exact ⟨fun h6 ↦ h5 (H.inj m j h3 h4 h1 h2 (by rw [h6])), .inr ⟨m, h3, h4, rfl⟩⟩

theorem update_eq {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ i) (e' : ℕ × ℕ) :
    hk K₀ (Function.update h j e') i = insert e' ((hk K₀ h i).erase (h j)) := by
  ext e
  rw [mem_insert, ← mem_coe (s := (hk K₀ h i).erase (h j)), H.erase_eq h1 h2, mem_hk]
  constructor
  · rintro (h3 | ⟨m, h3, h4, rfl⟩)
    · exact .inr (.inl h3)
    · by_cases hm : m = j
      · subst hm; rw [Function.update_self]; exact .inl rfl
      · rw [Function.update_of_ne hm]; exact .inr (.inr ⟨m, ⟨h3, h4, hm⟩, rfl⟩)
  · rintro (rfl | h3 | ⟨m, ⟨h3, h4, h5⟩, rfl⟩)
    · exact .inr ⟨j, h1, h2, Function.update_self _ _ _⟩
    · exact .inl h3
    · exact .inr ⟨m, h3, h4, Function.update_of_ne h5 _ _⟩

/-- Replace a hook. -/
theorem rehang {k b' j x y z z' p p' : ℕ} {e' : ℕ × ℕ} {v : Pos → Cls N} (hv : Val c N k b' v)
    (hk' : b ≤ k) (hb : b + 1 ≤ b') (h1 : 1 ≤ j) (h2 : j ≤ i)
    (hxy : Ends (h j) x y) (hzz : Ends e' z z') (hzN : z ≤ N) (hzN' : z' ≤ N)
    (j1 : Join (spE ((K₀ : Set (ℕ × ℕ)) ∪ h '' {m | 1 ≤ m ∧ m ≤ i ∧ m ≠ j})) x z)
    (j2 : Join (spE ((K₀ : Set (ℕ × ℕ)) ∪ h '' {m | 1 ≤ m ∧ m ≤ i ∧ m ≠ j})) y p)
    (j3 : Join (spE ((K₀ : Set (ℕ × ℕ)) ∪ h '' {m | 1 ≤ m ∧ m ≤ i ∧ m ≠ j})) z' p')
    (hp : p < c) (hp' : p' < c) (n1 : ∀ e ∈ K₀, e.1 ≠ e'.1)
    (n2 : ∀ m, 1 ≤ m → m ≤ i → m ≠ j → (h m).1 ≠ e'.1) (h2' : 2 ≤ e'.1)
    (he0 : (h j).1 ≤ N - c) (hK : #{e ∈ K₀ | e.1 < c} + 5 ≤ b) (S : Finset ℕ) (hS : #S ≤ 5)
    (hs : ∀ m, 1 ≤ m → m ≤ i → (Function.update h j e' m).1 < c → m ∈ S)
    (hor : p ≠ p' ∨ e'.1 = (h j).1) :
    Hook c N b K₀ (Function.update h j e') i ∧
      valE v (hk K₀ h i) = valE v (hk K₀ (Function.update h j e') i) := by
  have hmem : h j ∈ hk K₀ h i := mem_hk.2 (.inr ⟨j, h1, h2, rfl⟩)
  have hcard : #{f ∈ insert e' ((hk K₀ h i).erase (h j)) | f.1 < c} ≤ b := by
    rw [← H.update_eq h1 h2]
    have h3 : ({f ∈ hk K₀ (Function.update h j e') i | f.1 < c} : Edges) ⊆
        {e ∈ K₀ | e.1 < c} ∪ S.image (Function.update h j e') := by
      intro f hf
      obtain ⟨h4, h5⟩ := mem_filter.1 hf
      rcases mem_hk.1 h4 with h4 | ⟨m, h6, h7, rfl⟩
      · exact mem_union_left _ (mem_filter.2 ⟨h4, h5⟩)
      · exact mem_union_right _ (mem_image_of_mem _ (hs m h6 h7 h5))
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    have h5 := card_image_le (s := S) (f := Function.update h j e')
    omega
  obtain ⟨h3, h4⟩ := H.bas.rehang hv hk' hb hmem hxy hzz hzN hzN'
    (by rwa [H.erase_eq h1 h2]) (by rwa [H.erase_eq h1 h2]) (by rwa [H.erase_eq h1 h2]) hp hp'
    (fun f hf hfe ↦ by
      rcases mem_hk.1 hf with h4 | ⟨m, h4, h5, rfl⟩
      · exact n1 f h4
      · exact n2 m h4 h5 (by rintro rfl; exact hfe rfl)) h2' he0 hcard hor
  rw [← H.update_eq h1 h2] at h3 h4
  refine ⟨⟨h3, fun m h5 h6 e he ↦ ?_, fun m m' h5 h6 h7 h8 h9 ↦ ?_⟩, h4⟩
  · by_cases hm : m = j
    · subst hm; rw [Function.update_self]; exact n1 e he
    · rw [Function.update_of_ne hm]; exact H.new m h5 h6 e he
  · by_cases hm : m = j <;> by_cases hm' : m' = j
    · rw [hm, hm']
    · subst hm; rw [Function.update_self, Function.update_of_ne hm'] at h9
      exact absurd h9.symm (n2 m' h7 h8 hm')
    · subst hm'; rw [Function.update_self, Function.update_of_ne hm] at h9
      exact absurd h9 (n2 m h5 h6 hm)
    · rw [Function.update_of_ne hm, Function.update_of_ne hm'] at h9
      exact H.inj m m' h5 h6 h7 h8 h9

end Hook

theorem low_sub {e : ℕ × ℕ} {j : ℕ} : low K₀ h i j ⊆
    (K₀ : Set (ℕ × ℕ)) ∪ Function.update h i e '' {m | 1 ≤ m ∧ m ≤ i ∧ m ≠ j} := by
  rintro f (hf | ⟨m, ⟨h1, h2, h3⟩, rfl⟩)
  · exact .inl hf
  · exact .inr ⟨m, ⟨h1, h2.le, h3⟩, Function.update_of_ne h2.ne _ _⟩

theorem low_eq {e : ℕ × ℕ} : (K₀ : Set (ℕ × ℕ)) ∪
    Function.update h i e '' {m | 1 ≤ m ∧ m ≤ i ∧ m ≠ i} = low K₀ h i i := by
  refine Set.Subset.antisymm ?_ low_sub
  rintro f (hf | ⟨m, ⟨h1, h2, h3⟩, rfl⟩)
  · exact .inl hf
  · exact .inr ⟨m, ⟨h1, by omega, h3⟩, (Function.update_of_ne h3 _ _).symm⟩

end LittleGrasshopper.Sliding
