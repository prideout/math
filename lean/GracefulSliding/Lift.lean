/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Swap

/-!
# The exchange theorem

Two trees that differ only at the lengths 1 and `d` and contain almost all spokes are connected by
slides. If no common unit edge exists, we first hang two consecutive labels `p` and `p + 1` from the
two ends, so that `{p, p + 1}` is a common unit edge.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

variable {N C d : ℕ} {T T' : ℕ → ℕ}

theorem Sp_Icc_le {L : Submodule ℚ V} (hK : Sp ((Icc 2 N).erase d : Finset ℕ) T ≤ L)
    (hd : Join L (T d + d) (T d)) (h1 : Join L (T 1 + 1) (T 1)) :
    Sp (Icc 1 N : Finset ℕ) T ≤ L := by
  refine Sp_le fun e he ↦ ?_
  rw [mem_coe, mem_Icc] at he
  by_cases hed : e = d
  · subst hed; exact hd
  by_cases he1 : e = 1
  · subst he1; exact h1
  · exact hK (vec_mem_Sp (by simp; omega))

theorem tree_of_le (hT : Tree N T) (hb : ∀ d, 1 ≤ d → d ≤ N → T' d + d ≤ N)
    (h : Sp (Icc 1 N : Finset ℕ) T ≤ Sp (Icc 1 N : Finset ℕ) T') : Tree N T' :=
  tree_of_join hb fun _ hx ↦ (hT.join hx).mono h

/-- Two preparations with disjoint sets of spokes. -/
theorem transfer₂ {z₁ z₂ : ℕ} {G₁ G₂ : Finset ℕ} {q₁ q₂ : ℕ → ℕ} (hT : Tree N T) (hC : C ≤ N)
    (hd : Disjoint G₁ G₂) (hG : ∀ g ∈ G₁ ∪ G₂, 1 ≤ g ∧ g < C) (h0 : ∀ g ∈ G₁ ∪ G₂, T g = 0)
    (hz₁ : Join (Sp (Icc 1 N \ (G₁ ∪ G₂) : Finset ℕ) T) z₁ 0)
    (hz₂ : Join (Sp (Icc 1 N \ (G₁ ∪ G₂) : Finset ℕ) T) z₂ 0)
    (hq₁ : ReflTransGen (PStep C G₁ z₁) 0 q₁) (hq₂ : ReflTransGen (PStep C G₂ z₂) 0 q₂) :
    Linked N T (ov G₂ q₂ (ov G₁ q₁ T)) ∧ Tree N (ov G₂ q₂ (ov G₁ q₁ T)) := by
  have hG₁ : ∀ g ∈ G₁, 1 ≤ g ∧ g < C := fun g hg ↦ hG g (mem_union_left _ hg)
  have hG₂ : ∀ g ∈ G₂, 1 ≤ g ∧ g < C := fun g hg ↦ hG g (mem_union_right _ hg)
  have h01 : ∀ g ∈ G₁, T g = 0 := fun g hg ↦ h0 g (mem_union_left _ hg)
  have hz₁' : Join (Sp (Icc 1 N \ G₁ : Finset ℕ) T) z₁ 0 :=
    hz₁.mono (Sp_mono (by exact_mod_cast sdiff_subset_sdiff subset_rfl subset_union_left))
  have t1 := tree_ov hT hG₁ hC h01 hz₁' (good_of_path hG₁ hq₁)
  have h02 : ∀ g ∈ G₂, ov G₁ q₁ T g = 0 := fun g hg ↦ by
    rw [ov_notMem (Finset.disjoint_right.1 hd hg)]; exact h0 g (mem_union_right _ hg)
  have hz₂' : Join (Sp (Icc 1 N \ G₂ : Finset ℕ) (ov G₁ q₁ T)) z₂ 0 := by
    refine hz₂.mono (le_trans (Sp_mono ?_) (Sp_ov_le (G := G₁)))
    rw [sdiff_sdiff_left, union_comm G₂]
  exact ⟨(transfer hT hG₁ hC h01 hz₁' hq₁).trans (transfer t1 hG₂ hC h02 hz₂' hq₂),
    tree_ov t1 hG₂ hC h02 hz₂' (good_of_path hG₂ hq₂)⟩

/-- Finish with a common unit edge at `p`. -/
theorem linked_of_common {K Km : Submodule ℚ V} {G : Finset ℕ} {S S' : ℕ → ℕ}
    {a h h' c za zc p : ℕ} (hd2 : 2 ≤ d) (hdN : d ≤ N) (hS : Tree N S) (hS' : Tree N S')
    (hSS : ∀ e ∈ Icc 2 N, e ≠ d → S e = S' e) (hpN : p + 1 ≤ N)
    (hah : ∀ L, Join L a h ↔ Join L (S d + d) (S d))
    (hhc : ∀ L, Join L h' c ↔ Join L (S' d + d) (S' d))
    (hall : ∀ x ≤ N, Join (K ⊔ span ℚ {δ a - δ h} ⊔ span ℚ {δ h' - δ c}) x 0)
    (hhh : Join K h h') (hza : Join K za a) (hzc : Join K zc c)
    (hKm : Km ≤ Sp ((Icc 2 N).erase d : Finset ℕ) S) (hK : K ≤ Km ⊔ tie G)
    (hG : ∀ g ∈ G, Join (Sp ((Icc 2 N).erase d : Finset ℕ) S ⊔ tie {za, zc}) g 0)
    (hzz : Join (Sp ((Icc 2 N).erase d : Finset ℕ) S ⊔ span ℚ {δ (p + 1) - δ p}) za zc)
    (hc : za = 0 ∨ zc = 0 ∨ (Join Km za a ∧ Join Km h 0 ∧ Join Km zc c ∧ Join Km h' 0)) :
    Linked N S S' := by
  have hSS' : Sp ((Icc 2 N).erase d : Finset ℕ) S = Sp ((Icc 2 N).erase d : Finset ℕ) S' :=
    Sp_congr fun e he ↦ hSS e (by simp at he ⊢; omega) (by simp at he; omega)
  set M := Function.update S 1 p with hM
  set M' := Function.update S' 1 p with hM'
  have hMd : M d = S d := Function.update_of_ne (by omega) _ _
  have hMd' : M' d = S' d := Function.update_of_ne (by omega) _ _
  have hM1 : M 1 = p := Function.update_self _ _ _
  have hM1' : M' 1 = p := Function.update_self _ _ _
  have e1 : Sp ((Icc 2 N).erase d : Finset ℕ) S = Sp ((Icc 2 N).erase d : Finset ℕ) M :=
    Sp_congr fun e he ↦ (Function.update_of_ne (by simp at he; omega) _ _).symm
  have e1' : Sp ((Icc 2 N).erase d : Finset ℕ) S = Sp ((Icc 2 N).erase d : Finset ℕ) M' :=
    hSS'.trans (Sp_congr fun e he ↦ (Function.update_of_ne (by simp at he; omega) _ _).symm)
  have sub : (((Icc 2 N).erase d : Finset ℕ) : Set ℕ) ⊆ (Icc 1 N : Finset ℕ) := by
    intro x hx; simp at hx ⊢; omega
  have l1 : Sp ((Icc 2 N).erase d : Finset ℕ) S ≤ Sp (Icc 1 N : Finset ℕ) M := e1 ▸ Sp_mono sub
  have l1' : Sp ((Icc 2 N).erase d : Finset ℕ) S ≤ Sp (Icc 1 N : Finset ℕ) M' := e1' ▸ Sp_mono sub
  have u1 : span ℚ {δ (p + 1) - δ p} ≤ Sp (Icc 1 N : Finset ℕ) M := by
    rw [span_le, Set.singleton_subset_iff]
    have := vec_mem_Sp (p := M) (D := (Icc 1 N : Finset ℕ)) (d := 1) (by simp; omega)
    rwa [hM1] at this
  have u1' : span ℚ {δ (p + 1) - δ p} ≤ Sp (Icc 1 N : Finset ℕ) M' := by
    rw [span_le, Set.singleton_subset_iff]
    have := vec_mem_Sp (p := M') (D := (Icc 1 N : Finset ℕ)) (d := 1) (by simp; omega)
    rwa [hM1'] at this
  have d1 : Join (Sp (Icc 1 N : Finset ℕ) M) a h := by
    rw [hah, ← hMd]; exact vec_mem_Sp (by simp; omega)
  have d1' : Join (Sp (Icc 1 N : Finset ℕ) M') h' c := by
    rw [hhc, ← hMd']; exact vec_mem_Sp (by simp; omega)
  obtain ⟨k, k1, k2⟩ := final_join (hKm.trans l1) hK
    (fun g hg ↦ (hG g hg).mono (sup_le_sup l1 le_rfl)) (hzz.mono (sup_le l1 u1)) d1
    (hc.imp id (Or.imp id fun h ↦ ⟨h.1, h.2.1⟩))
  obtain ⟨k', k1', k2'⟩ := final_join (za := zc) (zc := za) (hKm.trans l1') hK
    (fun g hg ↦ by rw [Set.pair_comm]; exact (hG g hg).mono (sup_le_sup l1' le_rfl))
    (hzz.symm.mono (sup_le l1' u1')) d1'.symm
    (by rcases hc with h | h | h
        exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr ⟨h.2.2.1, h.2.2.2⟩)])
  have single : ∀ {L : Submodule ℚ V} {x y : ℕ}, Join L x y → span ℚ {δ x - δ y} ≤ L := by
    intro L x y h; rw [span_le, Set.singleton_subset_iff]; exact h
  have t : Tree N M := by
    refine tree_of_join (fun e h1 he ↦ ?_) fun x hx ↦ (hall x hx).mono
      (sup_le (sup_le k (single d1)) (single ?_))
    · by_cases he1 : e = 1
      · subst he1; rwa [hM1]
      · rw [hM, Function.update_of_ne he1]; exact hS.bound' h1 he
    · exact (hhh.mono k).symm.trans (d1.symm.trans ((hza.mono k).symm.trans
        (k1.trans (k2.symm.trans (hzc.mono k)))))
  have t' : Tree N M' := by
    refine tree_of_join (fun e h1 he ↦ ?_) fun x hx ↦ (hall x hx).mono
      (sup_le (sup_le k' (single ?_)) (single d1'))
    · by_cases he1 : e = 1
      · subst he1; rwa [hM1']
      · rw [hM', Function.update_of_ne he1]; exact hS'.bound' h1 he
    · exact (hza.mono k').symm.trans (k2'.trans (k1'.symm.trans
        ((hzc.mono k').trans (d1'.symm.trans (hhh.mono k').symm))))
  refine ((ReflTransGen.single (r := SStep N) ⟨hS, t, 1, fun e _ he ↦
    (Function.update_of_ne he _ _).symm⟩).tail ⟨t, t', d, fun e he hed ↦ ?_⟩).tail
    ⟨t', hS', 1, fun e _ he ↦ Function.update_of_ne he _ _⟩
  by_cases he1 : e = 1
  · subst he1; rw [hM1, hM1']
  · rw [hM, hM', Function.update_of_ne he1, Function.update_of_ne he1]
    exact hSS e (by rw [mem_Icc] at he ⊢; omega) hed

/-- The two positions of the changing edge share a tree of the common part, if they are not
parallel. -/
theorem exists_hub {K : Submodule ℚ V} (hK : Graphic K) {a₁ a₂ b₁ b₂ : ℕ}
    (hall : Join (K ⊔ span ℚ {δ a₁ - δ a₂} ⊔ span ℚ {δ b₁ - δ b₂}) a₁ b₁)
    (ha : ¬ Join K a₁ a₂) (hb : ¬ Join (K ⊔ span ℚ {δ a₁ - δ a₂}) b₁ b₂) :
    ∃ a h h' c, (∀ L, Join L a h ↔ Join L a₁ a₂) ∧ (∀ L, Join L h' c ↔ Join L b₁ b₂) ∧
      Join K h h' ∧ ¬ Join K a c ∧ (a = a₁ ∨ a = a₂) ∧ (c = b₁ ∨ c = b₂) := by
  have hc : ∀ L, Join L a₂ a₁ ↔ Join L a₁ a₂ := fun L ↦ join_comm
  have hc' : ∀ L, Join L b₂ b₁ ↔ Join L b₁ b₂ := fun L ↦ join_comm
  have key : ∀ b, Join (K ⊔ span ℚ {δ a₁ - δ a₂}) a₁ b → Join K a₁ b ∨ Join K a₂ b := by
    intro b h
    rcases join_sup_pair hK h with h | h | h
    exacts [.inl h, .inr h.2, absurd h.1 ha]
  have he : Join (K ⊔ span ℚ {δ a₁ - δ a₂}) a₁ a₂ := mem_sup_right (mem_span_singleton_self _)
  have hno : ∀ {a h h' c : ℕ}, (∀ L, Join L a h ↔ Join L a₁ a₂) →
      (∀ L, Join L h' c ↔ Join L b₁ b₂) → Join K h h' → ¬ Join K a c := by
    intro a h h' c h1 h2 h3 h4
    refine hb ((h2 _).1 ?_)
    exact (h3.symm.mono le_sup_left).trans ((((h1 _).2 he).symm).trans (h4.mono le_sup_left))
  have hor : Join (K ⊔ span ℚ {δ a₁ - δ a₂}) a₁ b₁ ∨ Join (K ⊔ span ℚ {δ a₁ - δ a₂}) a₁ b₂ := by
    rcases join_sup_pair (hK.sup (graphic_pair _ _)) hall with h | h | h
    exacts [.inl h, .inl h.1, .inr h.1]
  rcases hor with h | h <;> rcases key _ h with h | h
  · exact ⟨a₂, a₁, b₁, b₂, hc, fun _ ↦ .rfl, h, hno hc (fun _ ↦ .rfl) h, .inr rfl, .inr rfl⟩
  · exact ⟨a₁, a₂, b₁, b₂, fun _ ↦ .rfl, fun _ ↦ .rfl, h, hno (fun _ ↦ .rfl) (fun _ ↦ .rfl) h,
      .inl rfl, .inr rfl⟩
  · exact ⟨a₂, a₁, b₂, b₁, hc, hc', h, hno hc hc' h, .inr rfl, .inl rfl⟩
  · exact ⟨a₁, a₂, b₂, b₁, fun _ ↦ .rfl, hc', h, hno (fun _ ↦ .rfl) hc' h, .inl rfl, .inl rfl⟩

/-- If neither end contains 0, the hub does. -/
theorem hub_zero {K : Submodule ℚ V} (hK : Graphic K) {a h h' c : ℕ}
    (hall : Join (K ⊔ span ℚ {δ a - δ h} ⊔ span ℚ {δ h' - δ c}) h 0) (hh : Join K h h')
    (ha : ¬ Join K a 0) (hc : ¬ Join K c 0) : Join K h 0 := by
  by_contra h0
  have key : ∀ x, Join (K ⊔ span ℚ {δ a - δ h}) x 0 → Join K x 0 := by
    intro x hx
    rcases join_sup_pair hK hx with h | h | h
    exacts [h, absurd h.2 h0, absurd h.2 ha]
  rcases join_sup_pair (hK.sup (graphic_pair _ _)) hall with h | h | h
  exacts [h0 (key _ h), hc (key _ h.2), h0 (hh.trans (key _ h.2))]

end LittleGrasshopper.Sliding
