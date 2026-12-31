/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Value

/-!
# The value of a state without missing long lengths
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

variable {c N k b : ℕ} {D : Finset ℕ} {p p' : ℕ → ℕ}

theorem Sp_insert_update_le {d q : ℕ} (hd : d ∉ D) :
    Sp (insert d D : Finset ℕ) (Function.update p d q) ≤
      Sp D p ⊔ span ℚ {δ (q + d) - δ q} := by
  refine Sp_le fun e he ↦ ?_
  rcases mem_insert.1 (mem_coe.1 he) with rfl | he'
  · rw [Function.update_self]; exact mem_sup_right (mem_span_singleton_self _)
  · rw [Function.update_of_ne (ne_of_mem_of_not_mem he' hd)]
    exact mem_sup_left (vec_mem_Sp he')

/-- Two lengths that connect given labels through a third label. -/
theorem exists_connector {w w' : ℕ} (hw : w ≤ c) (hw' : w' ≤ c) (hne : w ≠ w')
    (h : St c N k b (D, p)) (h' : St c N k b (D, p')) (hcN : 2 * c ≤ N) (hc : 20 * b + 40 ≤ c) :
    ∃ v ≤ c, Alone c D p v ∧ Alone c D p' v ∧ v ≠ w ∧ v ≠ w' ∧ 2 ≤ len v w ∧ 2 ≤ len v w' ∧
      len v w < c ∧ len v w' < c ∧ len v w ∉ D ∧ len v w' ∉ D ∧ len v w ≠ len v w' := by
  classical
  set S : Finset ℕ := {e ∈ D | e < c} ∪ {0, 1, c} with hS
  have hSc : #S ≤ b + 3 :=
    (card_union_le _ _).trans (add_le_add h.short card_le_three)
  set B : Finset ℕ := ({a ∈ Iic c | ¬ Alone c D p' a} : Finset ℕ) ∪ (insert ((w + w') / 2)
    ((S.image (w + ·) ∪ S.image (w - ·)) ∪ (S.image (w' + ·) ∪ S.image (w' - ·)))) with hB
  have hBc : #B ≤ (2 * b + 2) + (1 + 4 * (b + 3)) := by
    have h1 := card_not_alone (by omega) h'.rooted h'.sub h'.short
    have h2 : ∀ f : ℕ → ℕ, #(S.image f) ≤ b + 3 := fun f ↦ card_image_le.trans hSc
    refine (card_union_le _ _).trans (add_le_add h1 ((card_insert_le _ _).trans ?_))
    have h3 := card_union_le (S.image (w + ·) ∪ S.image (w - ·))
      (S.image (w' + ·) ∪ S.image (w' - ·))
    have h4 := card_union_le (S.image (w + ·)) (S.image (w - ·))
    have h5 := card_union_le (S.image (w' + ·)) (S.image (w' - ·))
    have := h2 (w + ·); have := h2 (w - ·); have := h2 (w' + ·); have := h2 (w' - ·)
    omega
  obtain ⟨v, hv, hvB, hal, -⟩ := exists_generic (by omega) h.rooted h.sub h.short ∅ B (Iic c)
    subset_rfl (by rw [Nat.card_Iic, card_empty]; omega)
  rw [mem_Iic] at hv
  rw [hB, mem_union, mem_insert, not_or, not_or] at hvB
  obtain ⟨h1, h2, h3⟩ := hvB
  have hal' : Alone c D p' v := by
    by_contra h4; exact h1 (mem_filter.2 ⟨by simpa using hv, h4⟩)
  rw [mem_union, not_or, mem_union, mem_union, not_or, not_or] at h3
  have key : ∀ u, v ∉ S.image (u + ·) → v ∉ S.image (u - ·) → len v u ∉ S := by
    intro u h4 h5 h6
    rcases le_total u v with h7 | h7
    · refine h4 (mem_image.2 ⟨_, h6, ?_⟩)
      unfold len; omega
    · refine h5 (mem_image.2 ⟨_, h6, ?_⟩)
      unfold len; omega
  have k1 := key w h3.1.1 h3.1.2
  have k2 := key w' h3.2.1 h3.2.2
  have hS' : ∀ e ≤ c, e ∉ S → 2 ≤ e ∧ e < c ∧ e ∉ D := by
    intro e he heS
    rw [hS, mem_union, mem_filter, mem_insert, mem_insert, mem_singleton] at heS
    push Not at heS
    obtain ⟨a1, a2, a3, a4⟩ := heS
    have hec : e < c := by omega
    exact ⟨by omega, hec, fun hD ↦ absurd (a1 hD) (by omega)⟩
  obtain ⟨a1, a2, a3⟩ := hS' _ (by unfold len; omega) k1
  obtain ⟨b1, b2, b3⟩ := hS' _ (by unfold len; omega) k2
  refine ⟨v, hv, hal, hal', ?_, ?_, a1, b1, a2, b2, a3, b3, ?_⟩ <;> unfold len at * <;> omega

/-- Connect two trees by two short edges. -/
theorem St.connect {w w' v : ℕ} (h : St c N k b (D, p)) (hcN : 2 * c ≤ N) (hw : w ≤ c)
    (hw' : w' ≤ c) (hv : v ≤ c) (hal : Alone c D p v) (hvw : v ≠ w) (hvw' : v ≠ w')
    (hww : ¬ Join (Sp D p) w w') (h1 : 2 ≤ len v w) (h1' : 2 ≤ len v w') (h2 : len v w < c)
    (h2' : len v w' < c) (h3 : len v w ∉ D) (h3' : len v w' ∉ D) (hne : len v w ≠ len v w') :
    St c N k (b + 2) (insert (len v w') (insert (len v w) D),
      Function.update (Function.update p (len v w) (min v w)) (len v w') (min v w')) := by
  have hb : ∀ u ≤ c, min v u + len v u ≤ N := fun u hu ↦ by unfold len; omega
  have hn : ¬ Join (Sp D p) v w := fun h ↦ hvw (hal w hw h.symm).symm
  have s1 := h.insert_short h1 h3 h2 (hb w hw) (by rwa [join_len])
  refine s1.insert_short h1' ?_ h2' (hb w' hw') ?_
  · rw [mem_insert, not_or]; exact ⟨hne.symm, h3'⟩
  · rw [join_len]
    intro hj
    have hj' : Join (Sp D p ⊔ span ℚ {δ v - δ w}) v w' := by
      refine hj.mono ((Sp_insert_update_le h3).trans (sup_le le_sup_left ?_))
      rw [span_le, Set.singleton_subset_iff]
      exact join_len.2 (mem_sup_right (mem_span_singleton_self _))
    rcases join_sup_pair (graphic_Sp _ _) hj' with h | h | h
    · exact hvw' (hal w' hw' h.symm).symm
    · exact hww h.2
    · exact hn h.1

theorem join_connected {w w' v d : ℕ} (hd : d ∈ D) (h3 : len v w ∉ D) (h3' : len v w' ∉ D)
    (hne : len v w ≠ len v w') :
    Join (Sp ((insert (len v w') (insert (len v w) D)).erase d : Finset ℕ)
      (Function.update (Function.update p (len v w) (min v w)) (len v w') (min v w'))) w w' := by
  have hdw : len v w ≠ d := by rintro rfl; exact h3 hd
  have hdw' : len v w' ≠ d := by rintro rfl; exact h3' hd
  set P := Function.update (Function.update p (len v w) (min v w)) (len v w') (min v w') with hP
  set D₁ := (insert (len v w') (insert (len v w) D)).erase d with hD₁
  have h1 : Join (Sp D₁ P) v w := by
    rw [← join_len]
    have := vec_mem_Sp (p := P) (D := (D₁ : Set ℕ)) (d := len v w) (by simp [hD₁, hdw])
    rwa [hP, Function.update_of_ne hne, Function.update_self] at this
  have h2 : Join (Sp D₁ P) v w' := by
    rw [← join_len]
    have := vec_mem_Sp (p := P) (D := (D₁ : Set ℕ)) (d := len v w') (by simp [hD₁, hdw'])
    rwa [hP, Function.update_self] at this
  exact h1.symm.trans h2

/-- Two edges at the same length, for the same remaining forest `K`, with ends `x, y` and
`x', y'`. If one end of each is not in the same tree as any end of the other edge, it has a label
in `[0, c]`. -/
theorem exists_root_off {K : Submodule ℚ V} {x x' y' : ℕ} (hK : Graphic K)
    (h : ∃ w ≤ c, Join (K ⊔ span ℚ {δ x' - δ y'}) x w) (h1 : ¬ Join K x x')
    (h2 : ¬ Join K x y') : ∃ w ≤ c, Join K x w := by
  obtain ⟨w, hw, h⟩ := h
  rcases join_sup_pair hK h with h | h | h
  exacts [⟨w, hw, h⟩, absurd h.1 h1, absurd h.1 h2]

theorem Sp_split {d x y : ℕ} (hd : d ∈ D) (hxy : ∀ L, Join L x y ↔ Join L (p d + d) (p d)) :
    Sp D p = Sp (D.erase d : Finset ℕ) p ⊔ span ℚ {δ x - δ y} := by
  apply le_antisymm
  · refine Sp_le fun e he ↦ ?_
    by_cases hed : e = d
    · subst hed; exact (hxy _).1 (mem_sup_right (mem_span_singleton_self _))
    · exact mem_sup_left (vec_mem_Sp (by simpa [hed] using he))
  · refine sup_le (Sp_mono (by simp)) ?_
    rw [span_le, Set.singleton_subset_iff]
    exact (hxy _).2 (vec_mem_Sp (mem_coe.2 hd))

/-- A function on states is compatible with forgetting an edge and with parallel exchanges. -/
structure PreVal (c N k b : ℕ) (v : Pos → Cls N) : Prop where
  anti : ∀ F F', St c N k b F → St c N k b F' → F'.1 ⊆ F.1 → (∀ e ∈ F'.1, F'.2 e = F.2 e) →
    v F' = v F
  parallel : ∀ D p p' d, St c N k b (D, p) → St c N k b (D, p') → d ∈ D →
    (∀ e ∈ D, e ≠ d → p e = p' e) → Join (Sp D p) (p' d + d) (p' d) → v (D, p) = v (D, p')

section

variable {v : Pos → Cls N} {d : ℕ}

/-- Connect the trees of `x` and `x'` by a short path, without changing the value. -/
theorem PreVal.connect {b₀ x x' : ℕ} (hv : PreVal c N k b₀ v) (hb : b + 2 ≤ b₀)
    (h : St c N k b (D, p)) (h' : St c N k b (D, p')) (hcN : 2 * c ≤ N) (hc : 20 * b + 40 ≤ c)
    (hd : d ∈ D) (he : ∀ e ∈ D, e ≠ d → p e = p' e)
    (hx : ∃ w ≤ c, Join (Sp (D.erase d : Finset ℕ) p) x w)
    (hx' : ∃ w ≤ c, Join (Sp (D.erase d : Finset ℕ) p) x' w)
    (hn : ¬ Join (Sp D p) x x') (hn' : ¬ Join (Sp D p') x x') :
    ∃ D₁ p₁ p₁', St c N k (b + 2) (D₁, p₁) ∧ St c N k (b + 2) (D₁, p₁') ∧ D ⊆ D₁ ∧
      (∀ e ∈ D, p₁ e = p e) ∧ (∀ e ∈ D, p₁' e = p' e) ∧ (∀ e ∈ D₁, e ≠ d → p₁ e = p₁' e) ∧
      Join (Sp (D₁.erase d : Finset ℕ) p₁) x x' ∧ v (D, p) = v (D₁, p₁) ∧
      v (D, p') = v (D₁, p₁') := by
  obtain ⟨w, hw, hxw⟩ := hx
  obtain ⟨w', hw', hxw'⟩ := hx'
  have hK : Sp (D.erase d : Finset ℕ) p = Sp (D.erase d : Finset ℕ) p' :=
    Sp_congr fun e h ↦ he e (mem_of_mem_erase (mem_coe.1 h)) (mem_erase.1 (mem_coe.1 h)).1
  have hle : Sp (D.erase d : Finset ℕ) p ≤ Sp D p := Sp_mono (by simp)
  have hle' : Sp (D.erase d : Finset ℕ) p ≤ Sp D p' := hK ▸ Sp_mono (by simp)
  have hww : ¬ Join (Sp D p) w w' := fun h ↦
    hn ((hxw.mono hle).trans (h.trans (hxw'.mono hle).symm))
  have hww' : ¬ Join (Sp D p') w w' := fun h ↦
    hn' ((hxw.mono hle').trans (h.trans (hxw'.mono hle').symm))
  have hne : w ≠ w' := by rintro rfl; exact hww (.refl _)
  obtain ⟨u, hu, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ :=
    exists_connector hw hw' hne h h' hcN hc
  have s := h.connect hcN hw hw' hu a1 a3 a4 hww a5 a6 a7 a8 a9 a10 a11
  have s' := h'.connect hcN hw hw' hu a2 a3 a4 hww' a5 a6 a7 a8 a9 a10 a11
  have agree : ∀ (r : ℕ → ℕ), ∀ e ∈ D, Function.update (Function.update r (len u w) (min u w))
      (len u w') (min u w') e = r e := fun r e he ↦ by
    rw [Function.update_of_ne (by rintro rfl; exact a10 he),
      Function.update_of_ne (by rintro rfl; exact a9 he)]
  have hsub : D ⊆ insert (len u w') (insert (len u w) D) :=
    (subset_insert _ _).trans (subset_insert _ _)
  refine ⟨_, _, _, s, s', hsub, agree p, agree p', fun e h1 hed ↦ ?_, ?_, ?_, ?_⟩
  · by_cases h2 : e = len u w'
    · subst h2; simp only [Function.update_self]
    rw [Function.update_of_ne h2, Function.update_of_ne h2]
    by_cases h3 : e = len u w
    · subst h3; simp only [Function.update_self]
    rw [Function.update_of_ne h3, Function.update_of_ne h3]
    exact he e (by simpa [h2, h3] using h1) hed
  · have hl : Sp (D.erase d : Finset ℕ) p ≤
        Sp ((insert (len u w') (insert (len u w) D)).erase d : Finset ℕ)
          (Function.update (Function.update p (len u w) (min u w)) (len u w') (min u w')) := by
      rw [Sp_congr fun e h ↦ (agree p e (mem_of_mem_erase (mem_coe.1 h))).symm]
      exact Sp_mono (by exact_mod_cast erase_subset_erase d hsub)
    exact (hxw.mono hl).trans ((join_connected hd a9 a10 a11).trans (hxw'.mono hl).symm)
  · exact hv.anti _ (D, p) (s.mono le_rfl hb) (h.mono le_rfl (by omega)) hsub
      fun e he ↦ (agree p e he).symm
  · exact hv.anti _ (D, p') (s'.mono le_rfl hb) (h'.mono le_rfl (by omega)) hsub
      fun e he ↦ (agree p' e he).symm

/-- Exchange two edges with a common end. -/
theorem PreVal.exchange₁ {b₀ x y x' y' : ℕ} (hv : PreVal c N k b₀ v) (hb : b + 2 ≤ b₀)
    (h : St c N k b (D, p)) (h' : St c N k b (D, p')) (hcN : 2 * c ≤ N) (hc : 20 * b + 40 ≤ c)
    (hd : d ∈ D) (he : ∀ e ∈ D, e ≠ d → p e = p' e)
    (hxy : ∀ L, Join L x y ↔ Join L (p d + d) (p d))
    (hxy' : ∀ L, Join L x' y' ↔ Join L (p' d + d) (p' d)) (hxN : y ≤ N) (hxN' : y' ≤ N)
    (hxx : Join (Sp (D.erase d : Finset ℕ) p) x x') : v (D, p) = v (D, p') := by
  have hK : Sp (D.erase d : Finset ℕ) p = Sp (D.erase d : Finset ℕ) p' :=
    Sp_congr fun e h ↦ he e (mem_of_mem_erase (mem_coe.1 h)) (mem_erase.1 (mem_coe.1 h)).1
  have hS := Sp_split hd hxy
  have hS' := Sp_split hd hxy'
  rw [← hK] at hS'
  set K := Sp (D.erase d : Finset ℕ) p with hKdef
  have hKg : Graphic K := graphic_Sp _ _
  have hi : ¬ Join K x y := by rw [hxy]; exact h.rooted.not_mem_erase hd
  have hi' : ¬ Join K x' y' := by rw [hxy', hK]; exact h'.rooted.not_mem_erase hd
  by_cases hyy : Join K y y'
  · refine hv.parallel D p p' d (h.mono le_rfl (by omega)) (h'.mono le_rfl (by omega)) hd he ?_
    rw [← hxy', hS]
    have h1 : Join (K ⊔ span ℚ {δ x - δ y}) x y := mem_sup_right (mem_span_singleton_self _)
    exact (hxx.symm.mono le_sup_left).trans (h1.trans (hyy.mono le_sup_left))
  have r : ∃ w ≤ c, Join K y w := by
    refine exists_root_off (x' := x') (y' := y') hKg ?_ (fun h ↦ hi (hxx.trans h.symm)) hyy
    rw [← hS']; obtain ⟨w, hw, h⟩ := h'.rooted.exists_root hxN; exact ⟨w, hw, h⟩
  have r' : ∃ w ≤ c, Join K y' w := by
    refine exists_root_off (x' := x) (y' := y) hKg ?_ (fun h ↦ hi' (hxx.symm.trans h.symm))
      fun h ↦ hyy h.symm
    rw [← hS]; obtain ⟨w, hw, h⟩ := h.rooted.exists_root hxN'; exact ⟨w, hw, h⟩
  have n : ¬ Join (Sp D p) y y' := by
    rw [hS]; intro hj
    rcases join_sup_pair hKg hj with h | h | h
    exacts [hyy h, hyy h.2, hi' (hxx.symm.trans h.2)]
  have n' : ¬ Join (Sp D p') y y' := by
    rw [hS']; intro hj
    rcases join_sup_pair hKg hj with h | h | h
    exacts [hyy h, hi (hxx.trans h.1.symm), hyy h.1]
  obtain ⟨D₁, p₁, p₁', s, s', hsub, e1, e2, e3, e4, e5, e6⟩ :=
    hv.connect hb h h' hcN hc hd he r r' n n'
  rw [e5, e6]
  refine hv.parallel D₁ p₁ p₁' d (s.mono le_rfl hb) (s'.mono le_rfl hb) (hsub hd) e3 ?_
  rw [e2 d hd, ← hxy']
  have hl : Sp (D.erase d : Finset ℕ) p ≤ Sp (D₁.erase d : Finset ℕ) p₁ := by
    rw [Sp_congr fun e h ↦ (e1 e (mem_of_mem_erase (mem_coe.1 h))).symm]
    exact Sp_mono (by exact_mod_cast erase_subset_erase d hsub)
  have hl' : Sp (D₁.erase d : Finset ℕ) p₁ ≤ Sp D₁ p₁ := Sp_mono (by simp)
  have e7 : Join (Sp D₁ p₁) x y := by
    rw [hxy, ← e1 d hd]; exact vec_mem_Sp (mem_coe.2 (hsub hd))
  exact (hxx.symm.mono (hl.trans hl')).trans (e7.trans (e4.mono hl'))

/-- Exchange any two edges. -/
theorem PreVal.exchange {b₀ : ℕ} (hv : PreVal c N k b₀ v) (hb : b + 4 ≤ b₀)
    (h : St c N k b (D, p)) (h' : St c N k b (D, p')) (hcN : 2 * c ≤ N) (hc : 20 * b + 80 ≤ c)
    (hd : d ∈ D) (he : ∀ e ∈ D, e ≠ d → p e = p' e) : v (D, p) = v (D, p') := by
  have hb1 := (h.rooted.bound d hd).2
  have hb1' := (h'.rooted.bound d hd).2
  dsimp only at hb1 hb1'
  have hK : Sp (D.erase d : Finset ℕ) p = Sp (D.erase d : Finset ℕ) p' :=
    Sp_congr fun e h ↦ he e (mem_of_mem_erase (mem_coe.1 h)) (mem_erase.1 (mem_coe.1 h)).1
  by_cases c1 : Join (Sp (D.erase d : Finset ℕ) p) (p d + d) (p' d + d)
  · exact hv.exchange₁ (by omega) h h' hcN (by omega) hd he (fun _ ↦ .rfl) (fun _ ↦ .rfl)
      (by omega) (by omega) c1
  by_cases c2 : Join (Sp (D.erase d : Finset ℕ) p) (p d + d) (p' d)
  · exact hv.exchange₁ (by omega) h h' hcN (by omega) hd he (fun _ ↦ .rfl) (fun _ ↦ join_comm)
      (by omega) (by omega) c2
  by_cases c3 : Join (Sp (D.erase d : Finset ℕ) p) (p d) (p' d + d)
  · exact hv.exchange₁ (by omega) h h' hcN (by omega) hd he (fun _ ↦ join_comm) (fun _ ↦ .rfl)
      (by omega) (by omega) c3
  have hS := Sp_split (p := p) hd fun _ ↦ .rfl
  have hS' := Sp_split (p := p') hd fun _ ↦ .rfl
  rw [← hK] at hS'
  have hi : ¬ Join (Sp (D.erase d : Finset ℕ) p) (p d + d) (p d) := h.rooted.not_mem_erase hd
  have hi' : ¬ Join (Sp (D.erase d : Finset ℕ) p) (p' d + d) (p' d) := by
    rw [hK]; exact h'.rooted.not_mem_erase hd
  set K := Sp (D.erase d : Finset ℕ) p with hKdef
  have hKg : Graphic K := graphic_Sp _ _
  have r : ∃ w ≤ c, Join K (p d + d) w := by
    refine exists_root_off (x' := p' d + d) (y' := p' d) hKg ?_ c1 c2
    rw [← hS']; obtain ⟨w, hw, h⟩ := h'.rooted.exists_root hb1; exact ⟨w, hw, h⟩
  have r' : ∃ w ≤ c, Join K (p' d + d) w := by
    refine exists_root_off (x' := p d + d) (y' := p d) hKg ?_ (fun h ↦ c1 h.symm) fun h ↦ c3 h.symm
    rw [← hS]; obtain ⟨w, hw, h⟩ := h.rooted.exists_root hb1'; exact ⟨w, hw, h⟩
  have n : ¬ Join (Sp D p) (p d + d) (p' d + d) := by
    rw [hS]; intro hj
    rcases join_sup_pair hKg hj with h | h | h
    exacts [c1 h, c3 h.2, hi h.1]
  have n' : ¬ Join (Sp D p') (p d + d) (p' d + d) := by
    rw [hS']; intro hj
    rcases join_sup_pair hKg hj with h | h | h
    exacts [c1 h, c1 h.1, c2 h.1]
  obtain ⟨D₁, p₁, p₁', s, s', hsub, e1, e2, e3, e4, e5, e6⟩ :=
    hv.connect (by omega) h h' hcN (by omega) hd he r r' n n'
  rw [e5, e6]
  exact hv.exchange₁ (x := p d + d) (y := p d) (x' := p' d + d) (y' := p' d) (by omega) s s' hcN
    (by omega) (hsub hd) e3 (fun _ ↦ by rw [e1 d hd]) (fun _ ↦ by rw [e2 d hd]) (by omega)
    (by omega) e4

/-- Adjacent states have the same value. -/
theorem PreVal.adj {b₀ : ℕ} (hv : PreVal c N k b₀ v) (hb : b + 4 ≤ b₀) (hcN : 2 * c ≤ N)
    (hc : 20 * b + 80 ≤ c) {F F' : Pos} (h : St c N k b F) (h' : St c N k b F')
    (ha : Adj F F') : v F = v F' := by
  obtain ⟨D, p⟩ := F
  obtain ⟨D', p'⟩ := F'
  obtain ⟨d, h1, h2⟩ := ha
  dsimp only at h1 h2
  have hs := h.mono (b' := b₀) le_rfl (by omega)
  have hs' := h'.mono (b' := b₀) le_rfl (by omega)
  by_cases hd : d ∈ D <;> by_cases hd' : d ∈ D'
  · obtain rfl : D = D' := by rw [← insert_erase hd, h1, insert_erase hd']
    exact hv.exchange hb h h' hcN hc hd fun e he hed ↦ h2 e (mem_erase.2 ⟨hed, he⟩)
  · rw [erase_eq_of_notMem hd'] at h1
    exact (hv.anti (D, p) (D', p') hs hs' (h1 ▸ erase_subset _ _)
      fun e he ↦ (h2 e (h1 ▸ he)).symm).symm
  · rw [erase_eq_of_notMem hd] at h1 h2
    exact hv.anti (D', p') (D, p) hs' hs (h1 ▸ erase_subset _ _) fun e he ↦ h2 e he
  · rw [erase_eq_of_notMem hd] at h1 h2
    rw [erase_eq_of_notMem hd'] at h1
    subst h1
    exact hv.anti (D, p') (D, p) hs' hs subset_rfl fun e he ↦ h2 e he

end

/-! ### Trees with short spokes -/

/-- The longest edges of a tree with short spokes are spokes. -/
theorem Tree.frozen {T : ℕ → ℕ} (h : Tree N T) (hcN : 2 * c ≤ N)
    (h0 : ∀ j, 1 ≤ j → j < c → T j = 0) (e : ℕ) (he : N - c < e) (heN : e ≤ N) : T e = 0 := by
  induction hi : N - e using Nat.strong_induction_on generalizing e with
  | _ i ih =>
    by_contra hq
    have hb := h.bound' (d := e) (by omega) heN
    have h1 : Join (Sp ((Icc 1 N).erase e : Finset ℕ) T) (T e) 0 :=
      join_spoke (by simp; omega) (h0 _ (by omega) (by omega))
    have h2 : Join (Sp ((Icc 1 N).erase e : Finset ℕ) T) (T e + e) 0 :=
      join_spoke (by simp; omega) (ih (N - (T e + e)) (by omega) (T e + e) (by omega) hb rfl)
    exact h.not_mem_erase (d := e) (by simp; omega) (h2.trans h1.symm)

theorem Tree.st {T : ℕ → ℕ} (h : Tree N T) (hc : 2 ≤ c) (hcN : 2 * c ≤ N)
    (h0 : ∀ j, 1 ≤ j → j < c → T j = 0) : St c N 0 0 (Icc c N, T) := by
  refine ⟨Icc_subset_Icc hc le_rfl, ?_, by simp, ?_, fun e h1 h2 ↦
    ⟨by rw [mem_Icc]; omega, h.frozen hcN h0 e h1 h2⟩⟩
  · refine ⟨fun d hd ↦ h.bound d (by simp at hd ⊢; omega), h.indep.mono ?_, fun x hx ↦ ?_⟩
    · intro e he; simp at he ⊢; omega
    · refine sup_le (Sp_le fun e he ↦ ?_) ((Lab_mono (W := {0}) (W' := Set.Iic c)
        (by simp)).trans le_sup_right) (h.top x hx)
      rw [mem_coe, mem_Icc] at he
      by_cases hec : e < c
      · rw [h0 e he.1 hec]
        exact mem_sup_right (sub_mem (δ_mem_Lab (W := Set.Iic c) (by simp; omega))
          (δ_mem_Lab (W := Set.Iic c) (by simp)))
      · exact mem_sup_left (vec_mem_Sp (by simp; omega))
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro e he; rw [mem_Icc] at he; omega

/-- **The value at level 0.** -/
theorem exists_val_zero (b : ℕ) : ∃ M, ∀ c ≥ M, ∀ N ≥ 2 * c, ∃ v, Val c N 0 b v := by
  classical
  set B := 12 * (b + 4) + 9 with hB
  obtain ⟨M₁, h₁⟩ := exists_compl (b + 4)
  obtain ⟨M₂, h₂⟩ := exists_classUnique B
  refine ⟨max (max M₁ M₂) (20 * b + 80), fun c hc N hN ↦ ?_⟩
  have U := h₂ c (by omega) N hN
  set v : Pos → Cls N := fun F ↦
    if h : ∃ x, HasClass c N B F x then h.choose else Quot.mk _ 0 with hv
  have hvx : ∀ F x, HasClass c N B F x → v F = x := by
    intro F x hx
    have h : ∃ x, HasClass c N B F x := ⟨x, hx⟩
    have h1 : v F = h.choose := dite_eq_left h
    rw [h1]
    exact U F _ _ h.choose_spec hx
  have hex : ∀ F, St c N 0 (b + 4) F → ∃ x, HasClass c N (12 * (b + 4) + 8) F x := by
    intro F hF
    obtain ⟨E, T, a1, a2, a3⟩ := h₁ c (by omega) N hN F.1 F.2 hF.rooted hF.long hF.sub hF.short
    exact ⟨_, E, T, a1, a2, a3, rfl⟩
  have hmono : ∀ F x, HasClass c N (12 * (b + 4) + 8) F x → HasClass c N B F x :=
    fun F x ⟨E, T, h, h'⟩ ↦ ⟨E, T, by omega, h'⟩
  have hp : PreVal c N 0 (b + 4) v := by
    refine ⟨fun F F' hF hF' hs he ↦ ?_, fun D p p' d hF hF' hd he hj ↦ ?_⟩
    · obtain ⟨x, hx⟩ := hex F hF
      rw [hvx F x (hmono F x hx), hvx F' x (hmono F' x (hx.anti hF' hs he))]
    · obtain ⟨x, hx⟩ := hex _ hF
      rw [hvx _ x (hmono _ x hx), hvx _ x (hx.parallel hF hF' hd he hj)]
  refine ⟨v, fun F F' h h' ha ↦ hp.adj le_rfl hN (by omega) h h' ha, fun T hT h0 ↦ ?_⟩
  have hs := hT.st (by omega) hN h0
  refine hvx _ _ ⟨∅, T, by simp, ⟨subset_rfl, hs.sub, fun e he hec ↦ ?_, fun x hx ↦ ?_⟩,
    ⟨hT, fun _ _ ↦ rfl, fun j h1 h2 _ ↦ ⟨by rw [mem_Icc]; omega, h0 j (by omega) h2⟩⟩, rfl⟩
  · rw [mem_Icc] at he; omega
  · obtain ⟨w, hw, h⟩ := hs.rooted.exists_root hx
    exact ⟨w, hw, h⟩

end LittleGrasshopper.Sliding
