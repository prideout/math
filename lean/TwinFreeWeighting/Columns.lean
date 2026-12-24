/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwinFreeWeighting.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Repeated columns

* Lemma 1 of Note 0013 (`repeated_columns`): a set of vertices contains a test with `M`
  independent blocks of repeated columns, or a large subset with small pairwise distances.
* A separated set gives a test whose blocks are the private edges
  (`Separated.exists_blockTest`).
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] {F : E → Finset V}

/-- The indicator of `v ∈ F f`. -/
def ind (F : E → Finset V) (v : V) (f : E) : ℤ := if v ∈ F f then 1 else 0

omit [Fintype E] [DecidableEq E] in
theorem ind_eq_ind {u v : V} {f : E} : ind F u f = ind F v f ↔ (u ∈ F f ↔ v ∈ F f) := by
  unfold ind
  by_cases hu : u ∈ F f <;> by_cases hv : v ∈ F f <;> simp [hu, hv]

/-- An intermediate stage in the proof of Lemma 1: `card κ` independent blocks, of size at least
`h`, on the vertices `v₀` and `v i`. -/
structure Stage (F : E → Finset V) (U₀ : Finset V) (κ : Type) [Fintype κ] [DecidableEq κ]
    (h : ℕ) where
  /-- The base vertex. -/
  v₀ : V
  /-- The other vertices. -/
  v : κ → V
  /-- The blocks. -/
  B : κ → Finset E
  /-- The matrix of the block columns. -/
  A : Matrix κ κ ℤ
  /-- The row of `v₀`. -/
  e : κ → ℤ
  mem₀ : v₀ ∈ U₀
  mem : ∀ i, v i ∈ U₀
  det_ne : A.det ≠ 0
  card_le : ∀ m, h ≤ #(B m)
  base : ∀ m, ∀ f ∈ B m, ind F v₀ f = e m
  entry : ∀ i m, ∀ f ∈ B m, A i m = ind F (v i) f - ind F v₀ f

omit [DecidableEq E] in
/-- One step in the proof of Lemma 1: either there is another independent block, or many rows are
almost determined by the same linear functional. -/
theorem Stage.step {U₀ : Finset V} {κ : Type} [Fintype κ] [DecidableEq κ] {h : ℕ}
    (S : Stage F U₀ κ (2 * h)) : Nonempty (Stage F U₀ (κ ⊕ Unit) h) ∨
      ∃ U ⊆ U₀, #U₀ ≤ 2 ^ Fintype.card κ * #U ∧
        ∀ u ∈ U, ∀ v ∈ U, #(diff F u v) ≤ 2 ^ (Fintype.card κ + 3) * h := by
  classical
  -- Every block splits into two parts according to the row of `w`; we keep the larger one.
  let β : V → κ → Bool := fun w m ↦ decide (h ≤ #((S.B m).filter (w ∈ F ·)))
  let B' : V → κ → Finset E := fun w m ↦
    (S.B m).filter fun f ↦ ind F w f = if β w m then 1 else 0
  have hB' : ∀ w m, h ≤ #(B' w m) := by
    intro w m
    have hsplit := card_filter_add_card_filter_not (s := S.B m) (w ∈ F ·)
    have hm := S.card_le m
    by_cases hβ : β w m
    · have : B' w m = (S.B m).filter (w ∈ F ·) := by
        refine filter_congr fun f _ ↦ ?_
        by_cases hf : w ∈ F f <;> simp [hβ, ind, hf]
      rw [this]
      simpa [β] using hβ
    · have : B' w m = (S.B m).filter (w ∉ F ·) := by
        refine filter_congr fun f _ ↦ ?_
        by_cases hf : w ∈ F f <;> simp [hβ, ind, hf]
      rw [this]
      have : ¬ h ≤ #((S.B m).filter (w ∈ F ·)) := by simpa [β] using hβ
      omega
  -- The last row of the kept columns, and the functional that gives it.
  let c : V → κ → ℤ := fun w m ↦ (if β w m then 1 else 0) - S.e m
  let Aq : Matrix κ κ ℚ := S.A.map (Int.cast : ℤ → ℚ)
  have hAq : Aq.det ≠ 0 := by
    have : Aq.det = ((S.A.det : ℤ) : ℚ) := (Int.cast_det S.A).symm
    rw [this]
    exact_mod_cast S.det_ne
  have hunit : IsUnit Aq.det := isUnit_iff_ne_zero.mpr hAq
  let d : E → κ → ℤ := fun f i ↦ ind F (S.v i) f - ind F S.v₀ f
  let φ : V → κ → ℚ := fun w ↦ Matrix.vecMul (fun m ↦ (c w m : ℚ)) Aq⁻¹
  let exc : V → Finset E := fun w ↦ univ.filter fun f ↦
    ((ind F w f - ind F S.v₀ f : ℤ) : ℚ) ≠ ∑ i, φ w i * d f i
  let pat : V → E → Bool × (κ → Bool) × Bool := fun w f ↦
    (decide (S.v₀ ∈ F f), fun i ↦ decide (S.v i ∈ F f), decide (w ∈ F f))
  have pat_eq : ∀ {w f f'}, pat w f' = pat w f → ind F S.v₀ f' = ind F S.v₀ f ∧
      (∀ i, ind F (S.v i) f' = ind F (S.v i) f) ∧ ind F w f' = ind F w f := by
    intro w f f' h
    simp only [pat, Prod.mk.injEq, decide_eq_decide, funext_iff] at h
    exact ⟨by simp only [ind, h.1], fun i ↦ by simp only [ind, h.2.1 i], by simp only [ind, h.2.2]⟩
  by_cases hext : ∃ w ∈ U₀, ∃ f ∈ exc w, h ≤ #(univ.filter fun f' ↦ pat w f' = pat w f)
  · -- A frequent exception gives a new block.
    left
    obtain ⟨w, hw, f, hf, hcard⟩ := hext
    let x : ℤ := ind F w f - ind F S.v₀ f
    refine ⟨{
      v₀ := S.v₀
      v := Sum.elim S.v fun _ ↦ w
      B := Sum.elim (B' w) fun _ ↦ univ.filter fun f' ↦ pat w f' = pat w f
      A := Matrix.fromBlocks S.A (Matrix.of fun i _ ↦ d f i) (Matrix.of fun _ m ↦ c w m)
        (Matrix.of fun _ _ ↦ x)
      e := Sum.elim S.e fun _ ↦ ind F S.v₀ f
      mem₀ := S.mem₀
      mem := by rintro (i | i); exacts [S.mem i, hw]
      det_ne := ?_
      card_le := by rintro (m | m); exacts [hB' w m, hcard]
      base := ?_
      entry := ?_ }⟩
    · intro h0
      have h1 : (Matrix.fromBlocks Aq (Matrix.of fun i (_ : Unit) ↦ (d f i : ℚ))
          (Matrix.of fun (_ : Unit) m ↦ (c w m : ℚ)) (Matrix.of fun _ _ ↦ (x : ℚ))).det = 0 := by
        have h2 := congrArg (Int.cast : ℤ → ℚ) h0
        rw [Int.cast_det] at h2
        rw [← (Int.cast_zero : ((0 : ℤ) : ℚ) = 0), ← h2]
        congr 1
        ext (i | i) (m | m) <;> rfl
      let := Matrix.invertibleOfIsUnitDet Aq hunit
      rw [Matrix.det_fromBlocks₁₁, mul_eq_zero, or_iff_right hAq, Matrix.det_unique] at h1
      refine (mem_filter.mp hf).2 ?_
      rw [Matrix.invOf_eq_nonsing_inv] at h1
      simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply] at h1
      rw [sub_eq_zero.mp h1]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [φ, Matrix.vecMul, dotProduct]
    · rintro (m | m) f' hf'
      · exact S.base m f' (mem_filter.mp hf').1
      · exact (pat_eq (mem_filter.mp hf').2).1
    · rintro (i | i) (m | m) f' hf'
      · exact S.entry i m f' (mem_filter.mp hf').1
      · obtain ⟨h1, h2, -⟩ := pat_eq (mem_filter.mp hf').2
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply, d, Sum.elim_inl, h1, h2 i]
      · obtain ⟨h1, h2⟩ := mem_filter.mp hf'
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply, c, Sum.elim_inr, h2, S.base m f' h1]
      · obtain ⟨h1, -, h2⟩ := pat_eq (mem_filter.mp hf').2
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, x, Sum.elim_inr, h1, h2]
  · -- Otherwise every row has few exceptions.
    right
    push Not at hext
    have hexc : ∀ w ∈ U₀, #(exc w) ≤ 2 ^ (Fintype.card κ + 2) * h := by
      intro w hw
      have h1 : #(exc w) ≤ h * #((exc w).image (pat w)) := by
        refine card_le_mul_card_image _ _ fun p hp ↦ ?_
        obtain ⟨f, hf, rfl⟩ := mem_image.mp hp
        exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hext w hw f hf).le
      have h2 : #((exc w).image (pat w)) ≤ 2 ^ (Fintype.card κ + 2) := by
        refine (card_le_univ _).trans_eq ?_
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun]
        ring
      calc _ ≤ _ := h1
        _ ≤ h * 2 ^ (Fintype.card κ + 2) := Nat.mul_le_mul_left _ h2
        _ = _ := mul_comm _ _
    obtain ⟨y, -, hy⟩ := exists_max_image (univ : Finset (κ → Bool))
      (fun y ↦ #(U₀.filter (β · = y))) univ_nonempty
    refine ⟨U₀.filter (β · = y), filter_subset _ _, ?_, fun u hu v hv ↦ ?_⟩
    · calc #U₀ = ∑ z : κ → Bool, #(U₀.filter (β · = z)) :=
            card_eq_sum_card_fiberwise fun _ _ ↦ mem_coe.mpr (mem_univ _)
        _ ≤ ∑ _z : κ → Bool, #(U₀.filter (β · = y)) := sum_le_sum hy
        _ = _ := by simp
    · obtain ⟨hu, huy⟩ := mem_filter.mp hu
      obtain ⟨hv, hvy⟩ := mem_filter.mp hv
      have hsub : diff F u v ⊆ exc u ∪ exc v := by
        intro f hf
        by_contra hn
        simp only [exc, mem_union, mem_filter, mem_univ, true_and, not_or, not_not] at hn
        have hφ : φ u = φ v := by simp only [φ, c, huy, hvy]
        rw [mem_diff, ← ind_eq_ind] at hf
        have : ((ind F u f - ind F S.v₀ f : ℤ) : ℚ) = (ind F v f - ind F S.v₀ f : ℤ) := by
          rw [hn.1, hn.2, hφ]
        have := Int.cast_injective this
        omega
      calc _ ≤ #(exc u) + #(exc v) := (card_le_card hsub).trans (card_union_le _ _)
        _ ≤ 2 ^ (Fintype.card κ + 2) * h + 2 ^ (Fintype.card κ + 2) * h :=
            add_le_add (hexc u hu) (hexc v hv)
        _ = _ := by ring

omit [DecidableEq E] in
/-- **Lemma 1** (repeated columns). -/
theorem repeated_columns (M L : ℕ) (U₀ : Finset V) :
    (∃ U ⊆ U₀, #U ≤ M + 1 ∧ Nonempty (BlockTest F U M L)) ∨
      ∃ U ⊆ U₀, #U₀ ≤ 2 ^ M * #U ∧ ∀ u ∈ U, ∀ v ∈ U, #(diff F u v) ≤ 2 ^ (M + 2) * L := by
  rw [or_iff_not_imp_right]
  intro hno
  obtain ⟨w₀, hw₀⟩ : U₀.Nonempty := by
    by_contra h
    exact hno ⟨∅, empty_subset _, by simp [not_nonempty_iff_eq_empty.mp h], by simp⟩
  have key : ∀ j ≤ M, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ), Fintype.card κ = j ∧
      Nonempty (Stage F U₀ κ (2 ^ (M - j) * L)) := by
    intro j
    induction j with
    | zero =>
      exact fun _ ↦ ⟨Empty, inferInstance, inferInstance, rfl, ⟨{
        v₀ := w₀, v := Empty.elim, B := Empty.elim, A := 1, e := Empty.elim, mem₀ := hw₀
        mem := by rintro ⟨⟩
        det_ne := by simp
        card_le := by rintro ⟨⟩
        base := by rintro ⟨⟩
        entry := by rintro ⟨⟩ }⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨κ, _, _, hκ, ⟨S⟩⟩ := ih (by omega)
      have hpow : 2 ^ (M - j) * L = 2 * (2 ^ (M - (j + 1)) * L) := by
        rw [show M - j = M - (j + 1) + 1 by omega, pow_succ]; ring
      rw [hpow] at S
      rcases S.step with S' | ⟨U, hU, h1, h2⟩
      · exact ⟨κ ⊕ Unit, inferInstance, inferInstance, by simp [hκ], S'⟩
      · refine absurd ⟨U, hU, h1.trans (Nat.mul_le_mul_right _ ?_), fun u hu v hv ↦
          (h2 u hu v hv).trans_eq ?_⟩ hno
        · exact Nat.pow_le_pow_right two_pos (by omega)
        · rw [← mul_assoc, ← pow_add]
          congr 2
          omega
  obtain ⟨κ, _, _, hκ, ⟨S⟩⟩ := key M le_rfl
  let ε : Fin M ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  refine ⟨insert S.v₀ (univ.image fun i ↦ S.v (ε i)), ?_, ?_, ⟨{
    v₀ := S.v₀
    v := fun i ↦ S.v (ε i)
    B := fun m ↦ S.B (ε m)
    A := S.A.submatrix ε ε
    mem₀ := mem_insert_self _ _
    mem := fun i ↦ mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
    det_ne := by rw [Matrix.det_submatrix_equiv_self]; exact S.det_ne
    card_le := fun m ↦ by simpa using S.card_le (ε m)
    entry := fun i m f hf ↦ S.entry (ε i) (ε m) f hf }⟩⟩
  · refine insert_subset S.mem₀ fun u hu ↦ ?_
    obtain ⟨i, -, rfl⟩ := mem_image.mp hu
    exact S.mem _
  · refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
    simp

/-! ### Separated sets -/

omit [DecidableEq E] in
/-- A vertex of a separated set has many private edges. -/
theorem Separated.le_card_priv [DecidableEq E] {U : Finset V} {M C t : ℕ}
    (hU : Separated F U M C t) {v : V} (hv : v ∈ U) : t ≤ 2 * #(priv F U v) := by
  have hcover : inc F v ⊆ priv F U v ∪ (U.erase v).biUnion fun u ↦ inc F u ∩ inc F v := by
    intro f hf
    by_cases h : ∀ u ∈ U, u ≠ v → u ∉ F f
    · exact mem_union_left _ (mem_filter.mpr ⟨hf, h⟩)
    · push Not at h
      obtain ⟨u, hu, huv, huf⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨huv, hu⟩,
        mem_inter.mpr ⟨mem_inc.mpr huf, hf⟩⟩)
  have h1 := (card_le_card hcover).trans (card_union_le _ _)
  have h2 : 100 * M * #((U.erase v).biUnion fun u ↦ inc F u ∩ inc F v) ≤ M * t := by
    calc _ ≤ 100 * M * ∑ u ∈ U.erase v, #(inc F u ∩ inc F v) :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ u ∈ U.erase v, 100 * M * #(inc F u ∩ inc F v) := mul_sum _ _ _
      _ ≤ ∑ _u ∈ U.erase v, t := sum_le_sum fun u hu ↦
          hU.common u (mem_of_mem_erase hu) v hv (ne_of_mem_erase hu)
      _ = M * t := by simp [card_erase_of_mem hv, hU.card]
  have h3 := hU.le_inc v hv
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have : U.erase v = ∅ := by
      rw [← card_eq_zero, card_erase_of_mem hv, hU.card]
    simp only [this, biUnion_empty, card_empty] at h1
    omega
  · have h4 : 100 * #((U.erase v).biUnion fun u ↦ inc F u ∩ inc F v) ≤ t := by
      refine Nat.le_of_mul_le_mul_left ?_ hM
      calc _ = _ := by ring
        _ ≤ _ := h2
    omega

/-- The private edges of a separated set are independent blocks. -/
theorem Separated.exists_blockTest {U : Finset V} {M C t h : ℕ} (hU : Separated F U M C t)
    (hh : 2 * h ≤ t) : ∃ T : BlockTest F U M h, ∀ m, T.B m = priv F U (T.v m) := by
  obtain ⟨v₀, hv₀⟩ : U.Nonempty := card_pos.mp (by rw [hU.card]; omega)
  have hcard : Fintype.card (U.erase v₀) = M := by
    rw [Fintype.card_coe, card_erase_of_mem hv₀, hU.card]; rfl
  let ε : Fin M ≃ U.erase v₀ := (Fintype.equivFinOfCardEq hcard).symm
  have hmem : ∀ i, (ε i).val ∈ U := fun i ↦ mem_of_mem_erase (ε i).property
  have hne : ∀ i, (ε i).val ≠ v₀ := fun i ↦ ne_of_mem_erase (ε i).property
  refine ⟨{
    v₀ := v₀
    v := fun i ↦ (ε i).val
    B := fun m ↦ priv F U (ε m).val
    A := 1
    mem₀ := hv₀
    mem := hmem
    det_ne := by simp
    card_le := fun m ↦ by have := hU.le_card_priv (hmem m); omega
    entry := fun i m f hf ↦ ?_ }, fun _ ↦ rfl⟩
  obtain ⟨h1, h2⟩ := mem_filter.mp hf
  rw [mem_inc] at h1
  have h3 := h2 v₀ hv₀ (hne m).symm
  by_cases him : i = m
  · subst him; simp [h1, h3]
  · have : (ε i).val ∉ F f := h2 _ (hmem i) fun h ↦ him (ε.injective (Subtype.ext h))
    simp [h3, this, him]

end LittleGrasshopper.TwinFreeWeighting
