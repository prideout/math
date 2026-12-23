/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Complete

/-!
# Labels of the hubs

The big hubs, in the set `L`, get bounded distances from the ends of the range. The greedy
algorithm labels the other hubs, so that few differences of the labels of two neighbors of the same
vertex are small, and few pairs of such differences are close to each other.
-/

open Finset

namespace LittleGrasshopper.Gracious

/-- The distance from the end of the range, or `0`. -/
def offset {V : Type*} (f : V → ℕ) : Option V → ℤ
  | none => 0
  | some h => f h

/-- Two different options for a vertex `w` outside `H`: a neighbor in `H \ L`, or none. -/
def IsPair {V : Type*} (G : SimpleGraph V) (H L : Finset V) (t : V × Option V × Option V) : Prop :=
  t.1 ∉ H ∧ t.2.1 ≠ t.2.2 ∧ ∀ h, t.2.1 = some h ∨ t.2.2 = some h → h ∈ H ∧ h ∉ L ∧ G.Adj t.1 h

/-! ## The big hubs -/

/-- Number the elements of a finite set, starting with `a`. -/
theorem exists_rank_zero {V : Type*} {s : Finset V} {a : V} (ha : a ∈ s) :
    ∃ r : V → ℕ, r a = 0 ∧ (∀ v ∈ s, r v < #s) ∧ ∀ v ∈ s, ∀ w ∈ s, r v = r w → v = w := by
  classical
  obtain ⟨r, hr, hr', -⟩ := exists_rank (fun _ ↦ 0) (s.erase a)
  have hs : #(s.erase a) + 1 = #s := card_erase_add_one ha
  have h : ∀ v, v ≠ a → (if v = a then 0 else r v + 1) = r v + 1 := fun v hv ↦ by simp [hv]
  refine ⟨fun v ↦ if v = a then 0 else r v + 1, by simp, fun v hv ↦ ?_, fun v hv w hw hvw ↦ ?_⟩
  · by_cases hva : v = a
    · simp only [hva, ite_true]; omega
    · have := hr v (mem_erase.2 ⟨hva, hv⟩)
      dsimp only
      rw [h v hva]; omega
  · dsimp only at hvw
    by_cases hva : v = a <;> by_cases hwa : w = a
    · rw [hva, hwa]
    · rw [h w hwa, hva] at hvw; simp at hvw
    · rw [h v hva, hwa] at hvw; simp at hvw
    · rw [h v hva, h w hwa] at hvw
      exact hr' v (mem_erase.2 ⟨hva, hv⟩) w (mem_erase.2 ⟨hwa, hw⟩) (by omega)

/-- The big hubs in `A` get the labels `0, 1, …`, and the others have distances from the other end
that are multiples of `#L`. -/
theorem exists_endLabeling_big {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {L : Finset V} {a₀ b₀ : V} (ha : a₀ ∈ L)
    (hb : b₀ ∈ L) (ha' : a₀ ∈ A) (hb' : b₀ ∉ A) :
    ∃ f : V → ℕ, EndLabeling G A L f ∧ f a₀ = 0 ∧ f b₀ = 0 ∧ ∀ x ∈ L, f x < (#L + 1) ^ 2 := by
  classical
  obtain ⟨r, hr₀, hr, hr'⟩ := exists_rank_zero (mem_filter.2 ⟨ha, ha'⟩ : a₀ ∈ {v ∈ L | v ∈ A})
  obtain ⟨r', hr₀', hr₁, hr₁'⟩ :=
    exists_rank_zero (mem_filter.2 ⟨hb, hb'⟩ : b₀ ∈ {v ∈ L | v ∉ A})
  have hL₀ : 0 < #L := card_pos.2 ⟨a₀, ha⟩
  obtain ⟨f, hfA, hfB⟩ : ∃ f : V → ℕ, (∀ v ∈ A, f v = r v) ∧ ∀ v ∉ A, f v = #L * r' v :=
    ⟨fun v ↦ if v ∈ A then r v else #L * r' v, fun v hv ↦ by simp [hv], fun v hv ↦ by simp [hv]⟩
  have h₁ : ∀ v ∈ L, v ∈ A → r v < #L := fun v hv hvA ↦
    (hr v (mem_filter.2 ⟨hv, hvA⟩)).trans_le (card_filter_le _ _)
  have h₂ : ∀ v ∈ L, v ∉ A → r' v < #L := fun v hv hvA ↦
    (hr₁ v (mem_filter.2 ⟨hv, hvA⟩)).trans_le (card_filter_le _ _)
  refine ⟨f, ⟨fun u hu v hv hA h ↦ ?_, ?_⟩, by rw [hfA a₀ ha', hr₀], by rw [hfB b₀ hb', hr₀',
    mul_zero], fun x hx ↦ ?_⟩
  · by_cases huA : u ∈ A
    · have hvA := hA.1 huA
      rw [hfA u huA, hfA v hvA] at h
      exact hr' u (mem_filter.2 ⟨hu, huA⟩) v (mem_filter.2 ⟨hv, hvA⟩) h
    · have hvA : v ∉ A := fun h ↦ huA (hA.2 h)
      rw [hfB u huA, hfB v hvA] at h
      exact hr₁' u (mem_filter.2 ⟨hu, huA⟩) v (mem_filter.2 ⟨hv, hvA⟩)
        (Nat.eq_of_mul_eq_mul_left hL₀ h)
  · intro x hx y hy x' hx' y' hy' hxA hxA' hxy hxy' h
    have hyA := (hG _ _ hxy).1 hxA
    have hyA' := (hG _ _ hxy').1 hxA'
    rw [hfA x hxA, hfA x' hxA', hfB y hyA, hfB y' hyA'] at h
    have hmod := congrArg (· % #L) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h₁ x hx hxA),
      Nat.mod_eq_of_lt (h₁ x' hx' hxA')] at hmod
    rw [hmod] at h
    exact ⟨hr' x (mem_filter.2 ⟨hx, hxA⟩) x' (mem_filter.2 ⟨hx', hxA'⟩) hmod,
      hr₁' y (mem_filter.2 ⟨hy, hyA⟩) y' (mem_filter.2 ⟨hy', hyA'⟩)
        (Nat.eq_of_mul_eq_mul_left hL₀ (Nat.add_left_cancel h))⟩
  · by_cases hxA : x ∈ A
    · rw [hfA x hxA]; nlinarith [h₁ x hx hxA]
    · rw [hfB x hxA]; nlinarith [h₂ x hx hxA]

/-! ## The linear forms -/

open Classical in
/-- The coefficient of the label of `v` in the difference of the offsets of `α` and `β`. -/
noncomputable def coeff {V : Type*} (α β : Option V) (v : V) : ℤ :=
  (if α = some v then 1 else 0) - if β = some v then 1 else 0

theorem sum_ite_offset {V : Type*} [Fintype V] (f : V → ℕ) (α : Option V)
    [∀ v, Decidable (α = some v)] :
    ∑ v, (if α = some v then (1 : ℤ) else 0) * f v = offset f α := by
  classical
  cases α with
  | none => simp [offset]
  | some h => simp [offset]

theorem sum_coeff {V : Type*} [Fintype V] (f : V → ℕ) (α β : Option V) :
    ∑ v, coeff α β v * f v = offset f α - offset f β := by
  simp only [coeff, sub_mul, sum_sub_distrib, sum_ite_offset]

theorem abs_coeff_le {V : Type*} (α β : Option V) (v : V) : |coeff α β v| ≤ 1 := by
  unfold coeff; split_ifs <;> simp

theorem coeff_eq_zero {V : Type*} {α β : Option V} {v : V} (hα : α ≠ some v) (hβ : β ≠ some v) :
    coeff α β v = 0 := by simp [coeff, hα, hβ]

theorem exists_coeff_ne_zero {V : Type*} {α β : Option V} (h : α ≠ β) :
    ∃ v, (α = some v ∨ β = some v) ∧ coeff α β v ≠ 0 := by
  cases α with
  | some u => exact ⟨u, .inl rfl, by simp [coeff, h.symm]⟩
  | none =>
    cases β with
    | some u => exact ⟨u, .inr rfl, by simp [coeff]⟩
    | none => exact absurd rfl h

/-- Two pairs of options have a common hub. -/
def HaveCommon {V : Type*} (t t' : V × Option V × Option V) : Prop :=
  ∃ h, (t.2.1 = some h ∨ t.2.2 = some h) ∧ (t'.2.1 = some h ∨ t'.2.2 = some h)

/-! ## Counting -/

theorem card_filter_subtype {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] [Fintype {a // P a}] :
    #{a : {a // P a} | Q a} = #{a | P a ∧ Q a} := by
  rw [← card_map (Function.Embedding.subtype P)]
  congr 1
  ext a
  simp [and_comm]

section Count

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H L : Finset V} {C d : ℕ}

open Classical in
/-- The options for a vertex. -/
noncomputable def options (G : SimpleGraph V) (H : Finset V) (w : V) : Finset (Option V) :=
  insertNone {h ∈ H | G.Adj w h}

open Classical in
omit [Fintype V] in
theorem card_options_le (h₂ : ∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C) {w : V} (hw : w ∉ H) :
    #(options G H w) ≤ 2 * C + 1 := by
  rw [options, card_insertNone]
  exact Nat.succ_le_succ (h₂ w hw)

open Classical in
omit [Fintype V] in
theorem IsPair.mem {t : V × Option V × Option V} (ht : IsPair G H L t) :
    t.2 ∈ options G H t.1 ×ˢ options G H t.1 := by
  rw [mem_product]
  constructor
  · refine mem_insertNone.2 fun h hh ↦ ?_
    have := ht.2.2 h (.inl hh)
    exact mem_filter.2 ⟨this.1, this.2.2⟩
  · refine mem_insertNone.2 fun h hh ↦ ?_
    have := ht.2.2 h (.inr hh)
    exact mem_filter.2 ⟨this.1, this.2.2⟩

open Classical in
theorem card_isPair_le (h₂ : ∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C) :
    #{t | IsPair G H L t} ≤ (2 * C + 1) ^ 2 * Fintype.card V := by
  refine (card_le_mul_card_image (f := Prod.fst) _ ((2 * C + 1) ^ 2) fun w _ ↦ ?_).trans
    (Nat.mul_le_mul_left _ (card_le_univ _))
  by_cases hw : w ∈ H
  · rw [filter_false_of_mem, card_empty]
    · exact Nat.zero_le _
    · rintro t ht rfl
      exact (mem_filter.1 ht).2.1 hw
  · have hsub : ({t ∈ ({t | IsPair G H L t} : Finset (V × Option V × Option V)) | t.1 = w} :
        Finset (V × Option V × Option V)) ⊆ {w} ×ˢ (options G H w ×ˢ options G H w) := by
      intro t ht
      obtain ⟨ht', rfl⟩ := mem_filter.1 ht
      exact mem_product.2 ⟨mem_singleton_self _, (mem_filter.1 ht').2.mem⟩
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_product, card_singleton, one_mul, sq]
    exact Nat.mul_le_mul (card_options_le h₂ hw) (card_options_le h₂ hw)

open Classical in
/-- Few pairs of vertices outside `H` have a common neighbor in `H \ L`. -/
theorem card_common_le (h₂ : ∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C)
    (hd : ∀ h ∈ H, h ∉ L → #{w | w ∉ H ∧ G.Adj h w} ≤ d) :
    #{p : V × V | p.1 ∉ H ∧ p.2 ∉ H ∧ ∃ h ∈ H, h ∉ L ∧ G.Adj p.1 h ∧ G.Adj p.2 h} ≤
      d * (2 * C * Fintype.card V) := by
  rw [← mul_assoc]
  refine (card_le_mul_card_image (f := Prod.fst) _ (d * (2 * C)) fun w _ ↦ ?_).trans
    (Nat.mul_le_mul_left _ (card_le_univ _))
  by_cases hw : w ∈ H
  · rw [filter_false_of_mem, card_empty]
    · exact Nat.zero_le _
    · rintro p hp rfl
      exact (mem_filter.1 hp).2.1 hw
  · have hsub : ({p ∈ ({p : V × V | p.1 ∉ H ∧ p.2 ∉ H ∧ ∃ h ∈ H, h ∉ L ∧ G.Adj p.1 h ∧
        G.Adj p.2 h} : Finset (V × V)) | p.1 = w} : Finset (V × V)) ⊆
        {w} ×ˢ ({h ∈ H | G.Adj w h ∧ h ∉ L}.biUnion fun h ↦ {w' | w' ∉ H ∧ G.Adj h w'}) := by
      intro p hp
      obtain ⟨hp', rfl⟩ := mem_filter.1 hp
      obtain ⟨-, -, h₃, h, h₄, h₅, h₆, h₇⟩ := mem_filter.1 hp'
      exact mem_product.2 ⟨mem_singleton_self _, mem_biUnion.2 ⟨h, mem_filter.2 ⟨h₄, h₆, h₅⟩,
        mem_filter.2 ⟨mem_univ _, h₃, h₇.symm⟩⟩⟩
    refine (card_le_card hsub).trans ?_
    rw [card_product, card_singleton, one_mul, mul_comm d]
    refine (card_biUnion_le_card_mul _ _ d fun h hh ↦ ?_).trans (Nat.mul_le_mul_right _ ?_)
    · have := mem_filter.1 hh
      exact hd h this.1 this.2.2
    · refine (card_le_card fun h hh ↦ ?_).trans (h₂ w hw)
      have := mem_filter.1 hh
      exact mem_filter.2 ⟨this.1, this.2.1⟩

open Classical in
theorem card_haveCommon_le (h₂ : ∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C)
    (hd : ∀ h ∈ H, h ∉ L → #{w | w ∉ H ∧ G.Adj h w} ≤ d) :
    #{p : (V × Option V × Option V) × (V × Option V × Option V) |
      IsPair G H L p.1 ∧ IsPair G H L p.2 ∧ HaveCommon p.1 p.2} ≤
        (2 * C + 1) ^ 4 * (d * (2 * C * Fintype.card V)) := by
  refine (card_le_mul_card_image (f := fun p ↦ (p.1.1, p.2.1)) _ ((2 * C + 1) ^ 4)
    fun q hq ↦ ?_).trans (Nat.mul_le_mul_left _ ((card_le_card ?_).trans (card_common_le h₂ hd)))
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨-, hp₁, hp₂, -⟩ := mem_filter.1 hp
    refine (card_le_card (t := ({p.1.1} ×ˢ (options G H p.1.1 ×ˢ options G H p.1.1)) ×ˢ
      ({p.2.1} ×ˢ (options G H p.2.1 ×ˢ options G H p.2.1))) fun t ht ↦ ?_).trans ?_
    · obtain ⟨ht, hteq⟩ := mem_filter.1 ht
      obtain ⟨-, ht₁, ht₂, -⟩ := mem_filter.1 ht
      obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 hteq
      dsimp only at h₃ h₄
      rw [← h₃, ← h₄]
      exact mem_product.2 ⟨mem_product.2 ⟨mem_singleton_self _, ht₁.mem⟩,
        mem_product.2 ⟨mem_singleton_self _, ht₂.mem⟩⟩
    · simp only [card_product, card_singleton, one_mul]
      have h₃ := card_options_le h₂ hp₁.1
      have h₄ := card_options_le h₂ hp₂.1
      calc _ ≤ (2 * C + 1) * (2 * C + 1) * ((2 * C + 1) * (2 * C + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul h₃ h₃) (Nat.mul_le_mul h₄ h₄)
        _ = _ := by ring
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨-, hp₁, hp₂, h, h₃, h₄⟩ := mem_filter.1 hp
    have h₅ := hp₁.2.2 h h₃
    have h₆ := hp₂.2.2 h h₄
    exact mem_filter.2 ⟨mem_univ _, hp₁.1, hp₂.1, h, h₅.1, h₅.2.1, h₅.2.2, h₆.2.2⟩

end Count

/-! ## The labeling -/

open Classical in
/-- The hypothesis of the greedy algorithm. -/
theorem exists_hub_step {V : Type*} {G : SimpleGraph V} {C : ℕ} (hC : Sparse C G)
    {L L₁ H S : Finset V} (h₁ : ∀ v ∉ L₁, #{w ∈ L₁ | G.Adj v w} ≤ 2 * C) (hL : L ⊆ L₁) {M : ℕ}
    (hM₁ : 2 * (4 * C * (2 * (C * #H)) + #H) ≤ M) (hM₂ : 2 * (#L₁ ^ 3 + #L₁) ≤ M)
    (hS : L ⊂ S) (hSH : S ⊆ H) :
    ∃ v ∈ S \ L, 2 * (#{w ∈ S | G.Adj v w} * #{p ∈ S ×ˢ S | G.Adj p.1 p.2} + #S) ≤ M := by
  have hS₁ := card_le_card hSH
  by_cases hSL : S ⊆ L₁
  · obtain ⟨v, hv⟩ := sdiff_nonempty.2 hS.2
    refine ⟨v, hv, ?_⟩
    have h₃ := card_le_card hSL
    have h₄ : #{w ∈ S | G.Adj v w} ≤ #L₁ := (card_filter_le _ _).trans h₃
    have h₅ : #{p ∈ S ×ˢ S | G.Adj p.1 p.2} ≤ #L₁ * #L₁ :=
      (card_filter_le _ _).trans (card_product S S ▸ Nat.mul_le_mul h₃ h₃)
    have h₆ := Nat.mul_le_mul h₄ h₅
    rw [(by ring : #L₁ * (#L₁ * #L₁) = #L₁ ^ 3)] at h₆
    omega
  · obtain ⟨u, hu, hu'⟩ := not_subset.1 hSL
    obtain ⟨v, hv, hdeg⟩ := exists_few_neighbors hC h₁ (T := S ∪ L₁)
      ⟨subset_union_right, fun h ↦ hu' (h (mem_union_left _ hu))⟩
    rw [mem_sdiff, mem_union] at hv
    refine ⟨v, mem_sdiff.2 ⟨hv.1.resolve_right hv.2, fun h ↦ hv.2 (hL h)⟩, ?_⟩
    have h₃ : #{w ∈ S | G.Adj v w} ≤ 4 * C :=
      (card_le_card (filter_subset_filter _ subset_union_left)).trans hdeg
    have h₄ : #{p ∈ S ×ˢ S | G.Adj p.1 p.2} ≤ 2 * (C * #H) :=
      (hC S).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hS₁))
    have h₅ := Nat.mul_le_mul h₃ h₄
    omega

/-- The coefficients of the difference of two pairs of options, or of their sum. -/
theorem coeff_add_coeff {V : Type*} {G : SimpleGraph V} {H L : Finset V}
    {t t' : V × Option V × Option V} (ht : IsPair G H L t) (ht' : IsPair G H L t')
    (hn : ¬ HaveCommon t t') {σ : ℤ} (hσ : |σ| = 1) :
    (∀ v, |coeff t.2.1 t.2.2 v + σ * coeff t'.2.1 t'.2.2 v| ≤ 1) ∧
      (∀ v, coeff t.2.1 t.2.2 v + σ * coeff t'.2.1 t'.2.2 v ≠ 0 → v ∈ H ∧ v ∉ L) ∧
      ∃ v, coeff t.2.1 t.2.2 v + σ * coeff t'.2.1 t'.2.2 v ≠ 0 := by
  -- at most one of the two coefficients is not zero
  have key : ∀ v, coeff t.2.1 t.2.2 v = 0 ∨ coeff t'.2.1 t'.2.2 v = 0 := by
    intro v
    by_cases h : t.2.1 = some v ∨ t.2.2 = some v
    · refine .inr (coeff_eq_zero ?_ ?_)
      · exact fun h' ↦ hn ⟨v, h, .inl h'⟩
      · exact fun h' ↦ hn ⟨v, h, .inr h'⟩
    · rw [not_or] at h
      exact .inl (coeff_eq_zero h.1 h.2)
  refine ⟨fun v ↦ ?_, fun v hv ↦ ?_, ?_⟩
  · rcases key v with h | h
    · rw [h, zero_add, abs_mul, hσ, one_mul]; exact abs_coeff_le _ _ _
    · rw [h, mul_zero, add_zero]; exact abs_coeff_le _ _ _
  · by_contra h
    have h₁ : ∀ {s : V × Option V × Option V}, IsPair G H L s → coeff s.2.1 s.2.2 v = 0 :=
      fun hs ↦ coeff_eq_zero
        (fun h' ↦ h (by have := hs.2.2 v (.inl h'); exact ⟨this.1, this.2.1⟩))
        (fun h' ↦ h (by have := hs.2.2 v (.inr h'); exact ⟨this.1, this.2.1⟩))
    exact hv (by rw [h₁ ht, h₁ ht', mul_zero, add_zero])
  · obtain ⟨v, -, hv⟩ := exists_coeff_ne_zero ht.2.1
    refine ⟨v, ?_⟩
    rw [(key v).resolve_left hv, mul_zero, add_zero]
    exact hv

open Classical in
/-- Labels for the hubs: bounded ones for the big hubs in `L`, and labels in `[2 ℓ, U)` for the
others. There are few close pairs of labels of two neighbors of a vertex, and few close pairs of
their differences. The parameter `T` is the weight of the first bound. -/
theorem exists_hub_labels {V : Type} [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hG : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) {C : ℕ} (hC : Sparse C G) {L L₁ H : Finset V}
    (hL : L ⊆ L₁) (hL₁ : L₁ ⊆ H) {a₀ b₀ : V} (ha : a₀ ∈ L) (hb : b₀ ∈ L) (ha' : a₀ ∈ A)
    (hb' : b₀ ∉ A) (h₁ : ∀ v ∉ L₁, #{w ∈ L₁ | G.Adj v w} ≤ 2 * C)
    (h₂ : ∀ v ∉ H, #{w ∈ H | G.Adj v w} ≤ 2 * C) {d : ℕ}
    (hd : ∀ h ∈ H, h ∉ L → #{w | w ∉ H ∧ G.Adj h w} ≤ d) {ℓ U : ℕ} (hU : 2 * ℓ < U)
    (hU₁ : 2 * (4 * C * (2 * (C * #H)) + #H) ≤ U - 2 * ℓ)
    (hU₂ : 2 * (#L₁ ^ 3 + #L₁) ≤ U - 2 * ℓ) (T : ℕ) :
    ∃ f : V → ℕ, EndLabeling G A H f ∧ f a₀ = 0 ∧ f b₀ = 0 ∧ (∀ x ∈ L, f x < (#L + 1) ^ 2) ∧
      (∀ h ∈ H, h ∉ L → 2 * ℓ ≤ f h ∧ f h < U) ∧
      T * #{t : V × V × V | t.1 ∉ H ∧ (t.2.1 ∈ H ∧ t.2.1 ∉ L ∧ G.Adj t.1 t.2.1) ∧
          (t.2.2 ∈ H ∧ t.2.2 ∉ L ∧ G.Adj t.1 t.2.2) ∧ t.2.1 ≠ t.2.2 ∧
          |(f t.2.1 : ℤ) - f t.2.2| < ℓ} * (U - 2 * ℓ) ≤
        4 * ℓ * (T * ((2 * C + 1) ^ 2 * Fintype.card V) +
          2 * ((2 * C + 1) ^ 2 * Fintype.card V) ^ 2) ∧
      #{t : (V × Option V × Option V) × (V × Option V × Option V) |
          IsPair G H L t.1 ∧ IsPair G H L t.2 ∧
          (|(offset f t.1.2.1 - offset f t.1.2.2) - (offset f t.2.2.1 - offset f t.2.2.2)| < ℓ ∨
            |(offset f t.1.2.1 - offset f t.1.2.2) +
              (offset f t.2.2.1 - offset f t.2.2.2)| < ℓ)} * (U - 2 * ℓ) ≤
        4 * ℓ * (T * ((2 * C + 1) ^ 2 * Fintype.card V) +
          2 * ((2 * C + 1) ^ 2 * Fintype.card V) ^ 2) +
        (U - 2 * ℓ) * ((2 * C + 1) ^ 4 * (d * (2 * C * Fintype.card V))) := by
  obtain ⟨f₀, hf₀, hfa, hfb, hfL⟩ := exists_endLabeling_big hG ha hb ha' hb'
  -- the forms: `T` copies of each pair, and the differences and sums of two pairs
  obtain ⟨σ, hσ, hσt, hσf⟩ : ∃ σ : Bool → ℤ, (∀ b, |σ b| = 1) ∧ σ true = 1 ∧ σ false = -1 :=
    ⟨fun b ↦ bif b then 1 else -1, fun b ↦ by cases b <;> simp, rfl, rfl⟩
  let c : (Fin T × {t // IsPair G H L t}) ⊕ (Bool × {p : (V × Option V × Option V) ×
      (V × Option V × Option V) // IsPair G H L p.1 ∧ IsPair G H L p.2 ∧ ¬ HaveCommon p.1 p.2}) →
      V → ℤ := Sum.elim (fun j v ↦ coeff j.2.val.2.1 j.2.val.2.2 v) fun j v ↦
        coeff j.2.val.1.2.1 j.2.val.1.2.2 v + σ j.1 * coeff j.2.val.2.2.1 j.2.val.2.2.2 v
  have hHL : ∀ {v}, v ∈ H ∧ v ∉ L → v ∈ H \ L := fun h ↦ mem_sdiff.2 h
  obtain ⟨f, hf₁, hf₂, hf₃, hf₄⟩ := exists_endLabeling G A hG L H (hL.trans hL₁) f₀ hf₀ (2 * ℓ) U
    ℓ hU (fun S hS hSH ↦ exists_hub_step hC h₁ hL hU₁ hU₂ hS hSH) c
    (by
      rintro (⟨i, t, ht⟩ | ⟨b, p, hp⟩) v
      · exact abs_coeff_le _ _ _
      · exact (coeff_add_coeff hp.1 hp.2.1 hp.2.2 (hσ b)).1 v)
    (by
      rintro (⟨i, t, ht⟩ | ⟨b, p, hp⟩) v hv
      · by_contra h
        refine hv (coeff_eq_zero (fun h' ↦ h ?_) fun h' ↦ h ?_)
        · exact hHL ⟨(ht.2.2 v (.inl h')).1, (ht.2.2 v (.inl h')).2.1⟩
        · exact hHL ⟨(ht.2.2 v (.inr h')).1, (ht.2.2 v (.inr h')).2.1⟩
      · exact hHL ((coeff_add_coeff hp.1 hp.2.1 hp.2.2 (hσ b)).2.1 v hv))
    (by
      rintro (⟨i, t, ht⟩ | ⟨b, p, hp⟩)
      · obtain ⟨v, -, hv⟩ := exists_coeff_ne_zero ht.2.1
        exact ⟨v, hv⟩
      · exact (coeff_add_coeff hp.1 hp.2.1 hp.2.2 (hσ b)).2.2)
  -- the close forms of the three kinds
  obtain ⟨δ, hδ⟩ : ∃ δ : V × Option V × Option V → ℤ,
    ∀ t, δ t = offset f t.2.1 - offset f t.2.2 := ⟨_, fun _ ↦ rfl⟩
  set N₁ := #{t | IsPair G H L t ∧ |δ t| < ℓ} with hN₁
  set N₂ := #{p : (V × Option V × Option V) × (V × Option V × Option V) |
    (IsPair G H L p.1 ∧ IsPair G H L p.2 ∧ ¬ HaveCommon p.1 p.2) ∧ |δ p.1 + δ p.2| < ℓ} with hN₂
  set N₃ := #{p : (V × Option V × Option V) × (V × Option V × Option V) |
    (IsPair G H L p.1 ∧ IsPair G H L p.2 ∧ ¬ HaveCommon p.1 p.2) ∧ |δ p.1 - δ p.2| < ℓ} with hN₃
  have hclose : #{j | |∑ v, c j v * f v| < ℓ} = T * N₁ + (N₂ + N₃) := by
    have hform₁ : ∀ j, ∑ v, c (.inl j) v * f v = δ j.2.val := fun j ↦ by
      rw [hδ]; exact sum_coeff f _ _
    have hform₂ : ∀ j, ∑ v, c (.inr j) v * f v = δ j.2.val.1 + σ j.1 * δ j.2.val.2 := fun j ↦ by
      rw [hδ, hδ, ← sum_coeff, ← sum_coeff, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v _ ↦ by simp only [c, Sum.elim_inr]; ring
    rw [card_filter, Fintype.sum_sum_type]
    simp only [hform₁, hform₂]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [← card_filter, hσt, hσf, one_mul, neg_mul, ← sub_eq_add_neg, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [card_filter_subtype (IsPair G H L) (fun t ↦ |δ t| < ℓ),
      card_filter_subtype (fun p : (V × Option V × Option V) × (V × Option V × Option V) ↦
        IsPair G H L p.1 ∧ IsPair G H L p.2 ∧ ¬ HaveCommon p.1 p.2) (fun p ↦ |δ p.1 + δ p.2| < ℓ),
      card_filter_subtype (fun p : (V × Option V × Option V) × (V × Option V × Option V) ↦
        IsPair G H L p.1 ∧ IsPair G H L p.2 ∧ ¬ HaveCommon p.1 p.2) (fun p ↦ |δ p.1 - δ p.2| < ℓ)]
  obtain ⟨X, hX⟩ : ∃ X, X = (2 * C + 1) ^ 2 * Fintype.card V := ⟨_, rfl⟩
  have hXle : #{t | IsPair G H L t} ≤ X := hX ▸ card_isPair_le h₂
  have hJ : Fintype.card ((Fin T × {t // IsPair G H L t}) ⊕ (Bool × {p : (V × Option V × Option V) ×
      (V × Option V × Option V) // IsPair G H L p.1 ∧ IsPair G H L p.2 ∧
        ¬ HaveCommon p.1 p.2})) ≤ T * X + 2 * X ^ 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_subtype, Fintype.card_subtype]
    refine add_le_add (Nat.mul_le_mul_left _ hXle) (Nat.mul_le_mul_left _ ?_)
    refine (card_le_card (t := ({t | IsPair G H L t} : Finset _) ×ˢ
      ({t | IsPair G H L t} : Finset _)) fun p hp ↦ ?_).trans ?_
    · have := (mem_filter.1 hp).2
      exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, this.1⟩, mem_filter.2 ⟨mem_univ _, this.2.1⟩⟩
    · rw [card_product, sq]
      exact Nat.mul_le_mul hXle hXle
  rw [hclose] at hf₄
  have hf₅ := hf₄.trans (Nat.mul_le_mul_left _ hJ)
  refine ⟨f, hf₃, (hf₁ _ ha).trans hfa, (hf₁ _ hb).trans hfb, fun x hx ↦ hf₁ x hx ▸ hfL x hx,
    fun h hh hh' ↦ hf₂ h (mem_sdiff.2 ⟨hh, hh'⟩), ?_, ?_⟩ <;> rw [← hX]
  · refine (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left T ?_).trans
      (Nat.le_add_right (T * N₁) (N₂ + N₃)))).trans hf₅
    refine card_le_card_of_injOn (fun t ↦ (t.1, some t.2.1, some t.2.2)) (fun t ht ↦ ?_) ?_
    · obtain ⟨-, h₃, h₄, h₅, h₆, h₇⟩ := mem_filter.1 (mem_coe.1 ht)
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ⟨h₃, by simpa using h₆, ?_⟩, ?_⟩)
      · rintro h (hh | hh)
        · obtain rfl := Option.some_injective _ hh; exact h₄
        · obtain rfl := Option.some_injective _ hh; exact h₅
      · rw [hδ]; exact h₇
    · intro t _ t' _ h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · -- close pairs with a common hub, and the others
    have hle : #{t : (V × Option V × Option V) × (V × Option V × Option V) |
        IsPair G H L t.1 ∧ IsPair G H L t.2 ∧
        (|(offset f t.1.2.1 - offset f t.1.2.2) - (offset f t.2.2.1 - offset f t.2.2.2)| < ℓ ∨
          |(offset f t.1.2.1 - offset f t.1.2.2) +
            (offset f t.2.2.1 - offset f t.2.2.2)| < ℓ)} ≤
        T * N₁ + (N₂ + N₃) + (2 * C + 1) ^ 4 * (d * (2 * C * Fintype.card V)) := by
      refine (card_le_card (t := (({p : (V × Option V × Option V) × (V × Option V × Option V) |
        (IsPair G H L p.1 ∧ IsPair G H L p.2 ∧ ¬ HaveCommon p.1 p.2) ∧ |δ p.1 + δ p.2| < ℓ} :
          Finset _) ∪ ({p : (V × Option V × Option V) × (V × Option V × Option V) |
        (IsPair G H L p.1 ∧ IsPair G H L p.2 ∧ ¬ HaveCommon p.1 p.2) ∧ |δ p.1 - δ p.2| < ℓ} :
          Finset _)) ∪ ({p : (V × Option V × Option V) × (V × Option V × Option V) |
        IsPair G H L p.1 ∧ IsPair G H L p.2 ∧ HaveCommon p.1 p.2} : Finset _))
          fun p hp ↦ ?_).trans ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
            (Nat.le_add_left _ _)) (card_haveCommon_le h₂ hd)))
      simp only [mem_union, mem_filter, mem_univ, true_and, hδ] at hp ⊢
      tauto
    refine (Nat.mul_le_mul_right _ hle).trans ?_
    rw [add_mul, mul_comm (U - 2 * ℓ)]
    exact Nat.add_le_add_right hf₅ _

end LittleGrasshopper.Gracious
