/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Gracious.Basic

/-!
# Cyclic packings from gracious labelings

Several graphs `G i` have gracious labelings by `0, …, N`, and all the lengths of all their edges
are distinct. For `j < x`, add `j * N` to the labels on the upper sides. Then the differences along
the edges are distinct numbers in `1, …, x * N`. So the translates of these `x` maps are
edge-disjoint in the complete graph on `ZMod (2 * x * N + 1)`, and in the complete bipartite graph
on two copies of `ZMod (x * N)`.
-/

namespace LittleGrasshopper.Gracious

variable {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)} {A : ∀ i, Set (V i)}
  {g : ∀ i, V i → ℕ} {N x : ℕ}

/-- Gracious labelings of the graphs `G i` by `0, …, N`, such that all lengths are distinct. -/
structure PackingLabels (G : ∀ i, SimpleGraph (V i)) (A : ∀ i, Set (V i)) (g : ∀ i, V i → ℕ)
    (N : ℕ) : Prop where
  inj : ∀ i, Function.Injective (g i)
  le : ∀ i v, g i v ≤ N
  side : ∀ i v w, (G i).Adj v w → (v ∈ A i ↔ w ∉ A i)
  exists_adj : ∀ i v, ∃ w, (G i).Adj v w
  lt : ∀ i, ∀ v ∈ A i, ∀ w, (G i).Adj v w → g i v < g i w
  length_inj : ∀ i j, ∀ v ∈ A i, ∀ w, (G i).Adj v w → ∀ v' ∈ A j, ∀ w', (G j).Adj v' w' →
    g i w - g i v = g j w' - g j v' → (⟨i, v⟩ : Σ i, V i) = ⟨j, v'⟩

namespace PackingLabels

/-- Two edges with the same difference in two translates of base copies belong to the same copy. -/
theorem copy_eq (h : PackingLabels G A g N) {M : ℕ} (hM : x * N ≤ M) {i i' : ι} {j j' : Fin x}
    {c c' : ZMod M} {v w : V i} {v' w' : V i'} (hv : v ∈ A i) (hvw : (G i).Adj v w)
    (hv' : v' ∈ A i') (hvw' : (G i').Adj v' w')
    (h1 : (g i v : ZMod M) + c = g i' v' + c')
    (h2 : ((g i w + j * N : ℕ) : ZMod M) + c = ((g i' w' + j' * N : ℕ) : ZMod M) + c') :
    (⟨i, j, c⟩ : (_ : ι) × Fin x × ZMod M) = ⟨i', j', c'⟩ := by
  have hlt := h.lt i v hv w hvw
  have hlt' := h.lt i' v' hv' w' hvw'
  have hle := h.le i w
  have hle' := h.le i' w'
  have hj : (j + 1) * N ≤ x * N := Nat.mul_le_mul_right N j.isLt
  have hj' : (j' + 1) * N ≤ x * N := Nat.mul_le_mul_right N j'.isLt
  rw [add_mul, one_mul] at hj hj'
  have h3 : ((g i w - g i v + j * N : ℕ) : ZMod M) =
      ((g i' w' - g i' v' + j' * N : ℕ) : ZMod M) := by
    push_cast [Nat.cast_sub hlt.le, Nat.cast_sub hlt'.le] at h2 ⊢
    linear_combination h2 - h1
  have h4 : g i w - g i v + j * N = g i' w' - g i' v' + j' * N := by
    refine ((ZMod.natCast_eq_natCast_iff _ _ _).1 h3).eq_of_abs_lt ?_
    rw [abs_lt]
    constructor <;> omega
  obtain hjj | hjj | hjj := lt_trichotomy (j : ℕ) j'
  · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hjj)
    rw [Nat.succ_mul] at this
    omega
  · obtain rfl := Fin.ext hjj
    have := h.length_inj i i' v hv w hvw v' hv' w' hvw' (by omega)
    obtain ⟨rfl, hvv⟩ := Sigma.mk.inj_iff.1 this
    obtain rfl := eq_of_heq hvv
    rw [add_left_cancel h1]
  · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hjj)
    rw [Nat.succ_mul] at this
    omega

/-- The end in `A i` of an edge. -/
theorem exists_mem (h : PackingLabels G A g N) {W : Type*} {i : ι} (f : V i ↪ W) {a b : W}
    (hab : ((G i).map f).Adj a b) :
    ∃ v ∈ A i, ∃ w ∉ A i, (G i).Adj v w ∧ (f v = a ∧ f w = b ∨ f v = b ∧ f w = a) := by
  obtain ⟨v, w, hvw, rfl, rfl⟩ := (SimpleGraph.map_adj f _ _ _).1 hab
  by_cases hv : v ∈ A i
  · exact ⟨v, hv, w, (h.side i v w hvw).1 hv, hvw, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨w, by_contra fun hw ↦ hv ((h.side i v w hvw).2 hw), v, hv, hvw.symm, .inr ⟨rfl, rfl⟩⟩

open Classical in
/-- The base copies in the complete graph. -/
theorem exists_cyclic (h : PackingLabels G A g N) (x : ℕ) :
    ∃ f : (i : ι) → Fin x → V i ↪ ZMod (2 * x * N + 1),
      Pairwise fun c c' : (_ : ι) × Fin x × ZMod (2 * x * N + 1) ↦
        Disjoint ((G c.1).map ((f c.1 c.2.1).trans (Equiv.addRight c.2.2).toEmbedding))
          ((G c'.1).map ((f c'.1 c'.2.1).trans (Equiv.addRight c'.2.2).toEmbedding)) := by
  have hM : x * N ≤ 2 * x * N + 1 := by nlinarith [Nat.zero_le (x * N)]
  have hlt : ∀ i (j : Fin x) v, (if v ∈ A i then g i v else g i v + j * N) ≤ x * N := by
    intro i j v
    have h1 : (j + 1) * N ≤ x * N := Nat.mul_le_mul_right N j.isLt
    have h2 := h.le i v
    rw [add_mul, one_mul] at h1
    split_ifs <;> omega
  have hinj : ∀ i (j : Fin x), Function.Injective fun v ↦
      ((if v ∈ A i then g i v else g i v + j * N : ℕ) : ZMod (2 * x * N + 1)) := by
    intro i j v w hvw
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hvw
    rw [Nat.mod_eq_of_lt (by linarith [hlt i j v, Nat.zero_le (x * N)]),
      Nat.mod_eq_of_lt (by linarith [hlt i j w, Nat.zero_le (x * N)])] at h1
    have key : ∀ v ∈ A i, ∀ w ∉ A i, g i v = g i w + j * N → v = w := by
      intro v hv w hw hvw
      obtain ⟨u, hu⟩ := h.exists_adj i v
      obtain ⟨u', hu'⟩ := h.exists_adj i w
      have h2 := h.lt i v hv u hu
      have h3 := h.le i u
      have h4 := h.lt i u' (by_contra fun hu ↦ hw ((h.side i w u' hu').2 hu)) w hu'.symm
      obtain hj | hj := Nat.eq_zero_or_pos (j : ℕ)
      · exact h.inj i (by simpa [hj] using hvw)
      · have := Nat.le_mul_of_pos_left N hj
        omega
    split_ifs at h1 with hv hw hw
    · exact h.inj i h1
    · exact key v hv w hw h1
    · exact (key w hw v hv h1.symm).symm
    · exact h.inj i (Nat.add_right_cancel h1)
  refine ⟨fun i j ↦ ⟨_, hinj i j⟩, fun c c' hcc ↦ ?_⟩
  obtain ⟨i, j, c⟩ := c
  obtain ⟨i', j', c'⟩ := c'
  rw [disjoint_iff_inf_le]
  rintro a b ⟨hab, hab'⟩
  refine (hcc ?_).elim
  obtain ⟨v, hv, w, hw, hvw, he⟩ := h.exists_mem _ hab
  obtain ⟨v', hv', w', hw', hvw', he'⟩ := h.exists_mem _ hab'
  simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Equiv.coe_addRight, hv,
    hw, hv', hw', ite_true, ite_false] at he he'
  -- the larger label of an edge is always in the upper side
  have hopp : ∀ {i i' : ι} {j j' : Fin x} {c c' : ZMod (2 * x * N + 1)} {v w : V i} {v' w' : V i'},
      v ∈ A i → (G i).Adj v w → v' ∈ A i' → (G i').Adj v' w' →
      (g i v : ZMod (2 * x * N + 1)) + c = ((g i' w' + j' * N : ℕ) : ZMod (2 * x * N + 1)) + c' →
      ((g i w + j * N : ℕ) : ZMod (2 * x * N + 1)) + c = g i' v' + c' → False := by
    intro i i' j j' c c' v w v' w' hv hvw hv' hvw' h1 h2
    have hl := h.lt i v hv w hvw
    have hl' := h.lt i' v' hv' w' hvw'
    have hle := h.le i w
    have hle' := h.le i' w'
    have hj : (j + 1) * N ≤ x * N := Nat.mul_le_mul_right N j.isLt
    have hj' : (j' + 1) * N ≤ x * N := Nat.mul_le_mul_right N j'.isLt
    rw [add_mul, one_mul] at hj hj'
    have h3 : (((g i w - g i v + j * N) + (g i' w' - g i' v' + j' * N) : ℕ) :
        ZMod (2 * x * N + 1)) = 0 := by
      push_cast [Nat.cast_sub hl.le, Nat.cast_sub hl'.le] at h1 h2 ⊢
      linear_combination h2 - h1
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h3)
    rw [mul_assoc] at this
    omega
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := he <;> obtain ⟨h1', h2'⟩ | ⟨h1', h2'⟩ := he'
  · exact h.copy_eq hM hv hvw hv' hvw' (h1.trans h1'.symm) (h2.trans h2'.symm)
  · exact (hopp hv hvw hv' hvw' (h1.trans h2'.symm) (h2.trans h1'.symm)).elim
  · exact (hopp hv hvw hv' hvw' (h1.trans h2'.symm) (h2.trans h1'.symm)).elim
  · exact h.copy_eq hM hv hvw hv' hvw' (h1.trans h1'.symm) (h2.trans h2'.symm)

open Classical in
/-- The base copies in the complete bipartite graph. -/
theorem exists_bipartite (h : PackingLabels G A g N) (x : ℕ) :
    ∃ f : (i : ι) → Fin x → V i ↪ ZMod (x * N) ⊕ ZMod (x * N),
      (∀ i j, (G i).map (f i j) ≤ completeBipartiteGraph (ZMod (x * N)) (ZMod (x * N))) ∧
      Pairwise fun c c' : (_ : ι) × Fin x × ZMod (x * N) ↦
        Disjoint
          ((G c.1).map ((f c.1 c.2.1).trans
            (Equiv.sumCongr (Equiv.addRight c.2.2) (Equiv.addRight c.2.2)).toEmbedding))
          ((G c'.1).map ((f c'.1 c'.2.1).trans
            (Equiv.sumCongr (Equiv.addRight c'.2.2) (Equiv.addRight c'.2.2)).toEmbedding)) := by
  have hinj : ∀ i (j : Fin x), Function.Injective fun v ↦
      (if v ∈ A i then .inl (g i v : ZMod (x * N)) else .inr ((g i v + j * N : ℕ) : ZMod (x * N)) :
        ZMod (x * N) ⊕ ZMod (x * N)) := by
    intro i j v w hvw
    have hx : 1 * N ≤ x * N := Nat.mul_le_mul_right N (by have := j.isLt; omega)
    obtain ⟨u, hu⟩ := h.exists_adj i v
    obtain ⟨u', hu'⟩ := h.exists_adj i w
    have hv1 := h.le i v
    have hw1 := h.le i w
    have hu1 := h.le i u
    have hu1' := h.le i u'
    dsimp only at hvw
    split_ifs at hvw with hv hw hw
    · have h1 := h.lt i v hv u hu
      have h2 := h.lt i w hw u' hu'
      refine h.inj i (((ZMod.natCast_eq_natCast_iff _ _ _).1 (Sum.inl.inj hvw)).eq_of_abs_lt ?_)
      rw [abs_lt]
      constructor <;> omega
    · have h1 := h.lt i u (by_contra fun hu2 ↦ hv ((h.side i v u hu).2 hu2)) v hu.symm
      have h2 := h.lt i u' (by_contra fun hu2 ↦ hw ((h.side i w u' hu').2 hu2)) w hu'.symm
      refine h.inj i (Nat.add_right_cancel
        (((ZMod.natCast_eq_natCast_iff _ _ _).1 (Sum.inr.inj hvw)).eq_of_abs_lt ?_))
      rw [abs_lt]
      constructor <;> omega
  refine ⟨fun i j ↦ ⟨_, hinj i j⟩, fun i j a b hab ↦ ?_, fun c c' hcc ↦ ?_⟩
  · obtain ⟨v, hv, w, hw, hvw, he⟩ := h.exists_mem _ hab
    simp only [Function.Embedding.coeFn_mk, hv, hw, ite_true, ite_false] at he
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := he <;> simp
  obtain ⟨i, j, c⟩ := c
  obtain ⟨i', j', c'⟩ := c'
  rw [disjoint_iff_inf_le]
  rintro a b ⟨hab, hab'⟩
  refine (hcc ?_).elim
  obtain ⟨v, hv, w, hw, hvw, he⟩ := h.exists_mem _ hab
  obtain ⟨v', hv', w', hw', hvw', he'⟩ := h.exists_mem _ hab'
  simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_addRight, hv, hw, hv', hw', ite_true,
    ite_false] at he he'
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := he <;> obtain ⟨h1', h2'⟩ | ⟨h1', h2'⟩ := he'
  · exact h.copy_eq le_rfl hv hvw hv' hvw' (Sum.inl.inj (h1.trans h1'.symm))
      (Sum.inr.inj (h2.trans h2'.symm))
  · exact (Sum.inl_ne_inr (h1.trans h2'.symm)).elim
  · exact (Sum.inl_ne_inr (h1.trans h2'.symm)).elim
  · exact h.copy_eq le_rfl hv hvw hv' hvw' (Sum.inl.inj (h1.trans h1'.symm))
      (Sum.inr.inj (h2.trans h2'.symm))

end PackingLabels

end LittleGrasshopper.Gracious
