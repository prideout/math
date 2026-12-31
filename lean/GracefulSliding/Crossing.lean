/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Forest

/-!
# Positions that leave a tree

Among many trees of a forest, one has a pair of labels at a given distance `d` with only one member
in it. Otherwise each tree is a union of residue classes modulo `d`. Then some tree is a single
class, but it would need more multiples of `d` as lengths than there are.
-/

noncomputable section

open Finset Submodule

namespace LittleGrasshopper.Sliding

variable {N d : ℕ} {D : Finset ℕ} {p : ℕ → ℕ}

/-- A star with center `a` in the span of a set of edges has at most as many edges. -/
theorem card_le_of_star {Y : Finset ℕ} {a : ℕ} (ha : a ∉ Y)
    (h : ∀ y ∈ Y, Join (Sp D p) y a) : #Y ≤ #D := by
  classical
  have hi : LinearIndependent ℚ fun y : Y ↦ δ y - δ a := by
    rw [linearIndependent_iff']
    intro s g hs y hy
    have h1 := congrArg (ind (· = (y : ℕ))) hs
    rw [map_sum, map_zero] at h1
    have h2 : ∀ i ∈ s, ind (· = (y : ℕ)) (g i • (δ (i : ℕ) - δ a)) = if i = y then g i else 0 := by
      intro i _
      have hay : a ≠ y := fun h ↦ ha (h ▸ y.property)
      rw [map_smul, map_sub, ind_δ, ind_δ, ite_eq_right hay, sub_zero]
      by_cases hiy : i = y
      · rw [ite_eq_left (congrArg Subtype.val hiy), ite_eq_left hiy, smul_eq_mul, mul_one]
      · rw [ite_eq_right fun h ↦ hiy (Subtype.ext h), ite_eq_right hiy, smul_zero]
    rw [sum_congr rfl h2, sum_ite_eq' s y, ite_eq_left hy] at h1
    exact h1
  have hf : FiniteDimensional ℚ (Sp D p) :=
    FiniteDimensional.span_of_finite ℚ ((finite_toSet D).image _)
  have h1 := finrank_span_eq_card hi
  have h2 : span ℚ (Set.range fun y : Y ↦ δ y - δ a) ≤ Sp D p := by
    rw [span_le]; rintro _ ⟨y, rfl⟩; exact h y y.property
  have h3 := Submodule.finrank_mono h2
  have h4 : Module.finrank ℚ (Sp D p) ≤ #D := by
    have := finrank_span_finset_le_card (R := ℚ) (D.image fun d ↦ vec d (p d))
    rw [coe_image] at this
    exact this.trans card_image_le
  rw [h1, Fintype.card_coe] at h3
  exact h3.trans h4

/-- Keep only the labels satisfying `P`. -/
def keep (P : ℕ → Prop) : V →ₗ[ℚ] V :=
  open scoped Classical in Finsupp.lsum ℚ fun y ↦ if P y then Finsupp.lsingle y else 0

open scoped Classical in
@[simp] theorem keep_δ (P : ℕ → Prop) (y : ℕ) : keep P (δ y) = if P y then δ y else 0 := by
  unfold keep δ
  rw [Finsupp.lsum_single]
  split_ifs <;> simp

/-- Two labels of a tree are joined by the edges inside this tree. -/
theorem join_inside {x y : ℕ} (h : Join (Sp D p) x y) :
    ∃ D' ⊆ D, (∀ g ∈ D', Join (Sp D p) (p g) x) ∧ Join (Sp D' p) x y ∧
      ∀ g ∈ D, Join (Sp D p) (p g) x → g ∈ D' := by
  classical
  refine ⟨D.filter fun g ↦ Join (Sp D p) (p g) x, filter_subset _ _,
    fun g hg ↦ (mem_filter.1 hg).2, ?_, fun g hg hx ↦ mem_filter.2 ⟨hg, hx⟩⟩
  have h1 : (Sp D p).map (keep (Join (Sp D p) · x)) ≤
      Sp (D.filter fun g ↦ Join (Sp D p) (p g) x : Finset ℕ) p := by
    rw [Sp, Submodule.map_span, span_le]
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have hg' : Join (Sp D p) (p g + g) (p g) := vec_mem_Sp hg
    have he : keep (Join (Sp D p) · x) (vec g (p g)) =
        keep (Join (Sp D p) · x) (δ (p g + g)) - keep (Join (Sp D p) · x) (δ (p g)) :=
      map_sub _ _ _
    change keep (Join (Sp D p) · x) (vec g (p g)) ∈ _
    rw [he, keep_δ, keep_δ]
    by_cases hx : Join (Sp D p) (p g) x
    · rw [ite_eq_left hx, ite_eq_left (hg'.trans hx)]
      exact vec_mem_Sp (mem_coe.2 (mem_filter.2 ⟨hg, hx⟩))
    · rw [ite_eq_right hx, ite_eq_right fun h' ↦ hx (hg'.symm.trans h'), sub_zero]
      exact zero_mem _
  have h2 := h1 (Submodule.mem_map_of_mem h)
  rw [map_sub, keep_δ, keep_δ, ite_eq_left (Join.refl x), ite_eq_left h.symm] at h2
  exact h2

/-- Some tree with a label in `S` contains exactly one member of a pair at distance `d`. -/
theorem exists_crossing {S : Finset ℕ} (hd : 1 ≤ d) (hN : 2 * d ≤ N + 1)
    (hb : ∀ g ∈ D, 1 ≤ g ∧ p g + g ≤ N) (hS : ∀ i ∈ S, i ≤ N)
    (hdis : ∀ i ∈ S, ∀ j ∈ S, Join (Sp D p) i j → i = j)
    (hdS : ∀ i ∈ S, ¬ Join (Sp D p) (p d) i) (hcard : d < 2 * #S) :
    ∃ i ∈ S, ∃ x, x + d ≤ N ∧ ¬ (Join (Sp D p) x i ↔ Join (Sp D p) (x + d) i) := by
  classical
  by_contra! hc
  -- each tree is a union of residue classes
  have hmod : ∀ i ∈ S, ∀ x ≤ N, Join (Sp D p) x i ↔ Join (Sp D p) (x % d) i := by
    intro i hi x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx
      rcases lt_or_ge x d with h | h
      · rw [Nat.mod_eq_of_lt h]
      · have h1 := hc i hi (x - d) (by omega)
        rw [Nat.sub_add_cancel h] at h1
        rw [← h1, ih (x - d) (by omega) (by omega), ← Nat.mod_eq_sub_mod h]
  -- one tree is a single class
  have hone : ∃ i ∈ S, ∀ x ≤ N, Join (Sp D p) x i → x % d = i % d := by
    by_contra! hc'
    choose! f hf1 hf2 hf3 using hc'
    have hcl : ∀ i ∈ S, ∀ j ∈ S, ∀ x y, Join (Sp D p) x i → Join (Sp D p) y j → x ≤ N → y ≤ N →
        x % d = y % d → i = j := by
      intro i hi j hj x y hx hy hxN hyN hxy
      refine hdis i hi j hj ?_
      have h1 := (hmod i hi x hxN).1 hx
      have h2 := (hmod j hj y hyN).1 hy
      rw [hxy] at h1
      exact h1.symm.trans h2
    have h1 : #(S.image (· % d) ∪ S.image fun i ↦ f i % d) ≤ d := by
      have : S.image (· % d) ∪ S.image (fun i ↦ f i % d) ⊆ range d := by
        intro x hx
        rcases mem_union.1 hx with hx | hx <;> obtain ⟨i, -, rfl⟩ := mem_image.1 hx <;>
          exact mem_range.2 (Nat.mod_lt _ hd)
      simpa using card_le_card this
    rw [card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn] at h1
    · omega
    · exact fun i hi j hj h ↦ hcl i hi j hj _ _ (hf2 i hi) (hf2 j hj) (hf1 i hi) (hf1 j hj) h
    · exact fun i hi j hj h ↦
        hcl i hi j hj _ _ (Join.refl i) (Join.refl j) (hS i hi) (hS j hj) h
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      obtain ⟨j, hj, hij⟩ := mem_image.1 hx'
      have := hcl i hi j hj _ _ (Join.refl i) (hf2 j hj) (hS i hi) (hf1 j hj) hij.symm
      subst this
      exact hf3 i hi hij
  obtain ⟨i, hi, hix⟩ := hone
  set r := i % d with hr
  have hrd : r < d := Nat.mod_lt _ hd
  have hri : Join (Sp D p) r i := (hmod i hi i (hS i hi)).1 (Join.refl i)
  -- the other members of the class
  set b := (N - r) / d with hbdef
  have hb1 : 1 ≤ b := (Nat.one_le_div_iff hd).2 (by omega)
  have hjoin : ∀ k ≤ b, Join (Sp D p) (r + k * d) r := by
    intro k hk
    have hkN : r + k * d ≤ N := by
      have := (Nat.le_div_iff_mul_le hd).1 (hbdef ▸ hk); omega
    refine Join.trans ((hmod i hi _ hkN).2 ?_) hri.symm
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrd]; exact hri
  obtain ⟨D', hD', h1, -, h3⟩ := join_inside (Join.refl (L := Sp D p) r)
  have hstar : #((Icc 1 b).image fun k ↦ r + k * d) ≤ #D' := by
    refine card_le_of_star (p := p) (a := r) ?_ ?_
    · intro h
      obtain ⟨k, hk, hk'⟩ := mem_image.1 h
      have : 0 < k * d := Nat.mul_pos (mem_Icc.1 hk).1 hd
      omega
    · intro y hy
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hy
      obtain ⟨D'', hD'', h1', h2', -⟩ := join_inside (hjoin k (mem_Icc.1 hk).2).symm
      refine h2'.symm.mono (Sp_mono fun g hg ↦ ?_)
      exact h3 g (hD'' hg) (h1' g hg)
  have hsub : D' ⊆ (Icc 2 b).image (· * d) := by
    intro g hg
    have hgD := hD' hg
    have hg1 := (h1 g hg).trans hri
    have hg0 : Join (Sp D p) (p g + g) (p g) := vec_mem_Sp hgD
    have hg2 : Join (Sp D p) (p g + g) i := hg0.trans hg1
    have hbg := hb g hgD
    have m1 := hix _ (by omega) hg1
    have m2 := hix _ hbg.2 hg2
    have hdvd : d ∣ g := by
      have h5 : p g % d = (p g + g) % d := m1.trans m2.symm
      have := (Nat.modEq_iff_dvd' (Nat.le_add_right (p g) g)).1 h5
      simpa using this
    obtain ⟨k, rfl⟩ := hdvd
    have hrp : r ≤ p (d * k) := m1 ▸ Nat.mod_le _ _
    refine mem_image.2 ⟨k, mem_Icc.2 ⟨?_, ?_⟩, by ring⟩
    · by_contra hk
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · omega
      · rw [mul_one] at hg1; exact hdS i hi hg1
    · rw [hbdef, Nat.le_div_iff_mul_le hd, mul_comm]; omega
  have hc1 : #((Icc 1 b).image fun k ↦ r + k * d) = b := by
    rw [card_image_of_injective _ (fun k k' h ↦ ?_)]
    · simp
    · exact Nat.eq_of_mul_eq_mul_right hd (by simpa using h)
  have hc2 := (card_le_card hsub).trans card_image_le
  rw [Nat.card_Icc] at hc2
  omega

end LittleGrasshopper.Sliding
