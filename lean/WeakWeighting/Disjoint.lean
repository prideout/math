/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import WeakWeighting.Basic

/-!
# Reduction to disjoint edges

Lemma 2 of Note 0010: in a uniform family with vertex offsets and lists of at least three
reals, a minimal family of edges whose tests cannot all be passed consists of pairwise disjoint
edges (`pairwise_disjoint_of_minimal`).

The test on edge `e` is implied by the affine form `∑_{v ∈ e} (b v + s v) - r (b a + s a)` for
a fixed vertex `a ∈ e`, whose variables are the labels of the other edges meeting `e`
(`coeff_ne_zero_iff`). A subfamily `M` maximizing `|M| - |N(M)|` is pairwise disjoint; if it
were proper, then after solving it and freezing `N(M)` the affine forms lemma would solve
the rest.
-/

noncomputable section

open Finset Saxton

namespace LittleGrasshopper.WeakWeighting

open Hypergraph123

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] (F : E → Finset V)

/-- The coefficient of label `f` in `∑_{v ∈ e} s v - #(F e) s (a e)`. -/
def coeff (a : E → V) (e f : E) : ℝ :=
  (#(F e ∩ F f) : ℝ) - if a e ∈ F f then (#(F e) : ℝ) else 0

omit [Fintype E] [DecidableEq E] in
theorem coeff_ne_zero_iff {r : ℕ} (inj : Function.Injective F) (size : ∀ e, #(F e) = r)
    {a : E → V} (ha : ∀ e, a e ∈ F e) {e f : E} : coeff F a e f ≠ 0 ↔ Inc F e f := by
  constructor
  · intro h
    refine ⟨fun hef ↦ h ?_, ?_⟩
    · subst hef
      simp [coeff, ha e]
    · by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      have hae : a e ∉ F f := fun hf ↦ by
        simpa [hn] using mem_inter.mpr ⟨ha e, hf⟩
      exact h (by simp [coeff, hn, hae])
  · rintro ⟨hne, hmeet⟩
    have lo : 0 < #(F e ∩ F f) := card_pos.mpr hmeet
    have hi : #(F e ∩ F f) < #(F e) := by
      by_contra! h
      have hsub := inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left h)
      exact not_subset_of_ne F inj size hne hsub
    rw [coeff, sub_ne_zero]
    split
    · exact ne_of_lt (by exact_mod_cast hi)
    · exact ne_of_gt (by exact_mod_cast lo)

omit [DecidableEq E] in
theorem sum_coeff_mul (a : E → V) (x : E → ℝ) (e : E) :
    ∑ f, coeff F a e f * x f =
      ∑ v ∈ F e, incidentSum F x v - #(F e) * incidentSum F x (a e) := by
  simp only [incidentSum, coeff, sub_mul, sum_sub_distrib, mul_sum, ite_mul, zero_mul,
    mul_ite, mul_zero]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun f _ ↦ ?_
  rw [← sum_filter, show F e ∩ F f = (F e).filter (· ∈ F f) by ext; simp, sum_const,
    nsmul_eq_mul]

omit [DecidableEq E] in
/-- A failed test makes its affine form vanish. -/
theorem form_eq_zero (b : V → ℝ) (a : E → V) (ha : ∀ e, a e ∈ F e) (x : E → ℝ) (e : E)
    (h : ¬ Good F b x e) :
    ∑ f, coeff F a e f * x f + (∑ v ∈ F e, b v - #(F e) * b (a e)) = 0 := by
  simp only [Good, not_exists, not_and, not_not] at h
  have hs : ∑ v ∈ F e, (b v + incidentSum F x v) =
      #(F e) * (b (a e) + incidentSum F x (a e)) := by
    rw [sum_congr rfl fun v hv ↦ h v hv (a e) (ha e), sum_const, nsmul_eq_mul]
  rw [sum_coeff_mul, sum_add_distrib] at *
  linarith

variable {F}

omit [DecidableEq E] in
/-- **Lemma 2.** A minimal failing family of tests consists of pairwise disjoint edges. -/
theorem pairwise_disjoint_of_minimal {r : ℕ} (inj : Function.Injective F) (hr : 0 < r)
    (size : ∀ e, #(F e) = r) (b : V → ℝ) (L : E → Finset ℝ) (hL : ∀ e, 2 < #(L e))
    {R : Finset E} (fail : ¬ Feas (fun e x ↦ Good F b x e) L R)
    (hmin : ∀ T ⊂ R, Feas (fun e x ↦ Good F b x e) L T) :
    ∀ e ∈ R, ∀ f ∈ R, e ≠ f → Disjoint (F e) (F f) := by
  classical
  have hne (e : E) : (F e).Nonempty := card_pos.mp (by rw [size]; exact hr)
  choose a ha using hne
  let N : Finset E → Finset E := fun S ↦ hits (coeff F a) univ S
  have memN (S : Finset E) (f : E) : f ∈ N S ↔ ∃ e ∈ S, Inc F e f := by
    simp only [N, in_hits, mem_univ, true_and]
    exact exists_congr fun e ↦ and_congr_right fun _ ↦ coeff_ne_zero_iff F inj size ha
  let δ : Finset E → ℤ := fun S ↦ #S - #(N S)
  obtain ⟨M₀, hM₀, maximal⟩ := exists_max_image R.powerset δ ⟨∅, empty_mem_powerset _⟩
  obtain ⟨M, hM, least⟩ := exists_min_image (R.powerset.filter (δ · = δ M₀)) card
    ⟨M₀, mem_filter.mpr ⟨hM₀, rfl⟩⟩
  obtain ⟨hMR, hδM⟩ := mem_filter.mp hM
  have hMR' := mem_powerset.mp hMR
  -- The maximizer `M` is pairwise disjoint.
  have disjM : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (F e) (F f) := by
    by_contra! hc
    obtain ⟨e₀, he₀, f₀, hf₀, hef, hmeet⟩ := hc
    let X := M.filter fun e ↦ ∃ f ∈ M, Inc F f e
    have hX : X ⊆ M := filter_subset _ _
    have hXN : X ⊆ N M := fun e he ↦ (memN M e).mpr (mem_filter.mp he).2
    have hXne : X.Nonempty :=
      ⟨f₀, mem_filter.mpr ⟨hf₀, e₀, he₀, hef, not_disjoint_iff_nonempty_inter.mp hmeet⟩⟩
    have hsub : N (M \ X) ⊆ N M \ X := by
      intro f hf
      obtain ⟨e, he, hinc⟩ := (memN _ f).mp hf
      obtain ⟨heM, heX⟩ := mem_sdiff.mp he
      refine mem_sdiff.mpr ⟨(memN M f).mpr ⟨e, heM, hinc⟩, fun hfX ↦ heX ?_⟩
      refine mem_filter.mpr ⟨heM, f, (mem_filter.mp hfX).1, Ne.symm hinc.1, ?_⟩
      rw [inter_comm]
      exact hinc.2
    have c1 : #(N (M \ X)) ≤ #(N M) - #X := by
      rw [← card_sdiff_of_subset hXN]
      exact card_le_card hsub
    have c2 : #(M \ X) = #M - #X := card_sdiff_of_subset hX
    have c3 : #X ≤ #M := card_le_card hX
    have c4 : #X ≤ #(N M) := card_le_card hXN
    have hle := maximal (M \ X) (mem_powerset.mpr (sdiff_subset.trans hMR'))
    have hge : δ M ≤ δ (M \ X) := by
      simp only [δ]
      omega
    have heq : δ (M \ X) = δ M₀ := le_antisymm hle (hδM ▸ hge)
    have hlt : #(M \ X) < #M := card_lt_card (sdiff_ssubset hX hXne)
    exact hlt.not_ge (least _ (mem_filter.mpr
      ⟨mem_powerset.mpr (sdiff_subset.trans hMR'), heq⟩))
  by_cases hMeq : M = R
  · exact hMeq ▸ disjM
  exfalso
  apply fail
  obtain ⟨x, hx, hgood⟩ := hmin M (ssubset_of_subset_of_ne hMR' hMeq)
  let A : E → E → ℝ := fun e f ↦ if f ∈ N M then 0 else coeff F a e f
  let d : E → ℝ := fun e ↦
    ∑ f ∈ N M, coeff F a e f * x f + (∑ v ∈ F e, b v - #(F e) * b (a e))
  have hA (T : Finset E) : hits A univ T = N T \ N M := by
    ext f
    rw [mem_sdiff]
    change f ∈ hits A univ T ↔ f ∈ hits (coeff F a) univ T ∧ f ∉ N M
    rw [in_hits, in_hits]
    by_cases hf : f ∈ N M <;> simp [A, hf]
  have bound (T : Finset E) (hT : T ⊆ R \ M) : 2 * #T ≤ 2 * #(hits A univ T) := by
    rw [hA]
    have dis : Disjoint M T := disjoint_left.mpr fun _ hm ht ↦ (mem_sdiff.mp (hT ht)).2 hm
    have hU : N (M ∪ T) = N M ∪ N T := by
      ext f
      simp only [memN, mem_union, or_and_right, exists_or]
    have h := maximal (M ∪ T) (mem_powerset.mpr (union_subset hMR' (hT.trans sdiff_subset)))
    rw [← hδM] at h
    simp only [δ, card_union_of_disjoint dis, hU] at h
    push_cast at h
    have e1 := card_union_add_card_inter (N M) (N T)
    have e2 := card_sdiff_add_card_inter (N T) (N M)
    rw [inter_comm] at e2
    omega
  obtain ⟨y, hy, hform⟩ := exists_choice A d (R \ M) 2 bound L hL
  let z : E → ℝ := fun f ↦ if f ∈ N M then x f else y f
  refine ⟨z, fun f ↦ by by_cases hf : f ∈ N M <;> simp [z, hf, hx f, hy f], fun e he ↦ ?_⟩
  by_cases heM : e ∈ M
  · refine good_congr F b (fun f hf ↦ ?_) (hgood e heM)
    have : f ∈ N M := (memN M f).mpr ⟨e, heM, hf⟩
    simp [z, this]
  · by_contra hn
    apply hform e (mem_sdiff.mpr ⟨he, heM⟩)
    rw [← form_eq_zero F b a ha z e hn]
    simp only [d, ← add_assoc]
    congr 1
    rw [← univ_inter (N M), ← sum_ite_mem, ← sum_add_distrib]
    exact sum_congr rfl fun f _ ↦ by by_cases hf : f ∈ N M <;> simp [A, z, hf]

end LittleGrasshopper.WeakWeighting
