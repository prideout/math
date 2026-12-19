/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Saxton.Squarefree
import Saxton.Top

/-!
# The List 1-2-3 Conjecture

Let `G` be a finite simple graph with no connected component isomorphic to `K₂`, and let every edge
have a list of three distinct real numbers. Bartnicki, Grytczuk, and Niwczyk (2009) conjectured
that one can choose a label from each list such that adjacent vertices have different sums of
incident labels. This file proves it as `list123`, and with a fixed offset at every vertex as
`list123_with_offsets`.

By the Combinatorial Nullstellensatz, it is enough that the product of the differences of the sums
at the two ends of every edge contains a monomial with all exponents at most two. This is
`exists_cubeFree_monomial`. The proof uses Cinna Davis's formalization of the Saxton–Yu permanent
conjecture, which is in the folder `Saxton`.

The rows of a matrix `A : E → E → ℝ` are linear forms, and `Saxton.weight (flip A) d D R` is the
coefficient of the monomial with exponents `d` in the product of the rows `R`, restricted to the
variables in `D`.
-/

noncomputable section

open Finset MvPolynomial Saxton SimpleGraph

namespace LittleGrasshopper

section LinearForms

variable {E : Type} {R D : Finset E} (A : E → E → ℝ)

/-- A nonzero coefficient of full degree with every exponent at most two. -/
private def Certified (R D : Finset E) : Prop :=
  ∃ d : E → ℕ, (∀ j, d j ≤ 2) ∧ R.card = budget d D ∧ weight (flip A) d D R ≠ 0

/-- Lemma 2 of the note. Double each column. Hall's inequality then gives the expansion needed
for Davis's selection theorem. The multiplicity of each chosen column is
at most two. Transposing converts the selected coefficient back to ours. -/
private theorem hall_weight (hall : ∀ S ⊆ R, S.card ≤ (hits A D S).card) :
    Certified A R D := by
  classical
  let M := fun i ↦ Sum.elim (A i) (A i)
  have h : Expands M (fun _ ↦ 1) R (D.disjSum D) := by
    intro S hs _
    have eq : hits M (D.disjSum D) S = (hits A D S).disjSum (hits A D S) := by
      ext j
      cases j <;> simp [in_hits, M]
    rw [eq, card_disjSum, show budget (fun _ ↦ 1) S = S.card by simp [budget]]
    have := hall S hs
    omega
  obtain ⟨B, hb, hc, hw⟩ := Log.selection (fun _ _ ↦ Nat.zero_lt_one) h
  obtain ⟨hl, hr⟩ := subset_disjSum.mp hb
  let d := fun j ↦ (if j ∈ B.toLeft then 1 else 0) + (if j ∈ B.toRight then 1 else 0)
  have size : R.card = budget d D := by
    simp only [budget, d, sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hl,
      inter_eq_right.mpr hr]
    simpa [budget, card_toLeft_add_card_toRight] using hc.symm
  refine ⟨d, fun j ↦ by unfold d; split_ifs <;> decide, size, ?_⟩
  have eq : product M R B = rowPowers (flip A) d D R := by
    conv => lhs; rw [← toLeft_disjSum_toRight (u := B)]
    simp only [product, prod_disjSum, rowPowers, d, pow_add, prod_mul_distrib, pow_ite,
      pow_one, pow_zero, prod_ite_mem, inter_eq_right.mpr hl, inter_eq_right.mpr hr]
    rfl
  rw [weight, eq, squarefree_eq (flip A) (Subset.refl R) size] at hw
  exact right_ne_zero_of_mul hw

/-- The factor `A` of the note. On an independent set of rows each variable occurs at most twice.
Any nonzero term works. The expansion identifies the factors that use it. -/
private theorem sparse_weight (hne : ∀ i ∈ R, ∃ j ∈ D, A i j ≠ 0)
    (cap : ∀ j, (R.filter fun i ↦ A i j ≠ 0).card ≤ 2) :
    Certified A R D := by
  classical
  have hp : product (flip A) D R ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi hz ↦ ?_
    obtain ⟨j, hj, hn⟩ := hne i hi
    have hd := col_deriv hj (flip A) i
    rw [hz, map_zero] at hd
    exact hn (C_injective E ℝ (hd.symm.trans (map_zero C).symm))
  obtain ⟨d, hd⟩ := support_nonempty.mpr hp
  have hn := mem_support_iff.mp hd
  have hx := hn
  rw [Saxton.expand, coeff_sum] at hx
  obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero hx
  rw [coeff_monomial] at hf
  split at hf
  case isFalse => contradiction
  case isTrue eq =>
    let g := fun i : ↥R ↦ (f i).val
    have ht : target (index g) D = d := by
      ext j
      rw [target_apply, ← eq]
      by_cases hj : j ∈ D
      · rw [ite_eq_left hj]
      · rw [ite_eq_right hj, idx_zero (i := j) (fun i ↦ (f i).val)
          (fun i he ↦ hj (he ▸ (f i).property))]
    refine ⟨index g, fun j ↦ ?_, ?_, by rw [weight, ht]; exact hn⟩
    · have hc := idx_hit g {j}
      simp only [sum_singleton, mem_singleton] at hc
      rw [hc]
      refine (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans (cap j)
      intro i hi
      have he : (f i).val = j := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨i.property, he ▸ (prod_ne_zero_iff.mp hf i (mem_univ _))⟩
    · rw [budget, idx_hit, filter_true_of_mem (fun i _ ↦ (f i).property)]
      simp

variable [Fintype E] [DecidableEq E]

/-- Lemma 3 of the note. Take the isolated members of a maximum-deficiency set of rows.
They still maximize deficiency, so the remaining rows satisfy Hall's
condition after deleting the variables used by these members. -/
private theorem split_rows (symm : ∀ i j, A i j ≠ 0 → A j i ≠ 0) :
    ∃ m : Finset E, (∀ i ∈ m, ∀ j ∈ m, A i j = 0) ∧
      ∀ t ⊆ univ \ m, t.card ≤ (hits A (univ \ hits A univ m) t).card := by
  let N := hits A univ
  let δ := fun s : Finset E ↦ (s.card : ℤ) - (N s).card
  obtain ⟨s, _, hs⟩ := exists_max_image univ δ univ_nonempty
  let m := s \ N s
  have no : ∀ i ∈ m, ∀ j ∈ s, A i j = 0 := by
    intro i hi j hj
    by_contra ne
    exact (mem_sdiff.mp hi).2 (in_hits.mpr ⟨mem_univ _, j, hj, symm i j ne⟩)
  have sub : N m ⊆ N s \ s := by
    intro j hj
    obtain ⟨hu, i, hi, hij⟩ := in_hits.mp hj
    exact mem_sdiff.mpr ⟨in_hits.mpr ⟨hu, i, (mem_sdiff.mp hi).1, hij⟩, fun h ↦ hij (no i hi j h)⟩
  have maximal : δ s ≤ δ m := by
    have h₁ := card_sdiff_add_card_inter s (N s)
    have h₂ := card_sdiff_add_card_inter (N s) s
    rw [inter_comm] at h₂
    have h₃ := card_le_card sub
    unfold δ m at *
    omega
  refine ⟨m, fun i hi j hj ↦ no i hi j (mem_sdiff.mp hj).1, ?_⟩
  intro t ht
  have h := (hs (m ∪ t) (mem_univ _)).trans maximal
  have hd : Disjoint m t :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_sdiff.mp (ht h₂)).2 h₁
  unfold δ N at h
  rw [Saxton.split_support, card_union_of_disjoint hd] at h
  have := card_union_le (hits A univ m) (hits A (univ \ hits A univ m) t)
  omega

/-- Join the two coefficients. No row of m can use a variable outside
D, and the other coefficient uses only variables outside D. -/
private theorem combine (m : Finset E) (D : Finset E)
    (hz : ∀ j ∈ univ \ D, ∀ i ∈ m, A i j = 0)
    (left : Certified A m D) (right : Certified A (univ \ m) (univ \ D)) :
    ∃ d : E →₀ ℕ, d.degree = (univ : Finset E).card ∧ (∀ j, d j ≤ 2) ∧
      (product (flip A) univ univ).coeff d ≠ 0 := by
  obtain ⟨a, ha, ca, h₁⟩ := left
  obtain ⟨b, hb, cb, h₂⟩ := right
  let d := fun j ↦ if j ∈ D then a j else b j
  have inD (j) (hj : j ∈ D) : d j = a j := ite_eq_left hj
  have outD (j) (hj : j ∈ univ \ D) : d j = b j := ite_eq_right (mem_sdiff.mp hj).2
  have hR : (univ \ m).card = budget d (univ \ D) :=
    cb.trans (sum_congr rfl outD).symm
  refine ⟨target d univ, ?_, ?_, ?_⟩
  · rw [deg_target, ← sdiff_union_of_subset (subset_univ D), budget_sum _ sdiff_disjoint,
      ← hR, show budget d D = budget a D from sum_congr rfl inD, ← ca,
      ← card_union_of_disjoint sdiff_disjoint, sdiff_union_of_subset (subset_univ m),
      sdiff_union_of_subset (subset_univ D)]
  · intro j
    simp only [target_apply, mem_univ, ite_true, d]
    split
    · exact ha j
    · exact hb j
  · have he := weight_factor (c := flip A) sdiff_disjoint sdiff_disjoint hz hR
    rw [sdiff_union_of_subset (subset_univ D), sdiff_union_of_subset (subset_univ m)] at he
    change weight (flip A) d univ univ ≠ 0
    rw [he, weight, weight,
      show target d D = target a D from sum_congr rfl (fun i hi ↦ by rw [inD i hi]),
      show target d (univ \ D) = target b (univ \ D) from
        sum_congr rfl (fun i hi ↦ by rw [outD i hi])]
    exact mul_ne_zero h₂ h₁

end LinearForms

section Differences

variable {V : Type} {G : SimpleGraph V}

open scoped Classical in
/-- The coefficient of `x f` in the difference `Δ e = s(u) - s(v)`, where `e = uv` is oriented
arbitrarily, by `Quot.out`. -/
def differenceCoeff (e f : G.edgeSet) : ℝ :=
  (if e.val.out.1 ∈ f.val then 1 else 0) - (if e.val.out.2 ∈ f.val then 1 else 0)

private theorem eq_out (e : G.edgeSet) : e.val = s(e.val.out.1, e.val.out.2) := by
  rw [Sym2.mk, e.val.out_eq]

private theorem out_adj (e : G.edgeSet) : G.Adj e.val.out.1 e.val.out.2 := by
  have h := e.property
  rwa [eq_out e, mem_edgeSet] at h

/-- The variable `x f` occurs in `Δ e` if and only if `f` is another edge that meets `e`. -/
theorem differenceCoeff_ne_zero (e f : G.edgeSet) :
    differenceCoeff e f ≠ 0 ↔ e ≠ f ∧ ∃ v ∈ e.val, v ∈ f.val := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro rfl
      simp [differenceCoeff, Sym2.out_fst_mem, Sym2.out_snd_mem] at h
    · by_contra! hf
      simp [differenceCoeff, hf _ e.val.out_fst_mem, hf _ e.val.out_snd_mem] at h
  · rintro ⟨hne, v, he, hf⟩
    have hboth : ¬(e.val.out.1 ∈ f.val ∧ e.val.out.2 ∈ f.val) := fun h ↦
      hne (Subtype.ext ((eq_out e).trans ((Sym2.mem_and_mem_iff (out_adj e).ne).1 h).symm))
    rw [eq_out e, Sym2.mem_iff] at he
    rcases he with rfl | rfl
    · simp [differenceCoeff, hf, show e.val.out.2 ∉ f.val from fun h ↦ hboth ⟨hf, h⟩]
    · simp [differenceCoeff, hf, show e.val.out.1 ∉ f.val from fun h ↦ hboth ⟨h, hf⟩]

/-- Lemma 3(a) of the note: every variable occurs in at most two differences of a matching. -/
private theorem card_filter_le_two (m : Finset G.edgeSet)
    (hm : ∀ e ∈ m, ∀ f ∈ m, differenceCoeff e f = 0) (f : G.edgeSet) :
    #{e ∈ m | differenceCoeff e f ≠ 0} ≤ 2 := by
  classical
  have one (v : V) : #{e ∈ m | v ∈ e.val} ≤ 1 := by
    refine card_le_one.mpr fun e he e' he' ↦ ?_
    obtain ⟨hem, hev⟩ := mem_filter.mp he
    obtain ⟨hem', hev'⟩ := mem_filter.mp he'
    exact by_contra fun h ↦ (differenceCoeff_ne_zero e e').mpr ⟨h, v, hev, hev'⟩ (hm e hem e' hem')
  have sub : {e ∈ m | differenceCoeff e f ≠ 0} ⊆
      {e ∈ m | f.val.out.1 ∈ e.val} ∪ {e ∈ m | f.val.out.2 ∈ e.val} := by
    intro e he
    obtain ⟨hem, hef⟩ := mem_filter.mp he
    obtain ⟨-, v, hve, hvf⟩ := (differenceCoeff_ne_zero e f).mp hef
    rw [eq_out f, Sym2.mem_iff] at hvf
    rcases hvf with rfl | rfl <;> simp [hem, hve]
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (one _) (one _)))

/-- If no component is `K₂`, then every edge meets another edge. -/
private theorem exists_edge_meeting
    (hG : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (e : G.edgeSet) : ∃ f, e ≠ f ∧ ∃ v ∈ e.val, v ∈ f.val := by
  obtain ⟨e, he⟩ := e
  induction e with | _ u v
  by_contra! h
  have huv : G.Adj u v := he
  have hu (w) (hw : G.Adj u w) : w = v := by
    by_contra hne
    refine h ⟨s(u, w), hw⟩ (fun heq ↦ hne ?_) u (by simp) (by simp)
    exact (Sym2.congr_right.mp (congrArg Subtype.val heq)).symm
  have hv (w) (hw : G.Adj v w) : w = u := by
    by_contra hne
    refine h ⟨s(v, w), hw⟩ (fun heq ↦ hne ?_) v (by simp) (by simp)
    exact (Sym2.congr_right.mp (Sym2.eq_swap.trans (congrArg Subtype.val heq))).symm
  have walk {a w : V} (p : G.Walk a w) (ha : a = u ∨ a = v) : w = u ∨ w = v := by
    induction p with
    | nil => exact ha
    | cons hadj _ ih =>
      refine ih ?_
      rcases ha with rfl | rfl
      · exact Or.inr (hu _ hadj)
      · exact Or.inl (hv _ hadj)
  let c := G.connectedComponentMk u
  have hvc : v ∈ c.supp := ConnectedComponent.sound huv.symm.reachable
  let g : Fin 2 → c.supp := ![⟨u, rfl⟩, ⟨v, hvc⟩]
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      have := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> simp [g, huv.ne, huv.ne'] at this ⊢
    · rintro ⟨w, hw⟩
      obtain ⟨p⟩ := ConnectedComponent.exact hw
      rcases walk p.reverse (Or.inl rfl) with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  refine (hG c).false (RelIso.symm ⟨Equiv.ofBijective g hg, ?_⟩)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [g, ConnectedComponent.toSimpleGraph, huv, huv.symm]

/-- The product of all differences contains a monomial with all exponents at most two. -/
theorem exists_cubeFree_monomial [Fintype G.edgeSet]
    (hG : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g completeGraph (Fin 2))) :
    ∃ d : G.edgeSet →₀ ℕ, d.degree = Fintype.card G.edgeSet ∧ (∀ e, d e ≤ 2) ∧
      (∏ e : G.edgeSet, ∑ f : G.edgeSet, C (differenceCoeff e f) * X f).coeff d ≠ 0 := by
  classical
  obtain ⟨m, hm, hall⟩ := split_rows (differenceCoeff (G := G)) fun e f hef ↦ by
    obtain ⟨hne, v, hve, hvf⟩ := (differenceCoeff_ne_zero e f).mp hef
    exact (differenceCoeff_ne_zero f e).mpr ⟨hne.symm, v, hvf, hve⟩
  refine combine differenceCoeff m (hits differenceCoeff univ m) ?_
    (sparse_weight differenceCoeff ?_ (card_filter_le_two m hm)) (hall_weight differenceCoeff hall)
  · intro f hf e he
    exact by_contra fun h ↦ (mem_sdiff.mp hf).2 (in_hits.mpr ⟨mem_univ _, e, he, h⟩)
  · intro e he
    obtain ⟨f, hf⟩ := exists_edge_meeting hG e
    have h := (differenceCoeff_ne_zero e f).mpr hf
    exact ⟨f, in_hits.mpr ⟨mem_univ _, e, he, h⟩, h⟩

end Differences

/-- The **List 1-2-3 Conjecture** with offsets: if no component of a finite graph `G` is `K₂`, and
every edge has a list of three real numbers, then one can choose a label from each list such that
the sums `b v + ∑ x e` over the edges at `v` are different at any two adjacent vertices. -/
theorem list123_with_offsets {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (L : Sym2 V → Finset ℝ) (hL : ∀ e ∈ G.edgeSet, #(L e) = 3) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ ∀ u v, G.Adj u v →
      b u + ∑ e ∈ G.incidenceFinset u, x e ≠ b v + ∑ e ∈ G.incidenceFinset v, x e := by
  classical
  obtain ⟨d, hd, hb, hn⟩ := exists_cubeFree_monomial hG
  let c (e : G.edgeSet) := b e.val.out.1 - b e.val.out.2
  let P := affinePoly differenceCoeff c univ univ
  have hp : P.coeff d ≠ 0 := by
    unfold P
    rw [affine_top differenceCoeff c univ univ hd]
    exact hn
  have ht : P.totalDegree = d.degree :=
    le_antisymm ((deg_affine _ _ _ _).trans_eq hd.symm) (le_totalDegree (mem_support_iff.mpr hp))
  obtain ⟨y, hy, hz⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P d hp ht (fun e ↦ L e)
    fun e ↦ (hb e).trans_lt (by rw [hL e e.property]; decide)
  let x (e : Sym2 V) : ℝ := if h : e ∈ G.edgeSet then y ⟨e, h⟩ else 0
  have hx (e : G.edgeSet) : x e = y e := dite_eq_left e.property
  have hs (v : V) :
      ∑ e ∈ G.incidenceFinset v, x e = ∑ e : G.edgeSet, if v ∈ e.val then y e else 0 := by
    rw [incidenceFinset_eq_filter, sum_filter, sum_subtype G.edgeFinset fun _ ↦ mem_edgeFinset]
    exact sum_congr rfl fun e _ ↦ by rw [hx]
  have key (e : G.edgeSet) : b e.val.out.1 + ∑ f ∈ G.incidenceFinset e.val.out.1, x f ≠
      b e.val.out.2 + ∑ f ∈ G.incidenceFinset e.val.out.2, x f := by
    have h : (∑ f, differenceCoeff e f * y f) + c e ≠ 0 := by
      simp only [P, affinePoly, map_prod, prod_ne_zero_iff] at hz
      simpa [col, flip] using hz e (mem_univ e)
    simp only [differenceCoeff, c, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib] at h
    rw [hs, hs]
    intro he
    apply h
    linear_combination he
  refine ⟨x, fun e he ↦ ?_, fun u v huv ↦ ?_⟩
  · rw [hx ⟨e, he⟩]
    exact hy ⟨e, he⟩
  · have h := key ⟨s(u, v), huv⟩
    rcases Sym2.eq_iff.mp (eq_out ⟨s(u, v), huv⟩) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [← h₁, ← h₂] at h
    · rw [← h₁, ← h₂] at h
      exact h.symm

/-- The **List 1-2-3 Conjecture** (Bartnicki, Grytczuk, and Niwczyk, 2009). -/
theorem list123 {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ c : G.ConnectedComponent, IsEmpty (c.toSimpleGraph ≃g completeGraph (Fin 2)))
    (L : Sym2 V → Finset ℝ) (hL : ∀ e ∈ G.edgeSet, #(L e) = 3) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ ∀ u v, G.Adj u v →
      ∑ e ∈ G.incidenceFinset u, x e ≠ ∑ e ∈ G.incidenceFinset v, x e := by
  simpa using list123_with_offsets G hG L hL 0

end LittleGrasshopper
