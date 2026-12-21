/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Hypergraph123

/-!
# Weak weightings: basic tools

Tools shared by the proofs of Note 0010.

* `Feas`: a family of requirements on real variables can be met from lists. A failing family
  contains a minimal failing one (`exists_minimal`), and a variable that occurs in fewer
  requirements than its list has values can be chosen last (`label_last`).
* `Good`: an edge of an indexed family of finite sets is not monochromatic in the vertex sums
  shifted by offsets. It depends only on the labels of the other edges that meet it
  (`good_congr`), and each of those labels can spoil it for at most one value (`good_oneBad`).
* `verts`: an edge of a `Hypergraph` as a finite set, which turns a hypergraph into an indexed
  family; `ofFamily` goes the other way.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.WeakWeighting

open Hypergraph123

section Feasible

variable {ι J : Type}

/-- The requirements indexed by `R` can all be met by a choice from the lists. -/
def Feas (Q : ι → (J → ℝ) → Prop) (L : J → Finset ℝ) (R : Finset ι) : Prop :=
  ∃ x : J → ℝ, (∀ j, x j ∈ L j) ∧ ∀ i ∈ R, Q i x

theorem Feas.mono {Q : ι → (J → ℝ) → Prop} {L : J → Finset ℝ} {R S : Finset ι}
    (h : Feas Q L R) (hs : S ⊆ R) : Feas Q L S := by
  obtain ⟨x, hx, hq⟩ := h
  exact ⟨x, hx, fun i hi ↦ hq i (hs hi)⟩

/-- A failing family contains a minimal failing family. -/
theorem exists_minimal {Q : ι → (J → ℝ) → Prop} {L : J → Finset ℝ} {R : Finset ι}
    (h : ¬ Feas Q L R) : ∃ S ⊆ R, ¬ Feas Q L S ∧ ∀ T ⊂ S, Feas Q L T := by
  classical
  obtain ⟨S, hS, least⟩ := exists_min_image (R.powerset.filter (¬ Feas Q L ·)) card
    ⟨R, mem_filter.mpr ⟨mem_powerset_self _, h⟩⟩
  obtain ⟨hSR, fail⟩ := mem_filter.mp hS
  refine ⟨S, mem_powerset.mp hSR, fail, fun T hT ↦ ?_⟩
  by_contra hn
  exact (card_lt_card hT).not_ge (least T (mem_filter.mpr
    ⟨mem_powerset.mpr (hT.1.trans (mem_powerset.mp hSR)), hn⟩))

/-- A requirement depends only on the variables in `S`. -/
def DependsOn (Q : (J → ℝ) → Prop) (S : Finset J) : Prop :=
  ∀ x y, (∀ j ∈ S, x j = y j) → Q x → Q y

variable [DecidableEq J]

/-- Changing variable `j` alone can spoil the requirement for at most one value. -/
def OneBad (Q : (J → ℝ) → Prop) (j : J) : Prop :=
  ∀ x t t', ¬ Q (Function.update x j t) → ¬ Q (Function.update x j t') → t = t'

/-- If the requirements without variable `j` can be met, and `j` occurs in fewer requirements
than its list has values, then all the requirements can be met. -/
theorem label_last {Q : ι → (J → ℝ) → Prop} {L : J → Finset ℝ} {sup : ι → Finset J}
    (dep : ∀ i, DependsOn (Q i) (sup i)) (one : ∀ i, ∀ j ∈ sup i, OneBad (Q i) j)
    {R : Finset ι} (j : J) (hc : #{i ∈ R | j ∈ sup i} < #(L j))
    (h : Feas Q L {i ∈ R | j ∉ sup i}) : Feas Q L R := by
  classical
  obtain ⟨x, hx, hQ⟩ := h
  let bad := {i ∈ R | j ∈ sup i}.biUnion fun i ↦ {t ∈ L j | ¬ Q i (Function.update x j t)}
  have hb : #bad < #(L j) := by
    refine lt_of_le_of_lt (card_biUnion_le.trans ?_) hc
    calc ∑ i ∈ {i ∈ R | j ∈ sup i}, #{t ∈ L j | ¬ Q i (Function.update x j t)}
        ≤ ∑ _i ∈ {i ∈ R | j ∈ sup i}, 1 := by
          refine sum_le_sum fun i hi ↦ card_le_one.mpr fun a ha c hc ↦ ?_
          exact one i j (mem_filter.mp hi).2 x a c (mem_filter.mp ha).2 (mem_filter.mp hc).2
      _ = #{i ∈ R | j ∈ sup i} := by simp
  obtain ⟨t, ht, htb⟩ := exists_mem_notMem_of_card_lt_card hb
  refine ⟨Function.update x j t, fun k ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hk : k = j
    · subst hk
      simpa using ht
    · simpa [hk] using hx k
  · by_cases hj : j ∈ sup i
    · by_contra hn
      exact htb (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, hj⟩, mem_filter.mpr ⟨ht, hn⟩⟩)
    · refine dep i x _ (fun k hk ↦ ?_) (hQ i (mem_filter.mpr ⟨hi, hj⟩))
      rw [Function.update_of_ne (by rintro rfl; exact hj hk)]

end Feasible

section Incidence

variable {V E : Type} [DecidableEq V] (F : E → Finset V)

/-- Edge `f` is a variable of the test on edge `e`: a different edge that meets it. -/
def Inc (e f : E) : Prop := e ≠ f ∧ (F e ∩ F f).Nonempty

instance [DecidableEq E] (e : E) : DecidablePred (Inc F e) :=
  fun f ↦ inferInstanceAs (Decidable (e ≠ f ∧ (F e ∩ F f).Nonempty))

/-- The labels that the test on edge `e` depends on. -/
def vars [Fintype E] [DecidableEq E] (e : E) : Finset E := {f | Inc F e f}

@[simp] theorem mem_vars [Fintype E] [DecidableEq E] {e f : E} : f ∈ vars F e ↔ Inc F e f := by
  simp [vars]

/-- The vertex sums, shifted by the offsets `b`, are not constant on edge `e`. -/
def Good [Fintype E] (b : V → ℝ) (x : E → ℝ) (e : E) : Prop :=
  ∃ u ∈ F e, ∃ v ∈ F e, b u + incidentSum F x u ≠ b v + incidentSum F x v

theorem incidentSum_sub [Fintype E] (x y : E → ℝ) (v : V) :
    incidentSum F y v - incidentSum F x v = ∑ f, if v ∈ F f then y f - x f else 0 := by
  rw [incidentSum, incidentSum, ← sum_sub_distrib]
  refine sum_congr rfl fun f _ ↦ ?_
  split <;> simp

/-- Changing the labels of edges that miss `e` shifts every sum on `e` by the same amount. -/
theorem incidentSum_sub_of_agree [Fintype E] {e : E} {x y : E → ℝ}
    (h : ∀ f, Inc F e f → x f = y f)
    {u : V} (hu : u ∈ F e) : incidentSum F y u - incidentSum F x u = y e - x e := by
  rw [incidentSum_sub, sum_eq_single e]
  · simp [hu]
  · intro f _ hf
    split
    · rename_i huf
      rw [h f ⟨Ne.symm hf, u, mem_inter.mpr ⟨hu, huf⟩⟩, sub_self]
    · rfl
  · simp

theorem good_congr [Fintype E] (b : V → ℝ) {e : E} {x y : E → ℝ}
    (h : ∀ f, Inc F e f → x f = y f) :
    Good F b x e → Good F b y e := by
  rintro ⟨u, hu, v, hv, huv⟩
  refine ⟨u, hu, v, hv, fun heq ↦ huv ?_⟩
  have h1 := incidentSum_sub_of_agree F h hu
  have h2 := incidentSum_sub_of_agree F h hv
  linarith

theorem good_dependsOn [Fintype E] [DecidableEq E] (b : V → ℝ) (e : E) :
    DependsOn (fun x ↦ Good F b x e) (vars F e) :=
  fun _ _ h ↦ good_congr F b fun f hf ↦ h f ((mem_vars F).mpr hf)

theorem incidentSum_update [Fintype E] [DecidableEq E] (x : E → ℝ) (f : E) (t : ℝ) (v : V) :
    incidentSum F (Function.update x f t) v =
      incidentSum F x v + if v ∈ F f then t - x f else 0 := by
  rw [← sub_eq_iff_eq_add', incidentSum_sub, sum_eq_single f]
  · simp
  · intro g _ hg
    simp [hg]
  · simp

/-- A label that meets edge `e` without containing it can spoil the test for one value. -/
theorem good_oneBad [Fintype E] [DecidableEq E] (b : V → ℝ) {e f : E}
    (hmeet : (F e ∩ F f).Nonempty) (hsub : ¬ F e ⊆ F f) :
    OneBad (fun x ↦ Good F b x e) f := by
  intro x t t' ht ht'
  obtain ⟨u, hu⟩ := hmeet
  obtain ⟨w, hw, hwf⟩ := not_subset.mp hsub
  obtain ⟨hue, huf⟩ := mem_inter.mp hu
  simp only [Good, not_exists, not_and, not_not] at ht ht'
  have h1 := ht u hue w hw
  have h2 := ht' u hue w hw
  simp only [incidentSum_update, huf, hwf, ite_true, ite_false] at h1 h2
  linarith

omit [DecidableEq V] in
/-- In a uniform injective family, a different edge never contains `e`. -/
theorem not_subset_of_ne {r : ℕ} (inj : Function.Injective F) (size : ∀ e, #(F e) = r)
    {e f : E} (hne : e ≠ f) : ¬ F e ⊆ F f := fun h ↦
  hne (inj (eq_of_subset_of_card_le h (by rw [size, size])))

theorem good_oneBad_of_inc [Fintype E] [DecidableEq E] {r : ℕ} (inj : Function.Injective F)
    (size : ∀ e, #(F e) = r)
    (b : V → ℝ) (e : E) : ∀ f ∈ vars F e, OneBad (fun x ↦ Good F b x e) f := fun _ hf ↦
  good_oneBad F b ((mem_vars F).mp hf).2 (not_subset_of_ne F inj size ((mem_vars F).mp hf).1)

/-- Pairwise disjoint edges meet a given edge in at most its size of vertices in total. -/
theorem sum_card_inter_le (R : Finset E)
    (hR : ∀ e ∈ R, ∀ f ∈ R, e ≠ f → Disjoint (F e) (F f)) (g : E) :
    ∑ e ∈ R, #(F e ∩ F g) ≤ #(F g) := by
  classical
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr fun _ _ ↦ inter_subset_right)
  · intro e he f hf hne
    exact (hR e he f hf hne).mono inter_subset_left inter_subset_left

theorem card_meet_le (R : Finset E)
    (hR : ∀ e ∈ R, ∀ f ∈ R, e ≠ f → Disjoint (F e) (F f)) (g : E) :
    #{e ∈ R | (F e ∩ F g).Nonempty} ≤ #(F g) := by
  classical
  refine le_trans ?_ (sum_card_inter_le F R hR g)
  rw [card_eq_sum_ones, sum_filter]
  exact sum_le_sum fun e _ ↦ by split <;> simp_all [Nat.one_le_iff_ne_zero]

end Incidence

section Hyper

variable {α : Type} [Finite α] (H : Hypergraph α)

/-- An edge of a hypergraph as a finite set. -/
def verts (e : H.edgeSet) : Finset α := e.val.toFinite.toFinset

@[simp] theorem mem_verts {e : H.edgeSet} {v : α} : v ∈ verts H e ↔ v ∈ e.val :=
  Set.Finite.mem_toFinset _

theorem card_verts (e : H.edgeSet) : #(verts H e) = e.val.ncard :=
  (Set.ncard_eq_toFinset_card _).symm

theorem verts_injective : Function.Injective (verts H) :=
  fun _ _ h ↦ Subtype.ext (Set.Finite.toFinset_inj.mp h)

theorem incidentSum_verts [Fintype α] [DecidableEq α] [Fintype H.edgeSet] (x : H.edgeSet → ℝ)
    (v : α) : incidentSum (verts H) x v = color H x v := by
  rw [incidentSum, color]
  convert Fintype.sum_equiv (Equiv.refl _) _ _ fun e ↦ ?_
  simp only [Equiv.refl_apply]
  classical
  exact if_congr (mem_verts H) rfl rfl

theorem good_verts_iff [Fintype α] [DecidableEq α] [Fintype H.edgeSet] (b : α → ℝ)
    (x : H.edgeSet → ℝ)
    (e : H.edgeSet) :
    Good (verts H) b x e ↔ ∃ u ∈ e.val, ∃ v ∈ e.val, b u + color H x u ≠ b v + color H x v := by
  simp only [Good, mem_verts, incidentSum_verts]

theorem exists_inc_verts [DecidableEq α]
    (notIsolated : ∀ e ∈ H.edgeSet, ∃ f, e ≠ f ∧ H.EAdj e f) (e : H.edgeSet) :
    ∃ f, Inc (verts H) e f := by
  obtain ⟨f, hne, hadj⟩ := notIsolated e.val e.prop
  obtain ⟨v, hve, hvf⟩ := hadj.2.2
  exact ⟨⟨f, hadj.2.1⟩, fun h ↦ hne (congrArg Subtype.val h), v, by simp [hve, hvf]⟩

theorem card_verts_eq {r : ℕ} (uniform : ∀ e ∈ H.edgeSet, e.ncard = r) (e : H.edgeSet) :
    #(verts H e) = r := by
  rw [card_verts, uniform e.val e.prop]

end Hyper

section Family

variable {α E : Type} (F : E → Finset α)

/-- The hypergraph on all of `α` whose edges are the sets `F i`. -/
def ofFamily : Hypergraph α where
  vertexSet := Set.univ
  edgeSet := Set.range fun i ↦ (F i : Set α)
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The edge of `ofFamily F` with index `i`. -/
def toEdge (i : E) : (ofFamily F).edgeSet := ⟨F i, i, rfl⟩

theorem toEdge_bijective (inj : Function.Injective F) : Function.Bijective (toEdge F) := by
  refine ⟨fun i j h ↦ inj ?_, fun ⟨e, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  exact Finset.coe_injective (congrArg Subtype.val h)

/-- The vertex sums of `ofFamily F` are those of the family. -/
theorem color_ofFamily [Fintype α] [DecidableEq α] [Fintype E] (inj : Function.Injective F)
    (x : (ofFamily F).edgeSet → ℝ) (v : α) :
    color (ofFamily F) x v = incidentSum F (fun i ↦ x (toEdge F i)) v := by
  classical
  rw [color, incidentSum]
  refine (Fintype.sum_bijective (toEdge F) (toEdge_bijective F inj) _ _ fun i ↦ ?_).symm
  simp [toEdge]

theorem mem_ofFamily_edgeSet {e : Set α} :
    e ∈ (ofFamily F).edgeSet ↔ ∃ i, (F i : Set α) = e :=
  Iff.rfl

theorem uniform_ofFamily {r : ℕ} (size : ∀ i, #(F i) = r) :
    ∀ e ∈ (ofFamily F).edgeSet, e.ncard = r := by
  rintro _ ⟨i, rfl⟩
  rw [Set.ncard_coe_finset, size]

theorem notIsolated_ofFamily [DecidableEq α] (inj : Function.Injective F)
    (h : ∀ i, ∃ j, Inc F i j) : ∀ e ∈ (ofFamily F).edgeSet, ∃ f, e ≠ f ∧ (ofFamily F).EAdj e f := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hne, v, hv⟩ := h i
  obtain ⟨hvi, hvj⟩ := mem_inter.mp hv
  refine ⟨F j, fun h ↦ hne (inj (Finset.coe_injective h)), ⟨i, rfl⟩, ⟨j, rfl⟩, v, ?_, ?_⟩
  · exact mem_coe.mpr hvi
  · exact mem_coe.mpr hvj

/-- The tests of `ofFamily F` are those of the family. -/
theorem good_ofFamily [Fintype α] [DecidableEq α] [Fintype E] (inj : Function.Injective F)
    (b : α → ℝ) (x : (ofFamily F).edgeSet → ℝ) (i : E) :
    (∃ u ∈ (F i : Set α), ∃ v ∈ (F i : Set α),
      b u + color (ofFamily F) x u ≠ b v + color (ofFamily F) x v) ↔
      Good F b (fun i ↦ x (toEdge F i)) i := by
  simp only [Good, mem_coe, color_ofFamily F inj]

/-- A family in which every choice from the lists fails some test gives a hypergraph in which
every choice from the lists fails some test. -/
theorem fails_ofFamily [Fintype α] [DecidableEq α] [Fintype E] (inj : Function.Injective F)
    (b : α → ℝ) (L : E → Finset ℝ) (h : ∀ y : E → ℝ, (∀ i, y i ∈ L i) → ∃ i, ¬ Good F b y i) :
    ¬ ∃ x : (ofFamily F).edgeSet → ℝ,
      (∀ e, x e ∈ L ((Equiv.ofBijective _ (toEdge_bijective F inj)).symm e)) ∧
      ∀ e ∈ (ofFamily F).edgeSet, ∃ u ∈ e, ∃ v ∈ e,
        b u + color (ofFamily F) x u ≠ b v + color (ofFamily F) x v := by
  rintro ⟨x, hx, hgood⟩
  obtain ⟨i, hi⟩ := h (fun i ↦ x (toEdge F i)) fun i ↦ by
    simpa using hx (toEdge F i)
  exact hi ((good_ofFamily F inj b x i).mp (hgood _ ⟨i, rfl⟩))

end Family

end LittleGrasshopper.WeakWeighting
