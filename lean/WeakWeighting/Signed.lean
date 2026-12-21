/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import WeakWeighting.Disjoint
import WeakWeighting.Positive

/-!
# Arbitrary real labels without offsets

Theorem 3 of Note 0010, upper bound: for `r ≥ 3`, every `r`-uniform hypergraph with no isolated
edge has a weak weighting from any lists of `r` reals (`signed_family`, `weak_signed`).

Take a minimal failing family `R` of tests (`Minimal`). By Lemma 2 its edges are pairwise
disjoint, so every variable (an edge meeting a test) meets exactly `r` tests of `R`
(`Minimal.count_eq`), each in a single vertex (`Minimal.inter_eq_one`). The variables of a test
`e` fall into groups `grp F e v`, one for each vertex `v` of `e`; the test asks that the group
sums are not all equal.

* A test with an empty group (an *open* test) is implied by the requirement that the sum of all
  its variables is nonzero, which has positive coefficients (`Minimal.test_of_open`).
* For a *full* test `T`, two variables in different groups of `T` are not linked by a chain of
  other tests (`Minimal.separate`, Step 2 of the note).
* Choose a full test `T` and a variable `y` of `T` whose class `C` under such chains is as small
  as possible. All other tests meeting `C` are open. Meeting all tests away from `C` first, the
  remaining requirements on `C` have positive coefficients, and Step 1 meets them
  (`Minimal.not_full`, Step 3 of the note). If there is no full test, Step 1 applies at once
  (`Minimal.not_open`).
-/

noncomputable section

open Finset Relation

namespace LittleGrasshopper.WeakWeighting

open Hypergraph123

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E]

section Groups

variable (F : E → Finset V)

/-- The test on edge `e`, without offsets. -/
abbrev Test (e : E) (x : E → ℝ) : Prop := Good F (fun _ ↦ 0) x e

/-- The group of test `e` at vertex `v`: the other edges through `v`. -/
def grp (e : E) (v : V) : Finset E := {f ∈ vars F e | v ∈ F f}

theorem mem_grp {e f : E} {v : V} : f ∈ grp F e v ↔ f ∈ vars F e ∧ v ∈ F f := mem_filter

/-- The vertex sum at `v ∈ e` is the label of `e` plus the sum of the group of `v`. -/
theorem incidentSum_eq (x : E → ℝ) {e : E} {v : V} (hv : v ∈ F e) :
    incidentSum F x v = x e + ∑ f ∈ grp F e v, x f := by
  have : univ.filter (fun f ↦ v ∈ F f) = insert e (grp F e v) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_grp, mem_vars, Inc]
    constructor
    · intro hf
      by_cases hfe : f = e
      · exact Or.inl hfe
      · exact Or.inr ⟨⟨Ne.symm hfe, v, mem_inter.mpr ⟨hv, hf⟩⟩, hf⟩
    · rintro (rfl | ⟨-, hf⟩)
      · exact hv
      · exact hf
  rw [incidentSum, ← sum_filter, this, sum_insert (by simp [mem_grp, Inc])]

theorem test_of_grp_ne (x : E → ℝ) {e : E} {v v' : V} (hv : v ∈ F e) (hv' : v' ∈ F e)
    (h : ∑ f ∈ grp F e v, x f ≠ ∑ f ∈ grp F e v', x f) : Test F e x :=
  ⟨v, hv, v', hv', by rw [incidentSum_eq F x hv, incidentSum_eq F x hv']; simpa using h⟩

theorem vars_eq_biUnion (e : E) : vars F e = (F e).biUnion (grp F e) := by
  ext f
  simp only [mem_biUnion, mem_grp]
  constructor
  · intro hf
    obtain ⟨v, hv⟩ := ((mem_vars F).mp hf).2
    exact ⟨v, (mem_inter.mp hv).1, hf, (mem_inter.mp hv).2⟩
  · rintro ⟨v, -, hf, -⟩
    exact hf

/-- A test is *full* if none of its groups is empty. -/
def Full (e : E) : Prop := ∀ v ∈ F e, (grp F e v).Nonempty

/-- Two variables share a test of `R` other than `T`. -/
def Link (R : Finset E) (T : E) (z z' : E) : Prop :=
  ∃ e ∈ R, e ≠ T ∧ z ∈ vars F e ∧ z' ∈ vars F e

/-- Two variables are joined by a chain of tests of `R` other than `T`. -/
abbrev Reach (R : Finset E) (T : E) : E → E → Prop := ReflTransGen (Link F R T)

theorem reach_symm {R : Finset E} {T a b : E} (h : Reach F R T a b) : Reach F R T b a := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih =>
    obtain ⟨e, he, heT, h1, h2⟩ := hl
    exact ReflTransGen.head ⟨e, he, heT, h2, h1⟩ ih

/-- The requirements with positive coefficients of the tests in `S`. -/
def sumReqs (S : Finset E) : Finset (Finset E × ℝ) := S.image fun e ↦ (vars F e, 0)

theorem occ_sumReqs (S : Finset E) (j : E) :
    #{q ∈ sumReqs F S | j ∈ q.1} ≤ #{e ∈ S | j ∈ vars F e} := by
  rw [sumReqs, filter_image]
  exact card_image_le

theorem single_sumReqs (S : Finset E) (X : Finset (Finset E × ℝ)) (hX : X ⊆ sumReqs F S)
    (j : E) : #{q ∈ X | q.1 = {j}} ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb ↦ ?_
  obtain ⟨ha, ha1⟩ := mem_filter.mp ha
  obtain ⟨hb, hb1⟩ := mem_filter.mp hb
  obtain ⟨e, -, rfl⟩ := mem_image.mp (hX ha)
  obtain ⟨e', -, rfl⟩ := mem_image.mp (hX hb)
  simp only at ha1 hb1
  rw [ha1, hb1]

end Groups

/-- A minimal family `R` of tests that cannot all be passed from the lists. -/
structure Minimal (F : E → Finset V) (r : ℕ) (L : E → Finset ℝ) (R : Finset E) : Prop where
  inj : Function.Injective F
  three : 3 ≤ r
  size : ∀ e, #(F e) = r
  long : ∀ e, r ≤ #(L e)
  fail : ¬ Feas (Test F) L R
  min : ∀ T ⊂ R, Feas (Test F) L T

namespace Minimal

variable {F : E → Finset V} {r : ℕ} {L : E → Finset ℝ} {R : Finset E}

omit [DecidableEq E] in
theorem disj (M : Minimal F r L R) : ∀ e ∈ R, ∀ f ∈ R, e ≠ f → Disjoint (F e) (F f) :=
  pairwise_disjoint_of_minimal M.inj (by have := M.three; omega) M.size _ L
    (fun e ↦ by have := M.long e; have := M.three; omega) M.fail M.min

theorem count_le (M : Minimal F r L R) (f : E) : #{e ∈ R | f ∈ vars F e} ≤ r := by
  refine le_trans ?_ ((card_meet_le F R M.disj f).trans_eq (M.size f))
  refine card_le_card fun e he ↦ ?_
  simp only [mem_filter, mem_vars] at he ⊢
  exact ⟨he.1, he.2.2⟩

/-- Every variable of a test meets exactly `r` tests: otherwise it could be labeled last. -/
theorem count_eq (M : Minimal F r L R) {e f : E} (he : e ∈ R) (hf : f ∈ vars F e) :
    #{e ∈ R | f ∈ vars F e} = r := by
  refine le_antisymm (M.count_le f) ?_
  by_contra h
  push Not at h
  exact M.fail (label_last (good_dependsOn F _) (good_oneBad_of_inc F M.inj M.size _) f
    (h.trans_le (M.long f)) (M.min _ (filter_ssubset.mpr ⟨e, he, by simpa using hf⟩)))

/-- Every variable of a test meets it in a single vertex. -/
theorem inter_eq_one (M : Minimal F r L R) {e f : E} (he : e ∈ R) (hf : f ∈ vars F e) :
    #(F e ∩ F f) = 1 := by
  have hc := M.count_eq he hf
  have hsum := sum_card_inter_le F R M.disj f
  rw [M.size] at hsum
  by_contra hne
  have h2 : 1 < #(F e ∩ F f) := by
    have := card_pos.mpr ((mem_vars F).mp hf).2
    omega
  have : r < ∑ e' ∈ R, #(F e' ∩ F f) := by
    calc r = ∑ _e' ∈ {e' ∈ R | f ∈ vars F e'}, 1 := by rw [sum_const, smul_eq_mul, mul_one, hc]
      _ < ∑ e' ∈ {e' ∈ R | f ∈ vars F e'}, #(F e' ∩ F f) :=
          sum_lt_sum (fun e' he' ↦ card_pos.mpr ((mem_vars F).mp (mem_filter.mp he').2).2)
            ⟨e, mem_filter.mpr ⟨he, hf⟩, h2⟩
      _ ≤ ∑ e' ∈ R, #(F e' ∩ F f) := sum_le_sum_of_subset (filter_subset _ _)
  omega

theorem eq_of_mem_grp (M : Minimal F r L R) {e f : E} {u w : V} (he : e ∈ R) (hu : u ∈ F e)
    (hw : w ∈ F e) (hfu : f ∈ grp F e u) (hfw : f ∈ grp F e w) : u = w := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (M.inter_eq_one he ((mem_grp F).mp hfu).1)
  have hu' : u ∈ F e ∩ F f := mem_inter.mpr ⟨hu, ((mem_grp F).mp hfu).2⟩
  have hw' : w ∈ F e ∩ F f := mem_inter.mpr ⟨hw, ((mem_grp F).mp hfw).2⟩
  rw [ha, mem_singleton] at hu' hw'
  rw [hu', hw']

/-- An open test is passed if the sum of its variables is nonzero. -/
theorem test_of_open (M : Minimal F r L R) {e : E} (he : e ∈ R) {w : V} (hw : w ∈ F e)
    (hopen : grp F e w = ∅) (x : E → ℝ) (h : ∑ f ∈ vars F e, x f ≠ 0) : Test F e x := by
  by_contra hn
  apply h
  simp only [Test, Good, not_exists, not_and, not_not] at hn
  have hz : ∀ v ∈ F e, ∑ f ∈ grp F e v, x f = 0 := by
    intro v hv
    have := hn v hv w hw
    rw [incidentSum_eq F x hv, incidentSum_eq F x hw, hopen, sum_empty] at this
    simpa using this
  rw [vars_eq_biUnion, sum_biUnion]
  · exact sum_eq_zero hz
  · intro v hv v' hv' hne
    exact disjoint_left.mpr fun f hf hf' ↦ hne (M.eq_of_mem_grp he hv hv' hf hf')

theorem exists_empty_grp {e : E} (he : ¬ Full F e) :
    ∃ v ∈ F e, grp F e v = ∅ := by
  simp only [Full, not_forall, not_nonempty_iff_eq_empty] at he
  obtain ⟨v, hv, h⟩ := he
  exact ⟨v, hv, h⟩

/-- **Step 2.** Two variables in different groups of a test `T` are not joined by a chain of
other tests. Otherwise, replace `T` by the stronger requirement that the group of `y` and a
third group have different sums; a minimal failing subfamily must contain it, and every variable
it uses occurs in `r` of its requirements, so the chain from `y` reaches `x`, which occurs in
only `r - 1`. -/
theorem separate (M : Minimal F r L R) {T : E} (hT : T ∈ R) {u w : V} (hu : u ∈ F T)
    (hw : w ∈ F T) (huw : u ≠ w) {x y : E} (hx : x ∈ grp F T u) (hy : y ∈ grp F T w) :
    ¬ Reach F R T y x := by
  classical
  intro hreach
  obtain ⟨t, ht⟩ : (((F T).erase u).erase w).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm huw, hw⟩),
      card_erase_of_mem hu, M.size]
    have := M.three
    omega
  obtain ⟨htw, htu, htT⟩ : t ≠ w ∧ t ≠ u ∧ t ∈ F T := by simpa using ht
  let Q' : E → (E → ℝ) → Prop := fun e z ↦
    if e = T then ∑ f ∈ grp F T w, z f ≠ ∑ f ∈ grp F T t, z f else Test F e z
  let sup' : E → Finset E := fun e ↦ if e = T then grp F T w ∪ grp F T t else vars F e
  have sub : ∀ e, sup' e ⊆ vars F e := by
    intro e
    by_cases he : e = T
    · simp only [sup', he, ↓reduceIte]
      subst he
      exact union_subset (fun f hf ↦ ((mem_grp F).mp hf).1) fun f hf ↦ ((mem_grp F).mp hf).1
    · simp [sup', he]
  have dep : ∀ e, DependsOn (Q' e) (sup' e) := by
    intro e z z' hzz' hq
    by_cases he : e = T
    · simp only [Q', sup', he, ↓reduceIte] at hq hzz' ⊢
      rwa [← sum_congr rfl fun f hf ↦ hzz' f (mem_union_left _ hf),
        ← sum_congr rfl fun f hf ↦ hzz' f (mem_union_right _ hf)]
    · simp only [Q', sup', he, ↓reduceIte] at hq hzz' ⊢
      exact good_dependsOn F _ e z z' hzz' hq
  have one : ∀ e, ∀ j ∈ sup' e, OneBad (Q' e) j := by
    intro e j hj
    by_cases he : e = T
    · simp only [sup', he, ↓reduceIte] at hj
      intro z a a' ha ha'
      simp only [Q', he, ↓reduceIte, not_not] at ha ha'
      rcases mem_union.mp hj with hjw | hjt
      · have hjt : j ∉ grp F T t := fun hjt ↦ htw (M.eq_of_mem_grp hT htT hw hjt hjw)
        rw [sum_update_of_mem hjw, sum_update_of_notMem hjt] at ha ha'
        linarith
      · have hjw : j ∉ grp F T w := fun hjw ↦ htw (M.eq_of_mem_grp hT htT hw hjt hjw)
        rw [sum_update_of_mem hjt, sum_update_of_notMem hjw] at ha ha'
        linarith
    · simp only [sup', he, ↓reduceIte] at hj
      simp only [Q', he, ↓reduceIte]
      exact good_oneBad_of_inc F M.inj M.size _ e j hj
  have fail' : ¬ Feas Q' L R := by
    rintro ⟨z, hz, hq⟩
    apply M.fail
    refine ⟨z, hz, fun e he ↦ ?_⟩
    have := hq e he
    by_cases heT : e = T
    · simp only [Q', heT, ↓reduceIte] at this
      subst heT
      exact test_of_grp_ne F z hw htT this
    · simpa [Q', heT] using this
  obtain ⟨R'', hR'', fail'', min''⟩ := exists_minimal fail'
  have hT'' : T ∈ R'' := by
    by_contra hT''
    obtain ⟨z, hz, hq⟩ := M.min _ (erase_ssubset hT)
    apply fail''
    refine ⟨z, hz, fun e he ↦ ?_⟩
    have heT : e ≠ T := fun h ↦ hT'' (h ▸ he)
    simpa [Q', heT] using hq e (mem_erase.mpr ⟨heT, hR'' he⟩)
  let U : E → Prop := fun z ↦ ∃ e ∈ R'', z ∈ sup' e
  have many : ∀ z, U z → r ≤ #{e ∈ R'' | z ∈ sup' e} := by
    rintro z ⟨e₀, he₀, hz⟩
    by_contra h
    push Not at h
    exact fail'' (label_last dep one z (h.trans_le (M.long z))
      (min'' _ (filter_ssubset.mpr ⟨e₀, he₀, by simpa using hz⟩)))
  have all : ∀ z, U z → ∀ e ∈ R, z ∈ sup' e → e ∈ R'' := by
    intro z hz e he hze
    have hsub : {e ∈ R'' | z ∈ sup' e} ⊆ {e ∈ R | z ∈ sup' e} := filter_subset_filter _ hR''
    have hle : #{e ∈ R | z ∈ sup' e} ≤ r := by
      refine le_trans (card_le_card fun e he ↦ ?_) (M.count_le z)
      simp only [mem_filter] at he ⊢
      exact ⟨he.1, sub e he.2⟩
    have heq := eq_of_subset_of_card_le hsub (hle.trans (many z hz))
    have : e ∈ {e ∈ R'' | z ∈ sup' e} := heq ▸ mem_filter.mpr ⟨he, hze⟩
    exact (mem_filter.mp this).1
  have closed : ∀ z z', U z → Link F R T z z' → U z' := by
    rintro z z' hz ⟨e, he, heT, hze, hze'⟩
    have hsup : sup' e = vars F e := by simp [sup', heT]
    exact ⟨e, all z hz e he (hsup ▸ hze), hsup ▸ hze'⟩
  have reachU : ∀ z, Reach F R T y z → U z := by
    intro z hz
    induction hz with
    | refl => exact ⟨T, hT'', by simp [sup', hy]⟩
    | tail _ hl ih => exact closed _ _ ih hl
  have hUx : U x := reachU x hreach
  have hxT : x ∈ vars F T := ((mem_grp F).mp hx).1
  have hxs : x ∉ sup' T := by
    simp only [sup', ↓reduceIte, mem_union, not_or]
    exact ⟨fun h ↦ huw (M.eq_of_mem_grp hT hu hw hx h),
      fun h ↦ htu (M.eq_of_mem_grp hT hu htT hx h).symm⟩
  have hfew : #{e ∈ R'' | x ∈ sup' e} ≤ r - 1 := by
    have : {e ∈ R'' | x ∈ sup' e} ⊆ ({e ∈ R | x ∈ vars F e}).erase T := by
      intro e he
      obtain ⟨he, hxe⟩ := mem_filter.mp he
      have heT : e ≠ T := fun h ↦ hxs (h ▸ hxe)
      exact mem_erase.mpr ⟨heT, mem_filter.mpr ⟨hR'' he, sub e hxe⟩⟩
    have := card_le_card this
    rwa [card_erase_of_mem (mem_filter.mpr ⟨hT, hxT⟩), M.count_eq hT hxT] at this
  have := many x hUx
  have := M.three
  omega

/-- If no test is full, Step 1 meets all the tests at once. -/
theorem not_open (M : Minimal F r L R) (hvars : ∀ e, (vars F e).Nonempty)
    (hopen : ∀ e ∈ R, ¬ Full F e) : False := by
  classical
  obtain ⟨x, hx, hreq⟩ := stepOne M.three (sumReqs F R)
    (fun q hq ↦ by obtain ⟨e, -, rfl⟩ := mem_image.mp hq; exact hvars e)
    (fun j ↦ (occ_sumReqs F R j).trans (M.count_le j)) (∅, 0)
    (fun j ↦ single_sumReqs F R _ (erase_subset _ _) j) L M.long
  apply M.fail
  refine ⟨x, hx, fun e he ↦ ?_⟩
  obtain ⟨v, hv, hv0⟩ := exists_empty_grp (hopen e he)
  exact M.test_of_open he hv hv0 x (hreq _ (mem_image_of_mem _ he))

/-- **Step 3.** There is no full test. -/
theorem not_full (M : Minimal F r L R) (hvars : ∀ e, (vars F e).Nonempty) {T₀ : E}
    (hT₀ : T₀ ∈ R) (hfull₀ : Full F T₀) : False := by
  classical
  let Cls : E → E → Finset E := fun T y ↦ univ.filter (Reach F R T y)
  let P := (R ×ˢ univ).filter fun p : E × E ↦ Full F p.1 ∧ p.2 ∈ vars F p.1
  obtain ⟨y₀, hy₀⟩ := hvars T₀
  obtain ⟨⟨T, y⟩, hP, least⟩ := exists_min_image P (fun p ↦ #(Cls p.1 p.2))
    ⟨(T₀, y₀), mem_filter.mpr ⟨mem_product.mpr ⟨hT₀, mem_univ _⟩, hfull₀, hy₀⟩⟩
  simp only [P, mem_filter, mem_product, mem_univ, and_true] at hP
  obtain ⟨hT, -, hy⟩ := hP
  have memC : ∀ z, z ∈ Cls T y ↔ Reach F R T y z := fun z ↦ by simp [Cls]
  -- The vertex `u` where `y` meets `T`, and another vertex `w` of `T`.
  obtain ⟨u, hu⟩ := ((mem_vars F).mp hy).2
  obtain ⟨huT, huy⟩ := mem_inter.mp hu
  have hyu : y ∈ grp F T u := (mem_grp F).mpr ⟨hy, huy⟩
  obtain ⟨w, hw⟩ : ((F T).erase u).Nonempty := by
    rw [← card_pos, card_erase_of_mem huT, M.size]
    have := M.three
    omega
  obtain ⟨hwu, hwT⟩ := mem_erase.mp hw
  -- The group of `w` misses the class of `y` (Step 2).
  have k1 : ∀ z ∈ grp F T w, z ∉ Cls T y := fun z hz hzC ↦
    M.separate hT hwT huT hwu hz hyu ((memC z).mp hzC)
  -- Every other test meeting the class of `y` lies inside it and is open.
  have k2 : ∀ e ∈ R, e ≠ T → ∀ z ∈ vars F e, z ∈ Cls T y →
      vars F e ⊆ Cls T y ∧ ¬ Full F e := by
    intro e he heT z hz hzC
    have sub : vars F e ⊆ Cls T y := fun z' hz' ↦
      (memC z').mpr (((memC z).mp hzC).tail ⟨e, he, heT, hz, hz'⟩)
    refine ⟨sub, fun hfe ↦ ?_⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ : ∃ u₁ ∈ F e, ∃ u₂ ∈ F e, u₁ ≠ u₂ := by
      refine one_lt_card.mp ?_
      rw [M.size]
      have := M.three
      omega
    obtain ⟨y₁, hy₁⟩ := hfe u₁ hu₁
    obtain ⟨y₂, hy₂⟩ := hfe u₂ hu₂
    have s12 : ¬ Reach F R e y₁ y₂ := M.separate he hu₂ hu₁ (Ne.symm h12) hy₂ hy₁
    have s21 : ¬ Reach F R e y₂ y₁ := M.separate he hu₁ hu₂ h12 hy₁ hy₂
    obtain ⟨a, b, ha, hb, hab, hay⟩ : ∃ a b, a ∈ vars F e ∧ b ∈ vars F e ∧
        ¬ Reach F R e a b ∧ ¬ Reach F R e a y := by
      by_cases h1 : Reach F R e y₁ y
      · exact ⟨y₂, y₁, ((mem_grp F).mp hy₂).1, ((mem_grp F).mp hy₁).1, s21,
          fun h2 ↦ s12 (h1.trans (reach_symm F h2))⟩
      · exact ⟨y₁, y₂, ((mem_grp F).mp hy₁).1, ((mem_grp F).mp hy₂).1, s12, h1⟩
    -- A chain around `e` from `a` avoids `T`, so it is a chain around `T`.
    have tr : ∀ c, Reach F R e a c → Reach F R T a c := by
      intro c hc
      induction hc with
      | refl => exact .refl
      | tail hac hl ih =>
        obtain ⟨f, hf, hfe', hc1, hc2⟩ := hl
        by_cases hfT : f = T
        · subst hfT
          exact absurd (hac.tail ⟨f, hf, Ne.symm heT, hc1, hy⟩) hay
        · exact ih.tail ⟨f, hf, hfT, hc1, hc2⟩
    have hya : Reach F R T y a := ((memC z).mp hzC).tail ⟨e, he, heT, hz, ha⟩
    have hsub : Cls e a ⊆ Cls T y := fun c hc ↦
      (memC c).mpr (hya.trans (tr c (by simpa [Cls] using hc)))
    have hbe : b ∉ Cls e a := by simpa [Cls] using hab
    have hlt : #(Cls e a) < #(Cls T y) := card_lt_card ⟨hsub, fun h ↦ hbe (h (sub hb))⟩
    exact hlt.not_ge (least (e, a) (mem_filter.mpr ⟨mem_product.mpr ⟨he, mem_univ _⟩, hfe, ha⟩))
  -- Meet the tests away from the class of `y` first.
  let C := Cls T y
  let Rest := R.filter fun e ↦ e ≠ T ∧ ∀ z ∈ vars F e, z ∉ C
  obtain ⟨x₀, hx₀, hgood₀⟩ := M.min Rest (filter_ssubset.mpr ⟨T, hT, by simp⟩)
  let TC := R.filter fun e ↦ e ≠ T ∧ ∃ z ∈ vars F e, z ∈ C
  let κ : ℝ := ∑ f ∈ grp F T w, x₀ f - ∑ f ∈ grp F T u with f ∉ C, x₀ f
  let q₀ : Finset E × ℝ := ({f ∈ grp F T u | f ∈ C}, κ)
  have hyC : y ∈ C := (memC y).mpr .refl
  have hq₀ : (q₀.1).Nonempty := ⟨y, mem_filter.mpr ⟨hyu, hyC⟩⟩
  obtain ⟨x₁, hx₁, hreq⟩ := stepOne M.three (insert q₀ (sumReqs F TC))
    (by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hq₀
      · obtain ⟨e, -, rfl⟩ := mem_image.mp hq
        exact hvars e)
    (by
      intro j
      rw [filter_insert]
      have himg := occ_sumReqs F TC j
      have hTC : {e ∈ TC | j ∈ vars F e} ⊆ {e ∈ R | j ∈ vars F e} :=
        filter_subset_filter _ (filter_subset _ _)
      split_ifs with hj
      · have hjT : j ∈ vars F T := ((mem_grp F).mp (mem_filter.mp hj).1).1
        have hsub : {e ∈ TC | j ∈ vars F e} ⊆ ({e ∈ R | j ∈ vars F e}).erase T := by
          intro e he
          simp only [TC, mem_filter, mem_erase] at he ⊢
          exact ⟨he.1.2.1, he.1.1, he.2⟩
        have hc := card_le_card hsub
        rw [card_erase_of_mem (mem_filter.mpr ⟨hT, hjT⟩), M.count_eq hT hjT] at hc
        have := card_insert_le q₀ {q ∈ sumReqs F TC | j ∈ q.1}
        have := M.three
        omega
      · exact himg.trans ((card_le_card hTC).trans (M.count_le j)))
    q₀
    (fun j ↦ single_sumReqs F TC _ (by
      intro q hq
      obtain ⟨hne, hq⟩ := mem_erase.mp hq
      exact (mem_insert.mp hq).resolve_left hne) j)
    L M.long
  -- Then the class of `y`.
  apply M.fail
  let x : E → ℝ := fun j ↦ if j ∈ C then x₁ j else x₀ j
  refine ⟨x, fun j ↦ by by_cases hj : j ∈ C <;> simp [x, hj, hx₀ j, hx₁ j], fun e he ↦ ?_⟩
  by_cases heT : e = T
  · subst heT
    refine test_of_grp_ne F x huT hwT ?_
    have hw' : ∑ f ∈ grp F e w, x f = ∑ f ∈ grp F e w, x₀ f :=
      sum_congr rfl fun f hf ↦ by simp [x, C, k1 f hf]
    have hu' : ∑ f ∈ grp F e u, x f =
        ∑ f ∈ grp F e u with f ∈ C, x₁ f + ∑ f ∈ grp F e u with f ∉ C, x₀ f := by
      rw [← sum_filter_add_sum_filter_not (grp F e u) (· ∈ C)]
      congr 1
      · exact sum_congr rfl fun f hf ↦ by simp [x, (mem_filter.mp hf).2]
      · exact sum_congr rfl fun f hf ↦ by simp [x, (mem_filter.mp hf).2]
    have := hreq q₀ (mem_insert_self _ _)
    rw [hu', hw']
    intro heq
    apply this
    simp only [q₀, κ]
    linarith
  · by_cases hTC : ∃ z ∈ vars F e, z ∈ C
    · obtain ⟨z, hz, hzC⟩ := hTC
      obtain ⟨sub, hnf⟩ := k2 e he heT z hz hzC
      obtain ⟨v, hv, hv0⟩ := exists_empty_grp hnf
      refine M.test_of_open he hv hv0 x ?_
      have : ∑ f ∈ vars F e, x f = ∑ f ∈ vars F e, x₁ f :=
        sum_congr rfl fun f hf ↦ by simp [x, C, sub hf]
      rw [this]
      exact hreq _ (mem_insert_of_mem (mem_image.mpr
        ⟨e, mem_filter.mpr ⟨he, heT, z, hz, hzC⟩, rfl⟩))
    · push Not at hTC
      refine good_congr F _ (fun f hf ↦ ?_) (hgood₀ e (mem_filter.mpr ⟨he, heT, hTC⟩))
      have : f ∉ C := hTC f ((mem_vars F).mpr hf)
      simp [x, this]

end Minimal

omit [DecidableEq E] in
/-- **Theorem 3**, upper bound, for an indexed family. -/
theorem signed_family {F : E → Finset V} {r : ℕ} (inj : Function.Injective F) (hr : 3 ≤ r)
    (size : ∀ e, #(F e) = r) (notIso : ∀ e, ∃ f, Inc F e f) (L : E → Finset ℝ)
    (hL : ∀ e, r ≤ #(L e)) : Feas (Test F) L univ := by
  classical
  by_contra fail
  obtain ⟨R, -, fail, hmin⟩ := exists_minimal fail
  have M : Minimal F r L R := ⟨inj, hr, size, hL, fail, hmin⟩
  have hvars : ∀ e, (vars F e).Nonempty := fun e ↦
    let ⟨f, hf⟩ := notIso e
    ⟨f, (mem_vars F).mpr hf⟩
  by_cases h : ∃ T ∈ R, Full F T
  · obtain ⟨T, hT, hfull⟩ := h
    exact M.not_full hvars hT hfull
  · push Not at h
    exact M.not_open hvars h

end LittleGrasshopper.WeakWeighting
