/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib

/-!
# A conditional local lemma with reserved coordinates

The outcomes are the functions `ι → Bool`, all equally likely, so that probabilities are ratios
of counts. A *system* is a finite family `C` of constraints `g`, each with a bad event `bad g`
that is determined by the coordinates `W g`, a weight `q g`, a size `t g ≥ 1`, and a set
`D g ⊇ W g` of coordinates. A *target* for `g` is `bad g`, possibly after flipping one
coordinate. Every constraint `e` also carries a *certificate*: a set `R e` of reserved
coordinates, split into blocks, with pairwise disjoint *closures* `clos e f ⊆ D e` such that every
*low* constraint `g` touching a reserved coordinate `f` has `D g ⊆ clos e f`.

The main result, `System.main`, says that for every set `S` of constraints, the outcomes that
avoid every `bad g` with `g ∈ S` exist, and that, conditioned on avoiding them, the targets of a
family `T` with pairwise disjoint sets `D g` all hold with probability at most `∏_{g ∈ T} q g`.
The proof is by induction on `|S|` and then on `∑_{g ∈ T} t g`. For `e ∈ T`:

* the constraints that touch `R e` without being low are dropped from `S`, which costs a factor
  of at most `2`;
* if, conditioned on the coordinates outside `R e`, every block keeps at least `k e` fair
  coordinates, the target of `e` has conditional probability at most `p e`;
* otherwise some block has at least `h e + 1 - k e` forced coordinates, each forced by a low
  constraint whose flipped target holds; those witnesses replace `e` in `T`.
-/

open Finset

namespace LittleGrasshopper.TwoWeight.Large

variable {ι : Type*} [DecidableEq ι]

/-- Flip coordinate `j` of `ω`, or nothing. -/
def flipAt : Option ι → (ι → Bool) → ι → Bool
  | none, ω => ω
  | some j, ω => Function.update ω j (!ω j)

theorem flipAt_flipAt (o : Option ι) (ω : ι → Bool) : flipAt o (flipAt o ω) = ω := by
  cases o with
  | none => rfl
  | some j =>
    ext i
    by_cases hi : i = j
    · subst hi; simp [flipAt]
    · simp [flipAt, Function.update_of_ne hi]

/-- Flipping preserves agreement on any set of coordinates. -/
theorem flipAt_agree (o : Option ι) {ω ω' : ι → Bool} {P : Finset ι}
    (h : ∀ i ∈ P, ω i = ω' i) : ∀ i ∈ P, flipAt o ω i = flipAt o ω' i := by
  intro i hi
  cases o with
  | none => exact h i hi
  | some j =>
    by_cases hij : i = j
    · subst hij; simp [flipAt, h i hi]
    · simp [flipAt, Function.update_of_ne hij, h i hi]

variable [Fintype ι]

/-- The outcomes that agree with `ω` outside `P`. -/
def fiber (P : Finset ι) (ω : ι → Bool) : Finset (ι → Bool) :=
  univ.filter fun ω' ↦ ∀ i ∉ P, ω' i = ω i

theorem mem_fiber {P : Finset ι} {ω ω' : ι → Bool} :
    ω' ∈ fiber P ω ↔ ∀ i ∉ P, ω' i = ω i := by
  simp [fiber]

/-- **Fiber bound.** If, on every fiber over the coordinates outside `P` on which `F` holds, the
event `E` has conditional probability at most `c` within `Y`, and `F` is determined by the
coordinates outside `P`, then `E` has conditional probability at most `c` within `Y ∩ F`. -/
theorem card_filter_le_of_fiber {Y : Finset (ι → Bool)} {P : Finset ι}
    (E F : (ι → Bool) → Prop) [DecidablePred E] [DecidablePred F] {c : ℝ}
    (hF : ∀ ω ω', (∀ i ∉ P, ω i = ω' i) → (F ω ↔ F ω'))
    (hfib : ∀ ω ∈ Y, F ω → (#((Y ∩ fiber P ω).filter E) : ℝ) ≤ c * #(Y ∩ fiber P ω)) :
    (#((Y.filter F).filter E) : ℝ) ≤ c * #(Y.filter F) := by
  set proj : (ι → Bool) → ι → Bool := fun ω i ↦ if i ∈ P then false else ω i with hproj_def
  have hproj : ∀ ω ω', proj ω = proj ω' ↔ ∀ i ∉ P, ω i = ω' i := by
    intro ω ω'
    constructor
    · intro h i hi
      have := congrFun h i
      simpa [hproj_def, hi] using this
    · intro h
      ext i
      by_cases hi : i ∈ P
      · simp [hproj_def, hi]
      · simp [hproj_def, hi, h i hi]
  set YF := Y.filter F
  have hmaps : Set.MapsTo proj ↑(YF.filter E) ↑(YF.image proj) := fun ω hω ↦
    mem_coe.mpr (mem_image_of_mem proj (mem_filter.mp (mem_coe.mp hω)).1)
  have hmaps' : Set.MapsTo proj ↑YF ↑(YF.image proj) := fun ω hω ↦
    mem_coe.mpr (mem_image_of_mem proj (mem_coe.mp hω))
  rw [card_eq_sum_card_fiberwise hmaps, card_eq_sum_card_fiberwise hmaps']
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun z hz ↦ ?_
  obtain ⟨ω₀, hω₀, rfl⟩ := mem_image.mp hz
  obtain ⟨hω₀Y, hω₀F⟩ := mem_filter.mp hω₀
  have e2 : YF.filter (fun ω ↦ proj ω = proj ω₀) = Y ∩ fiber P ω₀ := by
    ext ω
    simp only [YF, mem_filter, mem_inter, mem_fiber, hproj]
    constructor
    · rintro ⟨⟨hY, _⟩, h⟩; exact ⟨hY, h⟩
    · rintro ⟨hY, h⟩; exact ⟨⟨hY, (hF ω₀ ω fun i hi ↦ (h i hi).symm).mp hω₀F⟩, h⟩
  have e1 : (YF.filter E).filter (fun ω ↦ proj ω = proj ω₀) = (Y ∩ fiber P ω₀).filter E := by
    rw [filter_comm, e2]
  rw [e1, e2]
  exact hfib ω₀ hω₀Y hω₀F

variable {κ : Type*}

/-- The outcomes that avoid every event `bad g` with `g ∈ S`. -/
def good (bad : κ → Finset (ι → Bool)) (S : Finset κ) : Finset (ι → Bool) :=
  univ.filter fun ω ↦ ∀ g ∈ S, ω ∉ bad g

theorem mem_good {bad : κ → Finset (ι → Bool)} {S : Finset κ} {ω : ι → Bool} :
    ω ∈ good bad S ↔ ∀ g ∈ S, ω ∉ bad g := by
  simp [good]

theorem good_anti (bad : κ → Finset (ι → Bool)) {S T : Finset κ} (h : S ⊆ T) :
    good bad T ⊆ good bad S := fun _ hω ↦
  mem_good.mpr fun g hg ↦ mem_good.mp hω g (h hg)

/-- The outcomes at which every target `g ∈ T` holds, flipped at `o g`. -/
def targets (bad : κ → Finset (ι → Bool)) (T : Finset κ) (o : κ → Option ι) :
    Finset (ι → Bool) :=
  univ.filter fun ω ↦ ∀ g ∈ T, flipAt (o g) ω ∈ bad g

theorem mem_targets {bad : κ → Finset (ι → Bool)} {T : Finset κ} {o : κ → Option ι}
    {ω : ι → Bool} : ω ∈ targets bad T o ↔ ∀ g ∈ T, flipAt (o g) ω ∈ bad g := by
  simp [targets]

theorem targets_empty (bad : κ → Finset (ι → Bool)) (o : κ → Option ι) :
    targets bad ∅ o = univ := by
  ext; simp [targets]

/-- The sets `D g` with `g ∈ T` are pairwise disjoint. -/
def PairwiseDisj (D : κ → Finset ι) (T : Finset κ) : Prop :=
  ∀ g ∈ T, ∀ g' ∈ T, g ≠ g' → Disjoint (D g) (D g')

omit [Fintype ι] [DecidableEq ι] in
/-- The flips of the targets after the witnesses `w x` replace `e`: `w x` is flipped at `x`. -/
noncomputable def newO {F : Finset ι} (w : F → κ) (o : κ → Option ι) (g : κ) : Option ι := by
  classical
  exact if h : ∃ x, w x = g then some (Classical.choose h).val else o g

omit [Fintype ι] [DecidableEq ι] in
theorem newO_apply {F : Finset ι} {w : F → κ} (hw : Function.Injective w) (o : κ → Option ι)
    (x : F) : newO w o (w x) = some x.val := by
  have h : ∃ y, w y = w x := ⟨x, rfl⟩
  unfold newO
  rw [dite_eq_left h, hw (Classical.choose_spec h)]

omit [Fintype ι] [DecidableEq ι] in
theorem newO_of_not {F : Finset ι} {w : F → κ} (o : κ → Option ι) {g : κ}
    (hg : ∀ x, w x ≠ g) : newO w o g = o g := by
  unfold newO
  rw [dite_eq_right (not_exists.mpr hg)]

/-- A system of constraints with certificates; see the module docstring. -/
structure System (ι κ : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The constraints. -/
  C : Finset κ
  /-- The coordinates that determine `bad g`. -/
  W : κ → Finset ι
  /-- A set of coordinates containing `W g`. -/
  D : κ → Finset ι
  /-- The size of a constraint. -/
  t : κ → ℕ
  /-- The weight of a constraint. -/
  q : κ → ℝ
  /-- The bad event of a constraint. -/
  bad : κ → Finset (ι → Bool)
  /-- The reserved coordinates of a constraint. -/
  R : κ → Finset ι
  /-- The blocks of reserved coordinates. -/
  blocks : κ → Finset (Finset ι)
  /-- The size of every block. -/
  h : κ → ℕ
  /-- The number of fair coordinates per block that makes the target unlikely. -/
  k : κ → ℕ
  /-- The closures of the reserved coordinates. -/
  clos : κ → ι → Finset ι
  /-- `low e g`: the constraint `g` is low for `e`. -/
  low : κ → κ → Bool
  /-- The anticoncentration bound. -/
  p : κ → ℝ
  /-- The weight of the low constraints touching one reserved coordinate. -/
  ρ : κ → ℝ
  bad_dep : ∀ g ∈ C, ∀ ω ω' : ι → Bool, (∀ i ∈ W g, ω i = ω' i) → (ω ∈ bad g ↔ ω' ∈ bad g)
  W_sub : ∀ g ∈ C, W g ⊆ D g
  t_pos : ∀ g ∈ C, 1 ≤ t g
  q_nonneg : ∀ g ∈ C, 0 ≤ q g
  q_lt : ∀ g ∈ C, q g < 1
  block_sub : ∀ e ∈ C, ∀ b ∈ blocks e, b ⊆ R e
  card_block : ∀ e ∈ C, ∀ b ∈ blocks e, #b = h e
  k_le : ∀ e ∈ C, k e ≤ h e
  mem_clos : ∀ e ∈ C, ∀ f ∈ R e, f ∈ clos e f
  clos_sub : ∀ e ∈ C, ∀ f ∈ R e, clos e f ⊆ D e
  clos_disj : ∀ e ∈ C, ∀ f ∈ R e, ∀ f' ∈ R e, f ≠ f' → Disjoint (clos e f) (clos e f')
  low_sub : ∀ e ∈ C, ∀ g ∈ C, low e g → ∀ f ∈ R e, f ∈ W g → D g ⊆ clos e f
  low_t : ∀ e ∈ C, ∀ g ∈ C, low e g → (h e + 1 - k e) * t g < t e
  drop : ∀ e ∈ C, ∑ g ∈ C with low e g = false ∧ ¬ Disjoint (W g) (R e), q g ≤ 1 / 2
  wit : ∀ e ∈ C, ∀ f ∈ R e, ∑ g ∈ C with low e g ∧ f ∈ W g, q g ≤ ρ e
  ρ_nonneg : ∀ e ∈ C, 0 ≤ ρ e
  p_nonneg : ∀ e ∈ C, 0 ≤ p e
  anti : ∀ e ∈ C, ∀ (ω : ι → Bool) (A : ι → Finset Bool), (∀ i ∉ R e, A i = {ω i}) →
    (∀ i, (A i).Nonempty) → (∀ b ∈ blocks e, k e ≤ #(b.filter fun f ↦ A f = univ)) →
    (#((Fintype.piFinset A).filter (· ∈ bad e)) : ℝ) ≤ p e * #(Fintype.piFinset A)
  numeric : ∀ e ∈ C, 2 * (p e + #(blocks e) * ((h e).choose (h e + 1 - k e) : ℝ) *
    ρ e ^ (h e + 1 - k e)) ≤ q e

namespace System

variable (X : System ι κ)

theorem R_sub_D {e : κ} (he : e ∈ X.C) : X.R e ⊆ X.D e := fun f hf ↦
  X.clos_sub e he f hf (X.mem_clos e he f hf)

/-- A target is determined by the coordinates `W g`. -/
theorem target_dep {g : κ} (hg : g ∈ X.C) (o : Option ι) {ω ω' : ι → Bool}
    (h : ∀ i ∈ X.W g, ω i = ω' i) : flipAt o ω ∈ X.bad g ↔ flipAt o ω' ∈ X.bad g :=
  X.bad_dep g hg _ _ (flipAt_agree o h)

/-- The fiber bound of `anti` also holds for a flipped target. -/
theorem anti_flip {e : κ} (he : e ∈ X.C) (o : Option ι) (ω : ι → Bool) (A : ι → Finset Bool)
    (hA : ∀ i ∉ X.R e, A i = {ω i}) (hne : ∀ i, (A i).Nonempty)
    (hk : ∀ b ∈ X.blocks e, X.k e ≤ #(b.filter fun f ↦ A f = univ)) :
    (#((Fintype.piFinset A).filter (fun ω' ↦ flipAt o ω' ∈ X.bad e)) : ℝ) ≤
      X.p e * #(Fintype.piFinset A) := by
  cases o with
  | none => exact X.anti e he ω A hA hne hk
  | some j =>
    set A' : ι → Finset Bool := fun i ↦ if i = j then (A i).image (!·) else A i with hA'
    have hmem : ∀ ω', ω' ∈ Fintype.piFinset A ↔ flipAt (some j) ω' ∈ Fintype.piFinset A' := by
      intro ω'
      simp only [Fintype.mem_piFinset, hA', flipAt]
      refine forall_congr' fun i ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, ite_true, mem_image]
        constructor
        · intro h; exact ⟨_, h, rfl⟩
        · rintro ⟨c, hc, hc'⟩
          have : c = ω' i := Bool.not_inj hc'
          exact this ▸ hc
      · simp [hij]
    have hcard1 : #((Fintype.piFinset A).filter (fun ω' ↦ flipAt (some j) ω' ∈ X.bad e)) =
        #((Fintype.piFinset A').filter (· ∈ X.bad e)) := by
      refine card_nbij' (flipAt (some j)) (flipAt (some j)) ?_ ?_ ?_ ?_
      · intro ω' h
        rw [mem_coe, mem_filter] at h ⊢
        exact ⟨(hmem ω').mp h.1, h.2⟩
      · intro ω' h
        rw [mem_coe, mem_filter] at h ⊢
        refine ⟨(hmem _).mpr ?_, ?_⟩
        · rw [flipAt_flipAt]; exact h.1
        · rw [flipAt_flipAt]; exact h.2
      · intro ω' _; exact flipAt_flipAt _ _
      · intro ω' _; exact flipAt_flipAt _ _
    have hcard2 : #(Fintype.piFinset A') = #(Fintype.piFinset A) := by
      simp only [Fintype.card_piFinset, hA']
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs with hij
      · exact card_image_of_injective _ (fun a b h ↦ by simpa using h)
      · rfl
    rw [hcard1, ← hcard2]
    by_cases hjR : j ∈ X.R e
    · refine X.anti e he ω A' ?_ ?_ ?_
      · intro i hi
        have hij : i ≠ j := fun h ↦ hi (h ▸ hjR)
        simp [hA', hij, hA i hi]
      · intro i
        by_cases hij : i = j
        · simp [hA', hij, hne j]
        · simp [hA', hij, hne i]
      · intro b hb
        refine (hk b hb).trans (le_of_eq ?_)
        congr 1
        refine filter_congr fun f _ ↦ ?_
        by_cases hfj : f = j
        · subst hfj
          simp only [hA', ite_true]
          rw [← card_eq_iff_eq_univ, ← card_eq_iff_eq_univ,
            card_image_of_injective _ (fun a b h ↦ by simpa using h)]
        · simp [hA', hfj]
    · refine X.anti e he (flipAt (some j) ω) A' ?_ ?_ ?_
      · intro i hi
        by_cases hij : i = j
        · subst hij; simp [hA', hA i hi, flipAt]
        · simp [hA', hij, hA i hi, flipAt]
      · intro i
        by_cases hij : i = j
        · simp [hA', hij, hne j]
        · simp [hA', hij, hne i]
      · intro b hb
        refine (hk b hb).trans (le_of_eq ?_)
        congr 1
        refine filter_congr fun f hf ↦ ?_
        have hfj : f ≠ j := fun h ↦ hjR (h ▸ X.block_sub e he b hb hf)
        simp [hA', hfj]

/-- The constraints of `S` kept for `e`: the low ones, and those not touching `R e`. -/
def keep (e : κ) (S : Finset κ) : Finset κ :=
  S.filter fun g ↦ X.low e g ∨ Disjoint (X.W g) (X.R e)

theorem keep_subset (e : κ) (S : Finset κ) : X.keep e S ⊆ S := filter_subset _ _

theorem keep_low {e : κ} {S : Finset κ} {g : κ} (hg : g ∈ X.keep e S) {f : ι} (hf : f ∈ X.R e)
    (hfg : f ∈ X.W g) : X.low e g = true := by
  rcases (mem_filter.mp hg).2 with h | h
  · exact h
  · exact absurd hf (disjoint_left.mp h hfg)

/-- A low constraint touches only one reserved coordinate. -/
theorem eq_of_low {e : κ} (he : e ∈ X.C) {g : κ} (hg : g ∈ X.C) (hlow : X.low e g = true)
    {f : ι} (hf : f ∈ X.R e) (hfg : f ∈ X.W g) {i : ι} (hi : i ∈ X.W g) (hiR : i ∈ X.R e) :
    i = f := by
  by_contra hne
  have h1 : i ∈ X.clos e f := X.low_sub e he g hg hlow f hf hfg (X.W_sub g hg hi)
  exact disjoint_left.mp (X.clos_disj e he i hiR f hf hne) (X.mem_clos e he i hiR) h1

/-- The values of the reserved coordinate `f` that keep every constraint of `S` touching `f`
satisfied, the other coordinates being those of `ω`. -/
def allowed (S : Finset κ) (ω : ι → Bool) (f : ι) : Finset Bool :=
  univ.filter fun c ↦ ∀ g ∈ S, f ∈ X.W g → Function.update ω f c ∉ X.bad g

theorem update_agree {e : κ} (he : e ∈ X.C) {g : κ} (hg : g ∈ X.C) (hlow : X.low e g = true)
    {f : ι} (hf : f ∈ X.R e) (hfg : f ∈ X.W g) {ω ω' : ι → Bool}
    (h : ∀ i ∉ X.R e, ω i = ω' i) (c : Bool) :
    ∀ i ∈ X.W g, Function.update ω f c i = Function.update ω' f c i := by
  intro i hi
  by_cases hif : i = f
  · subst hif; simp
  · have hiR : i ∉ X.R e := fun hiR ↦ hif (X.eq_of_low he hg hlow hf hfg hi hiR)
    simp [Function.update_of_ne hif, h i hiR]

theorem allowed_congr {e : κ} (he : e ∈ X.C) {S : Finset κ} (hS : S ⊆ X.C) {ω ω' : ι → Bool}
    (h : ∀ i ∉ X.R e, ω i = ω' i) {f : ι} (hf : f ∈ X.R e) :
    X.allowed (X.keep e S) ω f = X.allowed (X.keep e S) ω' f := by
  ext c
  simp only [allowed, mem_filter, mem_univ, true_and]
  refine forall₂_congr fun g hg ↦ imp_congr_right fun hfg ↦ not_congr ?_
  have hgC := hS (X.keep_subset e S hg)
  exact X.bad_dep g hgC _ _ (X.update_agree he hgC (X.keep_low hg hf hfg) hf hfg h c)

theorem mem_allowed_self {S : Finset κ} {ω : ι → Bool} (hω : ω ∈ good X.bad S) (f : ι) :
    ω f ∈ X.allowed S ω f := by
  simp only [allowed, mem_filter, mem_univ, true_and, Function.update_eq_self]
  exact fun g hg _ ↦ mem_good.mp hω g hg

/-- On a fiber over the coordinates outside `R e`, the kept constraints allow exactly a product
of the allowed values. -/
theorem good_inter_fiber {e : κ} (he : e ∈ X.C) {S : Finset κ} (hS : S ⊆ X.C) {ω : ι → Bool}
    (hω : ω ∈ good X.bad (X.keep e S)) :
    good X.bad (X.keep e S) ∩ fiber (X.R e) ω = Fintype.piFinset
      (fun i ↦ if i ∈ X.R e then X.allowed (X.keep e S) ω i else {ω i}) := by
  ext ω'
  simp only [mem_inter, mem_good, mem_fiber, Fintype.mem_piFinset]
  constructor
  · rintro ⟨hgood, hfib⟩ i
    by_cases hi : i ∈ X.R e
    · simp only [hi, ite_true, allowed, mem_filter, mem_univ, true_and]
      intro g hg hig
      have hgC := hS (X.keep_subset e S hg)
      have hlow := X.keep_low hg hi hig
      have hagr : ∀ j ∈ X.W g, Function.update ω i (ω' i) j = ω' j := by
        intro j hj
        by_cases hji : j = i
        · subst hji; simp
        · have hjR : j ∉ X.R e := fun hjR ↦ hji (X.eq_of_low he hgC hlow hi hig hj hjR)
          simp [Function.update_of_ne hji, hfib j hjR]
      rw [X.bad_dep g hgC _ _ hagr]
      exact hgood g hg
    · simp [hi, hfib i hi]
  · intro hmem
    have hfib : ∀ i ∉ X.R e, ω' i = ω i := by
      intro i hi
      have := hmem i
      simpa [hi] using this
    refine ⟨fun g hg ↦ ?_, hfib⟩
    have hgC := hS (X.keep_subset e S hg)
    by_cases hd : Disjoint (X.W g) (X.R e)
    · rw [X.bad_dep g hgC ω' ω fun i hi ↦ hfib i (disjoint_left.mp hd hi)]
      exact mem_good.mp hω g hg
    · obtain ⟨f, hfg, hf⟩ := not_disjoint_iff.mp hd
      have hlow := X.keep_low hg hf hfg
      have hf' := hmem f
      simp only [hf, ite_true, allowed, mem_filter, mem_univ, true_and] at hf'
      have hagr : ∀ j ∈ X.W g, ω' j = Function.update ω f (ω' f) j := by
        intro j hj
        by_cases hjf : j = f
        · subst hjf; simp
        · have hjR : j ∉ X.R e := fun hjR ↦ hjf (X.eq_of_low he hgC hlow hf hfg hj hjR)
          simp [Function.update_of_ne hjf, hfib j hjR]
      rw [X.bad_dep g hgC _ _ hagr]
      exact hf' g hg hfg

/-- A reserved coordinate that is not fair is forced by a low constraint whose flipped target
holds. -/
theorem exists_witness {e : κ} {S : Finset κ} (hS : S ⊆ X.C) {ω : ι → Bool}
    (hω : ω ∈ good X.bad (X.keep e S)) {f : ι} (hf : f ∈ X.R e)
    (hfa : X.allowed (X.keep e S) ω f ≠ univ) :
    ∃ g ∈ X.C, X.low e g = true ∧ f ∈ X.W g ∧ flipAt (some f) ω ∈ X.bad g := by
  obtain ⟨c, hc⟩ : ∃ c, c ∉ X.allowed (X.keep e S) ω f := by
    by_contra h
    exact hfa (eq_univ_iff_forall.mpr fun c ↦ not_not.mp (not_exists.mp h c))
  simp only [allowed, mem_filter, mem_univ, true_and, not_forall, not_not] at hc
  obtain ⟨g, hg, hfg, hbad⟩ := hc
  have hc' : c = !ω f := by
    by_contra hne
    have : c = ω f := by cases c <;> cases h : ω f <;> simp_all
    rw [this, Function.update_eq_self] at hbad
    exact mem_good.mp hω g hg hbad
  refine ⟨g, hS (X.keep_subset e S hg), X.keep_low hg hf hfg, hfg, ?_⟩
  rw [hc'] at hbad
  exact hbad

variable [DecidableEq κ]

/-- The candidate witnesses for a reserved coordinate `x`. -/
def wits (e : κ) (x : ι) : Finset κ := X.C.filter fun g ↦ X.low e g ∧ x ∈ X.W g

/-- The properties of the family in which witnesses replace `e`. -/
theorem witness_family {e : κ} {T : Finset κ} (hTC : T ⊆ X.C) (hPD : PairwiseDisj X.D T)
    (heT : e ∈ T) {F : Finset ι} (hFR : F ⊆ X.R e) (hF : #F = X.h e + 1 - X.k e) {w : F → κ}
    (hw : w ∈ Fintype.piFinset fun x : F ↦ X.wits e x.val) :
    Function.Injective w ∧ (∀ x, w x ∉ T.erase e) ∧ T.erase e ∪ univ.image w ⊆ X.C ∧
      PairwiseDisj X.D (T.erase e ∪ univ.image w) ∧
      ∑ g ∈ T.erase e ∪ univ.image w, X.t g < ∑ g ∈ T, X.t g ∧
      ∏ g ∈ T.erase e ∪ univ.image w, X.q g = (∏ g ∈ T.erase e, X.q g) * ∏ x, X.q (w x) := by
  have he := hTC heT
  have hwx : ∀ x : F, w x ∈ X.C ∧ X.low e (w x) = true ∧ x.val ∈ X.W (w x) := by
    intro x
    have := Fintype.mem_piFinset.mp hw x
    simp only [wits, mem_filter] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have hD : ∀ x : F, X.D (w x) ⊆ X.clos e x.val := fun x ↦
    X.low_sub e he _ (hwx x).1 (hwx x).2.1 x.val (hFR x.property) (hwx x).2.2
  have hxD : ∀ x : F, x.val ∈ X.D (w x) := fun x ↦ X.W_sub _ (hwx x).1 (hwx x).2.2
  have hinj : Function.Injective w := by
    intro x y hxy
    have := X.eq_of_low he (hwx y).1 (hwx y).2.1 (hFR y.property) (hwx y).2.2 (hxy ▸ (hwx x).2.2)
      (hFR x.property)
    exact Subtype.ext this
  have hnot : ∀ x, w x ∉ T.erase e := by
    intro x hx
    obtain ⟨hne, hxT⟩ := mem_erase.mp hx
    have h1 : x.val ∈ X.D e := X.clos_sub e he x.val (hFR x.property) (hD x (hxD x))
    exact disjoint_left.mp (hPD e heT (w x) hxT hne.symm) h1 (hxD x)
  have hdisj : Disjoint (T.erase e) (univ.image w) := by
    rw [disjoint_right]
    intro g hg
    obtain ⟨x, _, rfl⟩ := mem_image.mp hg
    exact hnot x
  refine ⟨hinj, hnot, ?_, ?_, ?_, ?_⟩
  · intro g hg
    rcases mem_union.mp hg with hg | hg
    · exact hTC (mem_of_mem_erase hg)
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hg
      exact (hwx x).1
  · intro g hg g' hg' hne
    rcases mem_union.mp hg with hg | hg <;> rcases mem_union.mp hg' with hg' | hg'
    · exact hPD g (mem_of_mem_erase hg) g' (mem_of_mem_erase hg') hne
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hg'
      refine Disjoint.mono_right ((hD x).trans (X.clos_sub e he x.val (hFR x.property))) ?_
      exact (hPD g (mem_of_mem_erase hg) e heT (mem_erase.mp hg).1)
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hg
      refine Disjoint.mono_left ((hD x).trans (X.clos_sub e he x.val (hFR x.property))) ?_
      exact (hPD e heT g' (mem_of_mem_erase hg') (mem_erase.mp hg').1.symm)
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hg
      obtain ⟨y, _, rfl⟩ := mem_image.mp hg'
      have hxy : x.val ≠ y.val := fun h ↦ hne (by rw [Subtype.ext h])
      exact (X.clos_disj e he x.val (hFR x.property) y.val (hFR y.property) hxy).mono (hD x) (hD y)
  · rw [sum_union hdisj, sum_image fun x _ y _ h ↦ hinj h]
    have hm : 1 ≤ X.h e + 1 - X.k e := by have := X.k_le e he; omega
    have hFne : (univ : Finset F).Nonempty := by
      rw [univ_nonempty_iff]
      obtain ⟨x, hx⟩ := card_pos.mp (hF ▸ hm : 0 < #F)
      exact ⟨⟨x, hx⟩⟩
    have hlt : (X.h e + 1 - X.k e) * ∑ x : F, X.t (w x) < (X.h e + 1 - X.k e) * X.t e := by
      rw [mul_sum]
      calc ∑ x : F, (X.h e + 1 - X.k e) * X.t (w x) < ∑ _x : F, X.t e :=
            sum_lt_sum_of_nonempty hFne fun x _ ↦ X.low_t e he _ (hwx x).1 (hwx x).2.1
        _ = (X.h e + 1 - X.k e) * X.t e := by
            rw [sum_const, card_univ, Fintype.card_coe, hF, smul_eq_mul]
    have := Nat.lt_of_mul_lt_mul_left hlt
    rw [← sum_erase_add T X.t heT]
    omega
  · rw [prod_union hdisj, prod_image fun x _ y _ h ↦ hinj h]

/-- **Many forced labels.** The outcomes at which some block has fewer than `k e` fair
coordinates are covered by the witness families. -/
theorem typeB_subset {e : κ} (he : e ∈ X.C) {S T : Finset κ} (hS : S ⊆ X.C)
    (o : κ → Option ι) :
    (good X.bad (X.keep e S) ∩ targets X.bad (T.erase e) o).filter (fun ω ↦
        ¬ ∀ b ∈ X.blocks e, X.k e ≤ #(b.filter fun f ↦ X.allowed (X.keep e S) ω f = univ)) ⊆
      (X.blocks e).biUnion fun b ↦ (powersetCard (X.h e + 1 - X.k e) b).biUnion fun F ↦
        (Fintype.piFinset fun x : F ↦ X.wits e x.val).biUnion fun w ↦
          (good X.bad (X.keep e S) ∩ targets X.bad (T.erase e) o).filter fun ω ↦
            ∀ x : F, flipAt (some x.val) ω ∈ X.bad (w x) := by
  intro ω hω
  obtain ⟨hω, hB⟩ := mem_filter.mp hω
  have hωg := (mem_inter.mp hω).1
  push Not at hB
  obtain ⟨b, hb, hlt⟩ := hB
  set NF := b.filter fun f ↦ ¬ X.allowed (X.keep e S) ω f = univ
  have hNF : X.h e + 1 - X.k e ≤ #NF := by
    have h1 := card_filter_add_card_filter_not
      (s := b) (fun f ↦ X.allowed (X.keep e S) ω f = univ)
    rw [X.card_block e he b hb] at h1
    have : X.k e ≤ X.h e := X.k_le e he
    simp only [NF]
    omega
  obtain ⟨F, hFNF, hFcard⟩ := exists_subset_card_eq hNF
  have hwit : ∀ x : F, ∃ g ∈ X.C, X.low e g = true ∧ x.val ∈ X.W g ∧
      flipAt (some x.val) ω ∈ X.bad g := by
    intro x
    have hx := mem_filter.mp (hFNF x.property)
    exact X.exists_witness hS hωg (X.block_sub e he b hb hx.1) hx.2
  choose w hwC hwlow hwW hwbad using hwit
  refine mem_biUnion.mpr ⟨b, hb, mem_biUnion.mpr ⟨F, mem_powersetCard.mpr
    ⟨hFNF.trans (filter_subset _ _), hFcard⟩, mem_biUnion.mpr ⟨w, ?_, ?_⟩⟩⟩
  · refine Fintype.mem_piFinset.mpr fun x ↦ ?_
    simp only [wits, mem_filter]
    exact ⟨hwC x, hwlow x, hwW x⟩
  · exact mem_filter.mpr ⟨hω, hwbad⟩

/-- **The forced case.** The outcomes at which some block keeps fewer than `k e` fair coordinates,
bounded by summing over the witness families. -/
theorem card_typeB_le {e : κ} (he : e ∈ X.C) {S T : Finset κ} (hS : S ⊆ X.C) (hTC : T ⊆ X.C)
    (hPD : PairwiseDisj X.D T) (heT : e ∈ T) (o : κ → Option ι)
    (IH : ∀ T' ⊆ X.C, ∑ g ∈ T', X.t g < ∑ g ∈ T, X.t g → PairwiseDisj X.D T' → ∀ o',
      (#(good X.bad (X.keep e S) ∩ targets X.bad T' o') : ℝ) ≤
        (∏ g ∈ T', X.q g) * #(good X.bad (X.keep e S))) :
    (#((good X.bad (X.keep e S) ∩ targets X.bad (T.erase e) o).filter (fun ω ↦
        ¬ ∀ b ∈ X.blocks e, X.k e ≤ #(b.filter fun f ↦ X.allowed (X.keep e S) ω f = univ))) : ℝ) ≤
      #(X.blocks e) * ((X.h e).choose (X.h e + 1 - X.k e) : ℝ) * X.ρ e ^ (X.h e + 1 - X.k e) *
        ((∏ g ∈ T.erase e, X.q g) * #(good X.bad (X.keep e S))) := by
  set G := good X.bad (X.keep e S)
  set m := X.h e + 1 - X.k e
  set Q := ∏ g ∈ T.erase e, X.q g
  have hQ : 0 ≤ Q := prod_nonneg fun g hg ↦ X.q_nonneg g (hTC (mem_of_mem_erase hg))
  have hQG : 0 ≤ Q * #G := mul_nonneg hQ (Nat.cast_nonneg _)
  have hbound : ∀ b ∈ X.blocks e, ∀ F ∈ powersetCard m b,
      ∀ w ∈ Fintype.piFinset (fun x : F ↦ X.wits e x.val),
      (#((G ∩ targets X.bad (T.erase e) o).filter fun ω ↦
        ∀ x : F, flipAt (some x.val) ω ∈ X.bad (w x)) : ℝ) ≤ (Q * #G) * ∏ x : F, X.q (w x) := by
    intro b hb F hF w hw
    obtain ⟨hFb, hFcard⟩ := mem_powersetCard.mp hF
    have hFR := hFb.trans (X.block_sub e he b hb)
    obtain ⟨hinj, hnot, hsub, hPD', hlt, hprod⟩ := X.witness_family hTC hPD heT hFR hFcard hw
    have h := IH _ hsub hlt hPD' (newO w o)
    rw [hprod] at h
    refine le_trans ?_ (h.trans_eq (by ring))
    refine Nat.cast_le.mpr (card_le_card fun ω hω ↦ ?_)
    obtain ⟨hω, hx⟩ := mem_filter.mp hω
    obtain ⟨hG, hT⟩ := mem_inter.mp hω
    refine mem_inter.mpr ⟨hG, mem_targets.mpr fun g hg ↦ ?_⟩
    rcases mem_union.mp hg with hg | hg
    · rw [newO_of_not (w := w) o fun x hxg ↦ hnot x (by rw [hxg]; exact hg)]
      exact mem_targets.mp hT g hg
    · obtain ⟨x, _, rfl⟩ := mem_image.mp hg
      rw [newO_apply hinj]
      exact hx x
  have hwit : ∀ b ∈ X.blocks e, ∀ F ∈ powersetCard m b,
      ∑ w ∈ Fintype.piFinset (fun x : F ↦ X.wits e x.val), ∏ x : F, X.q (w x) ≤ X.ρ e ^ m := by
    intro b hb F hF
    obtain ⟨hFb, hFcard⟩ := mem_powersetCard.mp hF
    rw [← prod_univ_sum (fun x : F ↦ X.wits e x.val) (fun _ g ↦ X.q g)]
    calc ∏ x : F, ∑ g ∈ X.wits e x.val, X.q g ≤ ∏ _x : F, X.ρ e := by
          refine prod_le_prod₀ (fun x _ ↦ sum_nonneg fun g hg ↦
            X.q_nonneg g (mem_filter.mp hg).1) fun x _ ↦ ?_
          exact X.wit e he x.val (X.block_sub e he b hb (hFb x.property))
      _ = X.ρ e ^ m := by rw [prod_const, card_univ, Fintype.card_coe, hFcard]
  calc _ ≤ (#((X.blocks e).biUnion fun b ↦ (powersetCard m b).biUnion fun F ↦
        (Fintype.piFinset fun x : F ↦ X.wits e x.val).biUnion fun w ↦
          (G ∩ targets X.bad (T.erase e) o).filter fun ω ↦
            ∀ x : F, flipAt (some x.val) ω ∈ X.bad (w x)) : ℝ) :=
        Nat.cast_le.mpr (card_le_card (X.typeB_subset he hS o))
    _ ≤ ∑ b ∈ X.blocks e, ∑ F ∈ powersetCard m b, (Q * #G) * X.ρ e ^ m := by
        refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
        push_cast
        refine sum_le_sum fun b hb ↦ (Nat.cast_le.mpr card_biUnion_le).trans ?_
        push_cast
        refine sum_le_sum fun F hF ↦ (Nat.cast_le.mpr card_biUnion_le).trans ?_
        push_cast
        calc ∑ w ∈ Fintype.piFinset (fun x : F ↦ X.wits e x.val),
              (#((G ∩ targets X.bad (T.erase e) o).filter fun ω ↦
                ∀ x : F, flipAt (some x.val) ω ∈ X.bad (w x)) : ℝ)
            ≤ ∑ w ∈ Fintype.piFinset (fun x : F ↦ X.wits e x.val),
                (Q * #G) * ∏ x : F, X.q (w x) := sum_le_sum fun w hw ↦ hbound b hb F hF w hw
          _ = (Q * #G) * ∑ w ∈ Fintype.piFinset (fun x : F ↦ X.wits e x.val),
                ∏ x : F, X.q (w x) := by rw [mul_sum]
          _ ≤ (Q * #G) * X.ρ e ^ m := mul_le_mul_of_nonneg_left (hwit b hb F hF) hQG
    _ = ∑ b ∈ X.blocks e, ((X.h e).choose m : ℝ) * ((Q * #G) * X.ρ e ^ m) := by
        refine sum_congr rfl fun b hb ↦ ?_
        rw [sum_const, nsmul_eq_mul, card_powersetCard, X.card_block e he b hb]
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

omit [DecidableEq κ] in
/-- The conditional bound for a family `T`, given the same bound for smaller families and, after
dropping constraints, for single targets. -/
theorem step {e : κ} {S T : Finset κ} (hS : S ⊆ X.C) (hTC : T ⊆ X.C)
    (hPD : PairwiseDisj X.D T) (heT : e ∈ T) (o : κ → Option ι)
    (IH : ∀ S' ⊆ S, ∀ T' ⊆ X.C, ∑ g ∈ T', X.t g < ∑ g ∈ T, X.t g → PairwiseDisj X.D T' →
      ∀ o', (#(good X.bad S' ∩ targets X.bad T' o') : ℝ) ≤
        (∏ g ∈ T', X.q g) * #(good X.bad S'))
    (IHS : ∀ S' ⊂ S, ∀ g ∈ X.C, (#(good X.bad S' ∩ X.bad g) : ℝ) ≤ X.q g * #(good X.bad S')) :
    (#(good X.bad S ∩ targets X.bad T o) : ℝ) ≤ (∏ g ∈ T, X.q g) * #(good X.bad S) := by
  classical
  have he := hTC heT
  have hS'S := X.keep_subset e S
  have hS'C := hS'S.trans hS
  set S' := X.keep e S with hS'def
  set G := good X.bad S'
  set Q := ∏ g ∈ T.erase e, X.q g
  set m := X.h e + 1 - X.k e
  have hQ : 0 ≤ Q := prod_nonneg fun g hg ↦ X.q_nonneg g (hTC (mem_of_mem_erase hg))
  have hG0 : (0 : ℝ) ≤ #G := Nat.cast_nonneg _
  have hlt : ∑ g ∈ T.erase e, X.t g < ∑ g ∈ T, X.t g := by
    rw [← sum_erase_add T X.t heT]
    have := X.t_pos e he
    omega
  have hPDe : PairwiseDisj X.D (T.erase e) := fun g hg g' hg' ↦
    hPD g (mem_of_mem_erase hg) g' (mem_of_mem_erase hg')
  have hTeC : T.erase e ⊆ X.C := (erase_subset _ _).trans hTC
  -- The fair case.
  let F : (ι → Bool) → Prop := fun ω ↦ ω ∈ targets X.bad (T.erase e) o ∧
    ∀ b ∈ X.blocks e, X.k e ≤ #(b.filter fun f ↦ X.allowed S' ω f = univ)
  have hFdet : ∀ ω ω' : ι → Bool, (∀ i ∉ X.R e, ω i = ω' i) → (F ω ↔ F ω') := by
    intro ω ω' h
    refine and_congr ?_ ?_
    · rw [mem_targets, mem_targets]
      refine forall₂_congr fun g hg ↦ ?_
      obtain ⟨hne, hgT⟩ := mem_erase.mp hg
      refine X.target_dep (hTC hgT) (o g) fun i hi ↦ h i fun hiR ↦ ?_
      exact disjoint_left.mp (hPD g hgT e heT hne) (X.W_sub g (hTC hgT) hi) (X.R_sub_D he hiR)
    · refine forall₂_congr fun b hb ↦ ?_
      have : b.filter (fun f ↦ X.allowed S' ω f = univ) =
          b.filter (fun f ↦ X.allowed S' ω' f = univ) := by
        refine filter_congr fun f hf ↦ ?_
        rw [X.allowed_congr he hS h (X.block_sub e he b hb hf)]
      rw [this]
  have hfib : ∀ ω ∈ G, F ω → (#((G ∩ fiber (X.R e) ω).filter
      fun ω' ↦ flipAt (o e) ω' ∈ X.bad e) : ℝ) ≤ X.p e * #(G ∩ fiber (X.R e) ω) := by
    intro ω hω hFω
    rw [X.good_inter_fiber he hS hω]
    refine X.anti_flip he (o e) ω _ ?_ ?_ ?_
    · intro i hi; simp [hi]
    · intro i
      by_cases hi : i ∈ X.R e
      · simp only [hi, ite_true]
        exact ⟨_, X.mem_allowed_self hω i⟩
      · simp [hi]
    · intro b hb
      refine (hFω.2 b hb).trans_eq (congrArg card (filter_congr fun f hf ↦ ?_))
      simp [X.block_sub e he b hb hf, S']
  have hA : (#((G.filter F).filter fun ω ↦ flipAt (o e) ω ∈ X.bad e) : ℝ) ≤
      X.p e * (Q * #G) := by
    have h1 := card_filter_le_of_fiber (Y := G) (P := X.R e)
      (fun ω ↦ flipAt (o e) ω ∈ X.bad e) F hFdet hfib
    have h2 : (#(G.filter F) : ℝ) ≤ #(G ∩ targets X.bad (T.erase e) o) := by
      refine Nat.cast_le.mpr (card_le_card fun ω hω ↦ ?_)
      obtain ⟨hωG, hωF⟩ := mem_filter.mp hω
      exact mem_inter.mpr ⟨hωG, hωF.1⟩
    have h3 := IH S' hS'S (T.erase e) hTeC hlt hPDe o
    calc _ ≤ X.p e * #(G.filter F) := h1
      _ ≤ X.p e * (Q * #G) := mul_le_mul_of_nonneg_left (h2.trans h3) (X.p_nonneg e he)
  -- The forced case.
  have hB := X.card_typeB_le he hS hTC hPD heT o (IH S' hS'S)
  -- Both cases together.
  have hcover : G ∩ targets X.bad T o ⊆ (G.filter F).filter (fun ω ↦ flipAt (o e) ω ∈ X.bad e) ∪
      (G ∩ targets X.bad (T.erase e) o).filter (fun ω ↦
        ¬ ∀ b ∈ X.blocks e, X.k e ≤ #(b.filter fun f ↦ X.allowed S' ω f = univ)) := by
    intro ω hω
    obtain ⟨hωG, hωT⟩ := mem_inter.mp hω
    rw [mem_targets] at hωT
    have hωT' : ω ∈ targets X.bad (T.erase e) o :=
      mem_targets.mpr fun g hg ↦ hωT g (mem_of_mem_erase hg)
    by_cases hty : ∀ b ∈ X.blocks e, X.k e ≤ #(b.filter fun f ↦ X.allowed S' ω f = univ)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨hωG, hωT', hty⟩, hωT e heT⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hωG, hωT'⟩, hty⟩)
  set c := X.p e + #(X.blocks e) * ((X.h e).choose m : ℝ) * X.ρ e ^ m
  have hc0 : 0 ≤ c := add_nonneg (X.p_nonneg e he) (mul_nonneg (by positivity)
    (pow_nonneg (X.ρ_nonneg e he) _))
  have hGT : (#(G ∩ targets X.bad T o) : ℝ) ≤ c * (Q * #G) := by
    have h1 : (#(G ∩ targets X.bad T o) : ℝ) ≤ _ := Nat.cast_le.mpr (card_le_card hcover)
    have h2 := h1.trans (Nat.cast_le.mpr (card_union_le _ _))
    push_cast at h2
    calc _ ≤ _ := h2
      _ ≤ X.p e * (Q * #G) + #(X.blocks e) * ((X.h e).choose m : ℝ) * X.ρ e ^ m * (Q * #G) :=
          add_le_add hA hB
      _ = c * (Q * #G) := by ring
  -- Reinstating the dropped constraints costs a factor of at most two.
  have hhalf : (#G : ℝ) ≤ 2 * #(good X.bad S) := by
    by_cases hSS : S' = S
    · have : G = good X.bad S := by simp only [G, hSS]
      rw [this]
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ #(good X.bad S))]
    have hss : S' ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hS'S, hSS⟩
    have hdrop : ∑ g ∈ S \ S', X.q g ≤ 1 / 2 := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (X.drop e he)
      · intro g hg
        obtain ⟨hgS, hgS'⟩ := mem_sdiff.mp hg
        have : ¬ (X.low e g ∨ Disjoint (X.W g) (X.R e)) := fun h ↦
          hgS' (mem_filter.mpr ⟨hgS, h⟩)
        rw [not_or] at this
        refine mem_filter.mpr ⟨hS hgS, ?_, this.2⟩
        simpa using this.1
      · exact fun g hg _ ↦ X.q_nonneg g (mem_filter.mp hg).1
    have hcov : G \ good X.bad S ⊆ (S \ S').biUnion fun g ↦ G ∩ X.bad g := by
      intro ω hω
      obtain ⟨hωG, hωS⟩ := mem_sdiff.mp hω
      rw [mem_good] at hωS
      push Not at hωS
      obtain ⟨g, hgS, hgb⟩ := hωS
      exact mem_biUnion.mpr ⟨g, mem_sdiff.mpr ⟨hgS, fun hg ↦ mem_good.mp hωG g hg hgb⟩,
        mem_inter.mpr ⟨hωG, hgb⟩⟩
    have h1 : (#(G \ good X.bad S) : ℝ) ≤ ∑ g ∈ S \ S', (#(G ∩ X.bad g) : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    have h2 : ∑ g ∈ S \ S', (#(G ∩ X.bad g) : ℝ) ≤ ∑ g ∈ S \ S', X.q g * #G :=
      sum_le_sum fun g hg ↦ IHS S' hss g (hS (mem_sdiff.mp hg).1)
    rw [← sum_mul] at h2
    have h3 : (#(G \ good X.bad S) : ℝ) + #(good X.bad S) = #G := by
      exact_mod_cast card_sdiff_add_card_eq_card (good_anti X.bad hS'S)
    nlinarith
  -- Conclusion.
  have hq := X.numeric e he
  have hgS0 : (0 : ℝ) ≤ #(good X.bad S) := Nat.cast_nonneg _
  have hprod : ∏ g ∈ T, X.q g = X.q e * Q := (mul_prod_erase T X.q heT).symm
  have h5 : (#(good X.bad S ∩ targets X.bad T o) : ℝ) ≤ #(G ∩ targets X.bad T o) :=
    Nat.cast_le.mpr (card_le_card (inter_subset_inter_right (good_anti X.bad hS'S)))
  calc (#(good X.bad S ∩ targets X.bad T o) : ℝ) ≤ c * (Q * #G) := h5.trans hGT
    _ ≤ c * (Q * (2 * #(good X.bad S))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hhalf hQ) hc0
    _ = (2 * c) * (Q * #(good X.bad S)) := by ring
    _ ≤ X.q e * (Q * #(good X.bad S)) :=
        mul_le_mul_of_nonneg_right hq (mul_nonneg hQ hgS0)
    _ = (∏ g ∈ T, X.q g) * #(good X.bad S) := by rw [hprod]; ring

omit [DecidableEq κ] in
theorem targets_singleton (g : κ) : targets X.bad {g} (fun _ ↦ none) = X.bad g := by
  ext; simp [targets, flipAt]

omit [DecidableEq κ] in
/-- **The main induction.** For every set `S` of constraints, some outcome avoids every bad event
in `S`, and conditioned on that, any family of targets with pairwise disjoint sets `D g` holds with
probability at most the product of the weights. -/
theorem main (S : Finset κ) (hS : S ⊆ X.C) :
    0 < #(good X.bad S) ∧ ∀ T ⊆ X.C, PairwiseDisj X.D T → ∀ o : κ → Option ι,
      (#(good X.bad S ∩ targets X.bad T o) : ℝ) ≤ (∏ g ∈ T, X.q g) * #(good X.bad S) := by
  classical
  induction S using Finset.strongInduction with
  | H S ihS =>
  have IHS : ∀ S' ⊂ S, ∀ g ∈ X.C, (#(good X.bad S' ∩ X.bad g) : ℝ) ≤
      X.q g * #(good X.bad S') := by
    intro S' hS' g hg
    have h := (ihS S' hS' (hS'.subset.trans hS)).2 {g} (singleton_subset_iff.mpr hg)
      (fun a ha b hb hab ↦ absurd ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm) hab)
      (fun _ ↦ none)
    rwa [X.targets_singleton, prod_singleton] at h
  refine ⟨?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨g, hg⟩
    · exact card_pos.mpr ⟨fun _ ↦ false, by simp [good]⟩
    · have hss := erase_ssubset hg
      have h1 := (ihS _ hss (hss.subset.trans hS)).1
      have h2 := IHS _ hss g (hS hg)
      have h3 : good X.bad (S.erase g) \ X.bad g = good X.bad S := by
        ext ω
        simp only [mem_sdiff, mem_good, mem_erase]
        constructor
        · rintro ⟨h, hg'⟩ g' hg'S
          by_cases hgg : g' = g
          · exact hgg ▸ hg'
          · exact h g' ⟨hgg, hg'S⟩
        · exact fun h ↦ ⟨fun g' hg' ↦ h g' hg'.2, h g hg⟩
      have h4 : (#(good X.bad S) : ℝ) = #(good X.bad (S.erase g)) -
          #(good X.bad (S.erase g) ∩ X.bad g) := by
        rw [← h3, ← card_sdiff_add_card_inter (good X.bad (S.erase g)) (X.bad g)]
        push_cast; ring
      have h5 : (0 : ℝ) < #(good X.bad (S.erase g)) := by exact_mod_cast h1
      have : (0 : ℝ) < #(good X.bad S) := by
        have := X.q_lt g (hS hg)
        nlinarith
      exact_mod_cast this
  · suffices H : ∀ n : ℕ, ∀ T ⊆ X.C, ∑ g ∈ T, X.t g = n → PairwiseDisj X.D T →
        ∀ o : κ → Option ι, (#(good X.bad S ∩ targets X.bad T o) : ℝ) ≤
          (∏ g ∈ T, X.q g) * #(good X.bad S) from fun T hT ↦ H _ T hT rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro T hTC hTn hPD o
    rcases T.eq_empty_or_nonempty with rfl | ⟨e, heT⟩
    · simp [targets_empty]
    refine X.step hS hTC hPD heT o ?_ IHS
    intro S' hS' T' hT'C hlt hPD' o'
    by_cases h : S' = S
    · subst h
      exact ihn _ (hTn ▸ hlt) T' hT'C rfl hPD' o'
    · exact (ihS S' (Finset.ssubset_iff_subset_ne.mpr ⟨hS', h⟩) (hS'.trans hS)).2 T' hT'C hPD' o'

omit [DecidableEq κ] in
/-- **Conclusion.** Some outcome avoids every bad event. -/
theorem exists_avoiding : ∃ ω : ι → Bool, ∀ g ∈ X.C, ω ∉ X.bad g := by
  obtain ⟨ω, hω⟩ := card_pos.mp (X.main X.C subset_rfl).1
  exact ⟨ω, mem_good.mp hω⟩

end System

end LittleGrasshopper.TwoWeight.Large
