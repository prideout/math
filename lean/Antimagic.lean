/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Saxton.Squarefree
import Saxton.Top

/-!
# The Antimagic Graph Conjecture

An *antimagic labeling* of a finite simple graph `G = (V, E)` with `m = |E|` edges is a bijection
`ℓ : E → {1, ..., m}` such that the induced vertex sums

`s(v) = ∑_{e ∋ v} ℓ(e)`

are pairwise distinct across all `v ∈ V`. Hartsfield and Ringel (1990) conjectured that every
finite connected simple graph other than `K₂` is antimagic.

This file formalizes `vertexSum`, `IsAntimagicLabeling`, `IsAntimagic`, and `AntimagicConjecture`
using Mathlib's `SimpleGraph`, proves the impossibility of `K₂`, the vertex-sum handshaking
identity, and a computable `Finset` criterion, and machine-checks explicit antimagic labelings on
several concrete graphs.

It also proves a weaker statement for every connected graph with `n ≥ 3` vertices and `m` edges,
with labels from lists and a fixed offset at every vertex: lists of `m + k` real numbers are enough
if `k * m ≥ n * (n - 1)`. This is `exists_list_antimagic`. For the labels `{1, ..., m + k}`, it is
`exists_vertexSum_injective`. The proof uses Cinna Davis's formalization of the Saxton–Yu permanent
conjecture, which is in the folder `Saxton`.
-/

open Finset SimpleGraph

namespace LittleGrasshopper

/-- The sum of edge labels incident to vertex `v` under an edge labeling `ℓ`. -/
def vertexSum {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (ℓ : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, ℓ e

/-- An antimagic labeling of `G` maps `G.edgeSet` bijectively onto `{1, ..., |E|}` so that
all vertex sums are pairwise distinct. -/
def IsAntimagicLabeling {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] [G.LocallyFinite]
    (ℓ : Sym2 V → ℕ) : Prop :=
  Set.BijOn ℓ G.edgeSet (Set.Icc 1 #G.edgeFinset) ∧
    Function.Injective (vertexSum G ℓ)

/-- A finite simple graph is antimagic if it admits an antimagic labeling. -/
def IsAntimagic {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] [G.LocallyFinite] : Prop :=
  ∃ ℓ, IsAntimagicLabeling G ℓ

/-- **Antimagic Graph Conjecture** (Hartsfield and Ringel, 1990):
Every finite connected simple graph not isomorphic to `K₂` is antimagic. -/
def AntimagicConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ¬ Nonempty (G ≃g completeGraph (Fin 2)) → IsAntimagic G

/-! ### Basic Obstructions and Identities -/

/-- On `K₂`, both vertices have the exact same incidence set `{s(0, 1)}`, so every edge labeling
gives equal vertex sums at `0` and `1`. Hence `K₂` is not antimagic. -/
theorem not_isAntimagic_completeGraph_two : ¬ IsAntimagic (completeGraph (Fin 2)) := by
  rintro ⟨ℓ, -, hinj⟩
  have hinc : (completeGraph (Fin 2)).incidenceFinset 0 =
      (completeGraph (Fin 2)).incidenceFinset 1 := by decide
  have hsum : vertexSum (completeGraph (Fin 2)) ℓ 0 =
      vertexSum (completeGraph (Fin 2)) ℓ 1 := by
    simp only [vertexSum, hinc]
  exact absurd (hinj hsum) (by decide)

/-- Among connected graphs on a finite vertex type `V`, being isomorphic to `K₂` is equivalent
to having exactly two vertices. -/
theorem connected_iso_completeGraph_two_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) :
    Nonempty (G ≃g completeGraph (Fin 2)) ↔ Fintype.card V = 2 := by
  classical
  constructor
  · rintro ⟨e⟩
    simpa using Fintype.card_congr e.toEquiv
  · intro hcard
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro a b
    constructor
    · intro h
      have hne : a ≠ b := fun hab ↦ by subst hab; simp at h
      rcases hconn a b with ⟨p⟩
      induction p with
      | nil => exact absurd rfl hne
      | @cons u w z hadj _ _ =>
        by_cases hwz : w = z
        · subst hwz; exact hadj
        · exfalso
          have h1 : e u ≠ e w := e.injective.ne hadj.ne
          have h2 : e u ≠ e z := e.injective.ne hne
          have h3 : e w ≠ e z := e.injective.ne hwz
          revert h1 h2 h3
          generalize e u = x, e w = y, e z = t
          decide +revert
    · intro hadj
      exact e.injective.ne hadj.ne

/-- Double-counting edge weights across endpoints: summing `vertexSum` over all vertices counts
each edge label twice. -/
theorem sum_vertexSum_eq_two_mul_sum_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℕ) :
    ∑ v : V, vertexSum G ℓ v = 2 * ∑ e ∈ G.edgeFinset, ℓ e := by
  classical
  simp_rw [vertexSum, incidenceFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [← Finset.sum_filter]
  have hfilter : ({v ∈ (Finset.univ : Finset V) | v ∈ e}) = e.toFinset := by
    ext v; simp
  have hcard : ({v ∈ (Finset.univ : Finset V) | v ∈ e}).card = 2 := by
    rw [hfilter]
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeFinset he)
  rw [Finset.sum_const, hcard, smul_eq_mul]

/-- For any antimagic labeling of a graph with `m` edges, the sum of all vertex sums equals
`m * (m + 1)`. -/
theorem sum_vertexSum_of_isAntimagicLabeling {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : Sym2 V → ℕ}
    (hℓ : IsAntimagicLabeling G ℓ) :
    ∑ v : V, vertexSum G ℓ v = #G.edgeFinset * (#G.edgeFinset + 1) := by
  classical
  rw [sum_vertexSum_eq_two_mul_sum_edges]
  have hbij : Finset.image ℓ G.edgeFinset = Finset.Icc 1 #G.edgeFinset := by
    ext x
    simp only [Finset.mem_image, mem_edgeFinset, Finset.mem_Icc]
    have := hℓ.1.image_eq
    rw [Set.ext_iff] at this
    simpa [Set.mem_image, Set.mem_Icc] using this x
  have hinj : Set.InjOn ℓ (G.edgeFinset : Set (Sym2 V)) := by
    simpa [coe_edgeFinset] using hℓ.1.injOn
  have hsum : ∑ e ∈ G.edgeFinset, ℓ e = ∑ k ∈ Finset.Icc 1 #G.edgeFinset, k := by
    rw [← hbij, Finset.sum_image hinj]
  rw [hsum]
  set m := #G.edgeFinset
  have hIco : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
  rw [hIco]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Ico_succ_top (by omega), Nat.mul_add, ih]
    ring

/-- By the finite pigeonhole principle, `ℓ` maps `G.edgeSet` bijectively onto `{1, ..., |E|}`
if and only if the finset image `G.edgeFinset.image ℓ` equals `Finset.Icc 1 #G.edgeFinset`. -/
theorem isAntimagicLabeling_iff_finset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ℓ : Sym2 V → ℕ) :
    IsAntimagicLabeling G ℓ ↔
      G.edgeFinset.image ℓ = Finset.Icc 1 #G.edgeFinset ∧
        (∀ u v : V, vertexSum G ℓ u = vertexSum G ℓ v → u = v) := by
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hbij
    ext x
    simp only [Finset.mem_image, mem_edgeFinset, Finset.mem_Icc]
    have := hbij.image_eq
    rw [Set.ext_iff] at this
    simpa [Set.mem_image, Set.mem_Icc] using this x
  · intro himg
    have hcard : #(G.edgeFinset.image ℓ) = #G.edgeFinset := by
      rw [himg, Nat.card_Icc]
      omega
    have hinj : Set.InjOn ℓ G.edgeSet := by
      have := Finset.card_image_iff.mp hcard
      simpa [coe_edgeFinset] using this
    refine ⟨?_, hinj, ?_⟩
    · intro e he
      have : ℓ e ∈ G.edgeFinset.image ℓ := Finset.mem_image_of_mem ℓ ((mem_edgeFinset).mpr he)
      rw [himg, Finset.mem_Icc] at this
      exact this
    · intro k hk
      have : k ∈ G.edgeFinset.image ℓ := by
        rw [himg, Finset.mem_Icc]
        exact hk
      rcases Finset.mem_image.mp this with ⟨e, he, rfl⟩
      exact ⟨e, (mem_edgeFinset).mp he, rfl⟩

/-! ### Verified Examples -/

/-- The single-vertex graph `K₁` has `0` edges and is vacuously antimagic. -/
theorem isAntimagic_completeGraph_one : IsAntimagic (completeGraph (Fin 1)) := by
  refine ⟨fun _ ↦ 0, (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- The 3-vertex path `P₃` (`0 — 1 — 2`) is antimagic via `s(0, 1) ↦ 1, s(1, 2) ↦ 2`,
producing distinct vertex sums `(1, 3, 2)`. -/
theorem isAntimagic_pathGraph_three : IsAntimagic (pathGraph 3) := by
  refine ⟨fun e ↦ if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- The 4-vertex path `P₄` (`0 — 1 — 2 — 3`) is antimagic via edge labels `(1, 3, 2)`,
producing distinct vertex sums `(1, 4, 5, 2)`. -/
theorem isAntimagic_pathGraph_four : IsAntimagic (pathGraph 4) := by
  refine ⟨fun e ↦
    if e = s(0, 1) then 1 else if e = s(1, 2) then 3 else if e = s(2, 3) then 2 else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- The triangle `C₃` (`K₃`) is antimagic via edge labels `(1, 2, 3)`, producing distinct
vertex sums `(4, 3, 5)`. -/
theorem isAntimagic_cycleGraph_three : IsAntimagic (cycleGraph 3) := by
  refine ⟨fun e ↦
    if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else if e = s(0, 2) then 3 else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- The 4-cycle `C₄` is antimagic via edge labels `(1, 2, 4, 3)` around the cycle, producing
distinct vertex sums `(4, 3, 6, 7)`. -/
theorem isAntimagic_cycleGraph_four : IsAntimagic (cycleGraph 4) := by
  refine ⟨fun e ↦
    if e = s(0, 1) then 1
    else if e = s(1, 2) then 2
    else if e = s(2, 3) then 4
    else if e = s(0, 3) then 3
    else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- The complete graph `K₄` (`6` edges) is antimagic via lexicographic edge labels `1..6`,
producing distinct vertex sums `(6, 10, 12, 14)`. -/
theorem isAntimagic_completeGraph_four : IsAntimagic (completeGraph (Fin 4)) := by
  refine ⟨fun e ↦
    if e = s(0, 1) then 1
    else if e = s(0, 2) then 2
    else if e = s(0, 3) then 3
    else if e = s(1, 2) then 4
    else if e = s(1, 3) then 5
    else if e = s(2, 3) then 6
    else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-- Adjacency predicate for the Petersen graph on `Fin 10`: vertices `0..4` form the outer
5-cycle, vertices `5..9` form the inner pentagram, and `(i, i + 5)` are the five radial spokes. -/
def petersenAdj (u v : Fin 10) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (b < 5 && ((a + 1 == b) || (a == 0 && b == 4))) ||
  (a < 5 && b == a + 5) ||
  (5 ≤ a && ((a + 2 == b) || (a + 3 == b)))

/-- The Petersen graph (`10` vertices, `15` edges, `3`-regular). -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v := petersenAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel petersenGraph.Adj := by
  unfold petersenGraph; infer_instance

/-- The Petersen graph (`10` vertices, `15` edges, `3`-regular) is antimagic: labeling the outer
pentagon `1..5`, the radial spokes `8, 9, 10, 6, 7`, and the inner chords `11..15` yields outer
vertex sums `{12, 13, 14, 15, 16}` and inner vertex sums `{32, 33, 34, 35, 36}`. -/
theorem isAntimagic_petersenGraph : IsAntimagic petersenGraph := by
  refine ⟨fun e ↦
    if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else if e = s(2, 3) then 3
    else if e = s(3, 4) then 4 else if e = s(4, 0) then 5
    else if e = s(0, 5) then 8 else if e = s(1, 6) then 9 else if e = s(2, 7) then 10
    else if e = s(3, 8) then 6 else if e = s(4, 9) then 7
    else if e = s(5, 7) then 11 else if e = s(6, 8) then 12 else if e = s(7, 9) then 13
    else if e = s(8, 5) then 14 else if e = s(9, 6) then 15
    else 0,
    (isAntimagicLabeling_iff_finset _ _).mpr ?_⟩
  decide

/-! ### Labels from Lists -/

section Lists

open MvPolynomial Saxton

/-- Here the graph has `N + 2` vertices and `m` edges. -/
private theorem quadratic_bound {N m k x y : ℕ} (hk : (N + 2) * (N + 1) ≤ k * m)
    (hy : y ≤ N) (hyx : y ≤ x) (hx : x + 1 ≤ m) : y * (y + 1) + x * x ≤ x * (m + k) := by
  have big : 2 * N + 3 ≤ m + k := by
    by_contra! h
    zify at *
    nlinarith [sq_nonneg ((m : ℤ) - k)]
  zify at *
  rcases le_or_gt (y : ℤ) (k + 1) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hyx) (by linarith : (0 : ℤ) ≤ m + k - x - y),
      mul_nonneg (by positivity : (0 : ℤ) ≤ y) (by linarith : (0 : ℤ) ≤ m + k - 2 * y - 1)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ m - 1 - x) (by linarith : (0 : ℤ) ≤ x - k - 1),
      mul_nonneg (by linarith : (0 : ℤ) ≤ N - y) (by positivity : (0 : ℤ) ≤ (N : ℤ) + y + 1)]

private theorem pairs_bound {N m k x w p : ℕ} (hk : (N + 2) * (N + 1) ≤ k * m)
    (hx0 : 1 ≤ x) (hx : x + 1 ≤ m)
    (h : p = 0 ∧ w ≤ x ∧ w ≤ N ∨ 2 ≤ p ∧ w + p ≤ N + 2 ∧ ∃ a, p ≤ 2 * a ∧ w + a ≤ x + 1) :
    w * (w - 1) + p + x * x ≤ x * (m + k) := by
  have big : 2 * N + 3 ≤ m + k := by
    by_contra! h
    zify at *
    nlinarith [sq_nonneg ((m : ℤ) - k)]
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk
    · exact h
  have sub : w * (w - 1) ≤ w * (w + 1) := Nat.mul_le_mul_left _ (by omega)
  rcases h with ⟨rfl, h₁, h₂⟩ | ⟨h₁, h₂, a, h₃, h₄⟩
  · have := quadratic_bound hk h₂ h₁ hx
    omega
  · obtain ⟨t, ht⟩ : ∃ t, t + 1 = (p + 1) / 2 := ⟨(p + 1) / 2 - 1, by omega⟩
    have key := quadratic_bound (y := w + t) hk (by omega) (by omega) hx
    by_cases hc : 1 ≤ w ∨ 2 ≤ t
    · have : w * (w - 1) + p ≤ (w + t) * (w + t + 1) := by
        have hp : p ≤ 2 * (t + 1) := by omega
        rcases w with _ | w
        · have : 2 ≤ t := by omega
          simp only [Nat.zero_mul, Nat.zero_add]
          nlinarith
        · simp only [Nat.add_sub_cancel]
          nlinarith
      omega
    · obtain rfl : w = 0 := by omega
      have hp : p ≤ 4 := by omega
      simp only [Nat.zero_mul, Nat.zero_add]
      rcases Nat.lt_or_ge x 2 with h2 | h2
      · obtain rfl : x = 1 := by omega
        omega
      · obtain ⟨q, hq⟩ : ∃ q, m + k = x + 2 + q := ⟨m + k - x - 2, by omega⟩
        rw [hq]
        nlinarith

open scoped Classical in
/-- If any `s` of the linear forms `R` together involve at least `2 * s / c` variables, then their
product has a monomial in which every exponent is at most `c`. -/
theorem exists_capped_weight {I J : Type} (A : I → J → ℝ) (R : Finset I) (D : Finset J) (c : ℕ)
    (h : ∀ S ⊆ R, 2 * #S ≤ c * #(hits A D S)) :
    ∃ d : J → ℕ, (∀ j, d j ≤ c) ∧ #R = budget d D ∧ weight (flip A) d D R ≠ 0 := by
  let M : I → J × Fin c → ℝ := fun i p ↦ A i p.1
  have hM : Expands M (fun _ ↦ 1) R (D ×ˢ univ) := by
    intro S hs _
    have eq : hits M (D ×ˢ univ) S = hits A D S ×ˢ univ := by
      ext ⟨j, k⟩
      simp [in_hits, M]
    rw [eq, card_product, card_univ, Fintype.card_fin,
      show budget (fun _ ↦ 1) S = #S by simp [budget]]
    have := h S hs
    rw [Nat.mul_comm] at this ⊢
    omega
  obtain ⟨B, hb, hc, hw⟩ := Log.selection (fun _ _ ↦ Nat.zero_lt_one) hM
  let d := fun j ↦ #{p ∈ B | p.1 = j}
  have maps : ∀ p ∈ B, p.1 ∈ D := fun p hp ↦ (mem_product.mp (hb hp)).1
  have size : #R = budget d D := by
    rw [budget, ← card_eq_sum_card_fiberwise maps, hc]
    simp [budget]
  refine ⟨d, fun j ↦ ?_, size, ?_⟩
  · have : #{p ∈ B | p.1 = j} ≤ #(univ : Finset (Fin c)) := by
      refine card_le_card_of_injOn Prod.snd (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_
      intro p hp q hq e
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) e
    simpa using this
  · have eq : product M R B = rowPowers (flip A) d D R := by
      have : product M R B = ∏ p ∈ B, col A R p.1 := rfl
      rw [this, ← prod_fiberwise_of_maps_to maps]
      refine prod_congr rfl fun j _ ↦ ?_
      rw [prod_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2], prod_const]
      rfl
    rw [weight, eq, squarefree_eq (flip A) (Subset.refl R) size] at hw
    exact right_ne_zero_of_mul hw

open scoped Classical in
/-- One can choose from lists of more than `c` real numbers so that the affine forms are nonzero. -/
theorem exists_choice {I J : Type} [Fintype J] (A : I → J → ℝ) (b : I → ℝ) (R : Finset I) (c : ℕ)
    (h : ∀ S ⊆ R, 2 * #S ≤ c * #(hits A univ S)) (L : J → Finset ℝ) (hL : ∀ j, c < #(L j)) :
    ∃ y : J → ℝ, (∀ j, y j ∈ L j) ∧ ∀ i ∈ R, ∑ j, A i j * y j + b i ≠ 0 := by
  obtain ⟨d, hd, hc, hw⟩ := exists_capped_weight A R univ c h
  let P := affinePoly A b R univ
  have deg : (target d univ).degree = #R := by rw [deg_target, hc]
  have hp : P.coeff (target d univ) ≠ 0 := by
    unfold P
    rw [affine_top A b R univ deg]
    exact hw
  have ht : P.totalDegree = (target d univ).degree :=
    le_antisymm ((deg_affine _ _ _ _).trans_eq deg.symm) (le_totalDegree (mem_support_iff.mpr hp))
  obtain ⟨y, hy, hz⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P _ hp ht L fun j ↦ by
    rw [target_apply]
    simpa using (hd j).trans_lt (hL j)
  refine ⟨y, hy, fun i hi ↦ ?_⟩
  simp only [P, affinePoly, map_prod, prod_ne_zero_iff] at hz
  simpa [col, flip] using hz i hi

variable {V : Type} {G : SimpleGraph V}

/-- Each vertex other than `r` has a neighbor that is closer to `r`. -/
private theorem exists_parent (hG : G.Connected) (r : V) :
    ∃ p : V → V, ∀ v ≠ r, G.Adj v (p v) ∧ G.dist (p v) r < G.dist v r := by
  have (v : V) : ∃ u, v ≠ r → G.Adj v u ∧ G.dist u r < G.dist v r := by
    by_cases hv : v = r
    · exact ⟨v, fun h ↦ absurd hv h⟩
    obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist v r
    cases w with
    | nil => exact absurd rfl hv
    | @cons _ u _ h q =>
      refine ⟨u, fun _ ↦ ⟨h, ?_⟩⟩
      rw [Walk.length_cons] at hw
      have := dist_le q
      omega
  choose p hp using this
  exact ⟨p, hp⟩

open scoped Classical in
/-- The edges to the parents are all different. -/
private theorem card_le_of_parent {r : V} {p : V → V}
    (hp : ∀ v ≠ r, G.Adj v (p v) ∧ G.dist (p v) r < G.dist v r) {Y : Finset V}
    {X : Finset (Sym2 V)} (hY : ∀ v ∈ Y, v ≠ r ∧ s(v, p v) ∈ X) : #Y ≤ #X := by
  refine card_le_card_of_injOn (fun v ↦ s(v, p v)) (fun v hv ↦ (hY v hv).2) ?_
  intro u hu v hv e
  have h₁ := (hp u (hY u hu).1).2
  have h₂ := (hp v (hY v hv).1).2
  rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, h'⟩
  · exact h
  · rw [h'] at h₁
    rw [← h] at h₂
    omega

open scoped Classical in
/-- Let `X` be a proper subset of the edges. `T` contains the pairs of vertices whose difference
only involves labels from `X`. -/
private theorem pairs_count [Fintype V] (hG : G.Connected)
    {X : Finset (Sym2 V)} (hX : ∃ e ∈ G.edgeSet, e ∉ X) {T : Finset (V × V)}
    (hT : ∀ q ∈ T, q.1 ≠ q.2 ∧ q.swap ∈ T ∧ ∀ e ∈ G.edgeSet, e ∉ X → (q.1 ∈ e ↔ q.2 ∈ e)) :
    ∃ w p, #T ≤ w * (w - 1) + p ∧ (p = 0 ∧ w ≤ #X ∧ w + 2 ≤ Fintype.card V ∨
      2 ≤ p ∧ w + p ≤ Fintype.card V ∧ ∃ a, p ≤ 2 * a ∧ w + a ≤ #X + 1) := by
  let W : Finset V := {v | ∀ e ∈ G.edgeSet, v ∈ e → e ∈ X}
  let U : Finset V := {v | v ∉ W ∧ ∃ u, (v, u) ∈ T}
  have hW {v} : v ∈ W ↔ ∀ e ∈ G.edgeSet, v ∈ e → e ∈ X := by simp [W]
  have hU {v} : v ∈ U ↔ v ∉ W ∧ ∃ u, (v, u) ∈ T := by simp [U]
  -- An edge outside `X` at one vertex of a pair joins the pair.
  have partner {u v : V} (h : (u, v) ∈ T) {z : V} (hz : G.Adj u z) (hn : s(u, z) ∉ X) : z = v := by
    obtain ⟨hne, -, h⟩ := hT _ h
    have : v ∈ s(u, z) := (h _ hz hn).1 (Sym2.mem_mk_left u z)
    rcases Sym2.mem_iff.1 this with e | e
    · exact absurd e.symm hne
    · exact e.symm
  have out {v : V} (hv : v ∉ W) : ∃ z, G.Adj v z ∧ s(v, z) ∉ X := by
    rw [hW] at hv
    push Not at hv
    obtain ⟨e, he, hve, hn⟩ := hv
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hve
    exact ⟨z, he, hn⟩
  have notW {u v : V} (h : G.Adj u v) (hn : s(u, v) ∉ X) : u ∉ W :=
    fun hu ↦ hn (hW.1 hu _ h (Sym2.mem_mk_left u v))
  have unique {u v v' : V} (hu : u ∉ W) (h : (u, v) ∈ T) (h' : (u, v') ∈ T) : v = v' := by
    obtain ⟨z, hz, hn⟩ := out hu
    exact (partner h hz hn).symm.trans (partner h' hz hn)
  have count : #T ≤ #W * (#W - 1) + #U := by
    have sub : T ⊆ W.offDiag ∪ {q ∈ T | q.1 ∉ W} := by
      rintro ⟨u, v⟩ h
      by_cases hu : u ∈ W
      · refine mem_union_left _ (mem_offDiag.2 ⟨hu, ?_, (hT _ h).1⟩)
        by_contra hv
        obtain ⟨z, hz, hn⟩ := out hv
        obtain rfl := partner (hT _ h).2.1 hz hn
        exact notW hz.symm (by rwa [Sym2.eq_swap]) hu
      · exact mem_union_right _ (mem_filter.2 ⟨h, hu⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · rw [offDiag_card, Nat.mul_sub_one]
    · refine card_le_card_of_injOn Prod.fst ?_ ?_
      · rintro ⟨u, v⟩ h
        obtain ⟨h, hu⟩ := mem_filter.1 (mem_coe.1 h)
        exact hU.2 ⟨hu, v, h⟩
      · rintro ⟨u, v⟩ h ⟨u', v'⟩ h' (rfl : u = u')
        obtain ⟨h, hu⟩ := mem_filter.1 (mem_coe.1 h)
        obtain ⟨h', -⟩ := mem_filter.1 (mem_coe.1 h')
        rw [unique hu h h']
  have disj : Disjoint W U := disjoint_left.2 fun v hv hv' ↦ (hU.1 hv').1 hv
  have total : #W + #U ≤ Fintype.card V := by
    rw [← card_union_of_disjoint disj]
    exact card_le_univ _
  refine ⟨#W, #U, count, ?_⟩
  rcases U.eq_empty_or_nonempty with hU0 | ⟨r, hr⟩
  · left
    obtain ⟨e, he, hn⟩ := hX
    induction e with | _ u v
    have hu := notW he hn
    have hv := notW (G.mem_edgeSet.1 he).symm (by rwa [Sym2.eq_swap])
    obtain ⟨p, hp⟩ := exists_parent hG u
    refine ⟨by rw [hU0, card_empty], card_le_of_parent hp fun v hv ↦ ?_, ?_⟩
    · have hvu : v ≠ u := fun h ↦ hu (h ▸ hv)
      exact ⟨hvu, hW.1 hv _ (hp v hvu).1 (Sym2.mem_mk_left _ _)⟩
    · have huv : u ≠ v := G.ne_of_adj he
      have : Disjoint W {u, v} := by
        rw [disjoint_right]
        simp [hu, hv]
      rw [← card_pair huv, ← card_union_of_disjoint this]
      exact card_le_univ _
  · right
    obtain ⟨p, hp⟩ := exists_parent hG r
    let U₁ : Finset V := {v ∈ U | v = r ∨ s(v, p v) ∈ X}
    have hU₁ {v} : v ∈ U₁ ↔ v ∈ U ∧ (v = r ∨ s(v, p v) ∈ X) := by simp [U₁]
    have far {v} (hv : v ∈ U \ U₁) : v ∈ U ∧ v ≠ r ∧ s(v, p v) ∉ X ∧ (v, p v) ∈ T := by
      obtain ⟨h, h'⟩ := mem_sdiff.1 hv
      rw [hU₁] at h'
      push Not at h'
      obtain ⟨h₁, h₂⟩ := h' h
      obtain ⟨-, u, hu⟩ := hU.1 h
      exact ⟨h, h₁, h₂, partner hu (hp v h₁).1 h₂ ▸ hu⟩
    have le : #(U \ U₁) ≤ #U₁ := by
      refine card_le_card_of_injOn p (fun v hv ↦ ?_) fun v hv v' hv' e ↦ ?_
      · obtain ⟨-, h₁, h₂, h₃⟩ := far (mem_coe.1 hv)
        have hs : s(p v, v) ∉ X := by rwa [Sym2.eq_swap]
        have hadj := (hp v h₁).1.symm
        refine mem_coe.2 (hU₁.2 ⟨hU.2 ⟨notW hadj hs, v, (hT _ h₃).2.1⟩, ?_⟩)
        by_contra! h
        have : p (p v) = v := partner (hT _ h₃).2.1 (hp _ h.1).1 h.2
        have h₄ := (hp _ h.1).2
        have h₅ := (hp v h₁).2
        rw [this] at h₄
        omega
      · obtain ⟨-, h₁, h₂, h₃⟩ := far (mem_coe.1 hv)
        obtain ⟨-, -, -, h₃'⟩ := far (mem_coe.1 hv')
        have hs : s(p v, v) ∉ X := by rwa [Sym2.eq_swap]
        refine unique (notW (hp v h₁).1.symm hs) (hT _ h₃).2.1 ?_
        have := (hT _ h₃').2.1
        rwa [← e] at this
    have hsub : U₁ ⊆ U := filter_subset _ _
    have hcard := card_sdiff_add_card_eq_card hsub
    have hr₁ : r ∈ U₁ := hU₁.2 ⟨hr, Or.inl rfl⟩
    have two : 2 ≤ #U := by
      obtain ⟨hrW, u, hu⟩ := hU.1 hr
      obtain ⟨z, hz, hn⟩ := out hrW
      obtain rfl := partner hu hz hn
      have : z ∈ U := hU.2 ⟨notW hz.symm (by rwa [Sym2.eq_swap]), r, (hT _ hu).2.1⟩
      exact one_lt_card.2 ⟨r, hr, z, this, G.ne_of_adj hz⟩
    refine ⟨two, total, #U₁, by omega, ?_⟩
    have hd : Disjoint W (U₁.erase r) :=
      disj.mono_right ((erase_subset _ _).trans hsub)
    have := card_le_of_parent hp (Y := W ∪ U₁.erase r) (X := X) fun v hv ↦ by
      rcases mem_union.1 hv with hv | hv
      · have hvr : v ≠ r := fun h ↦ (hU.1 hr).1 (h ▸ hv)
        exact ⟨hvr, hW.1 hv _ (hp v hvr).1 (Sym2.mem_mk_left _ _)⟩
      · obtain ⟨hvr, hv⟩ := mem_erase.1 hv
        exact ⟨hvr, (hU₁.1 hv).2.resolve_left hvr⟩
    rw [card_union_of_disjoint hd, card_erase_of_mem hr₁] at this
    have := card_pos.2 ⟨r, hr₁⟩
    omega

open scoped Classical in
/-- If no label is involved at all, then there are no pairs. -/
private theorem pairs_empty [Fintype V] (hG : G.Connected) (hV : 3 ≤ Fintype.card V)
    {u v : V} (huv : u ≠ v) (h : ∀ e ∈ G.edgeSet, (u ∈ e ↔ v ∈ e)) : False := by
  obtain ⟨r, hr⟩ : ∃ r, r ∉ ({u, v} : Finset V) := by
    by_contra! h
    have := card_le_card (fun x _ ↦ h x : (univ : Finset V) ⊆ {u, v})
    rw [card_pair huv, card_univ] at this
    omega
  simp only [mem_insert, mem_singleton, not_or] at hr
  obtain ⟨p, hp⟩ := exists_parent hG r
  obtain ⟨h₁, h₂⟩ := hp u (Ne.symm hr.1)
  obtain ⟨h₃, h₄⟩ := hp v (Ne.symm hr.2)
  have e₁ := (Sym2.mem_iff.1 ((h _ h₁).1 (Sym2.mem_mk_left _ _))).resolve_left huv.symm
  have e₂ := (Sym2.mem_iff.1 ((h _ h₃).2 (Sym2.mem_mk_left _ _))).resolve_left huv
  rw [← e₁] at h₂
  rw [← e₂] at h₄
  omega

private theorem card_symm {α : Type} [DecidableEq α] (g : α → ℕ) {S : Finset (α × α)}
    (hS : ∀ q ∈ S, g q.1 < g q.2) : #(S ∪ S.image Prod.swap) = 2 * #S := by
  rw [card_union_of_disjoint, card_image_of_injective _ Prod.swap_injective, two_mul]
  refine disjoint_left.2 fun q hq hq' ↦ ?_
  obtain ⟨q', h, rfl⟩ := mem_image.1 hq'
  exact absurd (hS _ hq) (hS _ h).asymm

open scoped Classical in
/-- The coefficients of `x e - x f` and of `s(u) - s(v)`. -/
private noncomputable def row (G : SimpleGraph V) :
    (G.edgeSet × G.edgeSet) ⊕ (V × V) → G.edgeSet → ℝ :=
  Sum.elim (fun q j ↦ (if q.1 = j then 1 else 0) - if q.2 = j then 1 else 0)
    (fun q j ↦ (if q.1 ∈ j.val then 1 else 0) - if q.2 ∈ j.val then 1 else 0)

open scoped Classical in
private theorem row_expands [Fintype V] [DecidableRel G.Adj] (hG : G.Connected)
    (hV : 3 ≤ Fintype.card V) {k c : ℕ}
    (hk : Fintype.card V * (Fintype.card V - 1) ≤ k * #G.edgeFinset)
    (hc : c + 1 = #G.edgeFinset + k) (g : G.edgeSet → ℕ) (g' : V → ℕ)
    (S : Finset ((G.edgeSet × G.edgeSet) ⊕ (V × V)))
    (hl : ∀ q ∈ S.toLeft, g q.1 < g q.2) (hr : ∀ q ∈ S.toRight, g' q.1 < g' q.2) :
    2 * #S ≤ c * #(hits (row G) univ S) := by
  let X := hits (row G) univ S
  let Y : Finset (Sym2 V) := X.map (Function.Embedding.subtype _)
  have hY : #Y = #X := card_map _
  have hYE : Y ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨e, -, rfl⟩ := mem_map.1 he
    exact mem_edgeFinset.2 e.property
  let T := S.toRight ∪ S.toRight.image Prod.swap
  have hT2 : #T = 2 * #S.toRight := card_symm g' hr
  have left : 2 * #S.toLeft ≤ #X * (#X - 1) := by
    rw [← card_symm g hl, Nat.mul_sub_one, ← offDiag_card]
    have key : ∀ q ∈ S.toLeft, q.1 ∈ X ∧ q.2 ∈ X ∧ q.1 ≠ q.2 := by
      intro q hq
      have hne : q.1 ≠ q.2 := fun h ↦ (hl q hq).ne (congrArg g h)
      refine ⟨in_hits.2 ⟨mem_univ _, _, mem_toLeft.1 hq, ?_⟩,
        in_hits.2 ⟨mem_univ _, _, mem_toLeft.1 hq, ?_⟩, hne⟩
      · simp [row, hne.symm]
      · simp [row, hne]
    refine card_le_card (union_subset (fun q hq ↦ ?_) fun q hq ↦ ?_)
    · obtain ⟨h₁, h₂, h₃⟩ := key q hq
      exact mem_offDiag.2 ⟨h₁, h₂, h₃⟩
    · obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
      obtain ⟨h₁, h₂, h₃⟩ := key q' hq'
      exact mem_offDiag.2 ⟨h₂, h₁, h₃.symm⟩
  have right : ∀ q ∈ S.toRight, q.1 ≠ q.2 ∧ ∀ e ∈ G.edgeSet, e ∉ Y → (q.1 ∈ e ↔ q.2 ∈ e) := by
    intro q hq
    refine ⟨fun h ↦ (hr q hq).ne (congrArg g' h), fun e he hn ↦ ?_⟩
    by_contra hne
    refine hn (mem_map.2 ⟨⟨e, he⟩, in_hits.2 ⟨mem_univ _, _, mem_toRight.1 hq, ?_⟩, rfl⟩)
    by_cases h₁ : q.1 ∈ e <;> by_cases h₂ : q.2 ∈ e <;> simp_all [row]
  have hT : ∀ q ∈ T, q.1 ≠ q.2 ∧ q.swap ∈ T ∧ ∀ e ∈ G.edgeSet, e ∉ Y → (q.1 ∈ e ↔ q.2 ∈ e) := by
    intro q hq
    rcases mem_union.1 hq with h | h
    · exact ⟨(right q h).1, mem_union_right _ (mem_image_of_mem _ h), (right q h).2⟩
    · obtain ⟨q', h', rfl⟩ := mem_image.1 h
      exact ⟨(right q' h').1.symm, mem_union_left _ (by simpa using h'),
        fun e he hn ↦ ((right q' h').2 e he hn).symm⟩
  have size : #S = #S.toLeft + #S.toRight := card_toLeft_add_card_toRight.symm
  have edges : Fintype.card V ≤ #G.edgeFinset + 1 := by
    obtain ⟨r⟩ := hG.nonempty
    obtain ⟨p, hp⟩ := exists_parent hG r
    have := card_le_of_parent hp (Y := univ.erase r) (X := G.edgeFinset) fun v hv ↦
      ⟨ne_of_mem_erase hv, mem_edgeFinset.2 (hp v (ne_of_mem_erase hv)).1⟩
    rw [card_erase_of_mem (mem_univ _), card_univ] at this
    omega
  change 2 * #S ≤ c * #X
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N + 2 := ⟨Fintype.card V - 2, by omega⟩
  have expand : c * #X + #X = #X * (#G.edgeFinset + k) := by rw [← hc]; ring
  have square : #X * (#X - 1) + #X = #X * #X := by
    rcases #X with _ | n
    · rfl
    · simp only [Nat.add_sub_cancel]; ring
  rcases Nat.eq_zero_or_pos #X with h0 | h0
  · have hY0 : Y = ∅ := card_eq_zero.1 (hY.trans h0)
    have : T = ∅ := eq_empty_of_forall_notMem fun q hq ↦
      pairs_empty hG hV (hT q hq).1 fun e he ↦ (hT q hq).2.2 e he (by simp [hY0])
    rw [this, card_empty] at hT2
    rw [h0] at left ⊢
    omega
  by_cases hX : ∃ e ∈ G.edgeSet, e ∉ Y
  · obtain ⟨w, p, h₁, h₂⟩ := pairs_count hG hX hT
    have lt : #X + 1 ≤ #G.edgeFinset := by
      obtain ⟨e, he, hn⟩ := hX
      rw [← hY]
      exact card_lt_card ⟨hYE, fun h ↦ hn (h (mem_edgeFinset.2 he))⟩
    rw [hN] at h₂ hk edges
    rw [hY] at h₂
    have := pairs_bound (N := N) (m := #G.edgeFinset) (k := k) (x := #X) (w := w) (p := p)
      hk h0 lt (by
        rcases h₂ with ⟨a, b, c⟩ | h
        · exact Or.inl ⟨a, b, by omega⟩
        · exact Or.inr h)
    omega
  · have all : #X = #G.edgeFinset := by
      rw [← hY, subset_antisymm hYE fun e he ↦ by_contra fun hn ↦ hX ⟨e, mem_edgeFinset.1 he, hn⟩]
    have hT' : #T ≤ Fintype.card V * (Fintype.card V - 1) := by
      rw [Nat.mul_sub_one, ← card_univ, ← offDiag_card]
      exact card_le_card fun q hq ↦ mem_offDiag.2 ⟨mem_univ _, mem_univ _, (hT q hq).1⟩
    rw [all] at left expand square ⊢
    have : #G.edgeFinset * (#G.edgeFinset + k) =
        #G.edgeFinset * #G.edgeFinset + k * #G.edgeFinset := by ring
    omega

/-- Let `G` be a connected graph with `n ≥ 3` vertices and `m` edges, and let `k * m ≥ n * (n - 1)`.
If every edge has a list of at least `m + k` real numbers, then one can choose different labels
from the lists such that the sums `b v + ∑ x e` over the edges at `v` are all different. -/
theorem exists_list_antimagic [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) (k : ℕ)
    (hk : Fintype.card V * (Fintype.card V - 1) ≤ k * #G.edgeFinset)
    (L : Sym2 V → Finset ℝ) (hL : ∀ e ∈ G.edgeSet, #G.edgeFinset + k ≤ #(L e)) (b : V → ℝ) :
    ∃ x : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, x e ∈ L e) ∧ Set.InjOn x G.edgeSet ∧
      Function.Injective fun v ↦ b v + ∑ e ∈ G.incidenceFinset v, x e := by
  classical
  have pos : 0 < #G.edgeFinset + k := by
    rcases Nat.eq_zero_or_pos (#G.edgeFinset + k) with h | h
    · obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.1 h
      rw [h₁, Nat.mul_zero] at hk
      have : 0 < Fintype.card V * (Fintype.card V - 1) := Nat.mul_pos (by omega) (by omega)
      omega
    · exact h
  obtain ⟨c, hc⟩ : ∃ c, c + 1 = #G.edgeFinset + k := ⟨_, Nat.succ_pred_eq_of_pos pos⟩
  let g : G.edgeSet → ℕ := fun e ↦ Fintype.equivFin _ e
  let g' : V → ℕ := fun v ↦ Fintype.equivFin _ v
  have hg : Function.Injective g := Fin.val_injective.comp (Equiv.injective _)
  have hg' : Function.Injective g' := Fin.val_injective.comp (Equiv.injective _)
  let R : Finset ((G.edgeSet × G.edgeSet) ⊕ (V × V)) :=
    disjSum {q | g q.1 < g q.2} {q | g' q.1 < g' q.2}
  obtain ⟨y, hy, hz⟩ := exists_choice (row G) (Sum.elim 0 fun q ↦ b q.1 - b q.2) R c
    (fun S hS ↦ row_expands hG hV (by convert hk) (by convert hc) g g' S
      (fun q hq ↦ by simpa [R] using hS (mem_toLeft.1 hq))
      (fun q hq ↦ by simpa [R] using hS (mem_toRight.1 hq)))
    (fun e ↦ L e) fun e ↦ by have := hL e e.property; omega
  let x (e : Sym2 V) : ℝ := if h : e ∈ G.edgeSet then y ⟨e, h⟩ else 0
  have hx (e : G.edgeSet) : x e = y e := dite_eq_left e.property
  have hs (v : V) :
      ∑ e ∈ G.incidenceFinset v, x e = ∑ e : G.edgeSet, if v ∈ e.val then y e else 0 := by
    rw [incidenceFinset_eq_filter, sum_filter, sum_subtype G.edgeFinset fun _ ↦ mem_edgeFinset]
    exact sum_congr rfl fun e _ ↦ by rw [hx]
  have edge (e f : G.edgeSet) (h : g e < g f) : y e ≠ y f := by
    have := hz (Sum.inl (e, f)) (by simpa [R] using h)
    simp only [row, Sum.elim_inl, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
      sum_ite_eq, mem_univ, ite_true, Pi.zero_apply, add_zero] at this
    exact sub_ne_zero.1 this
  have vertex (u v : V) (h : g' u < g' v) :
      b u + ∑ e ∈ G.incidenceFinset u, x e ≠ b v + ∑ e ∈ G.incidenceFinset v, x e := by
    have := hz (Sum.inr (u, v)) (by simpa [R] using h)
    simp only [row, Sum.elim_inr, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib] at this
    rw [hs, hs]
    intro he
    apply this
    linear_combination he
  refine ⟨x, fun e he ↦ ?_, fun e he f hf h ↦ ?_, fun u v h ↦ ?_⟩
  · rw [hx ⟨e, he⟩]
    exact hy ⟨e, he⟩
  · rw [hx ⟨e, he⟩, hx ⟨f, hf⟩] at h
    by_contra hne
    have hne : (⟨e, he⟩ : G.edgeSet) ≠ ⟨f, hf⟩ := fun h ↦ hne (congrArg Subtype.val h)
    rcases lt_or_gt_of_ne (hg.ne hne) with h' | h'
    · exact edge _ _ h' h
    · exact edge _ _ h' h.symm
  · by_contra hne
    rcases lt_or_gt_of_ne (hg'.ne hne) with h' | h'
    · exact vertex _ _ h' h
    · exact vertex _ _ h' h.symm

/-- The labels can be chosen from `{1, ..., m + k}`. For a tree with `n` vertices, `k = n` works. -/
theorem exists_vertexSum_injective [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hV : 3 ≤ Fintype.card V) (k : ℕ)
    (hk : Fintype.card V * (Fintype.card V - 1) ≤ k * #G.edgeFinset) :
    ∃ ℓ : Sym2 V → ℕ, Set.MapsTo ℓ G.edgeSet (Set.Icc 1 (#G.edgeFinset + k)) ∧
      Set.InjOn ℓ G.edgeSet ∧ Function.Injective (vertexSum G ℓ) := by
  classical
  obtain ⟨x, hx, hi, hs⟩ := exists_list_antimagic G hG hV k hk
    (fun _ ↦ (Icc 1 (#G.edgeFinset + k)).map Nat.castEmbedding) (by simp) 0
  have hn (e) (he : e ∈ G.edgeSet) : ∃ a ∈ Icc 1 (#G.edgeFinset + k), (a : ℝ) = x e := by
    simpa only [mem_map, Nat.castEmbedding_apply] using hx e he
  choose! ℓ hℓ hcast using hn
  refine ⟨ℓ, fun e he ↦ mem_Icc.1 (hℓ e he), fun e he f hf h ↦ hi he hf ?_, fun u v h ↦ hs ?_⟩
  · rw [← hcast e he, ← hcast f hf, h]
  · have cast (v : V) : ∑ e ∈ G.incidenceFinset v, x e = vertexSum G ℓ v := by
      rw [vertexSum, Nat.cast_sum]
      exact sum_congr rfl fun e he ↦
        (hcast e (G.incidenceSet_subset v (mem_incidenceFinset.1 he))).symm
    simp only [Pi.zero_apply, zero_add, cast, h]

end Lists

end LittleGrasshopper
