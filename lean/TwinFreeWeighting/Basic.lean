/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.Basic
import TwoWeight.BoundedDegreeProb
import TwoWeight.BoundedDegreeRank

/-!
# Two weights suffice for twin-free hypergraphs: statements and common definitions

The three theorems of Note 0013 are stated as `TwoWeights`, `BoundedLists` and
`PolynomialDegrees`.

In the proofs, a hypergraph is a family `F : E → Finset V`. Every edge `f` has two possible labels
`a f < b f`, and a labeling is a function `ω : E → Bool` (`Bounded.lab`). A *test* is a set `U` of
vertices, and it fails under `ω` if `Mono F a b c U ω`: all vertex sums on `U` are equal. Its
*support* is `Bounded.sep F U`, the set of edges that contain some but not all vertices of `U`,
and `Bounded.rk F U` is the rank of its difference matrix.
-/

noncomputable section

open Finset

namespace LittleGrasshopper.TwinFreeWeighting

open Hypergraph123 TwoWeight TwoWeight.Bounded

/-! ### Statements -/

/-- **Theorem 1** (Conjecture 12 of Kalkowski, Karoński and Pfender). For all large enough `r`,
the labels `{1, 2}` suffice for a twin-free `r`-uniform hypergraph. -/
def TwoWeights : Prop :=
  ∃ R : ℕ, ∀ r ≥ R, ∀ (α : Type) [Fintype α] (H : Hypergraph α),
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e = 1 ∨ x e = 2) ∧ IsWeakWeighting H x

/-- **Theorem 2.** For all large enough `r`, depending on `C` and `δ`, any lists of two real
numbers in `[1, C]` at distance at least `δ` suffice for a twin-free `r`-uniform hypergraph. -/
def BoundedLists : Prop :=
  ∀ C δ : ℝ, 1 < C → 0 < δ → ∃ R : ℕ, ∀ r ≥ R, ∀ (α : Type) [Fintype α] (H : Hypergraph α),
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H →
    ∀ a b : H.edgeSet → ℝ, (∀ e, 1 ≤ a e ∧ a e + δ ≤ b e ∧ b e ≤ C) →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e = a e ∨ x e = b e) ∧ IsWeakWeighting H x

/-- **Theorem 3.** For all large enough `r`, depending on `D`, any lists of two real numbers and
any vertex offsets are fine for a twin-free `r`-uniform hypergraph of maximum degree at most
`r ^ D`. -/
def PolynomialDegrees : Prop :=
  ∀ D : ℕ, ∃ R : ℕ, ∀ r ≥ R, ∀ (α : Type) [Fintype α] (H : Hypergraph α),
    (∀ e ∈ H.edgeSet, e.ncard = r) → TwinFree H → (∀ v, degree H v ≤ r ^ D) →
    ∀ (L : H.edgeSet → Finset ℝ) (b : α → ℝ), (∀ e, #(L e) = 2) →
      ∃ x : H.edgeSet → ℝ, (∀ e, x e ∈ L e) ∧
        ∀ e ∈ H.edgeSet, ∃ u ∈ e, ∃ v ∈ e, b u + color H x u ≠ b v + color H x v

/-! ### Edges at a vertex -/

variable {V E : Type} [DecidableEq V] [Fintype E] [DecidableEq E] (F : E → Finset V)

/-- The edges that contain `v`. -/
def inc (v : V) : Finset E := univ.filter (v ∈ F ·)

/-- The edges that contain exactly one of `u` and `v`. -/
def diff (u v : V) : Finset E := univ.filter fun f ↦ ¬(u ∈ F f ↔ v ∈ F f)

variable {F}

omit [DecidableEq E] in
@[simp] theorem mem_inc {v : V} {f : E} : f ∈ inc F v ↔ v ∈ F f := by simp [inc]

omit [DecidableEq E] in
@[simp] theorem mem_diff {u v : V} {f : E} : f ∈ diff F u v ↔ ¬(u ∈ F f ↔ v ∈ F f) := by
  simp [diff]

omit [DecidableEq E] in
theorem diff_comm (u v : V) : diff F u v = diff F v u := by
  ext; simp only [mem_diff]; tauto

theorem diff_subset_union (u v w : V) : diff F u w ⊆ diff F u v ∪ diff F v w := by
  intro f; simp only [mem_union, mem_diff]; tauto

omit [DecidableEq E] in
theorem card_diff_triangle (u v w : V) :
    #(diff F u w) ≤ #(diff F u v) + #(diff F v w) := by
  classical
  exact (card_le_card (diff_subset_union u v w)).trans (card_union_le _ _)

omit [DecidableEq E] in
theorem mem_sep {U : Finset V} {f : E} :
    f ∈ sep F U ↔ ∃ u ∈ U, ∃ v ∈ U, u ∈ F f ∧ v ∉ F f := by simp [sep]

omit [DecidableEq E] in
theorem diff_subset_sep {U : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∈ U) :
    diff F u v ⊆ sep F U := by
  intro f hf
  rw [mem_diff] at hf
  rw [mem_sep]
  by_cases h : u ∈ F f
  · exact ⟨u, hu, v, hv, h, fun h' ↦ hf ⟨fun _ ↦ h', fun _ ↦ h⟩⟩
  · exact ⟨v, hv, u, hu, by tauto, h⟩

/-! ### Tests -/

variable (F)

/-- The sum at `v`, with an offset. -/
def vsum (a b : E → ℝ) (c : V → ℝ) (ω : E → Bool) (v : V) : ℝ :=
  c v + ∑ f ∈ inc F v, lab a b ω f

/-- The test `U` fails under `ω`: all sums on `U` are equal. -/
def Mono (a b : E → ℝ) (c : V → ℝ) (U : Finset V) (ω : E → Bool) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, vsum F a b c ω u = vsum F a b c ω v

/-- The bad event of the test `U` when we choose the labels on `D`, keep the labels `ω₀` outside
`D ∪ Q`, and leave the edges of `Q` undecided: some labeling of `Q` makes the test fail. -/
def bad (a b : E → ℝ) (c : V → ℝ) (D Q : Finset E) (ω₀ : E → Bool) (U : Finset V) :
    Finset (E → Bool) := by
  classical exact univ.filter fun ω ↦ ∃ ω' : E → Bool, (∀ f ∈ D, ω' f = ω f) ∧
    (∀ f, f ∉ D → f ∉ Q → ω' f = ω₀ f) ∧ Mono F a b c U ω'

/-- `M` independent blocks of repeated columns in the difference matrix of `U`: for the edges `f`
of the block `B m`, the differences between the rows of `v i` and `v₀` are `A i m`, where the
matrix `A` is invertible. Every block has at least `h` edges. -/
structure BlockTest (U : Finset V) (M h : ℕ) where
  /-- The base vertex. -/
  v₀ : V
  /-- The other vertices. -/
  v : Fin M → V
  /-- The blocks. -/
  B : Fin M → Finset E
  /-- The matrix of the block columns. -/
  A : Matrix (Fin M) (Fin M) ℤ
  mem₀ : v₀ ∈ U
  mem : ∀ i, v i ∈ U
  det_ne : A.det ≠ 0
  card_le : ∀ m, h ≤ #(B m)
  entry : ∀ i m, ∀ f ∈ B m, A i m =
    (if v i ∈ F f then 1 else 0) - (if v₀ ∈ F f then 1 else 0)

variable {F}

theorem mem_bad {a b : E → ℝ} {c : V → ℝ} {D Q : Finset E} {ω₀ : E → Bool} {U : Finset V}
    {ω : E → Bool} : ω ∈ bad F a b c D Q ω₀ U ↔ ∃ ω' : E → Bool, (∀ f ∈ D, ω' f = ω f) ∧
      (∀ f, f ∉ D → f ∉ Q → ω' f = ω₀ f) ∧ Mono F a b c U ω' := by
  simp [bad]

omit [DecidableEq E] in
/-- A smaller test is easier to fail. -/
theorem Mono.anti {a b : E → ℝ} {c : V → ℝ} {U U' : Finset V} {ω : E → Bool}
    (h : Mono F a b c U ω) (hU : U' ⊆ U) : Mono F a b c U' ω :=
  fun u hu v hv ↦ h u (hU hu) v (hU hv)

omit [DecidableEq E] in
/-- The difference of two sums, in terms of the difference matrix of `U`. -/
theorem vsum_sub (a b : E → ℝ) (c : V → ℝ) (ω : E → Bool) {U : Finset V} {u v : V}
    (hu : u ∈ U) (hv : v ∈ U) : vsum F a b c ω u - vsum F a b c ω v =
      c u - c v + ∑ f, lab a b ω f * col F U f (u, v) := by
  rw [← sub_incidentSum U _ hu hv]
  simp only [vsum, incidentSum, inc, sum_filter]
  ring

omit [DecidableEq E] in
/-- Failure of a test only depends on the labels in its support. -/
theorem mono_congr {a b : E → ℝ} {c : V → ℝ} {U : Finset V} {ω ω' : E → Bool}
    (h : ∀ f ∈ sep F U, ω f = ω' f) : Mono F a b c U ω ↔ Mono F a b c U ω' := by
  classical
  refine forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ ?_
  rw [← sub_eq_zero, vsum_sub a b c ω hu hv, ← sub_eq_zero (a := vsum F a b c ω' u),
    vsum_sub a b c ω' hu hv]
  rw [sum_congr rfl fun f _ ↦ ?_]
  by_cases hf : f ∈ sep F U
  · simp only [lab, h f hf]
  · simp [col_eq_zero_of_notMem_sep hf]

/-- The bad event of a test only depends on the labels in its support, and in `D`. -/
theorem bad_congr {a b : E → ℝ} {c : V → ℝ} {D Q : Finset E} {ω₀ : E → Bool} {U : Finset V}
    {ω₁ ω₂ : E → Bool} (h : ∀ f ∈ sep F U ∩ D, ω₁ f = ω₂ f) :
    ω₁ ∈ bad F a b c D Q ω₀ U ↔ ω₂ ∈ bad F a b c D Q ω₀ U := by
  have key : ∀ ω₁ ω₂ : E → Bool, (∀ f ∈ sep F U ∩ D, ω₁ f = ω₂ f) →
      ω₁ ∈ bad F a b c D Q ω₀ U → ω₂ ∈ bad F a b c D Q ω₀ U := by
    intro ω₁ ω₂ h h₁
    obtain ⟨ω', hD, hQ, hm⟩ := mem_bad.mp h₁
    refine mem_bad.mpr ⟨fun f ↦ if f ∈ D then ω₂ f else ω' f, fun f hf ↦ by simp [hf],
      fun f hf hf' ↦ by simp [hf, hQ f hf hf'], (mono_congr fun f hf ↦ ?_).mp hm⟩
    by_cases hfD : f ∈ D
    · simp only [hfD, ite_true]
      rw [hD f hfD, h f (mem_inter.mpr ⟨hf, hfD⟩)]
    · simp [hfD]
  exact ⟨key _ _ h, key _ _ fun f hf ↦ (h f hf).symm⟩

/-- A labeling outside the bad event passes the test however `Q` is labeled. -/
theorem not_mono_of_notMem_bad {a b : E → ℝ} {c : V → ℝ} {D Q : Finset E} {ω₀ : E → Bool}
    {U : Finset V} {ω ω' : E → Bool} (h : ω ∉ bad F a b c D Q ω₀ U) (hD : ∀ f ∈ D, ω' f = ω f)
    (hQ : ∀ f, f ∉ D → f ∉ Q → ω' f = ω₀ f) : ¬ Mono F a b c U ω' :=
  fun hm ↦ h (mem_bad.mpr ⟨ω', hD, hQ, hm⟩)

omit [Fintype E] [DecidableEq E] in
/-- Different blocks are disjoint. -/
theorem BlockTest.disjoint {U : Finset V} {M h : ℕ} (T : BlockTest F U M h) {i j : Fin M}
    (hij : i ≠ j) : Disjoint (T.B i) (T.B j) := by
  rw [disjoint_left]
  intro f hi hj
  refine T.det_ne (Matrix.det_zero_of_column_eq hij fun k ↦ ?_)
  rw [T.entry k i f hi, T.entry k j f hj]

omit [DecidableEq E] in
/-- Every edge in a block belongs to the support. -/
theorem BlockTest.subset_sep {U : Finset V} {M h : ℕ} (T : BlockTest F U M h) (m : Fin M) :
    T.B m ⊆ sep F U := by
  classical
  intro f hf
  by_contra hs
  refine T.det_ne (Matrix.det_eq_zero_of_column_eq_zero m fun i ↦ ?_)
  rw [T.entry i m f hf]
  rw [mem_sep] at hs
  push Not at hs
  by_cases h₁ : T.v i ∈ F f <;> by_cases h₂ : T.v₀ ∈ F f <;> simp only [h₁, h₂, ite_true, ite_false]
  · rfl
  · exact absurd (hs _ (T.mem i) _ T.mem₀ h₁) h₂
  · exact absurd (hs _ T.mem₀ _ (T.mem i) h₂) h₁
  · rfl

/-- The vertices of `U` have degrees between `t` and `C t`, and any two of them have few common
edges. -/
structure Separated (F : E → Finset V) (U : Finset V) (M C t : ℕ) : Prop where
  card : #U = M + 1
  le_inc : ∀ u ∈ U, t ≤ #(inc F u)
  inc_le : ∀ u ∈ U, #(inc F u) ≤ C * t
  common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → 100 * M * #(inc F u ∩ inc F v) ≤ t

/-- The edges of `v` that contain no other vertex of `U`. -/
def priv (F : E → Finset V) (U : Finset V) (v : V) : Finset E :=
  (inc F v).filter fun f ↦ ∀ u ∈ U, u ≠ v → u ∉ F f

/-- Up to a factor of `4` and an error of `e`, the set `R` has density `1 / P` on `X`. -/
def Spread (R X : Finset E) (P e : ℕ) : Prop :=
  P * #(X ∩ R) ≤ 4 * #X + P * e ∧ #X ≤ 4 * P * #(X ∩ R) + P * e

/-! ### Powers of `n` -/

/-- A constant times a power of `n` is at most a larger power. -/
theorem mul_pow_le {c n i j : ℕ} (hc : c ≤ n) (hij : i < j) : c * n ^ i ≤ n ^ j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : c = 0 := by omega
    simp
  calc c * n ^ i ≤ n * n ^ i := Nat.mul_le_mul_right _ hc
    _ = n ^ (i + 1) := (pow_succ' n i).symm
    _ ≤ n ^ j := Nat.pow_le_pow_right hn hij

/-- Linear functions of `m` are at most `2 ^ m` for large `m`. -/
theorem exists_linear_le (c d : ℕ) : ∃ m₀, ∀ m ≥ m₀, c * m + d ≤ 2 ^ m := by
  refine ⟨2 * (c + d) + 4, fun m hm ↦ ?_⟩
  have h1 : m * m ≤ 2 ^ m := by
    have : 4 ≤ m := by omega
    clear hm
    induction m, this using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; nlinarith
  nlinarith

end LittleGrasshopper.TwinFreeWeighting
