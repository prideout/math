/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# How Many Jones Derivatives Detect the Unknot?

Formalization of Note 0009. Links are closed braids up to Markov equivalence, and the
HOMFLY-PT and Jones polynomials are characterized by the skein relation
`v⁻¹ P₊ - v P₋ = z P₀` and `P(unknot) = 1`.

1. **Statements:** `JonesIffHomflyOnFourBraids` (Theorem 2) and
   `TenthRootWritheResidues` (Theorem 3).
2. **Lemma 1:** `IsHeckeTrace.eq_zero` reduces any cyclically invariant function on
   four-braid words that satisfies the braid and quadratic relations to its values on the
   eight increasing subwords of `σ₁σ₂σ₃`. Consequences: skein invariants are unique on four
   strands (`IsSkeinInvariant.unique_four`), the Jones trace formula (2) (`jones_trace`),
   and the Morton–Franks–Williams bound (`mfw`).
3. **Unitarity:** Squier's form is preserved by the Burau matrices and positive definite
   when `|1 + t|² > 2`, so their eigenvalues lie on the unit circle (`spectrum_three`,
   `spectrum_two`). Lemma 2 is `disc_nonpos`.
4. **Writhe bound:** `abs_writhe_lt` shows `|w| < 17` for every four-braid knot with
   trivial Jones polynomial, by evaluating at `x = exp(2πi / 3w)`.
5. **Theorem 2 from Theorem 3:** `jonesIffHomflyOnFourBraids_of` combines the writhe bound,
   the residues of Theorem 3, and the four specializations `v² = x^{±2}, x^{±4}`.

Theorem 3 (the arithmetic of `ℤ[ζ₅]` modulo `1 - ζ₅`) is proved in the modules
`FourBraid.Cyclo` through `FourBraid.Cases`, and the module `FourBraid` puts the two together.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

section Statement

open LaurentPolynomial

/-- A braid word on `n + 1` strands. The entry `(i, true)` is the Artin generator that
crosses strands `i + 1` and `i + 2` positively, and `(i, false)` is its inverse. By
Alexander's theorem, every oriented link in `S³` is the closure of some braid. -/
abbrev Braid := Σ n : ℕ, List (Fin n × Bool)

/-- The trivial braid on one strand, whose closure is the unknot. -/
def unknot : Braid := ⟨0, []⟩

/-- Add a free strand to the right of a braid word. -/
def addStrand {n : ℕ} (w : List (Fin n × Bool)) : List (Fin (n + 1) × Bool) :=
  w.map fun g ↦ (g.1.castSucc, g.2)

/-- The permutation of strands induced by a braid word. -/
def braidPerm : (b : Braid) → Equiv.Perm (Fin (b.1 + 1))
  | ⟨_, w⟩ => (w.map fun (i, _) ↦ Equiv.swap i.castSucc i.succ).prod

/-- A closed braid is a knot (a single component) iff its induced permutation
acts transitively on the strands. -/
def IsKnot (b : Braid) : Prop :=
  ∀ i j : Fin (b.1 + 1), ∃ k : ℕ, (braidPerm b ^ k) i = j

/-- Elementary braid and Markov moves on braid words. By Markov's theorem,
their equivalence closure is ambient isotopy of oriented links in `S³`. -/
inductive MarkovStep : Braid → Braid → Prop
  | cancel {n : ℕ} (w₁ w₂ : List (Fin n × Bool)) (i : Fin n) (s : Bool) :
      MarkovStep ⟨n, w₁ ++ (i, s) :: (i, !s) :: w₂⟩ ⟨n, w₁ ++ w₂⟩
  | commute {n : ℕ} (w₁ w₂ : List (Fin n × Bool)) (i j : Fin n) (s₁ s₂ : Bool)
      (h : i.val + 1 < j.val) :
      MarkovStep ⟨n, w₁ ++ (i, s₁) :: (j, s₂) :: w₂⟩
        ⟨n, w₁ ++ (j, s₂) :: (i, s₁) :: w₂⟩
  | braid {n : ℕ} (w₁ w₂ : List (Fin n × Bool)) (i j : Fin n)
      (h : j.val = i.val + 1) :
      MarkovStep ⟨n, w₁ ++ (i, true) :: (j, true) :: (i, true) :: w₂⟩
        ⟨n, w₁ ++ (j, true) :: (i, true) :: (j, true) :: w₂⟩
  | conjugate {n : ℕ} (g : Fin n × Bool) (w : List (Fin n × Bool)) :
      MarkovStep ⟨n, g :: w⟩ ⟨n, w ++ [g]⟩
  | stabilize {n : ℕ} (w : List (Fin n × Bool)) (s : Bool) :
      MarkovStep ⟨n, w⟩ ⟨n + 1, addStrand w ++ [(Fin.last n, s)]⟩

/-- Ambient isotopy of oriented closed braids via Markov's theorem. -/
def MarkovEquiv : Braid → Braid → Prop :=
  Relation.EqvGen MarkovStep

/-- The writhe of a braid word: the sum of the exponents of its generators. -/
def writhe (b : Braid) : ℤ :=
  (b.2.map fun g ↦ if g.2 then (1 : ℤ) else -1).sum

/-- A link invariant of closed braids with values in `R` that equals `1` on the unknot
and satisfies the oriented skein relation `v⁻¹ P₊ - v P₋ = z P₀`, where the three
closed braids agree except at one crossing. -/
structure IsSkeinInvariant {R : Type*} [CommRing R] (v : Rˣ) (z : R) (P : Braid → R) :
    Prop where
  markov : ∀ b c, MarkovEquiv b c → P b = P c
  unknot : P unknot = 1
  skein : ∀ (n : ℕ) (w₁ w₂ : List (Fin n × Bool)) (i : Fin n),
    ((v⁻¹ : Rˣ) : R) * P ⟨n, w₁ ++ (i, true) :: w₂⟩ - v * P ⟨n, w₁ ++ (i, false) :: w₂⟩ =
      z * P ⟨n, w₁ ++ w₂⟩

/-- `ℤ[v^±1, z^±1]`, as Laurent polynomials in `v` with coefficients in `ℤ[z^±1]`. -/
abbrev Homfly := LaurentPolynomial (LaurentPolynomial ℤ)

/-- The variable `v` of the HOMFLY-PT polynomial, a unit of `ℤ[v^±1, z^±1]`. -/
noncomputable def homflyV : Homflyˣ :=
  ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩

/-- The variable `z` of the HOMFLY-PT polynomial. -/
noncomputable def homflyZ : Homfly := C (T 1)

/-- The variable `x = t^{1/2}` of the Jones polynomial, a unit of `ℤ[x^±1]`. -/
noncomputable def jonesX : (LaurentPolynomial ℤ)ˣ :=
  ⟨T 1, T (-1), by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩

/-- `P` is the HOMFLY-PT polynomial `P_L(v, z)`, normalized by `v⁻¹ P₊ - v P₋ = z P₀`.
By the theorem of Freyd–Yetter–Hoste–Lickorish–Millett–Ocneanu and
Przytycki–Traczyk, there is exactly one such function. -/
def IsHomflyPT (P : Braid → Homfly) : Prop :=
  IsSkeinInvariant homflyV homflyZ P

/-- `V` is the Jones polynomial in the variable `x = t^{1/2}`, that is, the
specialization `V_L(t) = P_L(t, x - x⁻¹)` of the HOMFLY-PT polynomial. The skein
relation reads `t⁻¹ V₊ - t V₋ = (x - x⁻¹) V₀`. -/
def IsJones (V : Braid → LaurentPolynomial ℤ) : Prop :=
  IsSkeinInvariant (jonesX ^ 2) (T 1 - T (-1)) V

/-- **Theorem 2.** For a knot of braid index at most four, the Jones polynomial is `1`
if and only if the HOMFLY-PT polynomial is `1`. In that case every four-braid closing
to the knot has writhe `±1` or `±3`. -/
def JonesIffHomflyOnFourBraids : Prop :=
  ∀ (P : Braid → Homfly) (V : Braid → LaurentPolynomial ℤ), IsHomflyPT P → IsJones V →
    ∀ b : Braid, b.1 ≤ 3 → IsKnot b →
      (V b = 1 ↔ P b = 1) ∧ (b.1 = 3 → V b = 1 → writhe b ∈ ({-3, -1, 1, 3} : Set ℤ))

/-- **Theorem 3.** If a four-braid of writhe `w` closes to a knot `K` and
`V_K(ζ) = 1` for a primitive tenth root of unity `ζ = x²`, then `w ≡ ±1, ±3 (mod 20)`. -/
def TenthRootWritheResidues : Prop :=
  ∀ V : Braid → LaurentPolynomial ℤ, IsJones V →
    ∀ b : Braid, b.1 = 3 → IsKnot b →
      ∀ x : ℂˣ, IsPrimitiveRoot ((x : ℂ) ^ 2) 10 → eval₂ (Int.castRingHom ℂ) x (V b) = 1 →
        writhe b % 20 ∈ ({1, 3, 17, 19} : Set ℤ)

end Statement

section BraidFacts

/-- Writhe is additive under concatenation of braid words. -/
theorem writhe_append {n : ℕ} (w₁ w₂ : List (Fin n × Bool)) :
    writhe ⟨n, w₁ ++ w₂⟩ = writhe ⟨n, w₁⟩ + writhe ⟨n, w₂⟩ := by
  simp [writhe, List.map_append, List.sum_append]

theorem writhe_cons {n : ℕ} (g : Fin n × Bool) (w : List (Fin n × Bool)) :
    writhe ⟨n, g :: w⟩ = (if g.2 then 1 else -1) + writhe ⟨n, w⟩ := by
  simp [writhe]

theorem writhe_nil (n : ℕ) : writhe ⟨n, []⟩ = 0 := rfl

/-- The writhe and the length of a braid word have the same parity. -/
theorem even_writhe_sub_length {n : ℕ} (w : List (Fin n × Bool)) :
    Even (writhe ⟨n, w⟩ - w.length) := by
  induction w with
  | nil => simp [writhe_nil]
  | cons g w ih =>
    rw [writhe_cons, List.length_cons]
    obtain ⟨k, hk⟩ := ih
    split_ifs
    · exact ⟨k, by push_cast; linarith⟩
    · exact ⟨k - 1, by push_cast; linarith⟩

theorem sign_braidPerm {n : ℕ} (w : List (Fin n × Bool)) :
    Equiv.Perm.sign (braidPerm ⟨n, w⟩) = (-1) ^ w.length := by
  induction w with
  | nil => simp [braidPerm]
  | cons g w ih =>
    simp only [braidPerm, List.map_cons, List.prod_cons, map_mul] at ih ⊢
    rw [ih, Equiv.Perm.sign_swap Fin.castSucc_lt_succ.ne, List.length_cons, pow_succ']

/-- A permutation acts transitively iff its only invariant nonempty subset is everything. -/
theorem transitive_iff {α : Type*} (σ : Equiv.Perm α) :
    (∀ i j, ∃ k : ℕ, (σ ^ k) i = j) ↔
      ∀ S : Set α, (∀ x ∈ S, σ x ∈ S) → S.Nonempty → ∀ x, x ∈ S := by
  constructor
  · rintro h S hS ⟨i, hi⟩ j
    obtain ⟨k, rfl⟩ := h i j
    induction k with
    | zero => simpa using hi
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hS _ ih
  · intro h i j
    refine h {j | ∃ k : ℕ, (σ ^ k) i = j} ?_ ⟨i, 0, rfl⟩ j
    rintro _ ⟨k, rfl⟩
    exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩

/-- A transitive permutation of at least two points is a full cycle. -/
theorem sign_of_transitive {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (h : ∀ i j, ∃ k : ℕ, (σ ^ k) i = j) : Equiv.Perm.sign σ = -(-1) ^ (m + 2) := by
  have hne : ∀ x, σ x ≠ x := by
    intro x hx
    obtain ⟨k, hk⟩ := h x (x + 1)
    rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx] at hk
    exact (by simp : x ≠ x + 1) hk
  have hc : Equiv.Perm.IsCycle σ := ⟨0, hne 0, fun y _ ↦ by
    obtain ⟨k, hk⟩ := h 0 y
    exact ⟨k, by rw [zpow_natCast]; exact hk⟩⟩
  have hs : Equiv.Perm.support σ = Finset.univ := by
    ext x
    simp [hne x]
  rw [hc.sign, hs, Finset.card_univ, Fintype.card_fin]

/-- A closed four-braid knot has an odd number of crossings, hence odd writhe. -/
theorem odd_length_of_isKnot {w : List (Fin 3 × Bool)} (hk : IsKnot ⟨3, w⟩) :
    Odd w.length := by
  have h := sign_of_transitive (m := 2) _ hk
  rw [sign_braidPerm] at h
  norm_num at h
  exact (neg_one_pow_eq_neg_one_iff_odd (by decide)).mp h

theorem odd_writhe_of_isKnot {w : List (Fin 3 × Bool)} (hk : IsKnot ⟨3, w⟩) :
    Odd (writhe ⟨3, w⟩) := by
  obtain ⟨k, hk'⟩ := odd_length_of_isKnot hk
  obtain ⟨j, hj⟩ := even_writhe_sub_length w
  exact ⟨j + k, by linarith⟩

private theorem braidPerm_addStrand_castSucc {n : ℕ} (w : List (Fin n × Bool))
    (i : Fin (n + 1)) :
    braidPerm ⟨n + 1, addStrand w⟩ i.castSucc = (braidPerm ⟨n, w⟩ i).castSucc := by
  induction w with
  | nil => simp [braidPerm, addStrand]
  | cons g w ih =>
    simp only [braidPerm, addStrand, List.map_cons, List.map_map, List.prod_cons,
      Equiv.Perm.mul_apply] at ih ⊢
    rw [ih, Fin.succ_castSucc, Fin.castSucc_injective _ |>.swap_apply]

private theorem braidPerm_addStrand_last {n : ℕ} (w : List (Fin n × Bool)) :
    braidPerm ⟨n + 1, addStrand w⟩ (Fin.last (n + 1)) = Fin.last (n + 1) := by
  induction w with
  | nil => simp [braidPerm, addStrand]
  | cons g w ih =>
    simp only [braidPerm, addStrand, List.map_cons, List.map_map, List.prod_cons,
      Equiv.Perm.mul_apply] at ih ⊢
    rw [ih, Fin.succ_castSucc]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last _).ne'
      (Fin.castSucc_lt_last _).ne'

/-- Markov stabilization of a knot is a knot. -/
theorem IsKnot.stabilize {n : ℕ} {w : List (Fin n × Bool)} (hk : IsKnot ⟨n, w⟩) (s : Bool) :
    IsKnot ⟨n + 1, addStrand w ++ [(Fin.last n, s)]⟩ := by
  set σ := braidPerm ⟨n, w⟩
  set σ' := braidPerm ⟨n + 1, addStrand w ++ [(Fin.last n, s)]⟩
  have expand : ∀ y, σ' y = braidPerm ⟨n + 1, addStrand w⟩
      (Equiv.swap (Fin.last n).castSucc (Fin.last n).succ y) := by
    intro y
    simp [σ', braidPerm, List.map_append, List.prod_append]
  have h₁ : ∀ i : Fin (n + 1), i ≠ Fin.last n → σ' i.castSucc = (σ i).castSucc := by
    intro i hi
    rw [expand, Equiv.swap_apply_of_ne_of_ne (by simpa using hi)
      (by rw [Fin.succ_last]; exact (Fin.castSucc_lt_last _).ne),
      braidPerm_addStrand_castSucc]
  have h₂ : σ' (Fin.last n).castSucc = Fin.last (n + 1) := by
    rw [expand, Equiv.swap_apply_left, Fin.succ_last, braidPerm_addStrand_last]
  have h₃ : σ' (Fin.last (n + 1)) = (σ (Fin.last n)).castSucc := by
    rw [expand, ← Fin.succ_last, Equiv.swap_apply_right, braidPerm_addStrand_castSucc]
  rw [IsKnot, transitive_iff] at hk ⊢
  intro S' hS' hne
  let S : Set (Fin (n + 1)) := {i | i.castSucc ∈ S'}
  have hS : ∀ i ∈ S, σ i ∈ S := by
    intro i hi
    by_cases h : i = Fin.last n
    · subst h
      have := hS' _ (hS' _ hi)
      rwa [h₂, h₃] at this
    · have := hS' _ hi
      rwa [h₁ i h] at this
  have hSne : S.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    induction y using Fin.lastCases with
    | last => exact ⟨σ (Fin.last n), by have := hS' _ hy; rwa [h₃] at this⟩
    | cast i => exact ⟨i, hy⟩
  intro y
  induction y using Fin.lastCases with
  | last => rw [← h₂]; exact hS' _ (hk S hS hSne _)
  | cast i => exact hk S hS hSne i

end BraidFacts

section Reduction

/-! ### Lemma 1: reduction of four-strand braid words -/

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

/-- The positive braid word with the given generators. -/
def pos (w : List (Fin 3)) : List (Fin 3 × Bool) := w.map (·, true)

/-- The eight increasing subwords of `σ₁σ₂σ₃`. -/
def baseWords : List (List (Fin 3)) := [[], [0], [1], [2], [0, 1], [1, 2], [0, 2], [0, 1, 2]]

/-- The hypotheses of Lemma 1 on a function of four-strand braid words: invariance under
cyclic permutation and under the braid relations, and the quadratic relation
`σᵢ² = c σᵢ + h` inside any word. -/
structure IsHeckeTrace (c h : K) (Φ : List (Fin 3 × Bool) → M) : Prop where
  cancel : ∀ w₁ w₂ i, Φ (w₁ ++ (i, true) :: (i, false) :: w₂) = Φ (w₁ ++ w₂)
  commute : ∀ w₁ w₂ (i j : Fin 3), i.val + 1 < j.val →
    Φ (w₁ ++ (i, true) :: (j, true) :: w₂) = Φ (w₁ ++ (j, true) :: (i, true) :: w₂)
  braid : ∀ w₁ w₂ (i j : Fin 3), j.val = i.val + 1 →
    Φ (w₁ ++ (i, true) :: (j, true) :: (i, true) :: w₂) =
      Φ (w₁ ++ (j, true) :: (i, true) :: (j, true) :: w₂)
  conjugate : ∀ g w, Φ (g :: w) = Φ (w ++ [g])
  quadratic : ∀ w₁ w₂ i, Φ (w₁ ++ (i, true) :: (i, true) :: w₂) =
    c • Φ (w₁ ++ (i, true) :: w₂) + h • Φ (w₁ ++ w₂)

namespace IsHeckeTrace

variable {c h : K} {Φ : List (Fin 3 × Bool) → M}

/-- Negative letters are eliminated with `σᵢ⁻¹ = h⁻¹ (σᵢ - c)`. -/
theorem eq_zero_of_pos (H : IsHeckeTrace c h Φ) (hh : IsUnit h)
    (hpos : ∀ w : List (Fin 3), Φ (pos w) = 0) (w : List (Fin 3 × Bool)) : Φ w = 0 := by
  induction hn : w.countP (fun g ↦ g.2 = false) using Nat.strong_induction_on generalizing w
    with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos'
  · have : w = pos (w.map Prod.fst) := by
      rw [List.countP_eq_zero] at hn
      simp only [pos, List.map_map]
      conv_lhs => rw [← List.map_id w]
      refine List.map_congr_left fun g hg ↦ ?_
      have : g.2 = true := by simpa using hn g hg
      simp [Prod.ext_iff, this]
    rw [this]
    exact hpos _
  · obtain ⟨⟨i, s⟩, hg, hs⟩ := List.countP_pos_iff.mp (hn ▸ hpos')
    simp only [decide_eq_true_eq] at hs
    subst hs
    obtain ⟨u, v, rfl⟩ := List.append_of_mem hg
    have q := H.quadratic u ((i, false) :: v) i
    have c₁ := H.cancel (u ++ [(i, true)]) v i
    have c₂ := H.cancel u v i
    simp only [List.append_assoc, List.singleton_append] at c₁
    rw [c₁, c₂] at q
    simp only [List.countP_append, List.countP_cons] at hn
    have e₁ := ih (n - 1) (by omega) (u ++ (i, true) :: v)
      (by simp only [List.countP_append, List.countP_cons]; simp at hn ⊢; omega)
    have e₂ := ih (n - 1) (by omega) (u ++ v)
      (by simp only [List.countP_append]; simp at hn ⊢; omega)
    rw [e₁, e₂, smul_zero, zero_add, eq_comm] at q
    exact (hh.smul_eq_zero).mp q

/-- The function on positive words. -/
def pw (Φ : List (Fin 3 × Bool) → M) (w : List (Fin 3)) : M := Φ (pos w)

variable (H : IsHeckeTrace c h Φ)
include H

theorem pw_quadratic (u v : List (Fin 3)) (i : Fin 3) :
    pw Φ (u ++ i :: i :: v) = c • pw Φ (u ++ i :: v) + h • pw Φ (u ++ v) := by
  simpa [pw, pos] using H.quadratic (pos u) (pos v) i

theorem pw_commute (u v : List (Fin 3)) (i j : Fin 3) (hij : i.val + 1 < j.val) :
    pw Φ (u ++ i :: j :: v) = pw Φ (u ++ j :: i :: v) := by
  simpa [pw, pos] using H.commute (pos u) (pos v) i j hij

theorem pw_braid (u v : List (Fin 3)) (i j : Fin 3) (hij : j.val = i.val + 1) :
    pw Φ (u ++ i :: j :: i :: v) = pw Φ (u ++ j :: i :: j :: v) := by
  simpa [pw, pos] using H.braid (pos u) (pos v) i j hij

theorem pw_cyclic (u v : List (Fin 3)) : pw Φ (u ++ v) = pw Φ (v ++ u) := by
  induction u generalizing v with
  | nil => simp
  | cons g u ih =>
    have h₁ : pw Φ ((g :: u) ++ v) = pw Φ (u ++ (v ++ [g])) := by
      simpa [pw, pos] using H.conjugate (g, true) (pos (u ++ v))
    rw [h₁, ih]
    simp

/-- Letters that are at least two below `a` commute past it. -/
theorem pw_commute_list (a : Fin 3) (u v Y : List (Fin 3)) (hY : ∀ g ∈ Y, g.val + 1 < a.val) :
    pw Φ (u ++ a :: (Y ++ v)) = pw Φ (u ++ (Y ++ a :: v)) := by
  induction Y generalizing u with
  | nil => simp
  | cons g Y ih =>
    have h₁ := H.pw_commute u (Y ++ v) g a (hY g (by simp))
    have h₂ := ih (u ++ [g]) (fun g' hg' ↦ hY g' (by simp [hg']))
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ ⊢
    rw [← h₁, h₂]

omit H in
private theorem split_first {a : Fin 3} {l : List (Fin 3)} (h : a ∈ l) :
    ∃ s t, l = s ++ a :: t ∧ a ∉ s := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : b = a
    · exact ⟨[], l, by simp [hb], by simp⟩
    · obtain ⟨s, t, rfl, hs⟩ := ih (by simpa [Ne.symm hb] using h)
      exact ⟨b :: s, t, by simp, by simp [hs, Ne.symm hb]⟩

/-- Every letter of `w` is at most `a`. -/
def Below (a : Fin 3) (w : List (Fin 3)) : Prop := ∀ g ∈ w, g ≤ a

/-- The conclusion of the inductive step of Lemma 1 for words in `σ₁, …, σ_{a+1}`: in any
context, it suffices to know the words that contain `σ_{a+1}` at most once. -/
def Reduces (Φ : List (Fin 3 × Bool) → M) (a : Fin 3) : Prop :=
  ∀ u v : List (Fin 3),
    (∀ w', Below a w' → w'.count a ≤ 1 → pw Φ (u ++ (w' ++ v)) = 0) →
      ∀ w, Below a w → pw Φ (u ++ (w ++ v)) = 0

theorem reduces (a : Fin 3) (prev : a.val = 0 ∨ ∃ a' : Fin 3, a'.val + 1 = a.val ∧ Reduces Φ a') :
    Reduces Φ a := by
  intro u v hyp w hw
  induction hm : w.count a using Nat.strong_induction_on generalizing w with
  | _ m ih =>
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · exact hyp w hw (by omega)
  obtain ⟨A, R, rfl, hA⟩ := split_first (List.count_pos_iff.mp (by omega : 0 < w.count a))
  have hR : a ∈ R := by
    rw [← List.count_pos_iff]
    simp [List.count_append, List.count_eq_zero.mpr hA] at hm
    omega
  obtain ⟨X, B, rfl, hX⟩ := split_first hR
  have cnt : (A ++ a :: (X ++ a :: B)).count a = B.count a + 2 := by
    simp [List.count_append, List.count_eq_zero.mpr hA,
      List.count_eq_zero.mpr hX]
  have hBA : Below a A := fun g hg ↦ hw g (by simp [hg])
  have hBB : Below a B := fun g hg ↦ hw g (by simp [hg])
  have hXlt : ∀ g ∈ X, g.val < a.val := fun g hg ↦
    lt_of_le_of_ne (hw g (by simp [hg])) (fun e ↦ hX (Fin.ext e ▸ hg))
  -- Any word with fewer copies of `a` vanishes.
  have fewer : ∀ w', Below a w' → w'.count a < m → pw Φ (u ++ (w' ++ v)) = 0 :=
    fun w' hw' hc ↦ ih _ hc w' hw' rfl
  have cA : A.count a = 0 := List.count_eq_zero.mpr hA
  rcases prev with h0 | ⟨a', ha', hprev⟩
  · -- No letter lies below `σ₁`, so the two copies are adjacent.
    have hX0 : X = [] := by
      cases X with
      | nil => rfl
      | cons g _ => exact absurd (hXlt g (by simp)) (by omega)
    subst hX0
    have q := H.pw_quadratic (u ++ A) (B ++ v) a
    have e₁ := fewer (A ++ a :: B) (by
      intro g hg; simp only [List.mem_append, List.mem_cons] at hg
      rcases hg with hg | rfl | hg <;> [exact hBA g hg; exact le_rfl; exact hBB g hg])
      (by simp [List.count_append, cA]; omega)
    have e₂ := fewer (A ++ B) (by
      intro g hg
      simp only [List.mem_append] at hg
      rcases hg with hg | hg <;> [exact hBA g hg; exact hBB g hg])
      (by simp [List.count_append, cA]; omega)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at q e₁ e₂ ⊢
    rw [q, e₁, e₂, smul_zero, smul_zero, add_zero]
  · -- Reduce the subword between the two copies of `a` to one with `a'` at most once.
    have key := hprev (u ++ A ++ [a]) (a :: B ++ v) ?_ X
      (fun g hg ↦ Fin.le_def.mpr (by have := hXlt g hg; omega))
    · simpa [List.append_assoc] using key
    intro X' hX' hc
    have hX'lt : ∀ g ∈ X', g.val ≤ a'.val := fun g hg ↦ hX' g hg
    have cX' : X'.count a = 0 := List.count_eq_zero.mpr fun hm' ↦ by
      have := hX'lt a hm'; omega
    rcases Nat.lt_or_ge (X'.count a') 1 with h0 | h1
    · -- `X'` lies below `a'`: commute it past `a`, then apply the quadratic relation.
      have hY : ∀ g ∈ X', g.val + 1 < a.val := fun g hg ↦ by
        have := hX'lt g hg
        have hne : g ≠ a' := fun e ↦ by
          rw [e] at hg; exact absurd (List.count_pos_iff.mpr hg) (by omega)
        have : g.val ≠ a'.val := fun e ↦ hne (Fin.ext e)
        omega
      have c₁ := H.pw_commute_list a (u ++ A) (a :: (B ++ v)) X' hY
      have q := H.pw_quadratic (u ++ A ++ X') (B ++ v) a
      have e₁ := fewer (A ++ X' ++ a :: B) (by
        intro g hg; simp only [List.mem_append, List.mem_cons, or_assoc] at hg
        rcases hg with hg | hg | rfl | hg
        · exact hBA g hg
        · exact Fin.le_def.mpr (by have := hX'lt g hg; omega)
        · exact le_rfl
        · exact hBB g hg)
        (by simp [List.count_append, cA, cX']; omega)
      have e₂ := fewer (A ++ X' ++ B) (by
        intro g hg; simp only [List.mem_append, or_assoc] at hg
        rcases hg with hg | hg | hg
        · exact hBA g hg
        · exact Fin.le_def.mpr (by have := hX'lt g hg; omega)
        · exact hBB g hg)
        (by simp [List.count_append, cA, cX']; omega)
      simp only [List.append_assoc, List.cons_append,
        List.nil_append] at c₁ q e₁ e₂ ⊢
      rw [c₁, q, e₁, e₂, smul_zero, smul_zero, add_zero]
    · -- `X' = Y a' Y'`: commute `Y` and `Y'` past `a`, then use the braid relation.
      have hc1 : X'.count a' = 1 := by omega
      obtain ⟨Y, Y', rfl, hY⟩ := split_first (List.count_pos_iff.mp (by omega : 0 < X'.count a'))
      have hY' : a' ∉ Y' := by
        rw [← List.count_eq_zero]
        simpa [List.count_append, List.count_eq_zero.mpr hY] using hc1
      have lowY : ∀ g ∈ Y, g.val + 1 < a.val := fun g hg ↦ by
        have := hX'lt g (by simp [hg])
        have : g.val ≠ a'.val := fun e ↦ hY (Fin.ext e ▸ hg)
        omega
      have lowY' : ∀ g ∈ Y', g.val + 1 < a.val := fun g hg ↦ by
        have := hX'lt g (by simp [hg])
        have : g.val ≠ a'.val := fun e ↦ hY' (Fin.ext e ▸ hg)
        omega
      have c₁ := H.pw_commute_list a (u ++ A) (a' :: (Y' ++ a :: (B ++ v))) Y lowY
      have c₂ := H.pw_commute_list a (u ++ A ++ Y ++ [a, a']) (B ++ v) Y' lowY'
      have br := H.pw_braid (u ++ A ++ Y) (Y' ++ (B ++ v)) a' a (by omega)
      simp only [List.append_assoc, List.cons_append,
        List.nil_append] at c₁ c₂ br ⊢
      rw [c₁, ← c₂, ← br]
      have := fewer (A ++ Y ++ a' :: a :: a' :: Y' ++ B) ?_ ?_
      · simpa only [List.append_assoc, List.cons_append] using this
      · intro g hg; simp only [List.mem_append, List.mem_cons, or_assoc] at hg
        rcases hg with hg | hg | rfl | rfl | rfl | hg | hg
        · exact hBA g hg
        · exact Fin.le_def.mpr (by have := hX'lt g (by simp [hg]); omega)
        · exact Fin.le_def.mpr (by omega)
        · exact le_rfl
        · exact Fin.le_def.mpr (by omega)
        · exact Fin.le_def.mpr (by have := hX'lt g (by simp [hg]); omega)
        · exact hBB g hg
      · have ca' : (a' == a) = false := by simp [Fin.ext_iff]; omega
        have cY : Y.count a = 0 := List.count_eq_zero.mpr fun hm' ↦ by
          have := lowY a hm'; omega
        have cY' : Y'.count a = 0 := List.count_eq_zero.mpr fun hm' ↦ by
          have := lowY' a hm'; omega
        simp [List.count_append, List.count_cons, cA, cY, cY', ca']; omega

omit H in
private theorem below_zero {w : List (Fin 3)} (hw : Below 0 w) (hc : w.count 0 ≤ 1) :
    w = [] ∨ w = [0] := by
  have hz : ∀ g ∈ w, g = 0 := fun g hg ↦ Fin.le_zero_iff.mp (hw g hg)
  match w, hz, hc with
  | [], _, _ => exact Or.inl rfl
  | [g], hz, _ => exact Or.inr (by rw [hz g (by simp)])
  | g :: g' :: l, hz, hc =>
    rw [hz g (by simp), hz g' (by simp)] at hc
    simp at hc

omit H in
private theorem below_pred {a a' : Fin 3} (h : a'.val + 1 = a.val) {w : List (Fin 3)}
    (hw : Below a w) (hc : w.count a = 0) : Below a' w := fun g hg ↦ by
  have h₁ := Fin.le_def.mp (hw g hg)
  have h₂ : g ≠ a := fun e ↦ by rw [e] at hg; exact absurd (List.count_pos_iff.mpr hg) (by omega)
  have : g.val ≠ a.val := fun e ↦ h₂ (Fin.ext e)
  exact Fin.le_def.mpr (by omega)

omit H in
private theorem split_once {a : Fin 3} {w : List (Fin 3)} (hc : w.count a = 1) :
    ∃ Y Y', w = Y ++ a :: Y' ∧ Y.count a = 0 ∧ Y'.count a = 0 := by
  obtain ⟨Y, Y', rfl, hY⟩ := split_first (List.count_pos_iff.mp (by omega : 0 < w.count a))
  refine ⟨Y, Y', rfl, List.count_eq_zero.mpr hY, ?_⟩
  simpa [List.count_append, List.count_eq_zero.mpr hY] using hc

/-- **Lemma 1.** A function of four-braids that is invariant under cyclic permutation,
satisfies the braid relations and a quadratic relation `σᵢ² = c σᵢ + h` with `h`
invertible, and vanishes on the eight increasing subwords of `σ₁σ₂σ₃`, vanishes. -/
theorem eq_zero (hh : IsUnit h) (base : ∀ w ∈ baseWords, Φ (pos w) = 0)
    (w : List (Fin 3 × Bool)) : Φ w = 0 := by
  have hb : ∀ w ∈ baseWords, pw Φ w = 0 := base
  have S0 : Reduces Φ 0 := H.reduces 0 (Or.inl rfl)
  have S1 : Reduces Φ 1 := H.reduces 1 (Or.inr ⟨0, rfl, S0⟩)
  have S2 : Reduces Φ 2 := H.reduces 2 (Or.inr ⟨1, rfl, S1⟩)
  -- Words in `σ₁` alone, followed by a fixed suffix.
  have ones : ∀ v : List (Fin 3), pw Φ v = 0 → pw Φ (0 :: v) = 0 →
      ∀ z, Below 0 z → pw Φ (z ++ v) = 0 := by
    intro v h₀ h₁ z hz
    simpa using S0 [] v (fun w' hw' hc ↦ by
      rcases below_zero hw' hc with rfl | rfl <;> simpa) z hz
  -- Words in `σ₁, σ₂`, followed by a fixed suffix.
  have twos : ∀ v : List (Fin 3), pw Φ v = 0 → pw Φ (0 :: v) = 0 →
      pw Φ (1 :: v) = 0 → pw Φ (0 :: 1 :: v) = 0 →
      (∀ Y Y', Below 0 Y → Below 0 Y' → pw Φ (Y ++ 1 :: (Y' ++ v)) =
        pw Φ ((Y' ++ Y) ++ 1 :: v)) →
      ∀ z, Below 1 z → pw Φ (z ++ v) = 0 := by
    intro v h₀ h₁ h₂ h₃ move z hz
    simpa using S1 [] v (fun w' hw' hc ↦ by
      rcases Nat.lt_or_ge (w'.count 1) 1 with h | h
      · simpa using ones v h₀ h₁ w' (below_pred rfl hw' (by omega))
      · obtain ⟨Y, Y', rfl, hY, hY'⟩ := split_once (by omega : w'.count 1 = 1)
        have bY : Below 0 Y := below_pred rfl (fun g hg ↦ hw' g (by simp [hg])) hY
        have bY' : Below 0 Y' := below_pred rfl (fun g hg ↦ hw' g (by simp [hg])) hY'
        simp only [List.nil_append, List.append_assoc, List.cons_append]
        rw [move Y Y' bY bY']
        have := ones (1 :: v) h₂ h₃ (Y' ++ Y) (fun g hg ↦ by
          simp only [List.mem_append] at hg
          rcases hg with hg | hg <;> [exact bY' g hg; exact bY g hg])
        simpa using this) z hz
  have twos_nil := twos [] (hb _ (by simp [baseWords])) (hb _ (by simp [baseWords]))
    (hb _ (by simp [baseWords])) (hb _ (by simp [baseWords])) (fun Y Y' _ _ ↦ by
      have := H.pw_cyclic Y (1 :: Y')
      have h' := H.conjugate (1, true) (pos (Y' ++ Y))
      simp only [pw, pos, List.map_append, List.map_cons, List.cons_append,
        List.append_nil] at this h' ⊢
      rw [this, h']
      simp)
  have twos_three := twos [2] (hb _ (by simp [baseWords])) (hb _ (by simp [baseWords]))
    (hb _ (by simp [baseWords])) (hb _ (by simp [baseWords])) (fun Y Y' _ bY' ↦ by
      have c₁ := H.pw_commute_list 2 (Y ++ [1]) [] Y' (fun g hg ↦ by
        have := Fin.le_def.mp (bY' g hg); simp at this ⊢; omega)
      have cyc := H.pw_cyclic (Y ++ [1, 2]) Y'
      simp only [List.append_assoc, List.cons_append,
        List.nil_append, List.append_nil] at c₁ cyc ⊢
      rw [← c₁, cyc])
  have below_two : ∀ w, Below 2 w := fun w g _ ↦ by fin_cases g <;> decide
  apply H.eq_zero_of_pos hh
  intro w
  have := S2 [] [] (fun w' _ hc ↦ by
    rcases Nat.lt_or_ge (w'.count 2) 1 with h | h
    · simpa using twos_nil w' (below_pred rfl (below_two w') (by omega))
    · obtain ⟨X, X', rfl, hX, hX'⟩ := split_once (by omega : w'.count 2 = 1)
      have bX : Below 1 X := below_pred rfl (below_two _) hX
      have bX' : Below 1 X' := below_pred rfl (below_two _) hX'
      have cyc := H.pw_cyclic X (2 :: X')
      simp only [List.nil_append, List.append_nil, List.cons_append] at cyc ⊢
      rw [cyc]
      have h' := H.conjugate (2, true) (pos (X' ++ X))
      simp only [pw, pos, List.map_append, List.map_cons] at h' ⊢
      rw [h']
      have := twos_three (X' ++ X) (fun g hg ↦ by
        simp only [List.mem_append] at hg
        rcases hg with hg | hg <;> [exact bX' g hg; exact bX g hg])
      simpa [pw, pos] using this) w (below_two w)
  simpa [pw] using this

end IsHeckeTrace

end Reduction

section Skein

/-! ### Consequences of the skein relation -/

namespace IsSkeinInvariant

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R} {P : Braid → R}

/-- A ring homomorphism carries skein invariants to skein invariants. -/
theorem map {S : Type*} [CommRing S] (f : R →+* S) (h : IsSkeinInvariant v z P) :
    IsSkeinInvariant (Units.map f v) (f z) (f ∘ P) where
  markov b c hbc := by simp [h.markov b c hbc]
  unknot := by simp [h.unknot]
  skein n w₁ w₂ i := by
    have := congrArg f (h.skein n w₁ w₂ i)
    simpa [map_sub, map_mul, ← map_inv] using this

theorem stab (h : IsSkeinInvariant v z P) (n : ℕ) (w : List (Fin n × Bool)) (s : Bool) :
    P ⟨n + 1, addStrand w ++ [(Fin.last n, s)]⟩ = P ⟨n, w⟩ :=
  (h.markov _ _ (.rel _ _ (MarkovStep.stabilize w s))).symm

/-- Adjoining an unlinked circle multiplies by `(v⁻¹ - v) / z`. -/
theorem split (h : IsSkeinInvariant v z P) (n : ℕ) (w : List (Fin n × Bool)) :
    z * P ⟨n + 1, addStrand w⟩ = (↑v⁻¹ - ↑v) * P ⟨n, w⟩ := by
  have hs := h.skein (n + 1) (addStrand w) [] (Fin.last n)
  rw [h.stab, h.stab, List.append_nil] at hs
  linear_combination -hs

/-- The quadratic relation `σᵢ² = v z σᵢ + v²` inside any word. -/
theorem quadratic (h : IsSkeinInvariant v z P) (n : ℕ) (w₁ w₂ : List (Fin n × Bool))
    (i : Fin n) :
    P ⟨n, w₁ ++ (i, true) :: (i, true) :: w₂⟩ =
      v * z * P ⟨n, w₁ ++ (i, true) :: w₂⟩ + v ^ 2 * P ⟨n, w₁ ++ w₂⟩ := by
  have hs := h.skein n (w₁ ++ [(i, true)]) w₂ i
  have hc : P ⟨n, w₁ ++ (i, true) :: (i, false) :: w₂⟩ = P ⟨n, w₁ ++ w₂⟩ :=
    h.markov _ _ (.rel _ _ (MarkovStep.cancel w₁ w₂ i true))
  simp only [List.append_assoc, List.singleton_append] at hs
  rw [hc] at hs
  linear_combination (v : R) * hs - P ⟨n, w₁ ++ (i, true) :: (i, true) :: w₂⟩ * Units.mul_inv v

/-- The values of a skein invariant on four strands satisfy the hypotheses of Lemma 1. -/
theorem isHeckeTrace (h : IsSkeinInvariant v z P) :
    IsHeckeTrace (v * z) (v ^ 2 : R) (fun w ↦ P ⟨3, w⟩) where
  cancel w₁ w₂ i := h.markov _ _ (.rel _ _ (MarkovStep.cancel w₁ w₂ i true))
  commute w₁ w₂ i j hij := h.markov _ _ (.rel _ _ (MarkovStep.commute w₁ w₂ i j _ _ hij))
  braid w₁ w₂ i j hij := h.markov _ _ (.rel _ _ (MarkovStep.braid w₁ w₂ i j hij))
  conjugate g w := h.markov _ _ (.rel _ _ (MarkovStep.conjugate g w))
  quadratic w₁ w₂ i := by simpa [smul_eq_mul] using h.quadratic 3 w₁ w₂ i

/-- The values of a skein invariant on the eight increasing subwords of `σ₁σ₂σ₃`, which close
to unlinks. -/
theorem base_of (h : IsSkeinInvariant v z P) (hz : IsUnit z) {δ : R}
    (hδ : z * δ = ↑v⁻¹ - ↑v) : ∀ β ∈ baseWords, P ⟨3, pos β⟩ = δ ^ (3 - β.length) := by
  have sp : ∀ n w, P ⟨n + 1, addStrand w⟩ = δ * P ⟨n, w⟩ := fun n w ↦ by
    apply hz.mul_left_cancel
    rw [h.split n w, ← mul_assoc, hδ]
  have st := h.stab
  have u0 : P ⟨0, []⟩ = 1 := h.unknot
  have u1 : P ⟨1, []⟩ = δ := by
    rw [show (⟨1, []⟩ : Braid) = ⟨0 + 1, addStrand []⟩ from rfl, sp, u0, mul_one]
  have u2 : P ⟨2, []⟩ = δ ^ 2 := by
    rw [show (⟨2, []⟩ : Braid) = ⟨1 + 1, addStrand []⟩ from rfl, sp, u1, sq]
  have k1 : P ⟨1, [(0, true)]⟩ = 1 := by
    rw [show (⟨1, [(0, true)]⟩ : Braid) = ⟨0 + 1, addStrand [] ++ [(Fin.last 0, true)]⟩
      from rfl, st, u0]
  have k2 : P ⟨2, [(0, true)]⟩ = δ := by
    rw [show (⟨2, [(0, true)]⟩ : Braid) = ⟨1 + 1, addStrand [(0, true)]⟩ from rfl, sp, k1,
      mul_one]
  have k3 : P ⟨2, [(1, true)]⟩ = δ := by
    rw [show (⟨2, [(1, true)]⟩ : Braid) = ⟨1 + 1, addStrand [] ++ [(Fin.last 1, true)]⟩
      from rfl, st, u1]
  have k4 : P ⟨2, [(0, true), (1, true)]⟩ = 1 := by
    rw [show (⟨2, [(0, true), (1, true)]⟩ : Braid) =
      ⟨1 + 1, addStrand [(0, true)] ++ [(Fin.last 1, true)]⟩ from rfl, st, k1]
  simp only [baseWords, List.mem_cons, List.not_mem_nil, or_false]
  rintro β (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · change P ⟨3, pos []⟩ = δ ^ 3
    rw [show (⟨3, pos []⟩ : Braid) = ⟨2 + 1, addStrand []⟩ from rfl, sp, u2]; ring
  · change P ⟨3, pos [0]⟩ = δ ^ 2
    rw [show (⟨3, pos [0]⟩ : Braid) = ⟨2 + 1, addStrand [(0, true)]⟩ from rfl, sp, k2, sq]
  · change P ⟨3, pos [1]⟩ = δ ^ 2
    rw [show (⟨3, pos [1]⟩ : Braid) = ⟨2 + 1, addStrand [(1, true)]⟩ from rfl, sp, k3, sq]
  · change P ⟨3, pos [2]⟩ = δ ^ 2
    rw [show (⟨3, pos [2]⟩ : Braid) = ⟨2 + 1, addStrand [] ++ [(Fin.last 2, true)]⟩
      from rfl, st, u2]
  · change P ⟨3, pos [0, 1]⟩ = δ ^ 1
    rw [show (⟨3, pos [0, 1]⟩ : Braid) = ⟨2 + 1, addStrand [(0, true), (1, true)]⟩
      from rfl, sp, k4, mul_one, pow_one]
  · change P ⟨3, pos [1, 2]⟩ = δ ^ 1
    rw [show (⟨3, pos [1, 2]⟩ : Braid) = ⟨2 + 1, addStrand [(1, true)] ++
      [(Fin.last 2, true)]⟩ from rfl, st, k3, pow_one]
  · change P ⟨3, pos [0, 2]⟩ = δ ^ 1
    rw [show (⟨3, pos [0, 2]⟩ : Braid) = ⟨2 + 1, addStrand [(0, true)] ++
      [(Fin.last 2, true)]⟩ from rfl, st, k2, pow_one]
  · change P ⟨3, pos [0, 1, 2]⟩ = δ ^ 0
    rw [show (⟨3, pos [0, 1, 2]⟩ : Braid) = ⟨2 + 1, addStrand [(0, true), (1, true)] ++
      [(Fin.last 2, true)]⟩ from rfl, st, k4, pow_zero]

end IsSkeinInvariant

namespace IsSkeinInvariant

variable {F : Type*} [Field F] {v : Fˣ} {z : F} {P : Braid → F}

/-- The values of a skein invariant on the eight increasing subwords of `σ₁σ₂σ₃`. -/
theorem base (h : IsSkeinInvariant v z P) (hz : z ≠ 0) :
    ∀ β ∈ baseWords, P ⟨3, pos β⟩ = ((↑v⁻¹ - ↑v) / z) ^ (3 - β.length) :=
  h.base_of (isUnit_iff_ne_zero.mpr hz) (mul_div_cancel₀ _ hz)

/-- Two skein invariants over a field with the same parameters agree on four-strand
braids. -/
theorem unique_four {P' : Braid → F} (hz : z ≠ 0) (h : IsSkeinInvariant v z P)
    (h' : IsSkeinInvariant v z P') (w : List (Fin 3 × Bool)) : P ⟨3, w⟩ = P' ⟨3, w⟩ := by
  have H : IsHeckeTrace (v * z) (v ^ 2 : F) (fun w ↦ P ⟨3, w⟩ - P' ⟨3, w⟩) :=
    { cancel := fun w₁ w₂ i ↦ by
        simp only [h.isHeckeTrace.cancel, h'.isHeckeTrace.cancel]
      commute := fun w₁ w₂ i j hij ↦ by
        simp only [h.isHeckeTrace.commute w₁ w₂ i j hij, h'.isHeckeTrace.commute w₁ w₂ i j hij]
      braid := fun w₁ w₂ i j hij ↦ by
        simp only [h.isHeckeTrace.braid w₁ w₂ i j hij, h'.isHeckeTrace.braid w₁ w₂ i j hij]
      conjugate := fun g w ↦ by
        simp only [h.isHeckeTrace.conjugate g w, h'.isHeckeTrace.conjugate g w]
      quadratic := fun w₁ w₂ i ↦ by
        simp only [h.quadratic 3 w₁ w₂ i, h'.quadratic 3 w₁ w₂ i, smul_eq_mul]
        ring }
  have := H.eq_zero (by simp) (fun β hβ ↦ by
    simp only [h.base hz β hβ, h'.base hz β hβ, sub_self]) w
  exact sub_eq_zero.mp this

end IsSkeinInvariant

private theorem neg_one_pow_congr {R : Type*} [CommRing R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

/-- The sign `(-1)^(r - 1)` of an `r`-component closed braid, computed from the parity of
the number of strands plus the number of crossings. -/
def compSign (R : Type*) [CommRing R] (b : Braid) : R := (-1) ^ (b.1 + b.2.length)

/-- At `v = x`, `z = x - x⁻¹`, the function `(-1)^(r - 1)` is a skein invariant. -/
theorem compSign_isSkeinInvariant {R : Type*} [CommRing R] (x : Rˣ) :
    IsSkeinInvariant x (x - ↑x⁻¹) (compSign R) where
  markov b c hbc := by
    induction hbc with
    | rel b c hs =>
      cases hs <;>
        simp only [compSign, List.length_append, List.length_cons, addStrand, List.length_map,
          List.length_nil] <;>
        exact neg_one_pow_congr (by omega)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  unknot := by simp [compSign, unknot]
  skein n w₁ w₂ i := by
    simp only [compSign, List.length_append, List.length_cons]
    rw [show n + (w₁.length + (w₂.length + 1)) = n + (w₁.length + w₂.length) + 1 by ring,
      pow_succ]
    linear_combination

/-- A closed four-braid knot has `(-1)^(r - 1) = 1`. -/
theorem compSign_eq_one {R : Type*} [CommRing R] {w : List (Fin 3 × Bool)}
    (hk : IsKnot ⟨3, w⟩) : compSign R ⟨3, w⟩ = 1 := by
  obtain ⟨k, hk'⟩ := odd_length_of_isKnot hk
  simp only [compSign, hk']
  rw [show 3 + (2 * k + 1) = 2 * (k + 2) by ring, pow_mul]
  simp

/-- Every braid on at most four strands is Markov equivalent to a four-strand braid, which
is a knot when the original braid is. -/
theorem exists_four_strands (k : ℕ) : ∀ (n : ℕ) (w : List (Fin n × Bool)), n + k = 3 →
    ∃ w' : List (Fin 3 × Bool), MarkovEquiv ⟨n, w⟩ ⟨3, w'⟩ ∧
      (IsKnot ⟨n, w⟩ → IsKnot ⟨3, w'⟩) := by
  induction k with
  | zero =>
    intro n w hn
    obtain rfl : n = 3 := by omega
    exact ⟨w, .refl _, id⟩
  | succ k ih =>
    intro n w hn
    obtain ⟨w', h₁, h₂⟩ := ih (n + 1) (addStrand w ++ [(Fin.last n, true)]) (by omega)
    exact ⟨w', .trans _ _ _ (.rel _ _ (MarkovStep.stabilize w true)) h₁,
      fun hk ↦ h₂ (hk.stabilize true)⟩

end Skein

section Burau

/-! ### The Burau representations and the Jones trace formula -/

/-- The reduced Burau matrices `A(σ₁), A(σ₂), A(σ₃)` of the four-strand braid group. -/
def burauA {F : Type*} [CommRing F] (t : F) : Fin 3 → Matrix (Fin 3) (Fin 3) F :=
  ![!![-t, 1, 0; 0, 1, 0; 0, 0, 1], !![1, 0, 0; t, -t, 1; 0, 0, 1],
    !![1, 0, 0; 0, 1, 0; 0, t, -t]]

/-- The reduced Burau matrices `B(σ₁) = B(σ₃)` and `B(σ₂)` of the fold, the three-braid
obtained by replacing every `σ₃` with `σ₁`. -/
def burauB {F : Type*} [CommRing F] (t : F) : Fin 3 → Matrix (Fin 2) (Fin 2) F :=
  ![!![-t, 1; 0, 1], !![1, 0; t, -t], !![-t, 1; 0, 1]]

variable {F : Type*} [Field F]

/-- The matrix of a generator (`s = true`) or of its inverse `t⁻¹ (X - (1 - t))`. -/
def heckeGen {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (t : F) (s : Bool) :
    Matrix (Fin n) (Fin n) F :=
  if s then X else t⁻¹ • (X - (1 - t) • 1)

@[simp] theorem heckeGen_true {n : ℕ} (X : Matrix (Fin n) (Fin n) F) (t : F) :
    heckeGen X t true = X := rfl

/-- The matrix of a braid word in a representation of the four-strand braid group. -/
def wordMatrix {n : ℕ} (X : Fin 3 → Matrix (Fin n) (Fin n) F) (t : F)
    (w : List (Fin 3 × Bool)) : Matrix (Fin n) (Fin n) F :=
  (w.map fun g ↦ heckeGen (X g.1) t g.2).prod

/-- Generator matrices satisfying the braid relations and the quadratic relation
`X² = (1 - t) X + t`, whose roots are `1` and `-t`. -/
structure IsHeckeRep {n : ℕ} (t : F) (X : Fin 3 → Matrix (Fin n) (Fin n) F) : Prop where
  quad : ∀ i, X i * X i = (1 - t) • X i + t • 1
  braid₀₁ : X 0 * X 1 * X 0 = X 1 * X 0 * X 1
  braid₁₂ : X 1 * X 2 * X 1 = X 2 * X 1 * X 2
  comm₀₂ : X 0 * X 2 = X 2 * X 0

namespace IsHeckeRep

variable {n : ℕ} {t : F} {X : Fin 3 → Matrix (Fin n) (Fin n) F}

theorem mul_inv (hX : IsHeckeRep t X) (ht : t ≠ 0) (i : Fin 3) :
    X i * heckeGen (X i) t false = 1 := by
  simp only [heckeGen, Bool.false_eq_true, ↓reduceIte, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.mul_one, hX.quad, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]

theorem wordMatrix_append (w₁ w₂ : List (Fin 3 × Bool)) :
    wordMatrix X t (w₁ ++ w₂) = wordMatrix X t w₁ * wordMatrix X t w₂ := by
  simp [wordMatrix, List.map_append, List.prod_append]

/-- Traces of a representation satisfy the hypotheses of Lemma 1. -/
theorem isHeckeTrace (hX : IsHeckeRep t X) (ht : t ≠ 0) :
    IsHeckeTrace (1 - t) t (fun w ↦ (wordMatrix X t w).trace) where
  cancel w₁ w₂ i := by
    rw [wordMatrix_append, wordMatrix_append]
    simp only [wordMatrix, List.map_cons, List.prod_cons, heckeGen_true]
    rw [← Matrix.mul_assoc (X i), hX.mul_inv ht, Matrix.one_mul]
  commute w₁ w₂ i j hij := by
    rw [wordMatrix_append, wordMatrix_append]
    simp only [wordMatrix, List.map_cons, List.prod_cons, heckeGen_true]
    have : i = 0 ∧ j = 2 := by omega
    obtain ⟨rfl, rfl⟩ := this
    rw [← Matrix.mul_assoc (X 0), hX.comm₀₂, Matrix.mul_assoc]
  braid w₁ w₂ i j hij := by
    rw [wordMatrix_append, wordMatrix_append]
    simp only [wordMatrix, List.map_cons, List.prod_cons, heckeGen_true]
    have key : X i * X j * X i = X j * X i * X j := by
      have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hX.braid₀₁
      · exact hX.braid₁₂
    rw [← Matrix.mul_assoc (X i), ← Matrix.mul_assoc (X i * X j), key]
    simp only [Matrix.mul_assoc]
  conjugate g w := by
    rw [wordMatrix_append]
    simp only [wordMatrix, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil,
      Matrix.mul_one]
    exact Matrix.trace_mul_comm _ _
  quadratic w₁ w₂ i := by
    rw [wordMatrix_append, wordMatrix_append, wordMatrix_append]
    simp only [wordMatrix, List.map_cons, List.prod_cons, heckeGen_true]
    rw [← Matrix.mul_assoc (X i) (X i), hX.quad]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

end IsHeckeRep

theorem burauA_isHeckeRep (t : F) : IsHeckeRep t (burauA t) where
  quad i := by
    fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
      simp [burauA, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  braid₀₁ := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [burauA, Matrix.mul_apply, Fin.sum_univ_three]
  braid₁₂ := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [burauA, Matrix.mul_apply, Fin.sum_univ_three]
  comm₀₂ := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [burauA, Matrix.mul_apply, Fin.sum_univ_three]

theorem burauB_isHeckeRep (t : F) : IsHeckeRep t (burauB t) where
  quad i := by
    fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
      simp [burauB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  braid₀₁ := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [burauB, Matrix.mul_apply, Fin.sum_univ_two]
  braid₁₂ := by
    ext j k; fin_cases j <;> fin_cases k <;>
      simp [burauB, Matrix.mul_apply, Fin.sum_univ_two]
  comm₀₂ := rfl

/-- The right side `f + g tr A + tr B` of the Jones trace formula, where `t = x²`,
`d = x + x⁻¹`, `g = d² - 1`, and `f = d⁴ - 3d² + 1`. -/
def traceSum (x : F) (w : List (Fin 3 × Bool)) : F :=
  let d := x + x⁻¹
  (d ^ 4 - 3 * d ^ 2 + 1) + (d ^ 2 - 1) * (wordMatrix (burauA (x ^ 2)) (x ^ 2) w).trace +
    (wordMatrix (burauB (x ^ 2)) (x ^ 2) w).trace

private theorem traceSum_isHeckeTrace {x : F} (hx : x ≠ 0) :
    IsHeckeTrace (1 - x ^ 2) (x ^ 2) (traceSum x) := by
  have hA := (burauA_isHeckeRep (x ^ 2)).isHeckeTrace (pow_ne_zero 2 hx)
  have hB := (burauB_isHeckeRep (x ^ 2)).isHeckeTrace (pow_ne_zero 2 hx)
  exact
    { cancel := fun w₁ w₂ i ↦ by simp only [traceSum, hA.cancel, hB.cancel]
      commute := fun w₁ w₂ i j hij ↦ by
        simp only [traceSum, hA.commute w₁ w₂ i j hij, hB.commute w₁ w₂ i j hij]
      braid := fun w₁ w₂ i j hij ↦ by
        simp only [traceSum, hA.braid w₁ w₂ i j hij, hB.braid w₁ w₂ i j hij]
      conjugate := fun g w ↦ by simp only [traceSum, hA.conjugate g w, hB.conjugate g w]
      quadratic := fun w₁ w₂ i ↦ by
        simp only [traceSum, hA.quadratic w₁ w₂ i, hB.quadratic w₁ w₂ i, smul_eq_mul]
        ring }

private theorem writhe_pos (β : List (Fin 3)) : writhe ⟨3, pos β⟩ = β.length := by
  induction β with
  | nil => rfl
  | cons g β ih =>
    rw [show pos (g :: β) = (g, true) :: pos β from rfl, writhe_cons, ih]
    simp [add_comm]

/-- **The Jones trace formula** (2), in the form `-d (-x)^{-w} V = f + g tr A + tr B`,
for every four-braid, derived from the skein relation by Lemma 1. -/
theorem jones_trace (x : Fˣ) (hz : (x : F) - (x : F)⁻¹ ≠ 0) {V : Braid → F}
    (hV : IsSkeinInvariant (x ^ 2) ((x : F) - (x : F)⁻¹) V) (w : List (Fin 3 × Bool)) :
    -(((x : F) + (x : F)⁻¹) * V ⟨3, w⟩) * (-(x : F))⁻¹ ^ writhe ⟨3, w⟩ = traceSum (x : F) w := by
  have hx : (x : F) ≠ 0 := x.ne_zero
  have hy : (-(x : F))⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hx)
  set d := (x : F) + (x : F)⁻¹
  have hv : ((x ^ 2 : Fˣ) : F) = (x : F) ^ 2 := by simp
  have hvi : (((x ^ 2)⁻¹ : Fˣ) : F) = (x : F)⁻¹ ^ 2 := by simp
  let Φ : List (Fin 3 × Bool) → F := fun w ↦ -(d * V ⟨3, w⟩) * (-(x : F))⁻¹ ^ writhe ⟨3, w⟩
  have hΦ : IsHeckeTrace (1 - (x : F) ^ 2) ((x : F) ^ 2) Φ :=
    { cancel := fun w₁ w₂ i ↦ by
        simp only [Φ, hV.isHeckeTrace.cancel, writhe_append, writhe_cons]
        simp
      commute := fun w₁ w₂ i j hij ↦ by
        simp only [Φ, hV.isHeckeTrace.commute w₁ w₂ i j hij, writhe_append, writhe_cons]
      braid := fun w₁ w₂ i j hij ↦ by
        simp only [Φ, hV.isHeckeTrace.braid w₁ w₂ i j hij, writhe_append, writhe_cons]
      conjugate := fun g w ↦ by
        simp only [Φ, hV.isHeckeTrace.conjugate g w, writhe_append, writhe_cons, writhe_nil]
        ring_nf
      quadratic := fun w₁ w₂ i ↦ by
        have e₂ : writhe ⟨3, w₁ ++ (i, true) :: (i, true) :: w₂⟩ = writhe ⟨3, w₁ ++ w₂⟩ + 2 := by
          simp only [writhe_append, writhe_cons]; simp; ring
        have e₁ : writhe ⟨3, w₁ ++ (i, true) :: w₂⟩ = writhe ⟨3, w₁ ++ w₂⟩ + 1 := by
          simp only [writhe_append, writhe_cons]; simp; ring
        simp only [Φ, e₁, e₂, zpow_add₀ hy, hV.quadratic 3 w₁ w₂ i, hv, smul_eq_mul]
        field_simp
        ring }
  have hδ : (↑(x ^ 2)⁻¹ - ↑(x ^ 2)) / ((x : F) - (x : F)⁻¹) = -d := by
    rw [hv, hvi, div_eq_iff hz]
    unfold d
    field_simp
    ring
  have H : IsHeckeTrace (1 - (x : F) ^ 2) ((x : F) ^ 2) (fun w ↦ Φ w - traceSum (x : F) w) :=
    have hT := traceSum_isHeckeTrace hx
    { cancel := fun w₁ w₂ i ↦ by simp only [hΦ.cancel, hT.cancel]
      commute := fun w₁ w₂ i j hij ↦ by
        simp only [hΦ.commute w₁ w₂ i j hij, hT.commute w₁ w₂ i j hij]
      braid := fun w₁ w₂ i j hij ↦ by
        simp only [hΦ.braid w₁ w₂ i j hij, hT.braid w₁ w₂ i j hij]
      conjugate := fun g w ↦ by simp only [hΦ.conjugate g w, hT.conjugate g w]
      quadratic := fun w₁ w₂ i ↦ by
        simp only [hΦ.quadratic w₁ w₂ i, hT.quadratic w₁ w₂ i, smul_eq_mul]
        ring }
  have base : ∀ β ∈ baseWords, Φ (pos β) - traceSum (x : F) (pos β) = 0 := by
    intro β hβ
    simp only [Φ, hV.base hz β hβ, hδ, writhe_pos, zpow_natCast]
    simp only [baseWords, List.mem_cons, List.not_mem_nil, or_false] at hβ
    rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [traceSum, wordMatrix, pos, heckeGen, burauA, burauB, Matrix.trace_fin_three,
        Matrix.trace_fin_two, d] <;>
      field_simp <;> ring
  exact sub_eq_zero.mp (H.eq_zero (by simp [hx]) base w)

end Burau

section Squier

/-! ### Squier's Hermitian form -/

open ComplexConjugate Matrix

/-- Squier's Hermitian form `H = ρ⁻¹ (ρ, -1, 0; q, ρ, -1; 0, q, ρ)` for the reduced Burau
representation at `t` on the unit circle, where `q = -t` and `ρ = 1 - q = 1 + t`. -/
noncomputable def squier (t : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, -(1 + t)⁻¹, 0; -t * (1 + t)⁻¹, 1, -(1 + t)⁻¹; 0, -t * (1 + t)⁻¹, 1]

/-- The leading `2 × 2` block of Squier's form, which is preserved by the fold. -/
noncomputable def squier₂ (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, -(1 + t)⁻¹; -t * (1 + t)⁻¹, 1]

variable {t : ℂ}

theorem burauA_squier (hc : conj t = t⁻¹) (ht : t ≠ 0) (h1 : 1 + t ≠ 0) (i : Fin 3) :
    (burauA t i)ᴴ * squier t * burauA t i = squier t := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [burauA, squier, Matrix.mul_apply, Fin.sum_univ_three, hc] <;>
    field_simp <;> ring

theorem burauB_squier (hc : conj t = t⁻¹) (ht : t ≠ 0) (h1 : 1 + t ≠ 0) (i : Fin 3) :
    (burauB t i)ᴴ * squier₂ t * burauB t i = squier₂ t := by
  fin_cases i <;> ext j k <;> fin_cases j <;> fin_cases k <;>
    simp [burauB, squier₂, Matrix.mul_apply, Fin.sum_univ_two, hc] <;>
    field_simp <;> ring

variable {n : ℕ}

theorem preserves_mul {H M N : Matrix (Fin n) (Fin n) ℂ} (hM : Mᴴ * H * M = H)
    (hN : Nᴴ * H * N = H) : (M * N)ᴴ * H * (M * N) = H := by
  rw [conjTranspose_mul, show Nᴴ * Mᴴ * H * (M * N) = Nᴴ * (Mᴴ * H * M) * N by
    simp only [Matrix.mul_assoc], hM, hN]

theorem preserves_inv {H M N : Matrix (Fin n) (Fin n) ℂ} (hM : Mᴴ * H * M = H)
    (hMN : M * N = 1) : Nᴴ * H * N = H := by
  calc Nᴴ * H * N = Nᴴ * (Mᴴ * H * M) * N := by rw [hM]
    _ = (M * N)ᴴ * H * (M * N) := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = H := by rw [hMN]; simp

/-- Every braid word preserves a form that every generator preserves. -/
theorem wordMatrix_preserves {X : Fin 3 → Matrix (Fin n) (Fin n) ℂ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hX : IsHeckeRep t X) (ht : t ≠ 0) (hH : ∀ i, (X i)ᴴ * H * X i = H)
    (w : List (Fin 3 × Bool)) : (wordMatrix X t w)ᴴ * H * wordMatrix X t w = H := by
  induction w with
  | nil => simp [wordMatrix]
  | cons g w ih =>
    have hg : (heckeGen (X g.1) t g.2)ᴴ * H * heckeGen (X g.1) t g.2 = H := by
      cases g.2
      · exact preserves_inv (hH g.1) (hX.mul_inv ht g.1)
      · exact hH g.1
    exact preserves_mul hg ih

/-- A matrix that preserves a positive definite Hermitian form has all its eigenvalues on
the unit circle. -/
theorem norm_root_charpoly {H M : Matrix (Fin n) (Fin n) ℂ} (hM : Mᴴ * H * M = H)
    (hpos : ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (H *ᵥ v)).re) {μ : ℂ}
    (hμ : M.charpoly.IsRoot μ) : ‖μ‖ = 1 := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨v, hv, hMv⟩ := hμ
  have eig : M *ᵥ v = μ • v := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hMv
    exact hMv.symm
  have key : star v ⬝ᵥ (H *ᵥ v) = conj μ * μ * (star v ⬝ᵥ (H *ᵥ v)) := by
    calc star v ⬝ᵥ (H *ᵥ v) = star v ⬝ᵥ ((Mᴴ * H * M) *ᵥ v) := by rw [hM]
      _ = star (M *ᵥ v) ⬝ᵥ (H *ᵥ (M *ᵥ v)) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec]
      _ = _ := by
        rw [eig, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
        simp [smul_eq_mul, mul_assoc]
  have hQ : star v ⬝ᵥ (H *ᵥ v) ≠ 0 := fun h0 ↦ by
    have := hpos v hv
    rw [h0, Complex.zero_re] at this
    exact lt_irrefl _ this
  have h1 : conj μ * μ = 1 := by
    have := mul_right_cancel₀ hQ (key.symm.trans (one_mul _).symm)
    exact this
  rw [mul_comm, Complex.mul_conj'] at h1
  have : ‖μ‖ ^ 2 = 1 := by exact_mod_cast h1
  nlinarith [norm_nonneg μ]

/-- The eigenvalues of a `3 × 3` matrix preserving a positive definite form. -/
theorem spectrum_three {H M : Matrix (Fin 3) (Fin 3) ℂ} (hM : Mᴴ * H * M = H)
    (hpos : ∀ v : Fin 3 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (H *ᵥ v)).re) :
    ∃ a b c : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ a + b + c = M.trace ∧ a * b * c = M.det := by
  have hcard : M.charpoly.roots.card = 3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.mp hcard
  have root : ∀ μ ∈ M.charpoly.roots, ‖μ‖ = 1 := fun μ hμ ↦
    norm_root_charpoly hM hpos ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hμ)
  refine ⟨a, b, c, root a (by simp [habc]), root b (by simp [habc]), root c (by simp [habc]),
    ?_, ?_⟩
  · rw [Matrix.trace_eq_sum_roots_charpoly, habc]; simp [add_assoc]
  · rw [Matrix.det_eq_prod_roots_charpoly, habc]; simp [mul_assoc]

/-- The eigenvalues of a `2 × 2` matrix preserving a positive definite form. -/
theorem spectrum_two {H M : Matrix (Fin 2) (Fin 2) ℂ} (hM : Mᴴ * H * M = H)
    (hpos : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ (H *ᵥ v)).re) :
    ∃ r s : ℂ, ‖r‖ = 1 ∧ ‖s‖ = 1 ∧ r + s = M.trace ∧ r * s = M.det := by
  have hcard : M.charpoly.roots.card = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨r, s, hrs⟩ := Multiset.card_eq_two.mp hcard
  have root : ∀ μ ∈ M.charpoly.roots, ‖μ‖ = 1 := fun μ hμ ↦
    norm_root_charpoly hM hpos ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hμ)
  refine ⟨r, s, root r (by simp [hrs]), root s (by simp [hrs]), ?_, ?_⟩
  · rw [Matrix.trace_eq_sum_roots_charpoly, hrs]; simp
  · rw [Matrix.det_eq_prod_roots_charpoly, hrs]; simp

end Squier

section Positivity

open ComplexConjugate Matrix

private lemma quad_pos₃ {a b d e : ℝ} (he : 2 * e ^ 2 < 1) (hne : a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) :
    0 < a ^ 2 + b ^ 2 + d ^ 2 - 2 * e * a * b - 2 * e * b * d := by
  by_cases hb : b = 0
  · subst hb
    rcases hne with ha | hb | hd
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg d]
    · exact absurd rfl hb
    · nlinarith [sq_pos_of_ne_zero hd, sq_nonneg a]
  · nlinarith [sq_nonneg (a - e * b), sq_nonneg (d - e * b),
      mul_pos (by linarith : (0 : ℝ) < 1 - 2 * e ^ 2) (sq_pos_of_ne_zero hb)]

private lemma quad_pos₂ {a b e : ℝ} (he : e ^ 2 < 1) (hne : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 + b ^ 2 - 2 * e * a * b := by
  by_cases hb : b = 0
  · subst hb
    rcases hne with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha]
    · exact absurd rfl hb
  · nlinarith [sq_nonneg (a - e * b),
      mul_pos (by linarith : (0 : ℝ) < 1 - e ^ 2) (sq_pos_of_ne_zero hb)]

variable {t : ℂ}

private lemma conj_coeff (hc : conj t = t⁻¹) (ht : t ≠ 0) :
    conj (-(1 + t)⁻¹) = -t * (1 + t)⁻¹ := by
  have : 1 + t⁻¹ = (1 + t) / t := by field_simp; ring
  rw [map_neg, map_inv₀, map_add, map_one, hc, this, inv_div]
  ring

private lemma re_term_ge (c z w : ℂ) : -(‖c‖ * ‖z‖ * ‖w‖) ≤ (c * (conj z * w)).re := by
  have h₁ := Complex.abs_re_le_norm (c * (conj z * w))
  have h₂ : ‖c * (conj z * w)‖ = ‖c‖ * ‖z‖ * ‖w‖ := by
    rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
  rw [h₂] at h₁
  exact neg_le_of_abs_le h₁

/-- Squier's form is positive definite when `|1 + t|² > 2`. -/
theorem squier_pos (hc : conj t = t⁻¹) (ht : t ≠ 0) (h1 : 1 + t ≠ 0) (h2 : 2 < ‖1 + t‖ ^ 2)
    (v : Fin 3 → ℂ) (hv : v ≠ 0) : 0 < (star v ⬝ᵥ (squier t *ᵥ v)).re := by
  set c := -(1 + t)⁻¹
  have hcc : conj c = -t * (1 + t)⁻¹ := conj_coeff hc ht
  have m : squier t *ᵥ v = ![v 0 + c * v 1, -t * (1 + t)⁻¹ * v 0 + v 1 + c * v 2,
      -t * (1 + t)⁻¹ * v 1 + v 2] := by
    ext i; fin_cases i <;> simp [squier, mulVec, dotProduct, Fin.sum_univ_three, c]
  have expand : star v ⬝ᵥ (squier t *ᵥ v) =
      ((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 : ℝ) : ℂ) +
        (c * (conj (v 0) * v 1) + conj (c * (conj (v 0) * v 1))) +
        (c * (conj (v 1) * v 2) + conj (c * (conj (v 1) * v 2))) := by
    rw [m]
    simp only [map_mul, hcc, Complex.conj_conj, dotProduct, Fin.sum_univ_three, Pi.star_apply,
      Complex.star_def, cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one,
      Nat.reduceAdd, tail_cons, head_cons]
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul', ← Complex.conj_mul']
    ring
  rw [expand, Complex.add_conj, Complex.add_conj]
  simp only [Complex.add_re, Complex.ofReal_re]
  have e₁ := re_term_ge c (v 0) (v 1)
  have e₂ := re_term_ge c (v 1) (v 2)
  have hcn : ‖c‖ = ‖1 + t‖⁻¹ := by simp [c]
  have he : 2 * ‖c‖ ^ 2 < 1 := by
    rw [hcn, inv_pow]
    have : 0 < ‖1 + t‖ ^ 2 := by positivity
    rw [mul_inv_lt_iff₀ this]
    linarith
  have hne : ‖v 0‖ ≠ 0 ∨ ‖v 1‖ ≠ 0 ∨ ‖v 2‖ ≠ 0 := by
    by_contra h
    simp only [not_or, ne_eq, not_not, norm_eq_zero] at h
    apply hv
    ext i
    fin_cases i <;> simp [h.1, h.2.1, h.2.2]
  have := quad_pos₃ he hne
  nlinarith

/-- The leading `2 × 2` block of Squier's form is positive definite when `|1 + t|² > 1`. -/
theorem squier₂_pos (hc : conj t = t⁻¹) (ht : t ≠ 0) (h2 : 1 < ‖1 + t‖ ^ 2)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) : 0 < (star v ⬝ᵥ (squier₂ t *ᵥ v)).re := by
  set c := -(1 + t)⁻¹
  have hcc : conj c = -t * (1 + t)⁻¹ := conj_coeff hc ht
  have m : squier₂ t *ᵥ v = ![v 0 + c * v 1, -t * (1 + t)⁻¹ * v 0 + v 1] := by
    ext i; fin_cases i <;> simp [squier₂, mulVec, dotProduct, Fin.sum_univ_two, c]
  have expand : star v ⬝ᵥ (squier₂ t *ᵥ v) =
      ((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 : ℝ) : ℂ) +
        (c * (conj (v 0) * v 1) + conj (c * (conj (v 0) * v 1))) := by
    rw [m]
    simp only [map_mul, hcc, Complex.conj_conj, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Complex.star_def, cons_val_zero, cons_val_one]
    push_cast
    rw [← Complex.conj_mul', ← Complex.conj_mul']
    ring
  rw [expand, Complex.add_conj]
  simp only [Complex.add_re, Complex.ofReal_re]
  have e₁ := re_term_ge c (v 0) (v 1)
  have hcn : ‖c‖ = ‖1 + t‖⁻¹ := by simp [c]
  have he : ‖c‖ ^ 2 < 1 := by
    rw [hcn, inv_pow]
    exact inv_lt_one_of_one_lt₀ h2
  have hne : ‖v 0‖ ≠ 0 ∨ ‖v 1‖ ≠ 0 := by
    by_contra h
    simp only [not_or, ne_eq, not_not, norm_eq_zero] at h
    apply hv
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have := quad_pos₂ he hne
  nlinarith

end Positivity

section Determinant

variable {F : Type*} [Field F] {t : F}

theorem det_wordMatrix {n : ℕ} {X : Fin 3 → Matrix (Fin n) (Fin n) F} (hX : IsHeckeRep t X)
    (ht : t ≠ 0) (hdet : ∀ i, (X i).det = -t) (w : List (Fin 3 × Bool)) :
    (wordMatrix X t w).det = (-t) ^ writhe ⟨3, w⟩ := by
  have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
  induction w with
  | nil => simp [wordMatrix, writhe_nil]
  | cons g w ih =>
    have hg : (heckeGen (X g.1) t g.2).det = (-t) ^ (if g.2 then (1 : ℤ) else -1) := by
      cases g.2
      · have := congrArg Matrix.det (hX.mul_inv ht g.1)
        rw [Matrix.det_mul, Matrix.det_one, hdet] at this
        simp only [Bool.false_eq_true, ↓reduceIte, zpow_neg, zpow_one]
        exact eq_inv_of_mul_eq_one_right this
      · simp [hdet]
    simp only [wordMatrix, List.map_cons, List.prod_cons, Matrix.det_mul] at ih ⊢
    rw [ih, hg, writhe_cons, zpow_add₀ hnt]

theorem det_burauA (i : Fin 3) : (burauA t i).det = -t := by
  fin_cases i <;> simp [burauA, Matrix.det_fin_three]

theorem det_burauB (i : Fin 3) : (burauB t i).det = -t := by
  fin_cases i <;> simp [burauB, Matrix.det_fin_two]

end Determinant

section Discriminant

/-! ### Lemma 2: a cubic discriminant inequality -/

open ComplexConjugate

/-- The discriminant of `X³ - Z X² + u Z̄ X - u`, divided by `u²`. -/
noncomputable def disc (Z u : ℂ) : ℝ :=
  ‖Z‖ ^ 4 - 8 * (conj u * Z ^ 3).re + 18 * ‖Z‖ ^ 2 - 27

private lemma unit_conj {a : ℂ} (ha : ‖a‖ = 1) : a * conj a = 1 := by
  rw [Complex.mul_conj', ha, Complex.ofReal_one, one_pow]

private lemma unit_diff {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (a * b) * conj (a - b) = -(a - b) := by
  rw [map_sub]
  linear_combination b * unit_conj ha - a * unit_conj hb

/-- **Lemma 2.** If `a, b, c` lie on the unit circle, then the discriminant of the cubic with
roots `a, b, c`, divided by the square of `u = abc`, is `-|(a - b)(b - c)(c - a)|² ≤ 0`. -/
theorem disc_nonpos {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    disc (a + b + c) (a * b * c) ≤ 0 := by
  set z := a + b + c
  set u := a * b * c
  let v := (a - b) * (b - c) * (c - a)
  have hu : ‖u‖ = 1 := by simp [u, ha, hb, hc]
  have h₁ : u * conj z = a * b + b * c + c * a := by
    simp only [u, z, map_add]
    linear_combination b * c * unit_conj ha + a * c * unit_conj hb + a * b * unit_conj hc
  have h₂ : u ^ 2 * conj v = -v := by
    calc
      _ = (a * b * conj (a - b)) * (b * c * conj (b - c)) * (c * a * conj (c - a)) := by
        simp only [v, u, map_mul]
        ring
      _ = -v := by rw [unit_diff ha hb, unit_diff hb hc, unit_diff hc ha]; ring
  have e : (z * conj z) ^ 2 - 4 * (conj u * z ^ 3 + u * conj z ^ 3) +
      18 * (z * conj z) - 27 = -(v * conj v) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (show u ≠ 0 from norm_ne_zero_iff.mp (by simp [hu])))
    calc
      _ = z ^ 2 * (u * conj z) ^ 2 - 4 * (u * (u * conj u) * z ^ 3 + (u * conj z) ^ 3)
          + 18 * u * z * (u * conj z) - 27 * u ^ 2 := by ring
      _ = v ^ 2 := by rw [unit_conj hu, h₁]; simp only [z, u, v]; ring
      _ = -v * (u ^ 2 * conj v) := by rw [h₂]; ring
      _ = _ := by ring
  have hconj : u * conj z ^ 3 = conj (conj u * z ^ 3) := by simp
  rw [hconj, Complex.add_conj, Complex.mul_conj', Complex.mul_conj'] at e
  have h : ((disc z u : ℝ) : ℂ) = ((-‖v‖ ^ 2 : ℝ) : ℂ) := by
    unfold disc
    push_cast at e ⊢
    linear_combination e
  rw [Complex.ofReal_injective h]
  nlinarith [sq_nonneg ‖v‖]

end Discriminant

section WritheBound

/-! ### Ruling out `|w| ≥ 17` -/

open Real ComplexConjugate

private lemma pair_trace {r s : ℂ} (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (hrs : r * s = -1) :
    (r + s).re = 0 ∧ (r + s).im ≤ 2 := by
  have h : s = -conj r := by
    linear_combination conj r * hrs - s * unit_conj hr
  constructor
  · simp [h]
  · rw [Complex.add_im]
    linarith [Complex.im_le_norm r, Complex.im_le_norm s]

/-- The final contradiction in the proof of Theorem 2: with `1.98 < d ≤ 2` and
`u = exp(iπ/3)`, unitary matrices cannot satisfy the rescaled trace formula
`g Z + (r + s) = d u² + f u`. -/
theorem no_unitary_trace {d : ℝ} (hd : 198 / 100 < d) (hd' : d ≤ 2) {u a b c r s : ℂ}
    (ur : u.re = 1 / 2) (ui : u.im = √3 / 2) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hr : ‖r‖ = 1) (hs : ‖s‖ = 1) (habc : a * b * c = u) (hrs : r * s = -1)
    (eq : ((d ^ 2 - 1 : ℝ) : ℂ) * (a + b + c) + (r + s) =
      d * u ^ 2 + ((d ^ 4 - 3 * d ^ 2 + 1 : ℝ) : ℂ) * u) : False := by
  have hD := disc_nonpos ha hb hc
  rw [habc] at hD
  set Z := a + b + c
  obtain ⟨zero, bound⟩ := pair_trace hr hs hrs
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s3 : (433 : ℝ) / 250 ≤ √3 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hx := congrArg Complex.re eq
  have hy := congrArg Complex.im eq
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, pow_two, ur, ui, zero, zero_mul, sub_zero, add_zero] at hx hy
  rw [Complex.add_im] at bound
  set X := Z.re
  set Y := Z.im
  have hx' : (d ^ 2 - 1) * X = (d ^ 4 - 3 * d ^ 2 + 1 - d) / 2 := by
    linear_combination hx - d / 4 * h3
  have hy' : (d ^ 2 - 1) * Y + (r.im + s.im) = √3 * (d ^ 4 - 3 * d ^ 2 + 1 + d) / 2 := by
    linear_combination hy
  clear hx hy
  have hg : 0 < d ^ 2 - 1 := by nlinarith
  have e : 0 ≤ d - 198 / 100 := by linarith
  have hX0 : 0 < X := by
    have : 0 < (d ^ 2 - 1) * X := by
      nlinarith [pow_nonneg e 3, pow_nonneg e 4, sq_nonneg (d - 198 / 100)]
    exact pos_of_mul_pos_right this hg.le
  have hX1 : X ≤ 1 / 2 := by
    have : (d ^ 2 - 1) * X ≤ (d ^ 2 - 1) * (1 / 2) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 - d)
        (by nlinarith : (0 : ℝ) ≤ d ^ 3 + 2 * d ^ 2 - 1)]
    exact le_of_mul_le_mul_left this hg
  have hY : 5 / 4 < Y := by
    have hfd : 0 ≤ d ^ 4 - 3 * d ^ 2 + 1 + d := by
      nlinarith [pow_nonneg e 3, pow_nonneg e 4, sq_nonneg (d - 198 / 100)]
    have : (d ^ 2 - 1) * (5 / 4) < (d ^ 2 - 1) * Y := by
      nlinarith [mul_le_mul_of_nonneg_right s3 hfd, pow_nonneg e 3, pow_nonneg e 4,
        sq_nonneg (d - 198 / 100)]
    exact lt_of_mul_lt_mul_left this hg.le
  have hn : ‖Z‖ ^ 2 = X ^ 2 + Y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre : (conj u * Z ^ 3).re =
      1 / 2 * (X * (X ^ 2 - 3 * Y ^ 2)) + √3 / 2 * (Y * (3 * X ^ 2 - Y ^ 2)) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_succ,
      pow_zero, one_mul, ur, ui]
    ring
  have h₁ : X * (X ^ 2 - 3 * Y ^ 2) < 0 := mul_neg_of_pos_of_neg hX0 (by nlinarith)
  have h₂ : Y * (3 * X ^ 2 - Y ^ 2) < 0 := mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
  have hneg : (conj u * Z ^ 3).re < 0 := by
    rw [hre]
    nlinarith [Real.sqrt_nonneg 3]
  unfold disc at hD
  rw [show ‖Z‖ ^ 4 = (‖Z‖ ^ 2) ^ 2 by ring, hn] at hD
  nlinarith [sq_nonneg (X ^ 2 + Y ^ 2)]

end WritheBound

section Evaluation

open LaurentPolynomial

/-- Evaluating the Jones polynomial at `x` gives a skein invariant with `v = x²`,
`z = x - x⁻¹`. -/
theorem IsJones.eval {V : Braid → LaurentPolynomial ℤ} (hV : IsJones V) {F : Type*} [Field F]
    (x : Fˣ) : IsSkeinInvariant (x ^ 2) ((x : F) - (x : F)⁻¹)
      (fun b ↦ eval₂ (Int.castRingHom F) x (V b)) := by
  have := IsSkeinInvariant.map (eval₂ (Int.castRingHom F) x) hV
  convert this using 1
  · ext; simp [jonesX, eval₂_T]
  · simp [eval₂_T]
  · rfl

end Evaluation

section WritheBound'

open Real ComplexConjugate LaurentPolynomial

/-- **The writhe bound.** A four-braid knot with trivial Jones polynomial has `|w| < 17`. -/
theorem abs_writhe_lt {V : Braid → LaurentPolynomial ℤ} (hV : IsJones V)
    {w : List (Fin 3 × Bool)} (hk : IsKnot ⟨3, w⟩) (h1 : V ⟨3, w⟩ = 1) :
    |writhe ⟨3, w⟩| < 17 := by
  by_contra hW
  rw [not_lt] at hW
  set W := writhe ⟨3, w⟩
  have hodd : Odd W := odd_writhe_of_isKnot hk
  have hW2 : (289 : ℝ) ≤ (W : ℝ) ^ 2 := by
    have : (17 : ℝ) ≤ |(W : ℝ)| := by exact_mod_cast hW
    nlinarith [sq_abs (W : ℝ), abs_nonneg (W : ℝ)]
  have hW0 : (W : ℝ) ≠ 0 := fun h ↦ by rw [h] at hW2; norm_num at hW2
  set θ : ℝ := 2 * π / (3 * W)
  have hθW : (W : ℝ) * θ = 2 * π / 3 := by unfold θ; field_simp
  have hθ2 : θ ^ 2 < 1 / 64 := by
    have e : θ ^ 2 * (9 * (W : ℝ) ^ 2) = 4 * π ^ 2 := by
      rw [show θ ^ 2 * (9 * (W : ℝ) ^ 2) = 9 * ((W : ℝ) * θ) ^ 2 by ring, hθW]; ring
    have h₁ : θ ^ 2 * 2601 ≤ θ ^ 2 * (9 * (W : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg θ)
    nlinarith [pi_lt_d2, pi_pos]
  have hθ0 : θ ≠ 0 := by
    unfold θ; exact div_ne_zero (by positivity) (mul_ne_zero (by norm_num) hW0)
  have hθπ : |θ| < π := by
    have : |θ| < 1 / 8 := by
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      exact sq_lt_sq.mp (by norm_num; linarith)
    linarith [pi_gt_three]
  -- the evaluation point
  let x : ℂˣ := Units.mk0 (Complex.exp (θ * Complex.I)) (Complex.exp_ne_zero _)
  have hx : (x : ℂ) = Complex.exp (θ * Complex.I) := rfl
  have hx0 : (x : ℂ) ≠ 0 := x.ne_zero
  have hxn : ‖(x : ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hxi : (x : ℂ)⁻¹ = Complex.exp (-θ * Complex.I) := by
    rw [hx, ← Complex.exp_neg]; ring_nf
  set d : ℝ := 2 * Real.cos θ
  have hd : (x : ℂ) + (x : ℂ)⁻¹ = d := by
    rw [hxi, hx, ← Complex.two_cos]; unfold d; push_cast; ring
  have hd1 : 198 / 100 < d := by
    have := one_sub_sq_div_two_le_cos (x := θ)
    unfold d; linarith
  have hd2 : d ≤ 2 := by unfold d; linarith [Real.cos_le_one θ]
  have hz : (x : ℂ) - (x : ℂ)⁻¹ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    rw [hxi, hx, Complex.sub_im, Complex.exp_ofReal_mul_I_im, show -(θ : ℂ) = ((-θ : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.zero_im] at him
    have : Real.sin θ = 0 := by linarith
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [abs_lt.mp hθπ])
      (abs_lt.mp hθπ).2] at this
    exact hθ0 this
  set t : ℂ := (x : ℂ) ^ 2
  have ht0 : t ≠ 0 := pow_ne_zero 2 hx0
  have hxc : conj (x : ℂ) = (x : ℂ)⁻¹ := (eq_inv_of_mul_eq_one_right (unit_conj hxn))
  have htc : conj t = t⁻¹ := by simp [t, hxc]
  have h1t : 1 + t = x * ((x : ℂ) + (x : ℂ)⁻¹) := by unfold t; field_simp; ring
  have hnorm : ‖1 + t‖ = d := by
    rw [h1t, norm_mul, hxn, one_mul, hd, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have h1t0 : 1 + t ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; linarith
  -- the trace formula at `x`
  have trace := jones_trace x hz (hV.eval x) w
  simp only [h1, map_one, mul_one] at trace
  -- spectral data of the two Burau matrices
  obtain ⟨a, b, c, ha, hb, hc, habc, habc'⟩ := spectrum_three
    (wordMatrix_preserves (burauA_isHeckeRep t) ht0 (burauA_squier htc ht0 h1t0) w)
    (squier_pos htc ht0 h1t0 (by rw [hnorm]; nlinarith))
  obtain ⟨r, s, hr, hs, hrs, hrs'⟩ := spectrum_two
    (wordMatrix_preserves (burauB_isHeckeRep t) ht0 (burauB_squier htc ht0 h1t0) w)
    (squier₂_pos htc ht0 (by rw [hnorm]; nlinarith))
  rw [det_wordMatrix (burauA_isHeckeRep t) ht0 det_burauA] at habc'
  rw [det_wordMatrix (burauB_isHeckeRep t) ht0 det_burauB] at hrs'
  -- rescale by `y = x^{-w}`
  set y : ℂ := (x : ℂ)⁻¹ ^ W
  have hyn : ‖y‖ = 1 := by simp [y, norm_zpow, hxn]
  have hyx : y * (x : ℂ) ^ W = 1 := by
    rw [← mul_zpow, inv_mul_cancel₀ hx0, one_zpow]
  have htW : (-t) ^ W = -(x : ℂ) ^ W * (x : ℂ) ^ W := by
    rw [Odd.neg_zpow hodd, neg_mul, ← zpow_add₀ hx0, show t = (x : ℂ) ^ (2 : ℤ) by simp [t],
      ← zpow_mul, two_mul]
  have hy : y = Complex.exp (((-(2 * π / 3) : ℝ)) * Complex.I) := by
    change (x : ℂ)⁻¹ ^ W = _
    have e : ((W : ℝ) : ℂ) * (θ : ℂ) = ((2 * π / 3 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hθW]
    rw [hxi, ← Complex.exp_intCast_mul]
    congr 1
    push_cast at e ⊢
    linear_combination (-Complex.I) * e
  have ur : (-y).re = 1 / 2 := by
    rw [hy, Complex.neg_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have ui : (-y).im = √3 / 2 := by
    rw [hy, Complex.neg_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]; ring
  have hneg : (-(x : ℂ))⁻¹ ^ W = -y := by
    rw [inv_neg, Odd.neg_zpow hodd]
  have nm : ∀ z : ℂ, ‖z‖ = 1 → ‖y * z‖ = 1 := fun z hz ↦ by rw [norm_mul, hyn, hz, one_mul]
  apply no_unitary_trace hd1 hd2 ur ui (nm a ha) (nm b hb) (nm c hc) (nm r hr) (nm s hs)
    (a := y * a) (b := y * b) (c := y * c) (r := y * r) (s := y * s)
  · linear_combination y ^ 3 * habc' + y ^ 3 * htW - y * (y * (x : ℂ) ^ W + 1) * hyx
  · linear_combination y ^ 2 * hrs' + y ^ 2 * htW - (y * (x : ℂ) ^ W + 1) * hyx
  · rw [hneg, hd] at trace
    simp only [traceSum] at trace
    rw [hd] at trace
    push_cast
    linear_combination (-y) * trace + ((d : ℂ) ^ 2 - 1) * y * habc + y * hrs

end WritheBound'

section MFW

/-! ### The Morton–Franks–Williams bound on four strands -/

open LaurentPolynomial

/-- The monomials `v⁻³, v⁻¹, v, v³`. -/
noncomputable def mfwBasis (i : Fin 4) : Homfly := T (2 * (i : ℤ) - 3)

private lemma T_mul_T (m n : ℤ) : (T m * T n : Homfly) = T (m + n) := (T_add m n).symm

/-- **The Morton–Franks–Williams bound** on four strands: `v^{-w} P` lies in the
`ℤ[z^±1]`-span of `v⁻³, v⁻¹, v, v³`. -/
theorem mfw {P : Braid → Homfly} (hP : IsHomflyPT P) (w : List (Fin 3 × Bool)) :
    T (-writhe ⟨3, w⟩) * P ⟨3, w⟩ ∈
      Submodule.span (LaurentPolynomial ℤ) (Set.range mfwBasis) := by
  set N := Submodule.span (LaurentPolynomial ℤ) (Set.range mfwBasis)
  let Φ : List (Fin 3 × Bool) → Homfly := fun w ↦ T (-writhe ⟨3, w⟩) * P ⟨3, w⟩
  have hT : (T (-1) : Homfly) * T 1 = 1 := by rw [T_mul_T]; simp
  have quad : ∀ w₁ w₂ (i : Fin 3), Φ (w₁ ++ (i, true) :: (i, true) :: w₂) =
      (T 1 : LaurentPolynomial ℤ) • Φ (w₁ ++ (i, true) :: w₂) + Φ (w₁ ++ w₂) := by
    intro w₁ w₂ i
    obtain ⟨W, hW⟩ : ∃ W, writhe ⟨3, w₁ ++ w₂⟩ = W := ⟨_, rfl⟩
    have e₂ : writhe ⟨3, w₁ ++ (i, true) :: (i, true) :: w₂⟩ = W + 2 := by
      rw [← hW]; simp only [writhe_append, writhe_cons]; simp; ring
    have e₁ : writhe ⟨3, w₁ ++ (i, true) :: w₂⟩ = W + 1 := by
      rw [← hW]; simp only [writhe_append, writhe_cons]; simp; ring
    simp only [Φ, e₁, e₂, hW, hP.quadratic 3 w₁ w₂ i, smul_eq_C_mul]
    rw [show -(W + 2) = -W + -1 + -1 by ring, show -(W + 1) = -W + -1 by ring]
    simp only [T_add, homflyV, homflyZ, Units.val_mk]
    linear_combination (C (T 1) * T (-W) * T (-1) * P ⟨3, w₁ ++ (i, true) :: w₂⟩ +
      T (-W) * P ⟨3, w₁ ++ w₂⟩ * (T (-1) * T 1 + 1)) * hT
  have H : IsHeckeTrace (T 1 : LaurentPolynomial ℤ) (1 : LaurentPolynomial ℤ) (N.mkQ ∘ Φ) :=
    { cancel := fun w₁ w₂ i ↦ by
        simp only [Function.comp, Φ, hP.isHeckeTrace.cancel, writhe_append, writhe_cons]
        simp
      commute := fun w₁ w₂ i j hij ↦ by
        simp only [Function.comp, Φ, hP.isHeckeTrace.commute w₁ w₂ i j hij, writhe_append,
          writhe_cons]
      braid := fun w₁ w₂ i j hij ↦ by
        simp only [Function.comp, Φ, hP.isHeckeTrace.braid w₁ w₂ i j hij, writhe_append,
          writhe_cons]
      conjugate := fun g w ↦ by
        simp only [Function.comp, Φ, hP.isHeckeTrace.conjugate g w, writhe_append,
          writhe_cons, writhe_nil]
        ring_nf
      quadratic := fun w₁ w₂ i ↦ by
        simp only [Function.comp, quad, map_add, map_smul, one_smul] }
  -- the base values
  have hz : IsUnit homflyZ := IsUnit.of_mul_eq_one (C (T (-1))) (by
    rw [homflyZ, ← map_mul, ← T_add]; simp)
  have hδ : homflyZ * (C (T (-1)) * (T (-1) - T 1)) =
      ((homflyV⁻¹ : Homflyˣ) : Homfly) - (homflyV : Homfly) := by
    rw [← mul_assoc, homflyZ, ← map_mul, ← T_add]; simp [homflyV]
  have base := hP.base_of hz hδ
  have coeffs : ∀ (j : ℤ) (n : Fin 4 → ℤ) (y : Homfly), y = ∑ i, (n i : Homfly) * mfwBasis i →
      C (T j) * y ∈ N := by
    intro j n y hy
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i ↦ T j * (n i : LaurentPolynomial ℤ), ?_⟩
    simp only [smul_eq_C_mul, map_mul, map_intCast, hy, Finset.mul_sum, mul_assoc]
  have hpow : ∀ j : ℕ, (C (T (-1)) * (T (-1) - T 1) : Homfly) ^ j =
      C (T (-(j : ℤ))) * (T (-1) - T 1) ^ j := by
    intro j; rw [mul_pow, ← map_pow, T_pow, mul_neg_one]
  have mem : ∀ β ∈ baseWords, Φ (pos β) ∈ N := by
    intro β hβ
    simp only [Φ, base β hβ, writhe_pos, hpow, mul_left_comm (T _) (C _)]
    simp only [baseWords, List.mem_cons, List.not_mem_nil, or_false] at hβ
    rcases hβ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    on_goal 1 => refine coeffs _ ![1, -3, 3, -1] _ ?_
    on_goal 2 => refine coeffs _ ![1, -2, 1, 0] _ ?_
    on_goal 3 => refine coeffs _ ![1, -2, 1, 0] _ ?_
    on_goal 4 => refine coeffs _ ![1, -2, 1, 0] _ ?_
    on_goal 5 => refine coeffs _ ![1, -1, 0, 0] _ ?_
    on_goal 6 => refine coeffs _ ![1, -1, 0, 0] _ ?_
    on_goal 7 => refine coeffs _ ![1, -1, 0, 0] _ ?_
    on_goal 8 => refine coeffs _ ![1, 0, 0, 0] _ ?_
    all_goals
      simp only [List.length_cons, List.length_nil, Fin.sum_univ_four, mfwBasis]
      norm_num
    all_goals
      ring_nf
      simp only [T_pow, T_mul_T]
      norm_num
    all_goals ring
  have := H.eq_zero (by simp) (fun β hβ ↦ (Submodule.Quotient.mk_eq_zero N).mpr (mem β hβ)) w
  exact (Submodule.Quotient.mk_eq_zero N).mp this

end MFW

section Specialization

/-! ### Specializing the HOMFLY-PT polynomial -/

open LaurentPolynomial

theorem IsSkeinInvariant.of_eq {R : Type*} [CommRing R] {v : Rˣ} {z z' : R} {P : Braid → R}
    (h : IsSkeinInvariant v z P) (e : z = z') : IsSkeinInvariant v z' P := e ▸ h

/-- The constant `1` is a skein invariant when `z = v⁻¹ - v`. -/
theorem one_isSkeinInvariant {R : Type*} [CommRing R] (v : Rˣ) :
    IsSkeinInvariant v (↑v⁻¹ - ↑v) (fun _ ↦ (1 : R)) where
  markov _ _ _ := rfl
  unknot := rfl
  skein _ _ _ _ := by ring

/-- A Laurent polynomial over `ℤ` that vanishes at infinitely many real numbers is zero. -/
theorem eq_zero_of_eval₂_eq_zero (f : LaurentPolynomial ℤ) {S : Set ℝˣ} (hS : S.Infinite)
    (h : ∀ s ∈ S, eval₂ (Int.castRingHom ℝ) s f = 0) : f = 0 := by
  obtain ⟨n, f', hf'⟩ := exists_T_pow f
  have hroots : ∀ s ∈ S, (f'.map (Int.castRingHom ℝ)).IsRoot (s : ℝ) := by
    intro s hs
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← eval₂_toLaurent, hf', map_mul, h s hs,
      zero_mul]
  have hmap : f'.map (Int.castRingHom ℝ) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((hS.image Units.val_injective.injOn).mono (by
      rintro _ ⟨s, hs, rfl⟩; exact hroots s hs))
  have hf0 : f' = 0 := Polynomial.map_injective _ (RingHom.injective_int _) (by simpa using hmap)
  rw [hf0, map_zero] at hf'
  calc f = f * T n * T (-n) := by rw [mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
    _ = 0 := by rw [← hf', zero_mul]

/-- The specialization `v ↦ v₀`, `z ↦ z₀` of `ℤ[v^±1, z^±1]` to `ℝ`. -/
noncomputable def spec (v z : ℝˣ) : Homfly →+* ℝ := eval₂ (eval₂ (Int.castRingHom ℝ) z) v

/-- A specialization of the HOMFLY-PT polynomial agrees on four-braids with every skein
invariant with the same parameters. -/
theorem spec_eq {P : Braid → Homfly} (hP : IsHomflyPT P) {v z : ℝˣ} {Q : Braid → ℝ}
    (hQ : IsSkeinInvariant v z Q) (w : List (Fin 3 × Bool)) :
    spec v z (P ⟨3, w⟩) = Q ⟨3, w⟩ := by
  have h : IsSkeinInvariant v (z : ℝ) (fun b ↦ spec v z (P b)) := by
    convert IsSkeinInvariant.map (spec v z) hP using 1
    · ext; simp [spec, homflyV, eval₂_T]
    · simp [spec, homflyZ, eval₂_T]
    · rfl
  exact IsSkeinInvariant.unique_four z.ne_zero h hQ w

theorem spec_mfw (v z : ℝˣ) (W : ℤ) (c : Fin 4 → LaurentPolynomial ℤ) :
    spec v z (T W * ∑ i, c i • mfwBasis i) =
      (v : ℝ) ^ W * ∑ i, eval₂ (Int.castRingHom ℝ) z (c i) * (v : ℝ) ^ (2 * (i : ℤ) - 3) := by
  have h : ∀ i, spec v z (c i • mfwBasis i) =
      eval₂ (Int.castRingHom ℝ) z (c i) * (v : ℝ) ^ (2 * (i : ℤ) - 3) := fun i ↦ by
    simp [spec, mfwBasis, smul_eq_C_mul]
  rw [map_mul, map_sum]
  simp only [h]
  congr 1
  simp [spec, eval₂_T]

/-- A cubic `∑ aᵢ uⁱ` that agrees with `uᵐ` at four distinct points is `uᵐ`. -/
theorem cubic_unique (a : Fin 4 → ℝ) (m : Fin 4) (u : Fin 4 → ℝ) (hu : Function.Injective u)
    (h : ∀ j, ∑ i, a i * u j ^ (i : ℕ) = u j ^ (m : ℕ)) (i : Fin 4) :
    a i = if i = m then 1 else 0 := by
  let p : Polynomial ℝ :=
    ∑ i, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (m : ℕ)
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hu
    · intro j; simp [p, Polynomial.eval_finsetSum, h j]
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := 3)
          fun i _ ↦ ?_) (by norm_num)
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · rw [Polynomial.natDegree_X_pow]; omega
  have := congrArg (fun q : Polynomial ℝ ↦ q.coeff (i : ℕ)) hp
  simp only [p, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at this
  simp only [Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_eq_zero] at this
  rw [this]

/-- Rewriting a specialization of the MFW expansion as a cubic in `u = v²`. -/
theorem spec_cubic {v : ℝ} (hv : v ≠ 0) (m : Fin 4) (a : Fin 4 → ℝ)
    (h : v ^ (3 - 2 * (m : ℤ)) * ∑ i, a i * v ^ (2 * (i : ℤ) - 3) = 1) :
    ∑ i, a i * (v ^ 2) ^ (i : ℕ) = (v ^ 2) ^ (m : ℕ) := by
  simp only [Fin.sum_univ_four] at h ⊢
  fin_cases m <;> norm_num [zpow_neg] at h ⊢ <;> field_simp at h ⊢ <;> linear_combination h

end Specialization

section TheoremTwo

/-! ### Theorem 2 from Theorem 3 -/

open LaurentPolynomial

private lemma infinite_of_strictMono {S : Set ℝˣ} (f : ℕ → ℝˣ)
    (hf : StrictMono fun n ↦ (f n : ℝ)) (h : ∀ n, f n ∈ S) : S.Infinite :=
  Set.infinite_of_injective_forall_mem (fun _ _ hab ↦ hf.injective (congrArg Units.val hab)) h

private lemma sub_inv_ne_zero {x : ℝ} (hx : 2 ≤ x) : x - x⁻¹ ≠ 0 := by
  have := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < x)
  linarith

/-- If a closed four-braid of writhe `±1` or `±3` has trivial Jones polynomial, then its
HOMFLY-PT polynomial is trivial by the degree bound and four specializations. -/
theorem homfly_eq_one {P : Braid → Homfly} {V : Braid → LaurentPolynomial ℤ}
    (hP : IsHomflyPT P) (hV : IsJones V) {w : List (Fin 3 × Bool)}
    (h1 : V ⟨3, w⟩ = 1) (hW : writhe ⟨3, w⟩ ∈ ({-3, -1, 1, 3} : Set ℤ)) : P ⟨3, w⟩ = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin 4, writhe ⟨3, w⟩ = 3 - 2 * (m : ℤ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with h | h | h | h
    · exact ⟨3, by simp [h]⟩
    · exact ⟨2, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (mfw hP w)
  have hP' : P ⟨3, w⟩ = T (writhe ⟨3, w⟩) * ∑ i, c i • mfwBasis i := by
    rw [hc, ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
  -- the values `z = x - x⁻¹` for `x ≥ 2`
  let S : Set ℝˣ := {z | ∃ x : ℝ, 2 ≤ x ∧ (z : ℝ) = x - x⁻¹}
  have hS : S.Infinite := by
    refine infinite_of_strictMono (fun n ↦ Units.mk0 (((n : ℝ) + 2) - ((n : ℝ) + 2)⁻¹)
      (sub_inv_ne_zero (by linarith [n.cast_nonneg (α := ℝ)]))) ?_
      (fun n ↦ ⟨(n : ℝ) + 2, by linarith [n.cast_nonneg (α := ℝ)], rfl⟩)
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    simp only [Units.val_mk0]
    push_cast
    have : ((n : ℝ) + 1 + 2)⁻¹ < ((n : ℝ) + 2)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by linarith)
    linarith
  have key : ∀ z ∈ S, ∀ i, eval₂ (Int.castRingHom ℝ) z (c i) = if i = m then 1 else 0 := by
    rintro z ⟨x, hx, hzx⟩ i
    have hx0 : x ≠ 0 := by positivity
    let xU : ℝˣ := Units.mk0 x hx0
    have hzx' : (z : ℝ) = (xU : ℝ) - (xU : ℝ)⁻¹ := hzx
    have one : ∀ (v : ℝˣ) (Q : Braid → ℝ), IsSkeinInvariant v z Q → Q ⟨3, w⟩ = 1 →
        ∑ i, eval₂ (Int.castRingHom ℝ) z (c i) * ((v : ℝ) ^ 2) ^ (i : ℕ) =
          ((v : ℝ) ^ 2) ^ (m : ℕ) := by
      intro v Q hQ hQ1
      apply spec_cubic v.ne_zero m
      rw [← hm, ← spec_mfw, ← hP', spec_eq hP hQ, hQ1]
    -- Replacing x by -x⁻¹ fixes z and gives the reciprocal pair of roots in v².
    let vs : Fin 4 → ℝˣ := ![(-xU⁻¹) ^ 2, xU⁻¹, -xU, xU ^ 2]
    have hvs : ∀ j, ∑ i, eval₂ (Int.castRingHom ℝ) z (c i) * ((vs j : ℝ) ^ 2) ^ (i : ℕ) =
        ((vs j : ℝ) ^ 2) ^ (m : ℕ) := by
      intro j
      fin_cases j
      · exact one _ _ ((hV.eval (-xU⁻¹)).of_eq (by rw [hzx']; simp; ring)) (by simp [h1])
      · exact one _ _ ((one_isSkeinInvariant xU⁻¹).of_eq (by rw [hzx']; simp)) rfl
      · exact one _ _ ((one_isSkeinInvariant (-xU)).of_eq (by rw [hzx']; simp; ring)) rfl
      · exact one _ _ ((hV.eval xU).of_eq hzx'.symm) (by simp [h1])
    refine cubic_unique _ m (fun j ↦ (vs j : ℝ) ^ 2) ?_ hvs i
    have ha : 0 < x⁻¹ := by positivity
    have ha1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hx1 : 1 < x ^ 2 := by nlinarith
    have ha2 : x⁻¹ ^ 2 < 1 := by nlinarith
    have hu : (fun j ↦ (vs j : ℝ) ^ 2) = ![(x⁻¹ ^ 2) ^ 2, x⁻¹ ^ 2, x ^ 2, (x ^ 2) ^ 2] := by
      funext j; fin_cases j <;> simp [vs, xU]
    rw [hu]
    apply StrictMono.injective
    rw [Fin.strictMono_iff_lt_succ]
    intro j
    fin_cases j
    · change (x⁻¹ ^ 2) ^ 2 < x⁻¹ ^ 2; nlinarith [pow_pos ha 2]
    · change x⁻¹ ^ 2 < x ^ 2; nlinarith
    · change x ^ 2 < (x ^ 2) ^ 2; nlinarith
  have hc' : ∀ i, c i = if i = m then 1 else 0 := by
    intro i
    apply sub_eq_zero.mp
    apply eq_zero_of_eval₂_eq_zero _ hS
    intro z hz
    rw [map_sub, key z hz i]
    split_ifs <;> simp
  rw [hP', hm]
  simp only [hc', ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, mfwBasis, ← T_add]
  ring_nf
  exact T_zero

/-- Conversely, a trivial HOMFLY-PT polynomial specializes to a trivial Jones polynomial. -/
theorem jones_eq_one {P : Braid → Homfly} {V : Braid → LaurentPolynomial ℤ}
    (hP : IsHomflyPT P) (hV : IsJones V) {w : List (Fin 3 × Bool)} (h1 : P ⟨3, w⟩ = 1) :
    V ⟨3, w⟩ = 1 := by
  apply sub_eq_zero.mp
  refine eq_zero_of_eval₂_eq_zero _ (S := {x : ℝˣ | 2 ≤ (x : ℝ)})
    (infinite_of_strictMono (fun n ↦ Units.mk0 ((n : ℝ) + 2) (by positivity))
      (fun _ _ hab ↦ by simpa using hab) (fun n ↦ by simp)) ?_
  intro x hx
  have hz := sub_inv_ne_zero hx
  have := spec_eq hP ((hV.eval x).of_eq (rfl : _ = ((Units.mk0 _ hz : ℝˣ) : ℝ))) w
  rw [h1, map_one] at this
  rw [map_sub, ← this, map_one, sub_self]

/-- **Theorem 2 from Theorem 3.** The writhe residues of Theorem 3, the writhe bound
`|w| < 17`, and the Morton–Franks–Williams bound together give Theorem 2. -/
theorem jonesIffHomflyOnFourBraids_of (h2 : TenthRootWritheResidues) :
    JonesIffHomflyOnFourBraids := by
  intro P V hP hV b hb hk
  have wr : ∀ w, IsKnot ⟨3, w⟩ → V ⟨3, w⟩ = 1 → writhe ⟨3, w⟩ ∈ ({-3, -1, 1, 3} : Set ℤ) := by
    intro w hk h1
    have hlt := abs_lt.mp (abs_writhe_lt hV hk h1)
    let x : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / 10)) (Complex.exp_ne_zero _)
    have hprim : IsPrimitiveRoot ((x : ℂ) ^ 2) 10 := by
      convert Complex.isPrimitiveRoot_exp 10 (by norm_num) using 1
      rw [Units.val_mk0, ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
    have hmod := h2 V hV ⟨3, w⟩ rfl hk x hprim (by simp [h1])
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmod ⊢
    omega
  obtain ⟨n, w⟩ := b
  obtain ⟨w', hm, hk'⟩ := exists_four_strands (3 - n) n w (by simp at hb; omega)
  have hk3 := hk' hk
  have eP := hP.markov _ _ hm
  have eV := hV.markov _ _ hm
  refine ⟨⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩, fun h3 h1 ↦ ?_⟩
  · rw [eV] at h1
    rw [eP]
    exact homfly_eq_one hP hV h1 (wr w' hk3 h1)
  · rw [eP] at h1
    rw [eV]
    exact jones_eq_one hP hV h1
  · simp only at h3
    subst h3
    exact wr w hk h1

end TheoremTwo

end LittleGrasshopper.FourBraid
