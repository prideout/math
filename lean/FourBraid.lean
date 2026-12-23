/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Basic
public import FourBraid.Cases
public import FourBraid.Congruence
public import FourBraid.Growth
public import FourBraid.Values

/-!
# How Many Jones Derivatives Detect the Unknot?

Formalization of Note 0009. Theorem 1 treats two, three and four strands.

* `FourBraid.Values` proves `valueDetectsOnTwoBraids` and `matchValuesOnThreeBraids`.
* `FourBraid.ThreeDetection` proves `secondDetectsOnThreeBraids`. The normal form is in
  `ThreeWords`, the trace formulas in `LaurentTrace`, and the second derivative and diagonal
  terms in `Second` and `ThreeTrace`.
* `matchOnFourBraids` below combines the braid construction (`TwistWords`), divisibility
  (`Congruence`), and unboundedness at t = 4 (`Growth`).

`FourBraid.Basic` contains Lemma 1, unitarity of the Burau matrices, the writhe bound
and the derivation of Theorem 2 from Theorem 3. The proof of Theorem 3 works in
the ring `𝒪 = ℤ[q]` of fifth roots of unity.

* `FourBraid.Cyclo`: the ring `𝒪`, its complex embeddings, conjugation and reduction modulo
  `ρ = 1 - q`.
* `FourBraid.Integral`: the Burau matrices over `𝒪`, normalized to determinant `1`, and
  Squier's forms over `𝒪`.
* `FourBraid.Unitary`: the nine values of the folded trace `b`, normal forms modulo `ρ`, and
  the quartic test.
* `FourBraid.Local`: the cases `b = -2` and `b = s`.
* `FourBraid.Eigen`: the norm of an eigenvector, and the cases `b = -1` and `b = 1 + s`.
* `FourBraid.Cases`: identity (5), the inverse braid, and the twenty-seven cases.
-/

@[expose] public section

namespace LittleGrasshopper.FourBraid

open LaurentPolynomial

/-- **Theorem 1, four strands.** There are four-braid knots with V − 1 divisible
by any prescribed power of t^N − 1 and |V(4)| arbitrarily large. No knot on three
or fewer strands has the same Jones polynomial as one of these examples. -/
theorem matchOnFourBraids {V : Braid → LaurentPolynomial ℤ} (hV : IsJones V)
    (N r : ℕ) (hN : 0 < N) (C : ℝ) :
    ∃ b : Braid, b.1 = 3 ∧ IsKnot b ∧ V b ≠ 1 ∧
      ((T 2 : LaurentPolynomial ℤ) ^ N - 1) ^ r ∣ V b - 1 ∧ C < |atFour (V b)| ∧
      ∀ c : Braid, c.1 ≤ 2 → IsKnot c → V b ≠ V c := by
  obtain ⟨k, hk⟩ := Twist.unbounded hV hN (r + 3 + 1) (max C 1)
  let b := Twist.closure (2 * N * k) (r + 3 + 1)
  have hv : V b ≠ 1 := by
    have h : 1 < |atFour (V b)| := lt_of_le_of_lt (le_max_right _ _) hk
    intro h1
    simp [h1] at h
  have hd := Twist.match_modulus hV N k (r + 3) (r + 3) Nat.lt_two_pow_self
  have div {a : LaurentPolynomial ℤ} {m : ℕ} (ha : a ∣ Twist.modulus N) (hm : m ≤ r + 3) :
      a ^ m ∣ V b - 1 :=
    (pow_dvd_pow_of_dvd ha m).trans ((pow_dvd_pow _ hm).trans hd)
  refine ⟨b, rfl, Twist.knot ((even_two_mul N).mul_right k) _, hv,
    div (Twist.required_dvd N) (by omega), lt_of_le_of_lt (le_max_left _ _) hk, ?_⟩
  intro c hc hkc he
  have hz : jonesSecond (V b) = 0 :=
    LaurentTrace.second_eq_zero (div (sub_one_dvd_pow_sub_one (T 4) N) (by omega))
  rw [he] at hz
  have hu := (secondDetectsOnThreeBraids hV hc hkc).mp hz
  exact hv (he.trans ((IsSkeinInvariant.markov hV _ _ hu).trans (IsSkeinInvariant.unknot hV)))

open Cyclo

/-- **Theorem 3.** If a four-braid of writhe `w` closes to a knot `K` and
`V_K(ζ) = 1` for a primitive tenth root of unity `ζ = x²`, then `w ≡ ±1, ±3 (mod 20)`. -/
theorem tenthRootWritheResidues : TenthRootWritheResidues := by
  intro V hV b hb hk x hx h1
  obtain ⟨n, w⟩ := b
  obtain rfl : n = 3 := hb
  obtain ⟨k, hk'⟩ := odd_writhe_of_isKnot hk
  have hid : Id5 w k := id5 hV hx h1 hk'
  have h₁ := not_mod_twenty hk' hid
  have h₂ := not_mod_twenty (by rw [wr_winv, wr]; omega) (id5_winv hid)
  rw [wr_winv] at h₂
  simp only [wr] at h₁ h₂
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- **Theorem 2.** For a knot of braid index at most four, the Jones polynomial is `1`
if and only if the HOMFLY-PT polynomial is `1`. In that case every four-braid closing
to the knot has writhe `±1` or `±3`. -/
theorem jonesIffHomflyOnFourBraids : JonesIffHomflyOnFourBraids :=
  jonesIffHomflyOnFourBraids_of tenthRootWritheResidues

end LittleGrasshopper.FourBraid
