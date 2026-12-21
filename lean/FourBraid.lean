/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import FourBraid.Basic
public import FourBraid.Cases

/-!
# The Jones and HOMFLY-PT Unknot Conjectures Coincide on Four-Braids

Formalization of Note 0009. The statements, Lemma 1, the unitarity of the Burau matrices, the
writhe bound and the derivation of Theorem 1 from Theorem 2 are in `FourBraid.Basic`. The proof
of Theorem 2 works in the ring `𝒪 = ℤ[q]` of fifth roots of unity:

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

open Cyclo

/-- **Theorem 2.** If a four-braid of writhe `w` closes to a knot `K` and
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

/-- **Theorem 1.** For a knot of braid index at most four, the Jones polynomial is `1`
if and only if the HOMFLY-PT polynomial is `1`. In that case every four-braid closing
to the knot has writhe `±1` or `±3`. -/
theorem jonesIffHomflyOnFourBraids : JonesIffHomflyOnFourBraids :=
  jonesIffHomflyOnFourBraids_of tenthRootWritheResidues

end LittleGrasshopper.FourBraid
