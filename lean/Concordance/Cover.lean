/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.Fox
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Lemma 2: the homology of the five-fold branched cover

`G_K` is the cokernel of the `55 × 55` integer relation matrix of the five-fold cyclic
branched cover of `12n846`: generators `e_{j,k}` (`j < 11`, `k ∈ ℤ/5`, with `e_{11,k} = 0`)
and relations `e_{a,k} + e_{b,k+1} - e_{a,k+1} - e_{g,k} = 0` for the first eleven Wirtinger
triples `(a, b, g)`. The deck shift is `τ : e_{j,k} ↦ e_{j,k+1}`.

**Lemma 2** (`lemma2`): the characters `U₀(e_{j,k}) = u_j αᵏ` and `V₀(e_{j,k}) = v_j βᵏ`
(`α = 210`, `β = 464`) identify `G_K` with `𝔽₇₀₁²`, and `U₀ ∘ τ = α U₀`, `V₀ ∘ τ = β V₀`.
Injectivity is checked by integer certificates: explicit combinations of the relations.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

/-- Indices `(j, k)`, `j < 11`, of the generators `e_{j,k}`. -/
abbrev Gen : Type := Fin 11 × Fin 5

/-- The generator `e_{j,k}` as an integer vector (`e_{11,k} = 0`). -/
def gen (j : Fin 12) (k : Fin 5) : Gen → ℤ := fun q ↦ if q.1.castSucc = j ∧ q.2 = k then 1 else 0

/-- The lifted Wirtinger relation `e_{a,k} + e_{b,k+1} - e_{a,k+1} - e_{g,k}`. -/
def relVec (i : Fin 11) (k : Fin 5) : Gen → ℤ :=
  gen (ta i) k + gen (tb i) (k + 1) - gen (ta i) (k + 1) - gen (tg i) k

/-- The span of the `55` lifted relations. -/
def relations : Submodule ℤ (Gen → ℤ) :=
  Submodule.span ℤ (Set.range fun p : Fin 11 × Fin 5 ↦ relVec p.1 p.2)

/-- `G_K = H₁(B₅(12n846); ℤ)`, presented as the cokernel of the relation matrix. -/
abbrev GK : Type := (Gen → ℤ) ⧸ relations

/-- The class of `e_{j,k}` in `G_K`. -/
def e (j : Fin 12) (k : Fin 5) : GK := Submodule.Quotient.mk (gen j k)

/-! ### The deck shift -/

/-- `e_{j,k} ↦ e_{j,k+1}` on the free module. -/
def shiftLin : (Gen → ℤ) →ₗ[ℤ] (Gen → ℤ) where
  toFun x q := x (q.1, q.2 - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftLin_gen (j : Fin 12) (k : Fin 5) : shiftLin (gen j k) = gen j (k + 1) := by
  funext q
  simp only [shiftLin, LinearMap.coe_mk, AddHom.coe_mk, gen, sub_eq_iff_eq_add]

theorem shiftLin_relVec (i : Fin 11) (k : Fin 5) : shiftLin (relVec i k) = relVec i (k + 1) := by
  simp only [relVec, map_sub, map_add, shiftLin_gen]

theorem relations_le_comap : relations ≤ relations.comap shiftLin := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, shiftLin_relVec]
  exact Submodule.subset_span ⟨(p.1, p.2 + 1), rfl⟩

/-- The deck transformation `τ` of `G_K`. -/
def τ : GK →ₗ[ℤ] GK := relations.mapQ relations shiftLin relations_le_comap

theorem τ_e (j : Fin 12) (k : Fin 5) : τ (e j k) = e j (k + 1) := by
  simp [τ, e, shiftLin_gen]

/-! ### The eigencharacters -/

/-- `α = 210`, an element of order `5` in `𝔽₇₀₁ˣ`. -/
def α : ZMod 701 := 210

/-- `β = 464 = α⁻¹`. -/
def β : ZMod 701 := 464

/-- The strand vector `u` of `U₀`. -/
def uN : Fin 12 → ℕ := ![116, 674, 566, 539, 540, 541, 650, 681, 6, 2, 1, 0]

/-- The strand vector `v` of `V₀`. -/
def vN : Fin 12 → ℕ := ![526, 26, 135, 161, 162, 163, 55, 168, 141, 2, 1, 0]

/-- The linear form `e_{j,k} ↦ w_j λᵏ` on the free module. -/
def evalForm (w : Fin 12 → ℕ) (lam : ZMod 701) : (Gen → ℤ) →ₗ[ℤ] ZMod 701 where
  toFun x := ∑ q : Gen, (x q : ZMod 701) * ((w q.1.castSucc : ZMod 701) * lam ^ (q.2 : ℕ))
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

theorem evalForm_gen (w : Fin 12 → ℕ) (hw : w 11 = 0) (lam : ZMod 701) (j : Fin 12)
    (k : Fin 5) : evalForm w lam (gen j k) = (w j : ZMod 701) * lam ^ (k : ℕ) := by
  simp only [evalForm, LinearMap.coe_mk, AddHom.coe_mk, gen]
  rw [Fintype.sum_prod_type]
  induction j using Fin.lastCases with
  | last =>
    simp only [Fin.castSucc_ne_last, false_and, ite_false, Int.cast_zero, zero_mul,
      Finset.sum_const_zero]
    simp [show (Fin.last 11 : Fin 12) = 11 from rfl, hw]
  | cast j =>
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Fin.castSucc_inj, hb]
    · simp

/-- The relation check `(1 - λ) w_a + λ w_b - w_g = 0`, entry by entry. -/
theorem evalForm_relVec (w : Fin 12 → ℕ) (hw : w 11 = 0) (lam : ZMod 701)
    (h : ∀ i : Fin 11, ∀ k : Fin 5, (w (ta i) : ZMod 701) * lam ^ (k : ℕ) +
      w (tb i) * lam ^ ((k + 1 : Fin 5) : ℕ) - w (ta i) * lam ^ ((k + 1 : Fin 5) : ℕ) -
      w (tg i) * lam ^ (k : ℕ) = 0) (i : Fin 11) (k : Fin 5) :
    evalForm w lam (relVec i k) = 0 := by
  simp only [relVec, map_sub, map_add, evalForm_gen w hw]
  exact h i k

theorem relations_le_ker (w : Fin 12 → ℕ) (hw : w 11 = 0) (lam : ZMod 701)
    (h : ∀ i : Fin 11, ∀ k : Fin 5, (w (ta i) : ZMod 701) * lam ^ (k : ℕ) +
      w (tb i) * lam ^ ((k + 1 : Fin 5) : ℕ) - w (ta i) * lam ^ ((k + 1 : Fin 5) : ℕ) -
      w (tg i) * lam ^ (k : ℕ) = 0) : relations ≤ LinearMap.ker (evalForm w lam) := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  exact evalForm_relVec w hw lam h p.1 p.2

theorem relU : ∀ i : Fin 11, ∀ k : Fin 5, (uN (ta i) : ZMod 701) * α ^ (k : ℕ) +
    uN (tb i) * α ^ ((k + 1 : Fin 5) : ℕ) - uN (ta i) * α ^ ((k + 1 : Fin 5) : ℕ) -
    uN (tg i) * α ^ (k : ℕ) = 0 := by decide +kernel

theorem relV' : ∀ i : Fin 11, ∀ k : Fin 5, (vN (ta i) : ZMod 701) * β ^ (k : ℕ) +
    vN (tb i) * β ^ ((k + 1 : Fin 5) : ℕ) - vN (ta i) * β ^ ((k + 1 : Fin 5) : ℕ) -
    vN (tg i) * β ^ (k : ℕ) = 0 := by decide +kernel

/-- The character `U₀ : e_{j,k} ↦ u_j αᵏ`. -/
def U0 : GK →+ ZMod 701 :=
  (relations.liftQ (evalForm uN α) (relations_le_ker uN rfl α relU)).toAddMonoidHom

/-- The character `V₀ : e_{j,k} ↦ v_j βᵏ`. -/
def V0 : GK →+ ZMod 701 :=
  (relations.liftQ (evalForm vN β) (relations_le_ker vN rfl β relV')).toAddMonoidHom

theorem U0_e (j : Fin 12) (k : Fin 5) : U0 (e j k) = (uN j : ZMod 701) * α ^ (k : ℕ) :=
  evalForm_gen uN rfl α j k

theorem V0_e (j : Fin 12) (k : Fin 5) : V0 (e j k) = (vN j : ZMod 701) * β ^ (k : ℕ) :=
  evalForm_gen vN rfl β j k

theorem α_pow_succ (k : Fin 5) : α ^ ((k + 1 : Fin 5) : ℕ) = α * α ^ (k : ℕ) := by
  fin_cases k <;> decide

theorem β_pow_succ (k : Fin 5) : β ^ ((k + 1 : Fin 5) : ℕ) = β * β ^ (k : ℕ) := by
  fin_cases k <;> decide

/-- Two additive maps out of `G_K` agree if they agree on the generators `e_{j,k}`. -/
theorem GK_hom_ext {M : Type*} [AddCommGroup M] {f g : GK →+ M}
    (h : ∀ (j : Fin 11) (k : Fin 5), f (e j.castSucc k) = g (e j.castSucc k)) : f = g := by
  apply AddMonoidHom.toIntLinearMap_injective
  apply Submodule.linearMap_qext
  apply LinearMap.pi_ext'
  intro q
  apply LinearMap.ext_ring
  have hq : (LinearMap.single ℤ (fun _ : Gen ↦ ℤ) q) 1 = gen q.1.castSucc q.2 := by
    funext q'
    simp only [LinearMap.coe_single, Pi.single_apply, gen, Fin.castSucc_inj]
    rcases q with ⟨j, k⟩
    rcases q' with ⟨j', k'⟩
    simp [Prod.ext_iff]
  simp only [LinearMap.coe_comp, Function.comp_apply, hq, AddMonoidHom.coe_toIntLinearMap]
  exact h q.1 q.2

theorem U0_τ (x : GK) : U0 (τ x) = α * U0 x := by
  have : U0.comp τ.toAddMonoidHom = (AddMonoidHom.mulLeft α).comp U0 :=
    GK_hom_ext fun j k ↦ by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        τ_e, U0_e, AddMonoidHom.coe_mulLeft, α_pow_succ]
      ring
  exact DFunLike.congr_fun this x

theorem V0_τ (x : GK) : V0 (τ x) = β * V0 x := by
  have : V0.comp τ.toAddMonoidHom = (AddMonoidHom.mulLeft β).comp V0 :=
    GK_hom_ext fun j k ↦ by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
        τ_e, V0_e, AddMonoidHom.coe_mulLeft, β_pow_succ]
      ring
  exact DFunLike.congr_fun this x

/-! ### Integer certificates -/

/-- Entry `(j, k)` of the combination `Σ_{i,k'} c_{i,k'} r_{i,k'}` of the lifted relations. -/
def combo (c : Fin 11 × Fin 5 → ℤ) (q : Gen) : ℤ :=
  ∑ i : Fin 11, ((if q.1.castSucc = ta i then c (i, q.2) - c (i, q.2 - 1) else 0) +
    (if q.1.castSucc = tb i then c (i, q.2 - 1) else 0) -
    (if q.1.castSucc = tg i then c (i, q.2) else 0))

theorem combo_eq (c : Fin 11 × Fin 5 → ℤ) :
    combo c = ∑ p : Fin 11 × Fin 5, c p • relVec p.1 p.2 := by
  funext q
  have h1 : ∀ k : Fin 5, (q.2 = k + 1) ↔ (k = q.2 - 1) := fun k ↦ by
    rw [eq_sub_iff_add_eq, eq_comm]
  simp only [combo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, relVec, gen, Pi.add_apply,
    Pi.sub_apply, Fintype.sum_prod_type, h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_and, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> ring

theorem combo_mem (c : Fin 11 × Fin 5 → ℤ) : combo c ∈ relations := by
  rw [combo_eq]
  exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

/-- Integer certificates: coefficients of the relations, indexed by `5 i + k`. -/
def certs : List (List ℤ) := [
  -- c701_0
    [77, 77, -53, -48, -53, 55, -28, 0, 28, -55, 55, -132, 4, 24, 49, 0, 0, 0, 0, 0, -59, -73, -73,
     -59, -437, 319, -87, -73, -45, -114, 4, -106, 54, 50, -2, -132, 4, 24, 49, 55, -77, -77, 53,
     48, 53, 187, -6, -25, -20, -136, 378, -14, 0, 14, -378],
  -- c701_1
    [-53, 77, 77, -53, -48, -55, 55, -28, 0, 28, 49, 55, -132, 4, 24, 0, 0, 0, 0, 0, -437, -59,
     -73, -73, -59, -114, 319, -87, -73, -45, -2, 4, -106, 54, 50, 55, -132, 4, 24, 49, 53, -77,
     -77, 53, 48, -136, 187, -6, -25, -20, -378, 378, -14, 0, 14],
  -- tauU
    [-909, -25439, -6979, 16841, 16486, 2641, -6475, 5332, -3976, 2478, -16983, 8293, 24388, -4260,
     -11438, 0, 0, 0, 0, 0, 90715, 21037, 24019, 22031, 72725, -23544, -48009, 27001, 20043, 24509,
     -142, 14200, 12382, -17338, -9102, 8293, 24388, -4260, -11438, -16983, 909, 25439, 6979,
     -16841, -16486, -746, -34555, 4828, 7533, 22940, 17990, -69678, 2982, -1988, 50694],
  -- tauV
    [-9375, -15270, 4620, 9750, 10275, -5913, 1782, 1275, -4284, 7140, -10629, 17694, 5379, -3864,
     -8580, 0, 0, 0, 0, 0, 28830, 13794, 14466, 12324, 69486, -43611, -1173, 15138, 10182, 19464,
     -516, 16026, -3450, -10104, -1956, 17694, 5379, -3864, -8580, -10629, 9375, 15270, -4620,
     -9750, -10275, -22428, -7575, 4113, 4191, 21699, -40656, -15036, 672, -2142, 57162],
  -- g0
    [-11061, -31387, 1278, 20348, 20823, -5220, -1564, 4378, -7036, 9442, -21481, 24568, 19634,
     -6656, -16065, 0, 0, 0, 0, 0, 83153, 27568, 29757, 26239, 119031, -62331, -28017, 31946,
     22721, 35681, -692, 26009, 3005, -21007, -7315, 24568, 19634, -6656, -16065, -21481, 11061,
     31387, -1278, -20348, -20822, -25723, -27731, 7220, 8934, 37300, -35878, -55585, 2189, -3518,
     92792],
  -- g1
    [-3188, -82516, -22531, 54490, 53746, 8184, -20642, 17086, -12920, 8292, -55279, 27346, 78703,
     -13515, -37255, 0, 0, 0, 0, 0, 293889, 69687, 78230, 71770, 237646, -77630, -154515, 86773,
     65310, 80062, -625, 46470, 39766, -56023, -29588, 27346, 78703, -13515, -37255, -55279, 3188,
     82516, 22531, -54490, -53746, -3297, -111342, 15197, 24484, 74958, 56243, -224202, 8543,
     -6460, 165876],
  -- g2
    [-4958, -73023, -17802, 48139, 47645, 5434, -16903, 14660, -11894, 8703, -49018, 27274, 67413,
     -12289, -33380, 0, 0, 0, 0, 0, 253865, 61900, 69230, 63283, 216520, -75817, -130065, 76560,
     57336, 71986, -652, 42932, 32561, -49512, -25329, 27274, 67413, -12289, -33380, -49018, 4958,
     73023, 17802, -48139, -47645, -8227, -95360, 13761, 21585, 68242, 37345, -191965, 7330, -5947,
     153237],
  -- g3
    [-5376, -70608, -16632, 46525, 46092, 4763, -15973, 14050, -11626, 8786, -47424, 27208, 64576,
     -11972, -32388, -1, 0, 0, 0, 0, 243781, 59916, 66941, 61128, 211051, -75246, -123949, 73966,
     55315, 69914, -657, 42004, 30769, -47857, -24259, 27208, 64576, -11972, -32388, -47424, 5376,
     70608, 16632, -46525, -46092, -9399, -91344, 13391, 20849, 66504, 32730, -183865, 7025, -5813,
     149923],
  -- g4
    [-5400, -70763, -16656, 46626, 46193, 4762, -16000, 14078, -11654, 8813, -47528, 27286, 64704,
     -12000, -32461, 0, 0, 0, 0, 0, 244277, 60048, 67087, 61260, 211547, -75452, -124181, 74126,
     55433, 70073, -659, 42107, 30821, -47961, -24307, 27286, 64704, -12000, -32461, -47528, 5400,
     70763, 16656, -46626, -46193, -9451, -91525, 13422, 20894, 66660, 32729, -184229, 7039, -5827,
     150287],
  -- g5
    [-5424, -70917, -16680, 46727, 46294, 4762, -16027, 14106, -11682, 8840, -47632, 27363, 64832,
     -12028, -32534, 0, 0, 0, 0, 0, 244773, 60180, 67233, 61392, 212044, -75657, -124413, 74286,
     55551, 70232, -661, 42209, 30873, -48065, -24355, 27363, 64832, -12028, -32534, -47632, 5424,
     70917, 16680, -46727, -46294, -9502, -91706, 13453, 20939, 66816, 32729, -184593, 7053, -5841,
     150652],
  -- g6
    [-3678, -80564, -21433, 53179, 52496, 7512, -19793, 16560, -12736, 8457, -53997, 27512, 76250,
     -13282, -36482, 0, 0, 0, 0, 0, 285293, 68099, 76379, 70011, 233667, -77676, -149095, 84659,
     63643, 78468, -636, 45849, 38130, -54680, -28662, 27512, 76250, -13282, -36482, -53997, 3678,
     80564, 21433, -53179, -52496, -4623, -107869, 14920, 23883, 73689, 51626, -217194, 8280,
     -6368, 163656],
  -- g7
    [-6078, -88044, -21364, 58037, 57449, 6467, -20316, 17654, -14362, 10557, -59106, 33028, 81175,
     -14832, -40265, 0, 0, 0, 0, 0, 305793, 74643, 83470, 76289, 261347, -91745, -156507, 92297,
     69108, 86846, -791, 51848, 39136, -59693, -30499, 33028, 81175, -14832, -40265, -59105, 6078,
     88044, 21364, -58037, -57449, -10168, -114827, 16606, 26021, 82368, 44446, -231150, 8827,
     -7181, 185058],
  -- g8
    [-2866, -5373, 1191, 3446, 3602, -1716, 353, 540, -1414, 2237, -3722, 5604, 2344, -1289, -2937,
     0, 0, 0, 0, 0, 11408, 4824, 5094, 4387, 23204, -13909, -1760, 5364, 3680, 6624, -163, 5275,
     -682, -3566, -863, 5604, 2344, -1289, -2937, -3722, 2866, 5373, -1191, -3446, -3602, -6819,
     -3304, 1378, 1492, 7253, -11796, -6584, 270, -707, 18817],
  -- g9
    [-48, -308, -48, 202, 202, 0, -54, 56, -56, 54, -208, 154, 256, -56, -146, 0, 0, 0, 0, 0, 992,
     264, 292, 264, 993, -411, -464, 320, 236, 318, -4, 204, 104, -208, -96, 154, 256, -56, -146,
     -208, 48, 308, 48, -202, -202, -102, -362, 62, 90, 312, -1, -728, 28, -28, 729],
  -- g10
    [-24, -154, -24, 101, 101, 0, -27, 28, -28, 27, -104, 77, 128, -28, -73, 0, 0, 0, 0, 0, 496,
     132, 146, 132, 496, -205, -232, 160, 118, 159, -2, 102, 52, -104, -48, 77, 128, -28, -73,
     -104, 24, 154, 24, -101, -101, -51, -181, 31, 45, 156, 0, -364, 14, -14, 364]
  ]

/-- The `n`-th certificate as a function. -/
def certFun (n : ℕ) (p : Fin 11 × Fin 5) : ℤ := (certs.getD n []).getD (5 * p.1 + p.2) 0

/-- A lift of `e_U` (with `U₀ = 1`, `V₀ = 0`). -/
def liftU : Gen → ℤ := 471 • gen 10 0 + 632 • gen 10 1

/-- A lift of `e_V` (with `U₀ = 0`, `V₀ = 1`). -/
def liftV : Gen → ℤ := 231 • gen 10 0 + 69 • gen 10 1

theorem cert_701_0 : combo (certFun 0) = 701 • gen 10 0 := by decide +kernel

theorem cert_701_1 : combo (certFun 1) = 701 • gen 10 1 := by decide +kernel

theorem cert_τU : combo (certFun 2) = shiftLin liftU - 210 • liftU := by decide +kernel

theorem cert_τV : combo (certFun 3) = shiftLin liftV - 464 • liftV := by decide +kernel

theorem cert_gen : ∀ j : Fin 11, combo (certFun (4 + j)) =
    gen j.castSucc 0 - uN j.castSucc • liftU - vN j.castSucc • liftV := by decide +kernel

/-! ### Lemma 2 -/

/-- `e_U`, with `U₀(e_U) = 1` and `V₀(e_U) = 0`. -/
def eU : GK := Submodule.Quotient.mk liftU

/-- `e_V`, with `U₀(e_V) = 0` and `V₀(e_V) = 1`. -/
def eV : GK := Submodule.Quotient.mk liftV

theorem mk_combo (n : ℕ) : (Submodule.Quotient.mk (combo (certFun n)) : GK) = 0 :=
  (Submodule.Quotient.mk_eq_zero relations).mpr (combo_mem _)

theorem eU_eq : eU = (471 : ℤ) • e 10 0 + (632 : ℤ) • e 10 1 := rfl

theorem eV_eq : eV = (231 : ℤ) • e 10 0 + (69 : ℤ) • e 10 1 := rfl

theorem zsmul_e10_0 : (701 : ℤ) • e 10 0 = 0 := by
  have := mk_combo 0
  rwa [cert_701_0] at this

theorem zsmul_e10_1 : (701 : ℤ) • e 10 1 = 0 := by
  have := mk_combo 1
  rwa [cert_701_1] at this

theorem zsmul_eU : (701 : ℤ) • eU = 0 := by
  rw [eU_eq, smul_add, smul_comm (701 : ℤ) (471 : ℤ), smul_comm (701 : ℤ) (632 : ℤ),
    zsmul_e10_0, zsmul_e10_1, smul_zero, smul_zero, add_zero]

theorem zsmul_eV : (701 : ℤ) • eV = 0 := by
  rw [eV_eq, smul_add, smul_comm (701 : ℤ) (231 : ℤ), smul_comm (701 : ℤ) (69 : ℤ),
    zsmul_e10_0, zsmul_e10_1, smul_zero, smul_zero, add_zero]

theorem τ_mk (x : Gen → ℤ) :
    τ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (shiftLin x) := rfl

theorem τ_eU : τ eU = (210 : ℤ) • eU := by
  have := mk_combo 2
  rw [cert_τU, Submodule.Quotient.mk_sub, sub_eq_zero] at this
  rw [eU, τ_mk, this]
  rfl

theorem τ_eV : τ eV = (464 : ℤ) • eV := by
  have := mk_combo 3
  rw [cert_τV, Submodule.Quotient.mk_sub, sub_eq_zero] at this
  rw [eV, τ_mk, this]
  rfl

theorem e_zero_eq (j : Fin 11) :
    e j.castSucc 0 = (uN j.castSucc : ℤ) • eU + (vN j.castSucc : ℤ) • eV := by
  have := mk_combo (4 + j)
  rw [cert_gen, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, sub_sub,
    sub_eq_zero] at this
  rw [e, this]
  rfl

/-- `a ↦ a e_U` on `𝔽₇₀₁`. -/
def ΦU : ZMod 701 →+ GK := ZMod.lift 701 ⟨zmultiplesHom GK eU, by simpa using zsmul_eU⟩

/-- `b ↦ b e_V` on `𝔽₇₀₁`. -/
def ΦV : ZMod 701 →+ GK := ZMod.lift 701 ⟨zmultiplesHom GK eV, by simpa using zsmul_eV⟩

theorem ΦU_intCast (n : ℤ) : ΦU n = n • eU := by
  rw [ΦU, ZMod.lift_coe]
  rfl

theorem ΦV_intCast (n : ℤ) : ΦV n = n • eV := by
  rw [ΦV, ZMod.lift_coe]
  rfl

theorem cast_val (a : ZMod 701) : a = ((a.val : ℤ) : ZMod 701) := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem ΦU_apply (a : ZMod 701) : ΦU a = (a.val : ℤ) • eU := by
  conv_lhs => rw [cast_val a]
  rw [ΦU_intCast]

theorem ΦV_apply (b : ZMod 701) : ΦV b = (b.val : ℤ) • eV := by
  conv_lhs => rw [cast_val b]
  rw [ΦV_intCast]

theorem τ_ΦU (a : ZMod 701) : τ (ΦU a) = ΦU (α * a) := by
  have h : α * a = (((210 * a.val : ℤ)) : ZMod 701) := by
    rw [Int.cast_mul, ← cast_val]
    rfl
  rw [h, ΦU_intCast, ΦU_apply, map_zsmul, τ_eU, smul_smul, mul_comm]

theorem τ_ΦV (b : ZMod 701) : τ (ΦV b) = ΦV (β * b) := by
  have h : β * b = (((464 * b.val : ℤ)) : ZMod 701) := by
    rw [Int.cast_mul, ← cast_val]
    rfl
  rw [h, ΦV_intCast, ΦV_apply, map_zsmul, τ_eV, smul_smul, mul_comm]

theorem U0_eU : U0 eU = 1 := by
  rw [eU_eq, map_add, map_zsmul, map_zsmul, U0_e, U0_e]
  decide +kernel

theorem U0_eV : U0 eV = 0 := by
  rw [eV_eq, map_add, map_zsmul, map_zsmul, U0_e, U0_e]
  decide +kernel

theorem V0_eU : V0 eU = 0 := by
  rw [eU_eq, map_add, map_zsmul, map_zsmul, V0_e, V0_e]
  decide +kernel

theorem V0_eV : V0 eV = 1 := by
  rw [eV_eq, map_add, map_zsmul, map_zsmul, V0_e, V0_e]
  decide +kernel

theorem U0_ΦU (a : ZMod 701) : U0 (ΦU a) = a := by
  rw [ΦU_apply, map_zsmul, U0_eU, zsmul_eq_mul, mul_one, ← cast_val]

theorem U0_ΦV (b : ZMod 701) : U0 (ΦV b) = 0 := by
  rw [ΦV_apply, map_zsmul, U0_eV, smul_zero]

theorem V0_ΦU (a : ZMod 701) : V0 (ΦU a) = 0 := by
  rw [ΦU_apply, map_zsmul, V0_eU, smul_zero]

theorem V0_ΦV (b : ZMod 701) : V0 (ΦV b) = b := by
  rw [ΦV_apply, map_zsmul, V0_eV, zsmul_eq_mul, mul_one, ← cast_val]

/-- Every element of `G_K` is `U₀(x) e_U + V₀(x) e_V`. -/
theorem eq_ΦU_add_ΦV (x : GK) : x = ΦU (U0 x) + ΦV (V0 x) := by
  let Ψ : GK →+ GK := ΦU.comp U0 + ΦV.comp V0
  have hΨ : ∀ x, Ψ x = ΦU (U0 x) + ΦV (V0 x) := fun _ ↦ rfl
  have hτ : ∀ x, Ψ (τ x) = τ (Ψ x) := fun x ↦ by
    rw [hΨ, hΨ, map_add, τ_ΦU, τ_ΦV, U0_τ, V0_τ]
  have he : ∀ (j : Fin 11) (k : Fin 5), Ψ (e j.castSucc k) = e j.castSucc k := by
    intro j k
    obtain ⟨n, hn⟩ := k
    induction n with
    | zero =>
      have h0 : (⟨0, hn⟩ : Fin 5) = 0 := rfl
      rw [h0, hΨ, U0_e, V0_e, e_zero_eq j]
      simp only [Fin.val_zero, pow_zero, mul_one]
      rw [show ((uN j.castSucc : ℕ) : ZMod 701) = ((uN j.castSucc : ℤ) : ZMod 701) by simp,
        show ((vN j.castSucc : ℕ) : ZMod 701) = ((vN j.castSucc : ℤ) : ZMod 701) by simp,
        ΦU_intCast, ΦV_intCast]
    | succ n ih =>
      have hk : (⟨n + 1, hn⟩ : Fin 5) = ⟨n, by omega⟩ + 1 := by
        ext
        simp [Fin.val_add]
        omega
      rw [hk, ← τ_e, hτ, ih]
  have : Ψ = AddMonoidHom.id GK := GK_hom_ext he
  exact (DFunLike.congr_fun this x).symm

theorem zsmul_701 (x : GK) : (701 : ℤ) • x = 0 := by
  have h701 : ((701 : ℤ) : ZMod 701) = 0 := by decide
  rw [eq_ΦU_add_ΦV x, smul_add, ← map_zsmul ΦU, ← map_zsmul ΦV, zsmul_eq_mul, zsmul_eq_mul,
    h701, zero_mul, zero_mul, map_zero, map_zero, add_zero]

/-- **Lemma 2.** `x ↦ (U₀ x, V₀ x)` is an isomorphism `G_K ≃ 𝔽₇₀₁²`. -/
def lemma2 : GK ≃+ ZMod 701 × ZMod 701 where
  toFun x := (U0 x, V0 x)
  invFun p := ΦU p.1 + ΦV p.2
  left_inv x := (eq_ΦU_add_ΦV x).symm
  right_inv p := by
    ext <;> simp [U0_ΦU, U0_ΦV, V0_ΦU, V0_ΦV]
  map_add' x y := by simp

theorem lemma2_apply (x : GK) : lemma2 x = (U0 x, V0 x) := rfl

end LittleGrasshopper.Concordance
