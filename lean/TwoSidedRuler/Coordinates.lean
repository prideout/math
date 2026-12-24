/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoSidedRuler.Basic

/-!
# Two-sided ruler constructions in coordinates

The construction starts anywhere in the plane, so we work in the frame `pt O b` with origin `O` and
an orthonormal basis `b`, both chosen to suit the construction. In such a frame, the operations of
the ruler are linear equations:

* `mem_sideAlign`, `mem_sideAlignOpp`: the line drawn by a side-alignment;
* `Rhombus.lines` (Lemma 1): the side-alignments of the diagonals of a ruler rhombus are the lines
  `x = ±1` and `y = ±1` in the frame of the diagonals;
* `CrossAlign.frame`, `CrossAlign.edges` (Lemma 2): the two cross-alignments of two points;
* `isRegular_of_coords`: a test for regular polygons.
-/

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace LittleGrasshopper.TwoSidedRuler

/-- The point with coordinates `x`, `y` in the frame with origin `O` and axes `b 0`, `b 1`. -/
def pt (O : Plane) (b : OrthonormalBasis (Fin 2) ℝ Plane) (x y : ℝ) : Plane :=
  O + (x • b 0 + y • b 1)

section Frame

variable {O : Plane} {b : OrthonormalBasis (Fin 2) ℝ Plane}

theorem inner_basis (b : OrthonormalBasis (Fin 2) ℝ Plane) :
    ⟪b 0, b 0⟫ = 1 ∧ ⟪b 1, b 1⟫ = 1 ∧ ⟪b 0, b 1⟫ = 0 ∧ ⟪b 1, b 0⟫ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [b.inner_eq_ite]

theorem inner_comb (b : OrthonormalBasis (Fin 2) ℝ Plane) (x y x' y' : ℝ) :
    ⟪x • b 0 + y • b 1, x' • b 0 + y' • b 1⟫ = x * x' + y * y' := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := inner_basis b
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h₀, h₁,
    h₂, h₃]
  ring

theorem exists_comb (b : OrthonormalBasis (Fin 2) ℝ Plane) (v : Plane) :
    ∃ x y : ℝ, v = x • b 0 + y • b 1 :=
  ⟨⟪b 0, v⟫, ⟪b 1, v⟫, by simpa [Fin.sum_univ_two] using (b.sum_repr' v).symm⟩

theorem norm_comb (b : OrthonormalBasis (Fin 2) ℝ Plane) (x y : ℝ) :
    ‖x • b 0 + y • b 1‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_comb]
  ring

theorem comb_inj {x y x' y' : ℝ} (h : x • b 0 + y • b 1 = x' • b 0 + y' • b 1) :
    x = x' ∧ y = y' := by
  have h₀ := congrArg (fun v ↦ ⟪(1 : ℝ) • b 0 + (0 : ℝ) • b 1, v⟫) h
  have h₁ := congrArg (fun v ↦ ⟪(0 : ℝ) • b 0 + (1 : ℝ) • b 1, v⟫) h
  simp only [inner_comb] at h₀ h₁
  constructor <;> linarith

theorem exists_pt (O : Plane) (b : OrthonormalBasis (Fin 2) ℝ Plane) (X : Plane) :
    ∃ x y : ℝ, X = pt O b x y := by
  obtain ⟨x, y, h⟩ := exists_comb b (X - O)
  exact ⟨x, y, by rw [pt, ← h]; abel⟩

theorem pt_inj {x y x' y' : ℝ} : pt O b x y = pt O b x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h ↦ comb_inj (add_left_cancel h), by rintro ⟨rfl, rfl⟩; rfl⟩

theorem pt_sub (x y x' y' : ℝ) :
    pt O b x y - pt O b x' y' = (x - x') • b 0 + (y - y') • b 1 := by
  simp only [pt]
  module

theorem dist_pt (x y x' y' : ℝ) :
    dist (pt O b x y) (pt O b x' y') = √((x - x') ^ 2 + (y - y') ^ 2) := by
  rw [dist_eq_norm, pt_sub, ← norm_comb b, sqrt_sq (norm_nonneg _)]

/-- A frame whose first axis points along `v`, and whose second axis is on the side of `w`. -/
theorem exists_basis {v : Plane} (hv : v ≠ 0) (w : Plane) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ Plane, v = ‖v‖ • b 0 ∧ 0 ≤ ⟪b 1, w⟫ := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin 2) ℝ Plane, v = ‖v‖ • b 0 := by
    have h : Orthonormal ℝ (({0} : Set (Fin 2)).domRestrict fun _ ↦ ‖v‖⁻¹ • v) := by
      constructor
      · intro i
        simp [norm_smul, hv']
      · intro i j hij
        exact absurd (Subsingleton.elim i j) hij
    obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
    exact ⟨b, by rw [hb 0 rfl, smul_inv_smul₀ hv']⟩
  rcases le_total 0 ⟪b 1, w⟫ with h | h
  · exact ⟨b, hb, h⟩
  have h' : Orthonormal ℝ ![b 0, -b 1] := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := inner_basis b
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp
      · simp
      · exact absurd rfl hij
  have hs : Orthonormal ℝ ((Set.univ : Set (Fin 2)).domRestrict ![b 0, -b 1]) :=
    h'.comp _ Subtype.val_injective
  obtain ⟨b', hb'⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b', ?_, ?_⟩
  · rw [hb' 0 trivial]
    exact hb
  · rw [hb' 1 trivial]
    simpa using h

theorem Ruler.inner_pt (r : Ruler) {α β a a' : ℝ} (hn : r.normal = α • b 0 + β • b 1)
    (ha : pt O b a a' ∈ r.near) (x y : ℝ) :
    ⟪r.normal, pt O b x y⟫ = r.offset + (α * (x - a) + β * (y - a')) := by
  have h : ⟪r.normal, pt O b x y⟫ - ⟪r.normal, pt O b a a'⟫ = α * (x - a) + β * (y - a') := by
    rw [← inner_sub_right, pt_sub, hn, inner_comb]
  have ha' : ⟪r.normal, pt O b a a'⟫ = r.offset := ha
  linarith

/-- The edges of a ruler in coordinates. -/
theorem Ruler.mem_edges (r : Ruler) {α β x y a a' : ℝ} (hn : r.normal = α • b 0 + β • b 1)
    (ha : pt O b a a' ∈ r.near) :
    (pt O b x y ∈ r.near ↔ α * (x - a) + β * (y - a') = 0) ∧
    (pt O b x y ∈ r.far ↔ α * (x - a) + β * (y - a') = 1) := by
  simp only [near, far, Set.mem_ofPred_eq, r.inner_pt hn ha]
  constructor <;> constructor <;> intro h <;> linarith

/-- A ruler with a given normal and a given point on its first edge. -/
theorem exists_ruler (b : OrthonormalBasis (Fin 2) ℝ Plane) {α β : ℝ} (h : α ^ 2 + β ^ 2 = 1)
    (A : Plane) : ∃ r : Ruler, r.normal = α • b 0 + β • b 1 ∧ A ∈ r.near := by
  refine ⟨⟨α • b 0 + β • b 1, ?_, ⟪α • b 0 + β • b 1, A⟫⟩, rfl, rfl⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_comb, h, one_pow]

theorem Ruler.normal_sq (r : Ruler) {α β : ℝ} (hn : r.normal = α • b 0 + β • b 1) :
    α ^ 2 + β ^ 2 = 1 := by
  rw [← norm_comb b, ← hn, r.norm_normal, one_pow]

/-- Two unit vectors that are orthogonal to the same nonzero vector agree up to sign. -/
theorem unit_normal_unique {α β γ δ x y : ℝ} (h : α ^ 2 + β ^ 2 = 1) (h' : γ ^ 2 + δ ^ 2 = 1)
    (hxy : x ≠ 0 ∨ y ≠ 0) (h₁ : α * x + β * y = 0) (h₂ : γ * x + δ * y = 0) :
    (γ = α ∧ δ = β) ∨ (γ = -α ∧ δ = -β) := by
  have hdet : α * δ - β * γ = 0 := by
    rcases hxy with hx | hy
    · exact (mul_eq_zero.1 (by linear_combination δ * h₁ - β * h₂ :
        (α * δ - β * γ) * x = 0)).resolve_right hx
    · exact (mul_eq_zero.1 (by linear_combination α * h₂ - γ * h₁ :
        (α * δ - β * γ) * y = 0)).resolve_right hy
  have hγ : γ = (α * γ + β * δ) * α := by linear_combination (-γ) * h - β * hdet
  have hδ : δ = (α * γ + β * δ) * β := by linear_combination (-δ) * h + α * hdet
  have hsq : (α * γ + β * δ) ^ 2 = 1 := by
    linear_combination h' * (α ^ 2 + β ^ 2) + h - (α * δ - β * γ) * hdet
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans hsq) with h | h
  · left
    rw [h] at hγ hδ
    constructor <;> linarith
  · right
    rw [h] at hγ hδ
    constructor <;> linarith

end Frame

section Steps

variable {O : Plane} {b : OrthonormalBasis (Fin 2) ℝ Plane}

theorem pt_pt (x y x' y' : ℝ) : pt (pt O b x y) b x' y' = pt O b (x + x') (y + y') := by
  simp only [pt]
  module

/-- The line drawn by a side-alignment, in coordinates. Here `(α, β)` is the unit vector that is
orthogonal to the line `AB` and points to the side of `U`. -/
theorem mem_sideAlign {α β a a' c c' u u' x y : ℝ} (h : α ^ 2 + β ^ 2 = 1)
    (hAB : c - a ≠ 0 ∨ c' - a' ≠ 0) (hf : α * (c - a) + β * (c' - a') = 0)
    (hU : 0 < α * (u - a) + β * (u' - a')) :
    pt O b x y ∈ sideAlign (pt O b a a') (pt O b c c') (pt O b u u') ↔
      α * (x - a) + β * (y - a') = 1 := by
  constructor
  · rintro ⟨r, hA, hB, hU', hX⟩
    obtain ⟨γ, δ, hn⟩ := exists_comb b r.normal
    have hB' := (r.mem_edges hn hA).1.1 hB
    have hX' := (r.mem_edges hn hA).2.1 hX
    rw [r.inner_pt hn hA] at hU'
    rcases unit_normal_unique h (r.normal_sq hn) hAB hf hB' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hX'
    · linarith
  · intro hX
    obtain ⟨r, hn, hA⟩ := exists_ruler b h (pt O b a a')
    refine ⟨r, hA, (r.mem_edges hn hA).1.2 hf, ?_, (r.mem_edges hn hA).2.2 hX⟩
    rw [r.inner_pt hn hA]
    linarith

theorem sideAlignOpp_eq (A B U : Plane) : sideAlignOpp A B U = sideAlign A B (A + (A - U)) := by
  ext X
  refine exists_congr fun r ↦ and_congr_right fun hA ↦ and_congr_right fun _ ↦
    and_congr_left fun _ ↦ ?_
  have hA' : ⟪r.normal, A⟫ = r.offset := hA
  rw [inner_add_right, inner_sub_right, hA']
  constructor <;> intro h <;> linarith

theorem mem_sideAlignOpp {α β a a' c c' u u' x y : ℝ} (h : α ^ 2 + β ^ 2 = 1)
    (hAB : c - a ≠ 0 ∨ c' - a' ≠ 0) (hf : α * (c - a) + β * (c' - a') = 0)
    (hU : α * (u - a) + β * (u' - a') < 0) :
    pt O b x y ∈ sideAlignOpp (pt O b a a') (pt O b c c') (pt O b u u') ↔
      α * (x - a) + β * (y - a') = 1 := by
  have hr : pt O b a a' + (pt O b a a' - pt O b u u') = pt O b (a + (a - u)) (a' + (a' - u')) := by
    simp only [pt]
    module
  rw [sideAlignOpp_eq, hr]
  exact mem_sideAlign h hAB hf (by linarith)

/-- The line through two points, in coordinates. -/
theorem mem_line {α β a a' c c' x y : ℝ} (h : α ^ 2 + β ^ 2 = 1)
    (hAB : c - a ≠ 0 ∨ c' - a' ≠ 0) (hf : α * (c - a) + β * (c' - a') = 0) :
    pt O b x y ∈ line[ℝ, pt O b a a', pt O b c c'] ↔ α * (x - a) + β * (y - a') = 0 := by
  have hmap (t : ℝ) : AffineMap.lineMap (pt O b a a') (pt O b c c') t =
      pt O b (a + t * (c - a)) (a' + t * (c' - a')) := by
    rw [AffineMap.lineMap_apply_module]
    simp only [pt]
    module
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    rw [hmap, pt_inj] at ht
    obtain ⟨rfl, rfl⟩ := ht
    linear_combination t * hf
  · intro hX
    have hD : (c - a) ^ 2 + (c' - a') ^ 2 ≠ 0 := by
      rcases hAB with h | h
      · have := pow_pos (abs_pos.2 h) 2
        rw [sq_abs] at this
        positivity
      · have := pow_pos (abs_pos.2 h) 2
        rw [sq_abs] at this
        positivity
    have hdet : (x - a) * (c' - a') - (y - a') * (c - a) = 0 := by
      linear_combination (-((x - a) * (c' - a') - (y - a') * (c - a))) * h +
        (α * (c' - a') - β * (c - a)) * hX - (α * (y - a') - β * (x - a)) * hf
    refine ⟨((x - a) * (c - a) + (y - a') * (c' - a')) / ((c - a) ^ 2 + (c' - a') ^ 2), ?_⟩
    rw [hmap, pt_inj]
    constructor
    · field_simp
      linear_combination (-(c' - a')) * hdet
    · field_simp
      linear_combination (c - a) * hdet

/-- Any two placements of the ruler that are not parallel have the corners of a rhombus in common,
so that Step 1 of the constructions can always be carried out. -/
theorem exists_rhombus {r₁ r₂ : Ruler} (h : LinearIndependent ℝ ![r₁.normal, r₂.normal]) :
    ∃ P Q R S : Plane, Rhombus P Q R S ∧ P ∈ r₁.far ∩ r₂.near ∧ Q ∈ r₁.near ∩ r₂.near ∧
      R ∈ r₁.near ∩ r₂.far ∧ S ∈ r₁.far ∩ r₂.far := by
  have b : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun (Fin 2) ℝ
  obtain ⟨α, β, hn₁⟩ := exists_comb b r₁.normal
  obtain ⟨γ, δ, hn₂⟩ := exists_comb b r₂.normal
  have hdet : α * δ - β * γ ≠ 0 := by
    intro h₀
    have hli := LinearIndependent.pair_iff.1 h
    have h₁ : γ • r₁.normal + (-α) • r₂.normal = 0 := by
      have : β * γ - α * δ = 0 := by linarith
      calc γ • r₁.normal + (-α) • r₂.normal = (β * γ - α * δ) • b 1 := by
            rw [hn₁, hn₂]
            module
        _ = 0 := by rw [this, zero_smul]
    have h₂ : δ • r₁.normal + (-β) • r₂.normal = 0 := by
      calc δ • r₁.normal + (-β) • r₂.normal = (α * δ - β * γ) • b 0 := by
            rw [hn₁, hn₂]
            module
        _ = 0 := by rw [h₀, zero_smul]
    have hα := (hli _ _ h₁).2
    have hβ := (hli _ _ h₂).2
    have hs := r₁.normal_sq hn₁
    rw [neg_eq_zero.1 hα, neg_eq_zero.1 hβ] at hs
    norm_num at hs
  have key (s t : ℝ) : ∃ X : Plane, ⟪r₁.normal, X⟫ = s ∧ ⟪r₂.normal, X⟫ = t := by
    refine ⟨((s * δ - t * β) / (α * δ - β * γ)) • b 0 + ((t * α - s * γ) / (α * δ - β * γ)) • b 1,
      ?_, ?_⟩
    · rw [hn₁, inner_comb, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]
      ring
    · rw [hn₂, inner_comb, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet]
      ring
  obtain ⟨P, hP⟩ := key (r₁.offset + 1) r₂.offset
  obtain ⟨Q, hQ⟩ := key r₁.offset r₂.offset
  obtain ⟨R, hR⟩ := key r₁.offset (r₂.offset + 1)
  obtain ⟨S, hS⟩ := key (r₁.offset + 1) (r₂.offset + 1)
  exact ⟨P, Q, R, S, ⟨r₁, r₂, h, hP, hQ, hR, hS⟩, hP, hQ, hR, hS⟩

/-- The diagonals of a ruler rhombus bisect each other at a right angle. -/
theorem Rhombus.frame {P Q R S : Plane} (h : Rhombus P Q R S) :
    ∃ (O : Plane) (b : OrthonormalBasis (Fin 2) ℝ Plane) (p q : ℝ), 0 < p ∧ 0 < q ∧
      P = pt O b p 0 ∧ Q = pt O b 0 q ∧ R = pt O b (-p) 0 ∧ S = pt O b 0 (-q) := by
  obtain ⟨r₁, r₂, hli, ⟨hP₁, hP₂⟩, ⟨hQ₁, hQ₂⟩, ⟨hR₁, hR₂⟩, ⟨hS₁, hS₂⟩⟩ := h
  have hPR : P - R ≠ 0 := by
    intro h
    have hP : ⟪r₁.normal, P⟫ = r₁.offset + 1 := hP₁
    have hR : ⟪r₁.normal, R⟫ = r₁.offset := hR₁
    rw [sub_eq_zero.1 h, hR] at hP
    linarith
  obtain ⟨b, hb, hside⟩ := exists_basis hPR (Q - S)
  have hd : 0 < ‖P - R‖ := norm_pos_iff.2 hPR
  set d := ‖P - R‖
  have hR : R = pt R b 0 0 := by simp [pt]
  have hP : P = pt R b d 0 := by
    rw [pt, ← sub_eq_iff_eq_add', hb]
    simp
  obtain ⟨x, y, hQ⟩ := exists_pt R b Q
  obtain ⟨z, w, hS⟩ := exists_pt R b S
  obtain ⟨α, β, hn₁⟩ := exists_comb b r₁.normal
  obtain ⟨γ, δ, hn₂⟩ := exists_comb b r₂.normal
  have hyw : 0 ≤ y - w := by
    have h := inner_comb b 0 1 (x - z) (y - w)
    rw [hQ, hS, pt_sub] at hside
    simp only [zero_smul, one_smul, zero_add] at h
    linarith
  have eR₁ := hR ▸ hR₁
  have eP₂ := hP ▸ hP₂
  have e₁ := (r₁.mem_edges hn₁ eR₁).2.1 (hP ▸ hP₁)
  have e₂ := (r₁.mem_edges hn₁ eR₁).1.1 (hQ ▸ hQ₁)
  have e₃ := (r₁.mem_edges hn₁ eR₁).2.1 (hS ▸ hS₁)
  have e₄ := (r₂.mem_edges hn₂ eP₂).2.1 (hR ▸ hR₂)
  have e₅ := (r₂.mem_edges hn₂ eP₂).1.1 (hQ ▸ hQ₂)
  have e₆ := (r₂.mem_edges hn₂ eP₂).2.1 (hS ▸ hS₂)
  have s₁ := r₁.normal_sq hn₁
  have s₂ := r₂.normal_sq hn₂
  have hγ : γ = -α := mul_right_cancel₀ hd.ne' (by linarith)
  subst hγ
  have hα : α ≠ 0 := by
    rintro rfl
    simp at e₁
  have hδ : δ = β := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : δ ^ 2 = β ^ 2) with h | h
    · exact h
    · exfalso
      have hneg : r₂.normal = -r₁.normal := by
        rw [hn₁, hn₂, h]
        module
      have h' := LinearIndependent.pair_iff.1 hli 1 1 (by rw [hneg]; simp)
      exact one_ne_zero h'.1
  subst hδ
  have hx : x = d / 2 := mul_left_cancel₀ hα (by linarith)
  have hz : z = d / 2 := mul_left_cancel₀ hα (by linarith)
  have hβ : δ ≠ 0 := by
    rintro rfl
    subst hx
    linarith
  have hw : w = -y := mul_left_cancel₀ hβ (by subst hx hz; linarith)
  have hy : 0 < y := by
    refine lt_of_le_of_ne (by linarith) fun h ↦ ?_
    subst hx
    rw [← h] at e₂
    linarith
  refine ⟨pt R b (d / 2) 0, b, d / 2, y, half_pos hd, hy, ?_, ?_, ?_, ?_⟩
  · rw [pt_pt, add_halves, add_zero, ← hP]
  · rw [pt_pt, add_zero, zero_add, ← hx, ← hQ]
  · rw [pt_pt, add_neg_cancel, add_zero, ← hR]
  · rw [pt_pt, add_zero, zero_add, ← hw, ← hz, ← hS]

/-- The two cross-alignments of `A` and `B` are mirror images in the line `AB`. Their edges make the
angle `arcsin (1 / |AB|)` with this line, so that `α` is the sine and `β` the cosine. -/
theorem CrossAlign.frame {A B : Plane} {r₁ r₂ : Ruler} (h : CrossAlign A B r₁ r₂) :
    ∃ (b : OrthonormalBasis (Fin 2) ℝ Plane) (α β : ℝ), 0 < α ∧ 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧
      α * dist A B = 1 ∧ B = pt A b (dist A B) 0 ∧
      r₁.normal = α • b 0 + (-β) • b 1 ∧ r₂.normal = α • b 0 + β • b 1 := by
  obtain ⟨hne, ⟨hA₁, hB₁⟩, ⟨hA₂, hB₂⟩⟩ := h
  have hAB : B - A ≠ 0 := by
    intro h
    have hA : ⟪r₁.normal, A⟫ = r₁.offset := hA₁
    have hB : ⟪r₁.normal, B⟫ = r₁.offset + 1 := hB₁
    rw [sub_eq_zero.1 h, hA] at hB
    linarith
  obtain ⟨b, hb, hside⟩ := exists_basis hAB (-r₁.normal)
  have hd : ‖B - A‖ = dist A B := by rw [dist_comm, dist_eq_norm]
  have hd₀ : 0 < dist A B := hd ▸ norm_pos_iff.2 hAB
  rw [hd] at hb
  have hA : A = pt A b 0 0 := by simp [pt]
  have hB : B = pt A b (dist A B) 0 := by
    rw [pt, ← sub_eq_iff_eq_add', zero_smul, add_zero]
    exact hb
  obtain ⟨α, β, hn₁⟩ := exists_comb b r₁.normal
  obtain ⟨γ, δ, hn₂⟩ := exists_comb b r₂.normal
  have e₁ := (r₁.mem_edges hn₁ (hA ▸ hA₁)).2.1 (hB ▸ hB₁)
  have e₂ := (r₂.mem_edges hn₂ (hA ▸ hA₂)).2.1 (hB ▸ hB₂)
  have s₁ := r₁.normal_sq hn₁
  have s₂ := r₂.normal_sq hn₂
  have hγ : γ = α := mul_right_cancel₀ hd₀.ne' (by linarith)
  subst hγ
  have hδβ : δ ≠ β := by
    rintro rfl
    have hn : r₁.normal = r₂.normal := hn₁.trans hn₂.symm
    have h₁ : ⟪r₁.normal, A⟫ = r₁.offset := hA₁
    have h₂ : ⟪r₂.normal, A⟫ = r₂.offset := hA₂
    exact hne (Ruler.ext hn (by rw [← h₁, ← h₂, hn]))
  have hδ : δ = -β := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : δ ^ 2 = β ^ 2) with h | h
    · exact absurd h hδβ
    · exact h
  have hβ : β ≤ 0 := by
    have h := inner_comb b 0 1 γ β
    simp only [zero_smul, one_smul, zero_add] at h
    rw [inner_neg_right, hn₁] at hside
    linarith
  have hδ₀ : 0 < δ := by
    refine lt_of_le_of_ne (by linarith) fun h ↦ hδβ ?_
    linarith
  refine ⟨b, γ, δ, pos_of_mul_pos_left (by linarith) hd₀.le, hδ₀, s₂, by linarith, hB, ?_, hn₂⟩
  rw [hn₁, hδ, neg_neg]

/-- Two points at distance more than `1` can be cross-aligned. -/
theorem exists_crossAlign {A B : Plane} (h : 1 < dist A B) :
    ∃ r₁ r₂ : Ruler, CrossAlign A B r₁ r₂ := by
  have hd : 0 < dist A B := one_pos.trans h
  have hAB : B - A ≠ 0 := by
    rw [← norm_pos_iff, ← dist_eq_norm, dist_comm]
    exact hd
  obtain ⟨b, hb, -⟩ := exists_basis hAB 0
  rw [← dist_eq_norm, dist_comm] at hb
  have hA : A = pt A b 0 0 := by simp [pt]
  have hB : B = pt A b (dist A B) 0 := by
    rw [pt, ← sub_eq_iff_eq_add', zero_smul, add_zero]
    exact hb
  have hα : (dist A B)⁻¹ ^ 2 < 1 := by
    rw [inv_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h two_ne_zero)
  have hβ : 0 < √(1 - (dist A B)⁻¹ ^ 2) := sqrt_pos.2 (by linarith)
  have hs : (dist A B)⁻¹ ^ 2 + √(1 - (dist A B)⁻¹ ^ 2) ^ 2 = 1 := by
    rw [sq_sqrt (by linarith)]
    ring
  obtain ⟨r₁, hn₁, hA₁⟩ := exists_ruler b hs A
  obtain ⟨r₂, hn₂, hA₂⟩ := exists_ruler b
    (by rw [neg_sq]; exact hs : (dist A B)⁻¹ ^ 2 + (-√(1 - (dist A B)⁻¹ ^ 2)) ^ 2 = 1) A
  refine ⟨r₁, r₂, ?_, ⟨hA₁, ?_⟩, ⟨hA₂, ?_⟩⟩
  · rintro rfl
    have := (comb_inj (hn₁.symm.trans hn₂)).2
    linarith
  · rw [hB]
    refine (r₁.mem_edges hn₁ (hA ▸ hA₁)).2.2 ?_
    field_simp
    ring
  · rw [hB]
    refine (r₂.mem_edges hn₂ (hA ▸ hA₂)).2.2 ?_
    field_simp
    ring

end Steps

/-! ### Regular polygons in coordinates -/

/-- The side length of a polygon with evenly spaced vertices. -/
theorem dist_next {n : ℕ} {p : Polygon Plane n} {c u v : Plane} (huv : ‖u‖ = ‖v‖)
    (horth : ⟪u, v⟫ = 0)
    (h : ∀ i : Fin n, p i = c + cos (2 * π * i / n) • u + sin (2 * π * i / n) • v) (i : Fin n) :
    dist (p i) (p (finRotate n i)) ^ 2 = 2 * ‖u‖ ^ 2 * (1 - cos (2 * π / n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  set δ := 2 * π / (m + 1 : ℕ) with hδ
  set θ := 2 * π * i / (m + 1 : ℕ) with hθ
  have hnext : cos (2 * π * (finRotate (m + 1) i : ℕ) / (m + 1 : ℕ)) = cos (θ + δ) ∧
      sin (2 * π * (finRotate (m + 1) i : ℕ) / (m + 1 : ℕ)) = sin (θ + δ) := by
    rw [coe_finRotate]
    split_ifs with hi
    · have : θ + δ = 2 * π := by
        rw [hθ, hδ, hi, Fin.val_last]
        push_cast
        field_simp
      rw [this]
      simp
    · have : θ + δ = 2 * π * ((i : ℕ) + 1 : ℕ) / (m + 1 : ℕ) := by
        rw [hθ, hδ]
        push_cast
        ring
      rw [this]
      exact ⟨rfl, rfl⟩
  have hdiff : p i - p (finRotate (m + 1) i) =
      (cos θ - cos (θ + δ)) • u + (sin θ - sin (θ + δ)) • v := by
    have hi := h i
    rw [← hθ] at hi
    rw [hi, h, hnext.1, hnext.2]
    module
  rw [dist_eq_norm, hdiff, ← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    horth, real_inner_comm u v]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← huv]
  have hc : cos δ = cos (θ + δ) * cos θ + sin (θ + δ) * sin θ := by
    rw [← cos_sub, add_sub_cancel_left]
  linear_combination (2 * ‖u‖ ^ 2) * hc + ‖u‖ ^ 2 * sin_sq_add_cos_sq θ +
    ‖u‖ ^ 2 * sin_sq_add_cos_sq (θ + δ)

/-- A test for regularity in coordinates: the center is `(x₀, y₀)`, and `(x₁, y₁)`, `(x₂, y₂)` are
orthogonal radii. -/
theorem isRegular_of_coords {O : Plane} {b : OrthonormalBasis (Fin 2) ℝ Plane} {n : ℕ}
    {p : Polygon Plane n} {s : ℝ} (f g : Fin n → ℝ) (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (hp : ∀ i, p i = pt O b (f i) (g i)) (hs : 0 < s)
    (h₁₂ : x₁ ^ 2 + y₁ ^ 2 = x₂ ^ 2 + y₂ ^ 2) (horth : x₁ * x₂ + y₁ * y₂ = 0)
    (hside : 2 * (x₁ ^ 2 + y₁ ^ 2) * (1 - cos (2 * π / n)) = s ^ 2)
    (hf : ∀ i : Fin n, f i = x₀ + cos (2 * π * i / n) * x₁ + sin (2 * π * i / n) * x₂)
    (hg : ∀ i : Fin n, g i = y₀ + cos (2 * π * i / n) * y₁ + sin (2 * π * i / n) * y₂) :
    IsRegular p s := by
  have hu := norm_comb b x₁ y₁
  have hv := norm_comb b x₂ y₂
  have huv : ‖x₁ • b 0 + y₁ • b 1‖ = ‖x₂ • b 0 + y₂ • b 1‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hu, hv, h₁₂]
  have horth' : ⟪x₁ • b 0 + y₁ • b 1, x₂ • b 0 + y₂ • b 1⟫ = 0 := by rw [inner_comb, horth]
  have hpos (i : Fin n) : p i = pt O b x₀ y₀ + cos (2 * π * i / n) • (x₁ • b 0 + y₁ • b 1) +
      sin (2 * π * i / n) • (x₂ • b 0 + y₂ • b 1) := by
    rw [hp, hf, hg]
    simp only [pt]
    module
  refine ⟨⟨_, _, _, ?_, huv, horth', hpos⟩, fun i ↦ ?_⟩
  · intro h
    rw [h, norm_zero] at hu
    rw [← hu] at hside
    have := pow_pos hs 2
    simp at hside
    linarith
  · rw [← sq_eq_sq₀ dist_nonneg hs.le, dist_next huv horth' hpos, hu, hside]

/-! ### The lines that the constructions share -/

/-- After Step 1, the four lines at distance `1` from the diagonals are `x = ±1` and `y = ±1` in a
frame whose axes are the diagonals. The angle of the rhombus does not matter. -/
theorem Rhombus.lines {P Q R S : Plane} (h : Rhombus P Q R S) :
    ∃ (O : Plane) (b : OrthonormalBasis (Fin 2) ℝ Plane), ∀ x y : ℝ,
      (pt O b x y ∈ sideAlign Q S P ↔ x = 1) ∧ (pt O b x y ∈ sideAlign Q S R ↔ x = -1) ∧
      (pt O b x y ∈ sideAlign P R Q ↔ y = 1) ∧ (pt O b x y ∈ sideAlign P R S ↔ y = -1) ∧
      (pt O b x y ∈ line[ℝ, P, R] ↔ y = 0) ∧ (pt O b x y ∈ line[ℝ, Q, S] ↔ x = 0) := by
  obtain ⟨O, b, p, q, hp, hq, rfl, rfl, rfl, rfl⟩ := h.frame
  have hp' : -p - p ≠ 0 := by linarith
  have hq' : -q - q ≠ 0 := by linarith
  refine ⟨O, b, fun x y ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [mem_sideAlign (α := 1) (β := 0) (by ring) (.inr hq') (by ring) (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [mem_sideAlign (α := -1) (β := 0) (by ring) (.inr hq') (by ring) (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [mem_sideAlign (α := 0) (β := 1) (by ring) (.inl hp') (by ring) (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [mem_sideAlign (α := 0) (β := -1) (by ring) (.inl hp') (by ring) (by linarith)]
    constructor <;> intro h <;> linarith
  · rw [mem_line (α := 0) (β := 1) (by ring) (.inl hp') (by ring)]
    constructor <;> intro h <;> linarith
  · rw [mem_line (α := 1) (β := 0) (by ring) (.inr hq') (by ring)]
    constructor <;> intro h <;> linarith

/-- The edges of the two cross-alignments of `A` and `B`, in the frame with origin `A` and first
axis `AB`. -/
theorem CrossAlign.edges {A B : Plane} {r₁ r₂ : Ruler} (h : CrossAlign A B r₁ r₂) :
    ∃ (b : OrthonormalBasis (Fin 2) ℝ Plane) (α β : ℝ), 0 < β ∧ α ^ 2 + β ^ 2 = 1 ∧
      α * dist A B = 1 ∧ B = pt A b (dist A B) 0 ∧ ∀ x y : ℝ,
        (pt A b x y ∈ r₁.near ↔ α * x - β * y = 0) ∧ (pt A b x y ∈ r₁.far ↔ α * x - β * y = 1) ∧
        (pt A b x y ∈ r₂.near ↔ α * x + β * y = 0) ∧ (pt A b x y ∈ r₂.far ↔ α * x + β * y = 1) := by
  obtain ⟨b, α, β, -, hβ, hs, hd, hB, hn₁, hn₂⟩ := h.frame
  have hA : A = pt A b 0 0 := by simp [pt]
  refine ⟨b, α, β, hβ, hs, hd, hB, fun x y ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := r₁.mem_edges (x := x) (y := y) hn₁ (hA ▸ h.2.1.1)
  obtain ⟨h₃, h₄⟩ := r₂.mem_edges (x := x) (y := y) hn₂ (hA ▸ h.2.2.1)
  simp only [sub_zero, neg_mul, ← sub_eq_add_neg] at h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

end LittleGrasshopper.TwoSidedRuler
