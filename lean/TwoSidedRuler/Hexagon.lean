/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoSidedRuler.Coordinates

/-!
# The regular hexagon

After Step 4, `|AE| = 2` (`hexagon_axis`), so that the edges of the two cross-alignments of `A` and
`E` make the angle `π / 6` with `AE`.
-/

open Real
open scoped RealInnerProductSpace

namespace LittleGrasshopper.TwoSidedRuler

theorem cos_sixths (i : Fin 6) :
    cos (2 * π * i / (6 : ℕ)) = ![1, 1 / 2, -(1 / 2), -1, -(1 / 2), 1 / 2] i := by
  fin_cases i
  · simp
  · change cos (2 * π * (1 : ℕ) / (6 : ℕ)) = 1 / 2
    rw [← cos_pi_div_three]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (2 : ℕ) / (6 : ℕ)) = -(1 / 2)
    rw [← cos_pi_div_three, ← cos_pi_sub]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (3 : ℕ) / (6 : ℕ)) = -1
    rw [← cos_pi]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (4 : ℕ) / (6 : ℕ)) = -(1 / 2)
    rw [← cos_pi_div_three, ← cos_add_pi]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (5 : ℕ) / (6 : ℕ)) = 1 / 2
    rw [← cos_pi_div_three, ← cos_two_pi_sub]
    congr 1
    push_cast
    ring

theorem sin_sixths (i : Fin 6) :
    sin (2 * π * i / (6 : ℕ)) = ![0, √3 / 2, √3 / 2, 0, -(√3 / 2), -(√3 / 2)] i := by
  fin_cases i
  · simp
  · change sin (2 * π * (1 : ℕ) / (6 : ℕ)) = √3 / 2
    rw [← sin_pi_div_three]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (2 : ℕ) / (6 : ℕ)) = √3 / 2
    rw [← sin_pi_div_three, ← sin_pi_sub]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (3 : ℕ) / (6 : ℕ)) = 0
    rw [← sin_pi]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (4 : ℕ) / (6 : ℕ)) = -(√3 / 2)
    rw [← sin_pi_div_three, ← sin_add_pi]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (5 : ℕ) / (6 : ℕ)) = -(√3 / 2)
    rw [← sin_pi_div_three, ← sin_two_pi_sub]
    congr 1
    push_cast
    ring

/-- After Steps 1 to 4, `|AE| = 2`, and the lines of Steps 3 and 4 are orthogonal to `AE`. -/
theorem hexagon_axis {P Q R S A E : Plane} (h : Rhombus P Q R S)
    (hE : E ∈ sideAlign Q S R ∧ E ∈ line[ℝ, P, R]) (hA : A ∈ sideAlign Q S P ∧ A ∈ line[ℝ, P, R]) :
    dist A E = 2 ∧ ∀ X, (X ∈ sideAlign Q S P ↔ ⟪E - A, X - A⟫ = 0) ∧
      (X ∈ sideAlign Q S R ↔ ⟪E - A, X - E⟫ = 0) := by
  obtain ⟨O, b, hl⟩ := h.lines
  obtain ⟨_, _, rfl⟩ := exists_pt O b E
  obtain ⟨_, _, rfl⟩ := exists_pt O b A
  obtain rfl := (hl _ _).2.1.1 hE.1
  obtain rfl := (hl _ _).2.2.2.2.1.1 hE.2
  obtain rfl := (hl _ _).1.1 hA.1
  obtain rfl := (hl _ _).2.2.2.2.1.1 hA.2
  refine ⟨?_, fun X ↦ ?_⟩
  · rw [dist_pt, show ((1 - -1) ^ 2 + (0 - 0) ^ 2 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq zero_le_two]
  · obtain ⟨x, y, rfl⟩ := exists_pt O b X
    rw [(hl _ _).1, (hl _ _).2.1, pt_sub, pt_sub, pt_sub, inner_comb, inner_comb]
    constructor <;> constructor <;> intro h <;> linarith

/-- The two side-alignments of Steps 6 and 7, in the frame with origin `A` and first axis `AE`. -/
theorem mem_steps67 {A : Plane} {b : OrthonormalBasis (Fin 2) ℝ Plane} (x y : ℝ) :
    (pt A b x y ∈ sideAlign (pt A b 0 0) (pt A b 2 (-(2 / √3))) (pt A b 0 (-(2 / √3))) ↔
      x + √3 * y = -2) ∧
    (pt A b x y ∈ sideAlign (pt A b 2 0) (pt A b 0 (-(2 / √3))) (pt A b 2 (-(2 / √3))) ↔
      x - √3 * y = 4) := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3₀ : 0 < √3 := by positivity
  constructor
  · rw [mem_sideAlign (α := -(1 / 2)) (β := -(√3 / 2)) (by linarith) (.inl (by norm_num))
      (by field_simp; ring) (by field_simp; norm_num)]
    constructor <;> intro h <;> linarith
  · rw [mem_sideAlign (α := 1 / 2) (β := -(√3 / 2)) (by linarith) (.inl (by norm_num))
      (by field_simp; ring) (by field_simp; norm_num)]
    constructor <;> intro h <;> linarith

/-- **The hexagon construction.** Any points that the steps give are the vertices of a regular
hexagon with side `2 / √3`. -/
theorem HexagonSteps.isRegular {P Q R S A B C D E F : Plane} {r₁ r₂ : Ruler}
    (h : HexagonSteps P Q R S A B C D E F r₁ r₂) :
    IsRegular ⟨![A, B, C, D, E, F]⟩ (2 / √3) := by
  obtain ⟨hd, hl⟩ := hexagon_axis h.step1 h.step3 h.step4
  obtain ⟨-, -, -, ⟨hc, ⟨hF₁, hF₂⟩, ⟨hB₁, hB₂⟩, ⟨hD₁, hD₂⟩⟩, hC₁, hC₂⟩ := h
  obtain ⟨b, α, β, hβ, hs, hα, hE, he⟩ := hc.edges
  rw [hd] at hα hE
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3₀ : 0 < √3 := by positivity
  obtain rfl : α = 1 / 2 := by linarith
  obtain rfl : β = √3 / 2 := by
    rw [← sq_eq_sq₀ hβ.le (by positivity)]
    linarith
  have hA : A = pt A b 0 0 := by simp [pt]
  have hEA : E - A = (2 : ℝ) • b 0 + (0 : ℝ) • b 1 := by
    rw [hE]
    simp [pt]
  have hl₁ (x y : ℝ) : pt A b x y ∈ sideAlign Q S P ↔ x = 0 := by
    have : pt A b x y - A = x • b 0 + y • b 1 := by simp [pt]
    rw [(hl _).1, hEA, this, inner_comb]
    constructor <;> intro h <;> linarith
  have hl₂ (x y : ℝ) : pt A b x y ∈ sideAlign Q S R ↔ x = 2 := by
    rw [(hl _).2, hEA, hE, pt_sub, inner_comb]
    constructor <;> intro h <;> linarith
  obtain ⟨xF, yF, rfl⟩ := exists_pt A b F
  obtain ⟨xB, yB, rfl⟩ := exists_pt A b B
  obtain ⟨xC, yC, rfl⟩ := exists_pt A b C
  obtain ⟨xD, yD, rfl⟩ := exists_pt A b D
  obtain rfl := (hl₁ _ _).1 hB₂
  obtain rfl := (hl₂ _ _).1 hD₂
  rw [(he _ _).1] at hF₁
  rw [(he _ _).2.2.2] at hF₂
  rw [(he _ _).2.1] at hB₁
  rw [(he _ _).2.2.1] at hD₁
  obtain rfl : xF = 1 := by linarith
  obtain rfl : yF = 1 / √3 := by
    field_simp
    linarith
  obtain rfl : yB = -(2 / √3) := by
    field_simp
    linarith
  obtain rfl : yD = -(2 / √3) := by
    field_simp
    linarith
  have e₁ := (mem_steps67 xC yC).1.1 (by rw [← hA]; exact hC₁)
  have e₂ := (mem_steps67 xC yC).2.1 (by rw [← hE]; exact hC₂)
  obtain rfl : xC = 1 := by linarith
  obtain rfl : yC = -√3 := mul_left_cancel₀ h3₀.ne' (by linarith)
  refine isRegular_of_coords (O := A) (b := b) ![0, 0, 1, 2, 2, 1]
    ![0, -(2 / √3), -√3, -(2 / √3), 0, 1 / √3] 1 (-(1 / √3)) (-1) (1 / √3) (-(1 / √3)) (-1)
    ?_ (by positivity) (by ring) (by ring) ?_ ?_ ?_
  · intro i
    fin_cases i
    · exact hA
    · rfl
    · rfl
    · rfl
    · exact hE
    · rfl
  · rw [show (2 * π / (6 : ℕ) : ℝ) = π / 3 by push_cast; ring, cos_pi_div_three]
    field_simp
    linarith
  · intro i
    rw [cos_sixths, sin_sixths]
    fin_cases i <;> simp <;> field_simp <;> norm_num
  · intro i
    rw [cos_sixths, sin_sixths]
    fin_cases i <;> simp <;> field_simp <;> linarith

/-- The steps of the hexagon construction can be carried out from any rhombus. -/
theorem exists_hexagonSteps {P Q R S : Plane} (h : Rhombus P Q R S) :
    ∃ (A B C D E F : Plane) (r₁ r₂ : Ruler), HexagonSteps P Q R S A B C D E F r₁ r₂ := by
  obtain ⟨O, b₀, hl₀⟩ := h.lines
  have hE₀ : pt O b₀ (-1) 0 ∈ sideAlign Q S R ∧ pt O b₀ (-1) 0 ∈ line[ℝ, P, R] :=
    ⟨(hl₀ _ _).2.1.2 rfl, (hl₀ _ _).2.2.2.2.1.2 rfl⟩
  have hA₀ : pt O b₀ 1 0 ∈ sideAlign Q S P ∧ pt O b₀ 1 0 ∈ line[ℝ, P, R] :=
    ⟨(hl₀ _ _).1.2 rfl, (hl₀ _ _).2.2.2.2.1.2 rfl⟩
  generalize pt O b₀ (-1) 0 = E at hE₀
  generalize pt O b₀ 1 0 = A at hA₀
  obtain ⟨hd, hl⟩ := hexagon_axis h hE₀ hA₀
  obtain ⟨r₁, r₂, hc⟩ := exists_crossAlign (by rw [hd]; norm_num : 1 < dist A E)
  obtain ⟨b, α, β, hβ, hs, hα, hE, he⟩ := hc.edges
  rw [hd] at hα hE
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h3₀ : 0 < √3 := by positivity
  obtain rfl : α = 1 / 2 := by linarith
  obtain rfl : β = √3 / 2 := by
    rw [← sq_eq_sq₀ hβ.le (by positivity)]
    linarith
  have hA : A = pt A b 0 0 := by simp [pt]
  have hEA : E - A = (2 : ℝ) • b 0 + (0 : ℝ) • b 1 := by
    rw [hE]
    simp [pt]
  have hl₁ (y : ℝ) : pt A b 0 y ∈ sideAlign Q S P := by
    have : pt A b 0 y - A = (0 : ℝ) • b 0 + y • b 1 := by simp [pt]
    rw [(hl _).1, hEA, this, inner_comb]
    ring
  have hl₂ (y : ℝ) : pt A b 2 y ∈ sideAlign Q S R := by
    rw [(hl _).2, hEA, hE, pt_sub, inner_comb]
    ring
  refine ⟨A, pt A b 0 (-(2 / √3)), pt A b 1 (-√3), pt A b 2 (-(2 / √3)), E, pt A b 1 (1 / √3),
    r₁, r₂, h, hE₀, hA₀, ⟨hc, ⟨(he _ _).1.2 ?_, (he _ _).2.2.2.2 ?_⟩,
      ⟨(he _ _).2.1.2 ?_, hl₁ _⟩, ⟨(he _ _).2.2.1.2 ?_, hl₂ _⟩⟩, ?_, ?_⟩
  · field_simp
    norm_num
  · field_simp
    norm_num
  · field_simp
    norm_num
  · field_simp
    norm_num
  · have := (mem_steps67 (A := A) (b := b) 1 (-√3)).1.2 (by linarith)
    rwa [← hA] at this
  · have := (mem_steps67 (A := A) (b := b) 1 (-√3)).2.2 (by linarith)
    rwa [← hE] at this

end LittleGrasshopper.TwoSidedRuler
