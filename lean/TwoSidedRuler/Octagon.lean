/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoSidedRuler.Coordinates

/-!
# The regular octagon

The lines drawn in Steps 2 to 5 are `x = ±1`, `y = ±1` (`Rhombus.lines`) and `±x ± y = √2`
(`diagonal_lines`). They are tangent to the unit circle.
-/

open Real
open scoped RealInnerProductSpace

namespace LittleGrasshopper.TwoSidedRuler

theorem cos_eighths (i : Fin 8) : cos (2 * π * i / (8 : ℕ)) =
    ![1, √2 / 2, 0, -(√2 / 2), -1, -(√2 / 2), 0, √2 / 2] i := by
  fin_cases i
  · simp
  · change cos (2 * π * (1 : ℕ) / (8 : ℕ)) = √2 / 2
    rw [← cos_pi_div_four]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (2 : ℕ) / (8 : ℕ)) = 0
    rw [← cos_pi_div_two]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (3 : ℕ) / (8 : ℕ)) = -(√2 / 2)
    rw [← cos_pi_div_four, ← cos_pi_sub]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (4 : ℕ) / (8 : ℕ)) = -1
    rw [← cos_pi]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (5 : ℕ) / (8 : ℕ)) = -(√2 / 2)
    rw [← cos_pi_div_four, ← cos_add_pi]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (6 : ℕ) / (8 : ℕ)) = 0
    rw [← cos_pi_div_two, ← cos_two_pi_sub]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (7 : ℕ) / (8 : ℕ)) = √2 / 2
    rw [← cos_pi_div_four, ← cos_two_pi_sub]
    congr 1
    push_cast
    ring

theorem sin_eighths (i : Fin 8) : sin (2 * π * i / (8 : ℕ)) =
    ![0, √2 / 2, 1, √2 / 2, 0, -(√2 / 2), -1, -(√2 / 2)] i := by
  fin_cases i
  · simp
  · change sin (2 * π * (1 : ℕ) / (8 : ℕ)) = √2 / 2
    rw [← sin_pi_div_four]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (2 : ℕ) / (8 : ℕ)) = 1
    rw [← sin_pi_div_two]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (3 : ℕ) / (8 : ℕ)) = √2 / 2
    rw [← sin_pi_div_four, ← sin_pi_sub]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (4 : ℕ) / (8 : ℕ)) = 0
    rw [← sin_pi]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (5 : ℕ) / (8 : ℕ)) = -(√2 / 2)
    rw [← sin_pi_div_four, ← sin_add_pi]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (6 : ℕ) / (8 : ℕ)) = -1
    rw [← sin_pi_div_two, ← sin_two_pi_sub]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (7 : ℕ) / (8 : ℕ)) = -(√2 / 2)
    rw [← sin_pi_div_four, ← sin_two_pi_sub]
    congr 1
    push_cast
    ring

/-- In the frame of the rhombus, the side-alignments of the diagonals of the square `WXYZ` are the
four lines `±x ± y = √2`. -/
theorem diagonal_lines {O : Plane} {b : OrthonormalBasis (Fin 2) ℝ Plane} (x y : ℝ) :
    (pt O b x y ∈ sideAlign (pt O b 1 1) (pt O b (-1) (-1)) (pt O b (-1) 1) ↔ y - x = √2) ∧
    (pt O b x y ∈ sideAlign (pt O b 1 1) (pt O b (-1) (-1)) (pt O b 1 (-1)) ↔ x - y = √2) ∧
    (pt O b x y ∈ sideAlign (pt O b 1 (-1)) (pt O b (-1) 1) (pt O b 1 1) ↔ x + y = √2) ∧
    (pt O b x y ∈ sideAlign (pt O b 1 (-1)) (pt O b (-1) 1) (pt O b (-1) (-1)) ↔
      -x - y = √2) := by
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2₀ : 0 < √2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_sideAlign (α := -1 / √2) (β := 1 / √2) (by field_simp; linarith)
      (.inl (by norm_num)) (by ring) (by field_simp; norm_num)]
    field_simp
    constructor <;> intro h <;> linarith
  · rw [mem_sideAlign (α := 1 / √2) (β := -1 / √2) (by field_simp; linarith)
      (.inl (by norm_num)) (by ring) (by field_simp; norm_num)]
    field_simp
    constructor <;> intro h <;> linarith
  · rw [mem_sideAlign (α := 1 / √2) (β := 1 / √2) (by field_simp; linarith)
      (.inl (by norm_num)) (by ring) (by field_simp; norm_num)]
    field_simp
    constructor <;> intro h <;> linarith
  · rw [mem_sideAlign (α := -1 / √2) (β := -1 / √2) (by field_simp; linarith)
      (.inl (by norm_num)) (by ring) (by field_simp; norm_num)]
    field_simp
    constructor <;> intro h <;> linarith

/-- The lines that carry the sides of the square `WXYZ`. -/
theorem square_lines {O : Plane} {b : OrthonormalBasis (Fin 2) ℝ Plane} (x y : ℝ) :
    (pt O b x y ∈ line[ℝ, pt O b (-1) 1, pt O b 1 1] ↔ y = 1) ∧
    (pt O b x y ∈ line[ℝ, pt O b 1 1, pt O b 1 (-1)] ↔ x = 1) ∧
    (pt O b x y ∈ line[ℝ, pt O b 1 (-1), pt O b (-1) (-1)] ↔ y = -1) ∧
    (pt O b x y ∈ line[ℝ, pt O b (-1) (-1), pt O b (-1) 1] ↔ x = -1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_line (α := 0) (β := 1) (by ring) (.inl (by norm_num)) (by ring)]
    constructor <;> intro h <;> linarith
  · rw [mem_line (α := 1) (β := 0) (by ring) (.inr (by norm_num)) (by ring)]
    constructor <;> intro h <;> linarith
  · rw [mem_line (α := 0) (β := 1) (by ring) (.inl (by norm_num)) (by ring)]
    constructor <;> intro h <;> linarith
  · rw [mem_line (α := 1) (β := 0) (by ring) (.inr (by norm_num)) (by ring)]
    constructor <;> intro h <;> linarith

/-- **The octagon construction.** Any points that the steps give are the vertices of a regular
octagon with side `2 (√2 - 1)`. -/
theorem OctagonSteps.isRegular {P Q R S W X Y Z A B C D E F G H : Plane}
    (h : OctagonSteps P Q R S W X Y Z A B C D E F G H) :
    IsRegular ⟨![A, B, C, D, E, F, G, H]⟩ (2 * (√2 - 1)) := by
  obtain ⟨O, b, hl⟩ := h.step1.lines
  obtain ⟨-, ⟨⟨hW, hZ⟩, hX, hY⟩, ⟨⟨hW', hX'⟩, hY', hZ'⟩, ⟨⟨⟨hA, hA'⟩, hH, hH'⟩, ⟨hD, hD'⟩, hE, hE'⟩,
    ⟨⟨hB, hB'⟩, hC, hC'⟩, ⟨hF, hF'⟩, hG, hG'⟩ := h
  obtain ⟨_, _, rfl⟩ := exists_pt O b W
  obtain ⟨_, _, rfl⟩ := exists_pt O b X
  obtain ⟨_, _, rfl⟩ := exists_pt O b Y
  obtain ⟨_, _, rfl⟩ := exists_pt O b Z
  obtain rfl := (hl _ _).2.2.1.1 hW
  obtain rfl := (hl _ _).2.2.1.1 hZ
  obtain rfl := (hl _ _).2.2.2.1.1 hX
  obtain rfl := (hl _ _).2.2.2.1.1 hY
  obtain rfl := (hl _ _).1.1 hW'
  obtain rfl := (hl _ _).1.1 hX'
  obtain rfl := (hl _ _).2.1.1 hY'
  obtain rfl := (hl _ _).2.1.1 hZ'
  obtain ⟨a, _, rfl⟩ := exists_pt O b A
  obtain ⟨b₁, _, rfl⟩ := exists_pt O b B
  obtain ⟨_, c, rfl⟩ := exists_pt O b C
  obtain ⟨_, d, rfl⟩ := exists_pt O b D
  obtain ⟨e, _, rfl⟩ := exists_pt O b E
  obtain ⟨f, _, rfl⟩ := exists_pt O b F
  obtain ⟨_, g, rfl⟩ := exists_pt O b G
  obtain ⟨_, h, rfl⟩ := exists_pt O b H
  obtain rfl := (square_lines _ _).1.1 hA'
  obtain rfl := (square_lines _ _).1.1 hB'
  obtain rfl := (square_lines _ _).2.1.1 hC'
  obtain rfl := (square_lines _ _).2.1.1 hD'
  obtain rfl := (square_lines _ _).2.2.1.1 hE'
  obtain rfl := (square_lines _ _).2.2.1.1 hF'
  obtain rfl := (square_lines _ _).2.2.2.1 hG'
  obtain rfl := (square_lines _ _).2.2.2.1 hH'
  have hA := (diagonal_lines _ _).1.1 hA
  have hH := (diagonal_lines _ _).1.1 hH
  have hD := (diagonal_lines _ _).2.1.1 hD
  have hE := (diagonal_lines _ _).2.1.1 hE
  have hB := (diagonal_lines _ _).2.2.1.1 hB
  have hC := (diagonal_lines _ _).2.2.1.1 hC
  have hF := (diagonal_lines _ _).2.2.2.1 hF
  have hG := (diagonal_lines _ _).2.2.2.1 hG
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h2₁ : 1 < √2 := by
    rw [lt_sqrt zero_le_one]
    norm_num
  refine isRegular_of_coords (O := O) (b := b) ![a, b₁, 1, 1, e, f, -1, -1]
    ![1, 1, c, d, -1, -1, g, h] 0 0 (1 - √2) 1 1 (√2 - 1) ?_ (by linarith) (by ring) (by ring)
    ?_ ?_ ?_
  · intro i
    fin_cases i <;> rfl
  · rw [show (2 * π / (8 : ℕ) : ℝ) = π / 4 by push_cast; ring, cos_pi_div_four]
    linear_combination (-√2) * h2
  · intro i
    rw [cos_eighths, sin_eighths]
    fin_cases i <;> simp <;> linarith
  · intro i
    rw [cos_eighths, sin_eighths]
    fin_cases i <;> simp <;> linarith

/-- The steps of the octagon construction can be carried out from any rhombus. -/
theorem exists_octagonSteps {P Q R S : Plane} (h : Rhombus P Q R S) :
    ∃ W X Y Z A B C D E F G H : Plane, OctagonSteps P Q R S W X Y Z A B C D E F G H := by
  obtain ⟨O, b, hl⟩ := h.lines
  refine ⟨pt O b 1 1, pt O b 1 (-1), pt O b (-1) (-1), pt O b (-1) 1,
    pt O b (1 - √2) 1, pt O b (√2 - 1) 1, pt O b 1 (√2 - 1), pt O b 1 (1 - √2),
    pt O b (√2 - 1) (-1), pt O b (1 - √2) (-1), pt O b (-1) (1 - √2), pt O b (-1) (√2 - 1), h,
    ⟨⟨(hl _ _).2.2.1.2 rfl, (hl _ _).2.2.1.2 rfl⟩, (hl _ _).2.2.2.1.2 rfl,
      (hl _ _).2.2.2.1.2 rfl⟩,
    ⟨⟨(hl _ _).1.2 rfl, (hl _ _).1.2 rfl⟩, (hl _ _).2.1.2 rfl, (hl _ _).2.1.2 rfl⟩,
    ⟨⟨⟨(diagonal_lines _ _).1.2 ?_, (square_lines _ _).1.2 rfl⟩,
      (diagonal_lines _ _).1.2 ?_, (square_lines _ _).2.2.2.2 rfl⟩,
      ⟨(diagonal_lines _ _).2.1.2 ?_, (square_lines _ _).2.1.2 rfl⟩,
      (diagonal_lines _ _).2.1.2 ?_, (square_lines _ _).2.2.1.2 rfl⟩,
    ⟨⟨(diagonal_lines _ _).2.2.1.2 ?_, (square_lines _ _).1.2 rfl⟩,
      (diagonal_lines _ _).2.2.1.2 ?_, (square_lines _ _).2.1.2 rfl⟩,
      ⟨(diagonal_lines _ _).2.2.2.2 ?_, (square_lines _ _).2.2.1.2 rfl⟩,
      (diagonal_lines _ _).2.2.2.2 ?_, (square_lines _ _).2.2.2.2 rfl⟩
  all_goals ring

end LittleGrasshopper.TwoSidedRuler
