/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoSidedRuler.Coordinates

/-!
# The regular pentagon

After Step 6, `|YJ| = 1 + √5` (`PentagonSteps.dist_eq`), so that the edges of the two
cross-alignments of `Y` and `J` make the angle `π / 10` with `YJ`. The remaining steps then give a
regular pentagon (`pentagon_of_dist`).
-/

open Real
open scoped RealInnerProductSpace

namespace LittleGrasshopper.TwoSidedRuler

theorem cos_two_pi_div_five : cos (2 * π / 5) = (√5 - 1) / 4 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five]
  linear_combination h5 / 8

theorem sin_two_pi_div_five : sin (2 * π / 5) = cos (π / 10) := by
  rw [← cos_pi_div_two_sub]
  ring_nf

theorem sin_pi_div_ten : sin (π / 10) = (√5 - 1) / 4 := by
  rw [← cos_pi_div_two_sub, ← cos_two_pi_div_five]
  ring_nf

theorem sin_pi_div_five : sin (π / 5) = (√5 - 1) / 2 * cos (π / 10) := by
  rw [show π / 5 = 2 * (π / 10) by ring, sin_two_mul, sin_pi_div_ten]
  ring

theorem cos_fifths (i : Fin 5) : cos (2 * π * i / (5 : ℕ)) =
    ![1, (√5 - 1) / 4, -((1 + √5) / 4), -((1 + √5) / 4), (√5 - 1) / 4] i := by
  fin_cases i
  · simp
  · change cos (2 * π * (1 : ℕ) / (5 : ℕ)) = (√5 - 1) / 4
    rw [← cos_two_pi_div_five]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (2 : ℕ) / (5 : ℕ)) = -((1 + √5) / 4)
    rw [← cos_pi_div_five, ← cos_pi_sub]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (3 : ℕ) / (5 : ℕ)) = -((1 + √5) / 4)
    rw [← cos_pi_div_five, ← cos_add_pi]
    congr 1
    push_cast
    ring
  · change cos (2 * π * (4 : ℕ) / (5 : ℕ)) = (√5 - 1) / 4
    rw [← cos_two_pi_div_five, ← cos_two_pi_sub]
    congr 1
    push_cast
    ring

theorem sin_fifths (i : Fin 5) : sin (2 * π * i / (5 : ℕ)) =
    ![0, cos (π / 10), (√5 - 1) / 2 * cos (π / 10), -((√5 - 1) / 2 * cos (π / 10)),
      -cos (π / 10)] i := by
  fin_cases i
  · simp
  · change sin (2 * π * (1 : ℕ) / (5 : ℕ)) = cos (π / 10)
    rw [← sin_two_pi_div_five]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (2 : ℕ) / (5 : ℕ)) = (√5 - 1) / 2 * cos (π / 10)
    rw [← sin_pi_div_five, ← sin_pi_sub]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (3 : ℕ) / (5 : ℕ)) = -((√5 - 1) / 2 * cos (π / 10))
    rw [← sin_pi_div_five, ← sin_add_pi]
    congr 1
    push_cast
    ring
  · change sin (2 * π * (4 : ℕ) / (5 : ℕ)) = -cos (π / 10)
    rw [← sin_two_pi_div_five, ← sin_two_pi_sub]
    congr 1
    push_cast
    ring

/-- Steps 7 to 10 give a regular pentagon if `|YJ| = 1 + √5`, twice the golden ratio. -/
theorem pentagon_of_dist {Y J K L M N : Plane} {r₁ r₂ : Ruler} (hd : dist Y J = 1 + √5)
    (h₇ : CrossAlign Y J r₁ r₂ ∧ L ∈ r₁.near ∩ r₂.far ∧ M ∈ r₁.far ∩ r₂.near)
    (h₉ : K ∈ sideAlign L M J ∩ r₁.near ∧ N ∈ sideAlign L M J ∩ r₂.near) :
    IsRegular ⟨![J, K, L, M, N]⟩ (1 / cos (π / 10)) := by
  obtain ⟨hc, ⟨hL₁, hL₂⟩, ⟨hM₁, hM₂⟩⟩ := h₇
  obtain ⟨⟨hK, hK₁⟩, ⟨hN, hN₂⟩⟩ := h₉
  obtain ⟨b, α, β, hβ, hs, hα, hJ, he⟩ := hc.edges
  rw [hd] at hα hJ
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h5' : √5 ^ 3 = 5 * √5 := by linear_combination √5 * h5
  have h5₀ : 0 < √5 := by positivity
  have hα' : α = (√5 - 1) / 4 := by linear_combination (√5 - 1) / 4 * hα - α / 4 * h5
  have hcos : 0 < cos (π / 10) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have hβ' : β = cos (π / 10) := by
    rw [← sq_eq_sq₀ hβ.le hcos.le, cos_sq', sin_pi_div_ten, ← hα']
    linarith
  obtain ⟨x₁, y₁, rfl⟩ := exists_pt Y b L
  obtain ⟨x₂, y₂, rfl⟩ := exists_pt Y b M
  obtain ⟨x₃, y₃, rfl⟩ := exists_pt Y b K
  obtain ⟨x₄, y₄, rfl⟩ := exists_pt Y b N
  rw [(he _ _).1] at hL₁ hK₁
  rw [(he _ _).2.1] at hM₁
  rw [(he _ _).2.2.1] at hM₂ hN₂
  rw [(he _ _).2.2.2] at hL₂
  have hα₀ : α ≠ 0 := by
    rintro rfl
    simp at hα
  have hx₁ : x₁ = (1 + √5) / 2 := mul_left_cancel₀ hα₀ (by linarith)
  have hx₂ : x₂ = (1 + √5) / 2 := mul_left_cancel₀ hα₀ (by linarith)
  have hy₁ : y₁ = 1 / (2 * β) := by
    field_simp
    linarith
  have hy₂ : y₂ = -(1 / (2 * β)) := by
    field_simp
    linarith
  have hy : y₂ - y₁ ≠ 0 := by
    have : 0 < 1 / (2 * β) := by positivity
    rw [hy₁, hy₂]
    linarith
  have hside {x y : ℝ} : pt Y b x y ∈ sideAlign (pt Y b x₁ y₁) (pt Y b x₂ y₂) J ↔ x = x₁ + 1 := by
    rw [hJ, mem_sideAlign (α := 1) (β := 0) (by ring) (.inr hy) (by rw [hx₁, hx₂]; ring)
      (by rw [hx₁]; linarith)]
    constructor <;> intro h <;> linarith
  rw [hside, hx₁] at hK hN
  have hy₃ : y₃ = α * ((1 + √5) / 2 + 1) / β := by
    rw [← hK]
    field_simp
    linarith
  have hy₄ : y₄ = -(α * ((1 + √5) / 2 + 1) / β) := by
    rw [← hN]
    field_simp
    linarith
  have hβ₂ : β ^ 2 = (5 + √5) / 8 := by
    rw [hα'] at hs
    linear_combination hs - h5 / 16
  refine isRegular_of_coords (O := Y) (b := b)
    ![1 + √5, (1 + √5) / 2 + 1, (1 + √5) / 2, (1 + √5) / 2, (1 + √5) / 2 + 1]
    ![0, α * ((1 + √5) / 2 + 1) / β, 1 / (2 * β), -(1 / (2 * β)), -(α * ((1 + √5) / 2 + 1) / β)]
    (1 + √5 - 2 / √5) 0 (2 / √5) 0 0 (2 / √5) ?_ (by positivity) (by ring) (by ring) ?_ ?_ ?_
  · intro i
    fin_cases i <;> simp [hJ, hx₁, hx₂, hy₁, hy₂, hK, hN, hy₃, hy₄]
  · rw [← hβ', show (2 * π / (5 : ℕ) : ℝ) = 2 * π / 5 by norm_num, cos_two_pi_div_five]
    field_simp
    rw [hβ₂, h5]
    linear_combination (-1 : ℝ) * h5
  · intro i
    rw [cos_fifths, sin_fifths]
    fin_cases i <;> simp <;> field_simp <;> linarith
  · intro i
    rw [cos_fifths, sin_fifths, ← hβ', hα']
    fin_cases i <;> simp <;> field_simp <;> rw [hβ₂] <;> linarith

/-- In the frame of the rhombus, `Y = (0, -1)`, and `J` is the only point that Step 6 can give. -/
theorem mem_step6 {O : Plane} {b : OrthonormalBasis (Fin 2) ℝ Plane} {x : ℝ} :
    pt O b x (-1) ∈ sideAlignOpp (pt O b (-1) 0) (pt O b 1 (-1)) (pt O b 0 (-1)) ↔ x = 1 + √5 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h5₀ : 0 < √5 := by positivity
  rw [mem_sideAlignOpp (α := 1 / √5) (β := 2 / √5) (by field_simp; linarith)
    (.inl (by norm_num)) (by ring) (by field_simp; norm_num)]
  constructor
  · intro h
    field_simp at h
    linarith
  · rintro rfl
    field_simp
    ring

/-- Steps 1 to 6 give `|YJ| = 1 + √5`. -/
theorem PentagonSteps.dist_eq {P Q R S X Y Z J K L M N : Plane} {r₁ r₂ : Ruler}
    (h : PentagonSteps P Q R S X Y Z J K L M N r₁ r₂) : dist Y J = 1 + √5 := by
  obtain ⟨O, b, hl⟩ := h.step1.lines
  obtain ⟨-, ⟨hX, hX'⟩, ⟨hY, hY'⟩, ⟨hZ, hZ'⟩, ⟨hJ, hJ'⟩, -, -⟩ := h
  obtain ⟨x₁, y₁, rfl⟩ := exists_pt O b X
  obtain ⟨x₂, y₂, rfl⟩ := exists_pt O b Y
  obtain ⟨x₃, y₃, rfl⟩ := exists_pt O b Z
  obtain ⟨x₄, y₄, rfl⟩ := exists_pt O b J
  obtain rfl := (hl _ _).2.1.1 hX
  obtain rfl := (hl _ _).2.2.2.2.1.1 hX'
  obtain rfl := (hl _ _).2.2.2.1.1 hY
  obtain rfl := (hl _ _).2.2.2.2.2.1 hY'
  obtain rfl := (hl _ _).1.1 hZ
  obtain rfl := (hl _ _).2.2.2.1.1 hZ'
  obtain rfl := (hl _ _).2.2.2.1.1 hJ'
  rw [mem_step6.1 hJ, dist_pt, sub_self, zero_sub, neg_sq, zero_pow two_ne_zero, add_zero,
    sqrt_sq (by positivity)]

/-- **The pentagon construction.** Any points that the steps give are the vertices of a regular
pentagon with side `sec 18°`. -/
theorem PentagonSteps.isRegular {P Q R S X Y Z J K L M N : Plane} {r₁ r₂ : Ruler}
    (h : PentagonSteps P Q R S X Y Z J K L M N r₁ r₂) :
    IsRegular ⟨![J, K, L, M, N]⟩ (1 / cos (π / 10)) :=
  pentagon_of_dist h.dist_eq h.step7 h.step9

/-- The steps of the pentagon construction can be carried out from any rhombus. -/
theorem exists_pentagonSteps {P Q R S : Plane} (h : Rhombus P Q R S) :
    ∃ (X Y Z J K L M N : Plane) (r₁ r₂ : Ruler), PentagonSteps P Q R S X Y Z J K L M N r₁ r₂ := by
  obtain ⟨O, b, hl⟩ := h.lines
  have h5₀ : 0 < √5 := by positivity
  have hd : dist (pt O b 0 (-1)) (pt O b (1 + √5) (-1)) = 1 + √5 := by
    rw [dist_pt, sub_self, zero_sub, neg_sq, zero_pow two_ne_zero, add_zero,
      sqrt_sq (by positivity)]
  obtain ⟨r₁, r₂, hc⟩ := exists_crossAlign (by rw [hd]; linarith :
    1 < dist (pt O b 0 (-1)) (pt O b (1 + √5) (-1)))
  obtain ⟨b', α, β, hβ, -, hα, hJ, he⟩ := hc.edges
  have hα₀ : 0 < α := pos_of_mul_pos_left (by rw [hα]; exact one_pos) dist_nonneg
  have hy : -(1 / (2 * β)) - 1 / (2 * β) ≠ 0 := by
    have : 0 < 1 / (2 * β) := by positivity
    linarith
  set Y := pt O b 0 (-1)
  have hside (y : ℝ) : pt Y b' (1 / (2 * α) + 1) y ∈ sideAlign (pt Y b' (1 / (2 * α)) (1 / (2 * β)))
      (pt Y b' (1 / (2 * α)) (-(1 / (2 * β)))) (pt O b (1 + √5) (-1)) := by
    have h₁ : dist Y (pt O b (1 + √5) (-1)) = 1 / α := by
      field_simp
      linarith
    rw [hJ, h₁, mem_sideAlign (α := 1) (β := 0) (by ring) (.inr hy) (by ring)]
    · ring
    · have : 1 / α = 1 / (2 * α) + 1 / (2 * α) := by
        field_simp
        norm_num
      have : 0 < 1 / (2 * α) := by positivity
      linarith
  refine ⟨pt O b (-1) 0, Y, pt O b 1 (-1), pt O b (1 + √5) (-1),
    pt Y b' (1 / (2 * α) + 1) (α * (1 / (2 * α) + 1) / β), pt Y b' (1 / (2 * α)) (1 / (2 * β)),
    pt Y b' (1 / (2 * α)) (-(1 / (2 * β))),
    pt Y b' (1 / (2 * α) + 1) (-(α * (1 / (2 * α) + 1) / β)), r₁, r₂, h,
    ⟨(hl _ _).2.1.2 rfl, (hl _ _).2.2.2.2.1.2 rfl⟩,
    ⟨(hl _ _).2.2.2.1.2 rfl, (hl _ _).2.2.2.2.2.2 rfl⟩, ⟨(hl _ _).1.2 rfl, (hl _ _).2.2.2.1.2 rfl⟩,
    ⟨mem_step6.2 rfl, (hl _ _).2.2.2.1.2 rfl⟩,
    ⟨hc, ⟨(he _ _).1.2 ?_, (he _ _).2.2.2.2 ?_⟩, ⟨(he _ _).2.1.2 ?_, (he _ _).2.2.1.2 ?_⟩⟩,
    ⟨⟨hside _, (he _ _).1.2 ?_⟩, ⟨hside _, (he _ _).2.2.1.2 ?_⟩⟩⟩
  all_goals field_simp; ring

end LittleGrasshopper.TwoSidedRuler
