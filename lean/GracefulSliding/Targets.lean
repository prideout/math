/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Grow
import GracefulSliding.Primes
import GracefulSliding.Poly

/-!
# Attaching two consecutive labels to two targets

For a large interval `[0, C]`, two targets `z₁, z₂` at distance at least 2 and a bounded set `X`
of forbidden labels, we find a label `p` and disjoint sets of spokes that attach `p` to `z₁` and
`p + 1` to `z₂`.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

/-- The labels that attaching `p` to `z` must use. -/
def forced (z p : ℕ) : Finset ℕ :=
  if z = 0 then {p} else if p ≤ z then {p, z - p} else {p, p - z, 2 * (p - z), 3 * (p - z)}

theorem self_mem_forced (z p : ℕ) : p ∈ forced z p := by
  unfold forced; split_ifs <;> simp

theorem card_forced_le (z p : ℕ) : #(forced z p) ≤ 4 := by
  unfold forced
  split_ifs
  · simp
  · exact card_le_two.trans (by norm_num)
  · exact card_le_four

/-- The number of labels used to attach a label when `r` labels are forbidden. -/
def cost (r l : ℕ) : ℕ := 2 * ((2 * r + 12) * (l + 1) + 5) ^ 3 + 3 * (l + 1) + 1010

theorem exists_two_pow {t u : ℕ} (ht : 1 ≤ t) (hu : t ≤ u) :
    ∃ s, 2 ^ s * t ≤ u ∧ u < 2 ^ (s + 1) * t := by
  have h0 : u / t ≠ 0 := by rw [Nat.div_ne_zero_iff]; omega
  refine ⟨Nat.log 2 (u / t), ?_, ?_⟩
  · exact (Nat.le_div_iff_mul_le ht).1 (Nat.pow_log_le_self 2 h0)
  · exact (Nat.div_lt_iff_lt_mul ht).1 (Nat.lt_pow_succ_log_self (by norm_num) _)

/-- Attach a label `p` to a target `z`. -/
theorem exists_attached {C r u l z p : ℕ} {X : Finset ℕ} (hX : #X ≤ r)
    (hu : u * 1000 ≤ C) (hu' : C < (u + 1) * 1000) (hCl : C < 2 ^ (l + 1))
    (hbig : 2 * ((2 * r + 12) * (l + 1) + 5) ^ 6 ≤ u) (hz : z ≤ C)
    (hp : 10 * u ≤ p) (hp' : p ≤ 251 * u) (hzp : z = 0 ∨ 2 * p + u ≤ z ∨ 2 * z + u ≤ p)
    (hf : ∀ x ∈ forced z p, x ∉ X) : Attached C X (cost r l) p z := by
  set n := (2 * r + 12) * (l + 1) + 5 with hn
  have hn6 : n ^ 6 = n ^ 3 * n ^ 3 := by ring
  have hn1 : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hu1 : 1 ≤ u := by nlinarith [Nat.one_le_pow 6 n (by omega)]
  have hpX : p ∉ X := hf p (self_mem_forced z p)
  rcases Nat.eq_zero_or_pos z with rfl | hz0
  · refine ⟨{p}, 0, by simp, by simpa, by simp; omega, by simp [cost], .refl, ?_⟩
    exact join_spoke (by simp) rfl
  -- the smallest length for the branch to avoid
  set X₀ : Finset ℕ := (insert (p - z) X).filter fun x ↦ x ≠ 0 ∧ x ≤ C with hX₀
  have hX₀c : #X₀ ≤ r + 1 := (card_filter_le _ _).trans ((card_insert_le _ _).trans (by omega))
  set L : Finset ℕ := X₀ ∪ ((X₀.filter (p < ·)).image (· - p)) with hL
  have hLc : #L ≤ 2 * r + 2 := by
    refine (card_union_le _ _).trans ?_
    have := (card_image_le (s := X₀.filter (p < ·)) (f := (· - p))).trans (card_filter_le _ _)
    omega
  have hLb : ∀ x ∈ L, x ≠ 0 ∧ x < 2 ^ (l + 1) := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · have := (mem_filter.1 hx).2; omega
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
      have h1 := (mem_filter.1 (mem_filter.1 hy).1).2
      have h2 := (mem_filter.1 hy).2
      omega
  obtain ⟨a, han, hap, haL⟩ := exists_prime_not_dvd L (n := n) hLb (by omega) (by
    calc #L * (l + 1) ≤ (2 * r + 2) * (l + 1) := by gcongr
      _ < n := by rw [hn]; nlinarith)
  have hn2 : n ≤ u := by
    have : n ≤ n ^ 6 := Nat.le_self_pow (by norm_num) n
    omega
  have hn3 : n ^ 3 ≤ u := by nlinarith
  obtain ⟨b, hbn, hbp, hbL⟩ := exists_prime_not_dvd (insert a L) (n := n) (k := l + 1)
    (by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact ⟨hap.ne_zero, by omega⟩
      · exact hLb x hx)
    (by omega) (by
      calc #(insert a L) * (l + 1) ≤ (2 * r + 3) * (l + 1) := by
            gcongr; exact (card_insert_le _ _).trans (by omega)
        _ < n := by rw [hn]; nlinarith)
  have hab : a.Coprime b := by
    rw [Nat.coprime_primes hap hbp]; rintro rfl; exact hbL a (mem_insert_self _ _) dvd_rfl
  have hab1 : 1 ≤ a * b := Nat.mul_pos hap.pos hbp.pos
  have habu : 2 * (a * b) ≤ u := by
    calc 2 * (a * b) ≤ 2 * (n ^ 3 * n ^ 3) := by gcongr
      _ ≤ u := by rw [← hn6]; exact hbig
  obtain ⟨s, hs1, hs2⟩ := exists_two_pow (t := a * b) (u := 8 * u) hab1 (by omega)
  have hsl : s ≤ l + 1 := by
    have : 2 ^ s < 2 ^ (l + 1) := by nlinarith
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le
  have hs3 : 4 * u < 2 ^ s * (a * b) := by rw [pow_succ] at hs2; nlinarith
  have hk : ∀ H ≤ C, H < (498 + 2) * 2 ^ s * (a * b) := fun H hH ↦ by nlinarith
  have hXa : ∀ x ∈ (X₀ : Set ℕ), ¬ a ∣ x := fun x hx ↦ haL x (mem_union_left _ hx)
  have hXb : ∀ x ∈ (X₀ : Set ℕ), ¬ b ∣ x := fun x hx ↦
    hbL x (mem_insert_of_mem (mem_union_left _ hx))
  have hXp : ∀ t ≥ 1, p + a * t ∉ (X₀ : Set ℕ) := by
    intro t ht hx
    have hat : 1 ≤ a * t := Nat.mul_pos hap.pos ht
    refine haL (a * t) (mem_union_right _ (mem_image.2 ⟨p + a * t, ?_, by simp⟩)) ⟨t, rfl⟩
    exact mem_filter.2 ⟨hx, by omega⟩
  have hcost : a + b + 2 * 498 + 3 * s + 6 + 2 ≤ cost r l := by
    rw [cost, ← hn]; omega
  have hX₀X : ∀ g, 1 ≤ g → g < C → g ∉ (X₀ : Set ℕ) → g ∉ (X : Set ℕ) := by
    intro g h1 h2 hg hgX
    exact hg (mem_filter.2 ⟨mem_insert_of_mem hgX, by omega, by omega⟩)
  rcases hzp with rfl | hzp | hzp
  · omega
  · -- a large target
    have hfz : z - p ∉ X := hf _ (by
      rw [forced, ite_eq_right (by omega), ite_eq_left (by omega)]; simp)
    have hpz : p - z = 0 := by omega
    have hX₀' : ∀ x, x ∉ X → x ∉ (X₀ : Set ℕ) := by
      intro x hx hx'
      have h1 := mem_filter.1 (mem_coe.1 hx')
      rcases mem_insert.1 h1.1 with h | h
      · omega
      · exact hx h
    have h1 := exists_branch (C := C) (X := X₀) (s := s) (k := 498) (p := p) (H := z - p) hab
      hap.two_le hbp.pos hXa hXb hXp (hX₀' _ hpX) (hX₀' _ hfz) (by omega) (by omega) (by omega)
      (hk _ (by omega))
    obtain ⟨G, q, h2, h3, h4, h5, h6⟩ := h1.attach_large (z := z) (by omega) hz (by omega)
    exact ⟨G, q, h2, fun g hg ↦ hX₀X g (h4 g hg).1 (h4 g hg).2 (h3 g hg), h4, by omega, h6⟩
  · -- a small target
    obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le (show z ≤ p by omega)
    have he : z + h - z = h := by omega
    have hfs : forced z (z + h) = {z + h, h, 2 * h, 3 * h} := by
      rw [forced, ite_eq_right (by omega), ite_eq_right (by omega), he]
    rw [he] at hX₀
    have hX₀e : (X₀ : Set ℕ) = insert h ((X₀ : Set ℕ) \ {h}) := by
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem]
      rw [hX₀]; simp; omega
    have hnot : ∀ x, x ≠ h → x ∉ X → x ∉ (X₀ : Set ℕ) := by
      intro x hxh hx hx'
      rcases mem_insert.1 (mem_filter.1 (mem_coe.1 hx')).1 with h | h
      · omega
      · exact hx h
    have h1 := exists_branch (C := C) (X := X₀) (s := s) (k := 498) (p := z + h) (H := 2 * h) hab
      hap.two_le hbp.pos hXa hXb hXp (hnot _ (by omega) hpX)
      (hnot _ (by omega) (hf _ (by rw [hfs]; simp))) (by omega) (by omega) (by omega)
      (hk _ (by omega))
    rw [hX₀e] at h1
    obtain ⟨G, q, h2, h3, h4, h5, h6⟩ := h1.attach_small rfl (by omega) (by omega) (by simp)
      (fun h' ↦ hnot (3 * h) (by omega) (hf _ (by rw [hfs]; simp)) h'.1)
    refine ⟨G, q, h2, fun g hg ↦ ?_, h4, by omega, h6⟩
    by_cases hgh : g = h
    · subst hgh; exact hf _ (by rw [hfs]; simp)
    · exact hX₀X g (h4 g hg).1 (h4 g hg).2 fun h' ↦ h3 g hg ⟨h', hgh⟩

/-- The solutions `p` of `x ∈ forced z p`. -/
theorem mem_forced {x z p : ℕ} (h : x ∈ forced z p) :
    p ∈ ({x, z - x, x + z, x / 2 + z, x / 3 + z} : Finset ℕ) := by
  unfold forced at h
  simp only [mem_insert, mem_singleton]
  split_ifs at h <;> simp only [mem_insert, mem_singleton] at h <;> omega

/-- Find the right equation among the 15 candidates. -/
local macro "forced_tac" : tactic => `(tactic| first
  | (exfalso; omega)
  | (left; omega)
  | (iterate 1 right
     left; omega)
  | (iterate 2 right
     left; omega)
  | (iterate 3 right
     left; omega)
  | (iterate 4 right
     left; omega)
  | (iterate 5 right
     left; omega)
  | (iterate 6 right
     left; omega)
  | (iterate 7 right
     left; omega)
  | (iterate 8 right
     left; omega)
  | (iterate 9 right
     left; omega)
  | (iterate 10 right
     left; omega)
  | (iterate 11 right
     left; omega)
  | (iterate 12 right
     left; omega)
  | (iterate 13 right
     left; omega)
  | (iterate 14 right
     omega))

/-- For targets at distance at least 2, the forced labels of `p` and `p + 1` meet for a bounded
number of `p`. -/
theorem forced_inter {x z₁ z₂ p : ℕ} (hz : z₁ + 2 ≤ z₂) (h : x ∈ forced z₁ p)
    (h' : x ∈ forced z₂ (p + 1)) :
    p ∈ ({(z₂ - 1) / 2, 2 * z₂ - 2, (3 * z₂ - 3) / 2, (z₁ - 1) / 2, (z₁ + z₂ - 1) / 2,
      2 * z₂ - 2 - z₁, (3 * z₂ - 3 - z₁) / 2, 2 * z₁ + 1, (2 * z₁ + z₂ - 1) / 3,
      2 * z₁ + 1 - z₂, 3 * z₂ - 3 - 2 * z₁, (3 * z₁ + 1) / 2, (3 * z₁ + z₂ - 1) / 4,
      (3 * z₁ + 1 - z₂) / 2, 3 * z₁ + 2 - 2 * z₂} : Finset ℕ) := by
  unfold forced at h h'
  rw [ite_eq_right (show ¬ z₂ = 0 by omega)] at h'
  simp only [mem_insert, mem_singleton]
  by_cases h0 : z₁ = 0
  · rw [ite_eq_left h0, mem_singleton] at h
    split_ifs at h' <;> simp only [mem_insert, mem_singleton] at h'
    · rcases h' with h' | h' <;> forced_tac
    · rcases h' with h' | h' | h' | h' <;> forced_tac
  · rw [ite_eq_right h0] at h
    split_ifs at h h' <;> simp only [mem_insert, mem_singleton] at h h'
    · rcases h with h | h <;> rcases h' with h' | h' <;> forced_tac
    · rcases h with h | h <;> rcases h' with h' | h' | h' | h' <;> forced_tac
    · rcases h with h | h | h | h <;> rcases h' with h' | h' <;> forced_tac
    · rcases h with h | h | h | h <;> rcases h' with h' | h' | h' | h' <;> forced_tac

theorem exists_window {u z₁ z₂ : ℕ} : ∃ w, 10 * u ≤ w ∧ w ≤ 250 * u ∧
    (2 * (w + u) + u ≤ z₁ ∨ 2 * z₁ + u ≤ w) ∧ (2 * (w + u) + u ≤ z₂ ∨ 2 * z₂ + u ≤ w) := by
  by_cases h1 : (2 * (10 * u + u) + u ≤ z₁ ∨ 2 * z₁ + u ≤ 10 * u) ∧
      (2 * (10 * u + u) + u ≤ z₂ ∨ 2 * z₂ + u ≤ 10 * u)
  · exact ⟨10 * u, le_rfl, by omega, h1⟩
  by_cases h2 : (2 * (50 * u + u) + u ≤ z₁ ∨ 2 * z₁ + u ≤ 50 * u) ∧
      (2 * (50 * u + u) + u ≤ z₂ ∨ 2 * z₂ + u ≤ 50 * u)
  · exact ⟨50 * u, by omega, by omega, h2⟩
  · exact ⟨250 * u, by omega, le_rfl, by omega⟩

theorem polyBdd_cost {r : ℕ → ℕ} (hr : PolyBdd r) : PolyBdd fun l ↦ cost (r l) l := by
  unfold cost
  exact (((PolyBdd.const 2).mul (((((PolyBdd.const 2).mul hr).add (.const 12)).mul
    (PolyBdd.id.add (.const 1))).add (.const 5) |>.pow 3)).add
      ((PolyBdd.const 3).mul (PolyBdd.id.add (.const 1)))).add (.const 1010)

/-- **Two targets.** -/
theorem exists_two_attached (R : ℕ) : ∃ M, ∀ C ≥ M, ∀ X : Finset ℕ, #X ≤ R → ∀ z₁ z₂,
    z₁ + 2 ≤ z₂ → z₂ ≤ C → ∃ p G₁ q₁ G₂ q₂, Disjoint G₁ G₂ ∧
      (∀ g ∈ G₁ ∪ G₂, g ∉ X ∧ 1 ≤ g ∧ g < C) ∧
      ReflTransGen (PStep C G₁ z₁) 0 q₁ ∧ Join (Sp G₁ q₁) p z₁ ∧
      ReflTransGen (PStep C G₂ z₂) 0 q₂ ∧ Join (Sp G₂ q₂) (p + 1) z₂ ∧ p + 1 ≤ C := by
  let r₂ : ℕ → ℕ := fun l ↦ R + 4 + cost (R + 4) l
  let F : ℕ → ℕ := fun l ↦
    1000 * (2 * ((2 * r₂ l + 12) * (l + 1) + 5) ^ 6 + (10 * R + 17))
  have hr₂ : PolyBdd r₂ := (PolyBdd.const (R + 4)).add (polyBdd_cost (.const (R + 4)))
  have hF : PolyBdd F := (PolyBdd.const 1000).mul (((PolyBdd.const 2).mul
    (((((PolyBdd.const 2).mul hr₂).add (.const 12)).mul
      (PolyBdd.id.add (.const 1))).add (.const 5) |>.pow 6)).add (.const (10 * R + 17)))
  obtain ⟨M, hM⟩ := hF.eventually_le
  refine ⟨2 ^ M, fun C hC X hX z₁ z₂ hz hzC ↦ ?_⟩
  have hC0 : C ≠ 0 := by have := Nat.one_le_two_pow (n := M); omega
  set l := Nat.log 2 C with hl
  have hl1 : 2 ^ l ≤ C := Nat.pow_log_le_self 2 hC0
  have hl2 : C < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) C
  have hFl : F l ≤ C := (hM l ((Nat.le_log_iff_pow_le (by norm_num) hC0).2 hC)).trans hl1
  set u := C / 1000 with hu
  have hu1 : u * 1000 ≤ C := Nat.div_mul_le_self _ _
  have hu2 : C < (u + 1) * 1000 := by omega
  have hu3 : 2 * ((2 * r₂ l + 12) * (l + 1) + 5) ^ 6 + (10 * R + 17) ≤ u := by
    rw [hu, Nat.le_div_iff_mul_le (by norm_num), mul_comm]; exact hFl
  have hu4 : 2 * ((2 * (R + 4) + 12) * (l + 1) + 5) ^ 6 ≤ u := by
    refine le_trans ?_ (le_trans (Nat.le_add_right _ (10 * R + 17)) hu3)
    have : R + 4 ≤ r₂ l := Nat.le_add_right _ _
    gcongr
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := exists_window (u := u) (z₁ := z₁) (z₂ := z₂)
  -- choose `p`
  set five : ℕ → ℕ → Finset ℕ := fun z x ↦ {x, z - x, x + z, x / 2 + z, x / 3 + z}
  have h5 : ∀ z x, #(five z x) ≤ 5 := fun z x ↦ card_le_five
  set fifteen : Finset ℕ := {(z₂ - 1) / 2, 2 * z₂ - 2, (3 * z₂ - 3) / 2, (z₁ - 1) / 2,
    (z₁ + z₂ - 1) / 2, 2 * z₂ - 2 - z₁, (3 * z₂ - 3 - z₁) / 2, 2 * z₁ + 1, (2 * z₁ + z₂ - 1) / 3,
    2 * z₁ + 1 - z₂, 3 * z₂ - 3 - 2 * z₁, (3 * z₁ + 1) / 2, (3 * z₁ + z₂ - 1) / 4,
    (3 * z₁ + 1 - z₂) / 2, 3 * z₁ + 2 - 2 * z₂} with h15
  have h15c : #fifteen ≤ 15 := by
    rw [h15]
    repeat refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  set bad := X.biUnion (five z₁) ∪ (X.biUnion (five z₂)).image (· - 1) ∪ fifteen with hbad
  have hbadc : #bad ≤ 10 * R + 15 := by
    have h1 := card_biUnion_le_card_mul X (five z₁) 5 fun x _ ↦ h5 _ _
    have h2 := card_biUnion_le_card_mul X (five z₂) 5 fun x _ ↦ h5 _ _
    have h3 := card_image_le (s := X.biUnion (five z₂)) (f := (· - 1))
    refine (card_union_le _ _).trans ((add_le_add (card_union_le _ _) le_rfl).trans ?_)
    omega
  obtain ⟨p, hp, hpb⟩ := exists_mem_notMem_of_card_lt_card (s := bad) (t := Ico w (w + u))
    (by rw [Nat.card_Ico]; omega)
  rw [mem_Ico] at hp
  rw [hbad, mem_union, mem_union, not_or, not_or] at hpb
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hpb
  have hf1 : ∀ x ∈ forced z₁ p, x ∉ X := fun x hx hxX ↦
    hb1 (mem_biUnion.2 ⟨x, hxX, mem_forced hx⟩)
  have hf2 : ∀ x ∈ forced z₂ (p + 1), x ∉ X := fun x hx hxX ↦
    hb2 (mem_image.2 ⟨p + 1, mem_biUnion.2 ⟨x, hxX, mem_forced hx⟩, by simp⟩)
  have hf3 : ∀ x ∈ forced z₁ p, x ∉ forced z₂ (p + 1) := fun x hx hx' ↦
    hb3 (forced_inter hz hx hx')
  obtain ⟨G₁, q₁, h1, h2, h3, h4, h5', h6⟩ := exists_attached (C := C) (r := R + 4) (u := u)
    (l := l) (z := z₁) (p := p) (X := X ∪ forced z₂ (p + 1))
    ((card_union_le _ _).trans (by have := card_forced_le z₂ (p + 1); omega)) hu1 hu2 hl2 hu4
    (by omega) (by omega) (by omega) (by omega)
    (fun x hx hx' ↦ (mem_union.1 hx').elim (hf1 x hx) (hf3 x hx))
  obtain ⟨G₂, q₂, h1', h2', h3', h4', h5'', h6'⟩ := exists_attached (C := C) (r := r₂ l) (u := u)
    (l := l) (z := z₂) (p := p + 1) (X := X ∪ G₁)
    ((card_union_le _ _).trans (by change _ ≤ R + 4 + cost (R + 4) l; omega)) hu1 hu2 hl2
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun x hx hx' ↦ (mem_union.1 hx').elim (hf2 x hx) fun h ↦ h2 x h (mem_union_right _ hx))
  refine ⟨p, G₁, q₁, G₂, q₂, ?_, ?_, h5', h6, h5'', h6', by omega⟩
  · exact Finset.disjoint_left.2 fun x hx hx' ↦ h2' x hx' (mem_union_right _ hx)
  · intro g hg
    rcases mem_union.1 hg with hg | hg
    · exact ⟨fun h ↦ h2 g hg (mem_union_left _ h), h3 g hg⟩
    · exact ⟨fun h ↦ h2' g hg (mem_union_left _ h), h3' g hg⟩

end LittleGrasshopper.Sliding
