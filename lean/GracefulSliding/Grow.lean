/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.Branch

/-!
# Attaching a label to a target

We grow a branch through a label `p` up to a label `H`. The sums use two coprime steps `a`, `b`
that do not divide the forbidden labels, so the auxiliary labels avoid these automatically.
-/

noncomputable section

open Finset Submodule Relation

namespace LittleGrasshopper.Sliding

/-- A branch at `x` with at most `n` labels, containing `S` and avoiding `X`. -/
def HasBranch (C : ℕ) (X : Set ℕ) (n : ℕ) (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ B q, Branch C X B x q ∧ #B ≤ n ∧ S ⊆ B

variable {C z n : ℕ} {S : Finset ℕ} {X : Set ℕ} {x x₀ y a b s : ℕ}

theorem HasBranch.grow (h : HasBranch C X n S x) (hy : y ∈ S) (hX : x + y ∉ X)
    (hC : x + y ≤ C) : HasBranch C X (n + 1) S (x + y) := by
  obtain ⟨B, q, hB, hn, hS⟩ := h
  exact ⟨_, _, hB.grow (hS hy) hX hC, (card_insert_le _ _).trans (by omega),
    hS.trans (subset_insert _ _)⟩

theorem HasBranch.self (h : HasBranch C X n S x) : HasBranch C X n (insert x S) x := by
  obtain ⟨B, q, hB, hn, hS⟩ := h
  exact ⟨B, q, hB, hn, insert_subset hB.mem hS⟩

theorem HasBranch.mono {n' : ℕ} {S' : Finset ℕ} (h : HasBranch C X n S x) (hn : n ≤ n')
    (hS : S' ⊆ S) : HasBranch C X n' S' x := by
  obtain ⟨B, q, hB, hn', hS'⟩ := h
  exact ⟨B, q, hB, hn'.trans hn, hS.trans hS'⟩

theorem branch_multiples (ha : 1 ≤ a) (hX : ∀ u ∈ X, ¬ a ∣ u) {k : ℕ} (hk : 1 ≤ k)
    (hC : k * a ≤ C) : ∃ q, Branch C X ((Icc 1 k).image (· * a)) (k * a) q := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨0, ?_⟩
    simpa using Branch.single (X := X) (x := a) (fun h ↦ hX a h dvd_rfl) ha (by simpa using hC)
  | succ k hk ih =>
    obtain ⟨q, hq⟩ := ih ((Nat.mul_le_mul_right a (Nat.le_succ k)).trans hC)
    have hmem : a ∈ (Icc 1 k).image (· * a) := mem_image.2 ⟨1, by simp; omega, by simp⟩
    have := hq.grow hmem (fun h ↦ hX _ h ⟨k + 1, by ring⟩) (by linarith [hC])
    rw [show k * a + a = (k + 1) * a by ring, ← Finset.image_insert (· * a),
      insert_Icc_right_eq_Icc_add_one (by omega)] at this
    exact ⟨_, this⟩

/-- The branches of multiples of `a` and `b` meet at `a * b`. -/
theorem two_branches (ha : 2 ≤ a) (hb : 1 ≤ b) (hab : a.Coprime b) (hXa : ∀ u ∈ X, ¬ a ∣ u)
    (hXb : ∀ u ∈ X, ¬ b ∣ u) (hC : a * b ≤ C) :
    HasBranch C X (a + b) ((Icc 1 b).image (· * a) ∪ (Icc 1 (a - 1)).image (· * b)) (a * b) := by
  obtain ⟨q, hq⟩ := branch_multiples (C := C) (by omega) hXa hb (by linarith)
  obtain ⟨r, hr⟩ := branch_multiples (C := C) (k := a - 1) hb hXb (by omega)
    ((Nat.mul_le_mul_right b (Nat.sub_le a 1)).trans hC)
  have hd : Disjoint ((Icc 1 (a - 1)).image (· * b)) ((Icc 1 b).image (· * a)) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
    obtain ⟨j, hj, hij⟩ := mem_image.1 hu'
    have : a ∣ i := hab.dvd_of_dvd_mul_right ⟨j, by linarith⟩
    have := Nat.le_of_dvd (by simp at hi; omega) this
    simp at hi; omega
  have hsum : (a - 1) * b + b = b * a := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    simp; ring
  obtain ⟨q', hq'⟩ := hr.merge hq hd (y := b) (mem_image.2 ⟨1, by simp; omega, by simp⟩)
    (mem_image.2 ⟨b, by simp; omega, hsum.symm⟩)
  rw [mul_comm b a] at hq'
  refine ⟨_, q', hq', ?_, by rw [union_comm]⟩
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := Icc 1 (a - 1)) (f := (· * b))
  have h2 := card_image_le (s := Icc 1 b) (f := (· * a))
  rw [Nat.card_Icc] at h1 h2
  omega

theorem HasBranch.double (h : HasBranch C X n S x) (hX : ∀ i, 2 ^ i * x ∉ X)
    (hC : 2 ^ s * x ≤ C) :
    HasBranch C X (n + s) (S ∪ (range (s + 1)).image (2 ^ · * x)) (2 ^ s * x) := by
  induction s with
  | zero =>
    rw [zero_add, range_one, image_singleton, union_comm, ← insert_eq]
    simpa using h.self
  | succ s ih =>
    have hs : 2 ^ (s + 1) * x = 2 ^ s * x + 2 ^ s * x := by ring
    have h' := (ih (by omega)).grow (y := 2 ^ s * x)
      (mem_union_right _ (mem_image.2 ⟨s, by simp, rfl⟩)) (hs ▸ hX _) (hs ▸ hC)
    rw [← hs] at h'
    refine h'.self.mono (by omega) ?_
    rw [range_add_one (n := s + 1), image_insert, union_insert]

/-- Add a multiple of `a` in `S`. -/
theorem HasBranch.add {t r : ℕ} (h : HasBranch C X n S (x₀ + a * t)) (hr : a * r ∈ S)
    (hX : ∀ t ≥ 1, x₀ + a * t ∉ X) (hr1 : 1 ≤ r) (hC : x₀ + a * (t + r) ≤ C) :
    HasBranch C X (n + 1) S (x₀ + a * (t + r)) := by
  have he : x₀ + a * (t + r) = x₀ + a * t + a * r := by ring
  rw [he]
  exact h.grow hr (he ▸ hX _ (by omega)) (he ▸ hC)

theorem HasBranch.add_lt {t : ℕ} (hb : 1 ≤ b) (hX : ∀ t ≥ 1, x₀ + a * t ∉ X)
    (hS : ∀ i ≤ s, a * (2 ^ i * b) ∈ S) {j : ℕ} (hj : j < 2 ^ (s + 1))
    (h : HasBranch C X n S (x₀ + a * t)) (hC : x₀ + a * (t + j * b) ≤ C) :
    HasBranch C X (n + s + 1) S (x₀ + a * (t + j * b)) := by
  induction s generalizing j t n with
  | zero =>
    obtain rfl | rfl : j = 0 ∨ j = 1 := by simp at hj; omega
    · simpa using h.mono (Nat.le_succ n) subset_rfl
    · simpa using h.add (r := b) (by simpa using hS 0 le_rfl) hX hb (by simpa using hC)
  | succ s ih =>
    by_cases hj' : j < 2 ^ (s + 1)
    · exact (ih (fun i hi ↦ hS i (by omega)) hj' h hC).mono (by omega) subset_rfl
    · push Not at hj'
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj'
      have he : t + (2 ^ (s + 1) + j') * b = t + 2 ^ (s + 1) * b + j' * b := by ring
      rw [he] at hC ⊢
      have h1 := h.add (hS (s + 1) le_rfl) hX (Nat.mul_pos (by positivity) hb)
        (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left a (Nat.le_add_right _ _)) _) hC)
      exact (ih (fun i hi ↦ hS i (by omega)) (by rw [pow_succ _ (s + 1)] at hj; omega) h1
        hC).mono (by omega) subset_rfl

theorem HasBranch.add_many {t k : ℕ} (hb : 1 ≤ b) (hX : ∀ t ≥ 1, x₀ + a * t ∉ X)
    (hS : ∀ i ≤ s, a * (2 ^ i * b) ∈ S) {j : ℕ} (hj : j < (k + 2) * 2 ^ s)
    (h : HasBranch C X n S (x₀ + a * t)) (hC : x₀ + a * (t + j * b) ≤ C) :
    HasBranch C X (n + k + s + 1) S (x₀ + a * (t + j * b)) := by
  induction k generalizing j t n with
  | zero => simpa using h.add_lt hb hX hS (by rw [pow_succ]; omega) hC
  | succ k ih =>
    by_cases hj' : j < 2 ^ s
    · exact (h.add_lt hb hX hS (by rw [pow_succ]; omega) hC).mono (by omega) subset_rfl
    · push Not at hj'
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj'
      have he : t + (2 ^ s + j') * b = t + 2 ^ s * b + j' * b := by ring
      rw [he] at hC ⊢
      have h1 := h.add (hS s le_rfl) hX (Nat.mul_pos (by positivity) hb)
        (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left a (Nat.le_add_right _ _)) _) hC)
      exact (ih (by nlinarith) h1 hC).mono (by omega) subset_rfl

theorem exists_decomposition (hab : a.Coprime b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : 2 * (a * b) ≤ n) : ∃ j i₁ i₂, i₁ < b ∧ i₂ < a ∧ n = j * (a * b) + i₁ * a + i₂ * b := by
  obtain ⟨i₁, h1, h1'⟩ := Nat.exists_mul_mod_eq_of_coprime n hab (by omega)
  obtain ⟨i₂, h2, h2'⟩ := Nat.exists_mul_mod_eq_of_coprime n hab.symm (by omega)
  have hle : i₁ * a + i₂ * b ≤ n := by nlinarith
  have hd : a * b ∣ n - (i₁ * a + i₂ * b) := by
    refine hab.mul_dvd_of_dvd_of_dvd ?_ ?_
    · rw [← Nat.modEq_iff_dvd' hle]
      change (i₁ * a + i₂ * b) % a = n % a
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, mul_comm, h2']
    · rw [← Nat.modEq_iff_dvd' hle]
      change (i₁ * a + i₂ * b) % b = n % b
      rw [Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod, mul_comm, h1']
  obtain ⟨j, hj⟩ := hd
  exact ⟨j, i₁, i₂, h1, h2, by rw [mul_comm j]; omega⟩

theorem HasBranch.reach {k H : ℕ} (hab : a.Coprime b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : HasBranch C X n S x₀) (hX : ∀ t ≥ 1, x₀ + a * t ∉ X)
    (hS : ∀ i ≤ s, a * (2 ^ i * b) ∈ S) (hSa : ∀ i, 1 ≤ i → i < b → a * i ∈ S)
    (hSb : ∀ i, 1 ≤ i → i < a → i * b ∈ S) (hHX : H ∉ X) (hHC : H ≤ C)
    (hH : x₀ + 2 * (a * b) ≤ H) (hHk : H < (k + 2) * 2 ^ s * (a * b)) :
    HasBranch C X (n + k + s + 3) S H := by
  obtain ⟨j, i₁, i₂, h1, h2, hj⟩ := exists_decomposition (n := H - x₀) hab ha hb (by omega)
  have hH' : H = x₀ + a * (0 + j * b + i₁) + i₂ * b := by
    have : j * (a * b) = a * (j * b) := by ring
    have : i₁ * a = a * i₁ := by ring
    rw [mul_add, zero_add]; omega
  have hjk : j < (k + 2) * 2 ^ s := by
    have : j * (a * b) < (k + 2) * 2 ^ s * (a * b) := by omega
    exact lt_of_mul_lt_mul_right this (Nat.zero_le _)
  have h3 : HasBranch C X (n + k + s + 1) S (x₀ + a * (0 + j * b)) := by
    refine HasBranch.add_many hb hX hS hjk (by simpa using h) ?_
    rw [mul_add] at hH'; omega
  have h4 : HasBranch C X (n + k + s + 2) S (x₀ + a * (0 + j * b + i₁)) := by
    rcases Nat.eq_zero_or_pos i₁ with rfl | hi
    · simpa using h3.mono (Nat.le_succ _) subset_rfl
    · exact h3.add (hSa _ hi h1) hX hi (by omega)
  rcases Nat.eq_zero_or_pos i₂ with rfl | hi
  · rw [zero_mul, add_zero] at hH'
    rw [hH']; exact h4.mono (Nat.le_succ _) subset_rfl
  · rw [hH'] at hHX hHC ⊢
    exact h4.grow (hSb _ hi h2) hHX hHC

/-- A branch at `H` that contains `p`. -/
theorem exists_branch {p H k : ℕ} (hab : a.Coprime b) (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hXa : ∀ u ∈ X, ¬ a ∣ u) (hXb : ∀ u ∈ X, ¬ b ∣ u) (hXp : ∀ t ≥ 1, p + a * t ∉ X)
    (hp : p ∉ X) (hH : H ∉ X) (h1 : 2 ^ s * (a * b) + 2 * (a * b) ≤ p)
    (h2 : p + 2 * (a * b) ≤ H) (hC : H ≤ C) (h3 : H < (k + 2) * 2 ^ s * (a * b)) :
    HasBranch C X (a + b + 2 * k + 3 * s + 6) {p} H := by
  have hab1 : 1 ≤ a * b := Nat.mul_pos (by omega) hb
  have hsle : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have h0 := (two_branches (C := C) ha hb hab hXa hXb (by nlinarith)).double (s := s)
    (fun i hi ↦ hXa _ hi ⟨2 ^ i * b, by ring⟩) (by omega)
  set S₀ := (Icc 1 b).image (· * a) ∪ (Icc 1 (a - 1)).image (· * b) ∪
    (range (s + 1)).image (2 ^ · * (a * b))
  have hS : ∀ i ≤ s, a * (2 ^ i * b) ∈ S₀ := fun i hi ↦
    mem_union_right _ (mem_image.2 ⟨i, by simp; omega, by ring⟩)
  have hSa : ∀ i, 1 ≤ i → i < b → a * i ∈ S₀ := fun i hi hi' ↦
    mem_union_left _ (mem_union_left _ (mem_image.2 ⟨i, by simp; omega, by ring⟩))
  have hSb : ∀ i, 1 ≤ i → i < a → i * b ∈ S₀ := fun i hi hi' ↦
    mem_union_left _ (mem_union_right _ (mem_image.2 ⟨i, by simp; omega, rfl⟩))
  have h4 := (h0.reach (k := k) (H := p) hab (by omega) hb
    (fun t _ h ↦ hXa _ h ⟨2 ^ s * b + t, by ring⟩) hS hSa hSb hp (by omega) (by omega)
    (by omega)).self
  have h5 := h4.reach (k := k) (H := H) hab (by omega) hb hXp
    (fun i hi ↦ mem_insert_of_mem (hS i hi)) (fun i hi hi' ↦ mem_insert_of_mem (hSa i hi hi'))
    (fun i hi hi' ↦ mem_insert_of_mem (hSb i hi hi')) hH hC h2 h3
  exact h5.mono (by omega) (by simp)

/-- The outcome of the construction: the label `p` hangs from the target `z`. -/
def Attached (C : ℕ) (X : Set ℕ) (n p z : ℕ) : Prop :=
  ∃ G q, p ∈ G ∧ (∀ g ∈ G, g ∉ X) ∧ (∀ g ∈ G, 1 ≤ g ∧ g < C) ∧ #G ≤ n ∧
    ReflTransGen (PStep C G z) 0 q ∧ Join (Sp G q) p z

theorem HasBranch.attach_large {p h : ℕ} (hb : HasBranch C X n {p} h) (hz : p + h = z)
    (hC : z ≤ C) (hp1 : 1 ≤ p) : Attached C X n p z := by
  obtain ⟨B, q, hB, hn, hS⟩ := hb
  have hpB : p ∈ B := hS (by simp)
  have hle : ∀ g ∈ B, g ≤ C := fun g hg ↦ (hB.pos g hg).2.trans hB.le
  have hsp : Sp (B.erase h : Finset ℕ) q ≤ Sp B (Function.update q h p) := by
    rw [Sp_congr (p' := Function.update q h p)
      (fun d hd ↦ by rw [Function.update_of_ne]; rintro rfl; simp at hd)]
    exact Sp_mono (by simp)
  have hpz : Join (Sp B (Function.update q h p)) p z :=
    join_edge (g := h) (by exact_mod_cast hB.mem) (by simp) hz
  refine ⟨B, Function.update q h p, hpB, hB.avoid, fun g hg ↦ ⟨(hB.pos g hg).1, ?_⟩, hn, ?_, hpz⟩
  · have := (hB.pos g hg).2; omega
  refine (path_extend hB.path subset_rfl hle z).tail
    ⟨hB.good.target z, ⟨fun g hg ↦ ?_, fun g hg ↦ ?_, fun g hg ↦ ?_⟩, h, hB.mem,
      fun e he ↦ (Function.update_of_ne he _ _).symm⟩
  · rw [Function.update_of_ne (by rintro rfl; exact hg hB.mem)]
    exact hB.good.off g hg
  · by_cases hgx : g = h
    · subst hgx; rw [Function.update_self]; omega
    · rw [Function.update_of_ne hgx]; exact hB.bound g hg
  · refine Join.trans (Join.mono le_sup_left ?_) ((join_tie (X := {z}) rfl).mono le_sup_right)
    exact ((hB.join g hg).mono hsp).trans (((hB.join p hpB).mono hsp).symm.trans hpz)

theorem HasBranch.attach_small {p h : ℕ} (hb : HasBranch C (insert h X) n {p} (2 * h))
    (hz : z + h = p) (hC : 3 * h < C) (hh : 1 ≤ h) (hX : h ∉ X) (hX3 : 3 * h ∉ X) :
    Attached C X (n + 2) p z := by
  obtain ⟨B, q, hB, hn, hS⟩ := hb
  have hpB : p ∈ B := hS (by simp)
  have hhB : h ∉ B := fun h' ↦ hB.avoid h h' (Set.mem_insert _ _)
  have h3B : 3 * h ∉ B := fun h' ↦ by have := (hB.pos _ h').2; omega
  set G := insert h (insert (3 * h) B) with hG
  have hBG : B ⊆ G := (subset_insert _ _).trans (subset_insert _ _)
  have hhG : h ∈ G := mem_insert_self _ _
  have h3G : 3 * h ∈ G := mem_insert_of_mem (mem_insert_self _ _)
  have h2G : 2 * h ∈ G := hBG hB.mem
  have hle : ∀ g ∈ G, 1 ≤ g ∧ g < C := by
    intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · omega
    rcases mem_insert.1 hg with rfl | hg
    · omega
    · have := hB.pos g hg; omega
  have hpC : p < C := (hle p (hBG hpB)).2
  let q₁ := Function.update q h h
  let q₂ := Function.update q₁ (2 * h) h
  let q₃ := Function.update q₂ h z
  have e1 : ∀ g, g ≠ h → q₁ g = q g := fun g hg ↦ Function.update_of_ne hg _ _
  have e2 : ∀ g, g ≠ h → g ≠ 2 * h → q₂ g = q g := fun g hg hg' ↦
    (Function.update_of_ne hg' _ _).trans (e1 g hg)
  have e3 : ∀ g, g ≠ h → g ≠ 2 * h → q₃ g = q g := fun g hg hg' ↦
    (Function.update_of_ne hg _ _).trans (e2 g hg hg')
  have e1h : q₁ h = h := Function.update_self _ _ _
  have e2h : q₂ h = h := (Function.update_of_ne (by omega) _ _).trans e1h
  have e22 : q₂ (2 * h) = h := Function.update_self _ _ _
  have e3h : q₃ h = z := Function.update_self _ _ _
  have e32 : q₃ (2 * h) = h := (Function.update_of_ne (by omega) _ _).trans e22
  have q3h : q (3 * h) = 0 := hB.off _ fun h' ↦ h3B (mem_of_mem_erase h')
  have hsp : ∀ r : ℕ → ℕ, (∀ g, g ≠ h → g ≠ 2 * h → r g = q g) →
      Sp (B.erase (2 * h) : Finset ℕ) q ≤ Sp G r := by
    intro r hr
    rw [Sp_congr (p' := r) fun d hd ↦ ?_]
    · exact Sp_mono (by exact_mod_cast (erase_subset _ _).trans hBG)
    · simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at hd
      exact (hr d (by rintro rfl; exact hhB hd.1) hd.2).symm
  have hoff : ∀ r : ℕ → ℕ, (∀ g, g ≠ h → g ≠ 2 * h → r g = q g) → ∀ g ∉ G, r g = 0 := by
    intro r hr g hg
    rw [hr g (by rintro rfl; exact hg hhG) (by rintro rfl; exact hg h2G)]
    exact hB.good.off g fun h' ↦ hg (hBG h')
  have hbd : ∀ r : ℕ → ℕ, (∀ g, g ≠ h → g ≠ 2 * h → r g = q g) → r h + h ≤ C →
      r (2 * h) + 2 * h ≤ C → ∀ g ∈ G, r g + g ≤ C := by
    intro r hr h1 h2 g hg
    by_cases hg1 : g = h
    · subst hg1; exact h1
    by_cases hg2 : g = 2 * h
    · subst hg2; exact h2
    rw [hr g hg1 hg2]
    by_cases hg' : g ∈ B
    · exact hB.bound g hg'
    · rw [hB.good.off g hg']; have := hle g hg; omega
  -- it is enough to join `h`, `2 * h` and `3 * h`
  have hjoin : ∀ r : ℕ → ℕ, (∀ g, g ≠ h → g ≠ 2 * h → r g = q g) →
      Join (Sp G r ⊔ tie {z}) h 0 → Join (Sp G r ⊔ tie {z}) (2 * h) 0 →
      ∀ g ∈ G, Join (Sp G r ⊔ tie {z}) g 0 := by
    intro r hr h1 h2 g hg
    rcases mem_insert.1 hg with rfl | hg
    · exact h1
    rcases mem_insert.1 hg with rfl | hg
    · refine (join_spoke (by exact_mod_cast h3G) ?_).mono le_sup_left
      rw [hr _ (by omega) (by omega), q3h]
    · exact ((hB.join g hg).mono ((hsp r hr).trans le_sup_left)).trans h2
  have s3 : ∀ r : ℕ → ℕ, (∀ g, g ≠ h → g ≠ 2 * h → r g = q g) →
      Join (Sp G r ⊔ tie {z}) (3 * h) 0 := fun r hr ↦
    (join_spoke (by exact_mod_cast h3G) (by rw [hr _ (by omega) (by omega), q3h])).mono le_sup_left
  have g0 : Good C G z q := (hB.good.extend hBG fun g hg ↦ (hle g hg).2.le).target z
  have g1 : Good C G z q₁ := by
    have hr : ∀ g, g ≠ h → g ≠ 2 * h → q₁ g = q g := fun g hg _ ↦ e1 g hg
    have h12 : Join (Sp G q₁) h (2 * h) := join_edge (g := h) (by exact_mod_cast hhG) e1h (by omega)
    have h2 : Join (Sp G q₁ ⊔ tie {z}) (2 * h) 0 := (join_spoke (by exact_mod_cast h2G)
      (by rw [e1 _ (by omega)]; exact hB.self)).mono le_sup_left
    refine ⟨hoff _ hr, hbd _ hr (by omega) ?_, hjoin _ hr ((h12.mono le_sup_left).trans h2) h2⟩
    rw [e1 _ (by omega), hB.self]; omega
  have g2 : Good C G z q₂ := by
    have h12 : Join (Sp G q₂) h (2 * h) := join_edge (g := h) (by exact_mod_cast hhG) e2h (by omega)
    have h13 : Join (Sp G q₂) h (3 * h) :=
      join_edge (g := 2 * h) (by exact_mod_cast h2G) e22 (by omega)
    have h1 := (h13.mono (le_sup_left (b := tie {z}))).trans (s3 _ e2)
    exact ⟨hoff _ e2, hbd _ e2 (by omega) (by omega),
      hjoin _ e2 h1 ((h12.symm.mono le_sup_left).trans h1)⟩
  have hpz : Join (Sp G q₃) p z := (join_edge (g := h) (by exact_mod_cast hhG) e3h hz).symm
  have g3 : Good C G z q₃ := by
    have h13 : Join (Sp G q₃) h (3 * h) :=
      join_edge (g := 2 * h) (by exact_mod_cast h2G) e32 (by omega)
    have h1 := (h13.mono (le_sup_left (b := tie {z}))).trans (s3 _ e3)
    refine ⟨hoff _ e3, hbd _ e3 (by omega) (by omega), hjoin _ e3 h1 ?_⟩
    exact (((hB.join p hpB).mono ((hsp _ e3).trans le_sup_left)).symm.trans
      (hpz.mono le_sup_left)).trans ((join_tie (X := {z}) rfl).mono le_sup_right)
  refine ⟨G, q₃, hBG hpB, ?_, hle, ?_, ?_, hpz⟩
  · intro g hg
    rcases mem_insert.1 hg with rfl | hg
    · exact hX
    rcases mem_insert.1 hg with rfl | hg
    · exact hX3
    · exact fun h' ↦ hB.avoid g hg (Set.mem_insert_of_mem _ h')
  · have h1 : #G ≤ #(insert (3 * h) B) + 1 := card_insert_le _ _
    have h2 := card_insert_le (3 * h) B
    omega
  · refine (((path_extend hB.path hBG (fun g hg ↦ (hle g hg).2.le) z).tail
      ⟨g0, g1, h, hhG, fun e he ↦ (e1 e he).symm⟩).tail
      ⟨g1, g2, 2 * h, h2G, fun e he ↦ (Function.update_of_ne he _ _).symm⟩).tail
      ⟨g2, g3, h, hhG, fun e he ↦ (Function.update_of_ne he _ _).symm⟩

end LittleGrasshopper.Sliding
