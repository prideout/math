/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.ChecksU1
public import Concordance.ChecksU2
public import Concordance.ChecksV1
public import Concordance.ChecksV2
public import Concordance.Cover
public import Concordance.Special

/-!
# Lemma 4: twisted Fox determinants on the two axes

For a character `ψ : G_K → 𝔽₇₀₁`, `D ψ ∈ ℤ[ζ][t]` is the determinant of the `55 × 55` Fox matrix
with phases `ζ^{ψ(e_{j,k})}`. Its reduction `ρ (D ψ) ∈ L[t]` depends only on the orbit of `ψ`
under the deck shift (`D_comp_τ`). For every `s ∈ 𝔽₇₀₁`, `ρ D(s U₀)` and `ρ D(s V₀)` are nonzero,
and `t = r` is a root of multiplicity `1` if `s ∈ H = ⟨210⟩` and `0` otherwise (`lemma4U`,
`lemma4V`). The proof reduces `s` to one of the `140` coset representatives and uses the kernel
checks of the modules `ChecksU1`, …, `Special`.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

open Polynomial

/-- The phases `ζ^{ψ(e_{j,k})}` of a character `ψ`. -/
noncomputable def phase (ψ : GK →+ ZMod 701) (j : Fin 12) (k : Fin 5) : O :=
  ζO ^ (ψ (e j k)).val

/-- The twisted Fox determinant `D(ψ) = det F(ψ) ∈ ℤ[ζ][t]`. -/
noncomputable def D (ψ : GK →+ ZMod 701) : O[X] :=
  (fox (fun j k ↦ C (phase ψ j k)) X).det

theorem map_D (ψ : GK →+ ZMod 701) :
    (D ψ).map ρ = (fox (fun (j : Fin 12) (k : Fin 5) ↦ C (z ^ (ψ (e j k)).val)) X).det := by
  rw [D, ← coe_mapRingHom, RingHom.map_det, RingHom.mapMatrix_apply, fox_map]
  simp [phase]

/-- Orbit invariance: precomposing with the deck shift does not change `D`. -/
theorem D_comp_τ (ψ : GK →+ ZMod 701) : D (ψ.comp τ.toAddMonoidHom) = D ψ := by
  have : (fun j k ↦ C (phase (ψ.comp τ.toAddMonoidHom) j k)) =
      shiftPhase (fun j k ↦ C (phase ψ j k)) := by
    funext j k
    simp [phase, shiftPhase, τ_e]
  rw [D, D, this, det_fox_shiftPhase _ X_ne_zero]

theorem D_U_orbit (s : ZMod 701) (k : ℕ) : D ((α ^ k * s) • U0) = D (s • U0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (α * (α ^ k * s)) • U0 = ((α ^ k * s) • U0).comp τ.toAddMonoidHom := by
      ext x
      simp [U0_τ]
      ring
    rw [pow_succ', mul_assoc, this, D_comp_τ, ih]

theorem D_V_orbit (s : ZMod 701) (k : ℕ) : D ((β ^ k * s) • V0) = D (s • V0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : (β * (β ^ k * s)) • V0 = ((β ^ k * s) • V0).comp τ.toAddMonoidHom := by
      ext x
      simp [V0_τ]
      ring
    rw [pow_succ', mul_assoc, this, D_comp_τ, ih]

theorem uN_eq : ∀ j : Fin 12, uN j = uL.getD j 0 := by decide

theorem vN_eq : ∀ j : Fin 12, vN j = vL.getD j 0 := by decide

theorem val_U (t : ℕ) (j : Fin 12) (k : Fin 5) :
    (((t : ZMod 701) • U0) (e j k)).val = exU t j k := by
  have : ((t : ZMod 701) • U0) (e j k) = ((t * uL.getD j 0 * 210 ^ (k : ℕ) : ℕ) : ZMod 701) := by
    rw [AddMonoidHom.smul_apply, U0_e, uN_eq, smul_eq_mul, α]
    push_cast
    ring
  rw [this, ZMod.val_natCast]
  rfl

theorem val_V (t : ℕ) (j : Fin 12) (k : Fin 5) :
    (((t : ZMod 701) • V0) (e j k)).val = exV t j k := by
  have : ((t : ZMod 701) • V0) (e j k) = ((t * vL.getD j 0 * 464 ^ (k : ℕ) : ℕ) : ZMod 701) := by
    rw [AddMonoidHom.smul_apply, V0_e, vN_eq, smul_eq_mul, β]
    push_cast
    ring
  rw [this, ZMod.val_natCast]
  rfl

theorem exU_le (t : ℕ) : ∀ j < 12, ∀ k < 5, exU t j k ≤ 701 :=
  fun _ _ _ _ ↦ (Nat.mod_lt _ (by norm_num)).le

theorem exV_le (t : ℕ) : ∀ j < 12, ∀ k < 5, exV t j k ≤ 701 :=
  fun _ _ _ _ ↦ (Nat.mod_lt _ (by norm_num)).le

theorem mapD_U (t : ℕ) : (D ((t : ZMod 701) • U0)).map ρ =
    (fox (fun (j : Fin 12) (k : Fin 5) ↦ C (z ^ exU t j k)) X).det := by
  simp_rw [map_D, val_U]

theorem mapD_V (t : ℕ) : (D ((t : ZMod 701) • V0)).map ρ =
    (fox (fun (j : Fin 12) (k : Fin 5) ↦ C (z ^ exV t j k)) X).det := by
  simp_rw [map_D, val_V]

/-! ### The subgroup `H` and the coset representatives -/

/-- `α = 210` as a unit. -/
def αu : (ZMod 701)ˣ := Units.mk0 α (by decide)

/-- The subgroup `H = ⟨210⟩ = {1, 89, 210, 464, 638}` of `𝔽₇₀₁ˣ`. -/
def H : Subgroup (ZMod 701)ˣ := Subgroup.zpowers αu

theorem αu_pow_five : αu ^ (5 : ℤ) = 1 :=
  Units.ext (by rw [zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_one]; decide)

theorem mem_H_iff (s : ZMod 701) :
    (∃ h : (ZMod 701)ˣ, h ∈ H ∧ (h : ZMod 701) = s) ↔ ∃ k < 5, α ^ k = s := by
  constructor
  · rintro ⟨h, hm, rfl⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hm
    refine ⟨(m % 5).toNat, by omega, ?_⟩
    rw [zpow_eq_zpow_emod m αu_pow_five, ← Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num)),
      zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  · rintro ⟨k, -, rfl⟩
    exact ⟨αu ^ k, pow_mem (Subgroup.mem_zpowers αu) k, by simp [αu]⟩

theorem neg_one_notMem_H : (-1 : (ZMod 701)ˣ) ∉ H := by
  intro h
  obtain ⟨k, hk, h1⟩ := (mem_H_iff (-1)).mp ⟨-1, h, rfl⟩
  have : ∀ k < 5, α ^ k ≠ -1 := by decide
  exact this k hk (by simpa using h1)

theorem reps_H : ∀ t ∈ reps, ∀ m < 5, ∀ k < 5, α ^ m = α ^ k * (t : ZMod 701) → t = 1 := by
  decide +kernel

theorem one_notMem_reps : 1 ∉ reps1 ++ reps2 := by decide +kernel

theorem α_eq_β : ∀ k < 5, α ^ k = β ^ ((5 - k) % 5) := by decide

/-- For each `n < 701`, a representative `t` and `k < 5` with `n = 210^k t`. -/
def orbitTab : List (ℕ × ℕ) :=
  [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (8, 3),
   (12, 0), (13, 0), (14, 0), (15, 0), (16, 0), (17, 0), (18, 0), (19, 0), (20, 0), (21, 0),
   (16, 3), (23, 0), (24, 0), (25, 0), (26, 0), (27, 0), (28, 0), (29, 0), (30, 0), (31, 0),
   (32, 0), (24, 3), (34, 0), (35, 0), (36, 0), (37, 0), (38, 0), (39, 0), (40, 0), (41, 0),
   (42, 0), (43, 0), (32, 3), (45, 0), (46, 0), (47, 0), (48, 0), (49, 0), (50, 0), (51, 0),
   (52, 0), (53, 0), (54, 0), (40, 3), (47, 1), (53, 4), (58, 0), (37, 1), (60, 0), (61, 0),
   (27, 1), (63, 0), (64, 0), (17, 1), (48, 3), (50, 4), (7, 1), (69, 0), (70, 0), (10, 2),
   (72, 0), (73, 0), (74, 0), (75, 0), (76, 0), (47, 4), (78, 0), (21, 2), (80, 0), (81, 0),
   (82, 0), (83, 0), (84, 0), (85, 0), (86, 0), (32, 2), (64, 3), (1, 3), (90, 0), (91, 0),
   (92, 0), (93, 0), (94, 0), (43, 2), (96, 0), (41, 4), (98, 0), (72, 3), (9, 3), (101, 0),
   (102, 0), (54, 2), (104, 0), (105, 0), (106, 0), (38, 4), (108, 0), (104, 1), (80, 3), (17, 3),
   (94, 1), (113, 0), (106, 4), (84, 1), (116, 0), (35, 4), (74, 1), (76, 2), (120, 0), (64, 1),
   (25, 3), (123, 0), (54, 1), (125, 0), (126, 0), (32, 4), (128, 0), (129, 0), (34, 1), (131, 0),
   (96, 3), (24, 1), (9, 2), (98, 2), (14, 1), (29, 4), (138, 0), (4, 1), (140, 0), (141, 0),
   (20, 2), (104, 3), (41, 3), (145, 0), (146, 0), (26, 4), (148, 0), (149, 0), (31, 2), (120, 2),
   (152, 0), (153, 0), (94, 4), (49, 3), (156, 0), (23, 4), (42, 2), (131, 2), (160, 0), (161, 0),
   (161, 1), (163, 0), (91, 4), (120, 3), (53, 2), (20, 4), (141, 1), (169, 0), (170, 0), (131, 1),
   (172, 0), (173, 0), (64, 2), (153, 2), (128, 3), (17, 4), (2, 3), (179, 0), (101, 1), (156, 4),
   (75, 2), (91, 1), (85, 4), (185, 0), (81, 1), (14, 4), (73, 3), (10, 3), (86, 2), (153, 4),
   (61, 1), (193, 0), (82, 4), (51, 1), (196, 0), (8, 2), (41, 1), (81, 3), (18, 3), (31, 1),
   (202, 0), (203, 0), (21, 1), (19, 2), (108, 2), (8, 4), (208, 0), (152, 3), (1, 1), (26, 3),
   (212, 0), (30, 2), (76, 4), (208, 2), (216, 0), (5, 4), (208, 1), (219, 0), (160, 3), (41, 2),
   (34, 3), (219, 2), (73, 4), (225, 0), (226, 0), (2, 4), (212, 4), (52, 2), (141, 2), (141, 4),
   (105, 3), (42, 3), (70, 4), (235, 0), (148, 1), (63, 2), (152, 2), (138, 1), (240, 0), (138, 4),
   (128, 1), (113, 3), (50, 3), (74, 2), (163, 2), (247, 0), (108, 1), (249, 0), (250, 0), (98, 1),
   (247, 3), (85, 2), (64, 4), (58, 3), (256, 0), (78, 1), (203, 4), (259, 0), (7, 2), (96, 2),
   (185, 2), (58, 1), (61, 4), (129, 3), (48, 1), (3, 3), (18, 2), (38, 1), (196, 2), (129, 4),
   (28, 1), (273, 0), (58, 4), (18, 1), (29, 2), (74, 3), (8, 1), (279, 0), (235, 1), (126, 4),
   (282, 0), (225, 1), (40, 2), (129, 2), (208, 3), (145, 3), (82, 3), (19, 3), (290, 0), (123, 4),
   (51, 2), (140, 2), (52, 4), (185, 1), (279, 3), (216, 3), (153, 3), (90, 3), (27, 3), (120, 4),
   (240, 2), (303, 0), (49, 4), (259, 4), (306, 0), (145, 1), (73, 2), (161, 3), (98, 3), (35, 3),
   (312, 0), (125, 1), (46, 4), (256, 4), (84, 2), (173, 2), (185, 4), (105, 1), (169, 3),
   (106, 3), (43, 3), (6, 2), (43, 4), (85, 1), (273, 2), (312, 1), (75, 1), (303, 3), (240, 3),
   (17, 2), (106, 2), (51, 3), (40, 4), (250, 4), (282, 1), (45, 1), (179, 4), (28, 2), (35, 1),
   (108, 4), (185, 3), (25, 1), (37, 4), (247, 4), (15, 1), (39, 2), (128, 2), (5, 1), (306, 2),
   (105, 4), (256, 3), (193, 3), (34, 4), (50, 2), (4, 3), (212, 1), (173, 4), (359, 0), (202, 1),
   (102, 4), (312, 4), (61, 2), (31, 4), (138, 3), (75, 3), (12, 3), (170, 4), (172, 1), (370, 0),
   (72, 2), (161, 2), (250, 2), (28, 4), (152, 1), (146, 3), (83, 3), (20, 3), (83, 2), (172, 2),
   (96, 4), (306, 4), (359, 1), (25, 4), (235, 4), (5, 2), (94, 2), (91, 3), (28, 3), (102, 1),
   (93, 4), (303, 4), (92, 1), (16, 2), (105, 2), (82, 1), (225, 3), (161, 4), (72, 1), (36, 3),
   (90, 4), (27, 2), (116, 2), (19, 4), (52, 1), (359, 3), (279, 1), (42, 1), (170, 3), (38, 2),
   (32, 1), (216, 2), (259, 1), (16, 4), (226, 4), (249, 1), (12, 1), (49, 2), (138, 2), (2, 1),
   (84, 4), (52, 3), (423, 0), (13, 4), (219, 1), (60, 2), (149, 2), (152, 4), (312, 3), (249, 3),
   (81, 4), (123, 3), (60, 3), (10, 4), (160, 2), (249, 2), (179, 1), (149, 4), (359, 4), (169, 1),
   (78, 4), (82, 2), (131, 3), (7, 4), (5, 3), (149, 1), (447, 0), (146, 4), (4, 2), (93, 2),
   (75, 4), (129, 1), (202, 3), (4, 4), (76, 3), (13, 3), (15, 2), (104, 2), (193, 2), (282, 2),
   (72, 4), (282, 4), (273, 3), (1, 4), (26, 2), (84, 3), (21, 3), (140, 4), (306, 1), (69, 1),
   (69, 4), (279, 4), (37, 2), (126, 2), (208, 4), (49, 1), (92, 3), (29, 3), (39, 1), (480, 0),
   (48, 2), (29, 1), (226, 2), (256, 1), (19, 1), (226, 3), (163, 3), (9, 1), (37, 3), (148, 2),
   (63, 4), (273, 4), (226, 1), (423, 3), (202, 4), (216, 1), (70, 2), (131, 4), (108, 3), (45, 3),
   (60, 4), (196, 1), (480, 4), (423, 1), (81, 2), (170, 2), (259, 2), (128, 4), (179, 3),
   (116, 3), (53, 3), (3, 2), (92, 2), (156, 1), (196, 4), (359, 2), (146, 1), (125, 4), (250, 3),
   (14, 2), (54, 4), (61, 3), (126, 1), (370, 2), (193, 4), (116, 1), (447, 3), (25, 2), (106, 1),
   (203, 2), (51, 4), (96, 1), (69, 3), (6, 3), (86, 1), (36, 2), (125, 2), (76, 1), (303, 2),
   (303, 1), (48, 4), (203, 3), (140, 3), (47, 2), (14, 3), (225, 2), (46, 1), (116, 4), (273, 1),
   (36, 1), (45, 4), (58, 2), (26, 1), (148, 3), (85, 3), (16, 1), (480, 1), (113, 4), (6, 1),
   (69, 2), (42, 4), (247, 2), (282, 3), (219, 3), (156, 3), (93, 3), (30, 3), (80, 2), (169, 2),
   (203, 1), (39, 4), (249, 4), (193, 1), (290, 3), (2, 2), (91, 2), (101, 3), (38, 3), (173, 1),
   (447, 2), (36, 4), (163, 1), (13, 2), (102, 2), (153, 1), (235, 3), (172, 3), (104, 4), (46, 3),
   (370, 1), (24, 2), (113, 2), (202, 2), (123, 1), (172, 4), (306, 3), (113, 1), (101, 4),
   (35, 2), (54, 3), (30, 4), (240, 4), (93, 1), (480, 2), (169, 4), (83, 1), (46, 2), (98, 4),
   (73, 1), (125, 3), (27, 4), (63, 1), (447, 4), (290, 1), (53, 1), (146, 2), (235, 2), (43, 1),
   (259, 3), (196, 3), (24, 4), (70, 3), (7, 3), (23, 1), (163, 4), (250, 1), (13, 1), (92, 4),
   (240, 1), (3, 1), (21, 4), (141, 3), (78, 3), (15, 3), (160, 4), (370, 4), (447, 1), (1, 2),
   (90, 2), (179, 2), (18, 4), (212, 3), (149, 3), (86, 3), (23, 3), (12, 2), (101, 2), (86, 4),
   (279, 2), (170, 1), (15, 4), (225, 4), (160, 1), (23, 2), (94, 3), (31, 3), (290, 2), (83, 4),
   (140, 1), (480, 3), (12, 4), (34, 2), (123, 2), (212, 2), (120, 1), (102, 3), (39, 3), (80, 4),
   (290, 4), (45, 2), (9, 4), (219, 4), (312, 2), (90, 1), (148, 4), (173, 3), (80, 1), (47, 3),
   (145, 2), (70, 1), (6, 4), (216, 4), (60, 1), (370, 3), (145, 4), (50, 1), (156, 2), (74, 4),
   (40, 1), (423, 2), (3, 4), (30, 1), (423, 4), (78, 2), (20, 1), (256, 2), (247, 1), (10, 1),
   (126, 3), (63, 3)]

/-- The entry of `orbitTab` for `n` is correct. -/
def orbitOK (n : ℕ) : Bool :=
  let p := orbitTab.getD n (0, 0)
  reps.contains p.1 && decide (p.2 < 5) && 210 ^ p.2 * p.1 % 701 == n

theorem orbit_ok : ∀ n < 701, n = 0 ∨ orbitOK n = true := by decide +kernel

theorem orbit (s : ZMod 701) (hs : s ≠ 0) : ∃ t ∈ reps, ∃ k < 5, s = α ^ k * (t : ZMod 701) := by
  rcases orbit_ok s.val (ZMod.val_lt s) with h | h
  · exact absurd ((ZMod.val_eq_zero s).mp h) hs
  simp only [orbitOK, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨hmem, hk⟩, heq⟩ := h
  refine ⟨_, hmem, _, hk, ?_⟩
  have := congrArg (fun n : ℕ ↦ (n : ZMod 701)) heq
  simp only [ZMod.natCast_mod, ZMod.natCast_val, ZMod.cast_id', id, Nat.cast_mul,
    Nat.cast_pow] at this
  rw [α]
  exact this.symm.trans (by norm_num)

/-! ### Lemma 4 -/

theorem lemma4_zero : (D 0).map ρ ≠ 0 ∧ rootMultiplicity r ((D 0).map ρ) = 0 := by
  have h0 : (0 : GK →+ ZMod 701) = ((0 : ℕ) : ZMod 701) • U0 := by simp
  rw [h0, mapD_U]
  exact mult_zero_of_check _ (exU_le 0) chk_0

theorem notMem_H_zero : ¬ ∃ h : (ZMod 701)ˣ, h ∈ H ∧ (h : ZMod 701) = 0 :=
  fun ⟨h, _, h0⟩ ↦ h.ne_zero h0

/-- **Lemma 4**, `U₀` axis. -/
theorem lemma4U (s : ZMod 701) :
    (D (s • U0)).map ρ ≠ 0 ∧
      ((∃ h : (ZMod 701)ˣ, h ∈ H ∧ (h : ZMod 701) = s) →
        rootMultiplicity r ((D (s • U0)).map ρ) = 1) ∧
      (¬ (∃ h : (ZMod 701)ˣ, h ∈ H ∧ (h : ZMod 701) = s) →
        rootMultiplicity r ((D (s • U0)).map ρ) = 0) := by
  by_cases hs : s = 0
  · subst hs
    rw [zero_smul]
    exact ⟨lemma4_zero.1, fun h ↦ absurd h notMem_H_zero, fun _ ↦ lemma4_zero.2⟩
  obtain ⟨t, ht, k, hk, rfl⟩ := orbit s hs
  rw [D_U_orbit, mem_H_iff]
  rcases List.mem_cons.mp ht with rfl | ht'
  · rw [mapD_U]
    have := mult_one_of_check (exU 1) (exU_le 1) (vecOf Y0U) y0U_ker y0U_j0 WU WU_eq chkU_1
    exact ⟨this.1, fun _ ↦ this.2, fun hn ↦ absurd ⟨k, hk, by simp⟩ hn⟩
  · rw [mapD_U]
    have := mult_zero_of_check (exU t) (exU_le t)
      ((List.mem_append.mp ht').elim (checksU1 t) (checksU2 t))
    refine ⟨this.1, fun ⟨m, hm, hmk⟩ ↦ ?_, fun _ ↦ this.2⟩
    exact absurd (reps_H t ht m hm k hk hmk ▸ ht') one_notMem_reps

/-- **Lemma 4**, `V₀` axis. -/
theorem lemma4V (s : ZMod 701) :
    (D (s • V0)).map ρ ≠ 0 ∧
      ((∃ h : (ZMod 701)ˣ, h ∈ H ∧ (h : ZMod 701) = s) →
        rootMultiplicity r ((D (s • V0)).map ρ) = 1) ∧
      (¬ (∃ h : (ZMod 701)ˣ, h ∈ H ∧ (h : ZMod 701) = s) →
        rootMultiplicity r ((D (s • V0)).map ρ) = 0) := by
  by_cases hs : s = 0
  · subst hs
    rw [zero_smul]
    exact ⟨lemma4_zero.1, fun h ↦ absurd h notMem_H_zero, fun _ ↦ lemma4_zero.2⟩
  obtain ⟨t, ht, k, hk, rfl⟩ := orbit s hs
  rw [α_eq_β k hk, D_V_orbit, ← α_eq_β k hk, mem_H_iff]
  rcases List.mem_cons.mp ht with rfl | ht'
  · rw [mapD_V]
    have := mult_one_of_check (exV 1) (exV_le 1) (vecOf Y0V) y0V_ker y0V_j0 WV WV_eq chkV_1
    exact ⟨this.1, fun _ ↦ this.2, fun hn ↦ absurd ⟨k, hk, by simp⟩ hn⟩
  · rw [mapD_V]
    have := mult_zero_of_check (exV t) (exV_le t)
      ((List.mem_append.mp ht').elim (checksV1 t) (checksV2 t))
    refine ⟨this.1, fun ⟨m, hm, hmk⟩ ↦ ?_, fun _ ↦ this.2⟩
    exact absurd (reps_H t ht m hm k hk hmk ▸ ht') one_notMem_reps

end LittleGrasshopper.Concordance
