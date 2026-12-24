/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.Kernel

/-!
# Lemma 4: kernel checks, U axis, part 1

For each coset representative `t` in `reps1`, the elimination certifies that the Fox matrix of the
character `t · U₀` is nonsingular at `t = r`.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

theorem chkU_2 : check (exU 2) [] X2 = true := by decide +kernel

theorem chkU_3 : check (exU 3) [] X2 = true := by decide +kernel

theorem chkU_4 : check (exU 4) [] X2 = true := by decide +kernel

theorem chkU_5 : check (exU 5) [] X2 = true := by decide +kernel

theorem chkU_6 : check (exU 6) [] X2 = true := by decide +kernel

theorem chkU_7 : check (exU 7) [] X2 = true := by decide +kernel

theorem chkU_8 : check (exU 8) [] X2 = true := by decide +kernel

theorem chkU_9 : check (exU 9) [] X2 = true := by decide +kernel

theorem chkU_10 : check (exU 10) [] X2 = true := by decide +kernel

theorem chkU_12 : check (exU 12) [] X2 = true := by decide +kernel

theorem chkU_13 : check (exU 13) [] X2 = true := by decide +kernel

theorem chkU_14 : check (exU 14) [] X2 = true := by decide +kernel

theorem chkU_15 : check (exU 15) [] X2 = true := by decide +kernel

theorem chkU_16 : check (exU 16) [] X2 = true := by decide +kernel

theorem chkU_17 : check (exU 17) [] X2 = true := by decide +kernel

theorem chkU_18 : check (exU 18) [] X2 = true := by decide +kernel

theorem chkU_19 : check (exU 19) [] X2 = true := by decide +kernel

theorem chkU_20 : check (exU 20) [] X2 = true := by decide +kernel

theorem chkU_21 : check (exU 21) [] X2 = true := by decide +kernel

theorem chkU_23 : check (exU 23) [] X2 = true := by decide +kernel

theorem chkU_24 : check (exU 24) [] X2 = true := by decide +kernel

theorem chkU_25 : check (exU 25) [] X2 = true := by decide +kernel

theorem chkU_26 : check (exU 26) [] X2 = true := by decide +kernel

theorem chkU_27 : check (exU 27) [] X2 = true := by decide +kernel

theorem chkU_28 : check (exU 28) [] X2 = true := by decide +kernel

theorem chkU_29 : check (exU 29) [] X2 = true := by decide +kernel

theorem chkU_30 : check (exU 30) [] X2 = true := by decide +kernel

theorem chkU_31 : check (exU 31) [] X2 = true := by decide +kernel

theorem chkU_32 : check (exU 32) [] X2 = true := by decide +kernel

theorem chkU_34 : check (exU 34) [] X2 = true := by decide +kernel

theorem chkU_35 : check (exU 35) [] X2 = true := by decide +kernel

theorem chkU_36 : check (exU 36) [] X2 = true := by decide +kernel

theorem chkU_37 : check (exU 37) [] X2 = true := by decide +kernel

theorem chkU_38 : check (exU 38) [] X2 = true := by decide +kernel

theorem chkU_39 : check (exU 39) [] X2 = true := by decide +kernel

theorem chkU_40 : check (exU 40) [] X2 = true := by decide +kernel

theorem chkU_41 : check (exU 41) [] X2 = true := by decide +kernel

theorem chkU_42 : check (exU 42) [] X2 = true := by decide +kernel

theorem chkU_43 : check (exU 43) [] X2 = true := by decide +kernel

theorem chkU_45 : check (exU 45) [] X2 = true := by decide +kernel

theorem chkU_46 : check (exU 46) [] X2 = true := by decide +kernel

theorem chkU_47 : check (exU 47) [] X2 = true := by decide +kernel

theorem chkU_48 : check (exU 48) [] X2 = true := by decide +kernel

theorem chkU_49 : check (exU 49) [] X2 = true := by decide +kernel

theorem chkU_50 : check (exU 50) [] X2 = true := by decide +kernel

theorem chkU_51 : check (exU 51) [] X2 = true := by decide +kernel

theorem chkU_52 : check (exU 52) [] X2 = true := by decide +kernel

theorem chkU_53 : check (exU 53) [] X2 = true := by decide +kernel

theorem chkU_54 : check (exU 54) [] X2 = true := by decide +kernel

theorem chkU_58 : check (exU 58) [] X2 = true := by decide +kernel

theorem chkU_60 : check (exU 60) [] X2 = true := by decide +kernel

theorem chkU_61 : check (exU 61) [] X2 = true := by decide +kernel

theorem chkU_63 : check (exU 63) [] X2 = true := by decide +kernel

theorem chkU_64 : check (exU 64) [] X2 = true := by decide +kernel

theorem chkU_69 : check (exU 69) [] X2 = true := by decide +kernel

theorem chkU_70 : check (exU 70) [] X2 = true := by decide +kernel

theorem chkU_72 : check (exU 72) [] X2 = true := by decide +kernel

theorem chkU_73 : check (exU 73) [] X2 = true := by decide +kernel

theorem chkU_74 : check (exU 74) [] X2 = true := by decide +kernel

theorem chkU_75 : check (exU 75) [] X2 = true := by decide +kernel

theorem chkU_76 : check (exU 76) [] X2 = true := by decide +kernel

theorem chkU_78 : check (exU 78) [] X2 = true := by decide +kernel

theorem chkU_80 : check (exU 80) [] X2 = true := by decide +kernel

theorem chkU_81 : check (exU 81) [] X2 = true := by decide +kernel

theorem chkU_82 : check (exU 82) [] X2 = true := by decide +kernel

theorem chkU_83 : check (exU 83) [] X2 = true := by decide +kernel

theorem chkU_84 : check (exU 84) [] X2 = true := by decide +kernel

theorem chkU_85 : check (exU 85) [] X2 = true := by decide +kernel

theorem chkU_86 : check (exU 86) [] X2 = true := by decide +kernel

theorem chkU_90 : check (exU 90) [] X2 = true := by decide +kernel

theorem checksU1 : ∀ t ∈ reps1, check (exU t) [] X2 = true :=
  List.forall_mem_cons.2 ⟨chkU_2,
    List.forall_mem_cons.2 ⟨chkU_3,
    List.forall_mem_cons.2 ⟨chkU_4,
    List.forall_mem_cons.2 ⟨chkU_5,
    List.forall_mem_cons.2 ⟨chkU_6,
    List.forall_mem_cons.2 ⟨chkU_7,
    List.forall_mem_cons.2 ⟨chkU_8,
    List.forall_mem_cons.2 ⟨chkU_9,
    List.forall_mem_cons.2 ⟨chkU_10,
    List.forall_mem_cons.2 ⟨chkU_12,
    List.forall_mem_cons.2 ⟨chkU_13,
    List.forall_mem_cons.2 ⟨chkU_14,
    List.forall_mem_cons.2 ⟨chkU_15,
    List.forall_mem_cons.2 ⟨chkU_16,
    List.forall_mem_cons.2 ⟨chkU_17,
    List.forall_mem_cons.2 ⟨chkU_18,
    List.forall_mem_cons.2 ⟨chkU_19,
    List.forall_mem_cons.2 ⟨chkU_20,
    List.forall_mem_cons.2 ⟨chkU_21,
    List.forall_mem_cons.2 ⟨chkU_23,
    List.forall_mem_cons.2 ⟨chkU_24,
    List.forall_mem_cons.2 ⟨chkU_25,
    List.forall_mem_cons.2 ⟨chkU_26,
    List.forall_mem_cons.2 ⟨chkU_27,
    List.forall_mem_cons.2 ⟨chkU_28,
    List.forall_mem_cons.2 ⟨chkU_29,
    List.forall_mem_cons.2 ⟨chkU_30,
    List.forall_mem_cons.2 ⟨chkU_31,
    List.forall_mem_cons.2 ⟨chkU_32,
    List.forall_mem_cons.2 ⟨chkU_34,
    List.forall_mem_cons.2 ⟨chkU_35,
    List.forall_mem_cons.2 ⟨chkU_36,
    List.forall_mem_cons.2 ⟨chkU_37,
    List.forall_mem_cons.2 ⟨chkU_38,
    List.forall_mem_cons.2 ⟨chkU_39,
    List.forall_mem_cons.2 ⟨chkU_40,
    List.forall_mem_cons.2 ⟨chkU_41,
    List.forall_mem_cons.2 ⟨chkU_42,
    List.forall_mem_cons.2 ⟨chkU_43,
    List.forall_mem_cons.2 ⟨chkU_45,
    List.forall_mem_cons.2 ⟨chkU_46,
    List.forall_mem_cons.2 ⟨chkU_47,
    List.forall_mem_cons.2 ⟨chkU_48,
    List.forall_mem_cons.2 ⟨chkU_49,
    List.forall_mem_cons.2 ⟨chkU_50,
    List.forall_mem_cons.2 ⟨chkU_51,
    List.forall_mem_cons.2 ⟨chkU_52,
    List.forall_mem_cons.2 ⟨chkU_53,
    List.forall_mem_cons.2 ⟨chkU_54,
    List.forall_mem_cons.2 ⟨chkU_58,
    List.forall_mem_cons.2 ⟨chkU_60,
    List.forall_mem_cons.2 ⟨chkU_61,
    List.forall_mem_cons.2 ⟨chkU_63,
    List.forall_mem_cons.2 ⟨chkU_64,
    List.forall_mem_cons.2 ⟨chkU_69,
    List.forall_mem_cons.2 ⟨chkU_70,
    List.forall_mem_cons.2 ⟨chkU_72,
    List.forall_mem_cons.2 ⟨chkU_73,
    List.forall_mem_cons.2 ⟨chkU_74,
    List.forall_mem_cons.2 ⟨chkU_75,
    List.forall_mem_cons.2 ⟨chkU_76,
    List.forall_mem_cons.2 ⟨chkU_78,
    List.forall_mem_cons.2 ⟨chkU_80,
    List.forall_mem_cons.2 ⟨chkU_81,
    List.forall_mem_cons.2 ⟨chkU_82,
    List.forall_mem_cons.2 ⟨chkU_83,
    List.forall_mem_cons.2 ⟨chkU_84,
    List.forall_mem_cons.2 ⟨chkU_85,
    List.forall_mem_cons.2 ⟨chkU_86,
    List.forall_mem_cons.2 ⟨chkU_90,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end LittleGrasshopper.Concordance
