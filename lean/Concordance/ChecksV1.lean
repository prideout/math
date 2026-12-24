/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.Kernel

/-!
# Lemma 4: kernel checks, V axis, part 1

For each coset representative `t` in `reps1`, the elimination certifies that the Fox matrix of the
character `t · V₀` is nonsingular at `t = r`.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

theorem chkV_2 : check (exV 2) [] X2 = true := by decide +kernel

theorem chkV_3 : check (exV 3) [] X2 = true := by decide +kernel

theorem chkV_4 : check (exV 4) [] X2 = true := by decide +kernel

theorem chkV_5 : check (exV 5) [] X2 = true := by decide +kernel

theorem chkV_6 : check (exV 6) [] X2 = true := by decide +kernel

theorem chkV_7 : check (exV 7) [] X2 = true := by decide +kernel

theorem chkV_8 : check (exV 8) [] X2 = true := by decide +kernel

theorem chkV_9 : check (exV 9) [] X2 = true := by decide +kernel

theorem chkV_10 : check (exV 10) [] X2 = true := by decide +kernel

theorem chkV_12 : check (exV 12) [] X2 = true := by decide +kernel

theorem chkV_13 : check (exV 13) [] X2 = true := by decide +kernel

theorem chkV_14 : check (exV 14) [] X2 = true := by decide +kernel

theorem chkV_15 : check (exV 15) [] X2 = true := by decide +kernel

theorem chkV_16 : check (exV 16) [] X2 = true := by decide +kernel

theorem chkV_17 : check (exV 17) [] X2 = true := by decide +kernel

theorem chkV_18 : check (exV 18) [] X2 = true := by decide +kernel

theorem chkV_19 : check (exV 19) [] X2 = true := by decide +kernel

theorem chkV_20 : check (exV 20) [] X2 = true := by decide +kernel

theorem chkV_21 : check (exV 21) [] X2 = true := by decide +kernel

theorem chkV_23 : check (exV 23) [] X2 = true := by decide +kernel

theorem chkV_24 : check (exV 24) [] X2 = true := by decide +kernel

theorem chkV_25 : check (exV 25) [] X2 = true := by decide +kernel

theorem chkV_26 : check (exV 26) [] X2 = true := by decide +kernel

theorem chkV_27 : check (exV 27) [] X2 = true := by decide +kernel

theorem chkV_28 : check (exV 28) [] X2 = true := by decide +kernel

theorem chkV_29 : check (exV 29) [] X2 = true := by decide +kernel

theorem chkV_30 : check (exV 30) [] X2 = true := by decide +kernel

theorem chkV_31 : check (exV 31) [] X2 = true := by decide +kernel

theorem chkV_32 : check (exV 32) [] X2 = true := by decide +kernel

theorem chkV_34 : check (exV 34) [] X2 = true := by decide +kernel

theorem chkV_35 : check (exV 35) [] X2 = true := by decide +kernel

theorem chkV_36 : check (exV 36) [] X2 = true := by decide +kernel

theorem chkV_37 : check (exV 37) [] X2 = true := by decide +kernel

theorem chkV_38 : check (exV 38) [] X2 = true := by decide +kernel

theorem chkV_39 : check (exV 39) [] X2 = true := by decide +kernel

theorem chkV_40 : check (exV 40) [] X2 = true := by decide +kernel

theorem chkV_41 : check (exV 41) [] X2 = true := by decide +kernel

theorem chkV_42 : check (exV 42) [] X2 = true := by decide +kernel

theorem chkV_43 : check (exV 43) [] X2 = true := by decide +kernel

theorem chkV_45 : check (exV 45) [] X2 = true := by decide +kernel

theorem chkV_46 : check (exV 46) [] X2 = true := by decide +kernel

theorem chkV_47 : check (exV 47) [] X2 = true := by decide +kernel

theorem chkV_48 : check (exV 48) [] X2 = true := by decide +kernel

theorem chkV_49 : check (exV 49) [] X2 = true := by decide +kernel

theorem chkV_50 : check (exV 50) [] X2 = true := by decide +kernel

theorem chkV_51 : check (exV 51) [] X2 = true := by decide +kernel

theorem chkV_52 : check (exV 52) [] X2 = true := by decide +kernel

theorem chkV_53 : check (exV 53) [] X2 = true := by decide +kernel

theorem chkV_54 : check (exV 54) [] X2 = true := by decide +kernel

theorem chkV_58 : check (exV 58) [] X2 = true := by decide +kernel

theorem chkV_60 : check (exV 60) [] X2 = true := by decide +kernel

theorem chkV_61 : check (exV 61) [] X2 = true := by decide +kernel

theorem chkV_63 : check (exV 63) [] X2 = true := by decide +kernel

theorem chkV_64 : check (exV 64) [] X2 = true := by decide +kernel

theorem chkV_69 : check (exV 69) [] X2 = true := by decide +kernel

theorem chkV_70 : check (exV 70) [] X2 = true := by decide +kernel

theorem chkV_72 : check (exV 72) [] X2 = true := by decide +kernel

theorem chkV_73 : check (exV 73) [] X2 = true := by decide +kernel

theorem chkV_74 : check (exV 74) [] X2 = true := by decide +kernel

theorem chkV_75 : check (exV 75) [] X2 = true := by decide +kernel

theorem chkV_76 : check (exV 76) [] X2 = true := by decide +kernel

theorem chkV_78 : check (exV 78) [] X2 = true := by decide +kernel

theorem chkV_80 : check (exV 80) [] X2 = true := by decide +kernel

theorem chkV_81 : check (exV 81) [] X2 = true := by decide +kernel

theorem chkV_82 : check (exV 82) [] X2 = true := by decide +kernel

theorem chkV_83 : check (exV 83) [] X2 = true := by decide +kernel

theorem chkV_84 : check (exV 84) [] X2 = true := by decide +kernel

theorem chkV_85 : check (exV 85) [] X2 = true := by decide +kernel

theorem chkV_86 : check (exV 86) [] X2 = true := by decide +kernel

theorem chkV_90 : check (exV 90) [] X2 = true := by decide +kernel

theorem checksV1 : ∀ t ∈ reps1, check (exV t) [] X2 = true :=
  List.forall_mem_cons.2 ⟨chkV_2,
    List.forall_mem_cons.2 ⟨chkV_3,
    List.forall_mem_cons.2 ⟨chkV_4,
    List.forall_mem_cons.2 ⟨chkV_5,
    List.forall_mem_cons.2 ⟨chkV_6,
    List.forall_mem_cons.2 ⟨chkV_7,
    List.forall_mem_cons.2 ⟨chkV_8,
    List.forall_mem_cons.2 ⟨chkV_9,
    List.forall_mem_cons.2 ⟨chkV_10,
    List.forall_mem_cons.2 ⟨chkV_12,
    List.forall_mem_cons.2 ⟨chkV_13,
    List.forall_mem_cons.2 ⟨chkV_14,
    List.forall_mem_cons.2 ⟨chkV_15,
    List.forall_mem_cons.2 ⟨chkV_16,
    List.forall_mem_cons.2 ⟨chkV_17,
    List.forall_mem_cons.2 ⟨chkV_18,
    List.forall_mem_cons.2 ⟨chkV_19,
    List.forall_mem_cons.2 ⟨chkV_20,
    List.forall_mem_cons.2 ⟨chkV_21,
    List.forall_mem_cons.2 ⟨chkV_23,
    List.forall_mem_cons.2 ⟨chkV_24,
    List.forall_mem_cons.2 ⟨chkV_25,
    List.forall_mem_cons.2 ⟨chkV_26,
    List.forall_mem_cons.2 ⟨chkV_27,
    List.forall_mem_cons.2 ⟨chkV_28,
    List.forall_mem_cons.2 ⟨chkV_29,
    List.forall_mem_cons.2 ⟨chkV_30,
    List.forall_mem_cons.2 ⟨chkV_31,
    List.forall_mem_cons.2 ⟨chkV_32,
    List.forall_mem_cons.2 ⟨chkV_34,
    List.forall_mem_cons.2 ⟨chkV_35,
    List.forall_mem_cons.2 ⟨chkV_36,
    List.forall_mem_cons.2 ⟨chkV_37,
    List.forall_mem_cons.2 ⟨chkV_38,
    List.forall_mem_cons.2 ⟨chkV_39,
    List.forall_mem_cons.2 ⟨chkV_40,
    List.forall_mem_cons.2 ⟨chkV_41,
    List.forall_mem_cons.2 ⟨chkV_42,
    List.forall_mem_cons.2 ⟨chkV_43,
    List.forall_mem_cons.2 ⟨chkV_45,
    List.forall_mem_cons.2 ⟨chkV_46,
    List.forall_mem_cons.2 ⟨chkV_47,
    List.forall_mem_cons.2 ⟨chkV_48,
    List.forall_mem_cons.2 ⟨chkV_49,
    List.forall_mem_cons.2 ⟨chkV_50,
    List.forall_mem_cons.2 ⟨chkV_51,
    List.forall_mem_cons.2 ⟨chkV_52,
    List.forall_mem_cons.2 ⟨chkV_53,
    List.forall_mem_cons.2 ⟨chkV_54,
    List.forall_mem_cons.2 ⟨chkV_58,
    List.forall_mem_cons.2 ⟨chkV_60,
    List.forall_mem_cons.2 ⟨chkV_61,
    List.forall_mem_cons.2 ⟨chkV_63,
    List.forall_mem_cons.2 ⟨chkV_64,
    List.forall_mem_cons.2 ⟨chkV_69,
    List.forall_mem_cons.2 ⟨chkV_70,
    List.forall_mem_cons.2 ⟨chkV_72,
    List.forall_mem_cons.2 ⟨chkV_73,
    List.forall_mem_cons.2 ⟨chkV_74,
    List.forall_mem_cons.2 ⟨chkV_75,
    List.forall_mem_cons.2 ⟨chkV_76,
    List.forall_mem_cons.2 ⟨chkV_78,
    List.forall_mem_cons.2 ⟨chkV_80,
    List.forall_mem_cons.2 ⟨chkV_81,
    List.forall_mem_cons.2 ⟨chkV_82,
    List.forall_mem_cons.2 ⟨chkV_83,
    List.forall_mem_cons.2 ⟨chkV_84,
    List.forall_mem_cons.2 ⟨chkV_85,
    List.forall_mem_cons.2 ⟨chkV_86,
    List.forall_mem_cons.2 ⟨chkV_90,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end LittleGrasshopper.Concordance
