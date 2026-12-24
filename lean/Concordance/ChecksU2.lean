/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.Kernel

/-!
# Lemma 4: kernel checks, U axis, part 2

For each coset representative `t` in `reps2`, the elimination certifies that the Fox matrix of the
character `t · U₀` is nonsingular at `t = r`.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

theorem chkU_91 : check (exU 91) [] X2 = true := by decide +kernel

theorem chkU_92 : check (exU 92) [] X2 = true := by decide +kernel

theorem chkU_93 : check (exU 93) [] X2 = true := by decide +kernel

theorem chkU_94 : check (exU 94) [] X2 = true := by decide +kernel

theorem chkU_96 : check (exU 96) [] X2 = true := by decide +kernel

theorem chkU_98 : check (exU 98) [] X2 = true := by decide +kernel

theorem chkU_101 : check (exU 101) [] X2 = true := by decide +kernel

theorem chkU_102 : check (exU 102) [] X2 = true := by decide +kernel

theorem chkU_104 : check (exU 104) [] X2 = true := by decide +kernel

theorem chkU_105 : check (exU 105) [] X2 = true := by decide +kernel

theorem chkU_106 : check (exU 106) [] X2 = true := by decide +kernel

theorem chkU_108 : check (exU 108) [] X2 = true := by decide +kernel

theorem chkU_113 : check (exU 113) [] X2 = true := by decide +kernel

theorem chkU_116 : check (exU 116) [] X2 = true := by decide +kernel

theorem chkU_120 : check (exU 120) [] X2 = true := by decide +kernel

theorem chkU_123 : check (exU 123) [] X2 = true := by decide +kernel

theorem chkU_125 : check (exU 125) [] X2 = true := by decide +kernel

theorem chkU_126 : check (exU 126) [] X2 = true := by decide +kernel

theorem chkU_128 : check (exU 128) [] X2 = true := by decide +kernel

theorem chkU_129 : check (exU 129) [] X2 = true := by decide +kernel

theorem chkU_131 : check (exU 131) [] X2 = true := by decide +kernel

theorem chkU_138 : check (exU 138) [] X2 = true := by decide +kernel

theorem chkU_140 : check (exU 140) [] X2 = true := by decide +kernel

theorem chkU_141 : check (exU 141) [] X2 = true := by decide +kernel

theorem chkU_145 : check (exU 145) [] X2 = true := by decide +kernel

theorem chkU_146 : check (exU 146) [] X2 = true := by decide +kernel

theorem chkU_148 : check (exU 148) [] X2 = true := by decide +kernel

theorem chkU_149 : check (exU 149) [] X2 = true := by decide +kernel

theorem chkU_152 : check (exU 152) [] X2 = true := by decide +kernel

theorem chkU_153 : check (exU 153) [] X2 = true := by decide +kernel

theorem chkU_156 : check (exU 156) [] X2 = true := by decide +kernel

theorem chkU_160 : check (exU 160) [] X2 = true := by decide +kernel

theorem chkU_161 : check (exU 161) [] X2 = true := by decide +kernel

theorem chkU_163 : check (exU 163) [] X2 = true := by decide +kernel

theorem chkU_169 : check (exU 169) [] X2 = true := by decide +kernel

theorem chkU_170 : check (exU 170) [] X2 = true := by decide +kernel

theorem chkU_172 : check (exU 172) [] X2 = true := by decide +kernel

theorem chkU_173 : check (exU 173) [] X2 = true := by decide +kernel

theorem chkU_179 : check (exU 179) [] X2 = true := by decide +kernel

theorem chkU_185 : check (exU 185) [] X2 = true := by decide +kernel

theorem chkU_193 : check (exU 193) [] X2 = true := by decide +kernel

theorem chkU_196 : check (exU 196) [] X2 = true := by decide +kernel

theorem chkU_202 : check (exU 202) [] X2 = true := by decide +kernel

theorem chkU_203 : check (exU 203) [] X2 = true := by decide +kernel

theorem chkU_208 : check (exU 208) [] X2 = true := by decide +kernel

theorem chkU_212 : check (exU 212) [] X2 = true := by decide +kernel

theorem chkU_216 : check (exU 216) [] X2 = true := by decide +kernel

theorem chkU_219 : check (exU 219) [] X2 = true := by decide +kernel

theorem chkU_225 : check (exU 225) [] X2 = true := by decide +kernel

theorem chkU_226 : check (exU 226) [] X2 = true := by decide +kernel

theorem chkU_235 : check (exU 235) [] X2 = true := by decide +kernel

theorem chkU_240 : check (exU 240) [] X2 = true := by decide +kernel

theorem chkU_247 : check (exU 247) [] X2 = true := by decide +kernel

theorem chkU_249 : check (exU 249) [] X2 = true := by decide +kernel

theorem chkU_250 : check (exU 250) [] X2 = true := by decide +kernel

theorem chkU_256 : check (exU 256) [] X2 = true := by decide +kernel

theorem chkU_259 : check (exU 259) [] X2 = true := by decide +kernel

theorem chkU_273 : check (exU 273) [] X2 = true := by decide +kernel

theorem chkU_279 : check (exU 279) [] X2 = true := by decide +kernel

theorem chkU_282 : check (exU 282) [] X2 = true := by decide +kernel

theorem chkU_290 : check (exU 290) [] X2 = true := by decide +kernel

theorem chkU_303 : check (exU 303) [] X2 = true := by decide +kernel

theorem chkU_306 : check (exU 306) [] X2 = true := by decide +kernel

theorem chkU_312 : check (exU 312) [] X2 = true := by decide +kernel

theorem chkU_359 : check (exU 359) [] X2 = true := by decide +kernel

theorem chkU_370 : check (exU 370) [] X2 = true := by decide +kernel

theorem chkU_423 : check (exU 423) [] X2 = true := by decide +kernel

theorem chkU_447 : check (exU 447) [] X2 = true := by decide +kernel

theorem chkU_480 : check (exU 480) [] X2 = true := by decide +kernel

theorem checksU2 : ∀ t ∈ reps2, check (exU t) [] X2 = true :=
  List.forall_mem_cons.2 ⟨chkU_91,
    List.forall_mem_cons.2 ⟨chkU_92,
    List.forall_mem_cons.2 ⟨chkU_93,
    List.forall_mem_cons.2 ⟨chkU_94,
    List.forall_mem_cons.2 ⟨chkU_96,
    List.forall_mem_cons.2 ⟨chkU_98,
    List.forall_mem_cons.2 ⟨chkU_101,
    List.forall_mem_cons.2 ⟨chkU_102,
    List.forall_mem_cons.2 ⟨chkU_104,
    List.forall_mem_cons.2 ⟨chkU_105,
    List.forall_mem_cons.2 ⟨chkU_106,
    List.forall_mem_cons.2 ⟨chkU_108,
    List.forall_mem_cons.2 ⟨chkU_113,
    List.forall_mem_cons.2 ⟨chkU_116,
    List.forall_mem_cons.2 ⟨chkU_120,
    List.forall_mem_cons.2 ⟨chkU_123,
    List.forall_mem_cons.2 ⟨chkU_125,
    List.forall_mem_cons.2 ⟨chkU_126,
    List.forall_mem_cons.2 ⟨chkU_128,
    List.forall_mem_cons.2 ⟨chkU_129,
    List.forall_mem_cons.2 ⟨chkU_131,
    List.forall_mem_cons.2 ⟨chkU_138,
    List.forall_mem_cons.2 ⟨chkU_140,
    List.forall_mem_cons.2 ⟨chkU_141,
    List.forall_mem_cons.2 ⟨chkU_145,
    List.forall_mem_cons.2 ⟨chkU_146,
    List.forall_mem_cons.2 ⟨chkU_148,
    List.forall_mem_cons.2 ⟨chkU_149,
    List.forall_mem_cons.2 ⟨chkU_152,
    List.forall_mem_cons.2 ⟨chkU_153,
    List.forall_mem_cons.2 ⟨chkU_156,
    List.forall_mem_cons.2 ⟨chkU_160,
    List.forall_mem_cons.2 ⟨chkU_161,
    List.forall_mem_cons.2 ⟨chkU_163,
    List.forall_mem_cons.2 ⟨chkU_169,
    List.forall_mem_cons.2 ⟨chkU_170,
    List.forall_mem_cons.2 ⟨chkU_172,
    List.forall_mem_cons.2 ⟨chkU_173,
    List.forall_mem_cons.2 ⟨chkU_179,
    List.forall_mem_cons.2 ⟨chkU_185,
    List.forall_mem_cons.2 ⟨chkU_193,
    List.forall_mem_cons.2 ⟨chkU_196,
    List.forall_mem_cons.2 ⟨chkU_202,
    List.forall_mem_cons.2 ⟨chkU_203,
    List.forall_mem_cons.2 ⟨chkU_208,
    List.forall_mem_cons.2 ⟨chkU_212,
    List.forall_mem_cons.2 ⟨chkU_216,
    List.forall_mem_cons.2 ⟨chkU_219,
    List.forall_mem_cons.2 ⟨chkU_225,
    List.forall_mem_cons.2 ⟨chkU_226,
    List.forall_mem_cons.2 ⟨chkU_235,
    List.forall_mem_cons.2 ⟨chkU_240,
    List.forall_mem_cons.2 ⟨chkU_247,
    List.forall_mem_cons.2 ⟨chkU_249,
    List.forall_mem_cons.2 ⟨chkU_250,
    List.forall_mem_cons.2 ⟨chkU_256,
    List.forall_mem_cons.2 ⟨chkU_259,
    List.forall_mem_cons.2 ⟨chkU_273,
    List.forall_mem_cons.2 ⟨chkU_279,
    List.forall_mem_cons.2 ⟨chkU_282,
    List.forall_mem_cons.2 ⟨chkU_290,
    List.forall_mem_cons.2 ⟨chkU_303,
    List.forall_mem_cons.2 ⟨chkU_306,
    List.forall_mem_cons.2 ⟨chkU_312,
    List.forall_mem_cons.2 ⟨chkU_359,
    List.forall_mem_cons.2 ⟨chkU_370,
    List.forall_mem_cons.2 ⟨chkU_423,
    List.forall_mem_cons.2 ⟨chkU_447,
    List.forall_mem_cons.2 ⟨chkU_480,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end LittleGrasshopper.Concordance
