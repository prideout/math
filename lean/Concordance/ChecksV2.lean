/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.Kernel

/-!
# Lemma 4: kernel checks, V axis, part 2

For each coset representative `t` in `reps2`, the elimination certifies that the Fox matrix of the
character `t · V₀` is nonsingular at `t = r`.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

theorem chkV_91 : check (exV 91) [] X2 = true := by decide +kernel

theorem chkV_92 : check (exV 92) [] X2 = true := by decide +kernel

theorem chkV_93 : check (exV 93) [] X2 = true := by decide +kernel

theorem chkV_94 : check (exV 94) [] X2 = true := by decide +kernel

theorem chkV_96 : check (exV 96) [] X2 = true := by decide +kernel

theorem chkV_98 : check (exV 98) [] X2 = true := by decide +kernel

theorem chkV_101 : check (exV 101) [] X2 = true := by decide +kernel

theorem chkV_102 : check (exV 102) [] X2 = true := by decide +kernel

theorem chkV_104 : check (exV 104) [] X2 = true := by decide +kernel

theorem chkV_105 : check (exV 105) [] X2 = true := by decide +kernel

theorem chkV_106 : check (exV 106) [] X2 = true := by decide +kernel

theorem chkV_108 : check (exV 108) [] X2 = true := by decide +kernel

theorem chkV_113 : check (exV 113) [] X2 = true := by decide +kernel

theorem chkV_116 : check (exV 116) [] X2 = true := by decide +kernel

theorem chkV_120 : check (exV 120) [] X2 = true := by decide +kernel

theorem chkV_123 : check (exV 123) [] X2 = true := by decide +kernel

theorem chkV_125 : check (exV 125) [] X2 = true := by decide +kernel

theorem chkV_126 : check (exV 126) [] X2 = true := by decide +kernel

theorem chkV_128 : check (exV 128) [] X2 = true := by decide +kernel

theorem chkV_129 : check (exV 129) [] X2 = true := by decide +kernel

theorem chkV_131 : check (exV 131) [] X2 = true := by decide +kernel

theorem chkV_138 : check (exV 138) [] X2 = true := by decide +kernel

theorem chkV_140 : check (exV 140) [] X2 = true := by decide +kernel

theorem chkV_141 : check (exV 141) [] X2 = true := by decide +kernel

theorem chkV_145 : check (exV 145) [] X2 = true := by decide +kernel

theorem chkV_146 : check (exV 146) [] X2 = true := by decide +kernel

theorem chkV_148 : check (exV 148) [] X2 = true := by decide +kernel

theorem chkV_149 : check (exV 149) [] X2 = true := by decide +kernel

theorem chkV_152 : check (exV 152) [] X2 = true := by decide +kernel

theorem chkV_153 : check (exV 153) [] X2 = true := by decide +kernel

theorem chkV_156 : check (exV 156) [] X2 = true := by decide +kernel

theorem chkV_160 : check (exV 160) [] X2 = true := by decide +kernel

theorem chkV_161 : check (exV 161) [] X2 = true := by decide +kernel

theorem chkV_163 : check (exV 163) [] X2 = true := by decide +kernel

theorem chkV_169 : check (exV 169) [] X2 = true := by decide +kernel

theorem chkV_170 : check (exV 170) [] X2 = true := by decide +kernel

theorem chkV_172 : check (exV 172) [] X2 = true := by decide +kernel

theorem chkV_173 : check (exV 173) [] X2 = true := by decide +kernel

theorem chkV_179 : check (exV 179) [] X2 = true := by decide +kernel

theorem chkV_185 : check (exV 185) [] X2 = true := by decide +kernel

theorem chkV_193 : check (exV 193) [] X2 = true := by decide +kernel

theorem chkV_196 : check (exV 196) [] X2 = true := by decide +kernel

theorem chkV_202 : check (exV 202) [] X2 = true := by decide +kernel

theorem chkV_203 : check (exV 203) [] X2 = true := by decide +kernel

theorem chkV_208 : check (exV 208) [] X2 = true := by decide +kernel

theorem chkV_212 : check (exV 212) [] X2 = true := by decide +kernel

theorem chkV_216 : check (exV 216) [] X2 = true := by decide +kernel

theorem chkV_219 : check (exV 219) [] X2 = true := by decide +kernel

theorem chkV_225 : check (exV 225) [] X2 = true := by decide +kernel

theorem chkV_226 : check (exV 226) [] X2 = true := by decide +kernel

theorem chkV_235 : check (exV 235) [] X2 = true := by decide +kernel

theorem chkV_240 : check (exV 240) [] X2 = true := by decide +kernel

theorem chkV_247 : check (exV 247) [] X2 = true := by decide +kernel

theorem chkV_249 : check (exV 249) [] X2 = true := by decide +kernel

theorem chkV_250 : check (exV 250) [] X2 = true := by decide +kernel

theorem chkV_256 : check (exV 256) [] X2 = true := by decide +kernel

theorem chkV_259 : check (exV 259) [] X2 = true := by decide +kernel

theorem chkV_273 : check (exV 273) [] X2 = true := by decide +kernel

theorem chkV_279 : check (exV 279) [] X2 = true := by decide +kernel

theorem chkV_282 : check (exV 282) [] X2 = true := by decide +kernel

theorem chkV_290 : check (exV 290) [] X2 = true := by decide +kernel

theorem chkV_303 : check (exV 303) [] X2 = true := by decide +kernel

theorem chkV_306 : check (exV 306) [] X2 = true := by decide +kernel

theorem chkV_312 : check (exV 312) [] X2 = true := by decide +kernel

theorem chkV_359 : check (exV 359) [] X2 = true := by decide +kernel

theorem chkV_370 : check (exV 370) [] X2 = true := by decide +kernel

theorem chkV_423 : check (exV 423) [] X2 = true := by decide +kernel

theorem chkV_447 : check (exV 447) [] X2 = true := by decide +kernel

theorem chkV_480 : check (exV 480) [] X2 = true := by decide +kernel

theorem checksV2 : ∀ t ∈ reps2, check (exV t) [] X2 = true :=
  List.forall_mem_cons.2 ⟨chkV_91,
    List.forall_mem_cons.2 ⟨chkV_92,
    List.forall_mem_cons.2 ⟨chkV_93,
    List.forall_mem_cons.2 ⟨chkV_94,
    List.forall_mem_cons.2 ⟨chkV_96,
    List.forall_mem_cons.2 ⟨chkV_98,
    List.forall_mem_cons.2 ⟨chkV_101,
    List.forall_mem_cons.2 ⟨chkV_102,
    List.forall_mem_cons.2 ⟨chkV_104,
    List.forall_mem_cons.2 ⟨chkV_105,
    List.forall_mem_cons.2 ⟨chkV_106,
    List.forall_mem_cons.2 ⟨chkV_108,
    List.forall_mem_cons.2 ⟨chkV_113,
    List.forall_mem_cons.2 ⟨chkV_116,
    List.forall_mem_cons.2 ⟨chkV_120,
    List.forall_mem_cons.2 ⟨chkV_123,
    List.forall_mem_cons.2 ⟨chkV_125,
    List.forall_mem_cons.2 ⟨chkV_126,
    List.forall_mem_cons.2 ⟨chkV_128,
    List.forall_mem_cons.2 ⟨chkV_129,
    List.forall_mem_cons.2 ⟨chkV_131,
    List.forall_mem_cons.2 ⟨chkV_138,
    List.forall_mem_cons.2 ⟨chkV_140,
    List.forall_mem_cons.2 ⟨chkV_141,
    List.forall_mem_cons.2 ⟨chkV_145,
    List.forall_mem_cons.2 ⟨chkV_146,
    List.forall_mem_cons.2 ⟨chkV_148,
    List.forall_mem_cons.2 ⟨chkV_149,
    List.forall_mem_cons.2 ⟨chkV_152,
    List.forall_mem_cons.2 ⟨chkV_153,
    List.forall_mem_cons.2 ⟨chkV_156,
    List.forall_mem_cons.2 ⟨chkV_160,
    List.forall_mem_cons.2 ⟨chkV_161,
    List.forall_mem_cons.2 ⟨chkV_163,
    List.forall_mem_cons.2 ⟨chkV_169,
    List.forall_mem_cons.2 ⟨chkV_170,
    List.forall_mem_cons.2 ⟨chkV_172,
    List.forall_mem_cons.2 ⟨chkV_173,
    List.forall_mem_cons.2 ⟨chkV_179,
    List.forall_mem_cons.2 ⟨chkV_185,
    List.forall_mem_cons.2 ⟨chkV_193,
    List.forall_mem_cons.2 ⟨chkV_196,
    List.forall_mem_cons.2 ⟨chkV_202,
    List.forall_mem_cons.2 ⟨chkV_203,
    List.forall_mem_cons.2 ⟨chkV_208,
    List.forall_mem_cons.2 ⟨chkV_212,
    List.forall_mem_cons.2 ⟨chkV_216,
    List.forall_mem_cons.2 ⟨chkV_219,
    List.forall_mem_cons.2 ⟨chkV_225,
    List.forall_mem_cons.2 ⟨chkV_226,
    List.forall_mem_cons.2 ⟨chkV_235,
    List.forall_mem_cons.2 ⟨chkV_240,
    List.forall_mem_cons.2 ⟨chkV_247,
    List.forall_mem_cons.2 ⟨chkV_249,
    List.forall_mem_cons.2 ⟨chkV_250,
    List.forall_mem_cons.2 ⟨chkV_256,
    List.forall_mem_cons.2 ⟨chkV_259,
    List.forall_mem_cons.2 ⟨chkV_273,
    List.forall_mem_cons.2 ⟨chkV_279,
    List.forall_mem_cons.2 ⟨chkV_282,
    List.forall_mem_cons.2 ⟨chkV_290,
    List.forall_mem_cons.2 ⟨chkV_303,
    List.forall_mem_cons.2 ⟨chkV_306,
    List.forall_mem_cons.2 ⟨chkV_312,
    List.forall_mem_cons.2 ⟨chkV_359,
    List.forall_mem_cons.2 ⟨chkV_370,
    List.forall_mem_cons.2 ⟨chkV_423,
    List.forall_mem_cons.2 ⟨chkV_447,
    List.forall_mem_cons.2 ⟨chkV_480,
    List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end LittleGrasshopper.Concordance
