/-
Copyright (c) 2027 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import GracefulSliding.ClosedFamily

/-!
# A counterexample to graceful sliding on 53 vertices

Root the tree at 0. Each nonzero label carries the length to its parent, which can be either
neighbor at that distance. The only change of parent lengths needed is an interchange at two
consecutive labels. Split each of the two resulting families by the position of length 1.
-/

namespace LittleGrasshopper.Sliding
namespace Counterexample

open ClosedFamily

/-- The parent lengths on the labels 0 through 52. The first entry marks the root. -/
def tokens : List ℕ := [
    0,  51,   3,   4,  48,  44,  46,  45,  10,  13,
   12,  39,  31,  23,  38,  26,  22,  35,  29,  24,
   14,  20,  30,  11,  28,   1,   8,  27,   6,   7,
   16,  25,  15,  33,  34,  21,  32,  19,  37,  17,
   18,  40,  42,  36,  43,   9,  41,  47,   5,  49,
   50,   2,  52]

/-- Lower endpoints of pairs of length `d` incident with `v` in `[0,52]`. -/
def positions (v d : ℕ) : List ℕ :=
  (if d ≤ v then [v - d] else []) ++ (if v + d ≤ 52 then [v] else [])

/-- Store the tables one byte per entry for fast lookup during kernel reduction. -/
def pack (t : List ℕ) := t.foldr (fun i rest ↦ i + 256 * rest) 0

def table := pack tokens
def reverseTable := pack ((List.range 53).map fun d ↦ tokens.idxOf d)

/-- Interchange the entries at 25 and 26 when `swapped` is true. -/
def box (swapped : Bool) (unit : ℕ) : Box :=
  let a := fun v ↦ if swapped && v == 25 then 26 else if swapped && v == 26 then 25 else v
  let tok := fun v ↦ (table >>> (8 * a v)) % 256
  let inv := fun d ↦ a ((reverseTable >>> (8 * d)) % 256)
  { token := tok
    child := inv
    places := fun d ↦ if d = 1 then [unit] else positions (inv d) d }

def family := [box false 24, box false 25, box true 25, box true 26]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
-- Check all pairs of labels separately for each of the four boxes by kernel reduction.
theorem checked : closed 52 6 family = true := by
  unfold closed
  simp only [family, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Counterexample

open ClosedFamily Counterexample in
/-- **Kotzig's slide graph on 53 vertices is disconnected.** -/
theorem disconnected_52 : ¬ (slideGraph 52).Connected := by
  refine disconnected checked (A := box false 24) (by simp [family]) ?_ (by decide) ?_
  · decide +kernel
  · simp [family, box]

/-- **The Graceful Sliding Conjecture is false.** -/
theorem not_gracefulSlidingConjecture : ¬ GracefulSlidingConjecture :=
  fun h ↦ disconnected_52 (h 52 (by decide))

end LittleGrasshopper.Sliding
