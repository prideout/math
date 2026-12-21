/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
import TwoWeight.Basic
import TwoWeight.BoundedDegree
import TwoWeight.Linear
import TwoWeight.SmallIntersections

/-!
# Two-Weight Weak Weightings for Twin-Free Hypergraphs

Formalization of Note 0012. The statements are in `TwoWeight.Basic`.

* **Theorem 1** (`boundedDegreeRank`, `boundedDegreeLog`) is in `TwoWeight.BoundedDegree`. It
  uses two local lemmas for random labelings (`TwoWeight.BoundedDegreeProb`) and the ranks of
  difference matrices (`TwoWeight.BoundedDegreeRank`).
* **Theorem 2** (`smallIntersections`, `nearlyLinear`) is in `TwoWeight.SmallIntersections` and
  `TwoWeight.Linear`. Both parts use `TwoWeight.LargeSystem`, a conditional local lemma with
  reserved labels (`TwoWeight.LargeProb`), bounds for sums of fair labels
  (`TwoWeight.LargeBinom`), and the choice of reserved edges (`TwoWeight.LargeClosure`,
  `TwoWeight.LargeSample`, `TwoWeight.LargeHyper`, `TwoWeight.LargeChoose`).
-/

namespace LittleGrasshopper.TwoWeight

/-- **Theorem 1, part 1**: bounded degree via incidence-matrix rank and the symmetric local
lemma. -/
theorem boundedDegreeRank : BoundedDegreeRank := Bounded.boundedDegreeRank

/-- **Theorem 1, part 2**: bounded degree via shrunken test sets and a weighted local lemma. -/
theorem boundedDegreeLog : BoundedDegreeLog := Bounded.boundedDegreeLog

/-- **Theorem 2, part 1**: small intersections, for all `r ≥ 2 ^ 1024`. -/
theorem smallIntersections : SmallIntersections := Large.smallIntersections

/-- **Theorem 2, part 2**: nearly linear hypergraphs, for all `r ≥ 256`. -/
theorem nearlyLinear : NearlyLinear := Large.nearlyLinear

end LittleGrasshopper.TwoWeight
