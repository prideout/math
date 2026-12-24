/-
Copyright (c) 2026 Philip Rideout. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philip Rideout
-/
module

public import Concordance.Kernel

/-!
# Lemma 4: kernel checks for the trivial character and the subgroup `H`

The trivial character gives a nonsingular Fox matrix at `t = r`. For `s = 1` on either axis, `Y0U`
and `Y0V` span the kernel of the Fox matrix at `t = r` (normalised at entry `(2, 0)`), `WU` and
`WV` are the derivatives `∂F/∂t · y₀`, and the Fox matrix with column `(2, 0)` replaced by them is
nonsingular, so `t = r` is a simple root.
-/

@[expose] public section

namespace LittleGrasshopper.Concordance

open Elim

/-- A vector on `Fin 11 × Fin 5` from a table. -/
def vecOf (Y : List (List L)) (q : Fin 11 × Fin 5) : L := cf Y q.1 q.2

theorem chk_0 : check (exU 0) [] X2 = true := by decide +kernel

/-- The kernel vector for `s = 1` on the U axis. -/
def Y0U : List (List L) := [
  [⟨1409, 667⟩, ⟨1332, 1449⟩, ⟨1680, 2614⟩, ⟨2079, 7⟩, ⟨1602, 1766⟩],
  [⟨1886, 1468⟩, ⟨2758, 1072⟩, ⟨2333, 533⟩, ⟨1234, 2583⟩, ⟨980, 1244⟩],
  [⟨1, 0⟩, ⟨410, 1457⟩, ⟨1118, 1956⟩, ⟨2107, 1282⟩, ⟨870, 2287⟩],
  [⟨333, 1087⟩, ⟨122, 400⟩, ⟨1450, 2208⟩, ⟨2427, 2729⟩, ⟨985, 491⟩],
  [⟨805, 1357⟩, ⟨333, 1087⟩, ⟨122, 400⟩, ⟨1450, 2208⟩, ⟨2427, 2729⟩],
  [⟨2571, 1923⟩, ⟨771, 2401⟩, ⟨1535, 748⟩, ⟨1094, 11⟩, ⟨673, 570⟩],
  [⟨844, 2316⟩, ⟨1831, 707⟩, ⟨1329, 730⟩, ⟨392, 1555⟩, ⟨2042, 1751⟩],
  [⟨2153, 1428⟩, ⟨1027, 2248⟩, ⟨2402, 1443⟩, ⟨346, 2429⟩, ⟨2502, 587⟩],
  [⟨1027, 2248⟩, ⟨2402, 1443⟩, ⟨346, 2429⟩, ⟨2502, 587⟩, ⟨1996, 2753⟩],
  [⟨2149, 813⟩, ⟨929, 2277⟩, ⟨1751, 1955⟩, ⟨1780, 2669⟩, ⟨610, 1410⟩],
  [⟨1213, 1850⟩, ⟨1369, 2514⟩, ⟨445, 2168⟩, ⟨2572, 1262⟩, ⟨708, 346⟩]]

/-- Its derivative column for `s = 1` on the U axis. -/
def WU : List (List L) := [
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1355, 2802⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1166, 1248⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2190, 456⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1455, 2732⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2157, 2392⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2257, 2437⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨678, 168⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2153, 1428⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1054, 2681⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2183, 1921⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨646, 411⟩]]

theorem y0U_ker : ∀ (i : Fin 11) (k : Fin 5),
    relV (fun (j : Fin 12) (k : Fin 5) ↦ bpow z 10 (exU 1 j k)) r (extend (vecOf Y0U)) i k = 0 := by
  decide +kernel

theorem y0U_j0 : vecOf Y0U j0 = 1 := by decide +kernel

theorem WU_eq : ∀ (i : Fin 11) (k : Fin 5),
    cf WU i k = dRelV (fun (j : Fin 12) (k : Fin 5) ↦ bpow z 10 (exU 1 j k))
      (extend (vecOf Y0U)) i k := by
  decide +kernel

theorem chkU_1 : check (exU 1) WU X2' = true := by decide +kernel

/-- The kernel vector for `s = 1` on the V axis. -/
def Y0V : List (List L) := [
  [⟨246, 1744⟩, ⟨1214, 2016⟩, ⟨47, 2100⟩, ⟨1652, 1048⟩, ⟨375, 139⟩],
  [⟨1577, 2481⟩, ⟨24, 2704⟩, ⟨221, 871⟩, ⟨2779, 1602⟩, ⟨2314, 518⟩],
  [⟨1, 0⟩, ⟨1417, 600⟩, ⟨446, 2420⟩, ⟨990, 1734⟩, ⟨1430, 2751⟩],
  [⟨2033, 1281⟩, ⟨2447, 147⟩, ⟨2384, 401⟩, ⟨1273, 1009⟩, ⟨1555, 1536⟩],
  [⟨1911, 1910⟩, ⟨2033, 1281⟩, ⟨2447, 147⟩, ⟨2384, 401⟩, ⟨1273, 1009⟩],
  [⟨2662, 2451⟩, ⟨381, 2763⟩, ⟨2060, 1645⟩, ⟨2222, 2307⟩, ⟨2463, 754⟩],
  [⟨2464, 1924⟩, ⟨905, 2530⟩, ⟨960, 12⟩, ⟨1927, 732⟩, ⟨793, 2119⟩],
  [⟨685, 2081⟩, ⟨539, 765⟩, ⟨132, 975⟩, ⟨1919, 2464⟩, ⟨2233, 1726⟩],
  [⟨539, 765⟩, ⟨132, 975⟩, ⟨1919, 2464⟩, ⟨2233, 1726⟩, ⟨406, 100⟩],
  [⟨69, 2128⟩, ⟨186, 1002⟩, ⟨1817, 986⟩, ⟨2682, 1415⟩, ⟨640, 1350⟩],
  [⟨2588, 2335⟩, ⟨251, 45⟩, ⟨1081, 2131⟩, ⟨1745, 810⟩, ⟨298, 1365⟩]]

/-- Its derivative column for `s = 1` on the V axis. -/
def WV : List (List L) := [
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1661, 1476⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨212, 799⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1835, 2763⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1226, 2632⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1179, 2196⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1097, 2127⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1717, 257⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨685, 2081⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨2508, 1831⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1494, 2680⟩],
  [⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1624, 607⟩]]

theorem y0V_ker : ∀ (i : Fin 11) (k : Fin 5),
    relV (fun (j : Fin 12) (k : Fin 5) ↦ bpow z 10 (exV 1 j k)) r (extend (vecOf Y0V)) i k = 0 := by
  decide +kernel

theorem y0V_j0 : vecOf Y0V j0 = 1 := by decide +kernel

theorem WV_eq : ∀ (i : Fin 11) (k : Fin 5),
    cf WV i k = dRelV (fun (j : Fin 12) (k : Fin 5) ↦ bpow z 10 (exV 1 j k))
      (extend (vecOf Y0V)) i k := by
  decide +kernel

theorem chkV_1 : check (exV 1) WV X2' = true := by decide +kernel

end LittleGrasshopper.Concordance
