# Attack: Conway's Superstable Configuration Conjecture (Problem 1)

- [Statement and compactness reduction](#statement-and-compactness-reduction)
- [Exact small-box theorems (N = 1, 3, 5)](#exact-small-box-theorems-n--1-3-5)
- [Causal firewall theorem and T(7) determination](#causal-firewall-theorem-and-t7-determination)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)

## Statement and compactness reduction

**Conjecture (Conway).** *There is no finite $`N \times N`$ patch $`P`$ in
Conway's Game of Life containing a live cell $`c`$ such that, for every
configuration $`x \in \{0,1\}^{\mathbb{Z}^2}`$ agreeing with $`P`$ on the
$`N \times N`$ square, $`c`$ remains alive at every generation $`t \ge 0`$.*

Center the patch on $`[-r, r]^2`$ ($`N = 2r + 1`$) with $`c = (0, 0)`$. Define
the worst-case survival horizon $`T(N)`$ to be the smallest $`T \ge 1`$ such
that every $`N \times N`$ patch $`P`$ with $`P(0,0) = 1`$ has some exterior
configuration $`E`$ killing $`(0,0)`$ at or before tick $`T`$ (or
$`T(N) = \infty`$ if a superstable $`N \times N`$ patch exists). By finite
propagation speed (light cone radius $`1`$ per tick), no exterior can affect
$`(0,0)`$ before tick $`r + 1`$, so $`T(N) \ge r + 1`$ whenever a patch
survives in isolation for $`r`$ ticks. By compactness of
$`\{0,1\}^{\mathbb{Z}^2}`$, Conway's conjecture is equivalent to
$`T(N) < \infty`$ for all $`N`$, and every kill witness $`E`$ may be taken to
have finite support inside $`[-T, T]^2 \setminus [-r, r]^2`$.

Note also a direct link to Problem 4 (random Life density): if a superstable
$`N \times N`$ patch $`P`$ existed, then every Bernoulli($`p`$) soup would
satisfy $`\rho_p(t) \ge \mu_p([P]) > 0`$ for all $`t \ge 0`$, immediately
ruling out $`\rho_p = 0`$.

## Exact small-box theorems ($`N = 1, 3, 5`$)

1. **$`N = 1`$ ($`r = 0`$): $`T(1) = 1`$.** Setting the $`3 \times 3`$ exterior
   ring to all $`0`$s (or all $`1`$s) kills $`(0,0)`$ at $`t = 1`$.
2. **$`N = 3`$ ($`r = 1`$): $`T(3) = 2`$ via a single universal exterior.**
   *Proof.* Set every cell of the $`5 \times 5`$ exterior ring
   $`[-2, 2]^2 \setminus [-1, 1]^2`$ to $`1`$. At $`t = 0`$, every corner
   neighbor $`(\pm 1, \pm 1)`$ of $`(0,0)`$ sees $`5`$ live ring cells and
   therefore dies of overcrowding at $`t = 1`$; every orthogonal neighbor
   $`(\pm 1, 0)`$ or $`(0, \pm 1)`$ sees $`3`$ live ring cells plus the live
   center $`(0,0)`$ (at least $`4`$ live neighbors) and therefore also dies at
   $`t = 1`$. Hence all eight neighbors of $`(0,0)`$ are dead at $`t = 1`$,
   forcing $`(0,0)`$ to die at $`t = 2`$. Exhaustively verified over all
   $`2^8 = 256`$ patches. $`\square`$
3. **$`N = 5`$ ($`r = 2`$): $`T(5) = 3`$ (CEGAR SAT proof).** The naive
   all-$`1`$s ring fails at $`N = 5`$ because a perimeter cell with $`0`$ live
   interior neighbors sees $`3 + 0 = 3`$ and is born. Using our shared-core
   CEGAR SAT solver in CaDiCaL 1.9.5 (`01_superstable_attack.py` /
   `01_superstable_n7.py`), which encodes the exterior-independent interior
   light cone of $`P`$ once across all exteriors, we proved unconditionally
   that **all $`2^{24} = 16{,}777{,}216`$ patches of size $`5 \times 5`$ with
   live center die on or before $`T = 3`$** using a universal arsenal of
   $`26`$–$`28`$ exteriors ($`4.75\text{ s}`$ shared-core; $`15`$ exteriors at
   $`T = 4`$).

## Causal firewall theorem and T(7) determination

Because $`T(1) = 1`$, $`T(3) = 2`$, and $`T(5) = 3`$, a tempting strategy for
Conway's conjecture is light-speed inward demolition ($`T(2r+1) = r + 1`$).
Running our symmetry-stratified shared-core CEGAR solver at $`N = 7`$
($`r = 3`$, unconstrained exteriors, `01_superstable_n7.py`) refutes
light-speed peeling and determines exact worst-case horizons across four full
symmetry classes (up to $`2^{24}`$ patches):

| Patch symmetry | Free bits ($`N = 7`$) | $`T = 4`$ result | $`T = 5`$ result | Exact $`T_{\mathrm{sym}}(7)`$ |
| :--- | :-: | :--- | :--- | :-: |
| `D8` (octagonal) | $`9`$ ($`512`$) | `KILLED` ($`3`$ ext., $`0.01\text{ s}`$) | — | **$4$** |
| `C4` (4-fold rot.) | $`12`$ ($`4{,}096`$) | `KILLED` ($`3`$ ext., $`0.01\text{ s}`$) | — | **$4$** |
| `D4_hv` (2-axis refl.) | $`15`$ ($`32{,}768`$) | `FORTRESS` ($`0.02\text{ s}`$) | `KILLED` ($`17`$ ext., $`0.80\text{ s}`$) | **$5$** |
| `C2` (180° rot.) | $`24`$ ($`16.7\text{M}`$) | `FORTRESS` ($`0.02\text{ s}`$) | `KILLED` ($`34`$ ext., $`26.16\text{ s}`$) | **$5$** |
| `D2_h` (horiz. refl.) | $`27`$ ($`134\text{M}`$) | `FORTRESS` ($`5.61\text{ s}`$) | budget ($`>27\text{ s}`$) | $`\ge 5`$ |
| `C1` (unconstrained) | $`48`$ | `FORTRESS` ($`2.07\text{ s}`$) | budget (round $`18`$, $`90\text{ s}`$) | $`\ge 5`$ |

Moreover, the `D4_hv` $`T = 4`$ fortress discovered in $`0.02\text{ s}`$ yields
a **purely human-verifiable analytic proof** of $`T(7) \ge 5`$ via a
*sacrificial overcrowding firewall*:

```text
OOOOOOO
OO.O.OO
...O...
OO.O.OO
...O...
OO.O.OO
OOOOOOO
```

**Theorem (Causal firewall, $`T(7) \ge 5`$):** *For the $`7 \times 7`$ `D4_hv`
patch $`P`$ above, the center cell $`(0,0)`$ stays alive through $`t = 4`$ for
every exterior configuration.*

*Proof.*
1. Every non-corner perimeter cell of $`P`$ already has at least $`4`$ live
   neighbors *inside* $`P`$, so at $`t = 1`$ the entire perimeter of
   $`[-3, 3]^2`$ except the four corners $`(\pm 3, \pm 3)`$ dies
   unconditionally for every exterior.
2. Direct computation of the pure-interior $`5 \times 5`$ box $`[-2, 2]^2`$
   at $`t = 1`$ leaves only the vertical blinker
   $`\{(0,-1), (0,0), (0,1)\}`$ surrounded by a dead moat on
   $`[-2, 2]^2 \setminus [-1, 1]^2`$.
3. Thus at $`t = 1`$, the *only* exterior-dependent sites in $`[-3, 3]^2`$ are
   the four isolated corners $`(\pm 3, \pm 3)`$. Every cell of $`[-2, 2]^2`$
   touches at most *one* corner cell, and all its other neighbors in
   $`[-3, 3]^2`$ at $`t = 1`$ are dead (for cells on the moat). Since a dead
   cell with $`\le 1`$ live neighbor cannot be born, **every cell of
   $`[-2, 2]^2`$ at $`t = 2`$ is $`100\%`$ independent of the exterior**
   (leaving the horizontal blinker $`\{(-1,0), (0,0), (1,0)\}`$ intact).
4. By finite propagation speed, $`[-1, 1]^2`$ at $`t = 3`$ and $`(0,0)`$ at
   $`t = 4`$ are therefore completely independent of the exterior, keeping
   $`(0,0)`$ alive at $`t = 4`$. $`\square`$

At $`T = 5`$, however, every `D4_hv` and `C2` $`7 \times 7`$ patch is killed
(including this fortress), strongly suggesting $`T(7) = 5`$ globally.

## Next milestones

1. Test whether stacking two sacrificial overcrowding walls inside a
   $`9 \times 9`$ or $`11 \times 11`$ `D4_hv` patch achieves a **2-tick**
   causal firewall ($`T(9) \ge 7`$ or $`T(11) \ge 8`$), quantifying the
   asymptotic firewall-delay rate $`T(2r+1) / r`$.
2. Close unconstrained $`N = 7, T = 5`$ by replacing explicit light-cone copies
   in the outer CEGAR solver with **UNSAT-core-minimized exterior clauses**
   (keeping only the boundary cells of $`P`$ that actually participate in each
   kill proof).

## Reproducing the checks

```sh
uv run --offline --with python-sat python scripts/cellular-automata/01_superstable_attack.py
uv run --offline --with python-sat python scripts/cellular-automata/01_superstable_n7.py
```
