# Attack Plan: True-Period Glider Gun Omniperiodicity

- [Where to start](#where-to-start)
- [The exact period-14 lower bound](#the-exact-period-14-lower-bound)
- [Structural taxonomy of true-period guns](#structural-taxonomy-of-true-period-guns)
- [CatForce conduit discovery](#catforce-conduit-discovery)
- [Multi-signal SE(2) loop closure](#multi-signal-se2-loop-closure)
- [Half-shuttle collision synthesis](#half-shuttle-collision-synthesis)
- [Sparker-perturbation and symmetric hassler searches](#sparker-perturbation-and-symmetric-hassler-searches)
- [Curated hassler conversion and spark synthesis](#curated-hassler-conversion-and-spark-synthesis)
- [Bounded-box CDCL SAT search](#bounded-box-cdcl-sat-search)
- [Opus 5.6 3-round campaign on the 6 open periods](#opus-56-3-round-campaign-on-the-6-open-periods)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)
- [References](#references)

## Where to start

Let $`F : \{0,1\}^{\mathbb{Z}^2} \to \{0,1\}^{\mathbb{Z}^2}`$ denote Conway's
Game of Life (B3/S23). A *true-period $`p`$ glider gun* is a finite
configuration $`G`$ whose core returns identically to itself every $`p`$
generations (and not for any proper divisor of $`p`$) while emitting at least
one escaping glider per period. This is strictly stronger than a *pseudo-period
$`p`$ gun*, whose internal mechanism cycles at a proper multiple $`kp`$ and
interleaves $`k`$ offset glider streams.

**Conjecture (True-period glider gun omniperiodicity).** *For every integer
$`p \ge 14`$, Conway's Game of Life admits a true-period $`p`$ glider gun.*

Status as of December 2026:

- **Lower bound ($`p \ge 14`$):** Sharp and unconditional. Every true-period
  glider gun must satisfy $`p \ge 14`$, regardless of how many gliders or lanes
  it emits (proved and exhaustively verified below).
- **Pseudo-period guns:** Solved for all $`p \ge 14`$.
- **Large true periods:** Systematic Herschel-conduit constructions cover every
  $`p \ge 61`$ (Buckingham, 1995 [[1]][ref]), and modern stable reflectors
  (such as the recovery-43 Snark) push loop constructions down into the $`40`$s.
- **Extreme low true periods:** Breakthroughs in 2024–2025 constructed the
  first true-period $`15`$ and $`16`$ guns (March 2024, via B-heptomino
  hasslers paired with native sparkers [[2]][ref]) and the first true-period
  $`14`$ gun (March 2025 [[3]][ref]), while ordinary oscillator omniperiodicity
  for all $`p \ge 1`$ was completed in 2023 [[4]][ref].
- **Remaining frontier (as of Jan 2027):** According to the LifeWiki Gun
  census (30 Sep 2026), **only six true periods remain open** in all of
  Conway's Game of Life: $`\{17, 19, 23, 26, 29, 31\}`$ (five primes plus
  $`26 = 2 \cdot 13`$; periods such as $`18, 21, 37, 41`$ already have
  published true-period guns).

This workbook records our first-principles computational attack on the problem
using a multi-threaded $`64 \times 64`$ bitboard Life engine
($`8.6 \times 10^6`$ single-core steps/sec, $`>8 \times 10^7`$ steps/sec on 11
cores) in `scripts/glider_gun/`.

## The exact period-14 lower bound

**Proposition.** *No true-period $`p`$ glider gun exists in Conway's Game of
Life for any $`1 \le p \le 13`$.*

*Proof.* Suppose $`G`$ is a finite true-period $`p`$ glider gun. Pick one
escaping glider $`g_0`$ emitted by $`G`$ on a diagonal lane. Because the core
of $`G`$ repeats identically after $`p`$ generations, $`G`$ emits a second
identical copy $`g_1`$ of $`g_0`$ on the exact same diagonal lane, trailing
$`g_0`$ by exactly $`p`$ generations. Once both gliders clear the core, their
joint evolution must match the independent evolution of two same-lane gliders
separated by $`p`$ ticks. Exhaustive simulation of two same-lane gliders for
every lag $`1 \le p \le 20`$ (`scripts/glider_gun/verify_p14_bound.py`) yields
the table below:

| Lag $`p`$ | Cells overlap at $`t=0`$ | Moore halos touch | Independent | Outcome after $`40`$ ticks |
| :-: | :-: | :-: | :-: | :--- |
| 1 | Yes | Yes | No | Still life (24 cells) |
| 2 | Yes | Yes | No | Period-2 ash (12 cells) |
| 3 | Yes | Yes | No | Period-2 ash (3 cells) |
| 4 | Yes | Yes | No | Still life (6 cells) |
| 5 | Yes | Yes | No | Annihilation (0 cells) |
| 6 | No | Yes | No | Active debris (28 cells) |
| 7 | Yes | Yes | No | Active debris (45 cells) |
| 8 | No | Yes | No | Annihilation (0 cells) |
| 9 | No | Yes | No | Active debris (19 cells) |
| 10 | No | Yes | No | Annihilation (0 cells) |
| 11 | No | Yes | No | Still life (13 cells) |
| 12 | No | Yes | No | Period-2 ash (3 cells) |
| 13 | No | Yes | No | Annihilation (0 cells) |
| 14 | No | Yes | **Yes** | 2 independent gliders |
| 15 | No | Yes | **Yes** | 2 independent gliders |
| 16–20 | No | No | **Yes** | 2 independent gliders |

Every lag $`1 \le p \le 13`$ causes mutual interference and destroys the
trailing glider stream. Hence $`p \ge 14`$. $`\square`$

Two geometric details stand out from the computation:

1. **Halo-touching independence at $`p = 14, 15`$.** At $`p = 14`$ and
   $`p = 15`$, the two gliders share dead cells in their Moore neighborhoods
   (Chebyshev distance $`2`$), yet every shared dead neighbor sees at most $`2`$
   live cells rather than $`3`$, so no spurious birth occurs. At $`p = 13`$, a
   shared dead neighbor hits $`3`$ and causes total annihilation. Strictly
   disjoint Moore halos begin at $`p = 16`$.
2. **Parallel-lane separation.** For two gliders on parallel lanes offset by
   $`(\Delta x, 0)`$ half-diagonals, the minimum independent lag drops strictly
   as $`\Delta x`$ grows:

```math
(\Delta x, p_{\min}) \in \{(1, 12),\; (2, 10),\; (3, 7),\; (4, 3),\; (5, 0)\}.
```

## Structural taxonomy of true-period guns

Every known true-period $`p`$ glider gun falls into one of three structural
architectures:

1. **Pure-catalyst signal loops (any $`p \ge r_{\max}`$, including primes).**
   An active signal (such as a Herschel, B-heptomino, Pi-heptomino, or glider)
   circulates around a closed sequence of still-life conduits of total transit
   time $`p`$, where every catalyst recovers in time $`r \le p`$ and at least
   one conduit emits a spare glider. Because all stationary parts have period
   $`1`$, this architecture works identically for prime and composite periods.
2. **Half-shuttle collisions (Gosper paradigm).** Two copies of a one-sided
   bouncing active region (period $`h`$) collide directly at their open ends,
   reflecting each other back toward their outer catalysts while emitting a
   glider from the central reaction (period $`2h`$, or $`h_1 + h_2`$ for
   asymmetric pairs).
3. **Oscillator/hassler perturbation (2024 p15/p16 paradigm).** Take a known
   period-$`p`$ hassler oscillator (which cycles an active region at period
   $`p`$) and perturb its active envelope with a still life or a period-$`d`$
   sparker ($`d \mid p`$) so that it leaks an escaping glider every $`p`$ ticks
   without breaking the period-$`p`$ cycle.

Note a crucial divisor constraint: for a **prime** period $`p`$ (such as $`17`$,
$`19`$, or $`23`$), every oscillating component of a true-period $`p`$ gun must
have period either $`1`$ or $`p`$. For **composite** low periods such as
$`p = 18 = 2 \cdot 3^2`$ or $`p = 21 = 3 \cdot 7`$, divisor sparkers
($`d \in \{2,3,6,9\}`$ or $`d \in \{3,7\}`$) are also legal building blocks.

## CatForce conduit discovery

We built an 11-thread $`64 \times 64`$ bitboard `CatForce`-style engine
(`scripts/glider_gun/glider_conduits.cpp` and `c2_c4_gun_assembler.cpp`) using
*local-recovery pruning*: a candidate catalyst placement at depth $`k`$ is
retained whenever it is perturbed within ticks $`[1, 32]`$ and recovers cleanly
for at least $`3`$ consecutive ticks within $`30`$ ticks of perturbation—even
if unrelated debris strikes it later (since a depth-$`(k+1)`$ catalyst may
suppress that later debris).

Scanning Depth 1, 2, and 3 over six active seeds (`B-heptomino`, `Herschel`,
`R-pentomino`, `Pi-heptomino`, `Century`, `QueenBee`) with six still-life
catalysts (`block`, `eater1`, `tub`, `boat`, `beehive`, `loaf`) and multi-phase
target recognition yielded **64 unique clean conduits**, including **1 clean
2-catalyst glider-emitting conduit** and several ultra-fast self-bouncing
conduits with recovery times well below $`30`$:

| Label | Transition | Transit $`t`$ | Recovery $`r`$ | Gliders | Catalysts |
| :--- | :--- | :-: | :-: | :-: | :--- |
| `C008` | Herschel $`\to`$ Pi-heptomino | 29 (32) | 29 | **1** | boat + eater1 |
| `C000` | B-heptomino $`\to`$ R-pentomino | 10 | 8 | 0 | boat + eater1 |
| `C016` | Pi-heptomino $`\to`$ B-heptomino | 9 | 11 | 0 | 2 eater1 + block |
| `C034` | Pi-heptomino $`\to`$ Century | 9 | 11 | 0 | 3 eater1 |
| `C052` | Century $`\to`$ Pi-heptomino | 12 | 9 | 0 | 1 eater1 |
| `C050` | Century $`\to`$ Herschel | 13 | 15 | 0 | tub + 2 blocks |
| `C055` | Century $`\to`$ Century | 15 | 12 | 0 | 2 tubs |
| `C060` | QueenBee $`\to`$ QueenBee | 15 | 8 | 0 | 1 eater1 |
| `C031` | Pi-heptomino $`\to`$ Pi-heptomino | 16 | 15 | 0 | block + 2 eater1 |
| `C003` | Herschel $`\to`$ Pi-heptomino | 19 | 18 | 0 | 2 eater1 |
| `C013` | R-pentomino $`\to`$ R-pentomino | 25 | 24 | 0 | boat + eater1 + block |

Exact verified RLEs of the four key clean conduits (extracted by
`scripts/glider_gun/extract_and_collide.cpp` and independently verified for
genuine catalyst perturbation and recovery by
`scripts/glider_gun/verify_conduits.py`):

- **`C008` (`Herschel -> Pi-heptomino + 1 Glider`, 19 cells, $`t = 32`$ to
  phase-3 Pi, effective $`t = 29`$, $`r = 29`$, hits at ticks $`26, 27`$,
  $`L_1`$ travel $`9.5`$):**

```text
x = 15, y = 13, rule = B3/S23
2o10bo$bo10b3o$bobo8bobo$2b2o10bo$$$$$$$8bo$7bobo$8b2o!
```

- **`C055` (`Century -> Century`, 14 cells, $`t = 16`$ to phase-1 Century,
  effective $`h = 15`$, $`r = 12`$, hits at ticks $`5, 9`$, $`L_1`$ travel
  $`1.9`$):**

```text
x = 10, y = 10, rule = B3/S23
4b2o$2b3o$3bo4bo$7bobo$8bo$$$bo$obo$bo!
```

- **`C031` (`Pi-heptomino -> Pi-heptomino`, 25 cells, $`t = 17`$ to phase-1
  Pi, effective $`h = 16`$, $`r = 15`$, hits at ticks $`8, 11, 13`$, $`L_1`$
  travel $`4.3`$):**

```text
x = 17, y = 15, rule = B3/S23
bo$b3o$4bo$3b2o$$$$$$2o3b3o$2o3bobo$5bobo5b2o$13bobo$15bo$15b2o!
```

- **`C013` (`R-pentomino -> R-pentomino`, 21 cells, $`t = 25`$ to phase-0 R,
  $`r = 24`$, hits at ticks $`18, 18, 20`$, $`L_1`$ travel $`2.0`$):**

```text
x = 14, y = 16, rule = B3/S23
8b2o$7bobo$2o6bo$bo$bobo$2b2o$$12b2o$11b2o$12bo$$$$$10b2o$10b2o!
```

**Ash-tolerant long-travel glider conduit scan.** Because all four clean
conduits above have short net travel ($`L_1 \le 9.5`$), we relaxed the
zero-ash constraint to allow at most one isolated still-life ash component and
ran a Depth-1/2 scan (`scripts/glider_gun/ash_glider_scan.cpp`) across five
seeds (`B-heptomino`, `Herschel`, `R-pentomino`, `Pi-heptomino`, `Century`) and
six catalysts with recovery $`r \le 40`$. That scan recovered `C008` and
discovered a compact **long-travel glider-emitting conduit** (`R2HG`):

- **`R2HG` (`R-pentomino -> Herschel + 1 Glider + 1 Block`, 16 cells,
  $`t = 48`$ to exact phase-0 Herschel, $`r = 24`$, tub and eater1 hit at ticks
  $`20, 21`$ and recover at ticks $`22, 24`$, $`L_1`$ travel $`20.4`$):**

```text
x = 10, y = 10, rule = B3/S23
3b2o$2b2o$3bo$$$6b2o$6bo$bo5b3o$obo6bo$bo!
```

With recovery time $`24`$ and over $`20`$ cells of signal displacement, `R2HG`
clears the spatial-overlap barrier that obstructed compact loops—provided the
single spare block at $`(-6, -1)`$ is suppressed or recycled. An exhaustive
third-catalyst check (`block`, `eater1`, `tub`, `boat`, `beehive` around the
spare block's formation region) found $`0`$ single-catalyst ash-free
completions at $`t = 48`$, so suppressing or transparently interacting with
that block requires either a two-catalyst cleanup or a downstream conduit whose
input eats the block.

## Multi-signal SE(2) loop closure

To turn a conduit graph into closed guns automatically, we implemented an exact
$`SE(2) \cap (\mathbb{Z}^2 \rtimes D_4)`$ loop assembler
(`scripts/glider_gun/c2_c4_gun_assembler.cpp`) exploiting a simple geometric
fact:

- Any conduit chain $`M : X \to X`$ whose $`D_4`$ linear part is a
  $`180^\circ`$ rotation satisfies $`M^2 = \mathrm{id}`$ in $`SE(2)`$ for
  *every* translation vector $`(\Delta x, \Delta y)`$.
- Any chain whose linear part is a $`90^\circ`$ rotation satisfies
  $`M^4 = \mathrm{id}`$ in $`SE(2)`$ for *every* translation vector.
- Consequently, if $`M`$ has transit time $`P`$ and every catalyst recovers in
  time $`r \le P`$, populating all $`m \in \{2, 4\}`$ symmetric copies
  simultaneously yields a **true-period $`P`$** loop (rather than $`mP`$).

**What worked and what obstructed low-period loop closure:**

1. Using `C060` (`QueenBee -> QueenBee`, $`t = 15`$, $`180^\circ`$ rotation),
   the assembler automatically closed the 2-leg loop into a verified
   pure-catalyst **eater1-stabilized period-30 Queen Bee shuttle** (`24 x 11`):

```text
x = 24, y = 11, rule = B3/S23
2o$bo$bobo9bo$2b2o9bobo$14bobo$14bo2bo$14bobo$13bobo4b2o$13bo6bobo$22bo$22b2o!
```

2. Although our conduit graph contains short algebraic cycles with
   $`P \in \{21, 41, 51, 58, 59\}`$—for instance,
   `C052` ($`12`$) + `C034` ($`9`$) = $`21`$, and the glider-emitting 3-leg
   chain `C008` ($`29`$, +1 glider) + `C034` ($`9`$) + `C050` ($`13`$) = $`51`$
   (with $`r_{\max} = 29 < 51`$ and $`180^\circ`$ net rotation)—**none of these
   compact cycles survived spatial assembly**. Diagnosis: all three conduits
   have tiny net displacements ($`|\Delta x| + |\Delta y| \le 13`$ cells), so
   their catalysts physically overlap or collide with the transient debris of
   neighboring legs. This cleanly explains why pure-catalyst loop guns need at
   least one *long-displacement* conduit ($`\ge 15`$ cells of travel, as in
   Buckingham's Herschel conduits) to separate legs in space.

## Half-shuttle collision synthesis

To bypass the spatial-overlap obstruction of compact loops, we built a
Gosper-style **half-shuttle collider**
(`scripts/glider_gun/half_shuttle_guns.cpp` and `extract_and_collide.cpp`) that
takes a one-sided bouncing conduit and exhaustively tests all relative
placements, $`D_4`$ orientations, and phase lags of two colliding copies,
verifying every hit over 5 full periods on an infinite sparse board
(`BigGrid`).

**Positive results (verified from scratch):**

- Colliding two copies of our CatForce-discovered `C060` half-shuttle
  (`QueenBee + eater1`, $`h = 15`$) produced **4 distinct verified true-period
  $`30`$ glider guns** emitting $`1`$ glider per $`30`$ ticks (`dpop = 5`),
  down to a compact **`38 x 9` eater-stabilized Gosper-type gun**:

```text
x = 38, y = 9, rule = B3/S23
2o22bo$bo22b2o$bobo9bo5b2o4b2o$2b2o9bobo3b2o4b3o$14bobo2b2o4b2o$14bo2bo6b2o8b2o$14bobo7bo9bobo$13bobo20bo$13bo22b2o!
```

- Single-sparker scans (`scripts/glider_gun/catforce_guns.cpp sparker`) also
  found a clean `B-heptomino + pentadecathlon` period-30 oscillator and
  symmetric `2 x B-heptomino` period-15 and period-30 oscillators.

**Negative exhaustive-collision results:**

- Exhaustive two-copy collisions of `C055` (`Century + 2 tubs`, $`h = 15`$),
  `C031` (`Pi + block + 2 eater1`, $`h = 16`$), `C008`
  (`Herschel -> Pi + Glider`), the asymmetric pair `C055 + C031`, and two
  complete `pentadecathlon` (p15) oscillators yielded $`0`$ true-period glider
  guns inside a $`64 \times 64`$ interaction box. Unlike the Queen Bee—which
  travels cleanly into open space between bounces and leaves a wide collision
  corridor—`C055` and `C031` remain tightly confined near their catalysts,
  leaving little room for two copies to bounce cleanly without destroying each
  other's catalysts.

## Sparker-perturbation and symmetric hassler searches

To test the 2024 oscillator-perturbation paradigm directly, we built two
11-thread $`64 \times 64`$ search engines targeting low-period hasslers and
single-perturber gun conversions:

1. **Symmetric sparker + catalyst hassler hunter & Stage-2 perturber**
   (`scripts/glider_gun/hassler_gun_hunter.cpp`, 38 s on 11 threads).
   - *Stage 1:* Combined six independently verified sparkers (`blinker p2`,
     `clock p2`, `toad p2`, `caterer p3`, `fumarole p5`, `pentadecathlon p15`)
     and four catalysts (`block`, `eater1`, `tub`, `boat`) across 23 symmetric
     active seeds, yielding 10 oscillators at periods $`14`$ (3), $`15`$ (3),
     $`30`$ (3), and $`40`$ (1), and $`0`$ direct guns.
   - *Stage 2:* Tested **180,185** legal 1-catalyst and divisor-sparker
     perturbations across 11 oscillators (including `Tumbler p14`,
     `Pentadecathlon p15`, `Queen Bee Shuttle p30`, `Eater1-QBS p30`, and 7
     Stage-1 oscillators) -> **$`0`$ true-period guns**.
2. **$`C_4`$ and $`D_2`$ 8-catalyst pure-catalyst hassler hunter**
   (`scripts/glider_gun/c4_d2_gun_hunter.cpp` and `c4_d2_deep.cpp`, 50 s on 11
   threads).
   - Screened **203,123** modified-envelope 8-catalyst configurations across 35
     symmetric seeds, then ran **149,602** Stage-2 perturbations across 5
     resulting oscillators -> **$`0`$ true-period guns**.

Two sharp engineering lessons came out of these ~330,000 perturbation trials:

- **Pitfall: idle-catalyst / pentadecathlon-ash false positives.** An apparent
  `24 x 32` period-15 hassler (`D2_8eater_B_p15`, 160 rotor cells, 56 stator
  cells) turned out on direct inspection to be four B-heptominoes that evolved
  into *two unperturbed horizontal pentadecathlons* oscillating idly between 8
  untouched eaters. Any hassler hunter must therefore filter for **steady-state
  catalyst perturbation**—requiring every catalyst to be perturbed during the
  stabilized periodic orbit—rather than only checking early `t = 0` recovery.
- **Why single-perturber additions miss.** Closed low-period oscillators rarely
  leak an escaping glider when one generic still life or small sparker is added
  outside their envelope. Successful true-period conversions in the low range
  instead rely on (i) a genuinely catalyst-active period-$`p`$ hassler paired
  with a high-clearance domino or dot sparker (such as `Snacker p9`,
  `44P7.2 p7`, `Karel's p15`, or `Charity's p16`), or (ii) *removing or
  replacing* one of the hassler's existing catalysts so the exposed active
  region emits a glider while a sparker restores the cycle.

## Curated hassler conversion and spark synthesis

To attack known catalyst-active hasslers directly at `128 x 128` scale, we
assembled a verified **355-oscillator local library**
(`scripts/glider_gun/fetch_catagolue.py` and `build_curated_library.py`) from
two primary open-access sources:

- **110 patterns from the Omniperiodicity paper** (`arXiv:2312.02799`
  [[4]][ref]), including verified RLEs for `117P18` (p18, 10 active catalysts),
  `Cribbage` (p19, 2 active eaters), `David Hilbert` (p23, 3 active catalysts),
  `54P17.1` (p17), `168P22.1` (p22), `p29 pre-pulsar shuttle` (p29, 8 active
  catalysts), `Merzenich's p31` (p31, 4 active blocks), `74P34` (p34, 8 active
  eaters), `Beluchenko's p37` (p37, 12 active catalysts), `Raucci's p38` (p38,
  4 active catalysts), plus extracted standalone `Unix` (p6) and `44P7.2` (p7).
- **297 decoded Wechsler apgcodes from Catagolue's public `textcensus` API**
  across periods $`2\text{–}9, 14\text{–}18, 21, 22`$, including an 8-catalyst
  soup-found p18 hassler, 8-catalyst and 4-catalyst soup-found p21 hasslers,
  and a 2-eater p22 hassler (`xp22_178cwggg2y2oo4kozy235433y28111w62sg`).

A pre-scan removing one active catalyst at a time revealed that **14 of the 25
target hasslers immediately leak escaping gliders when a single catalyst is
removed**—including `117P18` (8 distinct removals, glider by tick 25),
`cat_xp18` (tick 34), `David Hilbert` (prime p23, tick 28), `30P25` (tick 17),
`p29 pre-pulsar` (tick 58), `74P34` (tick 50), and `Beluchenko's p37` (tick
48).

We then ran **12.30 million** `128 x 128` bitboard simulations across three
specialized 11-thread C++ engines (all passing automated self-tests on our
true-p30 gun and `Eater1-QBS` before running):

1. **External addition & single-catalyst replacement**
   (`hassler_gun_converter.cpp --only-ab`):
   - Tested **2,825,394** placements across 25 target hasslers
     ($`16 \le p \le 38`$) using 14 still-life catalysts (53 $`D_4`$
     orientations) and 61 verified divisor sparkers (all $`D_4`$ orientations,
     all phases, full-cycle $`\text{Chebyshev} \le 2`$ `ever_cells` interaction
     mask, `pad = 2` core window) -> **$`0`$ guns**.
2. **Depth-2 still-life catalyst replacement**
   (`hassler_gun_converter.cpp --only-c`):
   - Tested **6,446,249** local-recovery-pruned pairs of still lifes replacing
     a single removed active catalyst -> **$`0`$ guns**.
3. **Hassler-on-hassler & open-hassler collision synthesizer**
   (`hassler_collider.cpp`):
   - Tested **802,378** same-period collisions (both Intact + Intact and
     Gosper-generalized Open + Open removing one active catalyst at intact
     phases).
   - **Self-test:** Colliding two open halves of `Eater1-QBS` (p30)
     automatically synthesized both the `38 x 9` and `38 x 11` true-period 30
     glider guns.
   - **Automated true-period $`22`$ glider gun synthesis:** Colliding two
     intact copies of the soup-found p22 hassler
     `xp22_178cwggg2y2oo4kozy235433y28111w62sg` at phase offset $`\pm 1`$
     automatically synthesized a **76-cell, `45 x 21` true-period 22 glider
     gun** (rediscovering the classic twin-p22 spark-synthesis gun mechanism
     first found in 2000):

```text
x = 45, y = 21, rule = B3/S23
18b2o$19bo$19bobo13b3o$20b2o3bo8bo3bo$24bob2o6bo4bo$23bo4bo6b2obo$24bo3bo8bo3b2o$25b3o13bobo$43bo$43b2o$$2o$bo7bo$bobo14b2o$2b2o12b2o2bo$6b3o7b2ob2o$6b2ob2o7b3o$6bo2b2o12b2o$7b2o14bobo$17bo7bo$25b2o!
```

   - Independent verification (`scripts/glider_gun/verify_conduits.py`)
     confirms exact glider-stripped core period $`22`$ with zero warmup
     (`Core[0] == Core[1] == ... == Core[12]`, no subperiod $`1 \le t \le 21`$)
     and $`1`$ escaping glider per $`22`$ ticks over 12 full periods (264
     ticks). Comparing the joint evolution against the two oscillators evolved
     separately isolates the exact mechanism: their protruding sparks meet at
     tick $`14`$ (2-cell difference), forming an escaping glider by tick $`15`$
     without disturbing either oscillator's core.
4. **CRT cross-period spark-collision scan (`lcm_spark_guns.cpp`)**:
   - Exploiting the Chinese Remainder Theorem—two oscillators of periods
     $`p_A, p_B`$ with $`P = \mathrm{lcm}(p_A, p_B)`$ have only
     $`g = \gcd(p_A, p_B)`$ distinct relative phase lags—we scanned
     **2,227,919** spark collisions across 169 verified oscillators for
     $`(p_A, p_B) \in \{(2,7), (3,5), (2,9), (6,9), (4,5), (3,7), (2,11), (3,8), (14,14), (15,15), (16,16), (18,9), (18,6), (21,7), (21,3)\}`$
     -> **$`0`$ guns**.

**Key diagnostic from the 12.3M-test campaign:** Two distinct geometric
bottlenecks separate `p = 22` from harder targets like `p = 18` and `p = 21`:
(i) standard small `p = 7` and `p = 9` oscillators (`burloaferimeter`,
`worker bee`, `44P7.2`, and soup-found `xp7`/`xp9`s) have recessed rotors
(`protrusion = 0`), leaving almost no clearance for spark-to-spark contact
without stator collision; and (ii) on larger hasslers (`117P18`, `Cribbage`,
`David Hilbert`), removing a catalyst leaks a glider only by destroying the
return path, which 1–2 still lifes cannot both reflect and leave open.

## Bounded-box CDCL SAT search

To break past the `protrusion = 0` bottleneck of soup-found `p = 7` and `p = 9`
oscillators and explore arbitrary custom catalysts without hand-coded search
templates, we built an offline `Logic Life Search`-style B3/S23 CDCL SAT
encoder (`scripts/glider_gun/life_sat.py`) backed by CaDiCaL 1.9.5
(`python-sat`).

**Encoding and verification.** Every vertical 3-cell triplet is encoded as a
3-bit monotone unary count shared across three horizontally adjacent cells,
merged into a 5-bit side-column count, and mapped by 17 prime clauses to the
exact B3/S23 next state (amortizing to $`8`$ auxiliary variables and $`\sim 58`$
short clauses per cell-tick). Exhaustive verification across all
$`2^9 = 512`$ $`3 \times 3`$ neighborhoods confirmed exact equivalence.
Benchmarks rediscovered `Octagon 2` (p5, $`D_4`$) in $`0.145\text{ s}`$, a
protruding `7 x 7` period-3 dot sparker (14 cells,
`3bo$3bo$bob2o$2o3bo$4bobo$3bo2bo$4b2o!`) in $`0.141\text{ s}`$, and `Tumbler`
(p14, $`D_2`$).

**Stator-Ring SAT protruding sparker synthesis (`sat_stator_sparker.py`,
`sat_stator_sparker_r2.py`).** Unconstrained boxes (`11 x 10` to `16 x 13`)
timed out at $`20\text{–}25\text{ s}`$ across `p = 6, 7, 9, 17–23`. Adding a
**Stator-Ring (Rotor-Box)** constraint—forcing the outer margin of the box to
be period-1 stator ($`c[t, x, y] = c[0, x, y]`$) while leaving an inner rotor
box directly beneath a forced protruding spark on row $`y = 0`$ or
$`y = 1`$—cut time-varying SAT variables by $`4\text{–}6\times`$ and produced
both new verified protruding sparkers and complete mathematical `UNSAT`
nonexistence proofs:

- **Verified SAT-synthesized protruding sparkers** (both checked by
  `scripts/glider_gun/verify_conduits.py`):
  1. `p = 5` domino sparker (`10 x 8`, 20 cells, `prot = 4`, Fumarole on two
     tubs), synthesized from scratch in $`0.1\text{ s}`$:

```text
x = 10, y = 8, rule = B3/S23
4b2o$2bo4bo$2bo4bo$2bo4bo$3bo2bo$bobo2bobo$obo4bobo$bo6bo!
```

  2. `p = 6` protruding dot sparker (`15 x 11`, 62 cells, 42 stator, 33 rotor,
     `prot = 2`, $`D_2`$ mirror-symmetric, distinct from our entire
     355-oscillator catalog), synthesized from scratch in $`16.4\text{ s}`$,
     firing an isolated dot spark at $`(7, 0)`$ on tick $`0`$ with empty
     $`y \le 1`$ clearance on ticks $`2, 3`$:

```text
x = 15, y = 11, rule = B3/S23
7bo$5bo3bo$2bo2bo3bo2bo$bob4ob4obo$bo5bo5bo$2obobobobobob2o$2bob7obo$2bo9bo$b2ob7ob2o$o2b2o2bo2b2o2bo$2o11b2o!
```

- **Exhaustive `UNSAT` nonexistence bounds** for $`D_2`$-symmetric Stator-Ring
  protruding sparkers (clean `y = 0` spark row, `y = 1` inside rotor):
  - **p = 6 domino:** no solution with rotor up to `10 x 7` (`16 x 11`,
    $`18.2\text{ s}`$).
  - **p = 7 dot & domino:** no dot sparker with rotor up to `9 x 7`
    (`15 x 11`, $`56.8\text{ s}`$) or `7 x 8` (`13 x 12`, $`2.7\text{ s}`$); no
    domino sparker with rotor up to `10 x 7` (`16 x 11`, $`57.0\text{ s}`$) or
    `8 x 8` (`14 x 12`, $`2.9\text{ s}`$).
  - **p = 8 dot & domino:** no solution with rotor up to `7 x 6` / `8 x 6`
    (`13 x 10`, `14 x 10`, $`6.5\text{–}7.0\text{ s}`$).
  - **p = 9 dot & domino:** no solution with rotor up to `7 x 7` (`13 x 11`,
    $`23.7\text{ s}`$), `8 x 7` (`14 x 11`, $`24.7\text{ s}`$), `7 x 9`
    (`13 x 13`, $`20.4\text{ s}`$), or tall `5 x 12` / `6 x 12` (`11 x 16`,
    `12 x 16`, $`0.8\text{–}0.9\text{ s}`$).

**Bounded-box gun SAT and outward Hassler-Patch SAT (`sat_gun_synth.py`,
`sat_hassler_patch.py`).** We encoded a periodic glider-stream exit collar
clamping the escaping diagonal at every tick $`t \in [0, p-1]`$, and verified
positive controls on both a `10 x 10` periodic p14 glider stream
($`0.099\text{ s}`$) and a `10 x 10` spark-synthesis window of our `45 x 21`
true-p22 gun ($`0.432\text{ s}`$). Launching the periodic stream upstream of
the collar avoided a subtle $`t = p-1 \to 0`$ teleportation discontinuity that
initially produced spurious $`0.1\text{ s}`$ `UNSAT` results. Direct `13 x 13`
bounded-box gun instances ($`p \in \{14, 15, 16, 17, 18, 19, 21, 23\}`$) and
unconstrained `14 x 14` outward Hassler-Patch instances ($`16 \le p \le 25`$)
all hit their $`15\text{–}25\text{ s}`$ wall-clock limits—confirming that
`14 x 14 x p` free time-varying cell-ticks remain too large for short
unconstrained CDCL runs without restricting the patch to still-life/low-period
catalysts or using long multi-core cube-and-conquer searches.

**Catalyst-Restricted Local-Window SAT (`sat_catalyst_patch.py`).**
Implementing Milestone 1 below, we restricted all outward patch cells outside a
narrow diagonal reaction channel (`channel_half_width = 1`) and the immediate
Chebyshev-2 halo of the hassler rotor to period-1 still-life cells
($`x_{t,i,j} = x_{0,i,j}`$ for all $`t`$), cutting variable counts down to
$`774\text{–}1908`$ dynamic plus $`29\text{–}92`$ static variables. This yielded
a $`>200\times`$ speedup over the unconstrained `14 x 14` runs: all $`10`$
clash-free instances across `117P18`, `cat_xp18`, `Cribbage` ($`p = 19`$), and
two `cat_xp21` hasslers solved to exact `UNSAT` in $`0.11\text{–}0.13\text{ s}`$
each (zero timeouts). **Important correction (Round 2):** testing $`30`$
control windows cropped from real guns revealed that `channel_half_width = 1`
is over-constrained (all $`30`$ real-gun controls also returned `UNSAT`), so
these narrow-channel bounds are discarded in favor of the `channel_half_width = 2`
campaign below.

## Opus 5.6 3-round campaign on the 6 open periods

Across three orchestrated Claude Opus 5.6 rounds (`248` turns total, session
`a71a3faf-cf37-4c72-bca6-b348c725bef6`), backed by an independent unbounded-board
gatekeeper (`scripts/glider_gun/verify_true_gun.py`, default
`warmup_periods = 10`) and a `~1,200`-oscillator pool extracted from Golly's
pattern collection (`rles/golly_pool.txt`), we mounted an exhaustive multi-billion
evaluation campaign exclusively targeting the **six open periods
$`\{17, 19, 23, 26, 29, 31\}`$**.

**1. Conduits and `R2HG` cleanup (`conduit_dfs.cpp`, `loop_assembler.cpp`).**
- **`R2HG` 2-catalyst cleanup (negative):** `71.6M` two-catalyst placements
  using `627` oriented still lifes (all up to `11` cells plus larger standard
  catalysts) found `0` cleanups—every placement that removes the spare block
  also destroys the Herschel.
- **Depth-3 conduit expansion:** Discovered `16,158` ash-free conduits, `487`
  of them glider-emitting—including new families `H -> B + G` ($`t = 37`$,
  $`r = 34`$), `H -> I + G` ($`t = 37`$, $`r = 32`$), and `R -> B + G`—but in
  `56.6M` chain extensions only the known $`p = 30`$ Queen Bee loop closed.

**2. Hidden-gun false-positive audit (`hidden_guns.cpp`, `track_a_guns.json`).**
- Round 1 initially yielded `21` verified true-period guns at already-known
  periods (`p = 21, 24, 32, 40`). Stripping them in Round 3 revealed a subtle
  false-discovery trap: all `21` came from six Golly oscillators (`#550` at
  p21, `#727/#1249` at p24, `#596/#816` at p32, `#1433` at p40) that are
  already guns with an internal still life eating the glider, and the partner
  merely knocked out the eater.
- Auditing all six open periods for hidden guns (`50,065` removals of up to
  `3` parts across the Golly pool + exposed variants, plus `152,331` removals
  of up to `2` parts across Round 2 catalyst variants) confirmed **`0` hidden
  guns**. All removed-catalyst collision engines were re-validated on `10`
  verified true two-body $`p = 30`$ guns (`7` requiring an added still life).

**3. Geometric exposure diagnosis (`exposure.py`, `rles/exposed_variants.txt`).**
Measuring how far each oscillator's moving rotor reaches past its still cells
in all $`8`$ directions across the Golly pool pinpoints why $`p = 17, 19, 23`$
resist spark collisions:

| Period | Golly oscillators | Furthest rotor reach | New exposed catalyst variants |
| :-: | :-: | :-: | :-: |
| $`17, 19, 23`$ | $`5,\; 2,\; 8`$ | **`0` for all `15`** | `0` |
| $`26`$ | $`9`$ | $`2`$ | `17` |
| $`29`$ | $`11`$ | $`1`$ | `23` |
| $`31`$ | $`7`$ | $`5`$ | `15` |

**4. Exhaustive collision, SAT, and hassler-hunt bounds (`0` guns at `{17, 19, 23, 26, 29, 31}`).**
- **Intact + exposed-variant pairs (`pair_catalyst_guns.cpp`):** Complete for
  intact pairs + `1` still life (up to `2` at p23) across `23, 26, 29, 31`;
  complete for **two still lifes** on all surviving exposed-variant pairs at
  **`p = 31`** (`85,962` distinct pairs, `138.8M` placements) and **`p = 26`**
  (`89,088` distinct pairs including `p2`/`p13` partners, `410.5M` placements).
- **Removed-catalyst pairs (`open_pair_guns.cpp`):** Complete with `0` extra
  still lifes at `17, 19, 23, 26, 31` (`40%` at `29`); single open hasslers
  with up to `3` still lifes complete at `17, 19, 23`. With the corrected
  contact filter and **`1` added still life**, partial scrambled-order sweeps
  covered **`31.6%` of `p = 26`** (`550,832` pairs, `1.02B` placements,
  resumable at index `83,529,728`) and **`12.8%` of `p = 31`** (`353,027`
  pairs, `1.18B` placements, resumable at index `15,416,320`).
- **Outward `half_width = 2` SAT (`sat_outward.py`, free glider phase, `12 s`
  limit):** Proved `UNSAT` on `793 / 869` `10 x 10` windows and
  `2,389 / 3,830` `12 x 12` windows across `{17, 19, 23, 26, 29, 31}` (plus
  `533` `p2`-assisted and `109` `p13`-assisted `12 x 12` windows at `p = 26`).
- **From-scratch protruding sparker SAT (`sat_ring_odd.py`, `sat_redress.py`):**
  Proved `UNSAT` across all `14` box shapes up to `14 x 11` at `p = 13, 17, 19`
  (plus `13 x 12` at `p = 13, 17`).
- **Symmetric hassler hunt (`sym_hassler_hunt.cpp`):** Exhausted `24` active
  seeds $`\times`$ `4` small still lifes up to `12`-cell offset across mirror,
  `C2`, `D2`, and `C4` symmetries (`438M` `2/4`-catalyst placements + `2.70B`
  `4`-catalyst `C2`/mirror placements = **`3.14B` placements**). Found
  oscillators at `p = 8, 9, 10, 14, 15, 18, 30, 36, 46`, and **`0`** at
  `17, 19, 23`.

## Next milestones

1. **Finish removed-catalyst + `1` still life at `p = 26` and `p = 31`**
   (`open_pair_guns.cpp`, resuming from indices `83,529,728` and `15,416,320`—
   `~0.5 h` left at `p = 26` and `~1.7 h` at `p = 31`), after which two-body
   collisions of known `p = 26, 31` hasslers with small still lifes are fully
   exhausted.
2. **Break the `0`-reach barrier at `p = 17, 19, 23`** by widening
   `sym_hassler_hunt.cpp` to larger catalysts (`eater2`, `snake`, `tub with
   tail`) and asymmetric two-seed starts (since small still lifes with single
   symmetric seeds are now exhausted through `12`-cell offset).
3. **Downstream `R2HG` block-consuming Herschel conduit** (still untested;
   note that `rles/golly_pool.txt` is kept local and gitignored for Apache-2.0
   vs. GPL license hygiene).

## Reproducing the checks

All scripts live in `scripts/glider_gun/`:

```sh
# 1. Exhaustive verification of the p >= 14 same-lane lower bound & parallel lanes
uv run scripts/glider_gun/verify_p14_bound.py

# 2. Independent verification of all RLEs (C008, C055, C031, C013, R2HG, QBS, p30 & p22 guns)
uv run scripts/glider_gun/verify_conduits.py

# 3. Depth-3 CatForce conduit discovery (64 conduits incl. C008) + 4-leg assembly
clang++ -O3 -std=c++20 -pthread scripts/glider_gun/glider_conduits.cpp -o /tmp/glider_conduits
/tmp/glider_conduits

# 4. Ash-tolerant long-travel glider conduit scan (discovers R2HG, 20-cell travel)
clang++ -O3 -std=c++20 -pthread scripts/glider_gun/ash_glider_scan.cpp -o /tmp/ash_glider_scan
/tmp/ash_glider_scan

# 5. C2 / C4 / D1 multi-signal loop assembler
clang++ -O3 -std=c++20 -pthread scripts/glider_gun/c2_c4_gun_assembler.cpp -o /tmp/c2_c4_guns
/tmp/c2_c4_guns

# 6. Gosper-style half-shuttle collision synthesizer (finds 38x9 true-p30 gun)
clang++ -O3 -std=c++20 -pthread scripts/glider_gun/shuttle_factory.cpp -o /tmp/shuttle_factory
/tmp/shuttle_factory

# 7. Exact RLE extraction & collision check for C008, C055, C031, C013
clang++ -O3 -std=c++20 -pthread scripts/glider_gun/extract_and_collide.cpp -o /tmp/extract_collide
/tmp/extract_collide

# 8. Symmetric sparker+catalyst hassler hunter & 180k Stage-2 perturbation scan
clang++ -O3 -std=c++20 -pthread scripts/glider_gun/hassler_gun_hunter.cpp -o /tmp/hassler_hunter
/tmp/hassler_hunter

# 9. C4/D2 8-catalyst deep hassler scan (203k configs + 149k Stage-2 perturbations)
clang++ -O3 -std=c++20 -pthread scripts/glider_gun/c4_d2_deep.cpp -o /tmp/c4_d2_deep
/tmp/c4_d2_deep

# 10. Curated library build (355 verified oscillators from arXiv:2312.02799 & Catagolue)
uv run scripts/glider_gun/build_curated_library.py
uv run scripts/glider_gun/export_cpp_library.py
uv run scripts/glider_gun/export_lcm_pool.py

# 11. 128x128 hassler-to-gun converter (Mode A/B: 2.83M tests, Mode C: 6.45M tests)
clang++ -O3 -std=c++20 -pthread scripts/glider_gun/hassler_gun_converter.cpp -o /tmp/hassler_gun_converter
/tmp/hassler_gun_converter --only-ab
/tmp/hassler_gun_converter --only-c

# 12. 128x128 hassler collider (802k tests; synthesizes 38x9 p30 & 45x21 true-p22 guns)
clang++ -O3 -std=c++20 -pthread scripts/glider_gun/hassler_collider.cpp -o /tmp/hassler_collider
/tmp/hassler_collider

# 13. CRT cross-period spark-collision synthesizer (2.23M tests across 169 oscillators)
clang++ -O3 -std=c++20 -pthread scripts/glider_gun/lcm_spark_guns.cpp -o /tmp/lcm_spark_guns
/tmp/lcm_spark_guns

# 14. B3/S23 CDCL SAT encoder self-test (512 neighborhoods) & protruding sparker SAT
uv run --offline --with python-sat scripts/glider_gun/life_sat.py
uv run --offline --with python-sat scripts/glider_gun/sat_stator_sparker.py
uv run --offline --with python-sat scripts/glider_gun/sat_stator_sparker_r2.py

# 15. Bounded-box gun SAT & zero-clash outward Hassler-Patch SAT (p22 positive control)
uv run --offline --with python-sat scripts/glider_gun/sat_gun_synth.py
uv run --offline --with python-sat scripts/glider_gun/sat_hassler_patch.py
```

## References

1. David Buckingham, Herschel conduit constructions establishing true-period
   oscillators and glider guns for all periods $`p \ge 61`$ (1995); see summary
   in Nathaniel Johnston's *Conway's Game of Life* notes and [[4]][ref].
2. User `Period1GliderGun`, first true-period $`15`$ and true-period $`16`$
   glider guns (March 2024), built from period-$`15`$ and period-$`16`$
   B-heptomino hasslers paired with Karel's p15 and Charity's p16 sparkers;
   reviewed by Nathaniel Johnston (2024).
3. Matthias Merzenich, first true-period $`14`$ glider gun (March 16, 2025).
4. Nico Brown, Carson Cheng, Tanner Jacobi, Maia Karpovich, Matthias Merzenich,
   David Raucci, and Mitchell Riley, "Conway's Game of Life is Omniperiodic,"
   preprint (2023), [arXiv:2312.02799](https://arxiv.org/abs/2312.02799).

[ref]: #references
