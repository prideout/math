# Opus 5.6 Orchestration Brief: True-Period Glider Gun Omniperiodicity (Problem 3)

- [Mission objective](#mission-objective)
- [Hard verification gate](#hard-verification-gate)
- [Ready-to-use local assets](#ready-to-use-local-assets)
- [Dead ends and pitfalls already mapped](#dead-ends-and-pitfalls-already-mapped)
- [Prioritized attack tracks](#prioritized-attack-tracks)
- [Orchestration rules](#orchestration-rules)

## Mission objective

Advance and close missing periods of the **True-Period Glider Gun
Omniperiodicity Conjecture** in Conway's Game of Life (`B3/S23`): for every
integer $`p \ge 14`$, construct a finite configuration whose core repeats with
exact period $`p`$ (not any proper divisor, and not a pseudo-period multiple
$`kp`$) while emitting at least one escaping glider per $`p`$ ticks.

- Already proved / verified locally: sharp $`p \ge 14`$ lower bound
  (`scripts/glider_gun/verify_p14_bound.py`), verified true-period $`30`$ guns
  (`38 x 9`), and verified true-period $`22`$ gun (`45 x 21`).
- Primary targets: **low primes** ($`p \in \{17, 19, 23, 29, 31, 37, 41\}`$)
  and **tight low composites** ($`p \in \{18, 21, 25, 27\}`$), plus any
  low-recovery ($`r \le 24`$) long-displacement glider-emitting conduit or
  sub-43 reflector that collapses an entire range of periods at once.

## Hard verification gate

**Every** claimed true-period glider gun RLE MUST pass our standalone
unbounded-board verifier before being accepted or recorded:

```sh
uv run --offline python scripts/glider_gun/verify_true_gun.py --period P --rle "<RLE>"
```

The verifier warms up $`4p`$ ticks, strips only verified outward-moving
$`5`$-cell gliders outside the fixed core box, checks `core[t] != core[0]` for
all $`1 \le t < p`$ (rejecting pseudo-period / sub-period false positives), and
confirms exact `core[k*p] == core[0]` with constant `gliders_per_period >= 1`
over $`8`$ full periods.

## Ready-to-use local assets

All files live in `scripts/glider_gun/` (Python via `uv run --offline`, C++20
via `clang++ -O3 -std=c++20 -pthread` on 11+ cores):

1. **Curated oscillator catalog (`rles/verified_catalog.json`):** `355`
   verified oscillators covering every period $`p \in [14, 43]`$ plus divisor
   sparkers across $`p \in [2, 10]`$.
2. **Precomputed clash-free SAT anchor manifest (`rles/sat_anchors.json`):**
   `31` target hasslers across $`17 \le p \le 42`$ (every single target—now
   including `54P17.1` for $`p = 17`$ with `16` windows and `David Hilbert` for
   $`p = 23`$ with `12` windows!) with zero-clash outward `14 x 14` exit
   collars across all four diagonal directions.
3. **B3/S23 CaDiCaL 1.9.5 SAT framework:**
   - `life_sat.py`: column-sum-shared CNF encoder (verified on all $`512`$
     neighborhoods).
   - `sat_catalyst_patch.py`: catalyst-restricted outward synthesis (`>200x`
     faster than unconstrained SAT: `0.11–0.13 s` per `14 x 14` instance at
     `channel_half_width = 1`).
   - `sat_stator_sparker.py` / `sat_stator_sparker_r2.py`: Stator-Ring SAT
     protruding sparker synthesizer (already discovered a new `15 x 11` `p = 6`
     dot sparker).
4. **11-thread C++20 bitboard engines (`>8e7` steps/sec):**
   - `glider_conduits.cpp` & `ash_glider_scan.cpp`: `CatForce`-style conduit
     discovery (already found `C008`, `C055`, `C031`, `C013`, `C060`, and the
     long-travel `R2HG` conduit: `R-pentomino -> Herschel + 1 Glider + 1 Block`,
     $`t = 48`$, $`r = 24`$, $`L_1 = 20.4`$).
   - `c2_c4_gun_assembler.cpp`: exact $`SE(2) \cap (\mathbb{Z}^2 \rtimes D_4)`$
     loop assembler.
   - `hassler_gun_converter.cpp`, `hassler_collider.cpp`, `lcm_spark_guns.cpp`:
     `128 x 128` hassler perturbation & collision engines.

## Dead ends and pitfalls already mapped

Do **not** waste cycles repeating these exhausted regimes:

1. **Simple 1- or 2-catalyst external additions/replacements** on the 25
   catalog hasslers (`12.3M` C++ tests in `hassler_gun_converter.cpp`,
   `hassler_collider.cpp`, and `lcm_spark_guns.cpp`) found only the `45 x 21`
   true-`p22` gun and `0` others.
2. **Unconstrained `14 x 14 x p` outward SAT** times out; always use
   period-1 catalyst restriction (or Stator-Ring / symmetry constraints) to keep
   free dynamic variables compact.
3. **`D2` Stator-Ring protruding sparkers** for $`p = 7, 9`$ are already proved
   `UNSAT` up to `15 x 11` / `16 x 11` (`p = 7`) and `14 x 11` / `13 x 13`
   (`p = 9`).
4. **Two known bugs to guard against:**
   - *Idle-catalyst false positives:* always verify steady-state catalyst
     perturbation inside the periodic orbit, not only early $`t = 0`$ recovery.
   - *Collar teleportation discontinuity:* always launch periodic glider
     streams upstream of the SAT exit collar so $`t = p-1 \to 0`$ is
     B3/S23-continuous throughout the collar.

## Prioritized attack tracks

Execute in priority order (or combine the strongest leads):

### Track A — Multi-period collapse via `R2HG` cleanup or new long-travel conduits
- `R2HG` (`x = 10, y = 10: 3b2o$2b2o$3bo$$$6b2o$6bo$bo5b3o$obo6bo$bo!`) gives
  `R-pentomino -> Herschel + 1 Glider + 1 Block` with $`t = 48`$, $`r = 24`$,
  and $`L_1 = 20.4`$ displacement. A single extra catalyst failed to clean the
  spare block; try **2-catalyst local cleanup via SAT or C++**, OR chain
  `R2HG` into a downstream Herschel conduit that consumes the spare block at
  $`(-6, -1)`$ (turning it into an ash-free $`r \le 24`$ glider-emitting loop
  building block!).
- Also extend `ash_glider_scan.cpp` with larger/compound catalysts (`eater2`,
  `cis-mirrored R-bee`, `snark` parts, `snake`, `long boat`, `aircraft carrier`)
  seeking any **ash-free** glider-emitting conduit with $`L_1 \ge 14`$ and
  $`r \le 25`$.

### Track B — Exhaustive catalyst-restricted outward SAT from `sat_anchors.json`
- Upgrade `sat_catalyst_patch.py` to consume `rles/sat_anchors.json`, sweep
  **all $`p`$ phases**, **all clash-free windows**, and **wider reaction
  channels (`channel_half_width = 2`, plus optional `16 x 16` windows)** using
  `ProcessPoolExecutor` across CPU cores!
- Prioritize: `Cribbage` ($`p = 19`$), `54P17.1` ($`p = 17`$), `David Hilbert`
  ($`p = 23`$), `117P18` & `cat_xp18` ($`p = 18`$), `cat_xp21` ($`p = 21`$),
  `30P25` ($`p = 25`$), `p29 pre-pulsar` ($`p = 29`$), `Merzenich's p31`
  ($`p = 31`$).
- For composite periods ($`18, 21, 25, 27`$), also allow **divisor-period
  cells** ($`x_{t+d} = x_t`$ for $`d \mid p`$, e.g. $`d = 3, 6, 9`$ for
  $`p = 18`$ and $`d = 3, 7`$ for $`p = 21`$) in a designated sparker sub-box
  inside the window!

### Track C — Asymmetric / half-period protruding sparkers + collision synthesis
- Run `sat_stator_sparker` with **`C1` (asymmetric)** and **half-period `D2`
  glide/flip** symmetries for $`p = 7, 9`$ (and native `p = 17, 19, 23`
  sparkers) to break past the `protrusion = 0` barrier, then feed any newly
  discovered protruding sparkers directly into `hassler_gun_converter.cpp` /
  `lcm_spark_guns.cpp`.

### Track D — Sub-43 stable/catalyst glider reflector or loop
- Search via CatForce / SAT for a stable (or low-period) $`90^\circ`$ or
  $`180^\circ`$ glider reflector with recovery $`r < 43`$ (even $`r \le 36`$
  would immediately unlock prime guns $`p = 37, 41`$ via pure glider loops!).

## Orchestration rules

1. Work iteratively in focused rounds: formulate a concrete hypothesis, write
   and run fast C++/SAT code (always self-tested on a positive control first),
   verify every candidate with `verify_true_gun.py`, and report exact numbers
   (configurations tested, `UNSAT` bounds proved, any verified RLEs).
2. Keep all new scripts inside `scripts/glider_gun/` (using `uv` for Python,
   `clang++ -O3 -std=c++20 -pthread` for C++), and update
   `workbook/glider-gun-omniperiodicity.md` with verified findings only.
