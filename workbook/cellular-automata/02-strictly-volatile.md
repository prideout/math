# Attack: Strictly Volatile Omniperiodicity (Problem 2)

- [Statorless SAT reduction for prime periods](#statorless-sat-reduction-for-prime-periods)
- [Positive control: Phoenix 1](#positive-control-phoenix-1)
- [Symmetry-constrained lower bounds for period 7](#symmetry-constrained-lower-bounds-for-period-7)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)

## Statorless SAT reduction for prime periods

An oscillator of period $`p \ge 2`$ is *strictly volatile* if every cell that
is alive in at least one phase oscillates with exact period $`p`$ (no static
stator cells and no proper-divisor rotor cells). Brown's spaceship-flotilla
construction resolves every $`p \ge 949`$, leaving finitely many small periods
with $`p = 7`$ as the most famous holdout.

For any **prime** period $`p`$ (in particular $`p = 7`$), the only proper
divisor of $`p`$ is $`1`$, so strict volatility reduces exactly to being
**statorless**: each spatial cell $`(x, y)`$ only needs the single clause

```math
\bigvee_{t=0}^{p-1} \neg x_{t, x, y}
```

forbidding permanent survival across all $`p`$ phases. Note also an important
symmetry-parity trap uncovered while calibrating positive controls: spatial
symmetries (`D8`, `C4`, `D4_hv`, `C2`, `D2_h`) lock the center of symmetry to
either a cell, an edge, or a corner, so even and odd bounding-box parities
represent disjoint search spaces and must both be swept.

## Positive control: Phoenix 1

Common small oscillators such as the blinker ($`p = 2`$), toad ($`p = 2`$, $`2`$
stators), clock ($`p = 2`$, $`2`$ stators), pulsar ($`p = 3`$, $`24`$ stators),
and octagon 2 ($`p = 5`$, $`8`$ stators) are *not* statorless. As a strict
positive control, our encoder (`scripts/cellular-automata/02_strictly_volatile_p7.py`,
built on CaDiCaL 1.9.5 with column-sum sharing) rediscovers **Phoenix 1**
($`p = 2`$, `8 x 8`, `C4` symmetry, `pop0 = 12`, `rotor = 24`, volatility
$`1.0`$) from scratch in $`0.01\text{ s}`$:

```rle
x = 8, y = 8, rule = B3/S23
4bo$2bobo$6bo$2o$6b2o$bo$3bobo$3bo!
```

## Symmetry-constrained lower bounds for period 7

Running our verified statorless SAT solver for $`p = 7`$ across all major
spatial symmetry classes yields exact `UNSAT` bounding-box lower bounds and
maps the single-core CDCL hardness frontier (`5–6 s` budget per box):

| Symmetry | Proved `UNSAT` boxes (no strictly volatile $`p = 7`$) | Fastest `UNSAT` time | First `TIMEOUT` box |
| :--- | :--- | :-: | :--- |
| `D8` (octagonal) | `10x10`, `11x11`, `12x12` | $`0.35\text{–}2.55\text{ s}`$ | `13x13` |
| `C4` (4-fold rot.) | `8x8` | $`1.89\text{ s}`$ | `9x9` |
| `D4_hv` (2-axis refl.) | `8x8` | $`0.60\text{ s}`$ | `9x9` |
| `D2_diag` (diag. refl.) | `6x6` | $`0.88\text{ s}`$ | `7x7` |
| `C2` (180° rot.) | `6x6` | $`1.83\text{ s}`$ | `7x7` |
| `D2_h` (horiz. refl.) | `6x6` | $`0.35\text{ s}`$ | `7x7` |
| `C1` (asymmetric) | — | — | `5x5` |

## Next milestones

1. Push the `D8` (`13x13`–`18x18`), `C4` (`9x9`–`14x14`), and `D4_hv`
   (`9x9`–`14x14`) sweeps using parallel cube-and-conquer (`kissat` / CaDiCaL)
   with statorless + low-population cardinality bounds (and toroidal agar
   boundary conditions to seed compact $`p = 7`$ rotors).
2. Attack the upper threshold $`p \ge 949`$ analytically by designing tighter
   statorless spaceship-on-spaceship reflection loops (LWSS / glider salvos)
   to lower the systematic threshold below $`949`$.

## Reproducing the checks

```sh
uv run --offline --with python-sat python scripts/cellular-automata/02_strictly_volatile_p7.py
```
