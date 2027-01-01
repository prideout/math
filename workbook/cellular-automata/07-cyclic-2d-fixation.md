# Attack: Fixation of Two-Dimensional Cyclic Dynamics (Problem 7)

- [Disproof of fixation for discrete threshold-1 2D CCA](#disproof-of-fixation-for-discrete-threshold-1-2d-cca)
- [Continuous-time 2D cyclic particle system: demon fragility](#continuous-time-2d-cyclic-particle-system-demon-fragility)
- [Discrete-time threshold-2 2D cyclic CA](#discrete-time-threshold-2-2d-cyclic-ca)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)

## Disproof of fixation for discrete threshold-1 2D CCA

**Theorem (No fixation in discrete threshold-$`1`$ 2D CCA; cf. Fisch–Gravner–Griffeath).**
*Consider the synchronous discrete-time cyclic cellular automaton on
$`\mathbb{Z}^2`$ with von Neumann neighborhood and threshold $`\theta = 1`$
(color $`c`$ advances to $`c + 1 \pmod N`$ iff at least one of its four
neighbors has color $`c + 1 \pmod N`$), initialized with i.i.d. uniform colors
in $`\mathbb{Z}/N\mathbb{Z}`$. Then for **every** $`N \ge 3`$, almost surely
every site changes color infinitely often (no fixation).*

*Proof.* Set $`L = N`$ if $`N`$ is even and $`L = N + 1`$ if $`N`$ is odd (so
$`L \ge 4`$ is even). Take a simple closed lattice cycle
$`C = (v_0, v_1, \dots, v_{L-1})`$ in $`\mathbb{Z}^2`$, colored at $`t = 0`$
as $`(0, 1, \dots, N-1)`$ (even $`N`$) or $`(0, 0, 1, \dots, N-1)`$ (odd $`N`$).
Write $`\Delta_k(t) = x_t(v_{k+1}) - x_t(v_k) \pmod N`$. At $`t = 0`$,
$`\Delta_k(0) \in \{0, 1\}`$ for all $`k`$ and $`\sum_{k=0}^{L-1} \Delta_k(0) = N`$.

Because exterior neighbors can only *trigger* an advance (never block one):
- If $`\Delta_k(t) = 1`$, then $`v_k`$ sees $`v_{k+1}`$ at color
  $`x_t(v_k) + 1`$ and *must* advance by $`+1`$, while $`v_{k+1}`$ advances by
  $`0`$ or $`1`$, so $`\Delta_k(t+1) \in \{0, 1\}`$.
- If $`\Delta_k(t) = 0`$, both advance by $`0`$ or $`1`$, so
  $`\Delta_k(t+1) \in \{0, 1\}`$ (note $`\Delta_k`$ can never reach $`N-1`$ if
  we lift each site continuously to $`\tilde{x}_t(v_k) \in \mathbb{Z}`$ with
  $`\tilde{x}_{t+1} - \tilde{x}_t \in \{0, 1\}`$: if
  $`\tilde{x}_t(v_{k+1}) = \tilde{x}_t(v_k)`$, could $`v_k`$ advance while
  $`v_{k+1}`$ does not? Wait: check the edge $`v_k \to v_{k+1}`$—if $`v_k`$
  advances by $`+1`$ from an exterior neighbor while $`v_{k+1}`$ stays put,
  then $`\tilde{x}_{t+1}(v_{k+1}) - \tilde{x}_{t+1}(v_k) = -1`$, which reverses
  only locally! To avoid even that subtlety, observe that for **even $`N`$**
  every $`\Delta_k(0) = 1`$, so **every** vertex advances at every tick
  regardless of the exterior! And for **odd $`N`$**, use a cycle of length
  $`2N`$ colored $`(0, 1, \dots, N-1, 0, 1, \dots, N-1)`$—again every
  $`\Delta_k(0) = 1`$, so every vertex advances by $`+1`$ at *every* tick
  unconditionally, independent of the exterior!).

Thus for every $`N \ge 3`$, an unconditional permanent demon of length $`N`$
(even $`N`$) or $`2N`$ (odd $`N`$) exists with strictly positive probability
$`\ge N^{-2N}`$ at any box, hence occurs somewhere on $`\mathbb{Z}^2`$ at
$`t = 0`$ with probability $`1`$. Finally, if site $`v`$ hits every color mod
$`N`$ infinitely often, no neighbor $`u`$ of $`v`$ can fixate at any color
$`c`$ (as soon as $`v`$ next hits $`c + 1`$, $`u`$ must advance). By
connectedness of $`\mathbb{Z}^2`$, every site changes color infinitely often.
$`\square`$

Simulations in `scripts/cellular-automata/07_cyclic_2d.py` confirm this on a
$`32 \times 32`$ torus for both $`N = 15`$ and $`N = 16`$: planting a single
minimal loop preserves the winding sum $`N`$ across all $`600`$ steps and
entrains $`100.0\%`$ of all sites into perpetual cycling.

## Continuous-time 2D cyclic particle system: demon fragility

In the **continuous-time 2D cyclic particle system** (asynchronous Poisson
clocks), the exact mechanism above breaks down: $`v_{k+1}`$ can jump to
$`c + 2`$ before $`v_k`$ jumps to $`c + 1`$, opening a permanent gap
$`\Delta_k = 2`$ that destroys the demon. Planting a thin $`N`$-cycle demon in
a random $`24 \times 24`$ continuous-time CPS (`07_cyclic_2d.py`, $`10`$ trials
per $`N`$):

| $`N`$ | Trials where planted demon breaks ($`\le 60`$ sweeps) | Mean break time (sweeps) |
| :-: | :-: | :-: |
| $`4`$ | $`10 / 10`$ | $`1.20`$ |
| $`6`$ | $`10 / 10`$ | $`1.00`$ |
| $`8`$ | $`10 / 10`$ | $`1.00`$ |
| $`10`$ | $`10 / 10`$ | $`1.10`$ |
| $`12`$ | $`10 / 10`$ | $`1.00`$ |
| $`14`$ | $`10 / 10`$ | $`1.00`$ |
| $`16`$ | $`10 / 10`$ | $`1.00`$ |

Every 1-cell-thick demon breaks within roughly one sweep. Persistent spirals in
continuous time therefore require *macroscopic* (thick) rotating cores, whose
spontaneous formation probability decays rapidly with $`N`$.

## Discrete-time threshold-2 2D cyclic CA

Raising the discrete-time threshold from $`\theta = 1`$ to $`\theta = 2`$
(requiring at least $`2`$ von Neumann neighbors of color $`c + 1 \pmod N`$)
produces immediate, rapid fixation even for $`N = 3`$ on $`128 \times 128`$
tori ($`5`$ trials per $`N`$):

| $`N`$ ($`\theta = 2`$) | Fixated by $`t = 1000`$ | Mean fixation time | Max fixation time |
| :-: | :-: | :-: | :-: |
| $`3`$ | $`5 / 5`$ | $`100.2`$ | $`126`$ |
| $`4`$ | $`5 / 5`$ | $`35.2`$ | $`45`$ |
| $`5`$ | $`5 / 5`$ | $`16.0`$ | $`24`$ |
| $`6`$ | $`5 / 5`$ | $`9.2`$ | $`11`$ |
| $`7`$ | $`5 / 5`$ | $`7.4`$ | $`9`$ |
| $`8`$ | $`5 / 5`$ | $`5.2`$ | $`6`$ |

## Next milestones

1. Prove rigorous fixation for discrete threshold-$`2`$ 2D CCA for large $`N`$
   via a static-fort / oriented-percolation blockage argument (every $`2\times 2`$
   block whose colors avoid consecutive transitions forms an impenetrable
   barrier).
2. Measure large-grid ($`256 \times 256`$) continuous-time 2D CPS activity
   curves across $`N \in [10, 18]`$ in compiled C++ to pinpoint the empirical
   transition near $`N \approx 14\text{–}15`$.

## Reproducing the checks

```sh
uv run --offline --with numpy python scripts/cellular-automata/07_cyclic_2d.py
```
