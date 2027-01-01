# Attack: Limiting Density of Random Game of Life (Problem 4)

- [Exact generation-1 density and sparse-soup asymptotics](#exact-generation-1-density-and-sparse-soup-asymptotics)
- [Rigorous density ceiling for all orbits](#rigorous-density-ceiling-for-all-orbits)
- [Finite-torus trajectories](#finite-torus-trajectories)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)

## Exact generation-1 density and sparse-soup asymptotics

Let $`\mu_p`$ be i.i.d. Bernoulli($`p`$) on $`\{0,1\}^{\mathbb{Z}^2}`$ and
$`\rho_p(t) = \mathbb{P}_{x \sim \mu_p}(F^t(x)_{(0,0)} = 1)`$.

**Proposition 1 (Exact $`t = 1`$ curve).** *For all $`p \in [0, 1]`$,*

```math
\rho_p(1) = \binom{8}{3} p^3 (1-p)^5 + \binom{8}{2} p^3 (1-p)^6
= 28 p^3 (1-p)^5 (3 - p).
```

In particular, $`\rho_{1/2}(1) = 35/128 = 0.2734375`$, and $`\rho_p(1)`$
attains its unique global maximum on $`(0,1)`$ at
$`p^* = (14 - \sqrt{115})/9 \approx 0.3640216`$, where
$`\rho_{p^*}(1) \approx 0.3704189`$.

**Proposition 2 (Exact sparse-soup $`p^3`$ asymptotics).** *For every fixed
generation $`t \ge 1`$, the leading Taylor coefficient
$`c_t = \lim_{p \to 0^+} \rho_p(t) / p^3`$ satisfies*

```math
c_1 = 84, \qquad c_t = 22 \quad \text{for all } t \ge 2.
```

*Proof.* Exhaustive enumeration of all $`3`$-cell patterns up to translation
(`scripts/cellular-automata/04_random_life_density.py`) finds exactly $`48`$
shapes that survive to $`t = 1`$: $`22`$ leave $`1`$ cell then vanish at
$`t = 2`$; $`20`$ leave $`2`$ cells then vanish at $`t = 2`$; $`2`$ (horizontal
and vertical blinkers) oscillate forever with $`3`$ live cells; and $`4`$
(the four $`L`$-tromino orientations) turn into $`2 \times 2`$ blocks at
$`t = 1`$ and persist forever with $`4`$ live cells. Summing cell counts gives
$`c_1 = 22(1) + 20(2) + 2(3) + 4(4) = 84`$ and
$`c_t = 2(3) + 4(4) = 22`$ for every $`t \ge 2`$. $`\square`$

Thus $`\lim_{t \to \infty} \lim_{p \to 0^+} \rho_p(t)/p^3 = 22`$, whereas the
reversed limit $`\lim_{p \to 0^+} \lim_{t \to \infty} \rho_p(t)/p^3`$ is open
and sensitive to rare unbounded-growth structures.

## Rigorous density ceiling for all orbits

Can a single-step preimage bound force $`\rho_p(t) < 1`$? Surprisingly, **no**:
our SAT check in `04_random_life_density.py` finds $`M_1(k) = k^2`$ for all
tested $`k \le 6`$ (and $`M_2(k) = k^2`$ for $`k \le 4`$). Indeed, the
all-$`1`$s configuration lies in $`F(\{0,1\}^{\mathbb{Z}^2})`$—period-$`3`$
horizontal stripes of solid live rows ($`y \equiv 0 \pmod 3`$) map in one step
to $`1^{\mathbb{Z}^2}`$! However, density cannot stay near $`1`$ across
*consecutive* ticks.

**Theorem (Universal $`8/13`$ density ceiling).** *For every
translation-invariant probability measure $`\nu`$ on $`\{0,1\}^{\mathbb{Z}^2}`$
with density $`d_0 = \nu(x_0 = 1)`$ and pushforward density
$`d_1 = \nu(F(x)_0 = 1)`$,*

```math
8 d_0 + 5 d_1 \le 8.
```

*Consequently, for every $`p \in (0, 1)`$,*

```math
\liminf_{t \to \infty} \rho_p(t) \le \frac{8}{13} \approx 0.61538,
\qquad
\limsup_{T \to \infty} \frac{1}{T} \sum_{t=0}^{T-1} \rho_p(t) \le \frac{8}{13}.
```

*Proof.* Count ordered Moore-neighbor pairs $`(u, v)`$ with $`x_u = 0`$ and
$`F(x)_v = 1`$. Whenever $`F(x)_v = 1`$, $`v`$ has at most $`3`$ live Moore
neighbors in $`x`$, hence at least $`5`$ dead Moore neighbors, contributing
expected count $`\ge 5 d_1`$ per site. Conversely, every dead site $`u`$
($`x_u = 0`$) has only $`8`$ Moore neighbors $`v`$, contributing expected count
$`\le 8(1 - d_0)`$ per site. By translation invariance,
$`5 d_1 \le 8(1 - d_0)`$. Averaging $`8 \rho_p(t) + 5 \rho_p(t+1) \le 8`$ over
$`t = 0, \dots, T-1`$ yields the Cesàro and $`\liminf`$ ceiling $`8/13`$.
$`\square`$

## Finite-torus trajectories

Vectorized $`256 \times 256`$ torus runs (`4` trials per $`p`$) confirm rapid
relaxation into the familiar $`0.03\text{–}0.04`$ ash plateau across initial
densities:

| $`p`$ | $`t = 0`$ | $`t = 1`$ | $`t = 10`$ | $`t = 200`$ | $`t = 1000`$ |
| :-: | :-: | :-: | :-: | :-: | :-: |
| $`0.10`$ | $`0.0997`$ | $`0.0470`$ | $`0.0367`$ | $`0.0466`$ | $`0.0346`$ |
| $`0.35`$ | $`0.3495`$ | $`0.3665`$ | $`0.2261`$ | $`0.0756`$ | $`0.0394`$ |
| $`0.50`$ | $`0.5000`$ | $`0.2737`$ | $`0.2021`$ | $`0.0743`$ | $`0.0413`$ |
| $`0.70`$ | $`0.7007`$ | $`0.0532`$ | $`0.0321`$ | $`0.0407`$ | $`0.0332`$ |

## Next milestones

1. Tighten the universal Cesàro density ceiling below $`8/13`$ using an
   Elkies-style linear program over local $`2 \times 2`$ or $`3 \times 3`$
   two-step marginals $`(x, F(x))`$ (the true maximum dynamic density of any
   invariant measure is conjectured to be near $`1/2`$).
2. Compute exact $`p^4`$ and $`p^5`$ sparse-soup coefficients to separate
   glider-producing $`5`$-cell seeds from static/oscillating ash.

## Reproducing the checks

```sh
uv run --offline --with python-sat --with numpy python scripts/cellular-automata/04_random_life_density.py
```
