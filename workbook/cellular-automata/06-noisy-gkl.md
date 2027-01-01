# Attack: Ergodicity of the Noisy GKL Cellular Automaton (Problem 6)

- [Rigorous multi-step Dobrushin ergodicity bounds (k = 1..4)](#rigorous-multi-step-dobrushin-ergodicity-bounds-k--14)
- [Exact tensor-factorized noise operator](#exact-tensor-factorized-noise-operator)
- [Coupled magnetization decay and quasiergodicity](#coupled-magnetization-decay-and-quasiergodicity)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)

## Rigorous multi-step Dobrushin ergodicity bounds (k = 1..4)

Let $`T_\varepsilon`$ denote the Markov transition kernel of noisy GKL on
$`\{0,1\}^{\mathbb{Z}}`$ with independent site-flip probability
$`\varepsilon \in (0, 1/2)`$. For any $`k \ge 1`$, let

```math
C^{(k)}_{0, j}(\varepsilon)
= \sup_{x \sim_j y}
\Bigl\lvert \mathbb{P}_\varepsilon\bigl(X_0^k = 1 \mid X^0 = x\bigr)
- \mathbb{P}_\varepsilon\bigl(X_0^k = 1 \mid X^0 = y\bigr) \Bigr\rvert
```

where $`x \sim_j y`$ means $`x`$ and $`y`$ differ only at site $`j`$, and set
$`\alpha_k(\varepsilon) = \sum_{j \in S_k} C^{(k)}_{0, j}(\varepsilon)`$,
where $`S_k`$ is the $`k`$-step causal light cone of site $`0`$. By Dobrushin's
uniqueness theorem applied to $`T_\varepsilon^k`$, whenever
$`\alpha_k(\varepsilon) < 1`$, noisy GKL is **rigorously ergodic** with
exponentially fast mixing.

| Horizon $`k`$ | Cone size $`\lvert S_k \rvert`$ | Initial configs $`2^{\lvert S_k \rvert}`$ | Exact Dobrushin threshold $`\varepsilon_k`$ | Runtime |
| :-: | :-: | --: | :-: | :-: |
| $`1`$ | $`5`$ | $`32`$ | $`\varepsilon > 0.400000`$ | $`<0.001\text{ s}`$ |
| $`2`$ | $`11`$ | $`2{,}048`$ | $`\varepsilon > 0.325248`$ | $`0.009\text{ s}`$ |
| $`3`$ | $`17`$ | $`131{,}072`$ | $`\varepsilon > 0.277193`$ | $`0.06\text{ s}`$ |
| $`4`$ | $`23`$ | $`8{,}388{,}608`$ | **$`\varepsilon > 0.244097`$** | $`2.55\text{ s}`$ |

In particular, our exact $`4`$-step evaluation (`scripts/cellular-automata/06_gkl_3step_dobrushin.py`)
pushes **rigorous, approximation-free ergodicity of noisy GKL below
$`\varepsilon = 0.25`$**:

**Theorem (4-step Dobrushin ergodicity for noisy GKL).** *For every
$`\varepsilon \in (0.244097, 1/2]`$, the noisy GKL probabilistic cellular
automaton is ergodic with a unique invariant probability measure and
exponential mixing.*

Notice also the non-monotonic turnover of $`\alpha_k(\varepsilon)`$ as $`k`$
grows—even down at $`\varepsilon = 0.15`$, $`\alpha_3`$ already turns downward
below $`\alpha_2`$:

| $`\varepsilon`$ | $`\alpha_1(\varepsilon)`$ | $`\alpha_2(\varepsilon)`$ | $`\alpha_3(\varepsilon)`$ |
| :-: | :-: | :-: | :-: |
| $`0.35`$ | $`1.5000`$ | $`0.7160`$ | $`0.2748`$ |
| $`0.30`$ | $`2.0000`$ | $`1.3472`$ | $`0.6989`$ |
| $`0.28`$ | $`2.2000`$ | $`1.6656`$ | $`0.9585`$ |
| $`0.25`$ | $`2.5000`$ | $`2.2188`$ | $`1.4739`$ |
| $`0.20`$ | $`3.0000`$ | $`3.3552`$ | $`2.7613`$ |
| $`0.15`$ | $`3.5000`$ | $`4.7799`$ | $`4.7572`$ |

## Exact tensor-factorized noise operator

Computing $`C^{(4)}_{0, j}(\varepsilon)`$ naively would sum over
$`2^{17+11+5} = 2^{33} \approx 8.59 \times 10^9`$ intermediate noise
realizations for each of $`2^{23}`$ initial states. Instead, let
$`q_k(y) = \mathbb{P}_\varepsilon(X_0^k = 1 \mid X^0_{S_k} = y)`$. Because
independent site flips factor across coordinates,

```math
q_{k+1}(x) = \bigl(N_\varepsilon^{\otimes \lvert S_k \rvert} q_k\bigr)\bigl(f(x)_{S_k}\bigr),
```

where each single-axis flip operator applies
$`\bigl(\begin{smallmatrix} 1-\varepsilon & \varepsilon \\ \varepsilon & 1-\varepsilon \end{smallmatrix}\bigr)`$
in $`O(m 2^m)`$ flops with zero Monte Carlo approximation (`m = 17` takes
$`<0.01\text{ s}`$), followed by a single vectorized pullback across the
$`2^{23}`$ states of $`S_4 = \{-12, -10, -9, \dots, 9, 10, 12\}`$.

## Coupled magnetization decay and quasiergodicity

Running basic-coupled noisy GKL from all-$`1`$s and all-$`0`$s on a
$`4096`$-site ring (`06_noisy_gkl.py`) confirms the sharp relaxation knee
between $`\varepsilon = 0.10`$ and $`\varepsilon = 0.04`$ (gap
$`\Delta m(t) = m_1(t) - m_0(t)`$):

| $`\varepsilon`$ | $`t = 10`$ | $`t = 50`$ | $`t = 200`$ | $`t = 500`$ | $`t = 1000`$ |
| :-: | :-: | :-: | :-: | :-: | :-: |
| $`0.20`$ | $`0.0686`$ | $`-0.0078`$ | $`0.0166`$ | $`0.0088`$ | $`0.0054`$ |
| $`0.15`$ | $`0.3071`$ | $`-0.0120`$ | $`-0.0300`$ | $`-0.0198`$ | $`-0.0200`$ |
| $`0.10`$ | $`0.6604`$ | $`0.3774`$ | $`-0.0061`$ | $`-0.0483`$ | $`0.0034`$ |
| $`0.08`$ | $`0.7419`$ | $`0.6965`$ | $`0.5261`$ | $`0.2219`$ | $`0.0439`$ |
| $`0.06`$ | $`0.8257`$ | $`0.8398`$ | $`0.8140`$ | $`0.7532`$ | $`0.6880`$ |
| $`0.04`$ | $`0.9053`$ | $`0.9099`$ | $`0.8987`$ | $`0.9021`$ | $`0.8796`$ |

## Next milestones

1. Compute a **$5$-step** Dobrushin bound ($`\lvert S_5 \rvert = 29`$) in
   multi-threaded C++ via chunked pullback over $`2^{29}`$ states (or a
   weighted $`\ell_1`$ Dobrushin metric / block-coupling norm) to push rigorous
   ergodicity toward $`\varepsilon \approx 0.21`$.
2. Measure the exact noisy drift velocity of the $`1\vert 0`$ checkerboard
   wedge versus the $`0\vert 1`$ frozen wall for $`\varepsilon \in [0.02, 0.08]`$
   to quantify droplet nucleation rates in the quasiergodic regime.

## Reproducing the checks

```sh
uv run --offline --with numpy python scripts/cellular-automata/06_noisy_gkl.py
uv run --offline --with numpy python scripts/cellular-automata/06_gkl_3step_dobrushin.py
```
