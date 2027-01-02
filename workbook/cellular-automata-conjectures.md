# Open Conjectures in Conway's Game of Life and Cellular Automata

- [Overview](#overview)
- [Conway's Game of Life](#conways-game-of-life)
- [Concrete one- and two-dimensional rules](#concrete-one--and-two-dimensional-rules)
- [Global dynamics and surjectivity](#global-dynamics-and-surjectivity)
- [Reversible cellular automata and decidability](#reversible-cellular-automata-and-decidability)
- [Attack workbooks](#attack-workbooks)
- [References](#references)

## Overview

Let $`G`$ be a group (most often $`\mathbb{Z}`$ or $`\mathbb{Z}^2`$) and let
$`A`$ be a finite alphabet. A *cellular automaton* (CA) is a map
$`F : A^G \to A^G`$ determined by a finite neighborhood $`N \subset G`$ and a
local rule $`\mu : A^N \to A`$ via

```math
F(x)_g = \mu\bigl((x_{gh})_{h \in N}\bigr)
```

for every configuration $`x \in A^G`$ and site $`g \in G`$. Equivalently, by
the Curtis–Hedlund–Lyndon theorem, a cellular automaton is a continuous map
$`A^G \to A^G`$ (in the product topology) that commutes with the shift action
of $`G`$. *Conway's Game of Life* is the two-state cellular automaton on
$`\{0,1\}^{\mathbb{Z}^2}`$ with Moore neighborhood
$`N = \{-1,0,1\}^2`$ in which a dead cell ($`0`$) becomes alive ($`1`$) if and
only if it has exactly $`3`$ live neighbors, and a live cell survives if and
only if it has $`2`$ or $`3`$ live neighbors.

This workbook collects twelve open conjectures and problems spanning Conway's
Game of Life, concrete one- and two-dimensional rules, global symbolic dynamics,
algebraic properties of reversible cellular automata, and decidability. Each
problem has a dedicated attack workbook (linked in the table below and in
[Attack workbooks](#attack-workbooks)) recording theoretical reductions,
small-case proofs, and reproducible computational experiments.

| # | Problem | Setting | Core question | Attack |
| :- | :--- | :--- | :--- | :--- |
| 1 | Conway's superstable configurations | Game of Life | Can a finite patch keep a cell alive against every exterior? | [01-superstable.md](cellular-automata/01-superstable.md) |
| 2 | Strictly volatile omniperiodicity | Game of Life | Does every period $`p \ge 2`$ have a statorless, full-period oscillator? | [02-strictly-volatile.md](cellular-automata/02-strictly-volatile.md) |
| 3 | True-period glider gun omniperiodicity | Game of Life | Does every period $`p \ge 14`$ have a true-period glider gun? | [glider-gun-omniperiodicity.md](glider-gun-omniperiodicity.md) |
| 4 | Limiting density of random Life | Game of Life | Does Bernoulli($`p`$) soup converge to a positive density or $`0`$? | [04-random-life-density.md](cellular-automata/04-random-life-density.md) |
| 5 | Rule 30 center-column aperiodicity | 1D elementary CA | Is the single-seed center column of Rule 30 never eventually periodic? | [05-rule30-aperiodicity.md](cellular-automata/05-rule30-aperiodicity.md) |
| 6 | Ergodicity of noisy GKL | 1D probabilistic CA | Does arbitrarily small flip noise make the binary GKL rule ergodic? | [06-noisy-gkl.md](cellular-automata/06-noisy-gkl.md) |
| 7 | Fixation of 2D cyclic dynamics | 2D $`N`$-state CPS / CCA | Does the continuous-time 2D cyclic particle system (or threshold $`\theta \ge 2`$ CCA) fixate for large $`N`$? | [07-cyclic-2d-fixation.md](cellular-automata/07-cyclic-2d-fixation.md) |
| 8 | Dense jointly periodic points | Surjective 1D CA | Are doubly periodic orbits dense for every surjective 1D CA? | [08-jointly-periodic-1d.md](cellular-automata/08-jointly-periodic-1d.md) |
| 9 | Periodic preimages in 2D | Surjective 2D CA | Does every periodic configuration have a periodic preimage? | [09-periodic-preimages-2d.md](cellular-automata/09-periodic-preimages-2d.md) |
| 10 | Non-isomorphism of $`\mathrm{Aut}(A^{\mathbb{Z}})`$ | Reversible 1D CA | Are $`\mathrm{Aut}(\{0,1\}^{\mathbb{Z}})`$ and $`\mathrm{Aut}(\{0,1,2\}^{\mathbb{Z}})`$ non-isomorphic? | [10-aut-nonisomorphism.md](cellular-automata/10-aut-nonisomorphism.md) |
| 11 | Finite-order generation of $`\mathrm{Aut}(A^{\mathbb{Z}})`$ | Reversible 1D CA | Do the shift and finite-order elements generate $`\mathrm{Aut}(\{0,1\}^{\mathbb{Z}})`$? | [11-finite-order-generation.md](cellular-automata/11-finite-order-generation.md) |
| 12 | Decidability of positive expansivity | 1D CA | Is there an algorithm deciding whether a 1D CA is positively expansive? | [12-positive-expansivity.md](cellular-automata/12-positive-expansivity.md) |

**Notable resolved landmarks excluded from the open list.** Several famous
problems in the same circle have been settled and therefore do not appear among
the twelve open targets above:

- *Omniperiodicity of Conway's Game of Life* (general oscillators, allowing
  static stator cells) was completed in December 2023 when periods $`19`$ and
  $`41`$ were constructed [[1]][ref].
- *Unsynthesizable still lifes* ("unique father" / "Godlike" still lifes) and
  the *generalized grandfather problem* were settled in 2022 by Salo and Törmä
  using SAT-assisted agar patches [[2]][ref].
- *Minimum population for infinite growth* in Game of Life was settled in 1997
  at $`10`$ cells by Gotts and Callahan.
- *Still-life maximum density* in Game of Life was proved to be $`1/2`$ by
  Elkies [[3]][ref].
- *The general 1D Positive Rates Conjecture* was refuted by Gács with a
  large-alphabet hierarchical construction [[4]][ref].
- *The conjugacy problem for 1D reversible cellular automata* was proved
  undecidable by Salo [[5]][ref].
- *Gottschalk's surjunctivity conjecture* (1973 [[13]][ref])—and Gromov's
  question on the existence of non-sofic groups [[14, 15]][ref]—were refuted in
  August–October 2026 via Lean-4-verified counterexamples to Kaplansky's
  direct-finiteness conjecture over finite fields $`\mathbb{F}_p[G]`$
  (subsequently simplified and extended on arXiv to finitely presented
  torsion-free word-hyperbolic groups [[23]][ref]). Explicitly, if
  $`a, b \in \mathbb{F}_p[G]`$ satisfy $`ab = 1`$ and $`ba \ne 1`$, then the
  linear cellular automaton $`\Phi_b : \mathbb{F}_p^G \to \mathbb{F}_p^G`$
  defined by $`(\Phi_b x)(g) = \sum_t b_t x(gt)`$ has left inverse $`\Phi_a`$
  (hence is injective) yet cannot be surjective, since bijectivity would force
  $`\Phi_{ba} = \mathrm{id}`$ and thus $`ba = 1`$ upon evaluating at
  $`\delta_e`$.
- *The Langton's Ant highway conjecture* was disproved in December 2026 via an
  explicit, formally verified finite initial configuration that never enters a
  periodic highway.

## Conway's Game of Life

### 1. Conway's superstable configuration conjecture

**Conjecture (Conway [[6]][ref]).** *There is no finite $`N \times N`$ patch
$`P`$ in Conway's Game of Life containing a live cell $`c`$ such that, for every
configuration $`x \in \{0,1\}^{\mathbb{Z}^2}`$ agreeing with $`P`$ on the
$`N \times N`$ square, the cell $`c`$ remains alive at every generation
$`t \ge 0`$.*

In other words, no finite fortress in Conway's Game of Life can protect an
interior cell forever against an arbitrary, potentially adversarial exterior.
By compactness of $`\{0,1\}^{\mathbb{Z}^2}`$, non-existence is equivalent to
saying that every finite patch $`P`$ can be killed at $`c`$ at some finite time
$`T`$ by a *finite* exterior configuration supported on the light-cone annulus.
Notice also a direct implication for Problem 4: if a superstable patch $`P`$
existed, then $`\rho_p(t) \ge \mu_p([P]) > 0`$ for every $`t \ge 0`$ and every
$`p \in (0,1)`$, immediately ruling out $`\rho_p = 0`$.

**Context and obstruction.** Intuition strongly favors the conjecture, yet
formalizing a universal demolition strategy against an arbitrary unknown patch
$`P`$ is extraordinarily hard, because $`P`$ could itself contain universal
circuitry or a $`c/2`$ expanding spacefiller/agar. A naive "empty moat plus
glider bombardment" strategy fails against a $`c/2`$ expanding fortress; the
adversary must penetrate from the boundary at speed faster than $`c/2`$, which
requires an active exterior medium rather than vacuum. See
[01-superstable.md](cellular-automata/01-superstable.md) for our small-box
proofs ($`N = 1, 3`$) and adversarial QBF/CEGAR SAT attack on $`N = 5`$.

### 2. Strictly volatile omniperiodicity

An oscillator of period $`p \ge 2`$ in Conway's Game of Life is a finite
configuration $`x`$ satisfying $`F^p(x) = x`$ and $`F^k(x) \ne x`$ for all
$`1 \le k < p`$. It is *strictly volatile* if every cell that is alive in at
least one phase $`F^t(x)`$ oscillates with exact period $`p`$—that is, there
are no permanently live stator cells and no rotor cells oscillating at a proper
divisor of $`p`$.

**Conjecture (Brown et al. [[1]][ref]).** *For every integer $`p \ge 2`$,
Conway's Game of Life admits a finite strictly volatile oscillator of period
$`p`$.*

**Context and obstruction.** Ordinary omniperiodicity (allowing stators) was
proved in December 2023 [[1]][ref]. For strictly volatile oscillators, Brown
gave a systematic spaceship-flotilla construction covering every period
$`p \ge 949`$ [[1]][ref]. Below $`949`$, only finitely many periods remain
open, with $`p = 7`$ as the most famous small holdout. Note that for prime
$`p`$, strict volatility simplifies to being *statorless* (a single clause
$`\bigvee_{t=0}^{p-1} \neg x_{i,j}^t`$ per cell in SAT). See
[02-strictly-volatile.md](cellular-automata/02-strictly-volatile.md) for our
symmetry-constrained statorless SAT campaign on $`p = 7`$.

### 3. True-period glider gun omniperiodicity

A *true-period $`p`$ glider gun* in Conway's Game of Life is a finite
configuration $`G`$ whose own mechanism repeats identically every $`p`$
generations while emitting at least one escaping glider per cycle (no slower
internal clock interleaving multiple streams). Because every emitted glider is
followed $`p`$ ticks later by an identical copy on the exact same diagonal lane,
and two same-lane gliders spaced fewer than $`14`$ ticks apart collide, no
true-period glider gun can exist for $`p < 14`$.

**Conjecture (True-period glider gun omniperiodicity).** *For every integer
$`p \ge 14`$, Conway's Game of Life admits a true-period $`p`$ glider gun.*

**Context and obstruction.** Allowing *pseudo-period* guns (whose internal
period is a proper multiple $`kp`$), glider guns have long been known for every
$`p \ge 14`$. For *true-period* guns, Herschel-conduit and Snark-loop
constructions cover all sufficiently large periods ($`p \ge 61`$ via
Buckingham's Herschel loops, and down into the $`40`$s via modern reflectors),
and breakthroughs in 2024–2025 produced the first true-period $`14`$, $`15`$,
and $`16`$ glider guns using B-heptomino hasslers and native sparkers. As of
the September 2026 LifeWiki census, **only six true periods remain open** in
all of Conway's Game of Life: $`\{17, 19, 23, 26, 29, 31\}`$ (five primes plus
$`26 = 2 \cdot 13`$). See the dedicated attack workbook
[glider-gun-omniperiodicity.md](glider-gun-omniperiodicity.md) for our active
C++, SAT, and orchestrated Opus 5.6 campaign on these six periods.

### 4. Limiting density of random Game of Life

Let $`\mu_p`$ be the i.i.d. Bernoulli($`p`$) product measure on
$`\{0,1\}^{\mathbb{Z}^2}`$ with $`p \in (0,1)`$, and define the expected
live-cell density at generation $`t`$ by

```math
\rho_p(t) = \mathbb{P}_{x \sim \mu_p}\bigl(F^t(x)_{(0,0)} = 1\bigr).
```

**Conjecture (Bernoulli soup asymptotics).** *For $`p = 1/2`$ (and more
generally for every $`p \in (0,1)`$), the limit
$`\rho_p = \lim_{t \to \infty} \rho_p(t)`$ exists. Moreover, determine whether
$`\rho_p > 0`$ or $`\rho_p = 0`$ (finite-torus heuristics suggest a small
positive constant near $`0.03`$, while rare unbounded-growth structures
complicate the infinite-plane limit).*

**Context and obstruction.** On accessible finite tori, random soups settle
rapidly into sparse "ash" (blocks, beehives, blinkers, gliders) with density
around $`0.03`$ to $`0.04`$ [[7]][ref]. On the infinite lattice
$`\mathbb{Z}^2`$, however, every finite pattern—including glider guns,
breeders, quadratic-growth spacefillers, and hypothetical universal cleaners
surrounded by arbitrarily wide empty moats—occurs at $`t = 0`$ with strictly
positive spatial density $`\delta > 0`$, awakening on timescales
$`T \sim \delta^{-1/2}`$ far beyond simulation. Almost nothing is proved about
the $`t \to \infty`$ trajectory of $`\mu_p`$ [[2]][ref]. See
[04-random-life-density.md](cellular-automata/04-random-life-density.md) for
exact early-time polynomials, sparse-soup asymptotics, rigorous $`\limsup`$
density bounds, and finite-size scaling experiments.

## Concrete one- and two-dimensional rules

### 5. Aperiodicity of the Rule 30 center column

Elementary Cellular Automaton *Rule 30* acts on $`\{0,1\}^{\mathbb{Z}}`$ by

```math
x_i^{t+1} = x_{i-1}^t \oplus \bigl(x_i^t \lor x_{i+1}^t\bigr),
```

where $`\oplus`$ is addition modulo $`2`$ and $`\lor`$ is logical OR. Start from
the single-cell seed $`x_0^0 = 1`$ and $`x_i^0 = 0`$ for all $`i \ne 0`$.

**Conjecture (Wolfram [[8]][ref]).** *The center-column sequence
$`(x_0^t)_{t \ge 0}`$ generated by Rule 30 from a single live cell is not
eventually periodic.*

A closely paired companion conjecture (the second of Wolfram's Rule 30 Prize
Problems [[8]][ref]) asserts that the center column is asymptotically balanced:

```math
\lim_{T \to \infty} \frac{1}{T} \sum_{t=0}^{T-1} x_0^t = \frac{1}{2}.
```

**Context and obstruction.** Rule 30 is left-permutative
($`x_{i-1}^t = x_i^{t+1} \oplus (x_i^t \lor x_{i+1}^t)`$), which yields Erica
Jen's theorem [[24]][ref]: in the evolution from any finite seed, *at most one*
vertical column can be eventually periodic (any two eventually periodic columns
trap a finite strip that becomes periodic by pigeonhole, after which
left-permutativity propagates periodicity leftward across the left light-cone
boundary $`x_{-t}^t = 1`$, contradiction). Yet every *right-edge diagonal*
$`x_{t-k}^t`$ is eventually periodic, and if only column $`0`$ were eventually
periodic, the right half-plane behaves as a half-line CA with a periodic left
wall, blocking Jen's leftward induction. See
[05-rule30-aperiodicity.md](cellular-automata/05-rule30-aperiodicity.md) for an
unconditional proof ruling out period $`1`$ (for *all* preperiods $`t_0 \ge 0`$)
and a sideways-constraint SAT attack eliminating further small periods.

### 6. Ergodicity of the noisy GKL cellular automaton

The *Gács–Kurdyumov–Levin* (GKL) cellular automaton [[9]][ref] is the binary
one-dimensional rule on $`\{0,1\}^{\mathbb{Z}}`$ defined by

```math
f(x)_i = \begin{cases}
\mathrm{maj}(x_i, x_{i-1}, x_{i-3}) & \text{if } x_i = 0, \\ 
\mathrm{maj}(x_i, x_{i+1}, x_{i+3}) & \text{if } x_i = 1,
\end{cases}
```

where $`\mathrm{maj}`$ returns the majority of its three binary arguments. For
a noise parameter $`\varepsilon \in (0, 1/2)`$, let *noisy GKL* be the
probabilistic cellular automaton (PCA) that applies $`f`$ synchronously and
then independently flips each site with probability $`\varepsilon`$.

**Conjecture (Gács–Kurdyumov–Levin; Maes et al. [[9, 10]][ref]).** *For every
$`\varepsilon \in (0, 1/2)`$, the noisy GKL cellular automaton is ergodic—that
is, it has a unique invariant probability measure on $`\{0,1\}^{\mathbb{Z}}`$.*

**Context and obstruction.** Deterministically, GKL is a linear-time eroder:
$`0\vert 1`$ domain walls stay frozen while $`1\vert 0`$ walls melt into
expanding $`0101\dots`$ checkerboard wedges that erase any finite island in
$`O(L)`$ steps. Although Gács refuted the general 1D Positive Rates Conjecture
using a huge state space [[4]][ref], the *Binary 1D Positive Rates Conjecture*
remains open, with noisy GKL as its sharpest test case. Numerical studies point
to ergodicity for all $`\varepsilon > 0`$ masked by astronomical metastable
timescales ("quasiergodicity") [[10]][ref], but GKL is non-monotone (flipping
$`x_i`$ switches its neighborhood from $`\{i-1,i-3\}`$ to $`\{i+1,i+3\}`$), so
attractive spin-system tools fail. See
[06-noisy-gkl.md](cellular-automata/06-noisy-gkl.md) for rigorous multi-step
Dobrushin contraction bounds and quantitative domain-wall drift experiments.

### 7. Fixation of two-dimensional cyclic dynamics

Fix an integer $`N \ge 3`$, and let each site of $`\mathbb{Z}^2`$ hold a color
in $`\mathbb{Z}/N\mathbb{Z}`$, initialized with independent uniform colors.

**Important distinction (discrete threshold-$`1`$ vs. continuous time).** In
the *synchronous, discrete-time, threshold-$`1`$* 2D cyclic cellular automaton
(where a site of color $`c`$ advances to $`c+1 \pmod N`$ iff at least one of
its four von Neumann neighbors currently has color $`c+1 \pmod N`$), fixation
is **false for every $`N \ge 3`$** [[12]][ref]: a closed lattice loop of length
$`N`$ (even $`N`$) or $`N+1`$ (odd $`N`$, with one repeated color) occurs at
$`t = 0`$ somewhere on $`\mathbb{Z}^2`$ with probability $`1`$, its winding
number is strictly conserved because exterior cells cannot block an advance,
and by connectedness of $`\mathbb{Z}^2`$ a single such "demon" entrains every
site to cycle infinitely often. (Finite-grid simulations appear to fixate near
$`N \approx 15`$ only because initial demon density decays like $`N^{-N}`$.)

The genuinely open fixation problem is for the **continuous-time 2D cyclic
particle system** (asynchronous Poisson clocks: each site independently rings
at rate $`1`$, picks a uniform von Neumann neighbor, and advances from $`c`$ to
$`c+1 \pmod N`$ if that neighbor has color $`c+1 \pmod N`$)—where asynchronous
updates *can* break a demon by letting $`c+1`$ jump to $`c+2`$ before $`c`$
updates—or for the **discrete-time threshold-$`\theta`$ 2D cyclic CA** with
$`\theta \ge 2`$ (requiring at least $`\theta`$ neighbors of color
$`c+1 \pmod N`$).

**Conjecture (Bramson–Griffeath; Fisch–Gravner–Griffeath [[11, 12]][ref]).**
*For all sufficiently large $`N`$ (and conjecturally for $`N \ge 15`$ in the
standard nearest-neighbor continuous-time 2D cyclic particle system, as well as
for discrete-time threshold-$`\theta`$ cyclic CAs with $`\theta \ge 2`$ above
their critical $`N(\theta)`$), the two-dimensional cyclic dynamics on
$`\mathbb{Z}^2`$ fixates almost surely: with probability $`1`$, every site
changes color only finitely many times.*

**Context and obstruction.** In one dimension, both the continuous-time cyclic
particle system (Bramson–Griffeath) and the discrete-time cyclic CA (Fisch
[[11]][ref]) have the exact threshold $`N \le 4`$ (fluctuation) vs. $`N \ge 5`$
(fixation). In $`\mathbb{Z}^2`$, proving fixation even for arbitrarily large
$`N`$ in continuous time remains open because active signals can route around
local color barriers, resisting straightforward percolation comparisons. See
[07-cyclic-2d-fixation.md](cellular-automata/07-cyclic-2d-fixation.md) for the
complete winding-number proof in discrete threshold-$`1`$, demon half-life
measurements in continuous time, and threshold-$`2`$ percolation analysis.

## Global dynamics and surjectivity

### 8. Dense jointly periodic points for surjective 1D cellular automata

For a one-dimensional cellular automaton
$`F : A^{\mathbb{Z}} \to A^{\mathbb{Z}}`$, a configuration
$`x \in A^{\mathbb{Z}}`$ is *jointly periodic* if it is both spatially periodic
($`\sigma^p(x) = x`$ for some $`p \ge 1`$, where $`\sigma`$ is the shift) and
temporally periodic ($`F^q(x) = x`$ for some $`q \ge 1`$). Equivalently, the
space-time orbit of $`x`$ tiles the plane doubly periodically.

**Conjecture (Boyle; Blanchard–Tisseur; Boyle–Lee [[16, 17]][ref]).** *For
every surjective one-dimensional cellular automaton
$`F : A^{\mathbb{Z}} \to A^{\mathbb{Z}}`$, the set of jointly periodic points
is dense in $`A^{\mathbb{Z}}`$—that is, every finite word over $`A`$ occurs in
at least one jointly periodic configuration.*

**Context and obstruction.** Reversible 1D CAs satisfy the conjecture
immediately, as do closing maps and surjective CAs with an equicontinuity
point [[16, 17]][ref]. For general surjective 1D CAs, uniform Bernoulli measure
is preserved so Poincaré recurrence makes every word *nearly* temporally
periodic; the gap is a closing lemma upgrading recurrence to exact joint
periodicity on some finite ring $`\mathbb{Z}/p\mathbb{Z}`$. See
[08-jointly-periodic-1d.md](cellular-automata/08-jointly-periodic-1d.md) for a
systematic enumeration of surjective *non-closing* small-radius rules and
minimal joint-period statistics.

### 9. Periodic preimages for surjective 2D cellular automata

Let $`\mathrm{Per}(A^{\mathbb{Z}^2})`$ denote the set of fully spatially
periodic configurations on $`\mathbb{Z}^2`$—those invariant under a finite-index
sublattice of $`\mathbb{Z}^2`$.

**Problem / Conjecture (Kari [[18]][ref]).** *Let
$`F : A^{\mathbb{Z}^2} \to A^{\mathbb{Z}^2}`$ be a surjective two-dimensional
cellular automaton. Must every spatially periodic configuration
$`y \in \mathrm{Per}(A^{\mathbb{Z}^2})`$ have at least one spatially periodic
preimage $`x \in \mathrm{Per}(A^{\mathbb{Z}^2})`$ with $`F(x) = y`$?*

**Context and obstruction.** In 1D, the answer is unconditionally yes because
$`F^{-1}(y)`$ is a nonempty 1D shift of finite type. In 2D, nonempty SFTs can
be purely aperiodic, and for *non-surjective* 2D CAs this pathology already
occurs in Conway's Game of Life: Salo and Törmä (April 2025 [[25]][ref])
exhibited a $`6210 \times 37800`$-periodic Life configuration whose preimage is
nonempty yet contains no periodic configurations, and proved that deciding
periodic-preimage existence is undecidable. For *surjective* 2D CAs, however,
Moore–Myhill pre-injectivity severely constrains how an aperiodic tile fiber
$`F^{-1}(y)`$ can sit inside a globally onto map. See
[09-periodic-preimages-2d.md](cellular-automata/09-periodic-preimages-2d.md) for
our analysis of Kari-style XOR-coupled aperiodic tiling constructions and
finite-torus preimage obstructions.

## Reversible cellular automata and decidability

### 10. Non-isomorphism of reversible 1D cellular automaton groups

A reversible one-dimensional cellular automaton on $`A^{\mathbb{Z}}`$ is
precisely an element of the *automorphism group*
$`\mathrm{Aut}(A^{\mathbb{Z}})`$ of the full shift—a homeomorphism of
$`A^{\mathbb{Z}}`$ commuting with the shift $`\sigma`$. Write
$`\mathrm{Aut}(n^{\mathbb{Z}})`$ when $`|A| = n`$.

**Conjecture (Boyle–Lind–Rudolph, 1988 [[19]][ref]).** *The abstract groups
$`\mathrm{Aut}(2^{\mathbb{Z}})`$ and $`\mathrm{Aut}(3^{\mathbb{Z}})`$ are not
isomorphic.*

**Context and obstruction.** Kim and Roush [[20]][ref] proved via the conveyor
belt construction that $`\mathrm{Aut}(m^{\mathbb{Z}})`$ embeds into
$`\mathrm{Aut}(n^{\mathbb{Z}})`$ for all $`m, n \ge 2`$, ruling out any
finitely generated subgroup invariant. Ryan's theorem pins the center to
$`\langle \sigma_n \rangle`$, which together with shift roots and Krieger's
dimension representation separates $`n = 2`$ from composite alphabets such as
$`n = 4`$ or $`n = 6`$, but fails for distinct primes $`2`$ and $`3`$. See
[10-aut-nonisomorphism.md](cellular-automata/10-aut-nonisomorphism.md) for a
computational comparison of small-radius reversible subgroups, sign/gyration
invariants, and involution centralizer structures on $`2^{\mathbb{Z}}`$ vs.
$`3^{\mathbb{Z}}`$.

### 11. Finite-order generation of reversible 1D cellular automata

**Conjecture (Rhodes–Hedlund; Finite Order Generation [[19, 21]][ref]).**
*The group $`\mathrm{Aut}(2^{\mathbb{Z}})`$ of reversible binary
one-dimensional cellular automata is generated by the shift map $`\sigma`$
together with its elements of finite order.*

Equivalently, every reversible binary 1D cellular automaton factors as
$`\sigma^k \circ F_1 \circ F_2 \circ \dots \circ F_r`$ where each $`F_j`$ has
finite order ($`F_j^{m_j} = \mathrm{id}`$).

**Context and obstruction.** Finite-order generation holds for one-sided full
shifts and—as strengthened by Salo's 2023 gate-lattice simplicity theorem
[[26]][ref]—for the *stabilized* inert automorphism group of any 1D mixing SFT.
In contrast, Kim, Roush, and Wagoner found mixing SFTs whose unstabilized inert
automorphism group is not generated by finite-order elements. For the
unstabilized two-sided binary full shift $`2^{\mathbb{Z}}`$, the question
remains open. See
[11-finite-order-generation.md](cellular-automata/11-finite-order-generation.md)
for our exhaustive enumeration and explicit involution factorization of all
small-window reversible binary 1D CAs.

### 12. Decidability of positive expansivity for 1D cellular automata

A one-dimensional cellular automaton $`F : A^{\mathbb{Z}} \to A^{\mathbb{Z}}`$
is *positively expansive* if there exists a finite observation window
$`[-k, k] \subset \mathbb{Z}`$ such that for every pair of distinct
configurations $`x \ne y`$ in $`A^{\mathbb{Z}}`$, there is a time $`t \ge 0`$
at which $`F^t(x)`$ and $`F^t(y)`$ differ at some site in $`[-k, k]`$.

**Problem (Kari; Blanchard–Maass; Kůrka [[18, 22]][ref]).** *Is there an
algorithm that takes the local rule of an arbitrary one-dimensional cellular
automaton $`F : A^{\mathbb{Z}} \to A^{\mathbb{Z}}`$ and decides whether $`F`$
is positively expansive?*

**Context and obstruction.** Positive expansivity sits at the top of Kůrka's
classification [[22]][ref] and is decidable for additive and abelian group
cellular automata (including 2023–2025 extensions to general finite abelian
GCAs [[27]][ref]). By compactness of $`\{(x,y) : x_0 \ne y_0\}`$, positive
expansivity is *recursively enumerable* ($`\Sigma_1^0`$): $`F`$ is positively
expansive iff there exist finite $`(k, T)`$ such that every pair disagreeing at
$`0`$ separates in $`[-k, k]`$ by time $`T`$. Thus decidability hinges on
whether non-positive-expansivity also admits recognizable witnesses (e.g.,
periodic stealth pairs) or encodes a co-r.e. halting complement. See
[12-positive-expansivity.md](cellular-automata/12-positive-expansivity.md) for
our implementation of the $`\Sigma_1^0`$ semi-decision procedure and exhaustive
stealth-pair scan on small rules.

## Attack workbooks

Each open conjecture has a dedicated attack workbook with proofs, scripts in
`scripts/cellular-automata/` (or `scripts/glider_gun/` for Problem 3), and
concrete next milestones:

1. [01-superstable.md](cellular-automata/01-superstable.md) — Exact small-box
   theorems ($`T(1)=1, T(3)=2, T(5)=3`$), analytic causal-firewall proof of
   $`T(7) \ge 5`$, and exact symmetry-stratified $`T_{\mathrm{sym}}(7)`$
   (`D8/C4 = 4`, `D4_hv/C2 = 5`).
2. [02-strictly-volatile.md](cellular-automata/02-strictly-volatile.md) —
   Symmetry-constrained statorless SAT campaign targeting $`p = 7`$.
3. [glider-gun-omniperiodicity.md](glider-gun-omniperiodicity.md) — Exact
   $`p \ge 14`$ bound, 3-round Opus 5.6 campaign (`>6B` C++ evaluations &
   `half_width=2` SAT) targeting the 6 remaining open periods
   $`\{17, 19, 23, 26, 29, 31\}`$.
4. [04-random-life-density.md](cellular-automata/04-random-life-density.md) —
   Exact $`\rho_p(t)`$ polynomials, rigorous $`\limsup`$ density bounds, and
   sparse-soup / torus scaling.
5. [05-rule30-aperiodicity.md](cellular-automata/05-rule30-aperiodicity.md) —
   Jen's theorem, unconditional impossibility of $`P = 1`$, and sideways-SAT
   elimination of small eventual periods.
6. [06-noisy-gkl.md](cellular-automata/06-noisy-gkl.md) — Exact tensor-factorized
   $`1,2,3,4`$-step Dobrushin ergodicity bounds (proving ergodicity for
   $`\varepsilon > 0.244097`$) and noisy magnetization decay curves.
7. [07-cyclic-2d-fixation.md](cellular-automata/07-cyclic-2d-fixation.md) —
   Winding-number disproof for discrete threshold-$`1`$, continuous-time CPS
   demon half-lives, and threshold-$`2`$ percolation bounds.
8. [08-jointly-periodic-1d.md](cellular-automata/08-jointly-periodic-1d.md) —
   Exhaustive scan of surjective non-closing 1D CAs and minimal joint-period
   extremes.
9. [09-periodic-preimages-2d.md](cellular-automata/09-periodic-preimages-2d.md)
   — Kari XOR-coupled aperiodic tiling obstruction analysis and finite-torus
   preimage tests.
10. [10-aut-nonisomorphism.md](cellular-automata/10-aut-nonisomorphism.md) —
    Small-radius subgroups, sign/gyration homomorphisms, and involution
    centralizers in $`\mathrm{Aut}(2^{\mathbb{Z}})`$ vs.
    $`\mathrm{Aut}(3^{\mathbb{Z}})`$.
11. [11-finite-order-generation.md](cellular-automata/11-finite-order-generation.md)
    — Exhaustive AllSAT enumeration of all $`62`$ reversible binary window-$`5`$
    CAs ($`46`$ shift cosets) and symbolic factorization of $`100\%`$ into
    $`\le 3`$ window-$`\le 5`$ involutions.
12. [12-positive-expansivity.md](cellular-automata/12-positive-expansivity.md)
    — Compactness $`\Sigma_1^0`$ semi-decision engine, worst-case $`(k, T)`$
    horizon bounds, and periodic stealth-pair tests.

## References

1. Nico Brown, Carson Cheng, Tanner Jacobi, Maia Karpovich, Matthias Merzenich,
   David Raucci, and Mitchell Riley, "Conway's Game of Life is Omniperiodic,"
   preprint (2023), [arXiv:2312.02799](https://arxiv.org/abs/2312.02799).
2. Ville Salo and Ilkka Törmä, "What can oracles teach us about the ultimate
   fate of life?," *49th International Colloquium on Automata, Languages, and
   Programming (ICALP 2022)*,
   [arXiv:2202.07346](https://arxiv.org/abs/2202.07346).
3. Noam D. Elkies, "The still-life density problem and its generalizations,"
   *Voronoi's Impact on Modern Science*, Book 1 (1998), 228–253,
   [arXiv:math/9905194](https://arxiv.org/abs/math/9905194).
4. Péter Gács, "Reliable cellular automata with self-organization," *Journal of
   Statistical Physics* **103** (2001), 45–267.
5. Ville Salo, "Conjugacy of reversible cellular automata and one-head
   machines," preprint (2020),
   [arXiv:2011.07827](https://arxiv.org/abs/2011.07827).
6. Joel David Hamkins, "Is there a superstable configuration in Conway's Game
   of Life?," MathOverflow discussion of John H. Conway's question.
7. Per Bak, Kan Chen, and Michael Creutz, "Self-organized criticality in the
   'Game of Life'," *Nature* **342** (1989), 780–782; see also subsequent
   finite-size scaling analyses of Bernoulli soups on $`\mathbb{Z}^2`$.
8. Stephen Wolfram, "Announcing the Rule 30 Prizes," Stephen Wolfram Writings
   (2019), [rule30prize.org](https://www.rule30prize.org/).
9. Péter Gács, Georgy L. Kurdyumov, and Leonid A. Levin, "One-dimensional
   uniform arrays that wash out finite islands," *Problemy Peredachi
   Informatsii* **14**(3) (1978), 92–96.
10. Pedro Paulo Balbi de Oliveira, "On density determination with cellular
    automata: results, constructions and directions," *Journal of Cellular
    Automata* **9** (2014), 357–385; and numerical ergodicity analyses of noisy
    GKL by Maes et al. and Mendonça.
11. Robert Fisch, "The one-dimensional cyclic cellular automaton: a system with
    deterministic dynamics that emulates an interacting particle system with
    stochastic dynamics," *Journal of Theoretical Probability* **3**(2) (1990),
    311–338; and Maury Bramson and David Griffeath, "Flux and fixation in
    cyclic particle systems," *Annals of Probability* **17**(1) (1989), 26–45.
12. Robert Fisch, Janko Gravner, and David Griffeath, "Cyclic cellular automata
    in two dimensions," in *Spatial Stochastic Processes*, Birkhäuser (1991),
    171–185.
13. Walter Gottschalk, "Some general dynamical notions," in *Recent Advances in
    Topological Dynamics*, Lecture Notes in Mathematics **318**, Springer
    (1973), 120–125.
14. Mikhail Gromov, "Endomorphisms of symbolic algebraic varieties," *Journal
    of the European Mathematical Society* **1**(2) (1999), 109–197.
15. Benjamin Weiss, "Sofic groups and dynamical systems," *Sankhyā: The Indian
    Journal of Statistics, Series A* **62**(3) (2000), 350–359.
16. Mike Boyle and Bryant Lee, "Jointly periodic points in cellular automata:
    computer explorations and conjectures," *Experimental Mathematics*
    **16**(3) (2007), 293–302,
    [arXiv:math/0607178](https://arxiv.org/abs/math/0607178).
17. François Blanchard and Pierre Tisseur, "Some properties of cellular
    automata with equicontinuity points," *Annales de l'Institut Henri Poincaré
    (B) Probabilités et Statistiques* **36**(5) (2000), 569–582.
18. Jarkko Kari, "Theory of cellular automata: a survey," *Theoretical Computer
    Science* **334**(1–3) (2005), 3–33.
19. Mike Boyle, Douglas Lind, and Daniel Rudolph, "The automorphism group of a
    shift of finite type," *Transactions of the American Mathematical Society*
    **306**(1) (1988), 71–114.
20. Ki Hang Kim and Fred W. Roush, "On the automorphism groups of subshifts,"
    *Pure Mathematics and Applications, Series B* **1** (1990), 203–230.
21. Mike Boyle, "Open problems in symbolic dynamics," *Contemporary
    Mathematics* **469** (2008), 69–118.
22. Petr Kůrka, *Topological and Symbolic Dynamics*, Cours Spécialisés **11**,
    Société Mathématique de France (2003).
23. OpenAI (`github.com/openai/math`), "A Counterexample to Kaplansky's
    Direct-Finiteness Conjecture in Characteristic Two" (2026, with Lean 4
    formalization), and subsequent arXiv extensions to odd characteristics and
    torsion-free word-hyperbolic groups (late 2026).
24. Erica Jen, "Aperiodicity in one-dimensional cellular automata," *Physica D*
    **45** (1990), 3–18.
25. Ville Salo and Ilkka Törmä, "Structure and computability of preimages in
    the Game of Life," preprint (April 2025).
26. Ville Salo, "Gate lattices and the stabilized automorphism group," *Journal
    of Modern Dynamics* (2023).
27. Alberto Dennunzio, Enrico Formenti, and Luciano Margara, decidability of
    expansivity for additive and abelian group cellular automata (2023–2025).

[ref]: #references
