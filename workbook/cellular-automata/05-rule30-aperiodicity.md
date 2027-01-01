# Attack: Aperiodicity of the Rule 30 Center Column (Problem 5)

- [Jen's theorem and exact statement](#jens-theorem-and-exact-statement)
- [Unconditional impossibility of period 1](#unconditional-impossibility-of-period-1)
- [Forced-residue propagation and why period 2 resists local strips](#forced-residue-propagation-and-why-period-2-resists-local-strips)
- [Exact single-seed computation](#exact-single-seed-computation)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)

## Jen's theorem and exact statement

Rule 30 updates $`x \in \{0,1\}^{\mathbb{Z}}`$ by
$`x_i^{t+1} = x_{i-1}^t \oplus (x_i^t \lor x_{i+1}^t)`$, equivalently
$`x_{i-1}^t = x_i^{t+1} \oplus (x_i^t \lor x_{i+1}^t)`$ (left-permutativity).
From the single-cell seed $`\delta_0`$, the left light-cone boundary satisfies
$`x_{-t}^t = 1`$ and $`x_k^t = 0`$ for all $`k < -t`$.

**Theorem (Jen, 1990).** *In the Rule 30 orbit from any finite seed, at most
one vertical column can be eventually periodic.*

*Proof.* Suppose two columns $`a < b`$ are eventually periodic with common
period $`P`$ for all $`t \ge t_0`$. The finite strip
$`(x_{a+1}^t, \dots, x_{b-1}^t)`$ paired with $`t \bmod P`$ takes at most
$`2^{b-a-1} P`$ values and evolves deterministically, so by pigeonhole the
entire strip—in particular the adjacent columns $`a`$ and $`a+1`$—becomes
eventually periodic with some common period $`P'`$ starting at $`t_1 \ge t_0`$.
By left-permutativity, every column $`k \le a`$ is then periodic of period
dividing $`P'`$ starting at the *same* $`t_1`$. Taking
$`k = -(t_1 + P' + 1) \le a`$ (shifting $`t_1`$ larger if needed) gives
$`x_k^{t_1 + 1} = 0`$ (strictly outside the light cone) versus
$`x_k^{t_1 + P' + 1} = 1`$ (on the left edge $`x_{-t}^t = 1`$), contradicting
periodicity. $`\square`$

## Unconditional impossibility of period 1

Using Jen's theorem, we eliminate both primitive period-$`1`$ patterns for *all*
preperiods $`t_0 \ge 0`$ without computation:

**Proposition (No eventually constant center column).** *The single-seed Rule 30
center column $`(x_0^t)_{t \ge 0}`$ is never eventually constant.*

*Proof.*
- If $`x_0^t = 1`$ for all $`t \ge t_0`$, then left-permutativity gives
  $`x_{-1}^t = x_0^{t+1} \oplus (1 \lor x_1^t) = 1 \oplus 1 = 0`$ for all
  $`t \ge t_0`$. Thus both column $`-1`$ and column $`0`$ are eventually
  constant, contradicting Jen's theorem.
- If $`x_0^t = 0`$ for all $`t \ge t_0`$, then the forward rule at column $`1`$
  becomes $`x_1^{t+1} = 0 \oplus (x_1^t \lor x_2^t) = x_1^t \lor x_2^t \ge x_1^t`$.
  Hence $`(x_1^t)_{t \ge t_0}`$ is monotonically non-decreasing in $`\{0,1\}`$
  and therefore eventually constant, again giving two eventually periodic
  columns ($`0`$ and $`1`$) and contradicting Jen's theorem. $`\square`$

## Forced-residue propagation and why period 2 resists local strips

For any candidate primitive period-$`P`$ necklace $`w \in \{0,1\}^P`$ on column
$`0`$, every residue $`r`$ with $`w_r = 1`$ unconditionally pins
$`x_{-1}^t = w_{r+1} \oplus 1`$ independent of column $`+1`$. More deeply,
algebraic cancellations propagate forced residues further leftward. For
$`w = (0, 1)`$ ($`P = 2`$):

- $`x_{-1}^{2k+1} = 1`$ and $`x_{-1}^{2k} = 1 \oplus x_1^{2k}`$.
- $`x_{-2}^{2k} = x_1^{2k}`$ and $`x_{-2}^{2k+1} = x_1^{2k+2}`$.
- $`x_{-3}^{2k} = x_{-3}^{2k+1} = 1 \oplus x_1^{2k+2}`$.
- Since $`x_1^{2k} = 1 \implies x_1^{2k+1} = 1 \implies x_1^{2k+2} = 0`$, we
  have $`x_{-2}^{2k} \le x_{-3}^{2k}`$, which collapses
  $`x_{-4}^{2k} = x_{-3}^{2k+1} \oplus x_{-3}^{2k} = 0`$ for all $`k \ge k_0`$.

Running `scripts/cellular-automata/05_rule30_attack.py` and a depth-$`L = 12`$
SAT forced-residue probe across all primitive necklaces for $`P \le 10`$
reveals a sharp structural dichotomy:

- Both $`P = 1`$ necklaces are unconditionally eliminated.
- For every $`P \ge 2`$, sparse forced residues propagate deeply leftward
  (e.g., for $`w = (0,1,1,1)`$, forced residues appear at columns
  $`-1, -2, -3, -4, -5, -6, -7, -10, -11`$, including $`[0, \cdot, 0, 0]`$ at
  column $`-4`$), yet **no primitive necklace with $`P \ge 2`$ forces an entire
  left column to be periodic** within a local vertical strip.
- Strip SAT on $`[-4, 4] \times [0, 24]`$ confirms that every $`P \in \{2,3,4\}`$
  necklace admits valid local Rule 30 space-time strips with *aperiodic* column
  $`+1`$.

Consequently, **no purely local vertical-strip argument can eliminate any
period $`P \ge 2`$**; any proof for $`P \ge 2`$ must exploit the global
interaction between column $`0`$ and the finite initial seed at $`t = 0`$ (or the
right-edge periodic diagonals $`x_{t-k}^t`$).

## Exact single-seed computation

Exact arbitrary-precision bitset evolution of $`20{,}000`$ generations of
single-seed Rule 30 (`0.04 s`) yields center-column $`1`$-density
$`10120/20001 = 0.505975`$ and zero eventual periodicity in the final $`5000`$
bits for all periods $`P \le 2500`$.

## Next milestones

1. Test whether `w = (0, 1)` ($`P = 2`$) forces a contradiction when coupled
   simultaneously to the *entire* left light cone ($`x_{-t}^t = 1`$, $`x_k^t = 0`$
   for $`k < -t`$) for small preperiods $`t_0`$, searching for an invariant
   obstruction on the sideways transducer.
2. Characterize the infinite sequence of forced left-column residues for
   $`w = (0, 1)`$ beyond column $`-12`$: does the density of forced residues
   approach $`1`$ as $`k \to \infty`$ (which would pin the left light cone)?

## Reproducing the checks

```sh
uv run --offline --with python-sat python scripts/cellular-automata/05_rule30_attack.py
```
