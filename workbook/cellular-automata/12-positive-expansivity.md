# Attack: Decidability of Positive Expansivity for 1D CAs (Problem 12)

- [Exact $`\Sigma_1^0`$ compactness SAT characterization](#exact-sigma_10-compactness-sat-characterization)
- [Exhaustive certification on binary windows 3 and 4](#exhaustive-certification-on-binary-windows-3-and-4)
- [Why periodic stealth pairs fail as co-r.e. witnesses](#why-periodic-stealth-pairs-fail-as-co-re-witnesses)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)

## Exact $`\Sigma_1^0`$ compactness SAT characterization

Let $`F : A^{\mathbb{Z}} \to A^{\mathbb{Z}}`$ have local window $`[-r_L, r_R]`$.
Positive expansivity with observation window $`[-k, k]`$ means that the
trace map $`\Phi_k(x) = (F^t(x)_{[-k, k]})_{t \ge 0}`$ is injective.

**Proposition ($`\Sigma_1^0`$ compactness criterion).** *$`F`$ is positively
expansive with observation window $`[-k, k]`$ if and only if there exists a
finite horizon $`T \ge 0`$ such that both finite SAT formulas*

1. `StealthRight(k, T)`: *there exist $`x, y`$ with $`x_{k+1} \ne y_{k+1}`$ and
   $`F^t(x)_{[-k, k]} = F^t(y)_{[-k, k]}`$ for all $`0 \le t \le T`$,*
2. `StealthLeft(k, T)`: *there exist $`x, y`$ with $`x_{-k-1} \ne y_{-k-1}`$
   and $`F^t(x)_{[-k, k]} = F^t(y)_{[-k, k]}`$ for all $`0 \le t \le T`$,*

*are `UNSAT`.*

*Proof.* Forward: compactness of $`\{(x,y) : x_{k+1} \ne y_{k+1}\}`$ and
$`\{(x,y) : x_{-k-1} \ne y_{-k-1}\}`$ yields a uniform finite separation time
$`T`$. Backward: if $`\Phi_k(x) = \Phi_k(y)`$, applying (1) at every shift
$`F^t`$ forces $`F^t(x)_{k+1} = F^t(y)_{k+1}`$ for all $`t \ge 0`$, hence by
induction rightward $`x_i = y_i`$ for all $`i \ge -k`$; symmetrically (2)
forces $`x_i = y_i`$ for all $`i \le k`$, so $`x = y`$. $`\square`$

Consequently, positive expansivity is **recursively enumerable
($`\Sigma_1^0`$)** for all 1D cellular automata; decidability is equivalent to
whether *non*-positive-expansivity is also semi-decidable (or encodes a
co-r.e. halting complement).

## Exhaustive certification on binary windows 3 and 4

Running our CaDiCaL 1.9.5 implementation of the $`\Sigma_1^0`$ criterion
(`scripts/cellular-automata/12_positive_expansivity.py`) yields:

1. **All $`256`$ elementary 1D CAs ($`r_L = 1, r_R = 1`$):** Exactly **$4$**
   positively expansive rules are certified—Rules `90`, `105`, `150`, and
   `165`—all at minimal window $`k = 1`$ and horizon $`T = 1`$, matching the
   four bipermutative ECAs.
2. **All $`582`$ surjective binary window-$`4`$ CAs ($`r_L = 1, r_R = 2`$):**
   Exhaustively tested in $`0.95\text{ s}`$, certifying exactly **$20$**
   positively expansive rules, all at minimal $`(k, T) = (1, 1)`$:
   - $`16`$ genuinely bipermutative rules
     $`x_{i-1} \oplus g(x_i, x_{i+1}) \oplus x_{i+2}`$ (including nonlinear
     positively expansive rules such as $`g = \mathrm{AND}`$), plus
   - $`4`$ embedded window-$`3`$ bipermutative rules (`0x33cc`, `0x3cc3`,
     `0xc33c`, `0xcc33`) whose rightmost coordinate $`x_{i+2}`$ is dummy.
3. **Surjective non-closing window-$`5`$ ECA compositions** (`Rule 30 o Rule 86`,
   `Rule 45 o Rule 86`, `Rule 30 o Rule 89` on $`[-2, 2]`$): none is
   bipermutative (each masks its outer inputs via logical OR) and none
   certifies at $`k \le 1, T \le 3`$.

## Why periodic stealth pairs fail as co-r.e. witnesses

A natural attempt to prove decidability is to search for **spatially periodic
stealth pairs** ($`x \ne y \in \mathrm{Per}_p(A^{\mathbb{Z}})`$ agreeing on
$`[-k, k]`$ for all $`t \ge 0`$) as finite refutation witnesses. Our partition
refinement check on $`\mathbb{Z}/p\mathbb{Z}`$ ($`p \le 10`$) immediately
exposes why this fails:

- Only **$2 / 26$** non-positively-expansive surjective ECAs and **$34 / 562$**
  non-certified surjective binary window-$`4`$ rules admit a periodic stealth
  pair at $`k = 1`$.
- The obstruction is already visible on the trivial shift map $`\sigma`$: on
  any finite ring $`\mathbb{Z}/p\mathbb{Z}`$, every disagreement wraps around
  into $`[-k, k]`$ within $`p`$ ticks, so $`\sigma`$ has **zero spatially
  periodic stealth pairs**, yet fails positive expansivity via *one-sided
  asymptotic* stealth pairs (agreeing on $`[0, \infty)`$ and differing at
  $`-1`$).

Thus any general co-r.e. refutation algorithm must detect **asymptotic /
half-periodic stealth pairs** rather than spatially periodic ones.

## Next milestones

1. Search larger alphabets ($`|A| = 3, 4`$) and binary window-$`5`$ rules for
   genuinely **non-bipermutative** positively expansive 1D CAs whose minimal
   separation horizon satisfies $`T \ge 2`$ (testing how $`T(|A|, r)`$ grows
   with rule size).
2. Implement a de Bruijn / Büchi-automaton detector for **one-sided
   eventually-periodic asymptotic stealth pairs** to test whether all small
   non-positively-expansive 1D CAs admit recognizable asymptotic witnesses.

## Reproducing the checks

```sh
uv run --offline --with python-sat python scripts/cellular-automata/12_positive_expansivity.py
```
