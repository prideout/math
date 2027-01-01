# Attack: Dense Jointly Periodic Points for Surjective 1D CAs (Problem 8)

- [Exact exhaustion of binary windows 3 and 4](#exact-exhaustion-of-binary-windows-3-and-4)
- [First genuinely open frontier: window-5 non-closing rules](#first-genuinely-open-frontier-window-5-non-closing-rules)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)

## Exact exhaustion of binary windows 3 and 4

Because Boyle and Kitchens proved density of jointly periodic points for every
*closing* (left-closing or right-closing) surjective 1D cellular automaton, the
first step of a systematic attack is to isolate all **surjective, non-closing**
1D cellular automata. Using the exact de Bruijn pair-graph algorithm
(`scripts/cellular-automata/08_jointly_periodic_1d.py`)—where surjectivity is
equivalent to absence of diamonds (Moore–Myhill pre-injectivity) and
left/right-closingness is equivalent to absence of off-diagonal directed cycles
reaching or reachable from the diagonal—we exhaustively classified all binary
rules of window $`3`$ and window $`4`$ in $`0.18\text{ s}`$:

| Binary window $`w`$ | Total rules | Surjective | Closing | Surjective **non-closing** |
| :-: | :-: | :-: | :-: | :-: |
| $`3`$ (ECA) | $`256`$ | $`30`$ | $`30`$ | **`0`** |
| $`4`$ (radius $`3/2`$) | $`65{,}536`$ | $`582`$ | $`582`$ | **`0`** |

**Corollary.** *Every surjective binary 1D cellular automaton of window width
$`w \le 4`$ is closing, and therefore has dense jointly periodic points.*

## First genuinely open frontier: window-5 non-closing rules

The smallest binary surjective non-closing 1D cellular automata occur at
**window $`5`$** (radius $`2`$), beginning with compositions of a
left-permutive non-right-closing ECA (such as Rule 30 or Rule 45) with a
right-permutive non-left-closing ECA (such as Rule 86 or Rule 89). Among all
$`30 \times 30`$ compositions of surjective ECAs, exactly $`64`$ distinct
window-$`5`$ rules ($`16`$ symmetry classes up to color swap and spatial
reflection) are surjective and **neither left- nor right-closing**.

Exhaustive ring-cycle testing (`08_jointly_periodic_1d.py`) across all $`16`$
symmetry classes finds **zero counterexamples**: every binary word of length
$`5`$ occurs in a jointly periodic configuration by spatial period $`p \le 8`$.
The most extreme rules have remarkably small periodic-cycle fractions on
$`\mathbb{Z}/12\mathbb{Z}`$ yet still cover all $`64`$ length-$`6`$ words by
$`p \le 10`$:

| Rule (window 5) | ECA factorization | Max $`p_{\min}`$ (len 5) | Max $`p_{\min}`$ (len 6) | Worst len-6 word | Cycle fraction at $`p = 12`$ |
| :--- | :--- | :-: | :-: | :-: | :-: |
| `0xb4b2b44d` | Rule $`45 \circ`$ Rule $`86`$ | $`8`$ | $`10`$ | `011100` | $`287 / 4096 = 7.0\%`$ |
| `0x72877278` | Rule $`30 \circ`$ Rule $`101`$ | $`8`$ | $`9`$ | `001100` | $`287 / 4096 = 7.0\%`$ |
| `0x2e272ed8` | Rule $`45 \circ`$ Rule $`169`$ | $`8`$ | $`9`$ | `000010` | $`730 / 4096 = 17.8\%`$ |
| `0x74d48bd4` | Rule $`30 \circ`$ Rule $`89`$ | $`8`$ | $`9`$ | `000001` | $`1021 / 4096 = 24.9\%`$ |

## Next milestones

1. Enumerate **non-factorizable** surjective non-closing binary window-$`5`$
   rules (and $`3`$-state window-$`3`$ surjective non-closing rules) via
   de Bruijn backtracking to test whether non-composite rules exhibit sharper
   transient-word traps than ECA compositions.
2. Study why `Rule 45 o Rule 86` shrinks the cycle fraction on
   $`\mathbb{Z}/p\mathbb{Z}`$ to $`7\%`$ at $`p = 12`$: track the asymptotic
   cycle fraction $`|\mathrm{Per}_{\mathrm{joint}}(p)| / 2^p`$ for $`p \le 20`$
   in C++ and check whether any finite word avoids all cycles up to $`p = 20`$.

## Reproducing the checks

```sh
uv run --offline python scripts/cellular-automata/08_jointly_periodic_1d.py
```
