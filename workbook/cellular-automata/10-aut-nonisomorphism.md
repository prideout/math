# Attack: Non-Isomorphism of $`\mathrm{Aut}(2^{\mathbb{Z}})`$ and $`\mathrm{Aut}(3^{\mathbb{Z}})`$ (Problem 10)

- [Exact small-window reversible enumerations](#exact-small-window-reversible-enumerations)
- [Periodic-orbit counts and sign/gyration profiles](#periodic-orbit-counts-and-signgyration-profiles)
- [Diagnosis of the abstract-isomorphism obstruction](#diagnosis-of-the-abstract-isomorphism-obstruction)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)

## Exact small-window reversible enumerations

Using our exact pair-graph reversibility classifier
(`scripts/cellular-automata/10_aut_nonisomorphism.py`)—where a 1D cellular
automaton on $`n^{\mathbb{Z}}`$ is reversible iff it is pre-injective (no
diamonds) and its off-diagonal pair graph is acyclic—we exhaustively enumerated
small-window elements of $`\mathrm{Aut}(2^{\mathbb{Z}})`$ and
$`\mathrm{Aut}(3^{\mathbb{Z}})`$:

| Alphabet $`n`$ | Window width $`w`$ | Total rules | Reversible rules | Runtime |
| :-: | :-: | :-: | :-: | :-: |
| $`2`$ | $`3`$ | $`256`$ | $`6`$ | $`<0.01\text{ s}`$ |
| $`2`$ | $`4`$ | $`65{,}536`$ | $`16`$ | $`0.16\text{ s}`$ |
| $`3`$ | $`2`$ | $`19{,}683`$ | $`48`$ | $`0.02\text{ s}`$ |

## Periodic-orbit counts and sign/gyration profiles

For each $`p \ge 1`$, let $`O_p(n) = \frac{1}{p} \sum_{d \mid p} \mu(p/d)\, n^d`$
be the number of exact least-period-$`p`$ shift orbits in $`n^{\mathbb{Z}}`$,
and let $`\mathrm{sign}_p : \mathrm{Aut}(n^{\mathbb{Z}}) \to \mathbb{Z}/2\mathbb{Z}`$
and $`\mathrm{gyr}_p : \mathrm{Aut}(n^{\mathbb{Z}}) \to \mathbb{Z}/p\mathbb{Z}`$
denote the induced orbit-permutation parity and gyration homomorphisms:

| $`p`$ | $`O_p(2)`$ | $`\mathrm{gyr}_p(\sigma_2)`$ | $`O_p(3)`$ | $`\mathrm{gyr}_p(\sigma_3)`$ |
| :-: | :-: | :-: | :-: | :-: |
| $`1`$ | $`2`$ (even) | $`0`$ | $`3`$ (odd) | $`0`$ |
| $`2`$ | $`1`$ (odd) | $`1 \pmod 2`$ | $`3`$ (odd) | $`1 \pmod 2`$ |
| $`3`$ | $`2`$ (even) | $`2 \pmod 3`$ | $`8`$ (even) | $`2 \pmod 3`$ |
| $`4`$ | $`3`$ (odd) | $`3 \pmod 4`$ (unit) | $`18`$ (even) | $`2 \pmod 4`$ (order 2) |
| $`5`$ | $`6`$ (even) | $`1 \pmod 5`$ | $`48`$ (even) | $`3 \pmod 5`$ |
| $`6`$ | $`9`$ (odd) | $`3 \pmod 6`$ | $`116`$ (even) | $`2 \pmod 6`$ |

Across $`p = 1, \dots, 4`$, the $`16`$ binary window-$`4`$ reversible CAs
already realize $`12`$ distinct $`(\mathrm{sign}_p, \mathrm{gyr}_p)_{p=1..4}`$
tuples, while the $`48`$ ternary window-$`2`$ reversible CAs realize $`8`$
distinct tuples. Notice in particular the contrast at the center generator
$`\sigma_n`$ (pinned up to inversion by Ryan's theorem):
$`\mathrm{gyr}_4(\sigma_2) = 3`$ is a unit in $`\mathbb{Z}/4\mathbb{Z}`$,
whereas $`\mathrm{gyr}_4(\sigma_3) = 2`$ has order $`2`$.

## Diagnosis of the abstract-isomorphism obstruction

While the concrete periodic-orbit actions of $`\mathrm{Aut}(2^{\mathbb{Z}})`$
and $`\mathrm{Aut}(3^{\mathbb{Z}})`$ differ sharply at every small period
$`p`$, Kim and Roush's embedding theorem
($`\mathrm{Aut}(m^{\mathbb{Z}}) \hookrightarrow \mathrm{Aut}(n^{\mathbb{Z}})`$)
blocks every finitely generated subgroup invariant, and the sign/gyration
homomorphisms above are defined via the shift action rather than purely from
the abstract group multiplication table. Separating $`n = 2`$ from $`n = 3`$
therefore requires a **group-theoretic reconstruction invariant**—for instance,
characterizing the abelianization $`\mathrm{Aut}(n^{\mathbb{Z}})^{\mathrm{ab}}`$
or the first-order theory of centralizers of involutions relative to the center
$`\langle \sigma_n \rangle`$.

## Next milestones

1. Compute centralizer profiles and commutation graphs of the $`5`$ binary
   window-$`4`$ involutions versus the ternary window-$`2`$ involutions
   (plus window-$`3`$ ternary marker swaps) to test whether maximal elementary
   abelian $`2`$-subgroups or centralizer lattices exhibit $`n`$-dependent
   global constraints relative to $`\langle \sigma_n \rangle`$.
2. Explore whether the Boyle–Krieger sign-gyration-compatibility-condition
   (SGCC) relations yield a difference in the $`2`$-torsion of the
   abelianization $`\mathrm{Aut}(n^{\mathbb{Z}})^{\mathrm{ab}}`$.

## Reproducing the checks

```sh
uv run --offline python scripts/cellular-automata/10_aut_nonisomorphism.py
```
