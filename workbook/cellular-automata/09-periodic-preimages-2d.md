# Attack: Periodic Preimages for Surjective 2D CAs (Problem 9)

- [Verified minimal aperiodic Wang tiles (Jeandel–Rao 11)](#verified-minimal-aperiodic-wang-tiles-jeandelrao-11)
- [Periodic preimage blowup in concrete surjective 2D CAs](#periodic-preimage-blowup-in-concrete-surjective-2d-cas)
- [The Kari XOR-coupling parity obstruction](#the-kari-xor-coupling-parity-obstruction)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)

## Verified minimal aperiodic Wang tiles (Jeandel–Rao 11)

Any potential counterexample to Kari's Problem 9 must embed a nonempty, purely
aperiodic 2D shift of finite type as the fiber $`F^{-1}(y)`$ of a periodic
target $`y`$ inside a **globally surjective** 2D cellular automaton $`F`$.
As a verified benchmark for aperiodic fibers, we encoded the minimal
**Jeandel–Rao 11-Wang-tile set** (Labbé's verified `(E, N, W, S)` table) into
CaDiCaL 1.9.5 (`scripts/cellular-automata/09_periodic_preimages_2d.py`):

- A non-periodic $`10 \times 10`$ patch is `SAT`.
- All $`64`$ periodic $`m \times n`$ tori with $`1 \le m, n \le 8`$ are
  **proved `UNSAT`** in $`0.41\text{ s}`$.

Recall that for *non-surjective* 2D CAs, Salo and Törmä (April 2025) embedded
an aperiodic tiling into a single backward step of Conway's Game of Life,
exhibiting a $`6210 \times 37800`$-periodic configuration with nonempty,
purely aperiodic preimage. The open problem is whether **global surjectivity**
(equivalently, Moore–Myhill pre-injectivity) prevents such fibers.

## Periodic preimage blowup in concrete surjective 2D CAs

Even among simple surjective $`2 \times 2`$-neighborhood binary 2D CAs, a
$`1 \times 1`$-periodic target $`y = 1^{\mathbb{Z}^2}`$ can fail to have a
$`1 \times 1`$-periodic preimage and force strict period blowup. Testing all
$`36`$ tori $`m \times n`$ ($`1 \le m, n \le 6`$) via SAT:

| Surjective 2D CA ($`2 \times 2`$ window over $`\mathbb{F}_2`$) | Tori admitting $`y = 1`$ preimage | Smallest preimage torus | Missing $`1 \times 1`$? |
| :--- | :-: | :-: | :-: |
| `DiagXOR`: $`x_{1,0} \oplus x_{0,1}`$ | $`27 / 36`$ | $`1 \times 2`$ | Yes |
| `BoxXOR`: $`x_{0,0} \oplus x_{1,0} \oplus x_{0,1} \oplus x_{1,1}`$ | $`9 / 36`$ | $`2 \times 2`$ | Yes |
| `L-XOR`: $`x_{0,0} \oplus x_{1,0} \oplus x_{0,1}`$ | $`36 / 36`$ | $`1 \times 1`$ | No |
| `NonlinP`: $`x_{0,0} \oplus x_{1,0} \oplus (x_{0,1} \land x_{1,1})`$ | $`36 / 36`$ | $`1 \times 1`$ | No |
| `Nonlin2`: $`x_{0,0} \oplus (x_{1,0} \land x_{0,1}) \oplus x_{1,1}`$ | $`36 / 36`$ | $`1 \times 1`$ | No |

Notice `BoxXOR` eliminates *every* torus with an odd side length (only even
$`\times`$ even tori survive), forcing a $`2 \times 2`$ lift for
$`y = 1^{\mathbb{Z}^2}`$.

## The Kari XOR-coupling parity obstruction

A natural attempt to build a counterexample to Problem 9 combines an aperiodic
tile set $`T`$ with a Kari direction-field XOR bit layer
$`F(t, b)_z = \bigl(t_z,\; b_z \oplus b_{z + d(t_z)}\bigr)`$ (modified on
tiling errors). Two exact obstructions emerge immediately:

1. **Direct tile preservation fails:** If $`F`$ outputs $`t_z`$ unchanged,
   then a periodic output $`y = (t, \tilde{b})`$ already forces $`t`$ to be
   periodic. Thus any counterexample must *scramble or forget* $`t`$ while
   remaining globally pre-injective (Moore–Myhill).
2. **Closed-loop parity obstruction:** On any closed directed cycle $`C`$ of
   length $`L`$ in the direction field $`d(t)`$, summing mod $`2`$ yields
   $`\sum_{z \in C} (b_z \oplus b_{z + d(z)}) \equiv 0 \pmod 2`$. Hence on any
   torus where $`d(t)`$ closes into an odd cycle, $`y_b = 1^{\mathbb{Z}^2}`$
   has no same-period preimage—and globally, surjectivity forbids finite
   closed loops in $`d(t)`$ on $`\mathbb{Z}^2`$ altogether (every orbit of
   $`d(t)`$ must be infinite, just as in Kari's plane-filling curves).

## Next milestones

1. Design a globally surjective (bipermutative or reversible-coupled) 2D CA
   over a small product alphabet $`T \times \mathbb{F}_2`$ where tile errors
   modify the bit-shift direction *without* breaking pre-injectivity, and test
   via SAT whether the constant fiber $`F^{-1}(0)`$ can force minimal preimage
   periods strictly larger than $`8 \times 8`$.
2. Investigate whether **all surjective 2D linear / group CAs** always admit
   periodic preimages for every periodic target (algebraically reducing the
   linear case to Laurent polynomial ideals over $`\mathbb{F}_p[x^{\pm 1}, y^{\pm 1}]`$).

## Reproducing the checks

```sh
uv run --offline --with python-sat python scripts/cellular-automata/09_periodic_preimages_2d.py
```
