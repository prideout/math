---
abstract: >-
  The Jones polynomial is an isotopy invariant of oriented knots in $S^3$
  characterized by its oriented skein relation and the normalization
  $V_{\text{unknot}}(t) = 1$. The Jones Unknot Conjecture asks whether every
  knot with $V_K(t) = 1$ is the unknot. We state the conjecture, recall basic
  examples and properties of $V_K$, and survey known results: the conjecture
  holds for alternating knots via the crossing-number span identity and has been
  verified computationally through $24$ crossings, whereas the analogous
  statement fails for multi-component links and succeeds for reduced Khovanov
  homology. We also record a span lower bound in terms of the order of vanishing
  of $V_K - 1$ at $t = 1$ when $V_K \ne 1$, and briefly explain via a trefoil
  counterexample why the clasped-twist degree bound in Carmi and Cohen's
  proposed proof fails. The conjecture remains open.
---

# The Jones Unknot Conjecture

- [Introduction](#introduction)
- [A gap in a proposed proof](#a-gap-in-a-proposed-proof)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

The Jones polynomial [[1]][ref] assigns to each oriented link $`L \subset S^3`$
a Laurent polynomial $`V_L(t) \in \mathbb{Z}[t^{1/2}, t^{-1/2}]`$ that is
invariant under ambient isotopy. It is uniquely determined by the normalization
$`V_{\text{unknot}}(t) = 1`$ and the oriented skein relation

```math
t^{-1} V_+(t) - t V_-(t) = (t^{1/2} - t^{-1/2}) V_0(t),
```

where $`L_+`$, $`L_-`$, and $`L_0`$ are link diagrams identical outside a small
disk in which they show a positive crossing, a negative crossing, and the
oriented smoothing (reconnecting the strands without crossing, respecting their
directions). For a single-component knot $`K`$, the half-integer powers cancel
and $`V_K(t) \in \mathbb{Z}[t, t^{-1}]`$.

**Jones Unknot Conjecture** [[2]][ref]. *If $`K \subset S^3`$ is an oriented
knot with $`V_K(t) = 1`$, then $`K`$ is the unknot.*

Less formally, the conjecture asks whether the Jones polynomial detects the
unknot: can any knotted circle in $`S^3`$ escape detection by having the same
Jones polynomial as a round circle?

Simple knots are easily distinguished from the unknot. The positive trefoil has
$`V_K(t) = t + t^3 - t^4`$, and the figure-eight knot has
$`V_K(t) = t^{-2} - t^{-1} + 1 - t + t^2`$. Mirroring a knot replaces $`t`$ by
$`t^{-1}`$, so the negative trefoil has $`t^{-1} + t^{-3} - t^{-4}`$ (showing
that $`V_K`$ distinguishes the trefoil from its mirror image), while the
figure-eight polynomial is symmetric. Every knot satisfies $`V_K(1) = 1`$,
$`V_K'(1) = 0`$, and $`V_K(e^{2\pi i/3}) = 1`$ [[1]][ref], [[10]][ref], so
$`1 - V_K(t)`$ is always divisible by $`(1 - t)^2(1 + t + t^2)`$.

The conjecture remains open in general, though several partial results and
contrasts are known:

- **Alternating knots.** The *span* of a Laurent polynomial is its largest
  exponent minus its smallest. For every knot, $`\mathrm{span}\,V_K \le c(K)`$,
  where $`c(K)`$ is the minimum number of crossings in a diagram. Equality
  holds for alternating knots [[3–5]][ref], which have a diagram alternating
  over and under. Since every nontrivial knot has $`c(K) \ge 3`$, this settles
  the conjecture for all alternating knots.
- **Low crossing numbers.** The conjecture has been verified computationally
  for all knots with at most $`24`$ crossings [[8]][ref].
- **Failure for links.** The analogous statement does not hold for
  multi-component links: there exist infinite families of nontrivial links
  whose Jones polynomial equals that of an unlink [[6]][ref].
- **Khovanov homology.** Reduced Khovanov homology categorifies the Jones
  polynomial (recovering $`V_K`$ as a graded Euler characteristic) and does
  detect the unknot [[7]][ref].
- **Order of vanishing at $`t = 1`$.** Whenever $`V_K \ne 1`$, the order of
  vanishing $`m`$ of $`V_K - 1`$ at $`t = 1`$ satisfies
  $`2 \le m < \mathrm{span}\,V_K \le c(K)`$, attained by the trefoil
  ($`1 - V = (1 - t)(1 - t^3)`$, $`m = 2`$, span $`3`$). Adapting a positive
  power-series argument [[10]][ref], [[11]][ref], one also gets
  $`\mathrm{span}\,V_K \ge m + 3`$ for $`m \ge 3`$, and
  $`\mathrm{span}\,V_K \ge m + 6`$ if $`V_K(-1) = 1`$ as well.

## A gap in a proposed proof

A proposed proof [[9]][ref] fails: a trefoil counterexample refutes both its
clasp move and its central degree bound. The argument rests on the two-crossing
skein relation

```math
t^{-2} V_{++} - V_{+-} - V_{-+} + t^2 V_{--} = p^2 V_{00},
```

where $`p = t^{1/2} - t^{-1/2}`$. Any nonempty minimal knot diagram contains
two crossings encountered in alternating order $`u, v, u, v`$ along the knot,
so their double smoothing $`00`$ is again a knot [[9, Lemma 6.4]][ref]. If all
four sign choices at $`u`$ and $`v`$ gave $`V = 1`$, the identity above would
force $`V_{00} = (t^{1/2} + t^{-1/2})^2`$, giving $`V_{00}(1) = 4`$ rather than
$`1`$. To propagate $`V = 1`$ from one sign choice to all four, the preprint
inserts an odd-length twist of $`L`$ crossings between two *clasps* and claims
a bound on the degree in $`p`$ independent of $`L`$
[[9, Theorem 5.6 and Proposition 5.12]][ref].

Testing this construction on the positive trefoil exterior (obtained by
smoothing one crossing to leave the gray Hopf link in [Figure 1](figure1.svg))
exposes two obstructions:

![Three trefoil closures of the clasp construction](figure1.svg)

*Figure 1. The move drawn in [[9, p. 46]][ref] goes from (a) to (b); switching
only the leftmost blue self-crossing in (a) gives (c).*

- **The clasp move.** In [[9, p. 46]][ref], the move drawn from (a) to (b)
  switches all four clasp crossings and reverses the orientation of the blue
  loop, leaving the same link up to isotopy rather than switching a single
  twist crossing as in (c). At $`t = -1`$, diagrams (a) and (b) both evaluate
  to $`20`$, whereas (c) evaluates to $`4`$ (checked independently by a
  [bracket calculation](../../scripts/0005/check_clasps.py)).
- **Failure of the degree bound.** By the skein relation, increasing the signed
  twist sum from $`k - 2`$ to $`k`$ changes the all-positive clasped polynomial
  by $`t^k (t - 1)^2 (P_1 - P_{-1})`$, where $`P_1`$ and $`P_{-1}`$ are the
  Jones polynomials for the positive and negative signs at the base crossing.
  Hence a degree bound independent of $`L`$ holds if and only if
  $`P_1 = P_{-1}`$ already—the crossing-change equality the proof seeks to
  establish. On the trefoil exterior ($`P_1 = t + t^3 - t^4`$, $`P_{-1} = 1`$),
  for every odd $`L \ge 5`$ the unique largest $`p`$-degree among all
  $`2^{L+4}`$ sign choices is $`2L + 11`$, attained in the all-positive state.
  Already $`L = 5`$ gives degree $`21`$ above the claimed threshold
  $`3c(K) + 11 = 20`$, refuting [[9, Proposition 5.12(G2)]][ref].

## References

1. Vaughan F. R. Jones, "A polynomial invariant for knots via von Neumann
   algebras," *Bulletin of the American Mathematical Society* **12**(1) (1985),
   103–111.
2. Vaughan F. R. Jones, "Ten problems," in *Mathematics: Frontiers and
   Perspectives*, American Mathematical Society, Providence, 2000, 79–91.
3. Louis H. Kauffman, "State models and the Jones polynomial," *Topology*
   **26**(3) (1987), 395–407.
4. Kunio Murasugi, "Jones polynomials and classical conjectures in knot theory,"
   *Topology* **26**(2) (1987), 187–194.
5. Morwen B. Thistlethwaite, "A spanning tree expansion of the Jones
   polynomial," *Topology* **26**(3) (1987), 297–309.
6. Shalom Eliahou, Louis H. Kauffman, and Morwen B. Thistlethwaite, "Infinite
   families of links with trivial Jones polynomial," *Topology* **42**(1)
   (2003), 155–169.
7. Peter B. Kronheimer and Tomasz S. Mrowka, "Khovanov homology is an
   unknot-detector," *Publications Mathématiques de l'IHÉS* **113** (2011),
   97–208. [arXiv:1005.4346](https://arxiv.org/abs/1005.4346).
8. Robert E. Tuzun and Adam S. Sikora, "Verification of the Jones unknot
   conjecture up to 24 crossings," *Journal of Knot Theory and Its
   Ramifications* **30**(3) (2021), 2150020.
   [arXiv:2003.06724](https://arxiv.org/abs/2003.06724).
9. Avishy Carmi and Eliahu Cohen, "On trivial Jones–Vassiliev polynomials,"
   preprint (2026), [arXiv:2606.22410v1](https://arxiv.org/abs/2606.22410v1).
   See [Proposition 5.12](https://arxiv.org/pdf/2606.22410v1#page=39) and
   [the clasp move](https://arxiv.org/pdf/2606.22410v1#page=46).
10. Kazuhiro Ichihara, "Purely cosmetic surgeries on knots with low-span Jones
    polynomials," [arXiv:2609.32507](https://arxiv.org/abs/2609.32507) (2026).
11. Kazuhiro Ichihara and Kengo Kishimoto, "Purely cosmetic surgeries on knots
    with low-span Jones polynomials, II,"
    [arXiv:2610.10019](https://arxiv.org/abs/2610.10019) (2026).

[ref]: #references

## Lean formalization

There is no proof but [`lean/Jones.lean`](../../lean/Jones.lean)
formalizes the statement of the open conjecture (`JonesUnknotConjecture`) in
terms of braids up to Markov equivalence and the Kauffman bracket
(`jonesPoly`), along with the algebraic cores of the clasp calculation
(`twist_difference`, `clasp_difference`, `trefoil_difference`,
`crossing_eq_of_bounded`) and the span lower bounds (`span_lower_bound`,
`first_order_bound`, `higher_order_bound`).

```lean
/-- A braid word on `n + 1` strands. -/
abbrev Braid := Σ n : ℕ, List (Fin n × Bool)

/-- The trivial 1-strand braid, whose closure is the unknot. -/
def unknot : Braid := ⟨0, []⟩

/-- A closed braid is a knot (a single component) iff its induced permutation
acts transitively on the strands. -/
def IsKnot (b : Braid) : Prop :=
  ∀ i j : Fin (b.1 + 1), ∃ k : ℕ, (braidPerm b ^ k) i = j

/-- Ambient isotopy of oriented closed braids via Markov's theorem. -/
def MarkovEquiv : Braid → Braid → Prop :=
  Relation.EqvGen MarkovStep

/-- The Jones polynomial `V_K(t)` of a closed braid, expressed in the variable
`A = t⁻¹/⁴` (so `T (-4)` corresponds to `t`). -/
noncomputable def jonesPoly (b : Braid) : ℤ[T;T⁻¹] :=
  (-1 : ℤ[T;T⁻¹]) ^ (braidWrithe b).natAbs *
    T (-3 * braidWrithe b) * kauffmanBracket b

/-- **Jones Unknot Conjecture** (Jones, 2000): Every oriented knot whose Jones
polynomial equals `1` is isotopic to the unknot. -/
def JonesUnknotConjecture : Prop :=
  ∀ b : Braid, IsKnot b → jonesPoly b = 1 → MarkovEquiv b unknot
```
