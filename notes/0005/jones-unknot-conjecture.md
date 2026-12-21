# The Jones Unknot Conjecture

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [The clasp move](#the-clasp-move)
- [Failure of the degree bound](#failure-of-the-degree-bound)
- [The first nonzero coefficient](#the-first-nonzero-coefficient)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

The Jones polynomial [1] assigns to each oriented knot $`K \subset S^3`$ a
Laurent polynomial $`V_K(t) \in \mathbb Z[t,t^{-1}]`$. It is unchanged by
isotopy and takes the value $`1`$ on the unknot, a round circle.

**Jones Unknot Conjecture** [2]. If $`V_K(t)=1`$, then $`K`$ is the unknot.

The *span* of a Laurent polynomial is its largest exponent minus its smallest.
For a knot, the span is at most the minimum number $`c(K)`$ of crossings in
a diagram. Equality holds for alternating knots [3–5], which have a diagram
that alternates over and under. This proves the conjecture for them. Tuzun
and Sikora [8] verified it through $`24`$ crossings. Some nontrivial links
share the Jones polynomial of an unlink [6]. Reduced Khovanov homology,
a finer invariant, detects the unknot [7].

**The conjecture remains open.** Carmi and Cohen [9] propose a proof by
inserting a long twist between two clasps. We test their key step on
the trefoil. The diagram drawn after the move has Jones value $`20`$ at
$`t=-1`$. The diagram required by the argument has value $`4`$. We also
show that the claimed degree bound fails for every odd twist length
$`L\ge5`$.

There is a sharp bound in the other direction. If $`V_K\ne1`$, the order of
vanishing of $`V_K-1`$ at $`1`$ is strictly less than the span of $`V_K`$.
For example, the positive trefoil has $`V_K=t+t^3-t^4`$. Its span is three
and $`1-V_K=(1-t)(1-t^3)`$ vanishes to order two. The hypothesis
$`V_K\ne1`$ is essential to the proof.

## Proof sketch

Write $`x=t^{1/2}`$ and $`p=x-x^{-1}`$. At a crossing let $`+`$ and $`-`$
denote the two crossing signs and $`0`$ the *oriented smoothing*, which
reconnects the strands without crossing, respecting their directions.
The Jones skein relation [1] and its two-crossing version [9, (29)] are

```math
t^{-1}V_+-tV_-=pV_0,
```

```math
t^{-2}V_{++}-V_{+-}-V_{-+}+t^2 V_{--}=p^2 V_{00}. \qquad (1)
```

**The last step.** Choose two crossings encountered in the order
$`u,v,u,v`$ along the knot. Such a pair exists in any nonempty minimal
diagram [9, Lemma 6.4]. Smoothing $`u`$ splits the knot in two, and
smoothing $`v`$ joins the pieces back together, so the double smoothing
$`00`$ is again a knot.

If all four sign choices at $`u`$ and $`v`$ gave $`1`$, equation (1) would give
$`V_{00}=(x+x^{-1})^2`$ after canceling $`p^2`$. At $`t=1`$ this gives $`4`$,
yet every knot has value $`1`$ there. This gives an immediate shortcut to the
final contradiction in [9, Theorem 6.8]. The hard step is to pass from one
sign choice to all four.

**The proposed argument.** To propagate $`V=1`$ across crossing changes,
the preprint [9] inserts a long twist with
clasps at each of the two crossings and claims a bound on the degree in $`p`$
independent of the twist length [9, Theorem 5.6 and Proposition 5.12]. With
more twists than this bound, the proof works down from the vanishing high
coefficients to propagate the value $`1`$. The next two sections use the skein
relation to test this construction directly and show why it fails.

## The clasp move

Smooth one crossing of the positive trefoil. This leaves the gray Hopf
link in Figure 1. Add a blue loop with an odd number $`L`$ of twist crossings
between two *clasps*, each consisting of two crossings with a gray strand.
As in [9, Sections 2.2 and 5.1], vary the over and under choices at these
$`L+4`$ crossings while keeping the strands oriented as in (a).

![Three trefoil closures of the clasp construction](figure1.svg)

*Figure 1. The move drawn in [9, p. 46] starts at the all-positive
diagram (a) and ends at (b). Switching just the leftmost blue
self-crossing in (a) gives (c).*

At the upper left clasp crossing the blue loop goes over the gray strand
in (a) and (c), and under it in (b). All four clasp crossings have switched
in (b). Their signs agree with (c) only because the blue arrows have also
reversed. Thus the label on (b) specifies (c) in the original family.
We can distinguish the two links by the skein relation.

Let $`k`$ be the sum of the twist signs. Opposite neighbors cancel in pairs.
Smooth the upper crossing of each clasp. The two lower crossings become
removable curls, leaving an ordinary twist on oppositely directed strands.
Write $`P_k`$ for the Jones polynomial of this knot. One positive crossing
restores the trefoil, while a negative crossing gives the unknot. Thus

```math
P_1=t+t^3-t^4,\qquad P_{-1}=1.
```

For any odd $`k`$, mark one crossing and choose the remaining signs to sum
to $`k-1`$. Smoothing the marked crossing turns all the others into curls.
Thus $`t^{-1}P_k-tP_{k-2}`$ is independent of $`k`$. Subtract consecutive
relations and iterate to get

```math
P_k-P_{k-2}=t^{k-1}(P_1-P_{-1}) \qquad (k\text{ odd}). \qquad (2)
```

If either clasp has opposite signs, it cancels and the loop untwists
from the free end. Otherwise let $`a,b\in\{1,-1\}`$ be the signs of the two
clasps, each repeated twice. Apply (1) to the two upper crossings, holding
the lower signs fixed, and solve for the polynomial $`M_k^{a,b}`$ of this
link. Each of the other three terms has a canceling clasp. Thus

```math
M_k^{a,b}=R_{a,b}+ab\,t^{a+b}p^2 P_k, \qquad (3)
```

where $`R_{a,b}`$ is independent of $`k`$. For positive clasps, use
$`tp^2=(t-1)^2`$ in (2) and (3) to compare (a) and (c). We get

```math
M_3^{+,+}-M_1^{+,+}=t^3(t-1)^2(P_1-P_{-1}).
```

At $`t=-1`$ the difference is $`16`$. An independent
[bracket calculation](../../scripts/0005/check_clasps.py) gives $`20`$,
$`20`$ and $`4`$ for (a), (b) and (c), respectively.

**Other knots.** The same calculation works with any exterior. For
positive clasps the successive differences are
$`t^k(t-1)^2(P_1-P_{-1})`$. If $`P_1\ne P_{-1}`$, their highest exponents grow
without bound as $`k`$ increases. Conversely, if $`P_1=P_{-1}`$, (2) makes
$`P_k`$ constant, so (3) is independent of $`k`$ too. Since a bound on the
degree in $`p=x-x^{-1}`$ also bounds the exponents of $`x`$, the proposed
uniform bound is equivalent to the crossing-change equality the construction
seeks to prove.

## Failure of the degree bound

We now give an explicit counterexample to [9, Proposition 5.12(G2)].
The preprint expands the Jones polynomial of a link uniquely as

```math
V=\sum_{q\ge0}(a_q+xb_q)p^q,\qquad f_q=(a_q,b_q),
```

using $`x^2=px+1`$ and $`x^{-1}=x-p`$ [9, Lemma 3.1]. Fix the exterior
of Figure 1. For the trefoil the threshold is $`3c(K)+11=20`$. For
$`q>20`$, (G2) asserts that if $`f_{q+1}`$ and $`f_{q+2}`$ vanish for all
$`2^{L+4}`$ sign choices, then $`f_q`$ vanishes in the all-positive state.

Take any odd $`L\ge5`$. The largest index with a nonzero coefficient among
all sign choices is $`q=2L+11`$, attained only in the all-positive state.

- In the normalized bracket sum [3], resolving $`n`$ crossings of a
  three-component link gives at most $`n+3`$ circles. Each crossing
  contributes at most two to the absolute $`x`$-exponent, and each circle
  after the first at most one, for a bound of $`3n+2`$. Canceling one clasp
  leaves at most four crossings, and canceling both leaves two. The
  corresponding factors in $`R_{a,b}`$ are $`t^{2a},t^{2b}`$ for one
  cancellation and $`-t^{2(a+b)}`$ for two. Thus the absolute exponents of
  $`x`$ in $`R_{a,b}`$ are at most $`\max(14+4,8+8)=18`$.
- By (2), for $`-L\le k\le L`$ the exponents of $`P_k`$ lie between
  $`1-L`$ and $`L+3`$. Only $`P_L`$ reaches the upper end, with coefficient
  $`-1`$. Thus the second term of (3) has $`x`$-exponents between
  $`-2L-4`$ and $`2L+12`$, reaching the upper end only for positive clasps
  and $`k=L`$.

For $`j>0`$, the leading term of $`x^j`$ in this expansion is $`xp^{j-1}`$,
while $`x^{-j}`$ has degree $`j`$. Thus the all-positive state has
$`f_{2L+11}=(0,-1)`$, proving the claim. Already $`L=5`$ gives $`q=21`$
with both higher coefficients zero for all $`2^9=512`$ choices. This
contradicts (G2), and no fixed increase in the threshold suffices.

We used a single exterior, as allowed in [9, Section 5.1.3]. The same
objection applies if the two gray crossings vary too. When their signs
differ, both $`P_1`$ and $`P_{-1}`$ are unknots, so the second term of (3)
has bounded degree. When both are negative, we get mirrors of the original
family. Mirroring sends $`x`$ to $`x^{-1}`$. The unique highest term
$`-x^{2L+12}`$ now gives degree $`2L+12`$ in the all-negative state.
At this degree the two higher coefficients again vanish for the entire
family, contradicting the all-negative conclusion of (G2).

## The first nonzero coefficient

Theorem 6.8 of [9] aims to find a nonzero coefficient by order $`3c(K)`$
for every nontrivial knot. We can bound the order whenever such a
coefficient exists.

Suppose $`V=V_K\ne1`$. Let $`m`$ be the largest integer for which $`(t-1)^m`$
divides $`V-1`$. Since $`t-1=xp`$, this is also the first positive index
with $`f_m\ne0`$.
We adapt a power-series argument of Ichihara and Kishimoto [11, proof of
Theorem 1.1].

**Theorem.** We have $`2\le m<\mathrm{span}\,V\le c(K)`$. For $`m\ge3`$
the span is at least $`m+3`$, or at least $`m+6`$ if also $`V(-1)=1`$.

*Proof.* Every knot satisfies $`V(1)=1`$, $`V'(1)=0`$ and
$`V(e^{2\pi i/3})=1`$ [10, Sec. 2]. Hence $`m\ge2`$ and $`1-V`$ is divisible by

```math
F=(1-t)^m(1+t+t^2)=(1-t)^{m-1}(1-t^3).
```

If the exponent interval of $`V`$ contains zero, subtracting $`1`$ cannot
increase the span, so $`\mathrm{span}\,V\ge\deg F`$. Otherwise replace
$`t`$ by $`t^{-1}`$ if necessary so the least exponent $`r`$ is positive.
Then $`H=(1-V)/F`$ is a polynomial agreeing with $`1/F`$ through degree
$`r-1`$. Every coefficient of $`1/F`$ is positive by the second expression
for $`F`$. Thus $`\deg H\ge r-1`$, giving

```math
\mathrm{span}\,V=\deg F+\deg H-r\ge\deg F-1=m+1.
```

If $`m\ge3`$, then $`V(i)=\pm1`$ [10, Sec. 2] must equal $`1`$ since
$`(1-i)^3`$ divides $`1-V(i)`$ in $`\mathbb Z[i]`$ but does not divide
$`2`$. Including the extra factor $`1+t^2`$ in $`F`$ improves the bound by
two. The reciprocal still has positive coefficients, since it is now

```math
\frac{1+t}{(1-t)^{m-2}(1-t^3)(1-t^4)}.
```

If also $`V(-1)=1`$, then $`V(e^{\pi i/3})=1`$ by [11, Lemma 2.1]. The new
factors $`(1+t)(1-t+t^2)=1+t^3`$ replace $`1-t^3`$ by $`1-t^6`$ in the
denominator above, improving the bound by another three. $`\square`$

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

## Lean formalization

**Status:** Partial (no `sorry`). [`lean/Jones.lean`](../../lean/Jones.lean)
formalizes the statement of the open conjecture (`JonesUnknotConjecture`) in
terms of braids up to Markov equivalence and the Kauffman bracket
(`jonesPoly`), along with the algebraic cores of the clasp calculation
(`twist_difference`, `clasp_difference`, `trefoil_difference`,
`crossing_eq_of_bounded`) and the span lower bounds (`span_lower_bound`,
`first_order_bound`, `higher_order_bound`).

**Not formalized:** The open conjecture itself; the link between `jonesPoly`
and the clasp diagram's skein recurrences (taken as hypotheses in the algebraic
lemmas); the explicit degree-bound counterexample ($`q = 2L + 11`$) to
Proposition 5.12(G2); and the topological divisibility and crossing-number
inputs needed to apply the span bounds directly to `jonesPoly`.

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
