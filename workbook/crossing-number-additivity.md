# Crossing Number Additivity

- [Problem setup and status](#problem-setup-and-status)
- [Hierarchy of quantitative targets](#hierarchy-of-quantitative-targets)
- [Why existing bounds stall](#why-existing-bounds-stall)
- [Exact and near-additive bounds from KnotInfo](#exact-and-near-additive-bounds-from-knotinfo)
- [Signed-crossing decomposition](#signed-crossing-decomposition)
- [Exhaustive verification up to 12 crossings](#exhaustive-verification-up-to-12-crossings)
- [Audit of Kawauchi's claimed 4D proof and Lean status](#audit-of-kawauchis-claimed-4d-proof-and-lean-status)
- [Angle 1: Pushing the normal-surface constant below 16](#angle-1-pushing-the-normal-surface-constant-below-16)
- [Angle 2: Alternating plus non-alternating via arc index and Turaev genus 1](#angle-2-alternating-plus-non-alternating-via-arc-index-and-turaev-genus-1)
- [Angle 3: Colored Jones diameter, Khovanov width, and quantum-classical mixing](#angle-3-colored-jones-diameter-khovanov-width-and-quantum-classical-mixing)
- [Angle 4: Improving the satellite crossing-number constant](#angle-4-improving-the-satellite-crossing-number-constant)
- [Angle 5: Monotonicity and single-summand extraction](#angle-5-monotonicity-and-single-summand-extraction)
- [Angle 6: Constructing a counterexample](#angle-6-constructing-a-counterexample)
- [Finite verification for composite knots](#finite-verification-for-composite-knots)
- [Summary of angles](#summary-of-angles)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)
- [References](#references)

## Problem setup and status

For an oriented knot $`K \subset S^3`$, let $`c(K)`$ denote its crossing
number, the minimum number of crossings over all planar diagrams of $`K`$.
Juxtaposing minimal diagrams of oriented knots $`K_1, \dots, K_n`$ along a
trivial band gives the elementary upper bound

```math
c(K_1 \# \cdots \# K_n) \le c(K_1) + \cdots + c(K_n).
```

The **Crossing Number Additivity Conjecture** asserts that equality always
holds:

```math
c(K_1 \# K_2) = c(K_1) + c(K_2) \qquad \text{for all knots } K_1, K_2.
```

This is one of the oldest open problems in classical knot theory. Despite more
than a century of work, even the monotonicity inequality
$`c(K_1 \# K_2) \ge \max(c(K_1), c(K_2))`$ remains unproved in general. The
goal of this workbook is to organize concrete attacks for **improving the known
lower bounds** on $`c(K_1 \# \cdots \# K_n)`$—both the universal linear
constant for arbitrary knots and exact or near-additive bounds on broad
structured families—while keeping open the possibility of a counterexample.

### Status as of December 2026

| Regime | Best known bound | Method | Source |
| :----- | :--------------- | :----- | :----- |
| All knots (refereed) | $`c(\#_{i=1}^n K_i) \ge \frac{1}{152}\sum c(K_i)`$ | Handle structure, normal surfaces | Lackenby [1] |
| All knots (preprint) | $`c(\#_{i=1}^n K_i) > \frac{1}{16}\sum c(K_i)`$ | Maximal sphere systems, $`D^2`$-surgery, X-pieces | Qiu–Wang [2] |
| Satellite of companion $`C`$ | $`c(K) \ge 10^{-13}\, c(C)`$ | Essential tori, normal surfaces | Lackenby [3] |
| Alternating knots | $`c(\# K_i) = \sum c(K_i)`$ | Jones polynomial span | Kauffman [4], Murasugi [5], Thistlethwaite [6] |
| Adequate knots | $`c(\# K_i) = \sum c(K_i)`$ | Kauffman bracket and diagonal width $`\kappa`$ | Lickorish–Thistlethwaite [7], Thistlethwaite [8] |
| Torus knots and Seifert–braid-tight knots | $`c(\# K_i) = \sum c(K_i)`$ | $`2g(K) + \beta(K) - 1 \le c(K)`$ | Gruber [9], Diao [10] |
| Adequate $`\#`$ Whitehead double / $`2`$-cable of adequate | $`c(K_1 \# K_2) = c(K_1) + c(K_2)`$ | Colored Jones diameter $`dj_K`$ | Kalfagianni–Lee [11], Kalfagianni–McConkey [12] |
| Negative adequate $`\#`$ positive full-twist braids (incl. $`T(p,q)`$), and classes $`\mathcal{C}_{+-}, \mathcal{C}_{-+}`$ | $`c(\# K_i) = \sum c(K_i)`$ | Signed-crossing decomposition $`c = c_+ + c_-`$ (Kauffman $`+`$ HOMFLY/genus) | [Theorem 1](#signed-crossing-decomposition) (proved here) |
| Prime factors with $`\sum c(K_i)\le14`$ | $`c(\# K_i)=\sum c(K_i)`$ | Kauffman width and exhaustive Jones comparison | [Theorem 3](#finite-verification-for-composite-knots) (proved here) |
| Alternating (any number) $`\#`$ one arc-tight non-alternating knot | $`c(\# A_i \# K_0) = \sum c(A_i) + c(K_0)`$ | Arc index additivity + prime non-alternating bound | [Proposition 1](#proposition-1-arc-index-additivity) (diagram-level argument in [14, §4]) |
| Adequate $`\#`$ knot tight in the extreme-coefficient bound | $`c(A\# K)=c(A)+c(K)`$ | Kauffman width and extreme Jones coefficients | [Proposition 2B](#when-an-extreme-jones-coefficient-forces-an-extra-crossing) |
| Adequate $`\#`$ non-adequate with $`\kappa(K_2) = c(K_2) - 1`$ | $`c(K_1 \# K_2) \ge c(K_1) + c(K_2) - 1`$ (exact if prime adequate diagrams are prime knots) | Kauffman diagonal width $`\kappa`$ | [Proposition 2](#proposition-2-kauffman-diagonal-width) |

**Two important caveats shape the strategy:**

1. **Preprint and refuted claims.** Qiu and Wang's $`1/16`$ bound [2] (posted
   July 2024, revised July 2026) is an arXiv preprint whose nearly tenfold
   improvement over Lackenby's $`1/152`$ [1] makes it the primary target to
   verify, refine, and push further. Separately, Kawauchi [15] (August 2026)
   posted an unrefereed preprint claiming full additivity via spun ribbon
   torus-links and disk-chord diagrams in $`S^4`$. Our direct audit
   ([below](#audit-of-kawauchis-claimed-4d-proof-and-lean-status)) finds
   explicit counterexamples to both Lemma 2.1 and Theorem 1.2 of [15], plus a
   fatal gap in its proof of Theorem 1.4, so full additivity and all
   improvements above $`1/16`$ remain open.
2. **Reasons for genuine skepticism about full additivity.** Two developments
   warn against assuming $`c(K_1 \# K_2) = c(K_1) + c(K_2)`$ without also
   testing for failures:
   - In June 2025, Brittenham and Hermiller [16] disproved the sister
     additivity conjecture for the **unknotting number** (Kirby Problem
     1.69(B)), showing $`u(7_1 \# \overline{7_1}) \le 5 < 6 = u(7_1) + u(\overline{7_1})`$
     and producing arbitrarily large additivity gaps.
   - Malyutin [17] proved that crossing number additivity (as well as the
     satellite crossing number conjecture) contradicts the conjecture that
     almost all prime knots are hyperbolic. Thus either almost all prime knots
     are non-hyperbolic, or crossing number additivity fails at large crossing
     number.

## Hierarchy of quantitative targets

Between the current universal constant $`\gamma = 1/16`$ and full additivity
$`\gamma = 1`$, there are five natural intermediate milestones:

1. **Improved universal linear constant:** Raise $`\gamma`$ in
   $`c(K_1 \# \cdots \# K_n) \ge \gamma \sum_{i=1}^n c(K_i)`$ past $`1/16`$—for
   example to $`1/8`$ or $`1/4`$, or first for binary connected sums ($`n = 2`$
   only, where a single decomposing sphere replaces a tree of $`n - 1`$
   spheres).
2. **Monotonicity:** Prove $`c(K_1 \# K_2) \ge \max\bigl(c(K_1), c(K_2)\bigr)`$
   for all knots (implied by $`\gamma = 1/2`$ for $`n = 2`$, but potentially
   easier because only one summand must be extracted).
3. **Super-monotonicity:** Prove $`c(K_1 \# K_2) \ge c(K_1) + 1`$ (or
   $`c(K_1) + 3`$) for nontrivial $`K_2`$.
4. **Asymptotic additivity:** Prove
   $`\liminf_{c(K_1) + c(K_2) \to \infty} c(K_1 \# K_2) / (c(K_1) + c(K_2)) = 1`$
   (or determine the true infimum of this ratio).
5. **One-summand-fixed additivity:** Prove $`c(A \# K) = c(A) + c(K)`$ whenever
   $`A`$ is alternating (or even just the trefoil $`3_1`$) and $`K`$ is an
   arbitrary knot. Even $`c(3_1 \# K) = c(K) + 3`$ is open in general.

## Why existing bounds stall

Every known lower bound on $`c(K_1 \# \cdots \# K_n)`$ comes from one of two
paradigms, and each hits a structural ceiling.

### 1. The 3-manifold / normal-surface paradigm

Lackenby [1] and Qiu–Wang [2] work directly on a minimal diagram $`D`$ of
$`K = K_1 \# \cdots \# K_n`$. From $`D`$ they build a handle structure $`H_D`$
on the knot exterior (or on the pair $`(S^3, K)`$), isotope a maximal system of
essential decomposing $`2`$-spheres into normal form with respect to $`H_D`$,
simplify the sphere system via $`D^2`$-surgery and parallel-sheet compression,
and project the cut-and-reglued pieces back to $`S^2`$ to obtain valid diagrams
of the summands $`K_1, \dots, K_n`$.

The strength of this paradigm is **universality**: it uses no polynomial or
homological invariant of $`K_i`$ and applies to every knot. Its weakness is
**local crossing multiplication**: when normal disks of the decomposing spheres
pass through the handles around a crossing of $`D`$, cutting and regluing the
strand projections can create multiple new crossings per original crossing of
$`D`$. Worst-case per-crossing accounting gives $`\sum c(K_i) < N\, c(D)`$ with
$`N = 152`$ in [1] and $`N = 16`$ in [2]. Getting $`N`$ below $`16`$—let alone
to $`2`$ or $`1`$—requires either much tighter global charging across the
diagram or a way to isotope the decomposing sphere so that its projection
introduces no quadratic self-intersections.

### 2. The additive-invariant paradigm

Suppose an invariant $`I(K)`$ is additive (or shifted-additive, like
$`\beta(K) - 1`$ or $`\alpha(K) - 2`$) under connected sum and satisfies
$`I(K) \le c(K)`$. Then automatically

```math
c(K_1 \# \cdots \# K_n) \ge \sum_{i=1}^n I(K_i).
```

This yields exact additivity ($`\gamma = 1`$) whenever every summand satisfies
$`I(K_i) = c(K_i)`$. However, **no classical additive invariant can give a
universal constant $`\gamma > 0`$,** because each one vanishes asymptotically
relative to $`c(K)`$ on explicit prime families:

- **Jones span $`\mathrm{span}\, V_K`$ and arc index $`\alpha(K)`$:** For the
  $`(p, p+1)`$-torus knot $`T(p, p+1)`$ ($`p \ge 2`$), we have
  $`c(T(p, p+1)) = (p - 1)(p + 1) = p^2 - 1`$, while
  $`\mathrm{span}\, V_{T(p, p+1)} = 2p - 1`$ and
  $`\alpha(T(p, p+1)) = 2p + 1`$ (since $`\alpha(T(p, q)) = p + q`$ [14]).
  Hence both ratios $`\mathrm{span}\, V_K / c(K)`$ and $`\alpha(K) / c(K)`$ are
  $`\Theta(1/p) \to 0`$.
- **Seifert–braid bound $`2g(K) + \beta(K) - 1`$:** Let $`K_q = C_{1, q}(3_1)`$
  be the $`(1, q)`$-cable of the trefoil (winding number $`q`$, framing $`1`$).
  By Schubert's genus formula $`g(K_q) = q\, g(3_1) = q`$, and taking $`q`$
  parallel strands of a $`2`$-braid for $`3_1`$ gives $`\beta(K_q) \le 2q`$.
  Meanwhile, Kalfagianni and McConkey [12] proved
  $`c(C_{p, q}(K)) \ge q^2 c(K)`$ for every adequate knot $`K`$, so
  $`c(K_q) \ge 3q^2`$. Thus
  $`(2g(K_q) + \beta(K_q) - 1) / c(K_q) \le (4q - 1) / (3q^2) \to 0`$.
- **Mixed-class blindness (partially overcome by Theorem 1):** When $`K_1`$ and
  $`K_2`$ belong to different tight classes—such as the non-fibered alternating
  knot $`5_2`$ ($`\kappa = 5`$, $`2g + \beta - 1 = 4`$) and the torus knot
  $`8_{19} = T(3, 4)`$ ($`\kappa = 7`$, $`2g + \beta - 1 = 8`$)—no single
  classical invariant certifies both summands at once. [Theorem 1](#signed-crossing-decomposition)
  breaks this barrier whenever the two summands have **opposite** crossing-sign
  profiles (proving $`c(\overline{5_2} \# T(p, q)) = 5 + (p - 1)q`$ for all
  $`2 \le p < q`$), while same-sign pairs like $`5_2 \# 8_{19}`$ require
  different tools (settled below by [Theorem 2](#exhaustive-verification-up-to-12-crossings)).

## Exact and near-additive bounds from KnotInfo

We record two clean deductions from known diagram bounds—using the arc index
and the two-variable Kauffman polynomial—and summarize our empirical census of
all $`12{,}965`$ nontrivial prime knots with $`c \le 13`$ in KnotInfo [21].

### Proposition 1 (Arc-index additivity)

Let $`\alpha(K)`$ be the arc index of $`K`$. By Cromwell [13],
$`\alpha(K_1 \# K_2) = \alpha(K_1) + \alpha(K_2) - 2`$. By Bae and Park [18],
$`\alpha(A) = c(A) + 2`$ for every prime alternating knot $`A`$. By Jin and
Park [14], $`\alpha(K) \le c(K)`$ for every prime non-alternating knot $`K`$;
call $`K`$ **arc-tight** if $`\alpha(K) = c(K)`$, and set
$`\delta_\alpha(K) := c(K) - \alpha(K) \ge 0`$.

**Proposition 1.** *Let $`A_1,\dots,A_k`$ be prime alternating knots
and let $`K_0`$ be any prime non-alternating knot. Then*

```math
c(A_1 \# \cdots \# A_k \# K_0) \ge \sum_{i=1}^k c(A_i) + \alpha(K_0)
  = \sum_{i=1}^k c(A_i) + c(K_0) - \delta_\alpha(K_0).
```

*In particular, if $`K_0`$ is arc-tight ($`\alpha(K_0) = c(K_0)`$), then exact
additivity holds:*

```math
c(A_1 \# \cdots \# A_k \# K_0) = \sum_{i=1}^k c(A_i) + c(K_0).
```

*Moreover, for any two arc-tight prime non-alternating knots $`K_1, K_2`$, we
have $`c(K_1 \# K_2) \ge c(K_1) + c(K_2) - 2`$ (and for $`b`$ non-alternating
summands in one prime diagram, the loss is at most $`2(b - 1) + \sum \delta_\alpha`$).*

*Proof.* Let $`D`$ be a minimal diagram of $`K = A_1 \# \cdots \# A_k \# K_0`$,
and decompose $`D = E_1 \# \cdots \# E_r`$ maximally into prime reduced
diagrams $`E_j`$. Because $`D`$ is minimal, each $`E_j`$ represents a
nontrivial knot $`L_j`$, and by unique prime factorization of knots the factors
$`\{A_1, \dots, A_k, K_0\}`$ partition into nonempty subsets $`S_1, \dots, S_r`$
with $`L_j = \#_{J \in S_j} J`$.

- If $`K_0 \notin S_j`$, then $`L_j`$ is a connected sum of alternating knots,
  so $`c(E_j) \ge c(L_j) = \sum_{A \in S_j} c(A)`$ by [4], [5], [6].
- Let $`S_{j_0}`$ be the unique block containing $`K_0`$. If $`S_{j_0} = \{K_0\}`$,
  then $`c(E_{j_0}) \ge c(K_0)`$. Otherwise $`|S_{j_0}| \ge 2`$, so $`E_{j_0}`$
  is a prime reduced diagram of a composite knot. By Menasco's theorem [19], a
  prime reduced alternating diagram always represents a prime knot; hence
  $`E_{j_0}`$ must be non-alternating. Applying the diagram bound
  $`\alpha(E_{j_0}) \le c(E_{j_0})`$ together with Cromwell's formula [13] and
  $`\alpha(A) - 2 = c(A)`$ [18] gives

```math
c(E_{j_0}) \ge \alpha(L_{j_0})
  = 2 + \sum_{J \in S_{j_0}} \bigl(\alpha(J) - 2\bigr)
  = \sum_{A \in S_{j_0} \setminus \{K_0\}} c(A) + \alpha(K_0).
```

Summing $`c(E_j)`$ over $`j = 1, \dots, r`$ gives the claimed inequality. For
two non-alternating prime knots $`K_1, K_2`$, either $`D`$ splits (giving exact
additivity) or $`D`$ is prime non-alternating, giving
$`c(D) \ge \alpha(K_1 \# K_2) = \alpha(K_1) + \alpha(K_2) - 2`$. $`\square`$

**Scope of the arc-index bound.** Theorem 5 of [14] is stated for prime
link types. Its proof in §4 gives the diagram version used above for
a crossing-minimal diagram with prime non-alternating projection. The
primeness assumption in Proposition 8 and in the three cases of §4
excludes a circle cutting the projection into two parts with crossings
on both sides. The knot-spoke contractions preserve the represented
link, and each of the three cases obtains a wheel with $`c(D)`$ spokes.
The exceptional configurations excluded by minimality in Figures 21
and 25 use a reduction of the crossing count of the same link. Every
$`E_j`$ above is itself crossing-minimal since replacing it by a smaller
diagram would reduce $`c(D)`$.

### Proposition 2 (Kauffman diagonal width)

Write the two-variable Kauffman polynomial as
$`F_K(a, z) = \sum_{r, s} u_{r, s}\, a^r z^s`$ and define

```math
M_+(K) := \max \{ r + s : u_{r, s} \ne 0 \}, \qquad
M_-(K) := \max \{ -r + s : u_{r, s} \ne 0 \}, \qquad
\kappa(K) := \frac{M_+(K) + M_-(K)}{2}.
```

Because $`F_{K_1 \# K_2}(a, z) = F_{K_1}(a, z)\, F_{K_2}(a, z)`$ in the
integral domain $`\mathbb{Z}[a^{\pm 1}, z^{\pm 1}]`$, the extremes $`M_+`$,
$`M_-`$, and therefore $`\kappa`$ are **strictly additive** under connected
sum. In KnotInfo's normalization (where the right-handed trefoil $`3_1`$ has
$`w = +3`$, $`M_+ = 0`$, and $`M_- = 6`$), Thistlethwaite [8] proved that every
diagram $`D`$ of $`K`$ with $`c_+(D)`$ positive and $`c_-(D)`$ negative
crossings satisfies

```math
M_-(K) \le c(D) + w(D) = 2 c_+(D), \qquad
M_+(K) \le c(D) - w(D) = 2 c_-(D),
```

with equality in the first iff $`D`$ is $`B`$-adequate and in the second iff
$`D`$ is $`A`$-adequate (up to convention swap). Summing gives
$`\kappa(K) \le c(K)`$, with equality on $`D`$ **if and only if $`D`$ is
adequate** [7], [8].

**Proposition 2.** *For any knots $`K_1, \dots, K_n`$ (prime or composite),
$`c(K_1 \# \cdots \# K_n) \ge \sum_{i=1}^n \kappa(K_i)`$. In particular, if
$`K_1`$ is adequate ($`\kappa(K_1) = c(K_1)`$) and $`K_2`$ is non-adequate with
$`\kappa(K_2) = c(K_2) - 1`$, then*

```math
c(K_1) + c(K_2) - 1 \le c(K_1 \# K_2) \le c(K_1) + c(K_2),
```

*and equality $`c(K_1 \# K_2) = c(K_1) + c(K_2)`$ holds unless some composite
sub-summand of $`K_1 \# K_2`$ admits a **prime adequate diagram** $`E`$ with
$`c(E) \le c(K_1) + c(K_2) - 1`$ and
$`g_T(E) \le c(K_1) + c(K_2) - 1 - \mathrm{span}\, V_{K_1 \# K_2}`$. When
$`K_1`$ and $`K_2`$ are both prime, $`E`$ must represent $`K_1 \# K_2`$ itself,
with $`c(E) = c(K_1) + c(K_2) - 1`$ and
$`g_T(E) = c(E) - \mathrm{span}\, V_{K_1 \# K_2}`$.*

*Proof.* The lower bound follows from additivity of $`\kappa`$ and
$`\kappa \le c`$ [8]. Suppose $`c(K_1 \# K_2) = c(K_1) + c(K_2) - 1`$, and let
$`D`$ be a minimal diagram of $`K_1 \# K_2`$. Then $`\kappa(D) = c(D)`$, so
$`D`$ is adequate [8], with $`g_T(D) = c(D) - \mathrm{span}\, V_{K_1 \# K_2}`$
[25]. Decompose $`D = E_1 \# \cdots \# E_r`$ maximally into prime diagrams;
each $`E_j`$ is prime and adequate, and $`g_T(D) = \sum_{j=1}^r g_T(E_j)`$. If
every $`E_j`$ represented a prime knot, then by unique prime factorization
every prime factor of $`K_2`$ would be adequate, making $`K_2`$ adequate—a
contradiction. Hence some $`E_j`$ is a prime adequate diagram of a composite
sub-summand of $`K_1 \# K_2`$, with $`c(E_j) \le c(D)`$ and
$`g_T(E_j) \le g_T(D)`$. When $`K_1`$ and $`K_2`$ are prime, the only
composite sub-summand is $`K_1 \# K_2`$ itself, forcing $`r = 1`$ and
$`E_1 = D`$. $`\square`$

### When an extreme Jones coefficient forces an extra crossing

Let $`u(K)`$ count the ends of $`V_K`$ where the extreme coefficient has
absolute value greater than one, so $`0\le u(K)\le 2`$.

**Proposition 2B.** *Every knot satisfies $`c(K)\ge\kappa(K)+u(K)`$.
In particular, if $`c(K)=\kappa(K)+u(K)`$, then $`c(A\#K)=c(A)+c(K)`$
for every adequate knot $`A`$.*

*Proof.* In the Kauffman polynomial of a knot every monomial $`a^r z^s`$
has $`r+s`$ even. Indeed, for the regular-isotopy polynomial the substitution
$`(a,z)\mapsto(-a,-z)`$ gives a factor $`(-1)^{c(D)}`$ by the skein relation.
Both smoothings have one fewer crossing and both curl multipliers change sign.
The writhe normalization cancels this factor since $`w(D)\equiv c(D)\pmod 2`$.
Thus both diagonal bounds $`M_-/2`$ and $`M_+/2`$ are integers.

Equality in each signed bound holds precisely for adequacy of the
corresponding state, which forces its extreme Jones coefficient to be
$`\pm1`$ by the bracket state sum [7, 8]. Each nonunit extreme therefore
forces a gap of at least one in a different signed bound. Adding gives
the inequality. For adequate $`A`$ both Jones extremes are units, so
multiplicativity gives $`u(A\#K)=u(K)`$, while the Kauffman widths add and
$`\kappa(A)=c(A)`$. Juxtaposing minimal diagrams gives the matching upper
bound. $`\square`$

The same proof gives additivity for sums of knots tight in this bound
whose nonunit extremes occur at disjoint ends. For example, two knots
with a gap of one and a single nonunit extreme add whenever their
nonunit extremes are at opposite ends. Mirroring either factor
interchanges its two ends.

For example, $`9_{46}`$ has width $`8`$ and one nonunit extreme, so it adds
with every adequate knot. The same holds for $`11n_{95}`$, which has width
$`9`$ and both extreme coefficients of magnitude two. The bound gives
$`10`$ for $`11n_{118}`$, whose Jones polynomial has just one nonunit
extreme. These values can be read directly from the KnotInfo vectors [21].

**Leading $`z`$-coefficient check (resolved negatively at $`c = 13`$):** Earlier
we asked whether the product shape $`(a + a^{-1})^2 = a^2 + 2 + a^{-2}`$ in
the leading $`z`$-coefficient of $`F_{K_1 \# K_2}`$ could obstruct a prime
Kauffman-tight diagram. Checking KnotInfo via `check_bounds.py` shows that
while no Kauffman-tight prime knot with $`c \le 12`$ has $`a`$-span exceeding
$`2`$ in its leading $`z`$-coefficient, at $`c = 13`$ exactly **30**
Kauffman-tight prime knots (starting with $`13n_{3870}`$) have leading
$`z`$-coefficient $`a^j(a + a^{-1})^2`$, and $`4`$ more have shape
$`(1, 0, 3, 0, 2)`$. Thus leading $`z`$-coefficient shape alone does not
obstruct primeness for $`c \ge 13`$.

### Empirical census on KnotInfo ($`c \le 13`$)

The script [`check_bounds.py`](../scripts/crossing-number-additivity/check_bounds.py)
verifies all bounds across all $`12{,}965`$ nontrivial prime knots with
$`c \le 13`$ in KnotInfo [21] ($`6{,}729`$ alternating knots, all confirmed to
satisfy $`\kappa = c`$, $`\deg_z F = c - 1`$, $`\alpha = c + 2`$, and for
$`c \le 12`$, $`\mathrm{span}\, V = c`$; plus $`6{,}236`$ non-alternating
knots):

| Metric on non-alternating prime knots | 8 | 9 | 10 | 11 | 12 | 13 | Total |
| :------------------------------------ | -: | -: | -: | -: | -: | -: | ----: |
| Nonalternating prime knots | 3 | 8 | 42 | 185 | 888 | 5110 | 6236 |
| Adequate ($`\kappa = c`$) | 0 | 0 | 3 | 15 | 78 | 519 | 615 |
| Kauffman diagonal gap 1 ($`\kappa = c - 1`$) | 3 | 8 | 39 | 168 | 781 | 4222 | 5221 |
| Kauffman-tight ($`\deg_z F = c - 2`$) | 3 | 8 | 41 | 175 | 817 | 4433 | 5477 |
| Arc-tight ($`\alpha = c`$) | 2 | 6 | 32 | 135 | 627 | 3250 | 4052 |
| — of which non-adequate | 2 | 6 | 29 | 120 | 549 | 2733 | 3439 |
| Seifert–braid-tight ($`2g + \beta - 1 = c`$, $`c \le 12`$) | 1 | 2 | 4 | 29 | 94 | — | 130 |
| — of which non-adequate | 1 | 2 | 3 | 27 | 80 | — | 113 |
| Signed-crossing class $`\mathcal{C}_{+-}`$ ($`c \le 12`$) | 1 | 2 | 4 | 30 | 83 | — | 120 |
| Signed-crossing class $`\mathcal{C}_{-+}`$ ($`c \le 12`$) | 0 | 0 | 3 | 6 | 57 | — | 66 |
| Union $`\mathcal{C}_{+-} \cup \mathcal{C}_{-+}`$ ($`c \le 12`$) | 1 | 2 | 6 | 34 | 126 | — | 169 |
| Adequate or arc-tight ($`A \# K_0`$ exact via Prop. 1) | 2 | 6 | 32 | 135 | 627 | 3252 | 4054 |

Additional verified facts from `check_bounds.py`:

- **Worst ratios ($`c \le 13`$):** $`\min \kappa / c = 10/13 \approx 0.769`$ at
  $`13n_{3960}`$, $`\min \alpha / c = 9/12 = 0.75`$ at $`12n_{242}`$, and for
  $`c \le 12`$, $`\min (2g + \beta - 1) / c = 6/11 \approx 0.545`$ at
  $`11n_{139}`$ and $`\min \mathrm{span}\, V / c = 4/11 \approx 0.364`$ at
  $`11n_{19}`$ (lifted to $`5/11 \approx 0.455`$ by reduced Khovanov width
  $`w_{\mathrm{Kh}}^{\mathrm{red}} - 1`$, which improves $`\mathrm{span}\, V`$
  on $`272`$ of $`2{,}977`$ knots with $`c \le 12`$).
- **Two crisp negative checks ($`c \le 12`$):** Over all $`2{,}977`$ prime
  knots with $`c \le 12`$, reduced Khovanov homology width over $`\mathbb{F}_2`$
  **never** strictly exceeds width over $`\mathbb{Q}`$ (`0` cases), and the
  hyperbolic volume bound $`2 + \mathrm{vol}(K) / v_{\mathrm{oct}}`$ **never**
  exceeds $`\kappa(K)`$ (`0` cases).
- **Strong $`g_T = 1`$ concentration:** Out of the $`1{,}030`$ non-adequate
  prime knots with $`c \le 12`$, exactly **788 (76.5%)** satisfy both
  $`\kappa(K) = c(K) - 1`$ and $`\mathrm{span}\, V_K = c(K) - 2`$.

## Signed-crossing decomposition

A fresh way to break the "mixed-class blindness" of classical invariants is to
bound the numbers of **positive** and **negative** crossings $`c_+(D)`$ and
$`c_-(D)`$ separately on the **same** diagram $`D`$ ($`c(D) = c_+(D) + c_-(D)`$,
$`w(D) = c_+(D) - c_-(D)`$), and then combine **different** strictly additive
invariants on the two sides.

Let $`e_{\min}(K) := \min\deg_v P_K(v, z)`$ and
$`e_{\max}(K) := \max\deg_v P_K(v, z)`$ denote the extreme $`v`$-degrees of the
HOMFLY-PT polynomial $`P_K(v, z)`$ in KnotInfo's convention (where the
right-handed trefoil $`3_1`$ has $`e_{\min} = 2, e_{\max} = 4`$, $`\tau = +1`$,
and Rasmussen invariant $`s_{\mathrm{Ras}} = +2`$). Let $`j_{\min}(K)`$ and
$`j_{\max}(K)`$ be the extreme $`t`$-degrees of $`V_K(t)`$ ($`1`$ and $`4`$ for
$`3_1`$).

**Theorem 1 (Signed-crossing decomposition).** *For every diagram $`D`$ of any
oriented knot $`K`$, the numbers $`c_+(D)`$ and $`c_-(D)`$ of positive and
negative crossings satisfy*

```math
c_+(D) \ge \max\!\left(
  \frac{M_-(K)}{2},\;
  g(K) + \frac{e_{\max}(K)}{2},\;
  g(K) + \tau(K),\;
  g(K) + \frac{s_{\mathrm{Ras}}(K)}{2},\;
  \frac{2}{3}\bigl(j_{\max}(K) + w_{\mathrm{Kh}}^{\mathrm{red}}(K) - 1\bigr)
\right),
```

```math
c_-(D) \ge \max\!\left(
  \frac{M_+(K)}{2},\;
  g(K) - \frac{e_{\min}(K)}{2},\;
  g(K) - \tau(K),\;
  g(K) - \frac{s_{\mathrm{Ras}}(K)}{2},\;
  \frac{2}{3}\bigl(-j_{\min}(K) + w_{\mathrm{Kh}}^{\mathrm{red}}(K) - 1\bigr)
\right).
```

*Every single expression inside both maxima is **strictly additive** under
connected sum. Consequently, for any knots $`K_1, \dots, K_n`$,*

```math
c(K_1 \# \cdots \# K_n) \ge
  \max_{a \in \mathcal{F}_+} \sum_{i=1}^n a(K_i)
  \;+\;
  \max_{b \in \mathcal{F}_-} \sum_{i=1}^n b(K_i),
```

*where $`\mathcal{F}_+`$ and $`\mathcal{F}_-`$ are the five additive
functionals listed above (and may also include the colored Jones slopes
$`\frac{1}{2} s_+(K)`$ and $`-\frac{1}{2} s_-(K)`$ [11]).*

*Proof.* Let $`D`$ have $`c = c_+ + c_-`$ crossings, writhe $`w = c_+ - c_-`$,
$`s`$ Seifert circles, and $`s_A, s_B`$ Kauffman state circles.

1. *Kauffman bounds:* By Thistlethwaite [8], $`M_-(K) \le c + w = 2 c_+`$ and
   $`M_+(K) \le c - w = 2 c_-`$.
2. *HOMFLY-PT $`+`$ Seifert genus:* By Morton [30],
   $`w - (s - 1) \le e_{\min}(K) \le e_{\max}(K) \le w + (s - 1)`$. By
   Seifert's algorithm, $`s - 1 \le c - 2g(K) = c_+ + c_- - 2g(K)`$.
   Substituting gives $`e_{\max}(K) \le (c_+ - c_-) + (c_+ + c_- - 2g) = 2c_+ - 2g`$,
   so $`c_+ \ge g + e_{\max}/2`$; and similarly
   $`e_{\min}(K) \ge -2c_- + 2g`$, so $`c_- \ge g - e_{\min}/2`$.
3. *Slice–Bennequin ($`\tau`$ and $`s_{\mathrm{Ras}}`$):* For any diagram
   $`D`$, the slice–Bennequin inequality for Ozsváth–Szabó's $`\tau`$ and
   Rasmussen's $`s_{\mathrm{Ras}}`$ gives
   $`w - s + 1 \le 2\tau(K)`$ and $`-w - s + 1 \le -2\tau(K)`$ (and the same
   with $`s_{\mathrm{Ras}}(K)`$ in place of $`2\tau(K)`$). Combining with
   $`s - 1 \le c_+ + c_- - 2g(K)`$ yields $`c_- \ge g - \tau`$ and
   $`c_+ \ge g + \tau`$ (and likewise for $`s_{\mathrm{Ras}}/2`$).
4. *Jones extreme degrees $`+`$ Khovanov width:* From the Kauffman bracket
   degree bounds, $`4 j_{\max}(K) \le c + 2 s_B - 2 + 3w`$ and
   $`-4 j_{\min}(K) \le c + 2 s_A - 2 - 3w`$. Since
   $`s_A + s_B = c + 2 - 2 g_T(D)`$ [22] and $`s_A, s_B \ge 1`$, we have
   $`s_B \le c + 1 - 2 g_T(D)`$, so
   $`4 j_{\max}(K) \le 3c + 3w - 4 g_T(D) = 6 c_+ - 4 g_T(D)`$. Using
   $`g_T(D) \ge g_T(K) \ge w_{\mathrm{Kh}}^{\mathrm{red}}(K) - 1`$ [23] gives
   $`c_+ \ge \frac{2}{3}(j_{\max} + w_{\mathrm{Kh}}^{\mathrm{red}} - 1)`$, and
   symmetrically for $`c_-`$.

Every functional in $`\mathcal{F}_\pm`$ is strictly additive under connected
sum (by multiplicativity of $`F_K`$, $`P_K`$, $`V_K`$, Künneth for
$`\widetilde{\mathrm{Kh}}(\cdot; \mathbb{Q})`$, Schubert's genus additivity,
and concordance homomorphism properties of $`\tau`$ and $`s_{\mathrm{Ras}}`$).
Summing $`c_+ + c_- = c`$ completes the proof. $`\square`$

### Two new exact additivity classes: $`\mathcal{C}_{+-}`$ and $`\mathcal{C}_{-+}`$

Selecting $`g + e_{\max}/2`$ on $`c_+`$ and $`M_+/2`$ on $`c_-`$ (or the mirror
pair) defines two classes of knots that are **closed under arbitrary connected
sums with exact crossing number additivity**:

```math
\mathcal{C}_{+-} := \left\{ K : g(K) + \frac{e_{\max}(K)}{2} + \frac{M_+(K)}{2} = c(K) \right\},
\qquad
\mathcal{C}_{-+} := \left\{ K : \frac{M_-(K)}{2} + g(K) - \frac{e_{\min}(K)}{2} = c(K) \right\}.
```

**Corollary 1A (Negative adequate $`\#`$ positive full-twist braids).** *Let
$`N_1, \dots, N_a`$ be arbitrary **negative adequate knots** (including every
negative alternating knot, fibered or non-fibered), and let $`B_1, \dots, B_b`$
be arbitrary **positive braid knots containing a full twist $`\Delta_p^2`$**
(in particular, all positive torus knots $`T(p, q)`$ with $`2 \le p < q`$).
Then every $`N_i`$ and every $`B_j`$ lies in $`\mathcal{C}_{+-}`$, and hence*

```math
c\bigl(N_1 \# \cdots \# N_a \# B_1 \# \cdots \# B_b\bigr)
  = \sum_{i=1}^a c(N_i) + \sum_{j=1}^b c(B_j).
```

*Symmetrically, arbitrary sums of positive adequate knots and negative
full-twist braids lie in $`\mathcal{C}_{-+}`$ and satisfy exact additivity.*

*Proof.* For any negative adequate knot $`N`$, its minimal adequate diagram has
$`c_+ = 0`$ and $`c_- = c(N)`$, so $`M_+(N)/2 = c(N)`$ [8]. Because $`N`$ is
the mirror of a positive knot, Cromwell's theorem [29] gives
$`e_{\max}(N) = -2g(N)`$, hence $`g(N) + e_{\max}(N)/2 = 0`$. Thus
$`N \in \mathcal{C}_{+-}`$.

For a positive $`p`$-braid knot $`B = \widehat{\beta}`$ of length $`w`$
containing a full twist $`\Delta_p^2`$: (i) every crossing of the closed
positive braid joins two distinct concentric Seifert circles in the all-$`A`$
(oriented) smoothing, so the diagram is $`A`$-adequate with $`c_- = 0`$,
giving $`M_+(B) = 0`$ [8]; (ii) the Seifert surface from the positive diagram
is minimal genus, so $`2g(B) = w - p + 1`$ [29]; (iii) by Franks and Williams
[31], the presence of $`\Delta_p^2`$ forces $`e_{\max}(B) = w + p - 1`$.
Hence $`g(B) + e_{\max}(B)/2 = w \ge c(B)`$, so $`c(B) = w`$ and
$`B \in \mathcal{C}_{+-}`$. Applying Theorem 1 finishes the proof. $`\square`$

**Corollary 1B (Empirical reach on KnotInfo, $`c \le 12`$):** Confirmed by
[`check_bounds.py`](../scripts/crossing-number-additivity/check_bounds.py) with
**zero violations** across all $`2{,}977`$ prime knots with $`c \le 12`$ (and
confirming Cromwell's $`e_{\min} = 2g`$ on all $`246/246`$ positive knots and
membership in $`\mathcal{C}_{+-}`$ on all $`17/17`$ positive braids):

- **Alternating knots:** Out of $`1{,}851`$ alternating prime knots with
  $`c \le 12`$, **992** lie in $`\mathcal{C}_{+-}`$, **1,386** lie in
  $`\mathcal{C}_{-+}`$, **1,736 (93.8%)** lie in at least one (so at
  least one mirror image adds strictly with **every** positive torus knot
  $`T(p, q)`$—including $`\overline{5_2} \# T(p, q)`$ for all $`2 \le p < q`$,
  and mixed-sign knots like $`4_1`$!), and **642 (34.7%)** lie in both.
- **Brand-new exact non-adequate knots:** Four non-alternating prime knots
  with $`c \le 12`$—**$`11n_{64}`$** ($`c_+ \ge 7, c_- \ge 4`$),
  **$`11n_{155}`$** ($`c_+ \ge 6, c_- \ge 5`$), **$`12n_{47}`$**
  ($`c_+ \ge 6, c_- \ge 6`$), and **$`12n_{844}`$** ($`c_+ \ge 6, c_- \ge 6`$)—are
  **neither adequate nor Seifert–braid-tight**, yet lie in
  $`\mathcal{C}_{+-} \cup \mathcal{C}_{-+}`$. Thus Theorem 1 certifies their
  crossing numbers and proves exact additivity for all iterated connected sums
  within $`\mathcal{C}_{+-}`$ (e.g., $`11n_{64} \# 11n_{155} \# 12n_{47} \# \overline{5_2} \# T(p, q)`$).

## Exhaustive verification up to 12 crossings

To settle the remaining small benchmarks (such as $`3_1 \# 9_{42}`$,
$`3_1 \# 9_{46}`$, and the same-chirality pair $`5_2 \# 8_{19}`$), we attack
Ozawa's primeness problem for adequate diagrams directly up to $`12`$
crossings.

**Theorem 2 (Computer-assisted).** *Every prime, reduced, adequate knot diagram
with at most $`12`$ crossings represents a **prime** knot. Moreover, every
non-alternating prime adequate knot diagram with at most $`12`$ crossings has
Turaev genus $`g_T(D) = 1`$; none exists with $`g_T(D) \ge 2`$.*

*Proof and verification.* Let $`G`$ be any prime, reduced, single-component
$`4`$-regular plane graph (prime knot shadow) on $`c \le 12`$ vertices.
Assigning alternating crossings to $`G`$ produces a prime reduced alternating
diagram, which represents a prime alternating knot of crossing number $`c`$ by
Menasco [19] and [4], [5], [6]. By Menasco and Thistlethwaite's proof of Tait's
flyping conjecture [35], $`G`$ is related (up to sphere homeomorphism) by a
finite sequence of flypes to the tabulated alternating diagram of that knot in
KnotInfo [21].

The script
[`check_adequate_prime.py`](../scripts/crossing-number-additivity/check_adequate_prime.py)
computes the complete flype-closure of all tabulated prime alternating knot
diagrams for $`3 \le c \le 12`$, verifies every shadow count term-for-term
against OEIS A264759 [36], tests all $`2^{c-1}`$ crossing sign assignments (up
to mirroring) on every shadow for $`A`$- and $`B`$-adequacy, computes
$`g_T(D)`$, and identifies every non-alternating prime adequate knot exterior
via `SnapPy`:

| $`c`$ | Alternating prime knots | Prime knot shadows (OEIS A264759) | Non-alt. prime adequate diagrams | Distinct prime knot IDs | Turaev genus $`g_T(D)`$ |
| ----: | ----------------------: | --------------------------------: | -------------------------------: | ----------------------: | :---------------------- |
| 3–9 | 73 | 145 | 0 | 0 / 0 | — |
| 10 | 123 | 364 | 6 | 3 / 3 | all $`g_T = 1`$ |
| 11 | 367 | 1610 | 69 | 15 / 15 | all $`g_T = 1`$ |
| 12 | 1288 | 7202 | 458 | 78 / 78 | all $`g_T = 1`$ |
| **Total** | **1851** | **9321** | **533** | **96 / 96** | **533 of $`g_T = 1`$, 0 of $`g_T \ge 2`$** |

Every one of the $`533`$ non-alternating prime adequate diagrams with
$`c \le 12`$ is identified by `SnapPy` as one of the exact $`96`$ tabulated
non-alternating adequate prime knots of crossing number $`c`$, with zero
unidentified and zero composite knots. $`\square`$

**Corollary 2A (Complete additivity for $`\sum c(K_i) \le 13`$):** *For every
composite knot with prime factors $`K_1,\dots,K_n`$ and
$`\sum_{i=1}^n c(K_i)\le13`$,*

```math
c(K_1 \# \cdots \# K_n) = c(K_1) + \cdots + c(K_n).
```

*Proof.* If $`n \ge 3`$, then since every nontrivial knot has $`c(K_i) \ge 3`$,
each summand satisfies $`c(K_i) \le 13 - 6 = 7`$. Every prime knot with at most
$`7`$ crossings is alternating, so additivity holds by [4], [5], [6].

If $`n = 2`$ with $`c(K_1) \le c(K_2)`$, then $`c(K_1) \le 6`$ (so $`K_1`$ is
alternating, hence adequate) and $`c(K_2) \le 10`$. If $`K_2`$ is adequate,
additivity holds by [7]. Otherwise $`K_2`$ is one of the $`50`$ non-adequate
prime knots with $`8 \le c(K_2) \le 10`$, **all** of which satisfy
$`\kappa(K_2) = c(K_2) - 1`$ (verified by `check_bounds.py`). By Proposition 2,
any failure of additivity would force a prime adequate diagram of $`K_1 \# K_2`$
with $`c(K_1) + c(K_2) - 1 \le 12`$ crossings, contradicting Theorem 2. $`\square`$

**Remark (purely combinatorial proof for $`3_1 \# 9_{42}`$, $`3_1 \# 9_{46}`$,
and $`5_2 \# 8_{19}`$).** Even without `SnapPy` manifold identification, the
purely combinatorial fact from Theorem 2 that **no** prime adequate knot
diagram with $`c \le 12`$ has $`g_T(D) \ge 2`$ already rules out
$`c(3_1 \# 9_{42}) = 11`$, $`c(3_1 \# 9_{46}) = 11`$, and
$`c(5_2 \# 8_{19}) = 12`$, because in all three cases Proposition 2 would force
$`g_T(D) = c(D) - \mathrm{span}\, V = 2`$.

## Audit of Kawauchi's claimed 4D proof and Lean status

Kawauchi [15] (`arXiv:2608.13789v1`, August 2026) claims a full proof of
crossing number additivity (Theorem 1.4) by equating the crossing number
$`c(k)`$ of a link $`k \subset S^3`$ with the chord index $`I(T(k))`$ of its
spun ribbon torus-link $`T(k) \subset S^4`$ (Corollary 1.3), via circular
primitive (CP) disk-chord diagrams (Theorem 1.2 and Lemma 2.1). A direct
line-by-line audit of [15] reveals **three independent fatal flaws**, two of
which admit elementary explicit counterexamples:

1. **Lemma 2.1 (p. 6) is false (quadratic counterexample).** Lemma 2.1 asserts
   that if a tangle $`t \subset \delta \times [0, 1]`$ has diagram $`t^D`$ of
   cross-index $`\varepsilon(t^D) = n > 0`$ (the number of arc pairs with
   mod-$`2`$ intersection number $`1`$ in $`\delta`$), then every CP
   disk-chord diagram of the spun $`S^2`$-link $`\mathrm{cl}\, T(t) \subset S^4`$
   must have at least $`n`$ based spheres.
   - *Where the proof breaks:* On p. 6, Kawauchi claims that
     $`(t_1 \cdot V(t_2)) + (t_2 \cdot V(t_1)) \pmod 2`$ is independent of the
     choice of immersed $`3`$-balls $`V(t_i)`$ bounded by $`\mathrm{cl}\, T(t_i)`$
     because "the $`\mathbb{Z}_2`$-linking numbers of $`(t_1, \mathrm{cl}\, T(t_2))`$
     and $`(t_2, \mathrm{cl}\, T(t_1))`$ are well-defined." This is false:
     $`t_1, t_2`$ are **proper arcs** with endpoints on $`\partial \delta \times \{0\}`$,
     not closed loops, so no linking number with $`\mathrm{cl}\, T(t_i)`$ is
     defined. Replacing the lower immersed $`3`$-ball $`V(t_2)`$ (capping
     through $`\delta`$) by an upper embedded $`3`$-ball $`B_2`$ (capping
     through the complementary disk $`\delta^c`$) changes the intersection sum
     from $`1`$ to $`0`$.
   - *Counterexample:* Take $`k \ge 4`$ straight chords $`t_1^D, \dots, t_k^D`$
     across $`\delta`$ whose endpoints alternate around $`\partial \delta`$ so
     every pair crosses once ($`\varepsilon(t^D) = \binom{k}{2}`$). Lift
     $`t_m^D`$ to distinct heights $`s_m = m / (k + 1)`$ in
     $`\delta \times [0, 1]`$ with vertical boundary legs down to
     $`\partial \delta \times \{0\}`$. The highest arc $`t_k`$ bounds an
     embedded disk $`D_k`$ going inward through $`\delta \times [s_k, 1]`$ and
     out through $`\delta^c \times [0, 1]`$, disjoint from
     $`t_1 \cup \cdots \cup t_{k-1}`$; spinning $`D_k`$ gives an embedded
     $`3`$-ball $`B_k \subset S^4`$ bounding $`\mathrm{cl}\, T(t_k)`$ disjoint
     from the rest. By induction, $`\mathrm{cl}\, T(t)`$ is the **trivial
     $`k`$-component $`S^2`$-link**, which has a CP disk-chord diagram with
     only $`k`$ based spheres ($`0`$ chords), contradicting
     $`k \ge \binom{k}{2}`$ for all $`k \ge 4`$ (e.g., $`4 < 6`$).
2. **Theorem 1.2 (p. 4) is false even for the unknot $`U`$, and Section 2.2
   has three gaps.** Theorem 1.2 asserts that every CP disk-chord diagram
   $`C(d, \alpha)`$ of $`T(k)`$ is *homotopic* (p. 2: isotopic on a
   neighborhood of $`d`$ and $`\partial`$-relatively homotopic on the remaining
   chords in $`S^2`$) to the disk-chord diagram $`C_D`$ of a classical diagram
   $`D`$ of $`k`$ on $`S^2`$.
   - *Counterexample:* Close a classical Reidemeister II bigon ($`+`$ and $`-`$
     crossings) with **one virtual crossing**, giving the $`2`$-crossing
     virtual unknot with Gauss code `O1+ O2- U1+ U2-`. As a disk-chord diagram
     $`C(d, \alpha)`$, it has $`2`$ disks and $`2`$ chords in a cycle with each
     disk interior pierced once (circular and CP under Definition 1.1), and a
     single classical Reidemeister II move shows its ribbon torus-knot is
     $`T(U) \subset S^4`$. Yet any homotopy of disk-chord diagrams preserves
     the $`4`$-regular **ribbon graph** obtained by shrinking each disk $`d_i`$
     to a vertex with its cyclic order of $`4`$ incident half-chords. For
     `O1+ O2- U1+ U2-`, this ribbon graph has $`V = 2, E = 4, F = 2`$ (genus
     $`1`$), whereas $`C_D`$ of any classical diagram $`D`$ on $`S^2`$ has
     disjoint embedded chords and therefore genus $`0`$. Thus $`C(d, \alpha)`$
     is not homotopic to any $`C_D`$.
   - *Proof gaps in Section 2.2 (p. 7):* (i) Kawauchi assumes without proof
     that an arbitrary CP chord system $`(d, \alpha)`$ of $`T(k)`$ in $`S^4`$
     can be ambiently isotoped into the spinning $`3`$-ball $`B`$ keeping
     $`k \times \{1\}`$ fixed so that $`d \cup \alpha = d \cup k`$, even though
     chord-crossing moves ($`M_2`$, Fig. 1) preserve $`T(k)`$ in $`S^4`$ while
     altering the $`3`$-dimensional knot type of $`k_d \cup \alpha`$ in $`S^3`$;
     (ii) the subgraph $`\tau`$ on p. 7 is never defined and Lemma 2.1 is
     invoked falsely on $`e`$; (iii) p. 5 cites a non-existent "Theorem 1.1" to
     deduce Corollary 1.3.
3. **Proof of Theorem 1.4 (pp. 8–9) contradicts itself and confuses sphere
   count with chord index.**
   - *Contradiction on p. 9:* After splitting $`W_{12}`$ along $`\mu \cup \nu`$
     via band surgeries on chords inside $`(W_{12})_0`$ and moving each half
     $`W'_i`$ into $`A_i`$ by disregarding $`W'_{i'}`$, line 18 explicitly
     notes that $`(O^C_{12}, \alpha^C_{12})`$ **"is no longer any CP
     sphere-chord system."** Yet line 23 immediately asserts without proof that
     every sphere of $`O^C_i`$ is passed through **"at most once time"** by
     $`\alpha^C_i`$ and concludes $`r(O^C_i) \ge I(T(k_i)) = c(k_i)`$. In
     reality, band-surgering and sliding chords inside $`(W_{12})_0`$ preserves
     the *number of spheres* $`r(O^C_{12}) = r(O_{12})`$ while allowing the
     spliced chords $`\alpha^C_i`$ to pierce the $`3`$-balls bounded by
     $`O^C_i`$ **arbitrarily many times**—the exact 4D counterpart of crossing
     multiplication along a tangled decomposing sphere.
   - *Non sequitur on p. 8:* Invoking his unrefereed preprint [37]
     (`arXiv:2507.18154`, Proposition A.1) to push the transverse disks
     $`\delta''`$ of removed $`1`$-handles off the $`3`$-balls $`B_{12}`$ into
     $`(h_{12})_0`$ does not make $`\mu \cup \nu`$ itself disjoint from
     $`(O_{12})_0`$ or $`B_{12}`$.

### Status of Lean formalizations (December 2026)

- **No Lean formalization of [15] or of crossing number additivity exists.**
  ProofAtlas tracks [15, Theorem 1.4] as an unaccepted/pending claim with no
  formalization, and neither `Mathlib4` nor `openai/math` contains a
  formalization of crossing number additivity, Lackenby's $`1/152`$ bound [1],
  or Qiu–Wang's $`1/16`$ bound [2].
- **Closest existing Lean 4 knot-theory library:** The open-source repository
  [`formal-math-library/quantum-topology`](https://github.com/formal-math-library/quantum-topology)
  (Jordan, Longpre, and Anthropic, 2026) formalizes knots, links, braids,
  Reidemeister moves, the Kauffman bracket, and the Jones polynomial in Lean 4,
  providing the most realistic foundation if one later wishes to formalize
  Kauffman–Murasugi–Thistlethwaite or our Theorem 1 (signed-crossing
  decomposition).

## Angle 1: Pushing the normal-surface constant below 16

**Goal:** Improve the universal linear bound
$`c(K_1 \# \cdots \# K_n) > \frac{1}{16}\sum_{i=1}^n c(K_i)`$ of Qiu and
Wang [2] toward $`1/8`$, $`1/4`$, or $`1/2`$—either for all $`n`$ or first for
binary connected sums ($`n = 2`$).

**Mechanism.** Qiu and Wang [2, v2] construct a modeled handle structure
$`H_D`$ for manifold pairs adapted to a minimal diagram $`D`$, simplify a
maximal system of essential decomposing spheres (Section 4: moves of
$`\tau`$-points and gluing of $`\tau`$-disks), decompose the complementary
regions into parallel pieces, nonparallel pieces, and peculiar $`3`$-ball
**X-pieces** inside $`0`$- and $`1`$-handles (Section 5), and apply a
structural exclusion theorem (Theorem 6.5, forbidding simultaneous coexistence
of specific X-piece models such as $`Y_2, YZ_3, Y'_2`$) to cap the crossing
blow-up at $`16`$.

**Concrete steps:**

1. **Audit the exact constant budget of [2, Section 6].** Decompose the
   denominator $`16`$ into its exact contributions from horizontal vs. vertical
   normal disks and X-piece models, isolating where Theorem 6.5 leaves slack.
2. **Specialize to $`n = 2`$ (one decomposing sphere).** For a single essential
   $`2`$-sphere $`S`$ separating $`K_1`$ and $`K_2`$, $`S \setminus K`$ is a
   single meridional annulus with only two $`\tau`$-points. Check which X-piece
   configurations require $`n \ge 3`$ nested spheres and whether eliminating
   multi-sphere X-pieces immediately drops the constant for $`n = 2`$ below
   $`16`$ (targeting $`8`$ or $`12`$).
3. **Global charging via twist regions.** Crossings inside a twist region share
   parallel normal arcs across the entire chain of bigons. Charging crossings
   per twist region (or via Euler characteristic of the normal surface) rather
   than taking the local worst case at every crossing independently could save
   a further factor of $`2`$.
4. **Weighted normal complexity.** Minimize a complexity of $`S`$ that
   penalizes vertical disks over crossing $`0`$-handles more heavily than
   horizontal disks over faces, directly suppressing the dominant term in the
   projected crossing count.

**Bottleneck:** Re-projecting cut pieces onto the *same* projection sphere
$`S^2`$ of $`D`$ keeps a local multiplier $`\ge 2`$ unless the re-gluing arcs
on $`S`$ are projected onto a different plane or simplified globally.

## Angle 2: Alternating plus non-alternating via arc index and Turaev genus 1

**Goal:** Prove exact additivity $`c(A \# K) = c(A) + c(K)`$ for broad
infinite families of alternating knots $`A`$ summed with non-alternating knots
$`K`$.

**Fresh reduction (Turaev-genus-$`1`$ Ozawa primeness).** Combining
Proposition 2 with Abe's identity $`g_T(D) = c(D) - \mathrm{span}\, V_D`$ [25]
reveals a sharp shortcut:

> **Proposition 3 (Turaev-genus-$`1`$ reduction).** *Let $`A`$ be any
> alternating knot (of arbitrary crossing number) and let $`K_0`$ be any
> non-adequate prime knot with $`\kappa(K_0) = c(K_0) - 1`$ and
> $`\mathrm{span}\, V_{K_0} = c(K_0) - 2`$ (which holds for $`788 / 1{,}030 = 76.5\%`$
> of all non-adequate prime knots with $`c \le 12`$). If every prime adequate
> diagram of **Turaev genus $`1`$** represents a prime knot, then
> $`c(A \# K_0) = c(A) + c(K_0)`$.*

*Proof.* If $`c(A \# K_0) < c(A) + c(K_0)`$, Proposition 2 forces a prime
adequate diagram $`E`$ of a composite sub-summand of $`A \# K_0`$ with
$`g_T(E) \le (c(A) + c(K_0) - 1) - (c(A) + c(K_0) - 2) = 1`$. Since $`E`$
represents a composite knot, $`E`$ cannot be alternating (Menasco [19]), so
$`g_T(E) = 1`$. $`\square`$

**Why $`g_T(D) = 1`$ is dramatically more tractable than general Ozawa
primeness:**

- Armond and Lowrance [32] and Kim [33] gave a **complete structural
  classification** of all diagrams with $`g_T(D) = 1`$: every such diagram is a
  cyclic necklace of alternating $`2`$-tangles joined along an even number of
  non-alternating junctions.
- The Turaev surface $`\Sigma_D`$ is a standard **Heegaard torus** in $`S^3`$
  on which $`K`$ embeds cellularly and alternatingly—a **toroidally alternating**
  diagram in the sense of Adams [34] (who proved every prime non-torus
  toroidally alternating knot is hyperbolic!).
- Using Ozawa's incompressible state surfaces $`S_A(D), S_B(D)`$ [20] and
  Adams's / Howie–Purcell's toroidally alternating machinery on the cyclic
  tangle necklace of [32], [33], proving that no prime adequate $`g_T = 1`$
  necklace can contain an essential decomposing $`2`$-sphere is a concrete,
  high-leverage topological target.

**Additional steps in Angle 2:**

**Arc-index refinement.** The diagram version of Jin–Park's bound
in Proposition 1 gives additivity for the $`3{,}439`$ arc-tight,
non-adequate prime knots through $`13`$ crossings summed with arbitrarily
many alternating knots. A further question is whether long overpasses
or several non-alternating regions allow an arc presentation with
at most $`c(D)-1`$ arcs.

## Angle 3: Colored Jones diameter, Khovanov width, and quantum-classical mixing

**Goal:** Combine colored Jones slopes [11], [12] with Theorem 1's
signed-crossing framework to reach semi-adequate, cable, and Whitehead-double
composites.

**Concrete steps:**

1. **Quantum–classical signed classes (fresh idea).** By Kalfagianni and Lee
   [11], the upper and lower colored Jones slopes satisfy
   $`c_+(D) \ge \frac{1}{2} s_+(K)`$ and $`c_-(D) \ge -\frac{1}{2} s_-(K)`$,
   and both are strictly additive. Inserting them into Theorem 1 yields new
   hybrid classes—for example, mixing $`g(K) + e_{\max}(K)/2`$ on $`c_+`$ with
   $`-\frac{1}{2} s_-(K)`$ on $`c_-`$, which should prove exact additivity for
   **positive torus knots $`T(p, q)`$ summed with negative $`2`$-cables or
   negative Whitehead doubles of adequate knots** (extending both Corollary 1A
   and Kalfagianni–McConkey [12]).
2. **Evaluate $`dj_K`$ on semi-adequate non-adequate knots.** Compute exact
   Jones slopes $`s_\pm(K)`$ for Montesinos and $`3`$-strand pretzel knots (and
   for the $`\kappa`$-gap-$`2`$ pair $`11n_{95}, 11n_{118}`$, which share
   $`\kappa = 9, \alpha = 9, g = 3, \beta = 4`$ despite distinct hyperbolic
   volumes $`11.197`$ vs. $`8.883`$).
3. **Test a Turaev-genus / Khovanov-width refinement of $`dj_K`$.** Investigate
   whether $`\frac{1}{2} dj_K + c_0\,(w_{\mathrm{Kh}}^{\mathrm{red}}(K) - 1) \le c(K)`$
   holds for some $`c_0 > 0`$ (generalizing $`\mathrm{span}\, V_K + g_T(K) \le c(K)`$).

## Angle 4: Improving the satellite crossing-number constant

**Goal:** Improve Lackenby's satellite bound $`c(K) \ge 10^{-13}\, c(C)`$ [3]
for winding-number-$`1`$ satellites and connect it with Qiu–Wang's $`1/16`$
bound [2].

**Concrete steps:**

1. **Port Qiu–Wang's horizontal/vertical disk decomposition to swallow-follow
   tori.** Every composite knot $`K_1 \# K_2`$ is a winding-number-$`1`$
   satellite of $`K_1`$. Restricting [3] to winding number $`1`$—where the
   companion is isotopic to a core curve—and applying [2]'s X-piece analysis
   should improve $`10^{-13}`$ by many orders of magnitude.
2. **Compare with Baker's stable crossing number [26].** Test which
   winding-number-$`1`$ satellite patterns exhibit the largest crossing drop
   under twisting to clarify whether connected sums are strictly tighter than
   general $`w = 1`$ satellites.

## Angle 5: Monotonicity and single-summand extraction

**Goal:** Prove monotonicity $`c(K_1 \# K_2) \ge \max\bigl(c(K_1), c(K_2)\bigr)`$
(or beat $`1/8`$ for the single-summand constant $`\gamma_{\mathrm{single}}`$).

**Concrete steps:**

1. **Asymmetric extraction in Qiu–Wang [2].** For $`n = 2`$, check whether
   extracting only the *larger* summand $`K_1`$ from one side of the normalized
   decomposing sphere $`S`$ avoids paying the crossing cost on the $`K_2`$-side,
   immediately cutting the single-summand denominator from $`16`$ to $`8`$ or
   less.
2. **Dual-graph arc replacement.** After normalizing a single decomposing
   sphere $`S`$, erase the $`K_2`$-side and reconnect the two punctures of $`S`$
   along a shortest path in the dual graph of the remaining $`K_1`$-projection,
   bounding the added crossings directly by the face-distance on $`S^2`$.

*(Note: In Milestone 5, we tested whether the hyperbolic volume bound
$`2 + \mathrm{vol}(K) / v_{\mathrm{oct}}`$ beats $`\kappa(K)`$ on KnotInfo
$`c \le 12`$; it never does (`0` cases), because small non-adequate knots still
have high $`\kappa / c \ge 10/13`$. Hyperbolic volume remains relevant only
asymptotically on high-crossing, low-$`\kappa`$ hyperbolic families.)*

## Angle 6: Constructing a counterexample

**Goal:** Construct a rigorous counterexample $`c(K_1 \# K_2) < c(K_1) + c(K_2)`$
(or $`c(K_1 \# \cdots \# K_n) < \sum c(K_i)`$)—or, as a sharp geometric
stepping stone, break the **prime-diagram overhead barrier**
$`\Delta_{\mathrm{prime}} = +2`$ by exhibiting a prime diagram of a composite
knot with $`\Delta_{\mathrm{prime}} \le +1`$ or a **prime minimal diagram**
($`\Delta_{\mathrm{prime}} = 0`$).

### 6.1. Geometric anatomy of crossing cancellation

Why do naive searches starting from $`D_1 \# D_2`$ fail, and what *must* a
counterexample diagram actually look like? Let $`D`$ be any diagram of
$`K_1 \# K_2`$ with projection $`\pi: S^3 \setminus \{\infty\} \to \mathbb{R}^2`$,
and let $`S \subset S^3`$ be an essential decomposing $`2`$-sphere meeting
$`K`$ transversely in two points $`p, q`$. Then $`S`$ partitions $`D`$ into two
immersed open arcs $`\alpha_1, \alpha_2`$ joining $`\pi(p)`$ to $`\pi(q)`$,
splitting the crossings of $`D`$ into self-crossings $`c_{11}, c_{22}`$ and
mixed crossings $`c_{12}`$:

```math
c(D) = c_{11} + c_{22} + c_{12} < c(K_1) + c(K_2)
  \iff \bigl(c(K_1) - c_{11}\bigr) + \bigl(c(K_2) - c_{22}\bigr) > c_{12}.
```

Moreover, for **every** arc $`\gamma \subset S`$ joining $`p`$ to $`q`$,
closing $`\alpha_i`$ along $`\gamma`$ produces a valid diagram of $`K_i`$, so
$`c(K_i) \le c_{ii} + |\pi(\gamma) \cap \alpha_i| + c_{\mathrm{self}}(\pi(\gamma))`$.
Summing over $`i = 1, 2`$ yields a sharp necessary condition:

```math
c_{12} < \bigl|\pi(\gamma) \cap D\bigr| + 2\, c_{\mathrm{self}}(\pi(\gamma))
  \qquad \text{for every arc } \gamma \subset S \text{ from } p \text{ to } q.
```

Two crisp constructive lessons follow immediately:

1. **Split-link overlays plus banding can never work.** Overlaying planar
   diagrams $`D_1`$ and $`D_2`$ of the split link $`K_1 \sqcup K_2`$ and
   attaching a trivial band preserves $`c_{11} \ge c(K_1)`$ and
   $`c_{22} \ge c(K_2)`$, so $`c(D) = c_{11} + c_{22} + c_{12}`$ can never drop
   below $`c(K_1) + c(K_2)`$.
2. **Buried endpoints and partial straightening are mandatory.** At least one
   open arc $`\alpha_i`$ must be *sub-minimal* ($`c_{ii} < c(K_i)`$). In
   $`\mathbb{R}^3`$ this is geometrically possible—in the extreme case,
   straightening $`\alpha_1`$ completely gives $`c_{11} = 0`$ while dragging
   $`S`$ into a knotted swallow-follow tube around $`K_1`$—but cancellation
   requires the **intermediate regime**: $`p`$ and $`q`$ are buried deep inside
   $`\alpha_1`$ and $`\alpha_2`$ so that both arcs save self-crossings while
   sharing a low-crossing corridor ($`c_{12}`$ small).

### 6.2. Certifiability taxonomy: where a provable counterexample can live

To *prove* $`c(K_1 \# K_2) < c(K_1) + c(K_2)`$, we must both exhibit a small
diagram of $`K_1 \# K_2`$ and **certify** $`c(K_1)`$ and $`c(K_2)`$
rigorously—without both summands being certified by the *same* additive
invariant (and without opposite-chirality hybrids blocked by Theorem 1). This
isolates **three viable construction regimes**:

1. **Incompatible certifiers with matched chirality.**
   - *Family I (Positive twist $`\#`$ positive torus):* Take the positive
     alternating twist knot $`K_1 = T_{2m}`$ ($`c = 2m + 1`$, e.g.
     $`5_2, 7_2, 9_2, 11a_{247}`$) summed with the positive torus knot
     $`K_2 = T(p, p + 1)`$ ($`c = p^2 - 1`$). On $`T_{2m}`$, Kauffman
     $`\kappa = 2m + 1`$ is exact, while $`g = 1`$, $`\beta = m + 1`$, and
     $`e_{\max} = 2m + 2`$ force
     $`2g + \beta - 1 = g + e_{\max}/2 = m + 2 \approx \frac{1}{2} c(T_{2m})`$.
     On $`T(p, p + 1)`$, $`2g + \beta - 1 = p^2 - 1`$ is exact, while
     $`\mathrm{span}\, V = 2p - 1`$, $`\alpha = 2p + 1`$, and colored Jones
     diameter $`dj/2 \approx \frac{1}{2} p^2`$ all lose heavily. Because both
     summands are positive, Theorem 1 cannot mix $`M_-/2`$ and $`g + e_{\max}/2`$.
     Balancing $`2m + 1 \approx p^2`$ leaves **every** known additive invariant
     below $`\sim \frac{3}{4}(c_1 + c_2)`$.
   - *Family II (Positive torus $`\#`$ positive cable):* Take
     $`K_1 = T(p, p + 1)`$ ($`c = p^2 - 1`$, certified by $`2g + \beta - 1`$,
     where $`dj/2`$ loses a factor of $`2`$) summed with the $`(1, q)`$-cable
     $`K_2 = C_{1, q}(3_1)`$ ($`c \ge 3q^2`$, certified by $`dj/2`$ [12], where
     $`2g + \beta - 1 \le 4q - 1 = O(q)`$). Both summands have rigorously known
     crossing numbers while every additive bound loses $`\ge 25\%`$.
2. **Tabulation-certified high-deficiency knots ($`c \le 20`$):** Here
   $`c(K_i)`$ is certified by exhaustive enumeration rather than any additive
   invariant. A Pareto-frontier scan of all $`12{,}965`$ prime knots in
   KnotInfo ($`c \le 13`$) isolates the sharpest uncertified building blocks
   where $`\kappa`$, $`\alpha`$, $`2g + \beta - 1`$, and Theorem 1 all fail
   simultaneously:
   - $`13n_{3960}`$: $`c = 13`$, $`\kappa = 10`$, $`\alpha = 10`$, $`g = 3`$,
     $`\beta \le 4`$ (closed $`4`$-braid of length $`13`$, writhe $`-9`$).
   - $`12n_{323}, 12n_{358}, 12n_{443}, 12n_{452}`$: $`c = 12`$,
     $`\kappa = 10`$, $`\alpha = 10`$, $`2g + \beta - 1 = 7`$ ($`g = 2, \beta = 4`$).
   - $`12n_{749}, 12n_{750}`$: $`c = 12`$, $`\kappa = 10`$, $`\alpha = 10`$,
     $`2g + \beta - 1 = 8`$ (closed $`3`$-braids of length $`12`$).
   - $`11n_{95}, 11n_{118}`$: $`c = 11`$, $`\kappa = 9`$, $`\alpha = 9`$,
     $`2g + \beta - 1 = 9`$ ($`g = 3, \beta = 4`$).
   By Theorem 3, a counterexample must have prime factors whose crossing
   numbers total at least $`15`$. The finite check includes both
   $`3_1 \# 11n_{95}`$ and $`3_1 \# 11n_{118}`$, with either chirality
   for each factor.
3. **$`n`$-fold sums ($`n \ge 3`$):** Shifted-additive invariants ($`\alpha - 2`$,
   $`\beta - 1`$, bridge number $`b - 1`$) lose linearly in $`n`$. For $`n`$
   copies of a non-alternating knot $`K`$,
   $`\alpha(K^{\# n}) = n\bigl(\alpha(K) - 2\bigr) + 2 = n\, c(K) - n\,\delta_\alpha(K) - 2(n - 1)`$,
   opening an extra $`2(n - 1)`$ gap beyond individual deficiencies.

### 6.3. The prime-diagram overhead ladder ($`\Delta_{\mathrm{prime}}`$)

For a composite knot $`K = K_1 \# \cdots \# K_n`$, define its **prime crossing
number** $`c_{\mathrm{prime}}(K)`$ as the minimum crossing number over all
*prime* diagrams of $`K`$, and its **prime-diagram overhead** as

```math
\Delta_{\mathrm{prime}}(K_1, \dots, K_n)
  := c_{\mathrm{prime}}(K_1 \# \cdots \# K_n) - \sum_{i=1}^n c(K_i).
```

This defines a concrete four-rung ladder toward a counterexample:

- **Rung 0 ($`\Delta_{\mathrm{prime}} = +2`$, trivial RII-clasp barrier):**
  Achieved by *every* composite knot $`K_1 \# K_2`$ via a single Reidemeister
  II clasp across the decomposing circle. For two alternating knots
  $`A_1, A_2`$, Jin–Park's bound (Proposition 1) gives
  $`\alpha(A_1 \# A_2) = c(A_1) + c(A_2) + 2`$, so $`\Delta_{\mathrm{prime}}(A_1, A_2) = +2`$
  is **exact**.
- **Rung 1 ($`\Delta_{\mathrm{prime}} = +1`$):** Impossible for alternating
  pairs; requires genuinely non-alternating entanglement.
- **Rung 2 ($`\Delta_{\mathrm{prime}} = 0`$, prime minimal diagram):** A prime
  diagram achieving $`c(K_1) + c(K_2)`$—a major geometric milestone right on
  the boundary of additivity failure.
- **Rung 3 ($`\Delta_{\mathrm{prime}} \le -1`$):** A counterexample to crossing
  number additivity.

### 6.4. Seven computational search engines and empirical results

We built and verified seven independent search engines (all knot-type preserving
moves verified via exact Seifert-matrix Alexander fingerprints and exact
involution self-tests; all composite factors strictly certified via `SnapPy`'s
`HTLinkExteriors` up to $`c \le 14`$ and exact Alexander+HFK torus/cable lookup):

| Search engine | Script | Space explored | Scope tested | Best $`\Delta_{\mathrm{prime}}`$ | Drops |
| :------------ | :----- | :------------- | :----------- | -------------------------------: | ----: |
| Planar annealing | [`search_cancellation.py`](../scripts/crossing-number-additivity/search_cancellation.py) | `SnapPy` `backtrack` + `simplify('global')` | 12 high-deficiency & benchmark pairs ($`25`$ trials each) | — | 0 |
| Braid-space intertwining | [`search_intertwined.py`](../scripts/crossing-number-additivity/search_intertwined.py) | Conjugation across shared strand + braid relations + `optimize_overcrossings` | 15 composites incl. $`5_2 \# T(4, 5)`$, $`9_2 \# T(4, 5)`$, $`13n_{3960} \# \overline{13n_{3960}}`$, 3-fold $`12n_{750}`$ ($`60`$ trials each) | $`+2`$ | 0 |
| Grid-diagram Dynnikov SA | [`search_grid_intertwined.py`](../scripts/crossing-number-additivity/search_grid_intertwined.py) | Exact minimal $`(\alpha_1 + \alpha_2 - 2)`$-grids + Dynnikov commutations/cyclic shifts (standard & prime-biased SA) | 17 composites ($`10 \le N \le 18`$, incl. $`3_1 \# 11n_{95}`$, $`3_1 \# 13n_{3960}`$, $`13n_{3960} \# \overline{13n_{3960}}`$) | $`+2`$ | 0 |
| Reverse hunt ($`c \le 13`$) | [`search_reverse_prime.py`](../scripts/crossing-number-additivity/search_reverse_prime.py) | 1-flips of all $`1{,}495`$ non-alt diagrams ($`c \le 12`$ + $`\kappa`$-gap $`\ge 2`$ at $`c = 13`$) + 2-flips of top $`30`$ | $`20{,}332`$ prime diagrams; **$`1{,}767`$** prime composites ($`171`$ unique R1/R2-free) | $`+2`$ ($`1{,}074`$ hits; $`0`$ at $`\le +1`$) | 0 |
| Higher-crossing reverse ($`13 \le c \le 19`$) | [`search_reverse_high.py`](../scripts/crossing-number-additivity/search_reverse_high.py) | 1-/2-flips of $`1{,}156`$ lowest-vol `K14n` (incl. satellites/Whitehead doubles), tangle expansions, $`18{,}433`$ prime $`4/5`$-braids (incl. $`15{,}000`$ almost-pos $`B_4`$) | $`41{,}244`$ prime diagrams; **$`2{,}897`$** prime composites ($`100\%`$ certified, `unid=0`; $`697`$ R1/R2-free) | $`+2`$ ($`939`$ hits; $`0`$ at $`\le +1`$) | 0 |
| Exact RIII-graph BFS | [`search_riii_bfs.py`](../scripts/crossing-number-additivity/search_riii_bfs.py) | Exact canonical sphere-embedding BFS over Reidemeister III moves checking every RI/RII drop for primeness | All $`171`$ R1/R2-free $`c \le 13`$ reverse seeds + $`25`$ R1/R2-free almost-pos $`B_4`$ + $`22`$ clasp families ($`174/176`$ exhausted, $`22{,}456`$ nodes) | $`+2`$ ($`0`$ RIII-locked; $`0`$ at $`\le +1`$) | 0 |
| Mountain-pass RIII bridges | [`search_riii_mountain.py`](../scripts/crossing-number-additivity/search_riii_mountain.py) | Parity-flipping $`\mathrm{RI}\uparrow \to \mathrm{RIII}^* \to \mathrm{RII}\downarrow`$ (net $`-1`$) + height-$`+4`$ $`\mathrm{RII}\uparrow \to \mathrm{RIII}^* \to \mathrm{RII}\downarrow`$ jumps | $`14`$ non-alt composites ($`140`$ distinct $`\Delta = +2`$ components; $`5{,}830`$ height-$`+2`$, $`102{,}651`$ height-$`+3`$, $`67{,}014`$ height-$`+4`$ nodes) | $`+2`$ ($`0`$ RIII-locked; $`0`$ at $`\le +1`$) | 0 |

**Key empirical discoveries (the $`\Delta_{\mathrm{prime}} = +2`$ cliff and
absence of RIII-locked components):**

1. **Razor-sharp $`\Delta_{\mathrm{prime}} = +2`$ cliff up to $`c = 19`$.**
   Combining both reverse-search engines across **$`61{,}576`$** prime diagrams
   ($`c \le 19`$) yields **$`4{,}664`$** certified prime diagrams of composite
   knots (`unid=0`), with **$`2{,}013`$** hits piled directly onto the
   $`\Delta_{\mathrm{prime}} = +2`$ boundary—including R1/R2-free prime diagrams
   of non-alternating high-deficiency composites such as `K14n407 flip(7)`
   ($`3_1 \# 9_{43}`$, $`c = 14`$) and almost-positive closed $`4`$-braids for
   $`3_1 \# 10_{124}`$, $`3_1 \# 10_{139}`$, $`5_1 \# 8_{19}`$,
   $`3_1 \# 12n_{242}`$, and $`3_1 \# 12n_{725}`$ ($`c = 15\text{--}17`$)—and
   **zero** diagrams at $`\Delta_{\mathrm{prime}} = +1`$, $`0`$, or $`< 0`$.
2. **No RIII-locked prime composite diagrams found anywhere.** Every single one
   of the $`171`$ unique R1/R2-free reverse-flip seeds ($`c \le 13`$) and all
   $`25/25`$ tested R1/R2-free $`\Delta_{\mathrm{prime}} = +2`$ almost-positive
   $`4`$-braids ($`c \le 17`$) unlocks an RI/RII reduction within its finite,
   completely exhausted RIII component (sizes $`3`$ to $`604`$), and none ever
   drops below $`\Delta_{\mathrm{prime}} = +2`$.
3. **Resilience against height-$`+3`$ and height-$`+4`$ mountain passes.**
   Exhausting $`174/176`$ pure RIII components ($`22{,}456`$ nodes across $`22`$
   non-alternating families up to $`13n_{3960} \# \overline{13n_{3960}}`$) and
   climbing over $`102{,}651`$ parity-flipping height-$`+3`$ diagrams
   ($`\mathrm{RI}\uparrow \to \mathrm{RIII}^* \to \mathrm{RII}\downarrow`$) and
   $`67{,}014`$ height-$`+4`$ mountain passes ($`140`$ distinct $`\Delta = +2`$
   components) still yields **zero** RIII-locked components and **zero** prime
   diagrams at $`\Delta_{\mathrm{prime}} \le +1`$.

**Strategic conclusion:** Local Reidemeister waves (even through height-$`+4`$
mountain passes) and reverse crossing-flip / closed-$`4`$-braid perturbations up
to $`c = 19`$ uniformly fail to break $`\Delta_{\mathrm{prime}} = +2`$. Either
$`c_{\mathrm{prime}}(K_1 \# K_2) \ge c(K_1) + c(K_2) + 2`$ holds far more
broadly than alternating knots, or breaking $`\Delta_{\mathrm{prime}} = +2`$
requires an **engineered $`3`$-dimensional buried-endpoint construction** where
both open arcs $`\alpha_1, \alpha_2`$ start genuinely sub-minimal.

### 6.5. Next construction avenue to break $`\Delta_{\mathrm{prime}} = +2`$

- **Constructive Family II & partial swallow-follow:** Explicitly build and
  optimize Family II incompatible-certifier composites
  ($`T(3, 4) \# C_{1, 2}(3_1)`$, $`T(4, 5) \# C_{1, 3}(3_1)`$) and direct
  buried-endpoint diagrams where $`K_2`$ is threaded through a long overpass
  tunnel of a high-deficiency $`K_1`$ (such as $`13n_{3960}`$ or $`T(4, 5)`$).

## Finite verification for composite knots

**Theorem 3 (Computer-assisted).** *If the prime factors of a knot
have crossing numbers totaling at most $`14`$, then its crossing number
is their sum.*

*Proof.* Suppose there is a counterexample and minimize the sum of the
prime factors' crossing numbers. Its minimal diagram must be prime.
Indeed, a circle meeting the diagram in two points with crossings on
both sides would split it into two diagrams. Both would represent
nontrivial knots since removing an unknotted side would reduce the
crossing count. By unique prime factorization, the two sides partition
the prime factors. Each side has strictly smaller total, so additivity
holds there by minimality. Adding the two lower bounds contradicts the
crossing deficit.

This makes it possible to check additivity for all prime factor lists
with total at most $`14`$ by looking only at prime diagrams with at most
$`13`$ crossings. The candidates are all multisets of tabulated prime
factors with at least two factors and that total, including mirrors.
A prime factor has at most $`11`$ crossings since any other factor has
at least three. Taking products gives both the candidate Jones
polynomials and the additive widths $`\kappa`$. For a candidate of total
$`S`$ a counterexample diagram must have $`\kappa\le c(D)\lt S`$.
Moreover it is adequate if and only if $`c(D)=\kappa`$ by [8].

### Computing every crossing assignment

The earlier flype construction enumerates the prime knot shadows.
The counts agree with [36], including $`34{,}659`$ shadows with $`13`$
crossings. Fix the first crossing choice on each shadow to identify a
diagram with its mirror. Both a knot's polynomial and its mirror's
polynomial under $`t\mapsto t^{-1}`$ are included among the targets.

The [verification script][sum-check] evaluates Jones polynomials
modulo $`1{,}000{,}000{,}007`$ at $`t=2^{-4}`$. To do the computation
for every crossing assignment at once, index the entries of a vector
by the $`2^c`$ smoothing states. Start with the state weights
$`(-A^2-A^{-2})^{s-1}`$, where $`s`$ is the number of circles in the state
and $`A=2`$. At each crossing apply the linear map

```math
\begin{pmatrix} A & A^{-1} \\ A^{-1} & A \end{pmatrix}
```

to each pair of states differing at that crossing. The two matrix
entries give the bracket factors when a crossing choice agrees or
disagrees with a smoothing. After all $`c`$ steps, each entry is the
bracket for a crossing assignment. Multiplying by $`(-A)^{-3w}`$ for
its writhe gives the Jones value. This takes $`O(c2^c)`$ arithmetic
operations per shadow once the state circles are counted.

If a residue matches, use the state circles to test whether the
diagram has the required adequacy. Adequacy means that changing any
one smoothing in either extreme state decreases its circle count.
Recompute the full Laurent polynomial over the integers for each
remaining match. A residue mismatch rules out equality exactly, so
using a finite field here can only create extra candidates to check.

### Result

The run used `database-knotinfo` version `2026.12.16`. The $`1{,}100`$
factor lists with positive Kauffman gap, after omitting redundant
mirror choices, gave $`987`$ distinct Jones polynomials. No target
can occur through nine diagram crossings by the Kauffman bound.
Here are all higher crossing levels needed for the check.

| Diagram crossings | Prime shadows | Crossing assignments tested | Residue matches with the required adequacy |
| ----------------: | ------------: | --------------------------: | -----------------------------------------: |
| 10 | 364 | 186,368 | 0 |
| 11 | 1,610 | 1,648,640 | 0 |
| 12 | 7,202 | 14,749,696 | 0 |
| 13 | 34,659 | 141,963,264 | 0 |
| **Total** | **43,835** | **158,547,968** | **0** |

Thus the required prime minimal diagram cannot occur. In particular
$`c(3_1\#11n_{95})=c(3_1\#11n_{118})=14`$, and these equalities hold
with either chirality for each factor. $`\square`$

[sum-check]: ../scripts/crossing-number-additivity/check_small_sums.py

## Summary of angles

| Angle | Direction | Target bound | Primary tools | Status / Main bottleneck |
| :---- | :-------- | :----------- | :------------ | :----------------------- |
| 1. Normal surfaces ($`< 16`$) | Universal lower bound | $`\gamma > 1/16`$ (all $`n`$ or $`n = 2`$) | Qiu–Wang X-pieces, Theorem 6.5, twist-region charging | Per-crossing multiplication from vertical disks |
| 2. Arc index & $`g_T = 1`$ | Exact additivity | $`A \# K_0`$ exact ($`76.5\%`$ via $`g_T = 1`$; $`65\%`$ via $`\alpha`$) | Armond–Lowrance/Kim $`g_T = 1`$ necklaces, Adams [34], Jin–Park [14] | Primeness of $`g_T = 1`$ adequate diagrams |
| 3. Signed & quantum mixing | Exact additivity | $`\mathcal{C}_{+-}, \mathcal{C}_{-+}`$ + quantum-classical hybrids | **Theorem 1** (proved), colored Jones slopes $`s_\pm`$ | Computing $`s_\pm`$ for non-adequate semi-adequate knots |
| 4. Satellite constant | Universal ($`w = 1`$) | Beat $`10^{-13}`$ for $`w = 1`$ satellites | Swallow-follow tori, Qiu–Wang projection, Baker [26] | Overhead of essential tori vs. decomposing spheres |
| 5. Monotonicity | Single-summand bound | $`c(K_1 \# K_2) \ge c(K_1)`$ (or $`\gamma_{\mathrm{single}} > 1/8`$) | Asymmetric Qiu–Wang extraction, dual-graph replacement | Untangling one side without duplicating crossings along $`S`$ |
| 6. Counterexample design | Disprove full additivity | Break $`\Delta_{\mathrm{prime}} = +2`$ ($`\to +1, 0, < 0`$) | 7 engines: $`61{,}576`$ reverse diagrams ($`c \le 19`$, $`4{,}664`$ prime composites) + $`197{,}951`$ RIII/mountain-pass nodes | $`2{,}013`$ hits at $`\Delta = +2`$, $`0`$ at $`\le +1`$, $`0`$ RIII-locked; need direct buried-endpoint / Family II builds |
| 7. Exhaustive verification | Finite exact proofs | Prime factor total at most $`14`$ (**proved**) | Flype-closure, Kauffman width and Jones comparison (**Theorem 3**) | A total of $`15`$ requires a complete census of $`14`$-crossing shadows |

## Next milestones

Ranked by tractability and impact (reflecting completed work on Theorems 1 and
2, the first Angle 6 search pass, and the negative $`\mathbb{F}_2`$/volume
checks):

1. **Prove Ozawa primeness for Turaev-genus-$`1`$ adequate diagrams (Angle 2,
   Proposition 3).** Using the cyclic alternating-tangle classification of
   Armond–Lowrance [32] and Kim [33], Ozawa's essential state surfaces [20],
   and Adams's toroidally alternating theory [34], show that no prime adequate
   $`g_T = 1`$ diagram represents a composite knot. This would unconditionally
   settle $`c(A \# K_0) = c(A) + c(K_0)`$ for arbitrary alternating knots $`A`$
   and $`788 / 1{,}030`$ ($`76.5\%`$) of non-adequate prime knots with
   $`c \le 12`$.
2. **Extend Theorem 3 to a prime factor total of $`15`$.** Generate the
   $`170{,}692`$ prime shadows at $`14`$ crossings [36] and compare with
   the new targets, whose largest prime factor has $`12`$ crossings.
   The existing test already handles target adequacy and mirrors.
3. **Prove quantum–classical signed-crossing corollaries (Angle 3).** Combine
   Theorem 1 with Kalfagianni–Lee [11] and Kalfagianni–McConkey [12] to prove
   exact additivity for positive torus knots summed with negative $`2`$-cables
   and negative Whitehead doubles of adequate knots.
4. **Dissect Qiu–Wang's Theorem 6.5 for $`n = 2`$ (Angles 1 and 5).** Determine
   which X-piece configurations survive for a single decomposing sphere and
   whether specializing to $`n = 2`$ or single-summand extraction strictly
   improves $`1/16`$ (or $`1/8`$ for $`\max(c(K_1), c(K_2))`$).
5. **Test engineered buried-endpoint / Family II constructions (Angle 6).**
   Explicitly construct Family II composites ($`T(3, 4) \# C_{1, 2}(3_1)`$,
   $`T(4, 5) \# C_{1, 3}(3_1)`$) and partial swallow-follow diagrams where
   $`K_2`$ is threaded directly through a long overpass tunnel of $`K_1`$ to
   test whether engineered buried endpoints can break $`\Delta_{\mathrm{prime}} = +2`$.

*(Completed milestones: Theorem 1 signed-crossing decomposition, Theorem 2
exhaustive prime-adequate verification through $`12`$ diagram crossings,
Theorem 3 additivity through prime factor total $`14`$, seven Angle 6
counterexample/prime-overhead engines totaling
$`61{,}576`$ reverse diagrams up to $`c = 19`$ and $`197{,}951`$ exact
RIII/mountain-pass nodes, negative $`\mathbb{F}_2`$/volume checks, and the
line-by-line audit of Kawauchi [15].)*

## Reproducing the checks

All scripts live in
[`scripts/crossing-number-additivity`](../scripts/crossing-number-additivity/)
and run with `uv`:

```sh
uv run scripts/crossing-number-additivity/check_bounds.py
uv run scripts/crossing-number-additivity/check_adequate_prime.py 12
uv run scripts/crossing-number-additivity/check_small_sums.py
uv run scripts/crossing-number-additivity/search_cancellation.py 25
uv run scripts/crossing-number-additivity/search_intertwined.py 60
uv run scripts/crossing-number-additivity/search_grid_intertwined.py 25000
uv run scripts/crossing-number-additivity/search_grid_intertwined.py 15000 --prime
uv run scripts/crossing-number-additivity/search_reverse_prime.py
uv run scripts/crossing-number-additivity/search_reverse_high.py 6000 15000
uv run scripts/crossing-number-additivity/search_riii_bfs.py 4000
uv run scripts/crossing-number-additivity/search_riii_mountain.py 120 10
```

- [`check_bounds.py`](../scripts/crossing-number-additivity/check_bounds.py)
  (a few seconds) reproduces the KnotInfo census table, Theorem 1's
  signed-crossing checks and $`\mathcal{C}_{+-} / \mathcal{C}_{-+}`$ counts,
  the $`13`$-crossing leading $`z`$-coefficient check, and the
  $`\mathbb{F}_2`$-Khovanov and hyperbolic volume checks.
- [`check_adequate_prime.py`](../scripts/crossing-number-additivity/check_adequate_prime.py)
  (about $`16`$ seconds for $`c \le 11`$, $`95`$ seconds for $`c \le 12`$)
  computes the complete flype-closure of all prime alternating shadows for
  $`3 \le c \le 12`$, verifies OEIS A264759, and certifies all $`533`$
  non-alternating prime adequate diagrams in `SnapPy` (Theorem 2 and Corollary
  2A).
- [`check_small_sums.py`][sum-check] (about four minutes on the test
  machine) verifies Theorem 3 with integer arithmetic. It compiles
  `jones_scan.cpp` with `clang++` in a temporary directory.
- [`search_cancellation.py`](../scripts/crossing-number-additivity/search_cancellation.py)
  (about $`26`$ seconds for $`25`$ trials per pair) runs randomized `SnapPy`
  `backtrack` + `simplify('global')` search on $`12`$ high-deficiency and
  benchmark composite pairs (Angle 6).
- [`search_intertwined.py`](../scripts/crossing-number-additivity/search_intertwined.py)
  (about $`32`$ seconds for $`60`$ trials per pair) runs Alexander-verified
  braid-space intertwining across $`15`$ high-deficiency and
  incompatible-certifier composites.
- [`search_grid_intertwined.py`](../scripts/crossing-number-additivity/search_grid_intertwined.py)
  (about $`14`$ seconds for $`25{,}000`$ standard SA steps; $`\sim 30`$ seconds
  for $`15{,}000`$ `--prime` steps) builds exact minimal Cromwell composite
  grid diagrams ($`N = \alpha_1 + \alpha_2 - 2`$) from KnotInfo and runs
  Alexander-verified Dynnikov grid-move annealing across $`17`$ composites.
- [`search_reverse_prime.py`](../scripts/crossing-number-additivity/search_reverse_prime.py)
  (about $`83`$ seconds) scans $`20{,}332`$ 1- and 2-crossing flips of
  non-alternating prime diagrams ($`c \le 13`$) for hidden composite knots and
  computes the exact $`\Delta_{\mathrm{prime}}`$ histogram.
- [`search_reverse_high.py`](../scripts/crossing-number-additivity/search_reverse_high.py)
  (about $`4`$ minutes for `6000 15000`) scans $`41{,}244`$ higher-crossing
  prime diagrams ($`13 \le c \le 19`$) across all $`1{,}156`$ lowest-volume
  `K14n` knots (1- and 2-flips), twist-tangle expansions, and $`18{,}433`$
  prime closed $`4`$- and $`5`$-braids (including $`15{,}000`$ almost-positive
  $`B_4`$ braids) with strict factor certification and RIII-locked checks.
- [`search_riii_bfs.py`](../scripts/crossing-number-additivity/search_riii_bfs.py)
  (about $`2`$ minutes) runs exact Dart-Map Reidemeister III graph BFS over all
  $`171`$ unique R1/R2-free reverse-flip prime composite seeds ($`c \le 13`$)
  and $`22`$ non-alternating clasp families ($`22{,}456`$ nodes, checking every
  RI/RII drop for primeness).
- [`search_riii_mountain.py`](../scripts/crossing-number-additivity/search_riii_mountain.py)
  (about $`4`$ minutes for `120 10`) runs parity-flipping
  $`\mathrm{RI}\uparrow \to \mathrm{RIII}^* \to \mathrm{RII}\downarrow`$ and
  height-$`+4`$ $`\mathrm{RII}\uparrow \to \mathrm{RIII}^* \to \mathrm{RII}\downarrow`$
  mountain-pass exploration across $`14`$ non-alternating composites ($`140`$
  components, $`175{,}495`$ total nodes).

## References

1. Marc Lackenby, "The crossing number of composite knots," *Journal of
   Topology* **2** (2009), 747–768,
   [arXiv:0805.4706](https://arxiv.org/abs/0805.4706).
2. Ruifeng Qiu and Chao Wang, "A lower bound of the crossing number of
   composite knots," preprint (2024; v2 July 2026),
   [arXiv:2407.10467](https://arxiv.org/abs/2407.10467).
3. Marc Lackenby, "The crossing number of satellite knots," *Algebraic &
   Geometric Topology* **14** (2014), 2379–2409,
   [arXiv:1106.3095](https://arxiv.org/abs/1106.3095).
4. Louis H. Kauffman, "State models and the Jones polynomial," *Topology*
   **26** (1987), 395–407.
5. Kunio Murasugi, "Jones polynomials and classical conjectures in knot
   theory," *Topology* **26** (1987), 187–194.
6. Morwen B. Thistlethwaite, "A spanning tree expansion of the Jones
   polynomial," *Topology* **26** (1987), 297–309; and "Kauffman's polynomial
   and alternating links," *Topology* **27** (1988), 311–318.
7. W. B. R. Lickorish and Morwen B. Thistlethwaite, "Some links with
   non-trivial polynomials and their crossing-numbers," *Commentarii
   Mathematici Helvetici* **63** (1988), 527–539.
8. Morwen B. Thistlethwaite, "On the Kauffman polynomial of an adequate link,"
   *Inventiones Mathematicae* **93** (1988), 285–296.
9. Hermann Gruber, "Estimates for the minimal crossing number," preprint
   (2003), [arXiv:math/0303273](https://arxiv.org/abs/math/0303273).
10. Yuanan Diao, "The additivity of crossing numbers," *Journal of Knot Theory
    and Its Ramifications* **13** (2004), 857–866.
11. Efstratia Kalfagianni and Christine Ruey Shan Lee, "Jones diameter and
    crossing number of knots," *Advances in Mathematics* **417** (2023),
    108937, [arXiv:2108.12391](https://arxiv.org/abs/2108.12391).
12. Efstratia Kalfagianni and Rob McConkey, "Crossing numbers of cable knots,"
    preprint (2023), [arXiv:2309.03814](https://arxiv.org/abs/2309.03814).
13. Peter R. Cromwell, "Embedding knots and links in an open book I: Basic
    properties," *Topology and its Applications* **64** (1995), 37–58.
14. Gyo Taek Jin and Wang Keun Park, "Prime knots with arc index up to 11 and
    an upper bound of arc index for non-alternating knots," *Journal of Knot
    Theory and Its Ramifications* **19** (2010), 1655–1672,
    [arXiv:1010.3005](https://arxiv.org/abs/1010.3005).
15. Akio Kawauchi, "The crossing numbers of knots and links via 4D topology,"
    preprint (August 2026),
    [arXiv:2608.13789](https://arxiv.org/abs/2608.13789). Not refereed.
16. Mark Brittenham and Susan Hermiller, "Unknotting number is not additive
    under connected sum," preprint (2025),
    [arXiv:2506.24088](https://arxiv.org/abs/2506.24088).
17. Andrei V. Malyutin, "On the question of genericity of hyperbolic knots,"
    *International Mathematics Research Notices* **2020** (2020), 7792–7828,
    [arXiv:1612.03368](https://arxiv.org/abs/1612.03368).
18. Yongju Bae and Chan-Young Park, "An upper bound of arc index of links,"
    *Mathematical Proceedings of the Cambridge Philosophical Society* **129**
    (2000), 491–500.
19. William Menasco, "Closed incompressible surfaces in alternating knot and
    link complements," *Topology* **23** (1984), 37–44.
20. Makoto Ozawa, "Essential state surfaces for knots and links," *Journal of
    the Australian Mathematical Society* **91** (2011), 391–404,
    [arXiv:math/0609166](https://arxiv.org/abs/math/0609166).
21. Charles Livingston and Allison H. Moore, *KnotInfo: Table of Knot
    Invariants*, [knotinfo.org](https://knotinfo.org), through the Python
    package `database_knotinfo`, accessed December 24, 2026.
22. Oliver T. Dasbach, David Futer, Efstratia Kalfagianni, Xiao-Song Lin, and
    Neal W. Stoltzfus, "The Jones polynomial and graphs on surfaces," *Journal
    of Combinatorial Theory, Series B* **98** (2008), 384–399,
    [arXiv:math/0605571](https://arxiv.org/abs/math/0605571).
23. Abhijit Champanerkar and Ilya Kofman, "Spanning trees and Khovanov
    homology," *Proceedings of the American Mathematical Society* **137**
    (2009), 2157–2167, [arXiv:math/0607510](https://arxiv.org/abs/math/0607510).
24. David Futer, Efstratia Kalfagianni, and Jessica S. Purcell, *Guts of
    Surfaces and the Colored Jones Polynomial*, Lecture Notes in Mathematics
    **2069**, Springer, 2013,
    [arXiv:1108.3370](https://arxiv.org/abs/1108.3370).
25. Tetsuya Abe, "The Turaev genus of an adequate knot," *Topology and its
    Applications* **156** (2009), 2704–2712.
26. Kenneth L. Baker, "The stable crossing number of a twist family of knots
    and the satellite crossing number conjecture," *Annali della Scuola
    Normale Superiore di Pisa, Classe di Scienze*,
    [arXiv:2404.05308](https://arxiv.org/abs/2404.05308).
27. Marc Lackenby, "The volume of hyperbolic alternating link complements,"
    *Proceedings of the London Mathematical Society* **88** (2004), 204–224,
    [arXiv:math/0012185](https://arxiv.org/abs/math/0012185).
28. Ivan Dynnikov, "Arc-presentations of links: Monotonic simplification,"
    *Fundamenta Mathematicae* **190** (2006), 29–76,
    [arXiv:math/0208153](https://arxiv.org/abs/math/0208153).
29. Peter R. Cromwell, "Homogeneous links," *Journal of the London Mathematical
    Society* (2) **39** (1989), 535–552.
30. Hugh R. Morton, "Seifert circles and knot polynomials," *Mathematical
    Proceedings of the Cambridge Philosophical Society* **99** (1986), 107–109.
31. John Franks and R. F. Williams, "Braids and the Jones polynomial,"
    *Transactions of the American Mathematical Society* **303** (1987), 97–108.
32. Cody W. Armond and Adam M. Lowrance, "Turaev genus and alternating
    decompositions," *Algebraic & Geometric Topology* **17** (2017), 793–830,
    [arXiv:1507.02771](https://arxiv.org/abs/1507.02771).
33. Seungwon Kim, "Link diagrams with low Turaev genus," *Proceedings of the
    American Mathematical Society* **146** (2018), 875–890,
    [arXiv:1507.02918](https://arxiv.org/abs/1507.02918).
34. Colin C. Adams, "Toroidally alternating knots and links," *Topology* **33**
    (1994), 353–369.
35. William Menasco and Morwen Thistlethwaite, "The classification of
    alternating links," *Annals of Mathematics* **138** (1993), 113–171.
36. OEIS Foundation, sequence [A264759](https://oeis.org/A264759) (prime knot
    shadows / irreducible indecomposable spherical curves), accessed December
    24, 2026.
37. Akio Kawauchi, "Fusion of boundary surface-link and ribbonness," preprint
    (2025/2026), [arXiv:2507.18154](https://arxiv.org/abs/2507.18154). Not
    refereed.
