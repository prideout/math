# Polynomial methods for the Graceful Tree Conjecture

- [Which coefficient matters](#which-coefficient-matters)
- [A grid and a degree obstruction](#a-grid-and-a-degree-obstruction)
- [Missing monomials even on paths](#missing-monomials-even-on-paths)
- [The target can disappear at a leaf](#the-target-can-disappear-at-a-leaf)
- [Where positivity does transfer](#where-positivity-does-transfer)
- [Counting across tree shapes](#counting-across-tree-shapes)
- [Scope of the search](#scope-of-the-search)

## Which coefficient matters

Let $`T`$ be a fixed tree with $`m`$ edges. In the sum below take
all bijections $`f:V(T)\to[0,m]`$ of the named vertices onto the
integer interval. Define the length enumerator

```math
P_T(z)=\sum_f\prod_{uv\in E(T)}z_{|f(u)-f(v)|}.
```

The [Graceful Tree Conjecture][gtc] asks whether
$`[z_1\cdots z_m]P_T>0`$ for every tree. The coefficients are
nonnegative. This separates existence from sign cancellation.
The exponent vectors record the multiplicities of the lengths.
Their convex hull is the Newton polytope.

The [fractional labeling theorem][frac] places the all-ones vector
in this polytope, even with the two endpoints of an ordered edge
required to take 0 and $`m`$. A distribution with these expectations
also gives a positive lower bound on

```math
\inf_{z_i>0}\frac{P_T(z)}{z_1\cdots z_m}
```

by weighted arithmetic and geometric means. Indeed if the probabilities
on the bijections are $`p_f`$, apply the inequality to their monomials
divided by $`p_f`$ on the positive support. The lower bound is
$`\exp(-\sum_f p_f\log p_f)`$. The same argument works with the
endpoints prescribed.

This suggests looking for a coefficient lower bound in terms of this
infimum, or a theorem filling all the integer points of the polytope.
Below are two obstacles and some positive results for the **last
stage** of the construction. For a different formula for the full
count see the [determinant transform][det]. A sum of squares still
requires one nonzero summand.

## A grid and a degree obstruction

The Combinatorial Nullstellensatz gives a second approach. Write
$`\Delta`$ for the Vandermonde product of all pairwise differences.
Over the rational grid $`[0,m]^{m+1}`$ use

```math
F_T(x)=\Delta(x)\,
  \Delta\left(((x_u-x_v)^2)_{uv\in E(T)}\right).
```

Nonzero evaluations are exactly graceful orders. The leading
coefficient test needs a monomial with every exponent at most
$`m`$. The degree is $`m(3m-1)/2`$, exceeding the total allowance
$`m(m+1)`$ when $`m>3`$. Adjacent edges have an equality factor
already in the first Vandermonde. Even deleting all these repetitions
on a path saves only $`m-1`$, insufficient for $`m\ge5`$.

Homogenizing the grid equations and studying the degree counts in
the resulting quotient suggests the [Eisenbud–Green–Harris result
in the OpenAI collection][egh]. A Hilbert function alone does not
distinguish a particular surviving polynomial from a zero class
of the same degree. For instance $`x^2`$ and $`xy`$ behave differently
modulo $`(x^2,y^2)`$. Here the needed statement is that the remainder
of $`F_T`$ after division by the univariate grid equations is nonzero.
The degree calculation concerns the direct top coefficient only.

When only leaves remain, the [first-moment calculation][moment]
overcomes an actual zero leading coefficient. For simultaneous
choice of star centers we obtain a different application of the
[weighted Saxton–Yu theorem][saxton]. Its logarithmic period
argument controls cancellation after splitting variables into
copies. This yields [a list criterion][lists] involving the total
number of conflicts and the number of different slopes on each
pair of lists. The local [Lean proof][lean] includes arbitrary
positive multiplicities. A unit-circle integral also gives a
separate bound of $`2s-1`$ choices per center for $`s`$ stars of
two children each with one child already prescribed.

## Missing monomials even on paths

The recent [result on powers of the Vandermonde][vand] gives
missing integer points for signed polynomials. There is also a
simple obstruction for our **unsigned** polynomial.

**Proposition.** Path enumerators have edges of their Newton
polytopes with arbitrarily many missing integer points.

Take a path on $`n=kt`$ vertices with $`k,t\ge3`$. Set
$`M=n-k`$, $`d=M-1`$ and $`e=M+1`$. Keep only terms using lengths
$`k,d,e`$ and then maximize the exponent of $`z_k`$. This exposes
a face of the Newton polytope. The polynomial on it is

```math
2z_k^{n-k}\left(z_d^{k-1}+z_e^{k-1}\right).
```

Indeed there are only $`n-k`$ possible edges of length $`k`$.
Taking all of them gives the $`k`$ chains of labels in the residue
classes modulo $`k`$. The endpoints of chain $`i`$ are $`i,M+i`$
for $`0\le i<k`$. A further edge must join two endpoints and the
two allowed long lengths connect precisely a lower endpoint to an
upper endpoint of a neighboring chain. The contracted path therefore
goes through the chains in increasing or decreasing order. Once
the first chain is oriented each following chain is forced to have
the same orientation. The joins all have length $`d`$ or all have
length $`e`$. Both choices work and path reversal accounts for
the factor two. $`\square`$

The $`k-2`$ mixed exponents between these endpoints are absent.
In particular the support violates the unit exchange condition for
[homogeneous Lorentzian polynomials][lor], which also rules out
real stability. There is a direct failure of log concavity. The
restriction $`u^{k-1}+v^{k-1}`$ has positive second derivative
of its logarithm at $`u=v=1`$ in direction $`(1,-1)`$.
Log concavity would pass to that face by rescaling the variables
and taking a limit. These holes are away from the desired monomial.

## The target can disappear at a leaf

Now prescribe just label 0 at a given vertex. We can lose the
all-ones coefficient itself, even when the vertex is an endpoint
of a diameter.

Start with $`H(2,1,0)`$, having edges $`cA,cB,Aa_1,Aa_2,Bb`$.
Here are two bijections in vertex order $`c,A,B,a_1,a_2,b`$ and
their vectors of length multiplicities in increasing length order.

```text
0 5 2 1 4 3       2 1 0 1 1
0 5 4 2 3 1       0 1 2 1 1
```

Their average vector is all ones. But $`c`$ cannot receive 0
in a graceful labeling by the [junction criterion][vb]. For a
short check, the maximum 5 would have to be at $`A`$ or $`B`$.
If $`A=5`$, the missing lengths after its three edges are
$`5-B,5-b`$. Thus $`B=5-b`$ and $`|B-b|=b`$, forcing $`3b=5`$.
If $`B=5`$, the length $`5-A`$ can only come from a child of $`A`$
since $`b`$ cannot equal $`A`$. This forces $`A=3`$ or $`4`$ and
a child at $`2A-5`$. Also one child must have label $`5-A`$,
since the edge $`cA`$ uses length $`A`$. In both cases the two
child lengths together with $`A`$ fail to give the three required
values $`5-A,5-a_1,5-a_2`$.

Append a new tip at the next maximum to the current vertex labeled
0, then complement the order. This puts 0 at the new tip and appends
a 1 to each vector. Any graceful order with 0 at that tip could be
reversed through this operation, since its only neighbor has the
maximum label. Repeat to get $`H(2,1,h)`$ with any $`h\ge2`$.
The tip is then a diameter leaf. This produces an infinite family
where even a midpoint of two supported monomials gives a missing
target for that root.

Compare the prescribed-edge obstructions in [§§1 and 4 of the
fractional paper][fraction]. Here we have only prescribed a leaf.
Crucially that **same leaf** always has a [working gap][tip] in
another order. Requiring it to have 0 loses a genuine option in
the [leaf reduction][reduction].

## Where positivity does transfer

Fix the labeling of the internal vertices. For each unused label
$`i`$ and unused length $`j`$ put in matrix entry $`i,j`$ the sum
of the variables $`t_p`$ over permitted parents $`p`$ at that
distance. The coefficient for the required parent counts in the
permanent counts completions up to sibling permutations. There are
several ways to recover the coefficient or certify positivity.

- **Topology and spectral curves.** [Pylyavskyy on the cylinder][cyl]
  and [on the torus][tor] grade matchings by winding numbers.
  [Nisse on Harnack polynomials][niss] relates full support to a
  [theorem of Ibeas Martín][ibeas]. The key here is to represent
  the **actual parent counts** by these coordinates. For three
  translations and certain four we give an elementary [rounding
  proof][dimer] in a cyclic polynomial ring. Even prescribed zero
  weights are respected. With three parents split between two sides,
  a reflection takes the place of one translation and leads to
  [a different exact test][ladder].
- **Transport and representation theory.** [Liu's Schur-positive
  four-functions theorem][schur] suggests comparing sums over
  entire sets of completions. Using [discrete transport][transport]
  on integer potentials, we get an [inequality for arbitrary
  averages][entropy]. For positive edge weights the count at an
  integral average is at least the geometric mean of the counts.
  This also works off a single line. Here the proof uses scalar
  weights. The stronger minor inequalities along lines use the
  cited dimer results.
- **Entropy and capacity.** [OpenAI result 113][oa] bounds the
  entropy of perfect matchings, and the [quantum Schrijver
  argument][qs] suggests using the [classical inequality][gur].
  We get a lower bound for a **single** coefficient within a factor
  $`n+2`$ of the [corresponding infimum][cap] in the rounding cases.
  This step uses the small dimension of the count polytope.
- **Permutations.** The title of [Wu's paper on four columns][wu]
  does not mention trees. Its exact sum theorem yields a [test for
  one leaf per parent][four] on both sides with nonnegative offsets.
  Apart from one eight-place exception there are just a sum bound and
  a parity constraint. For consecutive parents we also determine
  [which gaps can remain available][second]. The proof for
  [inserting entire stars][stars] uses the related idea of ordering
  displacements to realize a full block.

Even these permanents need not be real stable. On three places with
offsets $`-1,0,1`$ the polynomial is
$`t_0(t_0^2+2t_{-1}t_1)`$. It vanishes for
$`t_0=\exp(i\pi/4)`$ and $`t_{\pm1}=\exp(3i\pi/4)/\sqrt2`$,
all in the upper half plane. Thus the rounding theorem obtains
a property that survives the loss of stability.

Another use of a polynomial arises when the parent identities
matter across two levels. For [complete trees of diameter six][six]
a polynomial records the requests on successive slots and another
records where a grid walk supplies them. Extending both levels
shifts their remaining terms by the same power of $`z`$. The
[identity for the prefixes][shift] certifies arbitrary repetitions
even when one walk serves a slot earlier than the other.

In a [simultaneous placement][slots] on the same parent slots
a determinant factors by taking even coefficients of a product.
One factor is a determinant of correlations of the parent
variables. When just the two ends have count 2 and there are
$`4d-1`$ single requests between them, the factor forces exact
cancellation. The permanent coefficient is positive. A construction
that moves one pending request at a time extends this to arbitrary
positive odd counts between any two even counts at the same
residue modulo four. For [arbitrary positive counts][allslots]
we can now test the permanent coefficient by four parities.
Three identities for signed multisets supply the induction.

A [second permanent][terminal] allows the last level to use every
remaining length. Summing its row and column indices modulo two
gives the only obstruction for positive counts. If the last count is
one, allowing [one or two empty positions](graceful-penultimate.md)
before it removes even this obstruction. Moreover the
[same parity][both] suffices on intermediate levels of odd sizes
if we are free to start taking labels at either end. Across an
entire run of levels with odd branching we obtain a [quadratic
polynomial](graceful-odd-levels.md#a-parity-polynomial) for that
parity. An exchange changes another exchange's effect by a two
by two determinant when their endpoints alternate. This gives
an exact test for constant parity within the construction.

A [reflection argument](graceful-branch-transfer.md) in the Laurent
polynomial ring turns some of these labelings into attachments
for a prescribed gap. It describes **all** possible sets of
branches to move from 0 to the maximum before shifting the positive
labels. When we can also choose the source order under the odd
branching hypothesis, the quadratic polynomial reduces the search
among sets of pairs to two choices. Without a shift, a transfer
of pairs also helps with [an even number of active grandchildren
per group](graceful-even-active.md). There the pairs come from
Skolem and Langford sequences.

## Counting across tree shapes

There is a direct application of [OpenAI result 114][bases] to the
[projection argument][proj] in the sliding workbook. Contract the
prescribed forest on $`[0,m]`$, checking its lengths for repeats.
Retain each remaining allowed edge of an unused length as a separate
element, even when contraction makes parallel edges. Use the graphic
matroid on the contracted graph and the partition matroid with one
slot per unused length. With $`r`$ lengths left there are $`r+1`$
contracted vertices. Unless the graph is connected and every
required class is nonempty the count is zero. Otherwise both ranks
are $`r`$ and the common bases count exactly the completions.
Both independence tests are elementary, so the stated randomized
approximation theorem would apply.

Prescribing the final shape changes the counting problem. For the
permanent with prescribed exponents one already needs quotas for
labels, lengths **and** parents. Removing the last quota counts
many objects irrelevant to the particular tree.

Nor can we directly use the [elementary positivity result for
natural unit interval graphs][ep] on the graph of conflicting
choices. For one request per offset, let $`(i,j)`$ represent
choosing length $`j`$ at place $`i`$ for offset $`j-i`$.
The choice $`(1,1)`$ conflicts with $`(1,0),(0,1),(2,2)`$,
which are mutually compatible. This induced claw is impossible for
unit intervals. Of three disjoint unit intervals meeting one fixed
unit interval, the two outer centers would be more than two units
apart.

## Scope of the search

The January 2, 2027 search included the [OpenAI manuscript
catalogue][oaindex], [Davis and Codex's collection][solved],
[aiXiv result metadata][api] including articles imported from
Hexagon, and recent arXiv preprints. The [Anthropic index][anth]
was screened at title level for transferable general mathematics.
No result from it is used here. Catalogue entries and problem-page
status labels are leads. In particular see the [range issue][status]
before interpreting the [aiXiv status][tal]. The proofs above
indicate which outside statements they need.

[gtc]: graceful-tree-conjecture.md
[six]: graceful-diameter-six.md
[slots]: graceful-slot-polynomials.md#cancellation-in-the-determinant
[allslots]: graceful-slot-residues.md
[terminal]: graceful-slot-terminal.md
[both]: graceful-levels.md#a-choice-of-two-ends
[shift]: graceful-diameter-six.md#inserting-at-different-positions
[frac]: https://aixiv.online/abs/2612.05927
[fraction]: https://hexagonmath.org/pdf/2612.02567v1#page=5
[det]: https://aixiv.online/abs/2612.04656
[egh]: https://github.com/openai/math/blob/main/CONTENTS.md
[moment]: graceful-nullstellensatz.md#the-first-moment
[saxton]: https://github.com/1337isnot1337/solved-conjectures/blob/main/results/saxton-yu/PROOF.md
[lists]: graceful-branch-lists.md
[lean]: ../lean/Saxton/Squarefree.lean
[vand]: https://arxiv.org/abs/2607.23828
[lor]: https://arxiv.org/abs/1902.03719
[vb]: graceful-rotations.md#which-vertices-can-receive-zero
[tip]: graceful-gaps.md#two-stars-and-a-path
[reduction]: graceful-gaps.md#a-reduction-to-leaves
[cyl]: https://arxiv.org/abs/2611.29860
[tor]: https://arxiv.org/abs/2612.21013
[niss]: https://arxiv.org/abs/2612.06475
[ibeas]: https://arxiv.org/abs/1206.5178
[ladder]: graceful-ladders.md
[dimer]: graceful-dimers.md
[schur]: https://arxiv.org/abs/2612.49094
[transport]: https://arxiv.org/abs/1905.04038
[entropy]: graceful-entropy.md
[cap]: graceful-entropy.md#from-a-permanent-to-one-coefficient
[oa]: https://github.com/openai/math/blob/main/lean/docs/113.md
[qs]: https://github.com/1337isnot1337/solved-conjectures/tree/main/results/quantum-schrijver
[gur]: https://arxiv.org/abs/1106.2844
[wu]: https://aixiv.online/abs/2612.04430
[four]: graceful-distinct-parents.md
[second]: graceful-consecutive-parents.md
[stars]: graceful-star-groups.md
[bases]: https://github.com/openai/math/blob/main/lean/docs/114.md
[proj]: graceful-sliding/projection.md#the-longest-free-edge
[ep]: https://github.com/openai/math/blob/main/lean/docs/169.md
[oaindex]: https://github.com/openai/math
[solved]: https://github.com/1337isnot1337/solved-conjectures
[api]: https://aixiv.online/about/api
[anth]: https://github.com/anthropics/crypto-notes
[status]: graceful-tree-conjecture.md#status-of-the-full-conjecture
[tal]: https://aixiv.online/problems/graceful-tree-conjecture
