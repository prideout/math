# Leaf counts from dimers

- [A coefficient for the missing leaves](#a-coefficient-for-the-missing-leaves)
- [Three or four translations](#three-or-four-translations)
- [Rounding in a polynomial ring](#rounding-in-a-polynomial-ring)
- [Which coefficients survive](#which-coefficients-survive)
- [When the ordinary determinant works][det]
- [A closed formula with a zero offset](#a-closed-formula-with-a-zero-offset)
- [Keeping another gap](#keeping-another-gap)
- [Limits of the rounding argument](#limits-of-the-rounding-argument)
- [Checks and sources](#checks-and-sources)

## A coefficient for the missing leaves

After placing a core, suppose $`n`$ unused labels $`U`$ and $`n`$ unused
positive lengths $`D`$ remain. We want to [restore leaves][leaf] at
specified parents. For now all the leaves go to the right of their
respective parents. Reflect the labels for the other direction. We can
translate $`U,D`$ separately, so the rule for parent $`j`$ takes the form

```math
x\in U\longmapsto y=x+d_j\in D.
```

With the original coordinates $`d_j`$ is the negative of the parent
label. In a [gap][gap] before $`g`$ of threshold $`k`$ we have
$`U=D=[0,n-1]`$ after translation, and $`d_j=g-k-p_j`$ for parent
$`p_j<g`$. We allow arbitrary sets of forbidden choices in addition.

Give the edge $`e=(x,y)`$ in this bipartite graph weight $`z_e t_j`$.
The **permanent** of the weighted matrix is

```math
P(t)=\sum_M\prod_{e\in M}z_e t_{j(e)},
```

summed over perfect matchings, also called *dimer coverings*. The
coefficient for counts $`w_j`$ counts completions when $`z_e=1`$. We
ignore permutations of siblings. A *fractional* completion gives
nonnegative weights to allowed edges, totaling one at each vertex and
$`w_j`$ on the edges of each parent.

Here is a case where fractional completion actually suffices. The
argument came from the cylindrical and toric dimer theorems [1, 2].
We give an algebraic proof of rounding. The inequalities on a
line use those preprints. A separate [entropy argument][entropy]
gives inequalities across directions and a quantitative lower
bound at the requested counts. It also explains the relation to
[known results on the torus][height].

## Three or four translations

**Rounding theorem.** Suppose the counts are integers and the
offsets are distinct. Either of the following hypotheses suffices.

1. There are at most **three** offsets.
2. There are **four**. Two differ by $`m>0`$, the other two represent
   distinct residues different from theirs modulo $`m`$, and the gcd of
   all offset differences is one. The labels in $`U`$ are distinct
   modulo $`m`$ and so are the lengths in $`D`$.

Then **every fractional completion is a convex combination of
completions with exactly those counts**. Zero choices stay zero.
If the fractions have a common denominator $`q`$, we can take an
average of $`q`$ completions.

In particular, with three parents on one side of a gap the test is
exact for any distances and any leaf counts. For four, the span of
the offsets being at least $`n`$ and the gcd being one suffice. Use
the two extreme offsets. Neither the positions nor the distances
have to be consecutive in the theorem.

For necessity of a simple preliminary test, sum the equations for the
chosen edges. Even a fractional completion requires

```math
\sum_j w_j=n,\qquad
\sum_j d_j w_j=\sum D-\sum U.
```

With three offsets this gives a particularly short algorithm. Find a
perfect matching minimizing the number of edges of the middle offset,
and one maximizing it. Failure to find a matching precludes completion.
Otherwise check these equations, nonnegativity and that the prescribed
middle count lies between the two extremes. Interpolate the two
matchings. The remaining counts are forced, so the rounding theorem
gives a completion. This works even after forbidding individual edges.

## Rounding in a polynomial ring

Subtract the first offset $`a`$ from all outputs. Work modulo $`m`$,
taking $`a,a+m`$ as the indicated pair for four offsets. For three,
take $`m`$ sufficiently large and coprime to the first nonzero offset
difference. We can add unused offsets to make three. In each case
we have three rules on the cyclic group

```math
i\longmapsto i,\ i+b,\ i+c,\qquad \gcd(m,b,c)=1.
```

The inputs and outputs embed separately. Each permitted cyclic edge
comes from just one ordinary choice. Mark all other edges forbidden.
For four offsets only the combined count for $`a,a+m`$ is recorded
by the three rules. Recover the split uniquely from the ordinary sum
equation above. Thus it suffices to preserve the totals for $`b,c`$.

Place the weights leaving $`i`$ in the coefficients of $`z^i`$ in
$`A,B,C`$, respectively, working in $`\mathbb R[z]/(z^m-1)`$.
Write $`S,T`$ for the input and output indicator polynomials. Then

```math
A+B+C=S,\qquad A+z^bB+z^cC=T.
```

First find an **integer** solution with the specified totals, allowing
negative entries and forbidden edges temporarily. Start with any
perfect matching on the given support, which exists by Hall's theorem.
Let $`s,t`$ be the desired changes in $`B(1),C(1)`$. The ordinary sum
equation gives $`bs+ct=0\bmod m`$. Walk from 0 by $`s`$ steps of
size $`b`$ and $`t`$ of size $`c`$, using reverse steps for negative
numbers. This is a closed walk. For a forward step from $`i`$ increase
its coefficient in $`B`$ or $`C`$ by one and decrease it in $`A`$.
For the reverse step undo that change at the forward starting point.
The row sums do not change. The changes to the column sums telescope.

Subtract this integer solution from the given fractional one. The
difference has the form

```math
(\delta A,\delta B,\delta C)
=\big((z^c-z^b)H,\ (1-z^c)H,\ (z^b-1)H\big).
```

Indeed it satisfies the homogeneous equations with all three totals
zero. At any nontrivial $`m`$th root of unity at least one of
$`1-z^b,1-z^c`$ is nonzero, so the displayed triple with $`H=1`$
spans the kernel there. At 1 all differences vanish. Interpolate
$`H`$, taking zero at 1. Conjugacy gives real coefficients.

Thus each fractional entry is an integer plus a **difference of two
coefficients** of $`H`$. Replace all $`H_i`$ by
$`\lfloor H_i+\theta\rfloor`$ with the same $`0\le\theta<1`$.
Every difference rounds up or down, staying fixed if integral.
Consequently all entries now equal 0 or 1, all forbidden entries
stay zero, and the equations and totals still hold. Averaging over
$`\theta`$ gives the original weights. For denominator $`q`$ the
differences $`H_i-H_{i-b},H_i-H_{i-c}`$ are multiples of $`1/q`$.
Since these steps generate the group, subtracting $`H_0`$ throughout
lets us average over $`\theta=0,1/q,\ldots,(q-1)/q`$. $`\square`$

We need no root evaluations to round. Starting with $`H_0=0`$, use
the last two difference equations to propagate $`H_i`$ along the
steps $`b,c`$. The proof guarantees consistency. In particular this
is exact rational arithmetic on a given rational solution.

## Which coefficients survive

The rounding theorem says that **every integral point of the Newton
polytope of** $`P`$ **occurs**. Indeed the polytope is the convex hull
of the count vectors of the matchings. Take the same convex combination
of their edge indicators and round it. This assumes positive edge weights
or edge indeterminates.

We can say more. Convert each count vector to the pair $`(B(1),C(1))`$,
writing $`(r,s)`$ for the result. These pairs determine the counts and
lie in a translate of the lattice

```math
L=\{(u,v)\in\mathbb Z^2:bu+cv=0\bmod m\}.
```

On any line through a pair, take a primitive direction **in this lattice**.
List the coefficients of $`P`$ at consecutive positions along the line
as $`a_0,\ldots,a_l`$, starting and ending at occupied positions.
Use 0 elsewhere. Then [2, Theorem 1.1] gives

- every finite minor of $`(a_{j-i})_{i,j\in\mathbb Z}`$ has
  nonnegative coefficients in the edge weights $`z_e`$, and
- for positive weights, $`\sum_i a_i t^i`$ has only negative real roots.

In particular the counts satisfy $`a_i^2\ge a_{i-1}a_{i+1}`$.
With three shifts we can take one line for **all** the possibilities.
Use the actual differences $`b,c`$ from the first offset before reduction.
The direction $`(c,-b)/\gcd(b,c)`$ is primitive even in $`\mathbb Z^2`$.
It changes the three counts by

```math
\frac{1}{\gcd(b,c)}(b-c,c,-b).
```

To see why the theorem applies, draw the honeycomb in the plane with
black vertices indexed by $`v\in\mathbb Z^2`$. Place white vertex $`v`$
at the centroid of the triangle of black vertices $`v,v-e_1,v-e_2`$,
and join it to them. Quotient by $`L`$. This is a torus on which the
indices correspond to $`bv_1+cv_2\bmod m`$. The edges from a black
vertex are exactly the three cyclic rules. Delete unwanted vertices
and edges. The difference of two matchings, orienting the first from
black to white and the other backwards, is a union of cycles. Its
net displacement in the covering plane is the difference of their
$`(r,s)`$ pairs since the centroid corrections cancel. This is the
homological height difference in [2]. For three offsets one may
instead quotient by just the displayed direction and use [1] on a
cylinder, separately in each residue class.

Here is a small application to the number of ways to insert leaves.
At offsets $`-2,0,3`$, on ten places, one can use zero, one or two
groups of three negative and two positive offsets. With all independent
weights set to one the polynomial is $`1+10t+t^2`$.
The middle coefficient counts single cycles. The two end coefficients
count the identity and the only possible permutation using just the
two nonzero offsets.

## When the ordinary determinant works

In a gap, both intervals are $`[0,n-1]`$. Form the matrix with entries
$`t_j`$ at $`(x,x+d_j)`$ when allowed, and zero otherwise. Under either
of the following assumptions, taking **absolute values of the individual
coefficients** of the determinant gives the permanent.

1. There are three offsets and the gcd of their differences is 1.
2. There are four offsets as in the rounding theorem with $`m=n`$.

The statement still holds if we keep separate edge weights. For three
offsets with arbitrary gcd $`g`$, first split into blocks. Inputs of a
given residue modulo $`g`$ can only serve outputs in the corresponding
translated residue. Blocks must be square. Divide out $`g`$ in each
block, renumbering the intervals from zero. Take absolute values
coefficient by coefficient **before** multiplying the block polynomials.

*Proof.* In case 2 use the honeycomb torus above. In case 1 take
$`m`$ a large multiple of $`n`$ exceeding the offset span. Two matchings
being compared on the interval can be extended to full matchings of
the torus. Repeat the first matching on every additional block of
size $`n`$ in both extensions, before subtracting the first offset
from all outputs. The extra edges cancel. Thus the relative sign is
unchanged. We may use all faces of the full honeycomb for the proof,
even those meeting forbidden edges.

Matchings with the same counts have difference of height zero.
A cycle of length $`2k`$ in their difference contributes sign
$`(-1)^{k-1}`$. A contractible cycle bounds a disk tiled by hexagons.
The other cycles come in parallel pairs bounding annuli. Indeed
disjoint essential simple curves on a torus have the same primitive
homology class up to sign, and the total is zero.

For a disk or such an annulus let $`2K`$ be its boundary length,
$`v`$ its number of interior vertices and $`f`$ its number of faces.
There are $`3f+K`$ edges. The interior vertices pair among themselves
in either matching, so $`v`$ is even. Euler's formula gives

```math
\chi=(v+2K)-(3f+K)+f=v+K-2f.
```

Thus $`K`$ is odd for a disk and even for an annulus. In either case
the product of signs on the boundary is positive. $`\square`$

### A coefficient of the squared Vandermonde

With no forbidden edges, let $`s_1,\ldots,s_n`$ list the required
offsets with multiplicity. Write $`\Delta(X)=\prod_{i<j}(X_j-X_i)`$.
For any number of offsets we have

```math
[X^{(n-1)\mathbf 1+s}]\Delta(X)^2
=(-1)^{\binom n2}\left(\prod_j w_j!\right)
 \sum_{\pi}\mathrm{sgn}(\pi),
```

where the sum is over permutations of the interval with the required
displacement multiset. In the two determinant expansions choose exponent
permutations $`n-1-r_i`$ and $`\pi(r_i)`$. The condition is
$`\pi(r_i)-r_i=s_i`$, leaving precisely the factorials for the choices
of $`r`$. This proves the identity.

In the two cases just proved, the coefficient is therefore an **exact
test**. Its absolute value divided by the factorial product counts the
completions. This is a way to use the polynomial behind the
[interpolation argument][cn] even when the actual lists are short.
See [3] for the related three-line circulant determinant and [4] for
missing coefficients of Vandermonde powers.

### Why the hypotheses matter

For $`n=30`$, take offsets $`(-9,-4,6)`$ with counts $`(2,15,13)`$.
The first four residue blocks modulo 5 have offsets $`(-2,-1,1)`$,
the last $`(-1,0,2)`$. With variables $`x,y,z`$ in that order the
six-by-six determinants are

```math
x^2 z^4-y^3 z^3,\qquad y^6+4x^2 y^3z+x^4z^2.
```

Up to a common sign, take four copies of the first times one of
the second. The desired coefficient cancels, $`4-4=0`$, although
eight assignments work.

For four offsets even gcd one is insufficient for the determinant
test if the torus has missing vertices. At $`n=11`$ take
$`(-6,-3,1,6)`$ with counts $`(2,3,3,3)`$. There are two even and
two odd permutations, listed here in image order.

```text
even  1 2 8 9 10 6 0 4 5  3 7
      6 7 8 0  5 2 3 1 9 10 4
odd   1 7 3 9 10 2 0 8 5  6 4
      6 7 3 9  1 2 0 8 5 10 4
```

The rounding theorem still applies with $`m=12`$.

## A closed formula with a zero offset

Suppose the three offsets are $`-a,0,b`$ for $`a,b>0`$ with no other
restrictions. Put $`g=\gcd(a,b)`$, $`A=a/g`$, $`B=b/g`$ and
$`l=A+B`$. The two nonzero counts must be $`Bt,At`$ respectively.
On $`n`$ consecutive places let $`n_i`$ count the places of residue
$`i\bmod g`$. The exact condition is

```math
0\le t\le C(n)=\sum_{i=0}^{g-1}\left\lfloor\frac{n_i}{l}\right\rfloor.
```

Indeed each residue class is invariant. Its counts balance separately,
so the number of places moving there is a multiple of $`l`$. Conversely,
within a residue class take any number of disjoint blocks of $`l`$
successive members. Rotate each block by $`B`$ indices, using $`+b`$
on the first $`A`$ and $`-a`$ on the last $`B`$. Fix the other places.

For example with offsets $`-4,0,6`$ on ten places, $`t=2`$ works.
On two separate intervals of five places each even $`t=1`$ fails.
This matters for the next insertion.

## Keeping another gap

Open $`n`$ places before $`g`$ at threshold $`k`$ as above. Use only
parents on the left. Can we insert a new leaf next at the cut after
$`h`$ of the new places, $`0\le h\le n`$?

Precisely $`n-h`$ new edges cross. The old edges of lengths less than
$`k`$ miss the cut, and those of lengths at least $`k+n`$ cross.
Thus the threshold must be $`k+h`$. The cut works exactly when each
new place and its length number are on the **same side** of $`h`$.
Delete all edges violating this condition before applying the rounding
theorem. For $`-a,0,b`$ simply replace $`C(n)`$ by
$`C(h)+C(n-h)`$. More generally we can preserve a list of cuts as
individual options for the next insertion by summing the capacities
of the intervening intervals.

The possible parents for the second insertion have labels
$`g-k`$ and $`g+k+2h-1`$ after the first. In particular we can
**make one of the new leaves into a star center**. It must occupy
place $`i=k+2h-1<n`$. Prescribe its parent by forbidding all its
other choices. The rounding theorem still applies. One successful
assignment allows any positive number of children there, as in the
[leaf reduction][reduce].

For instance take the path in traversal order
$`0,9,1,8,2,7,3,6,4,5`$. The gap before 7 has threshold 4.
At parents $`5,3,0`$ ask for $`3,5,2`$ leaves. Use offsets
$`-2,0,3`$, rotating places 3 through 7 forward by three within
that five-place block and fixing all others. The cut at $`h=2`$
survives. Place 7, at label 14, goes to parent 5 and can itself
take any number of children at this cut.

## Limits of the rounding argument

Here is why it matters whether reduction modulo the period identifies
two places. On six places with offsets $`(-2,-1,0,2)`$ keep only the
edges of the two permutations

```math
(0,1,4,5,2,3),\qquad (2,0,1,5,3,4).
```

Their average gives integral counts $`(1,2,1,2)`$. But their difference
is one alternating cycle, so there are only two matchings on this
support and neither has these counts. Without the edge restrictions
$`(0,3,1,5,2,4)`$ works. The four-offset theorem requires distinct
residues of the inputs modulo the chosen period, here at most four.

Putting parents on both sides is another change. Even two parents
can give the polynomial $`1+t^2`$ in one count, as in the
[reflected-pair test][two]. Three parents split between the sides
have a separate [ladder test][ladder].

## Checks and sources

[The script][check] constructs and checks integral roundings, compares
the signed and unsigned coefficients, tests the zero-offset formula
and verifies the examples.

```sh
uv run scripts/labeling-conjectures/check_dimers.py
```

1. Pavlo Pylyavskyy, [Cylindrical dimers and monomial immanants][cyl],
   arXiv:2611.29860, Theorem 1.1.
2. Pavlo Pylyavskyy, [Toric dimers and Schur positivity][tor],
   arXiv:2612.21013, Theorem 1.1.
3. Nicholas A. Loehr, Gregory S. Warrington and Herbert S. Wilf,
   [The combinatorics of a three-line circulant determinant][cir],
   arXiv:math/0312350.
4. Thien Le and Melanie Weber,
   [Powers of the Vandermonde determinant are eventually non-SNP][vand],
   arXiv:2607.23828.

[leaf]: graceful-leaf-extensions.md#the-problem
[entropy]: graceful-entropy.md
[height]: graceful-entropy.md#other-dimer-models
[gap]: graceful-gaps.md#which-gaps-work
[cn]: graceful-nullstellensatz.md#the-first-moment
[reduce]: graceful-gaps.md#a-reduction-to-leaves
[two]: graceful-leaf-extensions.md#two-parents
[ladder]: graceful-ladders.md
[det]: #when-the-ordinary-determinant-works
[check]: ../scripts/labeling-conjectures/check_dimers.py
[cyl]: https://arxiv.org/abs/2611.29860
[tor]: https://arxiv.org/abs/2612.21013
[cir]: https://arxiv.org/abs/math/0312350
[vand]: https://arxiv.org/abs/2607.23828
