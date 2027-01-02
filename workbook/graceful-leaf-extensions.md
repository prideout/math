# Graceful completion with prescribed leaves

- [The problem](#the-problem)
- [Keeping the length at each leaf](#keeping-the-length-at-each-leaf)
- [Two parents](#two-parents)
- [Two parents in one gap](#two-parents-in-one-gap)
- [One spare choice](#one-spare-choice)
- [A star with a prescribed labeling](#a-star-with-a-prescribed-labeling)
- [One interval of missing labels](#one-interval-of-missing-labels)
- [One new leaf per parent](#one-new-leaf-per-parent)
- [How many leaves must change together](#how-many-leaves-must-change-together)
- [References](#references)

## The problem

Delete some leaves of a tree. Keep the remaining tree $`H`$, the *core*,
and the number $`w_p`$ of leaves to restore at each vertex. Fix a labeling
of $`H`$ by distinct elements of $`[0,N]`$ giving distinct absolute edge
differences, where $`N`$ is the number of edges after restoration. We use
$`p`$ for the label of a vertex as well as for the vertex. Can we complete
this to a graceful labeling of the prescribed tree?

The unused labels $`U`$ and unused lengths $`D\subseteq[1,N]`$ have
size $`\sum_p w_p`$. We need triples

```math
(p,x,d),\qquad x\in U,\quad d\in D,\quad d=|x-p|,
```

using every $`x,d`$ once and each $`p`$ exactly $`w_p`$ times. This is
the matching problem in [1, §2] and in the [doubling construction][double]
when the core uses the even labels. It is more restrictive than
[completing to some graceful tree][super]. Even the rule that the new
vertices must be leaves matters.

There are two easy ways to get an exact test. One fixes the length at
each leaf label. The other allows just two parents and finds all possible
splits of the leaves. With arbitrarily many parents, even a star with
one interval of missing labels gives an NP-complete problem. These
conclusions concern a **fixed** labeling of the core. For the Graceful
Tree Conjecture we can choose that labeling.

For **three parents**, fix the side on which each parent takes
all its new leaves. With the same direction throughout we can
[round fractional assignments][dimer] and [bound the number][ent]
of completions. The rounding proof also covers certain sets of
four parents. With two parents taking leaves in one direction
and the third parent in the other, a [ladder test][ladder]
uses only sorting, forced edges and two sums.

For many parents we can still give exact tests in special cases.
With [one leaf per parent][fourcol] in one gap, and nonnegative
offsets, there is just one exception to the sum and parity test.
For [consecutive parents][cons] we classify the cuts that can
then take another insertion. [Interpolation][cn] handles prescribed
lists and sometimes forces the last missing length. A [cycle
construction][many] works in a single gap with enough leaves at
one parent. For [six possible parents][six] around that gap even
the small counts are understood. When many parents use [one
direction](graceful-padding.md) or [both](graceful-two-anchors.md)
we also have bounds for large counts depending on the span of the
offsets. For a [comparison of polynomial methods][poly] the
distinction between the fixed core and a whole tree is important.

## Keeping the length at each leaf

Fix a bijection $`d:U\to D`$. Each leaf $`x`$ can choose either parent
in the core at $`x\pm d(x)`$. Call the set of available parents $`P_x`$.
The test is

```math
\#\{x:P_x\subseteq S\}\le\sum_{p\in S}w_p
\qquad\text{for every set of parents }S.
```

Necessity follows by counting. For sufficiency make $`w_p`$ copies of
each parent. Any set of leaves has enough neighboring copies, by the
inequality for the union of their $`P_x`$. Use Hall's theorem.

For two choices draw an edge between the parents and orient it toward
the chosen one. Count singletons first. Two assignments with the same
counts differ on a balanced directed graph, which splits into directed
cycles. Reversing a cycle preserves every count. In particular there is
at most one solution when the graph of choices is a forest.

Here is what the [53-vertex example][boxes] looks like under this test.
In the first component, fix the two central attachments. The seven
remaining choices give the following graph.

```text
leaf       20     21     23     28     29     30     32
parents   6-34   1-41  12-34  22-34  22-36  14-46  17-47
```

It is a forest. The $`2^7`$ independent choices give $`2^7`$ different
vectors of counts **at the named core vertices**. At most one meets any
given prescription. We make no claim that the resulting unlabeled trees
are pairwise nonisomorphic.

## Two parents

Now leave the bijection $`U\to D`$ free and allow only parents $`a<b`$.
This generalizes the [complementary pairs in a double star][pairs] and
the argument in [Proposition 4 of the labeling workbook][p4]. Transfers
of symmetric pairs are classical [2]. Here we show they account for all
the freedom with two parents.

**Theorem.** *In time $`O(N)`$ we can either certify failure or find
nonnegative integers $`f,q`$ and $`\epsilon\in\{0,1\}`$ such that the
polynomial counting completions by the number of new leaves at $`a`$ is*

```math
z^f(1+z^2)^q(1+z)^\epsilon.
```

We count assignments of labels to parents, ignoring permutations of
siblings. Thus the attainable counts form an interval in steps of two,
or an ordinary interval if the midpoint is free. For distinguishable
leaves multiply the coefficient of $`z^i`$ by $`i!(|U|-i)!`$.

*Proof.* Join $`x\in U`$ to each of the **distinct** members of
$`\{|x-a|,|x-b|\}\cap D`$. We need a perfect matching of this bipartite
graph. A degree-zero vertex certifies failure. At degree one take the
only possible edge and delete its ends. Repeat on both sides. Record
each forced choice of $`a`$ in $`f`$. If a forced length allows both
parents, $`x=(a+b)/2`$. Set $`\epsilon=1`$ for this one free choice.

The two sides still have equal size. At termination every remaining
vertex has degree two, since no label had more than two neighbors.
Replace each label of degree two by an edge on its two lengths. In this
multigraph each component is a cycle, allowing two parallel edges.

Write $`s=b-a`$. Adjacent lengths either differ by $`s`$ or sum to $`s`$.
A length $`d`$ has at most one smaller neighbor, namely $`|d-s|`$ if
that is positive and smaller. The largest vertex on a cycle therefore
forces a parallel pair. The corresponding labels $`x,y`$ are reflections
of one another about $`(a+b)/2`$. Indeed the two distances determine the
label when ordered, since $`(x-a)^2-(x-b)^2`$ is strictly increasing in
$`x`$. Reversing the order reflects the label.

Both labels must attach to the same parent to avoid repeating a length,
and either parent works. This gives $`1+z^2`$ for each of the $`q`$ pairs.
A queue of vertices of degree at most one processes every edge only a
constant number of times. $`\square`$

For example take just the edge $`0,3`$ and restore two leaves. The
polynomial is $`1+z^2`$. One leaf at each end would give a path. That
path is graceful in the traversal order $`0,3,1,2`$, but cannot keep
$`0,3`$ on its middle edge.

## Two parents in one gap

Start instead with a graceful order. Suppose the edges crossing gap $`g`$
are exactly those of length at least $`k`$. Open $`t`$ places at that gap,
so by the [gap calculation][gap] the missing lengths are $`[k,k+t-1]`$.
We want positive counts at both parents.

Number the new places $`i=0,\ldots,t-1`$ from the left and subtract
$`k`$ from their lengths. A parent on the left offers $`i+u`$, one on
the right offers $`t-1-i+u`$. Its offset $`u`$ is its distance to the
nearest new place minus $`k`$.

**Same side.** Read the places from that side. The offsets must be
$`p,-q`$ with $`p,q>0`$, since the sum of the offsets used must be zero
and the two offsets are distinct. We need $`p+q\mid t`$, with
$`tq/(p+q)`$ leaves at the first parent and $`tp/(p+q)`$ at the second.
These conditions suffice.

Indeed the normalized lengths must permute $`[0,t-1]`$. Modulo $`p+q`$
they translate every input by $`p`$. The multiset of residues must be
unchanged. A nonempty proper initial segment of the cyclic order has a
unique first element after a gap, so it cannot be invariant under this
translation. This forces divisibility. Rotate each successive block of
size $`p+q`$ by $`p`$ to attain the required counts.

**Opposite sides.** At least one offset must be zero. Two strictly
positive offsets miss 0, and two strictly negative offsets miss $`t-1`$.
With opposite strict signs, either the first or last place has no valid
choice.

Reflect so the left offset is zero and call the right one $`u`$. The
right parent may take any subset of the places invariant under
$`i\mapsto t-1-i+u`$, leaving the identity on the others. This is also
necessary since the outputs at its places must be exactly those places.
There are $`r=\max(0,t-|u|)`$ places whose reflections are in range.
Thus any count up to $`r`$ works if $`r`$ is odd, and only the even
counts up to $`r`$ work if it is even.

With more parents the pairs can become longer cycles. There are
different tests for [offsets on one side][steps] and for [keeping a
second gap][second] during the insertion.

## One spare choice

There is also a useful test for a *partial* extension. Suppose there are
$`t`$ requested leaves, with parents $`p_i`$ already labeled. We may have
more than $`t`$ unused labels or lengths. Give each request a list of
available labels $`x`$ all on one side of $`p_i`$ and delete choices
whose length is already used. Write $`s_i=1`$ for a list to the right
and $`s_i=-1`$ for one to the left. Parents may repeat.

**List lemma.** *We can choose distinct labels with distinct lengths if
each remaining list has size at least $`t`$, with just one proviso. If
$`t`$ is even and an odd number of lists point left, one arbitrary list
must have at least $`t+1`$ choices. In this last case one list pointing
the other way may even have only $`t-1`$ choices.*

These are sufficient conditions. The extra choice really can be needed,
as for the edge $`0,3`$ with the two lists $`\{1,2\}`$. The lemma
sharpens the [distinct endpoints argument][lists] by using a second
coefficient in the exceptional case.

With all list sizes at least $`t`$, [an exact obstruction][cn] comes
from the first moment of the same polynomial. Failure requires two
odd groups, one parent in each, with identical lists of size $`t`$
closed under reflection about the midpoint of those parents. There
is also a [two-sided version][two] when lists straddle their parents.

*Proof.* Over the rationals put $`L_i=s_i(X_i-p_i)`$ and use

```math
F=\prod_{i<j}(X_j-X_i)(L_j-L_i).
```

By the Combinatorial Nullstellensatz, a nonzero top-degree coefficient
with every exponent smaller than the corresponding list size suffices.
Write $`b`$ for the number of negative signs. The two Vandermonde
determinants use permutations $`P,Q`$ of $`0,\ldots,t-1`$ as exponents.
For the coefficient with all exponents $`t-1`$ they are complementary,
so the product of permutation signs is constant. The remaining sign is
$`\prod_i s_i^{Q_i}`$. Thus the coefficient, up to sign, is

```math
b!(t-b)!\,[u^b](1+u)^{\lceil t/2\rceil}(1-u)^{\lfloor t/2\rfloor}.
```

This is nonzero except when $`t`$ is even and $`b`$ odd.

In that case raise the exponent at the longer list $`j`$ to $`t`$ and
lower that at the opposite list $`l`$ to $`t-2`$. Now the complementary
permutation must be transposed at $`j,l`$, with $`P_j=P_l+1`$. Indeed
the remaining two values of $`Q`$ are the two unused complements, and
only the transposition can work. The product of permutation signs is
again constant.

For $`P_l=0,\ldots,t-2`$ the two $`Q`$ values removed are consecutive.
They take one exponent of each parity. At the two special lists the sign
alternates with $`P_l`$, giving a sum of $`\pm1`$ over these $`t-1`$
choices. The contribution of the other lists is independent of $`P_l`$,
up to that common permutation sign, and equals

```math
(b-1)!(t-b-1)!\,[u^{b-1}](1-u^2)^{(t-2)/2}\ne0.
```

This proves the lemma. $`\square`$

For instance with $`t+1`$ labels and lengths left, impose the list
conditions on $`t`$ of the leaves. If **each** remaining pair of an
unused label $`x`$ and length $`d`$ admits a core parent $`x\pm d`$,
the last leaf can go somewhere on the core. This holds for the stars
with $`\max U<2\min U`$ below. In general the lemma gives no control
over the unused lengths. This matters if every parent is prescribed.

## A star with a prescribed labeling

Take a star centered at 0 on $`[0,N]\setminus U`$, with $`0\notin U`$.
The missing lengths are exactly $`U`$. Every extension below adds one
leaf at a specified parent for each missing label.

In all our examples $`L=\max U\le N/2`$. Thus every successful completion
retains the spokes longer than $`L`$. The [staircase theorem][stairs]
puts all of them in the component of the star at 0, even with those
long spokes fixed. There are two quite different questions inside this
component.

- Fix **all** the original spokes but allow any final shape. If
  $`\max U-\min U<\min U`$, no new edge can join two missing labels.
  Each must join one missing label to the core. Any permutation of
  $`U`$ can occur as the assignment of lengths, since $`x+d`$ is a
  core label for all $`x,d\in U`$. Slides keeping the core fixed
  preserve that permutation. Conversely any changes of parents with
  the same permutation are independent slides. There are $`|U|!`$
  components under these restricted slides.
- Fix the core and prescribe the **numbers** of leaves at the parents.
  Even deciding existence becomes hard. We give two separate reductions.
  The problem belongs to NP since a completed labeling is a certificate
  checkable by listing the labels and differences.

In both reductions the target has diameter at most four. Such trees are
known to be graceful [2, §2]. The computational difficulty comes from
the specified old labels.

## One interval of missing labels

**Theorem.** *Graceful completion of a fixed labeled star with prescribed
leaf counts is NP-complete even when the unused labels form one interval
and all parents of the new leaves are above it.*

Use the permutation sum problem [3, Theorem 23], as stated in [4, §3.1].
Given $`n`$ integers $`1\le s_i\le2n`$ summing to $`n(n+1)`$, are there
permutations $`\sigma,\tau`$ of $`[1,n]`$ with
$`\sigma(i)+\tau(i)=s_i`$ for each $`i`$?

Take $`N=4n`$ and $`U=[n+1,2n]`$. For each $`i`$, request one leaf at
$`2n+s_i`$. Repeated values give repeated requests. Its new label and
length must be of the form $`n+\sigma(i)`$ and $`n+\tau(i)`$. The parent
is higher than every new label, so their sum is the parent label.
This gives the permutation sum equations in both directions. The instance
has linear size in vertices. $`\square`$

This really is a single insertion into a graceful order. Close the gap
and the core is the ordinary gracefully labeled star. The sum condition
even ensures that the total of the new lengths is right for *every*
bijection. The difficulty is avoiding repetitions.

## One new leaf per parent

**Theorem.** *Graceful completion of a fixed labeled star stays
NP-complete if each vertex receives at most one new leaf. In this
construction the missing labels can have gaps.*

Use numerical matching with target sums, strongly NP-hard even for
distinct numbers [5, Corollary 8]. Given three sets $`A,B,C`$ of $`n`$
positive integers, partition them into triples $`a+b=c`$, one number
from each set. Write $`b_i,c_i`$ for the increasing lists of $`B,C`$.
Choose $`M`$ greater than twice every input number. Take $`N=10M`$ and
let the missing labels, hence also the missing lengths, be

```math
U=Q\cup P,\qquad Q=M+B,\qquad P=4M+C.
```

Request one new leaf at each of the following $`2n`$ distinct core labels.

```math
3M+a\quad(a\in A),\qquad
5M+b_i+c_i\quad(1\le i\le n).
```

The first group cannot take a label in $`Q`$. Its length would be
strictly between $`3M/2`$ and $`5M/2`$, outside $`U`$. These parents
must therefore take all of $`P`$. The differences are
$`M+c-a`$ and must exhaust $`Q`$, exactly the required matching.

Conversely any matching fills that group. Give the second group label
$`M+b_i`$ at parent $`5M+b_i+c_i`$, using length $`4M+c_i`$. This part
is forced. The largest parent is the sum of the largest remaining label
and length, then the same is true successively in decreasing order.

Take $`M`$ to be twice the maximum plus one. Strong NP-hardness allows
inputs with polynomially bounded numbers, so the explicit star has
polynomial size. $`\square`$

## How many leaves must change together

**Proposition.** *For every $`k\ge3`$, there is a labeled star and a
prescription of $`k`$ leaves at distinct parents with exactly two
completions. They differ on every new leaf, both in labels and in the
lengths at the parents.*

Take $`k`$ missing labels $`x_i`$ in a short interval, with all unordered
pair sums distinct even allowing repeated summands. For example put

```math
x_i=3k^3+i+2ki^2,\qquad 1\le i\le k.
```

Equality of pair sums gives equality of the sums of indices modulo
$`2k`$, hence exactly, since they lie in $`[2,2k]`$. Now the sums of
squares also agree, determining the unordered pairs. The largest label
is less than twice the smallest.

Take $`N=2\max_i x_i`$ and prescribe one leaf at each parent
$`x_i+x_{i+1}`$, cyclically. The new label and length at that parent
must be $`x_i,x_{i+1}`$ in some order. Orient the cycle edges from
label to length. Every vertex has indegree and outdegree one, leaving
just the two cyclic orientations. $`\square`$

For $`k=3`$ the smaller choice $`U=\{5,6,8\}`$ works. The parents
$`11,14,13`$ take either $`5,6,8`$ or $`6,8,5`$ in that order.
In general, no bound independent of $`k`$ on the number of leaves
relabeled per move suffices to connect the completions while keeping
the prescribed core and counts. Even a proof allowing a bounded number
of simultaneous slides would face this restriction if it had to keep
those data at every step.

## References

1. Bowen Liu, “A linear threshold for graceful leaf extensions of trees,”
   preprint (2026), [arXiv:2612.24069](https://arxiv.org/abs/2612.24069).
2. Matthew C. Superdock, “The graceful tree conjecture: a class of graceful
   diameter-6 trees,” senior thesis, Princeton University (2013), Chapter 2.
   [arXiv:1403.1564](https://arxiv.org/abs/1403.1564).
3. W. Yu, H. Hoogeveen and J. K. Lenstra, “Minimizing makespan in a
   two-machine flow shop with delays and unit-time operations is NP-hard,”
   *Journal of Scheduling* **7** (2004), 333–348. [Article][yu]
4. Nadja Betzler, Rolf Niedermeier and Gerhard J. Woeginger, “Unweighted
   coalitional manipulation under the Borda rule is NP-hard,” *IJCAI*
   (2011), 55–59. [Statement of the permutation problem][ijcai]
5. Heather Hulett, Todd G. Will and Gerhard J. Woeginger, “Multigraph
   realizations of degree sequences: Maximization is easy, minimization
   is hard,” *Operations Research Letters* **36** (2008), 594–596.
   [Article][hww], [manuscript with Corollary 8][hww8]

[double]: graceful-sliding/doubling.md#graceful-labelings-by-doubling
[super]: labeling-conjectures.md#completing-to-a-graceful-tree
[boxes]: graceful-sliding/counterexample.md#a-component-on-53-vertices
[pairs]: graceful-sliding/near-stars.md#double-stars
[p4]: labeling-conjectures.md#zero-at-a-chosen-vertex
[gap]: graceful-gaps.md#which-gaps-work
[stairs]: graceful-sliding/staircases.md#staircases-and-token-classes
[lists]: graceful-sliding/invariants.md#choosing-distinct-endpoints-and-lengths
[cn]: graceful-nullstellensatz.md#the-only-obstruction
[dimer]: graceful-dimers.md
[poly]: graceful-polynomial-methods.md
[ent]: graceful-entropy.md
[ladder]: graceful-ladders.md
[fourcol]: graceful-distinct-parents.md
[cons]: graceful-consecutive-parents.md
[two]: graceful-nullstellensatz.md#lists-on-both-sides
[steps]: graceful-nullstellensatz.md#filling-an-interval
[many]: graceful-mixed-gaps.md#when-only-completion-is-required
[second]: graceful-mixed-gaps.md#leaving-a-gap-for-a-specified-vertex
[six]: graceful-six-parents.md#both-sides-of-a-gap
[yu]: https://doi.org/10.1023/B:JOSH.0000036858.59787.c2
[ijcai]: https://ijcai.org/proceedings/2011/0021.pdf#page=2
[hww]: https://doi.org/10.1016/j.orl.2008.05.004
[hww8]: https://cedric.cnam.fr/~bentzc/INITREC/Files/CP7.pdf#page=6
