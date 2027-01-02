# Inserting leaves in a graceful order

- [A reduction to leaves](#a-reduction-to-leaves)
- [Which gaps work](#which-gaps-work)
- [Attaching a rooted tree](#attaching-a-rooted-tree)
- [Several parents at once](#several-parents-at-once)
- [Keeping siblings together](#keeping-siblings-together)
- [Subdividing a prescribed edge](#subdividing-a-prescribed-edge)
- [Two stars and a path](#two-stars-and-a-path)
- [Labeling the path](#labeling-the-path)
- [The shorter cases](#the-shorter-cases)
- [The other leaves](#the-other-leaves)
- [Internal vertices](#internal-vertices)
- [The first vertex after the junction](#the-first-vertex-after-the-junction)
- [Finishing the case of large stars](#finishing-the-case-of-large-stars)
- [A path on a small diameter tree](#a-path-on-a-small-diameter-tree)
- [Gaps in the six slide components](#gaps-in-the-six-slide-components)
- [Consequences](#consequences)
- [Checks](#checks)
- [References](#references)

## A reduction to leaves

The **Graceful Tree Conjecture** says that every tree with $`m`$ edges has
a bijection of its vertices with $`[0,m]`$ giving the absolute edge
differences $`1,\ldots,m`$ once each. All intervals here are integer
intervals. In a *graceful order* the vertices are listed by increasing
label.

Fix a vertex $`r`$ of a tree $`H`$. We ask for a graceful order of $`H`$
in which inserting a new leaf at $`r`$ gives a graceful order of the larger
tree. The old vertices keep their relative order. We may choose the order
of $`H`$ afresh for each $`r`$. Pegg suggested this operation and
Weisstein [1] reports that it works for every rooted tree through
22 vertices.

**Reduction.** *For the Graceful Tree Conjecture it suffices to answer
yes when $`H`$ is graceful and $`r`$ is a leaf whose eccentricity is at
least $`\mathrm{diam}(H)-1`$.*

Take a diameter of length $`D\ge3`$ in the target tree $`T`$. All neighbors
of its second vertex $`r`$ except the third vertex are leaves, since a
longer branch would increase the diameter. Delete **all** those leaves.
Now $`r`$ is a leaf of the remaining tree $`H`$, at distance $`D-1`$ from
the far end, and $`\mathrm{diam}(H)\le D`$. By induction $`H`$ is graceful.
A gap that takes one leaf at $`r`$ takes the whole deleted set, by the lemma
below. Stars and the one-vertex tree start the induction.

A label of 0 at $`r`$ suffices, by putting the new leaf last. There are
infinitely many examples where 0 is impossible. We give a construction for
[every vertex of a family](#two-stars-and-a-path) containing all of
Van Bussel's proposed exceptions to 0-rotatability [2]. This proves
[the gap property through diameter five](#consequences). In fact
[any path attached to such a tree](#a-path-on-a-small-diameter-tree)
admits insertion at every vertex of the path. We can also
[put leaves along that path][cat] and still insert at its tip. Both
conclusions extend to any starting vertex of the [whole two-star
family][rot], with no diameter bound.

## Which gaps work

Use the [positions of the sliding workbook][intervals]. For length $`d`$,
let $`p_d`$ be its lower endpoint. Its edge crosses precisely the gaps

```math
I_d=[p_d+1,p_d+d].
```

A gap $`g\in[0,m+1]`$ is just before old label $`g`$. Use $`g=m+1`$ for
the gap at the end. Write $`x`$ for the label of the proposed parent and
define the *threshold* $`k=g-x`$ for $`x<g`$, or $`k=x+1-g`$ for
$`x\ge g`$. It is the distance from the parent to a single new label.

**Gap lemma.** *For any $`t\ge1`$, insert a block of $`t`$ leaves at $`x`$
in gap $`g`$, adding $`t`$ to each old label at least $`g`$. This works if
and only if*

```math
\{d:g\in I_d\}=[k,m].
```

The new lengths are exactly $`[k,k+t-1]`$. An old length goes up by $`t`$
precisely when it crosses the gap. This proves sufficiency. Conversely,
the least crossing length below $`k`$, if there is one, would disappear.
Starting with $`d=k`$, each $`d\le m`$ must cross. Otherwise it repeats a
new length for $`d<k+t`$, or the shifted length $`d-t`$ for $`d\ge k+t`$.
This proves necessity, even for a block longer than the old tree.
For $`t=1`$ this is the test for ordinary gracefulness in [4, §§5, 7].

Thus we can read off all working pairs of gap and parent in linear time.
Mark the union

```math
\bigcup_{1\le d<m}(I_d\setminus I_{d+1}).
```

These are exactly the gaps where the crossing lengths fail to form a
final interval. Each difference is a union of at most two intervals. Count
coverage by adding 1 at an interval's start and subtracting 1 just past
its end, then taking running sums. Count coverage by the $`I_d`$ in the
same way. At an unmarked gap with coverage $`s`$, take $`k=m+1-s`$. The
possible parents have labels $`g-k`$ and $`g+k-1`$, discarding labels out
of range. In particular every gap is unmarked exactly for a
[staircase][stairs], since this says $`I_d\subset I_{d+1}`$ for every
$`d<m`$.

The quantifier over orders matters. On the path in order of traversal
$`3,0,4,2,1`$ the gaps $`1,2,3,4`$ have crossing sets
$`\{3,4\},\{1,3,4\},\{2,3,4\},\{2,4\}`$. Neither working interior gap
permits parent 2. Both exterior gaps require an extreme. This is the
smallest donor in [3, Theorem 2]. The same path in traversal order
$`2,3,1,4,0`$ would place its second-to-last vertex at an extreme.

The same scan gives an [exact test for successive families][hist]
on a growing path. When every individual step must preserve the
order, even a path of three new vertices forces the starting
parent to be an extreme or next to an all-crossing gap.

## Attaching a rooted tree

A small threshold lets us put more than siblings in one gap. Start with
a working pair $`(x,g)`$ of threshold $`k`$ and a rooted tree $`R`$ with
$`t\ge1`$ edges. Identify its root with $`x`$ and put its other vertices
in the $`t`$ new places at $`g`$. This keeps the old order.

**Criterion.** *The attachment works if and only if we can give the
root label 0 and the other vertices the labels $`[k,k+t-1]`$ so that
the edge lengths are also $`[k,k+t-1]`$, once each.*

Indeed, measured from the old parent after opening the gap, these are
exactly the available distances, increasing or decreasing according
to the side of the parent. Distances between new vertices are unchanged
by this translation or reflection. The missing lengths are precisely
this interval by the [gap lemma](#which-gaps-work).

For $`k=1`$ this asks for an ordinary graceful labeling with 0 at the
root. In general the largest $`\min(k,t)`$ lengths must all occur at
the root since the other labels span only $`t-1`$.

Some trees can be inserted for $`k>1`$ **without** extra leaves.
One can [move branches](graceful-branch-transfer.md) from the root
to the vertex of maximum label and add $`k-1`$ to all positive
labels. Two reflection identities on sets of labels characterize
the allowed moves. This includes examples of unbounded height.

### How many extra leaves suffice

Suppose a rooted tree with $`s\ge1`$ edges has a **positive consistent
labeling** [7, §2]. Its root has label 0 and its distinct positive
labels form the set of edge lengths. Write $`L`$ for their maximum.
Then we can attach that tree together with $`w`$ extra leaves at $`x`$
provided

```math
w\ge k(L-1)+1-s.
```

Multiply all its labels by $`k`$. The positive labels now fit in
$`[k,k+s+w-1]`$. Give the remaining labels to the extra leaves. Each
supplies its own length.

In particular if the new tree admits a graceful labeling with 0 at
its root, $`(k-1)(s-1)`$ leaves suffice. The linear span bound
$`L\le10^{106}s`$ reported in [8, Theorem 1.4] would give a bound linear
in $`s`$ for an arbitrary new tree at any fixed threshold. It is the size
of the **new** tree that enters, however large the old one may be.

If the attached tree has height at most two we have a [bound
independent of its size][groups]. At $`k\ge2`$ we may attach an
arbitrary group of stars together with $`9(k-1)`$ direct leaves.
If any star has at least $`k`$ children, $`k+2`$ suffice. The
[third vertex of a diameter][third] is a place to apply this.
With some prescribed child labels we can also [choose the centers
from lists][clists].

### Stars on the far side of the gap

For trees of height two we can be more precise. Take $`q`$ neighbors
of the root with $`S`$ leaf children altogether, so $`t=q+S`$. Give
the children the labels $`U=[k,k+S-1]`$ and their parents the $`q`$
higher labels. Put $`M=2k+S-1`$.

We need a permutation $`\pi`$ of $`U`$ whose displacements $`u-\pi(u)`$
give the offsets $`p-M`$ of the parents, each repeated according to its
number of children. Indeed give $`u`$ to parent $`p=M+u-\pi(u)`$. Its
length $`M-\pi(u)`$ runs through $`U`$, and this argument reverses.
In particular the sum of offsets with multiplicity must vanish.

- When $`q=k`$ this assignment of the higher labels to the parents
  is forced, as they must supply the $`k`$ largest lengths. The offsets
  are all nonpositive. Thus **only one** parent can have children,
  and giving it label $`M`$ works by reflection.
- When $`k=2`$ the zero sum is sufficient for the indicated placement,
  for every $`q`$. The available offsets start at $`-1`$. Group each
  positive offset $`d`$ with $`d`$ copies of $`-1`$. On $`d+1`$ consecutive
  places cycle each to the next and the last to the first. Fix the
  places for offset 0.

In particular to attach one star with the root at a leaf and at least
one further leaf, **exactly** $`k-1`$ extra leaves at the root suffice
and fewer are impossible. Further extra leaves can always use the
highest remaining labels.

**Paired counts.** *For $`0\le r\le k-1`$, take $`k+r`$ neighbors.
One can have any number of children. Another $`2r`$ can have any
counts occurring in equal pairs. The others are leaves.*

Use label $`M`$ for the first neighbor and $`M\pm i`$ for the pairs,
$`1\le i\le r`$, ordering their counts $`d_1\ge\cdots\ge d_r`$. All
these labels are available. To supply the $`j`$th child of each parent
in a pair that needs it, let $`l`$ be the number of pairs with
$`d_i\ge j`$. Use a fresh interval of $`2l`$ consecutive places.
Number them locally from 1 and take

```math
\pi(i)=2i\bmod(2l+1),\qquad 1\le i\le 2l.
```

This permutes the nonzero residues. The displacements are
$`-1,\ldots,-l`$ followed by $`l,\ldots,1`$. Use the identity at
the remaining places to serve the parent $`M`$. $`\square`$

For example, the [tip construction](#two-stars-and-a-path) at the end
of the path in $`H(a,b,h)`$ for $`h\ge3`$ has $`k=2`$ or 3. For $`k=2`$ we can
attach three stars with leaf counts $`u,v,v`$. For $`k=3`$ we can
attach five with counts $`u,v,v,w,w`$. In each case join their centers
directly to the tip. This gives ordinary graceful labelings for
arbitrarily large counts, keeping the chosen order of the old tree.

The [two-path criterion][disp] decides this placement at $`k=3`$
even for unpaired counts. In particular we can attach [arbitrarily
many stars with distinct counts][unequal] at the tip. One example
uses four stars with counts $`9,2,1,4`$ and works for either value
of $`k`$. For larger thresholds an [interval of offsets][interval]
can likewise make the weighted sum sufficient.

## Several parents at once

Choose distinct interior gaps $`g_i`$ with working parents $`x_i`$ and
thresholds $`k_i`$. The thresholds are distinct. Knowing the crossing
edges determines the side of every vertex by following its path from 0.
This determines the gap.

**Simultaneous insertion.** *Arbitrary nonnegative numbers of leaves can be
inserted at the chosen pairs in a single expansion if and only if, for all
$`i\ne j`$, the new edge at $`g_i`$ crosses the old cut at $`g_j`$ precisely
when $`k_j<k_i`$.* Here the crossing test puts the new leaf at $`g_i`$ on
the left of $`g_j`$ if $`g_i<g_j`$, and on the right otherwise.

Indeed, for block sizes $`t_i`$, old length $`d`$ becomes
$`d+\sum_{k_i\le d}t_i`$. This leaves a block of $`t_i`$ missing lengths
starting at $`k_i+\sum_{k_j<k_i}t_j`$ for each $`i`$. The crossing test
says exactly that the new lengths fill these blocks. For necessity take just
one leaf each at two gaps, say $`k_i<k_j`$. Only the first can supply
$`k_i`$, so it must avoid the second cut. The other must then supply
$`k_j+1`$, so it must cross the first.

For example, take gaps in increasing order with strictly decreasing
thresholds. At each gap use the parent on the right if it exists. These
choices always work together. For $`g_i<g_j`$ the old edge of length
$`k_i`$ crosses both cuts. Its upper endpoint is at most $`g_i+k_i-1`$,
so this parent is on the right of $`g_j`$. The new edge at $`g_j`$ stays
entirely to the right of $`g_i`$.

In a **single** working gap we can instead interleave children of
several parents. The [cycle construction][mixed] gives an exact
criterion when there are enough leaves at one working parent. It
can also keep a gap for the next parent, even allowing [some of the
terminal leaves][early] to be inserted in the first round. For the
[three nearest offsets on each side][sixp] we have an exact test
without a large count assumption.

In particular there are bounds independent of all the other
counts when the requests are [on one side][pad] or [one parent
on each side][anchors] has enough leaves. The latter covers
arbitrary offsets of either sign on both sides.

For [one leaf at each of several parents][distinct-p], nonnegative
offsets give a sum and parity test with a single exception on eight
places. For consecutive offsets starting at zero on both sides we
can list [all the next gaps][consecutive-p]. With arbitrary counts
at three parents in the gap we have exact tests for [one side][dimer-p]
and [both sides][ladder-p].

## Keeping siblings together

There is a sharp limit to this method even if we can choose a completely
new order of the old vertices.

**Theorem.** *Let $`H`$ be a tree. For every choice of the numbers of new
leaves to attach at its vertices, can we gracefully label the enlarged
tree with the new leaves at each vertex forming one consecutive block of
labels? This holds if and only if $`H`$ is a path.*

For the negative direction we give explicit counts. No hypothesis is
made on the old labels. Even the relative order can depend on the counts.
For instance, at the four vertices of a three-leaf star request
$`4,8,16,32`$ leaves respectively. The 64-vertex result is graceful by
the diameter-four theorem, but some siblings must be separated in any
graceful order. Here we only group the newly attached leaves.

**One choice of sizes tests them all.** Number the vertices of $`H`$
from 0 to $`m`$ and request $`t_i=(m+1)2^i`$ new leaves at vertex $`i`$.
Suppose we have such a labeling. Write the vertex order as a list of
old vertices and blocks. We claim the same list works with *arbitrary*
nonnegative block sizes, including zero.

Indeed each old edge gives a single length, written as a half-open unit
interval, and the edges to a block of size $`t_i`$ give a half-open
interval of $`t_i`$ successive lengths. Each endpoint has the form

```math
b+\sum_{j\in S}t_j,\qquad 1\le b\le m+1.
```

For an old edge count the intervening blocks and use its distance in
the compressed order, adding one for the upper endpoint. For a new
block use the distance to the nearest place with all other blocks
removed, count intervening blocks, and include the block itself for
the upper endpoint.

The intervals partition $`[1,m+1+\sum_i t_i)`$. At the chosen sizes,
each endpoint uniquely determines $`b`$ by reduction modulo $`m+1`$,
then $`S`$ by binary expansion. So each equality between consecutive
endpoints, including the two outer boundaries, is an identity in the
block sizes. The same intervals still fit in the same order after any
change of sizes. This proves the claim.

**Necessity.** Set all sizes to zero. The old order is graceful.
Restoring one block at a time gives a working gap for every vertex.
Two blocks cannot be in the same gap. If so, their parents would be
on opposite sides at the same threshold $`k`$. Giving just those two
blocks size one would repeat length $`k`$ or $`k+1`$ according to their
order. Nor can both exterior gaps be used. Taking one leaf at each
would repeat length $`m+1`$.

Thus we use all $`m`$ interior gaps and one exterior gap. The old order
is a staircase, and the interior thresholds are $`1,\ldots,m`$. Write
$`e_d`$ for its edge of length $`d`$. From $`e_{d-1}`$ to $`e_d`$ the
interval grows by one place at one end. The new gap has threshold $`d`$.
For $`d\ge2`$ its new leaf edge must cross the gap of threshold 1 by
[simultaneous insertion](#several-parents-at-once). Therefore the parent
must be the far endpoint of $`e_d`$, the vertex shared with $`e_{d-1}`$.
This gives $`m-1`$ distinct nonleaves. A tree with at most two leaves
is a path.

**Sufficiency.** Give the path the alternating order
$`0,m,1,m-1,\ldots`$ along its traversal. This is a staircase. At
thresholds $`2,\ldots,m`$ take the shared endpoints just described.
They are exactly the internal vertices. At threshold 1 take the terminal
leaf of the traversal. Each new edge crosses precisely the other cuts
of smaller threshold, as its old edge did. Give the starting leaf 0
the final exterior gap. Its new edges cross every interior cut, so we
can insert its block last. For the one-vertex path just use a star.
$`\square`$

The obstruction is to **one block per parent**. The
[two-parent calculation](graceful-leaf-extensions.md#two-parents-in-one-gap)
shows how to interleave two families of siblings in one gap.

## Subdividing a prescribed edge

Here is the degree-two version. Insert a vertex in a gap $`g`$ of a
graceful order, replacing the old edge of length $`d`$ by a path of
two edges through the new vertex. Keep the relative order as before.

**Proposition.** *A gap admits subdivision of at most one old edge.
All the possibilities over all gaps can be listed in $`O(m)`$ time.*

Write $`C=\{j:g\in I_j\}`$. One new length must belong to $`[1,d]`$ and
one to $`[d+1,m+1]`$. Indeed the $`d-1`$ shorter old edges stay in the
first interval and the $`m-d`$ longer ones stay in the second. This is
the one-edge case of [4, §7]. In particular the gap cannot separate the
ends of the old edge. Otherwise the new lengths sum to $`d+1`$.

Thus the endpoints are on the same side and the new lengths are
$`a,a+d`$, with $`1\le a\le d`$ and $`a+d\le m+1`$. Filling the two
intervals in order shows that the exact condition is

```math
C=[a,d-1]\cup[d+a,m].
```

In each interval, edges shorter than the new length must keep their
length and the rest must gain one. This also proves sufficiency provided
the actual new lengths at the edge of length $`d`$ are as specified.

Consequently $`a=(m+1-|C|)/2`$ and $`d`$ is the first missing length
at or above $`a`$. To find it, count the indices $`j\in C`$ with
$`j+1\notin C`$, $`j<m`$. Call these descents. The interval marking
[above](#which-gaps-work) already counts them. Also add their indices
instead of 1 to a second array, so we know the index in case of just
one descent. Reject nonpositive or nonintegral $`a`$.

- With no descent, $`C=[2a,m]`$, so try $`d=a`$.
- With one descent at $`j`$, try $`d=j+1`$ and require $`a\in C`$,
  $`a-1\notin C`$ and $`a\le j`$. This forces the first interval, and
  its size and the absence of further descents force the second.
- More than one descent is impossible.

Test the bounds and the two distances at the candidate edge. Membership
of $`i`$ in $`C`$ just tests $`g\in I_i`$ for $`1\le i\le m`$. This
takes constant time per gap. $`\square`$

With no descent the operation has a simple interpretation in the
[slide graph][slides]. First insert a leaf at the farther endpoint, at
distance $`2d`$. Slide the old edge of length $`d`$ from the farther
endpoint to the new vertex, keeping the nearer endpoint. This changes
the leaf to a subdivision vertex. A gap with one descent can permit a
subdivision even though it permits **no** leaf insertion.

Take the path in traversal order $`3,2,0,4,1`$. At gap 3 the crossing
lengths are $`1,3,4`$. We get $`a=1`$ and $`d=2`$. Subdivide the edge
from 2 to 0 to get the graceful path $`4,2,3,0,5,1`$.

For a least nongraceful tree, suppressing **any** vertex of degree two
would have to give a graceful tree in which the resulting edge fails
this test in every order. This is a second necessary condition alongside
[the leaf reduction](#a-reduction-to-leaves).

## Two stars and a path

Let $`H(a,b,h)`$ have edges $`Ac,Bc`$, with $`a,b\ge1`$ leaves at
$`A,B`$, respectively, and a path $`c=v_0,v_1,\ldots,v_h`$ of length
$`h\ge0`$. It has $`m=a+b+h+2`$ edges. We also use vertex names for their
labels when giving an order.

**Theorem.** *At any chosen vertex of $`H(a,b,h)`$ we can insert a
block of any number of new leaves in a graceful order. If $`h\ge3`$
we can insert at $`v_h`$ with at most two old edges failing to cross
the gap.*

The same order works for all block sizes at the chosen vertex. It may
depend on the vertex. To see the issue, take $`a=2,b=1`$.
The center $`c`$ cannot have label 0 for $`h=0`$ [2, Theorem 2.54].
Consequently $`v_h`$ cannot have label 0 for any $`h`$. Indeed a leaf
labeled 0 must have its neighbor labeled $`m`$. Removing it and replacing
each surviving label $`x`$ by $`m-x`$ puts 0 at the neighbor. Repeat down
the path.

**Comparison with modular insertion.** The construction in [5, Theorem 1]
always inserts a leaf using signed residues. It shifts the old labels up
one, chooses their signs and gives the new leaf residue 0. At a prime
modulus $`2|V(H)|+1`$ it can give an ordinary graceful labeling by an
affine change and taking absolute residues exactly when the parent can
receive an extreme label in some old order [5, Corollary 3].

For every prime $`p\ge13`$, put $`h=(p-13)/2`$ and take $`H(2,1,h)`$.
This tree has $`h+6`$ vertices. Thus its modulus is $`p`$, and the tip
above can never have an extreme label, by complementation. The gap
construction works at this tip for **every** such prime. The case
$`p=13`$ is the example of [5]. Here $`A=0,B=1,c=3`$ with leaves
$`4,5`$ at $`A`$ and $`2`$ at $`B`$ already allows insertion at $`c`$
in gap 1.

We first give the proof for the tip $`v_h`$, including $`v_0=c`$.
Interchange $`A,B`$ as necessary so that $`a\ge b`$.

## Labeling the path

Suppose $`h\ge3`$, temporarily excluding 5. Use

```math
A=0,\qquad B=2,\qquad c=b+h+2.
```

Give the leaves at $`A`$ the labels $`[c+1,m]`$, and those at $`B`$ the
labels $`[h+2,c-1]`$. Give $`v_1,\ldots,v_h`$ the entries of a list
$`P_h`$ increased by 1. The list starts at 0 and uses
$`[0,h]\setminus\{1\}`$. Thus $`v_1=1`$. The edges at $`c`$ have lengths
$`c,c-2,c-1`$. The two sets of leaves use lengths $`[c+1,m]`$ and
$`[h,c-3]`$. All these edges cross any gap in $`[3,h+2]`$.

It remains to make the successive differences of $`P_h`$ be
$`1,\ldots,h-1`$, and arrange a gap $`L`$ for its last entry. Use
$`g=L+1`$ in the original labels. In the table a minus sign marks a
difference whose edge stays on one side of $`L`$. The other edges cross.
In every row the distance of the last entry to the inserted label is
exactly $`k`$, and just the lengths below $`k`$ have minus signs.

```text
 h   P_h                       L   k   differences
 3   0 2 3                     2   2   2 -1
 4   0 3 2 4                   2   3   3 -1 -2
 6   0 5 2 6 4 3               5   2   5 3 4 2 -1
 7   0 6 3 7 2 4 5             4   2   6 3 4 5 2 -1
 8   0 7 3 8 2 5 4 6           4   3   7 4 5 6 3 -1 -2
11   0 10 3 11 2 8 5 9 4 6 7   6   2   10 7 8 9 6 3 4 5 2 -1
```

**Adding six vertices.** For every remaining $`h`$, use

```math
P_h=(0,h-1,2,h,4,h-2,\ P_{h-6}+3).
```

Increase $`L`$ by 3 and keep $`k`$. The translated list uses
$`[3,h-3]\setminus\{4\}`$ and starts at 3. The six new differences,
including the join to 3, are

```math
h-1,\quad h-3,\quad h-2,\quad h-4,\quad h-6,\quad h-5.
```

They all cross the new gap, since $`2\le L\le h-6`$ before translation.
The previous differences and crossing tests are unchanged. The table has
a start for each residue class modulo 6, so the gap lemma finishes this
case. This uses the idea of putting the longest edges at the two ends of a
[staircase][stairs], leaving a smaller copy of the same problem inside.

## The shorter cases

Here are the five remaining constructions for the tip. In each one
$`A=0`$. After the listed labels, give the remaining leaves at $`A`$
the interval $`[c+1,m]`$. All these extra edges cross the stated gap.
The number of remaining leaves is nonnegative since $`a\ge b\ge1`$.

**No path.** Set $`B=1`$, $`c=b+2`$. Give the leaves at $`B`$ the
labels $`[2,b+1]`$. Only the edges at $`A`$ cross $`g=1`$, with lengths
$`[c,m]`$. The lengths at $`B`$ are $`[1,c-1]`$. Use $`k=c`$.

**One edge, odd $`b`$.** Set $`B=b+3`$, $`c=b+4`$, $`v_1=1`$.
Give the leaves at $`B`$ the labels $`[2,b+1]`$ and one leaf at $`A`$
the label $`b+2`$. The leaves at $`B`$ use $`[2,b+1]`$ in reverse order,
and $`Bc`$ has length 1. With $`g=(b+5)/2`$, just the lengths
$`[1,g-2]`$ stay on one side. Use $`k=g-1`$.

**One edge, even $`b=2s`$.** Set $`B=1`$, $`c=3s+4`$,
$`v_1=2s+3`$. Give the leaves at $`B`$ the labels
$`[2,s+1]\cup[2s+4,3s+3]`$, and give $`s+1`$ leaves at $`A`$ the
labels $`[s+2,2s+2]`$. At $`g=s+2`$, the first block at $`B`$ and
$`cv_1`$ give the noncrossing lengths $`[1,s+1]`$. The displayed block
at $`A`$, the second block at $`B`$, then $`Bc,Ac`$ give
$`[s+2,c]`$ in order. Use $`k=s+2`$.

**Two edges.** Set $`B=1`$, $`c=2b+4`$, $`v_1=b+2`$, $`v_2=2b+3`$.
Give the leaves at $`B`$ the labels $`[2,b+1]`$ and $`b`$ leaves at
$`A`$ the labels $`[b+3,2b+2]`$. At $`g=b+3`$ only the leaves at $`B`$
stay on one side, with lengths $`[1,b]`$. The two path edges use
$`b+2,b+1`$ and $`Bc,Ac`$ use $`2b+3,2b+4`$. Use $`k=b+1`$.

**Five edges.** Set $`B=2`$, $`c=b+8`$, and use $`3,6,4,5,1`$ on the
path after $`c`$. Give the leaves at $`B`$ the labels $`[7,b+6]`$ and
one leaf at $`A`$ the label $`b+7`$. The four edges after $`v_1`$ have
lengths $`3,2,1,4`$. The leaves at $`B`$ give $`[5,b+4]`$, followed by
$`cv_1,Bc`$, the extra leaf at $`A`$ and $`Ac`$. Just lengths 1 and 2
stay on one side of $`g=4`$. Use $`k=3`$.

## The other leaves

Take a leaf $`r`$ at $`A`$, now allowing either order of $`a,b`$. Delete
$`r`$. We will put 0 at $`A`$ in the smaller tree. Then give $`r`$ label
$`m`$ to restore the original tree. It admits insertion at $`r`$ using
$`g=0`$. The argument applies at $`B`$ by symmetry.

For $`h=0`$ and $`h\ge3`$, the constructions with $`c=b+h+2`$ work
even with no leaves left at $`A`$. For $`h=5`$ use $`P_5=(0,4,3,5,2)`$
in the path construction. It has differences $`4,1,2,3`$, and we no
longer need a gap at the tip. For $`h=1`$, take $`c=b+3`$, $`B=2`$ and
$`v_1=1`$. Give the leaves at $`B`$ the labels $`[3,b+2]`$. In each case
the remaining leaves at $`A`$ get $`[c+1,m-1]`$.

For $`h=2`$ and $`a\ge2`$, take $`c=b+5`$, $`B=1`$, $`v_1=b+4`$,
$`v_2=2`$. Give the leaves at $`B`$ the labels $`[3,b+2]`$, and those
left at $`A`$ the label $`b+3`$ and $`[c+1,m-1]`$. The path gives
lengths 1 and $`b+2`$, the leaves at $`B`$ give $`[2,b+1]`$, and the
remaining lengths follow in order. Finally if $`h=2`$ and $`a=1`$, the
path $`c,A,r`$ can simply exchange roles with $`c,v_1,v_2`$. Use the
two-edge construction with $`r`$ as the tip.

## Internal vertices

In fact the [junction][junction] can receive 0 for $`h\ge1`$, and
[every vertex preceding the tip][rot] can receive 0. We give the
direct gap arguments here as they also control the placement of
the leaves.

Both star centers can receive 0. Use the orders just given, putting
$`A=0`$ and filling the interval above $`c`$ with all the available
leaves at $`A`$ except the one at $`b+3`$ when $`h=2`$. This works
even for $`a=1`$. Interchange the stars for $`B`$.
For $`c`$ take gap 1 in the orders with $`c=b+h+2`$, or $`c=b+3`$ for
$`h=1`$. The edges at 0 use $`[c,m]`$. For $`h=2`$, use the
[two-edge construction](#the-shorter-cases) with $`a\ge b`$. Move the
gap one place to the left, to $`g=b+2`$. Now only $`Bc`$ and the edges
at $`A`$ cross. They use $`[b+3,m]`$, as required for $`c=2b+4`$.

The penultimate vertex $`v_{h-1}`$ for $`h\ge2`$ is immediate. Use
insertion at the tip of the path one edge shorter. If a block of two
leaves can be inserted there, we can insert them one at a time, calling
the first one $`v_h`$.

For $`2\le j\le h-2`$ use the lists $`P_h`$ of the [path
construction](#labeling-the-path), this time seeking a gap at entry
$`j`$, counting from 1. Call a pair $`(h,j)`$ possible if some such list
works with $`2\le L\le h`$. A list alone, without a gap requirement,
exists for every $`h\ge3`$, including 5.

In addition to the six-entry prefix above we may use four entries,

```math
P_h=(0,h-1,3,h,\ P_{h-4}+2).
```

The four new differences are $`h-1,h-4,h-3,h-2`$. They all cross any
old gap translated up by 2, since it lies in $`[4,h-2]`$. Thus if
$`(h-4,j-4)`$ is possible, so is $`(h,j)`$. Some entries of the prefixes
themselves also have working gaps. Here are the choices, in the
unshifted list.

| Prefix | Assumption | $`j`$ | $`L`$ | $`k`$ |
| ---: | :--- | ---: | ---: | ---: |
| 4 | $`h\ge7`$ | 3 | $`h-1`$ | $`h-4`$ |
| 4 | $`h\ge7`$ | 4 | 2 | $`h-1`$ |
| 6 | $`h\ge9`$ | 2 | 3 | $`h-3`$ |
| 6 | $`h\ge9`$ | 5 | $`h-2`$ | $`h-6`$ |
| 6 | $`h\ge9`$ | 7 | $`h-1`$ | $`h-4`$ |

In each row the translated list stays on one side. The row for 7 uses
its first entry, which is 3. The remaining starting cases follow by
taking successive differences here.

```text
h     list                 j  L
4     0 3 2 4              2  3
5     0 4 3 5 2          2,3  4
6     0 5 2 6 4 3          2  3
                           4  2
7     0 6 2 7 4 5 3        2  3
                           5  5
8     0 7 2 8 4 5 3 6      2  3
                           5  5
```

This handles $`j\le5`$ except $`(6,3)`$. For $`j\ge6`$ reduce by four,
using the row for 7 if the reduction would reach $`(6,3)`$.

At $`(6,3)`$ instead put $`A=0,B=1,c=8`$ and give the path after $`c`$
the labels $`2,7,3,6,4,5`$, initially without leaves at $`A,B`$. The
gaps 4 and 7 have thresholds 3 and 4 and parents $`B`$ and $`v_3=3`$.
The edge inserted at 7 crosses gap 4 and the one at 4 avoids gap 7.
Thus [simultaneous insertion](#several-parents-at-once) gives all the
leaves at $`B`$ and allows one at $`v_3`$. Appending leaves at 0 does
not disturb an interior insertion.

## The first vertex after the junction

It remains to handle $`v_1`$ for $`h\ge3`$. Interchange the stars so
$`a\ge b`$. Write $`W_n`$ for $`0,n-1,1,n-2,\ldots`$ on $`[0,n-1]`$.
This Walecki order of a path gives decreasing differences. We also
use the theorem that a path on a consecutive interval has a graceful
order starting at any specified label in that interval [6, Theorem 1].
Here graceful on an interval means that the differences run from 1 to
one less than its size.

### A long path relative to one star

If $`h\ge3b+2`$, put $`A=m`$, $`B=m-1`$, $`c=a`$. Give the leaves at
$`A,B`$ respectively $`[0,a-1]`$ and $`[a+1,a+b]`$. The edges at the
two stars, including $`Ac,Bc`$, use $`[h+1,m]`$.

Use $`[0,h-1]`$ translated by $`a+b+1`$ for $`v_1,\ldots,v_h`$.
In these local coordinates take the first $`2b+1`$ entries of the
complement of $`W_h`$ and **reverse** this prefix. It starts at
$`h-b-1`$, so $`cv_1`$ has length $`h`$. It ends at $`h-1`$. Its
$`2b`$ edges give $`[h-2b,h-1]`$, all crossing local gap $`b`$.
Finish with a graceful path on $`[b,h-b-2]`$ starting at $`2b`$, in
range by hypothesis. The join gives $`h-2b-1`$ and all the remaining
lengths are smaller. Thus at $`g=a+2b+1`$ the threshold is $`h-2b`$,
exactly the new length at $`v_1`$.

### Two adjacent gaps

For the other constructions use $`A=0,B=1,v_1=2`$. Keep $`c`$ above
every other label except for possible extra leaves at $`A`$ with labels
$`[c+1,m]`$. As soon as this is graceful, $`g=c`$ works at $`v_1`$.
The crossing lengths are $`[c-2,m]`$.

Start without any leaves, $`c=h+2`$, and take $`W_h+2`$ on the path
after $`c`$. For $`h=3s`$, the gap $`s+2`$ has threshold $`s+1`$. It
takes all the leaves at $`B`$. Indeed the first $`2s-1`$ path edges
after $`v_1`$ cross, as do $`Ac,Bc,cv_1`$. Append the leaves at $`A`$.

If $`h=3s+2`$, the gaps $`s+2,s+3`$ have thresholds $`s+3,s+1`$,
respectively, by the same count. Open $`b`$ places at each gap. The
missing lengths are

```math
[s+1,s+b]\quad\text{and}\quad[s+b+3,s+2b+2].
```

Put the first block at $`B`$ and the second at $`A`$. Their lengths are
just these two intervals. Here the earlier gap fills the lengths left
by the later one and conversely. Append $`a-b`$ leaves at $`A`$.

### Three short exceptions

For $`h=3s+1`$ we give three small cases first. Start with one leaf at
$`B`$ and none at $`A`$, so $`c=h+3`$. The table gives the path after
$`c`$, the label of that leaf and a gap for inserting more at $`B`$.
In each row the crossing lengths start at $`g-1`$.

```text
 h    path                                  leaf  g
 4    2 3 6 4                                  5  4
 7    2 9 3 4 8 5 7                            6  5
13    2 15 3 14 4 12 7 9 13 6 5 11 8         10  7
```

Insert the other $`b-1`$ leaves at this gap and append the leaves at
$`A`$. As before, the new gap just before $`c`$ works at $`v_1`$.

## Finishing the case of large stars

We have $`h=3s+1`$, $`s\ge3`$, $`s\ne4`$ and $`b\ge s`$. Indeed
$`b<s`$ would put us in the long path case. Set

```math
N=b+h\ge4s+1,\qquad c=N+2,\qquad A=0,\qquad B=1.
```

Append all leaves at $`A`$ above $`c`$. To give the path labels, we
want a list of $`h`$ distinct numbers from $`[1,N]`$ starting at 1,
containing $`N`$. Its successive absolute differences must be the
entries of the list other than $`N`$, once each. Add 1 to each entry
to label $`v_1,\ldots,v_h`$. Give the leaves at $`B`$ the other numbers in
$`[1,N]`$ also increased by 1. Their lengths fill the complement
in $`[1,N-1]`$. Then $`cv_1,Bc,Ac`$ give $`N,N+1,N+2`$. This is the
positive labeling idea used in [7, §2]. We also use the halving step
from the same section for the last edge.

### Two lists of opposite parity

For $`e=0,1`$ choose an auxiliary list $`R_e`$ of $`s+1`$ entries starting
at 0. Use $`R_0=W_{s+1}`$. For $`R_1`$ we need

```math
\text{entries }[0,s+1]\setminus\{s-1\},\qquad
\text{differences }[1,s-1]\cup\{s+1\}.
```

The last entries of both lists will be in $`[1,s-1]`$. Their parities
are opposite because the sums of differences differ by one.

For each $`e`$ start with the $`s-1`$ pairs $`i,N+1-i`$ in increasing
order of $`i=1,\ldots,s-1`$. Append $`s+e`$, then the list
$`N-s+1-R_e`$ with the subtraction applied entrywise. This gives
$`3s`$ entries. The small entries are $`[1,s-1]\cup\{s+e\}`$. Write
the large entries as $`N-j`$. The set of offsets $`j`$ is

```math
[0,2s-3]\cup\{2s-2+e,2s-1+e\}.
```

The differences up to and including the join to the list are precisely
these large entries except $`N`$. Indeed their offsets are first
$`1,\ldots,2s-3`$, then $`2s-2+e,2s-1+e`$. Within the list we get
just the small entries.

Take the version with even last entry $`E`$ and append $`E/2`$. Since
$`N-2s+2\le E\le N-s`$ and $`N\ge4s+1`$, we have

```math
s+1<E/2<N-2s.
```

Thus the extra entry is new, and its difference equals the entry itself.
This gives the required list of length $`3s+1`$.

### The auxiliary list

Here are the short cases for $`R_1`$.

```text
 s    R_1
 3    0 4 3 1
 5    0 6 3 5 1 2
 6    0 7 4 3 1 6 2
 7    0 8 5 1 7 2 4 3
 8    0 9 5 2 8 1 6 4 3
 9    0 10 5 7 1 9 2 6 3 4
10    0 11 5 4 6 3 7 2 10 1 8
```

For $`s\ge11`$ take

```math
0,\ s+1,\ 3,\ s-3,\ 2,\ s-2,\ 1,\ s,
```

then a graceful path on $`[4,s-4]`$ starting at 7 [6]. The first
eight differences, including the join to 7, are $`s+1`$ and the
interval $`[s-7,s-1]`$. The rest give $`[1,s-8]`$. The only missing
entry is $`s-1`$. This proves the claim about $`R_1`$ and completes
the proof for every vertex of $`H(a,b,h)`$. $`\square`$

## A path on a small diameter tree

We can remove a longer part of the tree in the
[leaf reduction](#a-reduction-to-leaves).

**Theorem.** *Attach a path of any length at any vertex of a tree of
diameter at most five. Every vertex on the path, including the vertex
of attachment, admits gap insertion.*

For diameter five the [center theorem][pure5] gives precisely
which vertices can fail to receive 0. They are tips of a path of
length three in $`H(a,b,3)`$. The argument below for the tip
applies without change.

By [2, Theorem 2.57], a tree of diameter at most four either admits
0 at every vertex or belongs to Van Bussel's family $`\mathcal D'`$,
described in the [labeling workbook][vb]. In this second case we
need to know **which vertices** can fail.

### Extending from label zero

Suppose the old tree has $`m`$ edges and a graceful labeling with 0 at
the attachment vertex. For a path of length zero simply append leaves
at 0. Otherwise write the path from its new tip to the attachment as
$`w_0,\ldots,w_p`$. Set $`N=m+p`$. Along the path
use the first $`p+1`$ labels of

```math
0,N,1,N-1,\ldots
```

The interval remaining after $`w_0,\ldots,w_{p-1}`$ has $`m+1`$ places
with $`w_p`$ at an end. Translate or reflect the old labeling into it.
The new lengths in traversal order are $`N,\ldots,m+1`$.

For $`1\le i\le p`$ take the gap next to $`w_{i-1}`$ on the side of
$`w_i`$. Exactly the first $`i`$ path edges cross. Their shortest length
$`N-i+1`$ is also the distance to the new place from $`w_i`$. This
proves the assertion, using the last exterior gap for $`w_0=0`$.
In fact the interior insertions work simultaneously. The new edge at
each cut crosses exactly the other cuts of smaller threshold, as the
path edge did. Apply [simultaneous insertion](#several-parents-at-once)
and add the leaves at 0 last.

### The exceptional vertices

It remains to consider the trees of diameter at most four in
$`\mathcal D'`$. Each is an $`H(a,b,h)`$ with $`0\le h\le2`$. We show
that the **only** possible failure to receive 0, up to symmetry, is
the tip $`v_h`$.

- The star centers can receive 0. For their leaves use the
  [deletion argument](#the-other-leaves) and reflect the labeling
  after restoring the leaf. The exception there for $`h=2,a=1`$ just
  makes the leaf another possible tip. The same applies at $`B`$.
- If $`h=1,2`$ the junction $`c`$ has three branches and can receive 0
  by [2, Theorem 2.56].
- This leaves only $`v_1`$ for $`h=2`$. We give a direct construction.

Write $`m=a+b+4`$. Interchange the stars if necessary so that $`a`$
is even when $`m`$ is odd. Use

```math
c=0,\qquad v_1=m,\qquad v_2=2,\qquad A=m-1,\qquad B=1.
```

This gives lengths $`1,m-2,m-1,m`$. The labels $`[3,m-2]`$ as leaves
at $`B`$ would give exactly the remaining lengths $`[2,m-3]`$.
Transfer $`a`$ of these labels to $`A`$ in a set closed under
$`x\mapsto m-x`$. The lengths are simply permuted. Such a set exists
in $`[3,m-3]`$, which has $`a+b-1\ge a`$ places. They come in pairs
with one extra midpoint when $`m`$ is even. Complement to put 0 at
$`v_1`$.

Consequently when 0 fails we are attaching the new path to the tip of
$`H(a,b,h)`$. The result is $`H(a,b,h+p)`$, where we already proved
insertion at every vertex. This completes the proof. $`\square`$

By the [classification for arbitrary path lengths][rot] the same
proof works for any $`H(a,b,h)`$. If 0 is possible, use the alternating
path from the new tip. Otherwise we are again extending the old tip,
up to symmetry.

## Gaps in the six slide components

**Proposition.** *In all six [components on 53 vertices][boxes], no
graceful order allows subdivision of any edge or gap insertion at an
endpoint of a diameter. Some allow insertion at a leaf with eccentricity
one less than the diameter.*

A slide can change the shape. Even with that freedom one cannot always
slide to an order that permits extending a longest path. The proposition
leaves open what other labelings of each fixed shape can do.

### The diameter endpoints

By reflection consider just the first three components. The fixed
positions below exclude all interior gaps except $`25,26,27`$. Each
excluded gap is crossed by length $`d`$ and missed by $`d+1`$.

| $`d`$ | $`p_d`$ | $`p_{d+1}`$ | Gaps excluded here |
| ---: | ---: | ---: | :--- |
| 27 | 0 | 24 | $`[1,24]`$ |
| 26 | 15 | 0 | $`[28,41]`$ |
| 9 | 36 | 8 | $`[42,43]`$ |
| 30 | 22 | 12 | $`[44,52]`$ |

The exterior gaps require 0 or 52 as parent, both nonleaves. At the
three remaining gaps, length 13 from 9 to 22 misses the gap and length
17 from 22 to 39 crosses it. Thus $`14\le k\le17`$, and any working
parent lies in $`[8,13]\cup[38,43]`$. Also length 11 must avoid the gap.
This forces 23 to attach to 12 instead of 34.

Cut the edge $`0,52`$ and measure depths from its two ends. In the
[table of parents][boxes], the only vertex of depth four on the side of
52 is now 23, via $`52,7,43,12,23`$. All others there have depth at most
three. On the side of 0 the maximum depth $`q`$ is three or four. We have
$`0,49,5,2`$, and depth four is possible only via $`0,49,5,46,30`$ or
$`0,47,18,26,25`$. Hence the diameter is $`q+5`$, greater than either
$`7`$ or $`2q`$. Every diameter joins 23 to a deepest vertex on the side
of 0.

Among the candidate parents, only $`8,11,42`$ lie on the side of 0.
They have depths $`3,2,1`$. To use 8 requires $`g=25`$, $`k=17`$, so
length 16 must miss that gap. This forces 30 to attach to 46 instead of
14, giving $`q=4`$. Thus even 8 cannot be a diameter endpoint.

For an example with eccentricity one short of the diameter, use the first
component and these choices at the labels with two possible parents.

```text
label     20 21 23 25 26 28 29 30 32
parent    34 41 12 24 18 34 36 14 17
```

Here $`t(25)=1`$ and $`t(26)=8`$ in the notation of the example. The gap
$`g=27`$ is crossed by precisely the lengths $`14,\ldots,52`$. Hence
the leaf 13 accepts insertion. Its eccentricity is 7 and the diameter
is 8.

### Subdivisions

Use the same table. Each row forces a descent at $`d`$, so a subdivision
in any listed gap would have to use the edge of length $`d+1`$. Call
its length $`D`$ and the shorter new length $`a`$. Recall that each
length in $`[a,D-1]`$ must cross. The exterior gaps fail since they give
$`a=53/2`$.

- At gaps 1 through 17 there is a second descent at 34. The edges of
  lengths 34 and 35 start at 0 and 17.
- At gaps 18 through 24, $`D=28`$ and $`a=25-g\le7`$. Length 9 would
  have to cross, but its edge starts at 36.
- At gaps 28 through 41, $`D=27`$ and $`a=g-27`$. For $`g\le40`$
  length 13 must cross, but ends at 22. At 41 length 17 must cross,
  but ends at 39.
- At gaps 42 and 43 there is a second descent at 31, and at gaps
  44 through 52 a second descent at 35. The starts at lengths
  $`31,32,35,36`$ are $`12,4,17,7`$.

This leaves $`25\le g\le27`$. All lengths from 17 through 52 except
possibly 20 cross, so $`a\le(53-35)/2=9`$. Lengths 9 and 13 both
miss the gap. Thus both belong to $`[D,D+a-1]`$. Since $`a\le D`$,
this leaves only $`7\le D\le9`$.

- Length 7 starts at 22 or 29. In the first case it crosses. In the
  second $`a=30-g\le5`$, too small to miss 13.
- Length 8 starts at 17, 18, 25 or 26. Whenever it misses the gap,
  $`a\le2`$, again too small.
- Length 9 gives $`a=37-g\ge10`$.

These cases exhaust the possibilities. $`\square`$

## Consequences

Van Bussel's conjecture [2, p. 23 of the thesis] says that every tree
outside a subfamily $`\mathcal D'`$ of the trees $`H(a,b,h)`$ is
*0-rotatable*, meaning that each vertex can receive 0 in some graceful
labeling. See the [arithmetic description][vb] in the labeling workbook.
Outside $`\mathcal D'`$ label 0 would give an exterior gap. Inside it
we have proved the assertion directly. Thus Van Bussel's conjecture would
give gap insertion at **every vertex of every tree**, and hence the
Graceful Tree Conjecture. This argument needs no assumption about which
vertices fail inside $`\mathcal D'`$. Van Bussel proved the classification
through diameter four [2, Theorem 2.57]. The [diameter-five
extension][pure5] thus gives the gap property for every tree of
diameter at most five.

Suppose $`T`$ were a smallest nongraceful tree. Delete the leaves at
the second vertex $`r`$ of **any** diameter, as in the [leaf
reduction](#a-reduction-to-leaves). The remaining tree $`H`$ is graceful
and outside the entire family $`H(a,b,h)`$. The leaf $`r`$ has
eccentricity at least $`\mathrm{diam}(H)-1`$ and fails the gap test in
every graceful order of $`H`$.

We can say more. Follow the path from $`r`$ up to the first vertex
$`z`$ of degree at least three in $`H`$. It exists since paths admit
insertion at every vertex. Delete this path except for $`z`$. The
tree left must still have **diameter at least six**, by the [path
theorem](#a-path-on-a-small-diameter-tree), and no graceful labeling
of it can put 0 at $`z`$.

Three further arguments use different parts of the diameter.

- We can [strip farther][cat], all the way to the first **nonleaf**
  neighbor off the diameter. The remaining core must still have
  diameter at least six and must deny 0 to the attachment vertex.
  The [classification][rot] excludes every $`H(a,b,h)`$ as a core
  at this stage too.
- Even for an arbitrary graceful core, [the path theorem][tip] gives
  quantitative restrictions on the possible labels at every stage
  along the path to the first branch. By [prescribing the end of
  an alternating path][before] we also get restrictions farther
  along, between vertices with side leaves. We now have exact
  criteria for alternating outside the core, both to [finish
  the tree][broom] and to [continue from label zero][terminal].
  For the latter the bound grows by a factor of three for each
  extra leaf when expressed in terms of the outside ranks.
- If that branch comes immediately after $`r`$, we can try to
  [restore a star and its siblings][star] together. A cut missing
  one edge can work even when the missing edge is too long for
  ordinary leaf insertion.

All these conditions are necessary. A negative answer to the gap
question alone would still allow a graceful labeling of the larger
tree that changes the old order.

## Checks

[The first script][script] compares both linear tests with direct
insertion on the gracefully labeled trees through six vertices, checks
the leaf and star attachments and verifies the result on the three lists
of $`1\,024`$ trees before reflection.

[The second script][paths] checks the constructions at internal vertices,
reading the short cases from the tables above. It includes both parities
of the last path label before halving, the reflected leaf transfers
and simultaneous insertions on a new path. Both scripts try blocks
longer than the original tree. The proofs are independent of these
checks.

```sh
uv run scripts/labeling-conjectures/check_gaps.py
uv run scripts/labeling-conjectures/check_gap_paths.py
```

## References

1. Eric W. Weisstein, “Graceful Tree Conjecture,” *MathWorld*, section
   “Leaf extensions,” accessed January 1, 2027.
   [Question and computations][mw]
2. Matthew C. Superdock, “The graceful tree conjecture: a class of graceful
   diameter-6 trees,” senior thesis, Princeton University (2013), pp. 22–23.
   [Account of Van Bussel's theorems and conjectures][superdock]
3. Akram Younso (project director), “A ranked-degree obstruction to graceful
   leaf insertion,” Hexagon 2612.01473v1 (2026). [Preprint][ranked]
4. Akram Younso (project director), “Exact ranks of interval polynomials
   with coincident roots,” Hexagon 2612.13300v1 (2026). [Preprint][rank]
5. Akram Younso (project director), “A forced signed modular extension
   at a prescribed leaf parent,” Hexagon 2612.01472v1 (2026).
   [Preprint][signed]
6. Francesco Monopoli, “Absolute differences along Hamiltonian paths,”
   *Electronic Journal of Combinatorics* **22** (2015), P3.20.
   [Paper](https://doi.org/10.37236/5159), [preprint][mono]
7. Yusong Wu, “Quadratic graceful extensions of arbitrary tree cores by
   leaves and pendant paths,” aiXiv 2612.04431v1 (2026). [Preprint][wu]
8. Bowen Liu, “A linear threshold for graceful leaf extensions of trees,”
   preprint (2026). [Theorem 1.4][liu]

[slides]: graceful-sliding.md#introduction
[hist]: graceful-histories.md
[groups]: graceful-star-groups.md
[third]: graceful-star-groups.md#the-third-vertex-of-a-diameter
[clists]: graceful-branch-lists.md
[pad]: graceful-padding.md
[anchors]: graceful-two-anchors.md
[intervals]: graceful-sliding/edge-intervals.md#nearly-nested-edge-intervals
[stairs]: graceful-sliding/staircases.md#staircases-and-token-classes
[boxes]: graceful-sliding/counterexample.md#a-component-on-53-vertices
[vb]: labeling-conjectures.md#zero-at-a-chosen-vertex
[cat]: graceful-caterpillars.md#stripping-a-caterpillar
[pure5]: graceful-pure-centers.md
[rot]: graceful-rotations.md#which-vertices-can-receive-zero
[tip]: graceful-gap-paths.md#a-smallest-counterexample
[junction]: graceful-junction.md#the-junction-and-its-neighbor
[star]: graceful-stars.md#the-short-branch
[disp]: graceful-nullstellensatz.md#filling-an-interval
[unequal]: graceful-nullstellensatz.md#distinct-counts-at-the-tip
[interval]: graceful-nullstellensatz.md#a-longer-interval-of-offsets
[mixed]: graceful-mixed-gaps.md#when-only-completion-is-required
[early]: graceful-mixed-gaps.md#using-some-of-the-terminal-leaves-early
[sixp]: graceful-six-parents.md#both-sides-of-a-gap
[distinct-p]: graceful-distinct-parents.md
[consecutive-p]: graceful-consecutive-parents.md
[dimer-p]: graceful-dimers.md
[ladder-p]: graceful-ladders.md
[before]: graceful-caterpillars.md#any-intervening-run-without-side-branches
[broom]: graceful-brooms.md#the-extension-theorem
[terminal]: graceful-terminal-zero.md#a-criterion-for-continuing-the-path
[script]: ../scripts/labeling-conjectures/check_gaps.py
[paths]: ../scripts/labeling-conjectures/check_gap_paths.py
[mw]: https://mathworld.wolfram.com/GracefulTreeConjecture.html
[superdock]: https://arxiv.org/pdf/1403.1564#page=28
[ranked]: https://hexagonmath.org/2612.01473v1
[rank]: https://hexagonmath.org/pdf/2612.13300v1#page=5
[signed]: https://hexagonmath.org/pdf/2612.01472v1#page=2
[mono]: https://arxiv.org/abs/1405.0799
[wu]: https://aixiv.online/pdf/2612.04431v1#page=2
[liu]: https://arxiv.org/pdf/2612.24069#page=4
