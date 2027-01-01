# Inserting leaves in a graceful order

- [A reduction to leaves](#a-reduction-to-leaves)
- [Which gaps work](#which-gaps-work)
- [Several parents at once](#several-parents-at-once)
- [When can siblings always stay together](#when-can-siblings-always-stay-together)
- [Subdividing a prescribed edge](#subdividing-a-prescribed-edge)
- [Two stars and a path](#two-stars-and-a-path)
- [Labeling the path](#labeling-the-path)
- [The shorter cases](#the-shorter-cases)
- [The other leaves](#the-other-leaves)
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
of $`H`$ afresh for each $`r`$. This is the gap insertion question of
Pegg and Weisstein [1]. MathWorld reports a positive answer for every
rooted tree through 22 vertices.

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
[every leaf of the family](#two-stars-and-a-path) in Van Bussel's proposed
list of exceptions to 0-rotatability [2]. This resolves the gap question
for those roots independently of his conjecture.

## Which gaps work

Use the [positions of the sliding workbook][intervals]. For length $`d`$,
let $`p_d`$ be its lower endpoint. Its edge crosses precisely the gaps

```math
I_d=[p_d+1,p_d+d].
```

A gap $`g\in[0,m+1]`$ is just before old label $`g`$. Use $`g=m+1`$ for
the gap at the end. Write $`x`$ for the label of the proposed parent and
define $`k=g-x`$ for $`x<g`$, or $`k=x+1-g`$ for $`x\ge g`$.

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

## When can siblings always stay together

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

**Theorem.** *Every leaf of $`H(a,b,h)`$ admits gap insertion. So does
$`c`$ when $`h=0`$. If $`h\ge3`$ we can insert at $`v_h`$ with at most
two old edges failing to cross the gap.*

The order may depend on the leaf. To see the issue, take $`a=2,b=1`$.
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
two-edge construction with $`r`$ as the tip. $`\square`$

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
If true, this gives gap insertion at **every leaf of every tree**, and
hence the Graceful Tree Conjecture. This implication needs no assumption
about which vertices fail inside $`\mathcal D'`$. The classification is
known through diameter four [2, Theorem 2.57], so the leaf assertion
already holds there.

In particular a smallest nongraceful tree would give a tree $`H`$ outside
the entire family $`H(a,b,h)`$, with diameter at least five, and a leaf
at eccentricity at least $`\mathrm{diam}(H)-1`$ which fails the gap test
in **every** graceful order. This is the remaining question for the
[leaf reduction](#a-reduction-to-leaves). A negative answer to the gap
question alone would still allow a graceful labeling of the larger tree
that changes the old order.

## Checks

[The script][script] compares both linear tests with direct insertion on
the gracefully labeled trees through six vertices. It checks examples
of every case in the path construction, including insertions longer than
the original tree. It also checks the proposition on all three lists
of $`1\,024`$ trees before reflection. The arguments above are independent
of these checks.

```sh
uv run scripts/labeling-conjectures/check_gaps.py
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

[slides]: graceful-sliding.md#introduction
[intervals]: graceful-sliding/edge-intervals.md#nearly-nested-edge-intervals
[stairs]: graceful-sliding/staircases.md#staircases-and-token-classes
[boxes]: graceful-sliding/counterexample.md#a-component-on-53-vertices
[vb]: labeling-conjectures.md#zero-at-a-chosen-vertex
[script]: ../scripts/labeling-conjectures/check_gaps.py
[mw]: https://mathworld.wolfram.com/GracefulTreeConjecture.html
[superdock]: https://arxiv.org/pdf/1403.1564#page=28
[ranked]: https://hexagonmath.org/2612.01473v1
[rank]: https://hexagonmath.org/pdf/2612.13300v1#page=5
[signed]: https://hexagonmath.org/pdf/2612.01472v1#page=2
