# Insertion at the end of a path

- [The question at a leaf](#the-question-at-a-leaf)
- [Alternating paths](#alternating-paths)
- [An odd number of edges](#an-odd-number-of-edges)
- [Two path extensions](#two-path-extensions)
- [The remaining even length](#the-remaining-even-length)
- [What a consecutive core forces](#what-a-consecutive-core-forces)
- [Restoring the leaves together](#restoring-the-leaves-together)
- [A smallest counterexample](#a-smallest-counterexample)
- [Checks and sources](#checks-and-sources)

## The question at a leaf

Fix a graceful labeling of a tree $`K`$ with $`m`$ edges. Thus the
vertex labels are $`[0,m]`$ and the edge lengths are $`[1,m]`$, each
once. Attach a path of length $`p\ge1`$ at $`z\in K`$ and call the new
tip $`r`$. We want a graceful order of the result $`H`$ with a gap
where we can insert any number of new leaves at $`r`$. This is the
[leaf reduction][reduction] for the Graceful Tree Conjecture. Here we
also ask to preserve the labeling of $`K`$ up to translation and
reflection.

Write $`d`$ for the distance of the label of $`z`$ from the nearer
end of $`[0,m]`$. For $`d=0`$, [every length works][zero]. Otherwise
we have the following sufficient conditions.

**Path theorem.** An order with the required gap exists in both ranges

```math
\begin{array}{ll}
p\text{ odd}: & p\ge 2d+1,\qquad p\ne 4d+1, \\[2pt]
p\text{ even}: & p\ge 4d+2,\qquad (p,d)\ne(8,1).
\end{array}
```

The tip is $`d`$ places from an end. Put the new leaves just inside
the last $`d`$ labels at the opposite end. We also show when a gap
**inside** the core can help for shorter paths.

**With leaves present.** If at least one leaf is required at $`r`$,
both exceptions can be dropped for gracefulness of the final tree.
In particular **every odd** $`p\ge 2d+1`$ works. For example, if
$`d=1`$ this covers $`p=3,5,6,7,8,\ldots`$. We can also do $`p=2`$.
We do not need to label the tree without the leaves first.

In fact for **even** $`p`$ the [last low rank construction][even]
works for $`p\ge3d`$ with $`p\ne4d`$. For $`p=4d`$ it still works
if $`d\ge2`$ and $`t\ge2`$, where $`t`$ counts the leaves at $`r`$.
It gives 0 at $`r`$ after restoring those leaves. We can do the
same for [odd lengths][odd] with $`p\ge3d+2`$, $`(p,d)\ne(7,1)`$.
In either case we can then [continue along a caterpillar][cat].

Two exact results now take account of the number of leaves.
See the [broom criterion][broom] for finishing the tree and the
[extreme label criterion][rank] when we need to keep going. They
apply to alternating extensions and cover every way of keeping the
old labels consecutive if $`p+t\le m+1`$. The gap question here also
asks for an order **before** putting back any leaves.

All intervals are integer intervals. Put $`N=m+p`$. A gap $`g`$ is
just before label $`g`$. Recall the [gap lemma][gap]. If the parent
label is $`y<g`$, set $`k=g-y`$, otherwise set $`k=y+1-g`$. Insertion
works exactly when the crossing lengths are $`[k,N]`$. In the path
theorem we need precisely the **longest** $`2d`$ edges to cross, since
$`k=N+1-2d`$.

## Alternating paths

Reflect the labels of $`K`$ if necessary to put $`z`$ at $`d`$.
Suppose we put $`b`$ new vertices below the core and $`a`$ above,
translating the core by $`b`$. Number the places on each side from
the inside out, starting at 0. Thus

```math
H_i=b+m+1+i,\qquad L_j=b-1-j,\qquad H_i-L_j=m+2+i+j.
```

The letters stand for high and low. Start the path at $`H_d`$, giving
the bridge from $`z`$ length $`m+1`$. We have only to make a list of
ranks alternating between the two sides, using every rank on each side
once, with successive **sums** $`[0,p-2]`$. For $`p`$ vertices take
$`b=\lfloor p/2\rfloor`$ and $`a=p-b`$. For instance, with $`p=7`$
and $`d=2`$ we can take

```math
H_2,L_1,H_3,L_2,H_0,L_0,H_1.
```

The sums are $`3,4,5,2,0,1`$. Both $`L_1`$ and $`L_2`$ lie below gap
2, and their four incident edges have the four largest sums.

We use Cattell's endpoint theorem in the form proved in [1, Lemma 5.1].
For $`p\ge2`$ and $`0\le d<a`$ such a list starting at $`H_d`$ exists
exactly when $`p\ne4d+1`$. In ordinary path labels, before putting in
the core, the high labels are $`b+i`$ and the low labels are
$`b-1-j`$. This is an $`\alpha`$-labeling of the path. The construction
with the bridge is [1, §5.4].

The last rank is always $`a-1-d`$. Indeed, the sum of the successive
sums equals twice the sum of the ranks minus the two end ranks. Thus
the tip label after putting in the core is $`N-d`$ for odd $`p`$ and
$`d`$ for even $`p`$. When $`p=4d+1`$ the two ends would be the same
high vertex. For even lists of length $`2s`$ we can always prescribe
the first rank $`u\in[0,s-1]`$. We will use the fact that the last
one is then $`s-1-u`$, on the other side.

## An odd number of edges

First suppose $`p=2q+1`$ and $`d\le q<2d`$. Write $`e=q-d`$. Use
an alternating list of length $`2d`$ with first rank $`d-1-e`$.
Its last rank is $`e`$. Add $`e+1`$ to its high ranks and $`e`$ to
its low ranks. This gives a list from $`H_d`$ to $`L_{2e}`$. Append

```math
H_0,L_0,H_1,L_1,\ldots,H_{e-1},L_{e-1},H_e,
```

just $`H_0`$ if $`e=0`$. All ranks are used. The first list supplies
$`[2e+1,2q-1]`$, the join gives $`2e`$ and the rest supply
$`[0,2e-1]`$. Exactly the first list and the join touch the $`d`$
lowest labels. They give the $`2d`$ largest sums, as required.

For $`q=d`$ the same construction has a simple description. After
reflection it puts $`z`$ at $`m+1`$ and appends

```math
0,N,1,N-1,\ldots,d-1,N-d+1,d.
```

The bridge has length $`m+1`$. All other new edges run down in length
from $`N`$ to $`m+2`$. The $`j`$ highest labels meet exactly the first
$`2j`$ of these, for $`1\le j\le d`$. Thus **every** low path vertex
$`j`$ can take leaves at gap $`N+1-j`$, including 0 at the exterior
gap. The insertions even work simultaneously. For $`0<i<j`$ the
leaf edge from $`i`$ crosses the cut for $`j`$, while the one from
$`j`$ misses the cut for $`i`$. Apply [simultaneous insertion][many],
then put the leaves at 0 last. This allows any counts on the odd
positions of this path, numbering from 1 after $`z`$.

## Two path extensions

For $`p\ge4d+2`$ first append $`p-2d-1`$ vertices by the ordinary
alternating construction. This is possible unless $`p=6d+2`$. The
new tip is still $`d`$ places from an end. Now apply the preceding
$`2d+1`$ construction at this tip. The whole intermediate tree is
translated or reflected, so the original core stays together.

This finishes all odd lengths in the theorem. It also gives the
simultaneous conclusion on the last $`2d+1`$ vertices in this range.

## The remaining even length

Take $`p=6d+2`$, $`d\ge2`$. We need $`3d+1`$ ranks on each side.
Use the following list of $`4d`$ ranks first, beginning high.

**List with a missing high rank.** Use low ranks $`[0,2d-1]`$ and high
ranks $`[0,2d]\setminus\{2d-1\}`$, from $`H_d`$ to $`L_{d+1}`$,
with sums $`[0,4d-2]`$.

Here are explicit lists. Write $`B(j)=(j,j-2,j-3,j-1)`$. Each
occurrence begins high. Its sums, including the join to a following
$`j-2`$, are

```math
2j-2,\quad 2j-5,\quad 2j-4,\quad 2j-3.
```

- For **even** $`d`$, take $`B(d),B(d-2),\ldots,B(4)`$, then
  $`(2,0,0,1)`$, then $`B(2d),B(2d-2),\ldots,B(d+2)`$. The first
  part through the 1 gives $`[0,2d-2]`$ and the join gives $`2d+1`$.
  The final part gives $`[2d-1,4d-2]`$ except for that join.
- For **odd** $`d`$, begin with $`(d,d+2,d+1,d)`$ and append the
  pairs $`(i,i)`$ from $`i=d-1`$ down to 0. Follow this by
  $`B(2d),B(2d-2),\ldots,B(d+5)`$, then $`(d+3,d+1)`$. Through the
  last 0 the sums are $`[0,2d+3]`$ except $`2d`$. The join supplies
  $`2d`$ and the rest give $`[2d+4,4d-2]`$.

A descending range starting below its bound is empty. In the even case
the part through the 1 uses high ranks $`[0,d]\setminus\{d-1\}`$ and
low ranks $`[0,d-1]`$. In the odd case the part through the last 0 uses
high ranks $`[0,d+1]`$ and low ranks $`[0,d+2]\setminus\{d+1\}`$.
The remaining entries fill the prescribed sets in either case.

**Finish.** Append the pairs $`(H_i,L_i)`$ from $`i=3d`$ down to
$`2d+1`$, then $`H_{2d-1},L_{2d}`$. The join gives $`4d+1`$, the
pairs give $`6d,6d-1,\ldots,4d+2`$, and the final two sums are
$`4d,4d-1`$. Exactly the $`2d`$ largest sums touch the $`d`$ highest
labels, and $`L_{2d}`$ has label $`d`$. This proves the path theorem.
$`\square`$

## What a consecutive core forces

Suppose $`d>0`$. We can test another way to get a gap. Put
$`q=\lfloor p/2\rfloor`$ and require

```math
p\ge2d+1,\qquad p\ne4d+1.
```

In the labeling of $`K`$ with $`z`$ at $`d`$, look for a gap
$`c\in[d+1,m]`$ whose crossing lengths are exactly $`[k,m]`$, where

```math
k=\begin{cases}
q+c-d & (p\text{ even}), \\[2pt]
m+q+2-c-d & (p\text{ odd}).
\end{cases}
```

**Test.** Finding such a $`c`$ suffices. If $`m\ge p`$, then the
path theorem and this test together are **necessary and sufficient**
for a tip gap keeping the given core labeling as a consecutive block,
up to reflection. The consecutive block is required before insertion.

Indeed the ordinary alternating construction puts the tip at $`d`$
or $`N-d`$. Gap $`q+c`$ is crossed by all the new edges, including
the bridge since $`c>d`$. The formulas above are exactly the thresholds
for the tip. This proves sufficiency.

For necessity, every new edge has length at least $`m+1`$. Two new
vertices on the same side of the core cannot be that far apart since
$`p\le m`$. Reflect so that the path starts high. There must be $`q`$
low vertices. Only the bridge can have length $`m+1`$, so the first
rank equals the old label of $`z`$. This is at most $`p-q-1<m/2`$,
hence is $`d`$. This forces the alternating construction, its endpoint
and the displayed restrictions on $`p`$.

- At a gap $`q+c`$ with $`0\le c\le d`$, the bridge misses. No old edge
  can cross, so $`c=0`$ by connectivity. The threshold must be $`m+2`$.
  This gives only $`p=2d+1`$ in the odd case. For even $`p`$ the
  threshold would be $`q-d`$, too small.
- For $`d<c\le m`$ we have just the test. For $`c=m+1`$ we would
  need $`k=m+1`$ since all the new edges and no old ones cross.
  Neither formula gives that value.
- Outside those gaps no old edge crosses. On the tip's own side the
  threshold is at most $`p`$, too small. On the opposite side, let
  $`l`$ be the number of vertices cut off. Each has degree two in
  $`H`$, and they are independent. Thus $`2l`$ edges cross. Matching
  thresholds gives $`N+1-l-d=N+1-2l`$, so $`l=d`$. For even $`p`$
  we must have $`q>2d`$, since otherwise $`H_d`$ is cut off and
  the bridge crosses. Its length $`m+1`$ is too short.

This leaves only $`(p,d)=(8,1)`$ to check. In path labels
$`[0,7]`$ before expanding the middle, the path starts at 5 and
ends at 1. The two largest differences must both touch 7, forcing
$`0,7,1`$ at the end. Difference 5 can now only join 5 to 0, ending
the path after just four vertices. $`\square`$

For example take $`p=4`$, $`z`$ at 1, and the path
$`0,5,1,4,2,3`$ as core. Gap 2 has crossing lengths $`[3,5]`$, so
the test works. On $`0,4,1,3,2`$ the thresholds at gaps $`2,3,4`$
are $`2,1,3`$. None equals $`c+1`$. Both underlying trees are paths
and can be relabeled. The failure concerns the prescribed labeling.

## Restoring the leaves together

Let $`t\ge1`$ be the number of leaves to restore at $`r`$. Use the
same rank notation as before, now counting the leaves on their side.
Each new edge except the bridge must supply one sum in $`[0,p+t-2]`$.

### The odd exception

Take $`p=4d+1`$. In a list starting high, write

```math
d,\ d+1,d+1,\ d+2,d+2,\ \ldots,\ 2d,2d.
```

Its sums are $`[2d+1,4d]`$. Cut after the first $`d`$ entries,
breaking the sum $`3d`$. The ranks on either side of the break are

```math
A=\lfloor3d/2\rfloor,\qquad B=\lceil3d/2\rceil.
```

Splice in an alternating list on $`[0,d-1]`$ on each side, with
first rank $`2d-1-A`$ and hence last rank $`A-d`$. It gives
$`[0,2d-2]`$. The joins to $`A`$ and $`B`$ supply $`2d-1`$ and
$`2d`$. This is a path from $`H_d`$ to $`H_{2d}`$. Its only missing
sum is $`3d`$, and the only missing low rank through $`2d`$ is $`d`$.

Give the first leaf rank $`d`$ to supply $`3d`$. Give the other
leaves low ranks $`2d+1,\ldots,2d+t-1`$. Each gives the next sum.
Thus we get the whole tree even when the alternating path **without**
the leaves is impossible.

### Eight edges and distance one

Use the ranks

```math
1,2,2,0,0,1,4,3
```

starting high. The sums are $`3,4,2,0,1,5,7`$. High rank 3 as a leaf
supplies 6. Give the others high ranks $`5,\ldots,t+3`$. This resolves
the second exception.

### Two edges

For $`p=2`$ and $`t\ge d`$, take $`H_d,L_0`$. The leaves get all
other high ranks in $`[0,t]`$. The sums are just the high ranks.

More generally, if $`p\ge2d+3`$, $`p\ne4d+3`$ and $`t\ge d`$, first
append $`p-2`$ vertices by the ordinary alternating construction,
then use the two-edge case. In particular this fills in the shorter
even lengths $`2d+4\le p\le4d`$ when there are enough leaves.

## A smallest counterexample

Suppose $`T`$ is a smallest nongraceful tree. Start from either end
of **any** diameter. Delete the $`t`$ leaves at its second vertex $`r`$.
Continue to the first branch vertex $`z`$, through a path of length
$`p`$ from $`r`$. Remove that path except for $`z`$, leaving $`K`$.
The [small diameter argument][small] gives $`\mathrm{diam}(K)\ge5`$.

The deleted part can be restored from any graceful labeling of $`K`$
satisfying the bounds above. In fact we can stop partway back. For
$`1\le h\le p`$, let $`K_h`$ be the tree left by removing just the
last $`h`$ path vertices and the $`t`$ leaves. Its attachment vertex
is distance $`h`$ from $`r`$. Thus $`K_p=K`$. Write $`m_h`$ for its
number of edges.

**Necessary conditions.** For **every** graceful labeling of **each**
$`K_h`$, the distance $`d_h`$ of that attachment label from the nearer
end satisfies

```math
\begin{array}{ll}
h\text{ odd}: & d_h\ge(h+1)/2, \\[2pt]
h\text{ even}: & d_h>h/3\quad\text{or}\quad
h=4d_h\text{ with }(t=1\text{ or }d_h=1).
\end{array}
```

Indeed $`d_h=0`$ always suffices. Otherwise the constructions with
leaves give $`h<2d_h+1`$ for odd $`h`$. For even $`h`$ use the
[last low rank construction][even] and its [two-leaf variant][two].
For $`h=2`$ we also need $`d_2>t`$. If $`t=1`$, simply attaching an
ordinary path of length $`h+1`$ shows that for even $`h`$ we need
$`d_h>h/2`$ or $`h=4d_h`$.

For the full restriction use [the broom criterion][broom].
For every even $`h=2q\ge4`$ put $`M=q+t-1`$. Both $`d=d_h`$ and
$`d=m_h-d_h`$ must satisfy at least one of

```math
d>M,\qquad
2q-4<d<M-(2q-4),\qquad
(t,q)=(1,2d).
```

For $`q\ge3`$ and $`2\le t\le3q-6`$ only the first alternative
is possible. Then $`m_h\ge2(q+t)`$.

These are restrictions on smaller **graceful** trees, by minimality.
At $`h=p`$ we get $`p\le m-1`$ for odd $`p`$, since
$`2d_p\le m`$. For even $`p`$ use $`h=p-1`$ to get $`p\le m+1`$.
All but at most one component of $`K-z`$ have depth at most $`p+1`$
from $`z`$, since any longer branch other than the one toward the far
end would extend the diameter.

The bounds do not show that a suitable labeling exists. In particular
when $`p=1`$ the path theorem still asks for 0 at the branch vertex.
A gap in a different order of $`H`$ could work even if this fails.

## Checks and sources

[The script][script] constructs the lists and checks actual label sets,
edge lengths and insertions. The proofs use no enumeration.

```sh
uv run scripts/labeling-conjectures/check_pendant_paths.py
```

1. Yusong Wu, “Quadratic graceful extensions of arbitrary tree cores by
   leaves and pendant paths,” aiXiv 2612.04431v1 (2026).
   [Endpoint lemma and the bridge construction][wu]

[reduction]: graceful-gaps.md#a-reduction-to-leaves
[gap]: graceful-gaps.md#which-gaps-work
[zero]: graceful-gaps.md#extending-from-label-zero
[many]: graceful-gaps.md#several-parents-at-once
[small]: graceful-gaps.md#a-path-on-a-small-diameter-tree
[even]: graceful-even-paths.md#an-even-path-with-leaves
[two]: graceful-even-paths.md#the-exceptional-length-with-two-leaves
[odd]: graceful-odd-paths.md#the-attachment
[cat]: graceful-caterpillars.md#what-remains-of-a-diameter
[broom]: graceful-brooms.md#the-extension-theorem
[rank]: graceful-terminal-zero.md#a-criterion-for-continuing-the-path
[script]: ../scripts/labeling-conjectures/check_pendant_paths.py
[wu]: https://aixiv.online/pdf/2612.04431v1#page=13
