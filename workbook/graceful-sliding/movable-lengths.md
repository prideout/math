# Movable lengths

- [Overview](#overview)
- [A second movable length](#a-second-movable-length)
- [Movable lengths and vertex degrees](#movable-lengths-and-vertex-degrees)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

A unit slide is always available. For $`N\ge10`$ there is also a [second
movable length](#a-second-movable-length), chosen from six lengths
independently of where the unit edge is placed. For $`N\ge18`$ there are
[three movable lengths](#three-movable-lengths). Both thresholds are sharp.
For bounded maximum degree the [number of movable
lengths](#movable-lengths-and-vertex-degrees) is at least a constant times
$`\sqrt N`$. This uses a bound on disjoint arithmetic progressions.

## A second movable length

There is always a unit slide. We can also choose another movable
length **before** choosing the unit edge.

**Six-length theorem.** *Let $`N\ge10`$ and fix any forest $`F`$
with one edge of each length $`2,\ldots,N`$. There exists a length*

```math
 d\in\{2,3,4,5,6,N-3\}
```

*whose edge can slide in every unit completion of $`F`$.*

The new position may depend on the completion. In particular, the
slide graph has minimum degree at least two for $`N\ge10`$. This
threshold is sharp. At $`N=9`$ the tree with position vector

```math
 (3,1,4,2,0,3,2,0,0)
```

has only the unit length movable, as in the small-order phenomenon
recorded in [[5, session 32, route F]][ref].

### A cut at the ends of the interval

We give the argument for cuts in a forest since it will also serve
in the [rank-one calculation](homology.md#links-of-rank-one). Say the first
$`j-1`$ steps have been forced if at each depth $`1\le i<j`$ one
of $`i,N-i`$ is joined to an extreme by $`e_{N-i}`$, and the other
is a leaf on $`e_{i+1}`$ attached towards the interior.

**Cut lemma.** *Put $`d=j+1<N-j`$. Suppose the first $`j-1`$ steps
have been forced in a forest containing $`\{0,N\}`$ and edges
$`e_d,e_{N-j}`$ of the indicated lengths. Suppose there is a cut
with $`e_d`$ the only crossing forest edge and the only crossing
pair of length $`d`$. Then $`e_{N-j}`$ joins one of $`j,N-j`$ to
an extreme. The side $`U`$ missing the extremes is an initial
segment of the arithmetic progression of step $`d`$ starting
at the other label and going inwards.*

Indeed the edge of length $`N-j`$ must use an extreme. Any other
placement uses two earlier labels, each already a leaf or already
joined to an extreme. It cannot use a leaf, and the other possibility
would make a cycle. Reflect for this step so that $`N-j`$ is joined
to 0. Among the residue paths of step $`d`$, exactly one changes
sides, just once.

Index the two lists of ends of these paths by

```math
 L_a=j-a,\qquad R_a=N-j+a,\qquad 0\le a\le j .
```

Let $`I,J`$ be the sets of indices with $`L_a\in U`$ and $`R_a\in U`$,
respectively. Then $`0\notin J`$, and $`|I|,|J|`$ differ by one.
We show $`J`$ is empty.

A positive index $`a`$ in either set represents an earlier leaf.
For $`L_a`$ its parent is $`2(j-a)+1`$, and for $`R_a`$ use the
reflected formula. In either case the parent must also lie in $`U`$.
This gives three rules.

- If $`a>d/2`$ the parent is among the earlier pairs, strictly
  nearer the extreme than distance $`j`$. It cannot itself be a leaf,
  so is joined to an extreme, impossible.
- If $`a=d/2`$ the parent has index 0 on that side.
- If $`0<a<d/2`$ the parent is one step of length $`d`$ inward
  from the label of index $`2a`$ on that side.

Suppose $`J`$ is nonempty and let $`b=\max J`$. Then $`0<b<d/2`$
since index 0 is absent on the right. The parent at $`R_{2b}-d`$
is in $`U`$ and $`R_{2b}`$ is outside. This accounts for the only
change along any residue path. Consequently $`|I|=|J|+1`$. On the
right, doubling each index in $`J`$ except $`b`$ stays in $`J`$.
Thus $`J`$ is a single chain

```math
 u,2u,\ldots,2^{s-1}u=b,\qquad s=|J|,
```

since repeated doubling must reach $`b`$ and predecessors are unique.

On the left, every label one step inward that belongs to $`U`$ has
its initial label in $`U`$. So doubling any positive index of $`I`$
below $`d/2`$ stays in $`I`$. The doubling must reach $`d/2`$,
which in turn forces index 0. Since $`|I|=s+1`$, we get

```math
 I=\{0,d/2,d/4,\ldots,d/2^s\}.
```

In particular $`\delta=d/2^s`$ is an integer. Matching initial and
terminal labels of residue paths takes $`a`$ to $`2j-N-a`$ modulo
$`d`$. It takes $`I`$ onto $`J\cup\{2b\}`$. These last indices
are therefore all congruent modulo $`\delta`$. Since they include
$`u,2u`$, we have $`u\ge\delta`$, contradicting
$`b=2^{s-1}u<d/2`$.

We now have $`J=\varnothing`$ and $`I=\{0\}`$, by the same doubling
rule on the left. Thus $`U`$ is an initial segment of the residue
path starting at $`j`$.

### Forcing five steps

Suppose that for each of the six lengths there is some unit
completion preventing a slide of that length. Use the cut of
$`e_d`$ in such a completion at each step $`j`$ of the cut lemma,
for $`1\le j\le5`$ as long as $`j+1<N-j`$. It has exactly the
required properties in $`F`$. The resulting progression $`U`$ must
be a singleton. Indeed on $`q+1`$ labels in this progression the
completion induces a tree missing length $`d`$. It would need $`q`$
distinct lengths among $`2d,3d,\ldots,qd`$.

Thus the label in $`U`$ is a leaf in this completion and also in
$`F`$. This forces the next step in $`F`$, even though the unit
edge used for the argument can change at each step.

Reflect so that 1 is attached to 3. At step 3 the label 3 cannot
be a leaf, so it is joined directly to $`N`$ by $`e_{N-3}`$.
The pair $`\{1,N-2\}`$ would replace this edge unless $`N-2`$
is on the side of 3. In particular $`N-2`$ must be a leaf in
$`F`$ attached to $`N-5`$ by step 2.

For $`N\ge12`$ we have all five steps. Thus $`N-5`$, already
a parent, is joined to an extreme by step 5. This makes the
replacement legal with any unit edge, a contradiction.

- At $`N=10`$ step 3 attaches 7 to 3. The pair $`\{0,7\}`$
  therefore replaces $`e_7`$.
- At $`N=11`$ step 3 attaches 8 to 4. Thus step 4 joins 4 to
  11 and attaches 7 to 2. Length 6 still has to join either 5
  or 6 to an extreme, by the high edge argument of the cut lemma.
  If 6 is joined, 9 is on the side of the extremes as before.
  Otherwise $`\{6,9\}`$ is a component of $`F`$. All its unit
  neighbors $`5,7,8,10`$ are on the side of the extremes, so
  again $`\{1,9\}`$ replaces $`e_8`$.

### Why these six lengths?

For every $`N\ge14`$ no proper subset of the six works, even
if we may see the whole tree before choosing the length. Here
are examples for $`N\ge16`$. In each row only the indicated
length moves among the six. All omitted positions are zero.

| Length | $`(p_1,\ldots,p_6)`$ | Further positions |
| --- | --- | --- |
| 2 | $`(6,4,1,2,3,5)`$ | |
| 3 | $`(6,1,0,2,4,5)`$ | |
| 4 | $`(5,1,2,3,4,N-11)`$ | $`p_{N-5}=5`$ |
| 5 | $`(N-9,N-3,2,3,6,4)`$ | $`p_{N-8}=5,\ p_{N-1}=1`$ |
| 6 | $`(N-9,N-3,2,3,4,0)`$ | $`p_{N-8}=5,\ p_{N-1}=1`$ |
| $`N-3`$ | $`(6,1,2,N-7,4,N-11)`$ | $`p_{N-5}=5,\ p_{N-3}=3`$ |

The [checker][movers] gives the extra examples at $`N=14,15`$
and verifies the cuts through $`N=23`$. To extend from 23,
insert labels between 11 and 12, attaching each to 0. The old
edges shorter than 12 stay within the two outer intervals,
and every longer edge crosses between them, so the lengths
are correct. Each immovable short edge in the test has a leaf
at depth less than its length. These leaves still have just
one possible partner. For length $`N-3`$ all four positions
are unchanged in coordinates from the ends, and attaching leaves
at 0 does not affect their paths.

```sh
uv run scripts/graceful-sliding/check_movers.py --max-n 11
```

[movers]: ../../scripts/graceful-sliding/check_movers.py

### Three movable lengths

**Theorem.** *For $`N\ge18`$, every gracefully labeled tree
has at least two movable lengths in*

```math
 [2,N-1]\cap\bigl([2,28]\cup[N-36,N-1]\bigr).
```

*Together with the unit edge this gives at least three distinct
movable lengths.* The bound on $`N`$ is sharp. The position vector

```math
 (7,5,2,1,8,8,4,4,0,0,6,5,4,3,0,0,0)
```

allows only lengths 1 and 2 to move.

For $`18\le N\le31`$ the [cut checker][laminar] tests this
directly. Choose one position per length and a cut crossed by
that edge and no other chosen edge. These cuts are the cuts of
a tree, since each chosen edge is a bridge. Orient the cuts away
from 0, so the positive sides form a laminar family. Allow at
most one nonunit length to have a further pair crossing its cut.
All 14 instances are unsatisfiable.

For $`N\ge32`$ suppose only one length $`t`$ in the displayed set
can move. The six-length theorem gives
$`t\in\{2,3,4,5,6,N-3\}`$. Keep the cuts of every length
other than $`1,t`$ for $`N<65`$. For $`N\ge65`$ keep just those
in the display other than $`t`$, together with the longest edge
and its cut. Each retained edge is the only pair of its length
crossing its cut. These are exactly the conditions used in the
[terminal list calculation](rank-two-links.md#the-terminal-lists), with one
further leaf condition to check.

Indeed for a retained $`d\le N/2`$ the side missing 0 also
misses $`N`$. If it misses either the first or the last $`d`$
labels, it is an initial segment of one residue path, read
from the other end. It induces a tree without length $`d`$,
so the same length count as in the
[five steps](#forcing-five-steps) makes it a singleton.
The terminal list calculation excludes all such systems of cuts.

The third length can depend on the unit edge. At $`N=18`$ take

```math
 (p_2,\ldots,p_{18})=(9,2,1,9,3,5,7,8,0,0,6,0,4,0,0,0,0).
```

With $`p_1=0`$ the movable lengths are $`1,2,4`$. With $`p_1=4`$
they are $`1,2,14`$. Thus one cannot always choose both nonunit
lengths in advance.

## Movable lengths and vertex degrees

There is a growing lower bound for trees of bounded degree.
For a tree $`T`$ write $`M_T(m)`$ for the number of lengths in
$`[2,m+1]`$ that admit a slide in $`T`$.

**Degree bound.** *Let the maximum vertex degree be $`\Delta`$.
For $`2(m+1)^2\le N`$, uniformly as $`m\to\infty`$,*

```math
 M_T(m)\ \ge\
 \frac{m}{4(\Delta-1)}
 - m\exp\left[-\left(\frac{\sqrt3}{2}+o(1)\right)
                 \sqrt{\log m\log\log m}\right].
```

*In particular for fixed $`\Delta`$ there are $`\Omega(\sqrt N)`$
different movable lengths. For trees with $`o(\sqrt N)`$
leaves, all but $`o(\sqrt N)`$ of the first
$`\lfloor\sqrt{N/2}\rfloor`$ lengths are movable.*

The first step is independent of the degree. Almost every short
edge which cannot slide must be incident to a leaf. This follows
by extracting disjoint congruence classes from the cuts of a
single tree.

### Disjoint classes from nested cuts

Let $`f(x)`$ be the maximum number of pairwise disjoint residue
classes on the integers, with distinct positive moduli at most
$`x`$. Suppose $`2x^2\le N`$. Among lengths $`d\le x`$, at most

```math
 12(2+\lfloor\log_2 x\rfloor) f(x)
```

edges can be immovable and have neither end a leaf.

For each such length take the side $`U_d`$ of its cut missing
$`0,N`$. These sides are distinct, and are nested or disjoint,
by rooting the tree at 0. On the paths of step $`d`$, membership
in $`U_d`$ changes just once in total. Thus there is one partial
residue, consisting in $`U_d`$ of a nonempty proper initial
or final segment of that path. There is also a full residue in
$`U_d`$. Otherwise a tree on the partial segment with length
$`d`$ unavailable forces a singleton by counting differences.

In one of the two halves of the label interval the partial
residue has constant membership. Indeed split the interval into
two consecutive pieces each of at least $`x^2`$ labels. The
unique change cannot occur inside both. Group the lengths
by a choice of such a half and the constant membership there,
giving at most four families.

Within one family extend each restricted set periodically to
a set $`V_d`$ of integers of period $`d`$. It is nonempty.
Containment and disjointness on the half hold on the integers,
since the half contains a complete period for each pair
together. Thus the distinct sets $`V_d`$ are still nested
or disjoint.

If several lengths give the same set, their original sides
are nested. They differ from that periodic set on $`[0,N]`$
by either all adding or all deleting a segment of one residue
path. The segments are strictly nested. For a segment of size
at least two inside another, its step must be divisible by
the other's step. The moduli are distinct, so these steps
grow at least by doubling as the segments decrease. Including
a possible singleton, the multiplicity is at most
$`2+\lfloor\log_2 x\rfloor`$.

Choose one modulus per distinct set. Order these sets as a
forest by inclusion, with the smallest sets at the leaves.
At each leaf take one residue class in its set. At each vertex
with just one child take a residue class in the difference
between its set and the child's, with modulus from one of
those two vertices.

To justify this last choice let the two sets have periods
$`d,h`$, respectively. Choose a point of the difference. Its
class modulo $`d`$ works if disjoint from the child. Otherwise
the child contains a full class modulo $`h`$ meeting that
$`d`$-class. This forces the parent to contain the entire
class of the point modulo $`\gcd(d,h)`$, by taking all
translates by multiples of $`d`$. Thus the point's own
$`h`$-class works.

The chosen classes are disjoint and each modulus occurs at
most twice. There are at most $`2f(x)`$ choices, including at
most $`f(x)`$ leaves since leaf moduli are already distinct.
The number of branching vertices is at most the number of
leaves, giving $`3f(x)`$ vertices in all. This proves the
claimed estimate with the four families and multiplicities.

By [[20, Theorem 1]][ref] we have

```math
 f(x)\le x\exp\left[-\left(\frac{\sqrt3}{2}+o(1)\right)
                     \sqrt{\log x\log\log x}\right].
```

The more recent preprint [[21, Theorem 1.1]][ref] gives 1
in place of $`\sqrt3/2`$ using the spread lemma for families
of sets. The same improvement carries through here if using
that estimate. The displayed degree bound only needs the
published estimate.

### Counting the longest edges

Call $`j\in[1,m]`$ good when $`e_{j+1}`$ is an immovable
leaf edge. Write $`q`$ for the number of other indices.
We have bounded $`q-M_T(m)`$ by the disjoint class count
with $`x=m+1`$. Also there are at most as many good indices
as leaves, giving the assertion for trees with few leaves.

Give a label $`v`$ depth $`\min(v,N-v)`$. Root at the
identified extremes. For each $`j`$ take the child on the
edge of length $`N-j`$, and for each good $`j`$ also take
the leaf on the edge of length $`j+1`$. All these vertices
are different. If the parent on the long edge has depth
$`p_j`$, its child has depth $`j-p_j`$. The short leaf has
depth at most $`j`$, since otherwise it would have a second
neighbor at distance $`j+1`$ and we could slide.

The $`2m`$ labels of depths 1 through $`m`$ have total
depth $`m(m+1)`$. The $`q`$ unused labels therefore have
total depth at least $`\sum_j p_j`$ and at most $`mq`$.
But each depth, including zero, can supply at most
$`2(\Delta-1)`$ children on long edges. Thus

```math
 mq\ \ge\ \sum_{j=1}^m p_j
 \ \ge\ \sum_{i=0}^{m-1}\left\lfloor
               \frac{i}{2(\Delta-1)}\right\rfloor
 \ \ge\ \frac{m^2}{4(\Delta-1)}-m .
```

Combining the bounds proves the theorem. The same count
describes a tree with few slides even without a degree bound.
If $`M_T(m)=o(m)`$, all but $`o(m)`$ of the long edges
in the count have their parent at depth $`o(m)`$.

[laminar]: ../../scripts/graceful-sliding/check_laminar.py
[ref]: references.md
