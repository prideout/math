# Inserting a group of stars in one gap

- [A bound independent of the stars](#a-bound-independent-of-the-stars)
- [Pairing children by reflection](#pairing-children-by-reflection)
- [Choosing the two intervals](#choosing-the-two-intervals)
- [One large star](#one-large-star)
- [Several steps at once](#several-steps-at-once)
- [Working backwards](#working-backwards)
- [Balancing the remaining counts](#balancing-the-remaining-counts)
- [Ending with a balanced group](#ending-with-a-balanced-group)
- [The third vertex of a diameter](#the-third-vertex-of-a-diameter)
- [Checks](#checks)

## A bound independent of the stars

Suppose a graceful order has a [working gap][gap] at vertex $`x`$.
The lengths crossing the gap are $`[k,m]`$, where $`m`$ is the number
of edges. A single new place there has distance $`k`$ from $`x`$.

Join $`x`$ to the centers of $`s\ge1`$ new stars. Center $`i`$ has
$`c_i\ge1`$ children. Also give $`x`$ another $`\ell`$ leaves directly.
We want to put **all** these vertices in the chosen gap.

**Theorem.** For $`k\ge2`$ it suffices to have $`9(k-1)`$ direct
leaves, independently of $`s`$ and all the $`c_i`$. Two smaller bounds
are useful.

1. If $`k\ge2s-1`$, then $`k-1`$ suffice. Even one star can need
   that many.
2. If some $`c_i\ge k`$, then $`k+2`$ suffice. This bound also works
   at $`k=1`$.

For example, at the [tip of the two-star family][tip] with the
path of length at least three we have $`k=2`$ or $`3`$. We can put
an arbitrary collection of stars there with at most 9 or 18 direct
leaves respectively. We can often do better. With three stars and
$`k=3`$ a single odd count already gives a bound of two by the first
construction below.

Write $`S=\sum c_i`$ and $`N=k+s+S+\ell-1`$. By the
[attachment criterion][attach] we need root 0, all other labels
$`[k,N]`$, and all lengths $`[k,N]`$. Extra direct leaves can always
take the next labels above $`N`$. We prove the bounds by constructing
such a labeling. With very few stars reflect pairs of children.
With many stars use groups of parents on alternating sides of an
interval. The group sizes come from working backwards. If there
are too few repeated counts greater than one, we use the
[displacement theorem][displ] to put all the large counts together.

## Pairing children by reflection

Write $`c_i=2r_i+e_i`$ with $`e_i\in\{0,1\}`$, put $`R=\sum r_i`$
and let $`o=\sum e_i`$ count the odd stars. Take

```math
K=\max(k,s,s+o-1),\qquad
C=K+R,\qquad \ell=2K-k-1.
```

Then $`N=2C+s+o-2`$. Put the centers at $`2C+\delta_i`$. Put the
odd stars first in order of nondecreasing $`r_i`$, **numbering from
zero**. Their shifts are $`2i`$ for $`0\le i<o`$. The even stars take
the consecutive shifts $`2o-1,\ldots,s+o-2`$. When $`o=0`$ this
list starts at $`-1`$.

Give odd star $`i`$ the child $`C+i`$. For each of the remaining
pairs of children at star $`i`$ use

```math
C-t,\quad C+t+\delta_i.
```

Use each $`t=1,\ldots,R`$ once. The two lengths swap the labels
and each unpaired child gives its own label. We only need distinct
labels. Fill all unused places with direct leaves.

For the odd stars work in layers. At layer $`j\ge1`$ the indices
with $`r_i\ge j`$ are a suffix of size $`b`$. If $`T`$ pairs
have been given out, give $`T+1,\ldots,T+b`$ to these indices in
**decreasing** order. Then $`t+2i`$ fills

```math
[T+2o-b,T+2o-1].
```

This starts at least at $`o`$, beyond the unpaired offsets. The
next layer has size at most $`b`$, so starts at least at $`T+2o`$.
Give the remaining values of $`t`$ to even stars in order of increasing
shift. This again gives larger offsets. All upper partners are at
most $`2C-K+s+o-2`$, below the first center, also when $`o=0`$.
The lower partners run from $`K`$ to $`C-1`$. This proves the claim.

If all counts are odd and equal, $`K=\max(k,s)`$ suffices. Every
nonempty layer then has size $`s`$ and the last upper offset is
at most $`R+s-1`$. For a single star, the top $`k`$ lengths can only
occur at the root when there are at least $`k`$ edges. With fewer
edges all would have to occur there. This gives the lower bound
$`\ell\ge k-1`$.

## Choosing the two intervals

The other constructions use the [grid walk][walk]. We give the
details of how to start it since these count all the direct leaves.
Choose $`K\ge k`$ and reserve $`[k,K-1]`$ for direct leaves.
Use $`p`$ low slots and $`q`$ high slots for the centers,

```math
Y_K,\ldots,Y_{K+p-1},\qquad H_0,\ldots,H_{q-1},
\qquad Y_i=i,\quad H_j=N-j.
```

Each unused slot is a direct leaf. At this stage both available
intervals, labels and lengths, are $`[K+p,N-q]`$. If the intervals
later become $`[a,b]`$ and $`[l,h]`$, use coordinates

```math
(x,y)=(a-l,N-a-h).
```

A step R uses label $`a`$ and length $`h`$ at $`H_y`$. A step U uses
$`b,h`$ at $`Y_x`$. They increase $`x,y`$ respectively by one. The
reverse steps L and D use the other ends at the same parents.

The initial point is $`(0,q-p-K)`$. To start the main walk at
$`(0,d)`$ make $`K+d+p-q`$ steps U at the root. Thus we require

```math
q-p\le K+d,\qquad
\ell=(K-k)+(p+q-s)+(K+d+p-q)=2K-k+d+2p-s. \tag{1}
```

The available intervals now have exactly $`S`$ places. We choose
all slots and compute (1) before placing any labels.

## One large star

Suppose $`c\ge k`$ is one of the counts. Take $`K=k`$ or $`k+1`$
of the same parity as $`c`$. Use $`p=\lfloor s/2\rfloor`$,
$`q=s-p`$, $`d=0`$. This costs exactly

```math
\ell=2K-k-(s\bmod 2).
```

Put the chosen star at $`H_0`$. Take $`K`$ steps R there and
$`(c-K)/2`$ pairs RL there. Now the point is $`(K,0)`$. Fill the
remaining slots in order

```math
Y_K,H_1,Y_{K+1},H_2,\ldots
```

with odd counts first. Take one step per slot, alternately U and R,
then retrace the steps of the even suffix. Each move and its reverse
give two children at the same center. Extra pairs can always be
included at a visit to a center. This proves the second bound.

The same finish works whenever the next slots on alternating sides
can be visited by alternating steps. Either side may go first.

## Several steps at once

Replace $`v`$ successive R steps by using the same $`v`$ labels and
lengths together. Match label $`a+i`$ to length $`h-\pi(i)`$,
$`0\le i<v`$. The parents have indices

```math
j=y+\pi(i)-i.
```

Thus we can give any counts to the high slots whose offsets from
$`y`$, with those multiplicities, are permutation displacements.
The new point is $`(x+v,y)`$. For U use label $`b-i`$ and the same
length, giving low indices $`x+\pi(i)-i`$ and point $`(x,y+v)`$.
Call each such group of steps a block.

For example, we can use any positive count at the central slot and
any equal pairs of counts at symmetric offsets
$`\pm1,\ldots,\pm r`$. Order the pairs by decreasing count. At each
layer the remaining offsets are $`\pm1,\ldots,\pm j`$ for some $`j`$.
On $`[1,2j]`$ multiplication by 2 modulo $`2j+1`$ gives just these
displacements. Use consecutive pieces for the layers and fixed
points for the center. This also works with no central slot used.

We now prove the uniform bound. Assume $`k\ge2`$ and all counts
are less than $`k`$. We may assume

```math
s\ge 5(k-1)/2.
```

Otherwise $`K\le\max(k,2s-1)`$ in the reflection construction
already gives $`\ell\le9(k-1)`$.

## Working backwards

Suppose the largest count $`C`$ is at least two. Plan the last
block before the alternating finish first. Number the blocks
$`0,1,\ldots`$ **backwards**. Block $`i`$ reserves $`2d_i+1`$
consecutive slots on its side and uses its middle and symmetric
pairs as above. Let $`m_i`$ be its number of children. Set

```math
d_{-1}=d_0=0,\qquad d_{i+1}=m_i-1-d_{i-1}. \tag{2}
```

Use count $`C`$ for block 0. Hence $`d_1=C-1`$. Stop at the first
$`d_{i+1}\ge k-1`$, setting $`K=d_{i+1}+1`$. We explain what to
do if this process runs out of pairs below.

Use the blocks in the order $`i,i-1,\ldots,0`$, starting horizontally
at $`(0,d_i)`$, then alternating sides. On each side use successive
slots in increasing order. The first move takes us to
$`x=m_i=K+d_{i-1}`$, the middle of the first low group. At every
later move (2) says precisely that we advance from one middle to
the next on the opposite side. Indeed those middles are separated
by one plus the sum of their radii. Block 0 advances to the first
unused slot on the opposite side. Its own radius is zero. Hence the
ordinary alternating finish works for all remaining stars.

### How to choose the blocks

After removing $`C`$, set aside one copy of each value greater than
one with **odd** remaining multiplicity. Let $`u\le C-1`$ be the
number set aside. Arrange the rest in equal pairs with counts
greater than one first, followed by the ones. A last single one is
allowed. Any odd consecutive part of this list splits into adjacent
whole pairs and one end entry. Use that entry in the middle.

At stage $`i\ge1`$ put $`d=d_i`$, $`a=d_{i-1}`$. Take the next

```math
t=\min(2d+1,\ \text{least odd integer at least }k+a)
```

entries. If their sum reaches $`k+a`$, keep the middle and add
pairs only until this threshold is reached. Leave any skipped outer
slots as direct leaves in this first block of the forward walk.
Use every remaining star, including those set aside, in the ordinary
finish. A single count is at most $`k-1`$ and a pair adds at most
$`2(k-1)`$. Thus $`k\le K=m_i-a\le3k-3`$.

If the sum is too small then $`t=2d+1`$. Use the whole block.
Continue if every entry exceeds one. Otherwise stop and use the
balanced construction in the next section.

### Why enough entries remain

For each preceding full block let $`E_j=m_j-(2d_j+1)`$ count its
excess children. By (2),

```math
d-a=\sum_{j<i}E_j.
```

If $`T`$ entries were used previously, including $`C`$, the sum
is at least $`T+C-2`$, since all those entries exceed one. Hence

```math
T+u+a\le d+1\le k-1.
```

There is room for $`t\le k+a+1`$ more entries when $`s\ge2k`$.
This follows from our bound on $`s`$ for $`k\ge4`$. For $`k=3`$,
$`s\ge5`$, $`C=2`$ and $`t=3`$ in the only possible stage. At
$`k=2`$ all counts are ones.

For the cost of a successful start, the radii increase at least
twofold before the first block in the forward walk. Indeed
$`m_j\ge2(2d_j+1)`$ for every preceding full block. The alternating
sum of the reserved widths, including the alternating finish, gives

```math
d\le 2d-2a\le q-p\le2d+1\le K+d.
```

For this estimate pair off successive smaller widths. A last single
slot, if present, has width one. There are at most $`2d`$ unused
slots in the first group. By (1),

```math
\ell\le 2K-k+2d\le 7k-10.
```

## Balancing the remaining counts

The only case left has many ones. Let $`z`$ count all the stars
with more than one child and $`v`$ count the **distinct** such sizes
of odd multiplicity, now including the initial star. We claim

```math
z+v\le k-2,\qquad
c_i-1\le A=\lfloor(k-2)/2\rfloor.
\tag{3}
```

This is immediate for all ones. Otherwise we stopped with a full
block containing a one and $`d_{i+1}<k-1`$. All $`P=z-1-u`$
entries greater than one in the paired list have now been used.
So $`d_i\ge C-1`$ and $`d_{i+1}-d_i\ge C-1+P`$ by the excess
identity. Also $`u+v\le2(C-1)-1`$ since the parity at $`C`$
changed. This gives $`z+v\le P+2(C-1)\le k-2`$, proving (3).
Start afresh, using none of the earlier reservations.

**Last block.** Any odd number $`t\ge2A+1`$ of slots can take all
the counts greater than one together with enough ones to make up
$`t`$. Use consecutive offsets centered at zero. We need the sum
of offsets weighted by the counts to be zero. This suffices by
the [interval theorem][displ], since each offset occurs at least
once. A lone zero offset works directly.

It remains to balance the **excesses** $`c_i-1`$. From every size
of odd multiplicity take one copy. Pair off these $`v`$ distinct
excesses arbitrarily. For a pair $`b,c`$ use offsets $`c,-b`$,
and for any unpaired excess use zero. These offsets are distinct,
within $`[-A,A]`$, and their weighted contributions cancel.
Each remaining equal pair can use a fresh pair of opposite offsets.
Indeed the number of positive magnitudes needed is at most

```math
2\lfloor v/2\rfloor+(z-v)/2
=\lfloor(z+v)/2\rfloor\le A.
```

Fill unused slots with ones. In particular $`t\ge z`$. If all
counts are ones, even a group of even size works by using symmetric
pairs and omitting the middle.

## Ending with a balanced group

We arrange the preceding singletons so that the last block has
enough space on both sides of its middle. Here a singleton is a
star with one child. For any block of $`b`$ singletons take the
nearest $`\lfloor b/2\rfloor`$ pairs of offsets and the middle
if $`b`$ is odd. Reserve slots up through the largest used index.

Put $`J=\max(k,3A+2)`$ and $`W=2J-1\le3(k-1)`$.

### Two blocks

For $`s<3W-1`$, let $`t`$ be the largest odd number such that

```math
b=s-t\ge k+(t-1)/2.
```

Then $`t\ge 2A+1`$ since $`s\ge k+3A+1`$ by the lower bound on
$`s`$. Set $`K=b-(t-1)/2`$, $`d=\lfloor b/2\rfloor`$. Use $`b`$
high singletons, then a low last block of size $`t`$. Its middle
is $`x=b`$, exactly right. We have $`p=t`$, $`q=2d+1`$, and
$`q-p\le K+d`$. Formula (1) gives

```math
\ell=b+1+d-k\le s+1.
```

For the inequality, maximality gives $`K\le k+2`$ and
$`d\le k+t`$. This suffices since $`s+1<3W`$.

### Many full blocks

For $`s\ge3W-1`$ take $`K=J`$, $`d=J-1`$. We can start with as
many full blocks of $`W`$ singletons as needed, alternating high
and low. Each time the middle of the next group is $`J-1`$ past
its first slot. Indeed a step of size $`W`$ goes from zero to
$`J+(J-1)`$ on the first move, and thereafter advances by exactly
one width.

Measure slot indices locally after this prefix, exchanging the
sides if necessary. The first remaining block is again centered
$`J-1`$ past its first slot, and it takes $`J`$ steps to reach the
first slot on the opposite side. Use full blocks until the number
$`r`$ of remaining stars belongs to $`[W,2W-1]`$.

For $`W\le r\le 2W-2`$, finish by $`b`$ singletons followed by
an odd balanced block of size $`t`$. The requirements are

```math
b+t=r,\qquad 2A+1\le t\le W,\qquad J+(t-1)/2\le b\le W.
```

Indeed the last middle is now $`b-J`$ past the first slot.
As $`t`$ increases by two the intervals of possible sums cover
everything from $`J+3A+1`$ through $`2W-2`$. Consecutive intervals
touch or overlap until the last singleton interval $`\{2W\}`$.
The first left endpoint is at most $`W`$.

For $`r=2W-1`$ with all counts one, take groups of $`W,W-1`$.
Otherwise take back one full block from the prefix. We have
$`3W-1`$ stars. Use groups of sizes

```math
W,\quad W+1,\quad W-2.
```

In the first group replace the middle singleton by one of the
larger stars. Give it net advance two or three according to its
parity, inserting extra steps and their reverses there. More
precisely, make these moves **before** the symmetric pairs, which
do not change the coordinate indexing this group. Thus the first
advance is $`W+e`$, $`e=1`$ or 2. The next middle is $`J-1+e`$
past the first available slot. It fits $`J`$ pairs of singletons.
After their advance of $`W+1`$ the last middle is $`J`$ past
its first available slot. Use the balanced group of size $`W-2`$
there. The proof of the balance condition still applies, since
removing one large count cannot increase $`z+v`$.

### Counting the direct leaves

Let $`Q,P`$ count the slots reserved on the first and second sides
of the final groups, respectively. The preceding full blocks cancel
in pairs. With an even prefix $`q-p=Q-P`$, with an odd prefix
$`q-p=W-(Q-P)`$. Here are the counts, including any slots skipped
before the last group on each side.

| Final groups | $`Q`$ | $`P`$ |
|---|---|---|
| $`b,t`$ | $`J+\lfloor b/2\rfloor`$ | $`b-J+(t+1)/2`$ |
| $`W,W-1`$ | $`W`$ | $`W`$ |
| $`W,W+1,W-2`$ | $`2W`$ | $`W+e+1`$ |

In each row $`0\le Q-P\le W`$. For the first row use
$`Q-P=W-\lceil b/2\rceil-(t-1)/2`$. Thus (1) applies.
Also $`2p-s`$ equals $`2P`$ minus the final group total for
an even prefix or $`2Q-W`$ minus it for an odd prefix. Substitution
gives $`2p-s\le1`$ in the first two rows. In the third row
$`W\ge7`$ since (3) and a count above one require $`k\ge4`$.
So $`2p-s\le1`$ there as well. Consequently

```math
\ell\le3J-k\le9(k-1).
```

This completes the proof. $`\square`$

## The third vertex of a diameter

Take a diameter $`v_0,\ldots,v_D`$ of a smallest nongraceful tree.
We know $`D\ge5`$ by the [leaf reduction][reduce]. Cut off all
branches of $`v_2`$ except the one going through $`v_3`$, keeping
$`v_2`$ itself. Every removed vertex is within distance two of
$`v_2`$, by maximality of $`D`$. Thus we have exactly some stars
and some direct leaves to restore. The remaining tree is graceful,
with $`v_2`$ a leaf of eccentricity $`D-2`$.

Consequently **every** working gap there, over all orders of the
remaining tree, must meet the following restrictions. For threshold
$`k\ge2`$ and $`\ell`$ removed direct leaves,

```math
k>1+\ell/9,\qquad
\max_i c_i\ge k\ \Longrightarrow\ k>\ell-2,\qquad
2s-1\le k\ \Longrightarrow\ k>\ell+1.
```

At $`k=1`$ the removed part including its root would have to deny
0 to that root. It has diameter at most four, so the
[zero classification][zero] leaves only the two-star exceptions
with no direct leaf. At a single star the reflection construction
always works for $`k=1`$.

Both ends of **every** diameter have to pass these tests. For
instance if at least $`9(j-1)`$ direct leaves were removed with
$`j\ge2`$, all working gaps with threshold at most $`j`$ are
excluded. The argument does not guarantee a working gap in a
particular range.

## Checks

[The script][check] tests the interval assignments and their
composition. It checks the sums, middle positions and available
slots before applying the displacement theorem. Small examples
also use explicit permutations to check all labels and lengths.

```sh
uv run scripts/labeling-conjectures/check_star_groups.py
```

[gap]: graceful-gaps.md#which-gaps-work
[attach]: graceful-gaps.md#attaching-a-rooted-tree
[tip]: graceful-gaps.md#two-stars-and-a-path
[walk]: graceful-center-walks.md#the-two-coordinates
[reduce]: graceful-gaps.md#a-reduction-to-leaves
[zero]: graceful-rotations.md#which-vertices-can-receive-zero
[displ]: graceful-nullstellensatz.md#a-longer-interval-of-offsets
[check]: ../scripts/labeling-conjectures/check_star_groups.py
