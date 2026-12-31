# Local minima

- [Overview](#overview)
- [Few local minima](#few-local-minima)
  - [Controlling repetitions](#controlling-repetitions)
  - [Edges available to carry a branch](#edges-available-to-carry-a-branch)
  - [How many labels can be reached?](#how-many-labels-can-be-reached)
  - [Paths with prescribed stops](#paths-with-prescribed-stops)
  - [Adding larger jumps](#adding-larger-jumps)
  - [Preparing the low labels](#preparing-the-low-labels)
  - [Merging paths that meet](#merging-paths-that-meet)
  - [Planning the ends of the
    progressions](#planning-the-ends-of-the-progressions)
  - [Growing through the higher labels](#growing-through-the-higher-labels)
  - [Attaching to the targets](#attaching-to-the-targets)
  - [Counting minima in an initial
    interval](#counting-minima-in-an-initial-interval)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

A [local minimum](#few-local-minima) is a label with no smaller neighbor. For
sufficiently large $`N`$, a tree with at most $`N^{1/300}`$ positive local
minima reaches the star. For a fixed bound on their number the cost is
$`O(N(\log N)^3(\log\log N)^{101})`$ slides. The auxiliary edges can start at
many different parents. We merge branches where their paths meet, then use
sumset growth and jumps on a sequence of geometric scales to reach prescribed
labels. In fact it suffices to count [in one initial
interval](#counting-minima-in-an-initial-interval). For any fixed
$`0<\alpha<1/14`$ and sufficiently large $m$, at most $`m^\alpha`$ positive
local minima in $`[0,m]`$ suffice, independently of the number outside the
interval. The improved exponent uses a [permutation
argument](token-permutations.md#permuting-tokens-with-slots-missing) with
missing slots and missing tokens.

**Builds on** the [construction for trees close to a
star](near-stars.md#giving-the-two-ends-a-common-unit-edge), the [rank
observation](edge-intervals.md#comparing-consecutive-prefixes) and the theorem
on [missing spokes](spokes.md#some-initial-spokes-can-be-missing).

## Few local minima

Call a label a *local minimum* if it has no smaller neighbor.
Write $`b(T)`$ for the number of positive local minima. It is the
number of repetitions in the list of upper endpoints. With the
tree rooted at 0, every positive local minimum has a parent
larger than itself.

**Theorem.** *Let $`N`$ be sufficiently large and
$`0\le r\le N^{1/300}`$. Put $`B=r+3+\lceil\log\log N\rceil`$.
Every tree with $`b(T)\le r`$ reaches the star at 0 in*

$$O(N B^{101}(\log N)^3)$$

*slides.* We take $`r`$ integral. The powers here allow slack in
several counting arguments. In particular this is an asymptotic
bound, with no claim about the threshold for $`N`$.

For example, if the tree can be oriented toward 0 with at most
two edges pointing to larger labels, we can take $`r=2`$. Even
with $`r=1`$, the tree may have only one edge at 0. Take the star
at 1 on $`[1,N]`$ with $`0N`$ added.

Here the labels we can borrow are attached at **different**
parents. We reduce to lifting exchanges in forests missing 1,
keeping the number of repetitions under control. In each lift we
grow two branches. There are three main ideas.

1. Start many paths at prime lengths. If they concentrate at one
   label, we can merge them and use any of their starting labels
   for the next step. Otherwise we bound the total displacement
   of the paths from arithmetic progressions.
2. Obtain many labels in each branch with differences of greatest
   common divisor 1. Adding these labels to a set of lengths gives
   a sumset estimate for the number of places the branch can reach.
3. Keep some of the labels we reach on geometrically increasing
   scales. One step using such a label translates a large set of
   reachable positions with little loss.

### Controlling repetitions

Use the [path of forests](near-stars.md#the-path-and-its-cost) with a specific
choice. In the component $`U`$ missing 0 take the **least** $`b>1`$
if possible, replacing the edge of length $`b`$ by $`0b`$. When
$`U=\{1\}`$ use the other step of that path.

The total number of repetitions of upper endpoints stays at
most $`r+1`$. Indeed when we insert $`0b`$, the only possible
existing edge with upper endpoint $`b`$ is $`1b`$, by minimality.
In the other step we insert $`\{1,d+1\}`$ at the largest incorrect
length $`d`$, so $`\{0,d+1\}`$ is already present. Thus *every*
insertion that adds a repetition makes a pair $`0i,1i`$.
At most one such pair can be present by acyclicity. Deleting
either edge of the pair removes a repetition. Formally, the
number of repetitions minus the number of such pairs never
increases.

It suffices to lift one change in this path. As in the [common unit edge
construction](near-stars.md#giving-the-two-ends-a-common-unit-edge), we may
suppose there is no common unit edge. Take the common forest $`\Phi`$ missing
1 and $`d`$. Choose targets $`v<w`$ in the two ends, so $`w\ge v+2`$. Protect
them, $`0,N`$ and the endpoints of the two choices for each of 1 and $`d`$.

### Edges available to carry a branch

Temporarily discard edges in $`\Phi`$ to keep just one at every
upper endpoint. Orient each retained edge from its upper endpoint
$`x`$ to its lower endpoint $`h_x`$. This gives a forest with paths
decreasing toward roots. Since we discarded at most $`r+1`$ edges,
the map $`f(x)=x-h_x`$ is an injection between subsets of
$`[1,N]`$ each missing at most $`R=r+3`$ labels. For each $`j`$

```math
 \#\{x:f(x)\le j<x\}\le R.
```

Indeed at least $`j-R`$ of the first $`j`$ values are already
used at indices at most $`j`$. Three consequences are useful.

- We have $`\sum_{x\le t}h_x\le Rt`$ by summing over cuts.
- In an interval of length $`s`$ there are at most $`R(1+s/H)`$
  indices with $`h_x>H`$. Count the last $`H`$ cuts of each of
  the intervals from $`f(x)`$ to $`x`$.
- Any path to a root has $`O(R)`$ labels in $`[u,2u]`$.
  Apart from the last such label, each has $`h_x\ge u`$.

Protect also the roots and the endpoints of discarded edges. Exclude
the protected labels and the labels on their paths to roots. We
exclude $`O(R^2\log N)`$ labels in all, only $`O(R^2)`$ per
$`[u,2u]`$.

Choose any remaining labels, provided none lies on another's path
to its root. Each chosen $`x`$ has a whole subtree attached by
$`h_x x`$. The subtrees are disjoint and contain no protected
labels. They have the same attachments in both completions, so we
may treat them as leaves carrying the subtrees along.

Suppose a branch hangs by $`h_x x`$, with some earlier labels already
in it. From **any** label $`a`$ in this branch we may move the
attachment edge to

```math
 \{a,y\},\qquad y=f(x)+a,
```

if $`y`$ is a fresh chosen label. The branch now hangs by $`h_y y`$
and contains all its earlier labels and $`y`$. We may bring two
disjoint branches to the same fresh label by making one such move
for each branch.

### How many labels can be reached?

We first specify what we need from the two branches and show
how to use it. All implicit constants below are absolute. Put

```math
 Q=\lceil B^{49}\log N\rceil,\quad P=Q^2,\quad
 D=B^6P,\quad W=100P^2,\quad m_0=\lfloor P/B^3\rfloor .
```

In particular $`\log P=O(B)`$ and
$`W^2/m_0=O(B^{297}(\log N)^6)=o(N)`$. We will prepare the
branches in $`O(P)`$ slides with the following properties.

1. Each hangs at a label in $`[6W,6W+o(W)]`$. All labels chosen
   so far are at most $`6W+o(W)`$. Each branch has a set
   $`A\subset[W,6W+o(W)]`$ of $`m\ge m_0`$ labels with
   diameter $`\Delta\ge4.9W`$ and $`\gcd(A-A)=1`$.
2. Above $`100D`$ there is a set of holes, missing the attachment
   labels. All other labels have $`h_x\le D`$. In any interval
   of length $`s`$ there are $`O(B^2(1+s/D))`$ holes plus the
   number of members there of a set $`Z`$ satisfying

```math
 |Z\cap[1,t]|=O(B^{-17}t/P)\qquad(1\le t\le N).
```

All labels above the ones already chosen, except holes, are
available for both branches. In particular the path condition
holds for the whole set together with the earlier choices.

**Sumset bound.** For a nonempty finite set $`S`$ of integers, with
$`s=|S|`$, we have for an absolute $`c>0`$

```math
 |S+A|-s\ \ge\ c\min(\Delta,\sqrt{ms}).
```

For $`s\ge K\Delta^2/m`$ with $`K`$ a sufficiently large absolute
constant, the gain is at least $`0.95\Delta`$.

Translate $`A`$ to have minimum 0. Modulo $`\Delta`$ its $`m-1`$
residues generate the group. Each addition of $`A`$ increases a
nonempty set of residues by at least $`(m-1)/2`$, unless it fills
the group. Indeed by Kneser's theorem [[14, Theorem 7.1]][ref] the
gain is at least $`|A+H|-|H|`$ for the stabilizer $`H`$ of the sum,
reading $`A`$ modulo $`\Delta`$. If $`H`$ is proper then $`A+H`$
contains at least two cosets, giving the bound.

Thus for the $`t`$-fold sum $`tA`$

```math
 |tA|\ge c'\min(t\Delta,t^2m).
```

Use half the additions for residues and the rest for multiples of
$`\Delta`$, handling $`t=1`$ directly. With
$`d=\lceil 2\Delta/(m-1)\rceil`$ we also have
$`|tA|\ge(t-d+1)\Delta`$ for $`t\ge d`$.

By Plünnecke's inequality [[15, Theorem 1.1]][ref], for some
nonempty $`U\subseteq S`$

```math
 |U|+|tA|-1\ \le\ |U+tA|\ \le\
 |U|\left(\frac{|S+A|}{s}\right)^t.
```

Thus the gain is at least $`(s/t)\log(1+(|tA|-1)/s)`$.
For $`m/2\le s\le K\Delta^2/m`$ take
$`t=\lceil\sqrt{s/m}\rceil`$, giving the first bound with a
constant depending only on $`K`$. For smaller $`s`$ use $`|S+A|\ge m`$.
For the large range take $`t=100d`$ and $`K`$ sufficiently large,
so the logarithm at the stated lower bound on $`|tA|`$ is at
least $`0.98`$ times its linear approximation.

### Paths with prescribed stops

Call a label above $`100D`$ regular if it is available, counting
the two attachment labels as available, and every interval containing
it of length $`s\ge W`$ has at most $`s/(B^{7/2}P)`$ holes. Both
attachment labels are regular by the prefix bound on $`Z`$. Here
and below we test only the holes of property 2. In particular the
ordinary holes outside $`Z`$ cost just $`O(s/(B^4P))`$.

Up to any $`t\ge10W`$, at most $`O(B^{-13}t)`$ labels above the
prepared branches are irregular. Indeed a violating interval
through such a label must end by $`2t`$ by the prefix bound. Pick
disjoint violating intervals, taking a longest remaining one each
time and discarding all that meet it. Tripling the selected intervals
covers all violations. Their total length is
$`O(B^{7/2}P\cdot B^{-17}t/P)`$ by counting $`Z`$. Include the
holes themselves using property 2.

We will join regular labels in increasing order. We may forbid
a fixed number of further labels in each interval of length $`7W`$,
keeping the specified stops. Set

```math
 M=\lceil C W^2/m_0\rceil
```

with $`C`$ a sufficiently large absolute constant. A step from
$`x`$ to $`f(x)+a`$ with $`a\in A`$ advances by between
$`W/2`$ and $`7W`$. We may start at the attachment label even
if the other branch has used slightly higher labels. In the
abstract search allow all nonholes near the start, since the
first forward step jumps over all such earlier choices.

**The initial scale.** From the first stop mark all labels
reachable by these steps, and from the second mark all labels
from which we can reach it. We count each search separately.
Within any distance $`t\in[M,4M]`$ that fits in the gap, each
search marks at least $`0.60t`$ labels. Divide into consecutive
blocks of $`7W`$ labels starting with the initial label in the
respective direction. Use just the full blocks.

If $`s_j`$ labels in the first $`j`$ blocks are marked in one
of the searches, the next block gains at least

```math
 c\min(\Delta,\sqrt{ms_j})-E_{j+1}
```

marks, with $`0.95\Delta-E_{j+1}`$ available in the large range
of the sumset bound. Here $`E_i`$ counts holes and exclusions in
the first $`i`$ blocks, with an extra $`R`$ allowed. For the forward
search add $`A`$ to the $`s_j`$ distinct $`f`$-values. All sums
except holes are marked, and at most $`s_j`$ are in the first
$`j`$ blocks. For the backward search subtract $`A`$ from the
marked labels. A proposed value $`u`$ requires a predecessor
$`x`$ with $`f(x)=u`$. In an interval at most $`R`$ more values
than indices are missing, by the cut count at its left end. All
available predecessors stay in the blocks since the steps are
positive. The first block in either search has at least $`m-E_1`$
marks using just the initial label.

For the blocks in question

```math
 E_j=O(jW/(B^{7/2}P)+j+R)=o(\min(jm_0,W)),
```

since $`j=O(W/m_0)`$. Thus after $`O(W/m)`$ blocks each search
marks at least $`4.5W`$ labels in **every** further block.
Indeed up to $`s_j=K\Delta^2/m`$ the gain before losses is at
least $`c''\sqrt{ms_j}`$ with $`c''>0`$ absolute. Induct on
$`s_j\ge\delta j^2m`$ with $`0<4\delta<c''\sqrt{\delta}`$
and $`\delta`$ sufficiently small. Beyond the threshold use
$`0.95\Delta\ge4.655W`$. The initial loss in distance is
$`O(W^2/m)`$, which gives the count by the choice of $`C`$.
The paths use $`O(M/W)`$ steps by the minimum advance.

### Adding larger jumps

For a gap of size $`g\ge M`$ assume that for each real
$`4M<t\le g`$ we already have some label $`a\in[t/3,2t/3]`$
in this branch. We can join the two stops in

```math
 O(M/W+\log N)=O(B^3P)
```

steps. All these extra increments are fixed before the search.
Thus we can also search backwards using them.

In either search consider the distances $`1,\ldots,t`$ from its
starting point, with $`t`$ integral. We have just proved that for
$`M\le t\le4M`$ the fraction missing is at most $`0.40`$.
For larger $`t`$, keep the marks through distance $`a`$.
Translate those through distance $`t-a`$ by one jump with
increment $`a`$. The new distances lie in $`[a+1-D,t]`$,
are distinct, and overlap the first range in at most $`D`$
positions. The forward translation uses injectivity of $`f`$.
In the backward translation we need $`f^{-1}(y-a)`$ at a
marked label $`y`$. As before, missing or unusable preimages
cost at most the holes and exclusions in the interval plus
$`O(R)`$, by the cut count.

Consequently a bound on the missing fraction up to $`2t/3`$
starting at $`M`$ increases by at most

```math
 O\left(\frac{1}{B^{7/2}P}+\frac{1}{W}+\frac{D+R}{M}\right).
```

Indeed both smaller counts are in range and their denominators
sum to $`t`$. There are $`O(\log N)`$ levels, each adding at most
one step to the paths. The accumulated error is $`o(1)`$, so at
$`t=g`$ the two searches meet.

Here is how to supply the increments. The required stops below
are separated by at least $`\eta N`$, with $`\eta=10^{-6}`$,
including the gap from the branch start. Before the first such
stop, visit a regular label in $`[2.1M,2.2M]`$, then repeatedly
one between $`1.5`$ and $`1.6`$ times the preceding one, until
first reaching $`\eta N/10`$. The first gap is between $`M`$
and $`4M`$ and all subsequent gaps are at least $`M`$. For each
larger gap the previous visits give the required increments,
since the intervals $`[3a/2,3a]`$ overlap and cover from $`4M`$
to three times the latest visit. Subdivide the remaining gaps
using regular labels so each piece has length between
$`\eta N/10`$ and $`\eta N/5`$. This is possible by taking
approximately equal pieces with lengths strictly inside those
bounds and using the irregular label count.

Reserve the visits in advance for both branches, avoiding all
prescribed labels. The new visits use only boundedly many places
in each block. Any path we take also uses only boundedly many
places per block by the minimum advance. We can therefore avoid
the first path when choosing the second. With $`O(\log N)`$
gaps the cost per branch is $`O(B^3P\log N)`$ slides.

### Preparing the low labels

We now construct the two branches promised above. We will first
choose labels in $`[P,100D]`$ with $`h_x<P/10`$, avoiding the
protected exclusions and undefined indices. Such labels have
disjoint subtrees automatically. Above $`100D`$ omit as ordinary
holes the undefined indices, the protected exclusions and the
indices with $`h_x>D`$. In an interval of length $`s`$ these
cost $`O(B^2(1+s/D))`$ by the interval and path counts. Also omit
as $`Z`$ any further index whose path from its parent to the root
meets a chosen low label. This ensures the path condition, since
other labels above $`100D`$ have parents at most $`D`$.

We can ensure the prefix bound on $`Z`$ by forbidding some low
labels in advance. For a low label $`v`$ count the indices up to
$`t`$ above $`100D`$ with $`h_x\le D`$ whose path from $`h_x`$
to the root contains $`v`$. The sum of these counts over $`v`$ is

```math
 O(B^3 t/P).
```

Indeed there are at most $`Rt/P`$ candidates with $`h_x\ge P`$,
each with $`O(R(1+\log(D/P)))`$ labels on the path in $`[P,D]`$.
Forbid $`v`$ if its count exceeds

```math
 B^{20}(\log N)t/(P Q)
```

for any dyadic $`t`$ through $`2N`$. This forbids $`O(Q/B^{17})`$
low labels. We will use only $`O(B^{12})`$ low labels, giving
the desired bound on $`Z`$ by rounding $`t`$ up and using
$`Q\ge B^{49}\log N`$.

**A supply of primes.** Among the primes $`\ell\in[P,1.2P]`$
take those with $`f(p)=\ell`$, $`p\le1.2P`$. We lose at most
$`2R`$ to missing indices and to the cut at $`\lfloor1.2P\rfloor`$.
There are $`\gg P/\log P`$ primes [[11]][ref]. Using
$`\sum_{p\le1.2P}h_p\le1.2RP`$ and pigeonholing gives a pool
of $`\gg P/B^3`$ primes with a common $`h=h_p=O(B^2)`$.
Thus $`p=h+\ell`$.

We may require that on each progression $`h+j\ell`$, $`j\ge1`$,
at most $`B^5`$ terms above $`100D`$ through $`W`$ are undefined,
protected exclusions or have $`h_x\ge P/10`$. These failures
total $`O(BP)`$ in the whole interval by the cut and path bounds.
Each affects at most two primes by divisibility of $`x-h`$, so
the discarded primes number only $`O(P/B^4)`$.

### Merging paths that meet

Starting at each $`p`$, take successive steps $`x\mapsto f(x)+p`$
while in $`[P,100D]`$, stopping before passing $`100D`$. Discard
a path on hitting any forbidden low label, including failure of
$`h_x<P/10`$. For the second branch forbid all low labels used by
the first as well. In all there are $`O(Q/B^{17})`$ forbidden low
labels since all losses besides the count for ancestors cost only
$`O(B^{12})`$. Before a failure the gaps are between $`P/2`$ and
$`2P`$, so each path uses $`O(B^6)`$ labels.

Suppose $`Q`$ paths reach the same allowed label $`x`$. We can
grow a single branch through any selection of their starts to
$`x`$. Keep one path and run each additional path only to its
first intersection with the union so far. Order the slides by
increasing departure label. Each step then has its own starting
label in the moving branch, including steps after a merger.
This works even when the paths originally separated again.

Continue from $`x`$ to within $`2P`$ of $`100D`$, using any of
the $`Q`$ increments $`p`$. The destinations at each step are
distinct and fewer than $`Q`$ are forbidden. Decide these steps
first, then keep just the paths for the increments used, plus
two distinct paths into $`x`$. This costs $`O(B^{12})`$ labels.
Each start retains its first step, since no start can occur after
the first position on any path. The first two labels of the
two retained paths thus witness differences $`\ell,\ell'`$ of
greatest common divisor 1. We have a list with gaps at most
$`2P`$ from a start to the final label.

Otherwise fewer than $`Q`$ paths visit each allowed label. The sum
of the displacements $`h_x`$ over all visits before failure or
termination is at most $`100QRD`$. Discard paths with displacement
sum greater than $`B^{12}Q`$ at a cost of $`O(P/B^5)`$ primes.
On each remaining path including its possible first failure, the
$`j`$-th label lies in $`[jp-B^{12}Q,jp]`$. Thus a forbidden
label costs at most

```math
 \sum_{j\le 201 B^6+2}(1+B^{12}Q/j)=O(B^{13}Q)
```

starts. The total lost is $`O(P/B^4)`$. Hence $`\gg P/B^3`$
paths succeed. Here the displacement sum argument avoids any
constant exponential in the number of steps.

If a successful path leaves its progression, keep this path.
Its first two labels $`p,p+\ell`$ and an off-progression label
give differences of greatest common divisor 1. Otherwise choose
two successful paths with distinct primes $`\ell,\ell'`$ for
which the meeting label $`h+\ell\ell'`$ is defined, outside
the protected exclusions, with displacement below $`P/10`$.
There are only $`O(BP)`$ forbidden meeting labels, each costing
at most one unordered pair by unique factorization. On these
two paths every step has gap exactly the corresponding prime,
since $`h_x<P/10`$. The paths are disjoint up to $`100D`$.

This gives the initial lists for one branch. Repeat with their
low labels excluded to get those for the other branch, using
the same prime pool. The primes used for the two branches are
therefore distinct.

### Planning the ends of the progressions

If we already have differences of greatest common divisor 1,
let $`t_0`$ be the final low label of this branch. Otherwise
plan to continue each progression through the meeting label.
Consider only terms above $`100D`$ that are defined, outside
the protected exclusions, with displacement below $`P/10`$.
These automatically miss $`Z`$. If the other branch also has
two progressions, drop all terms of intersection with those.
Each pair of progressions shares only $`O(1)`$ terms through
$`W`$ by coprimality. Neither meeting label is lost, since
all four primes are distinct and the displacement $`h`$ at
their starts is the same.

For each progression look at the last low term and all these
candidate terms **before** the meeting. If at some term $`x`$
we have $`h_x\ne h`$, end at the first such term and use only
this progression for the branch. If both progressions offer
this option, either suffices. Otherwise plan to bring both to
the meeting label. Let $`t_0`$ be this specified end in either
case. All plans satisfy

```math
 100D-2P\le t_0\le W/10 .
```

Finish the two branches in order of increasing $`t_0`$, breaking
ties arbitrarily. In finishing the first, reserve the other
specified end. The point of specifying only the end is that the
second branch can fill in its progressions **after** seeing the
first branch's later moves.

Here and in the construction below, visits after the first branch's
$`t_0`$ will be at least $`B^3P`$ apart, with $`O(\log P)`$
exceptions. To realize a plan use every candidate through its
specified end, omitting positions occupied by the other branch.
In the second plan the earlier parts of the first branch cause
no conflict by the disjointness choices. Thus in any interval
of length $`s`$ each progression loses only

```math
 O(B^5+s/(B^3P))
```

terms. In particular a gap of $`j`$ terms has $`j=O(B^5)`$, so
$`h+j\ell`$ is on the initial list. It is exactly the increment
required since $`h_x=h`$ at the point of departure. These slides
are therefore possible, including both final slides to a common
meeting label when required.

In the case of an early end with $`h_x\ne h`$, the first step
of the next construction uses a visited label and hence leaves
the progression. In all cases we now have, or obtain at that
step, three labels

```math
 p,\quad p+\ell,\quad z\not\equiv p\pmod\ell,
 \qquad \max(p+\ell,z)<W/4 .
```

Indeed in the case of a merger take one of the first two labels
for the other prime as $`z`$. Also at least $`cY/P`$ labels
of the branch occur in $`[8D,Y]`$ for every
$`80D\le Y\le t_0`$ with $`c>0`$ absolute, by the initial list
and the bound on missed terms.

### Growing through the higher labels

For the first branch put $`\lambda=B^3`$, and for the second
$`\lambda=B^{5/2}`$. Starting at $`t_0`$ we advance normally by
at least $`\lambda P`$ at each step, up to the first visit at
or above $`6W`$. Choose the least visited increment giving this
advance to an allowed new label. At the first step require an
advance of at least $`3D`$ to clear the low range. We also
allow the following special steps to arrange the greatest common
divisor among the **high** labels.

On first reaching $`W+2D`$, take one further normal step. Keep
all visited labels at least $`W`$. While the greatest common
divisor of their differences
exceeds 1, choose a prime divisor $`q`$, preferring one different
from $`\ell`$. Try an increment from $`p,p+\ell`$, or from
$`p,z`$ if $`q=\ell`$, giving a new label outside the common
class modulo $`q`$. There is such a choice. On failure make a
normal step. Stop the trials on reaching $`4W`$ if necessary.

A success reduces the greatest common divisor by a factor of at
least two. Thus there are $`O(\log P)`$ successes, at most one
using $`z`$. Allow a retreat on a success, of at most $`D`$.
The new label is still above $`W`$ and is fresh by the choice
of residue, provided we avoid the other branch. Recover after
each success by a normal step requiring a gain of $`\lambda P`$
over both the new label and the preceding maximum. These rules
give the asserted spacing except for the successful trials.

**Cost of avoiding holes.** The following details verify that
the normal rule never gets stuck and bound the distance it spends
on detours. Outside $`Z`$ the number of forbidden positions in
an interval of length $`u`$ in the range of the proposed advances
is at most

```math
 O(B^2(1+u/D))+
 \begin{cases}
 0 & \text{for the first branch},\\[2pt]
 O(u/(B^3P)) & \text{for the second branch}.
 \end{cases}
```

For the second branch all advances pass the first branch's
$`t_0`$ by the order of construction. This is why its possibly
dense progression no longer costs anything. The exceptional
visits and the reservation of one end are absorbed in $`O(B^2)`$.

Write $`X`$ for the current maximum. We maintain the estimate

```math
 \#\{\text{visited labels in }[8D,Y]\}\ \ge\
 \frac{Y}{100\lambda P}\qquad(80D\le Y\le X).
```

This holds at the end of the plan. For a normal step at $`x`$
the least increment we ask for is some $`b\le5D`$, namely
$`h_x`$ plus the required advance. For
$`\lambda P\le u\le X/10`$ try increments in $`[b,b+u]`$.
Up to $`u=80D`$ the initial list gives $`\gg u/P`$ candidates
by its gap bound. For larger $`u`$ use the estimate at $`Y=u`$
to get at least $`u/(100\lambda P)`$. In each case the preceding
bound outside $`Z`$ costs less than half the candidates for large
$`B`$. At $`u=\lfloor X/10\rfloor`$ the number in $`Z`$ is also
smaller than half, by the prefix bound through $`2X`$.

Thus the step is possible. Its excess $`e`$ over the requested
advance satisfies

```math
 e\le \lambda P + O(\lambda P\,|Z\cap I|)+1,
```

where $`I`$ runs from the first proposed destination to just
before the chosen one. Indeed if $`e-1\ge\lambda P`$, apply
the candidate count with $`u=e-1`$. The charge intervals are
disjoint as they all lie strictly above the preceding maximum.
In particular every normal step is $`o(W)`$.

To check the maintained estimate even inside the last gap, consider
a prefix through $`Y`$. For $`Y\le2t_0`$ use the initial estimate
through $`\min(Y,t_0)`$. For $`Y>2t_0`$ sum the costs up to the
first step reaching or passing $`Y`$. All charge intervals lie
below $`2Y`$ by the bound $`u\le X/10`$ and the size of the
requested advance. The total charge beyond $`2\lambda P+1`$
per normal step, allowing for the initial clearing step, is
at most

```math
 3D+O(\lambda P\,|Z\cap[1,2Y]|)=3D+o(Y)
```

when measuring increases of the maximum. Recovery steps request
only $`\lambda P`$ above that maximum. Successful trials add
at most $`W/4+O(P\log P)`$, and only for $`Y\ge W`$.
Thus at least $`Y/(100\lambda P)`$ normal visits are already
in $`[8D,Y]`$, even discounting the last step. This closes
the induction.

**Completing the count.** For a given trial increment a forbidden
label accounts for only one failure, by injectivity of $`f`$.
So up to $`4W`$ the number of failures is at most

```math
 O\left(B^2(1+W/D)+B^{-17}W/P\right)
```

plus $`O(W/(B^3P))`$ for the second branch. In either case
this is $`o(W/(\lambda P))`$. Their normal steps, including
all the charges to $`Z`$, therefore use only $`o(W)`$ distance.
Together with the bound on successful trials and their recoveries
this gives greatest common divisor 1 before $`4W`$.

Continue normally to $`6W`$ and take as $`A`$ all visited labels
at least $`W`$. Its diameter is at least $`4.9W`$ since both
thresholds have overshoot $`o(W)`$. Just from $`4W`$ to $`6W`$
there are at least $`m_0`$ visits by the same step bound and
$`W=100P^2`$. The preparation used $`O(B^{12})`$ low labels,
$`O(W/P)`$ progression terms and $`O(W/(\lambda P)+\log P)`$
further visits. This proves the two properties in $`O(P)`$ slides.

### Attaching to the targets

For each target $`z`$ we will bring a branch through a prescribed label $`p`$
and hang it from $`z`$. For the two branches take $`p=s,s+1`$ where $`s/N`$ is
close to $`0.0001`$. Also choose an independent intermediate label $`q`$ for
each. As in the [common unit edge
construction](near-stars.md#giving-the-two-ends-a-common-unit-edge), use a
window for $`q/N`$ within $`10^{-4}`$ of one of $`0.01,0.05,0.25`$ such that

```math
 z\ge 2q+10^{-4}N\qquad\text{or}\qquad z\le q/2-10^{-4}N .
```

Let $`k=|z-q|`$ and $`x=f^{-1}(k)`$. We justify the choices below.
All the required labels are regular, and the displacements used in
the final attachments are at most $`B^4`$ at $`x,y`$.

- For large $`z`$, grow through $`p,q`$ to $`x`$. Slide $`e_k`$
  to $`\{q,z\}`$.
- For small $`z`$, if $`x=q`$, simply grow through $`p`$ to $`q`$.
  Its parent is already $`z`$.
- Otherwise, for small $`z`$ put $`y=x+k`$ and $`u=x+f(y)`$.
  Grow through $`p,q`$ to $`y`$, leaving $`x,u`$ untouched.
  Slide $`e_k`$ to $`\{x,y\}`$, then $`e_{f(y)}`$ to $`\{x,u\}`$,
  then $`e_k`$ to $`\{q,z\}`$. The first slide adds $`x`$ to
  the branch at $`y`$. The second puts this branch under $`u`$.
  The third detaches the part containing $`p,q,y`$ from $`x`$
  and attaches it to $`z`$.

In the last case we will have $`y=2k+O(B^2)`$ and
$`u=3k+O(B^4)`$, so all the auxiliary labels fit. The distances
between successive stops in each growth are at least $`\eta N`$.

To see that the choices exist, take $`s`$ uniformly within
$`10^{-5}N`$ of $`0.0001N`$, and the two $`q`$'s independently
and uniformly in their windows. Missing values of $`f`$ and
irregular labels cost probability $`o(1)`$ for $`p,q,x`$,
since $`k`$ varies injectively with $`q`$. Require
$`h_x\le B^2`$ at a cost $`O(1/B)`$ by $`\sum h_x\le RN`$.
Then $`y`$ has multiplicity $`O(B^2)`$ as a function of $`q`$.
Requiring regularity and $`h_y\le B^4`$ costs $`o(1)`$ by the
irregular label count and the same sum. Now $`u`$ has multiplicity
$`O(B^4)`$, so requiring its regularity also costs $`o(1)`$.
Accidental coincidences between the two independent sets of
auxiliary labels and with $`s,s+1`$ cost $`o(1)`$ as well.
Within one set only $`x=q`$ can occur, which was handled separately.

Avoid all reserved labels except for the prescribed stops in
each growth, and the first path when choosing the second.
These cost only boundedly many additional exclusions in each
block. All the preparations work in both completions of the lock.

Finally put the unit edge between $`s,s+1`$, slide $`e_d`$ and
put back the desired unit edge. Undo the preparations. Each
change of the projected path has lifted in $`O(B^3P\log N)`$
slides. There are at most $`2N`$ changes, giving the theorem.

### Counting minima in an initial interval

We can count in a **single initial interval**, even if it is
short compared with the full label set. Write $`b_m(T)`$ for
the number of labels in $`[1,m]`$ with no smaller neighbor.
Only edges within $`[0,m]`$ affect this count.

**Local theorem.** *Fix $`0<\alpha<1/297`$. For all sufficiently
large $m$ and any $`N\ge m`$, a tree with $`b_m(T)\le m^\alpha`$
reaches the star at 0.*

Reflection gives the same test with larger neighbors near $N$.
In particular, in a component missing the stars, **every** tree
has more than $`m^\alpha`$ such minima and more than $`m^\alpha`$
such maxima at every sufficiently large scale $`m\le N`$.

We will make a much shorter initial interval almost a star.
There are two points to check. In the projection we must be
able to insert one specified edge at low cost. To lift back
we need the branches only on $`[0,m]`$, even though some of
the intermediate positions can lie anywhere in $`[0,N]`$.

#### Inserting one edge in the projection

Set $`h=\min(m,N+1-m)`$. Fix the lengths above $m$ and $s$
other lengths as a forest $F$, where $`s\le h/24`$ and $h$
is sufficiently large. Omit one free length $q$. Start with
any forest containing $F$ and one position of every remaining
length except $q$. For any such remaining length $i$, a
specified position independent over $F$ can be installed in
$`O(\log m)`$ exchanges, each changing one free position.

Contract $F$. If the desired pair joins the two trees, or its
path contains the position of $i$, just exchange. Otherwise
start a search from every color on the path. For each reached
color inspect all its positions. If one joins the two trees,
we have an exit. Otherwise reach all colors on the paths of
these positions.

For the cumulative set $I$ at a round before an exit, the
edges of the next cumulative set span all positions of $I$.
By the [rank observation](edge-intervals.md#comparing-consecutive-prefixes)
and its estimates, a single color has rank at least
$`h/3-s\ge h/4`$. For two or more colors the rank is at least

```math
 \min(m-s,\,|I|+h/3).
```

Full rank forces an exit since the forest has rank $`m-s-1`$.
Thus within a bounded number of rounds we finish or reach
$`|I|\ge 2h`$, which requires $`h=N+1-m`$. Now use
[[10, Corollary 5.4]][ref] after identifying $0,N$.
The remaining contractions cost at most $`h-2+s`$, so the
rank is at least

```math
 \min(2|I|,N-1)-(h-2+s)
 \ \ge\ \min(4|I|/3,m-s).
```

This proves the logarithmic bound on the search depth.

Follow a shortest discovery path backwards from the exit,
changing each color to its witnessing position. Each pair
now joins the two trees. Indeed its old path used the next
color and no later one, so that path was intact until the
next color changed and its ends then separated. Only the last
change in this reverse order hits the original path of the
desired pair. This separates its ends and we can install it,
even if $i$ itself was used on the way.

#### Choosing the short spokes

Take $`\alpha<\beta<1/297`$, put $`t=\lfloor m^\beta\rfloor`$
and write $`r=b_m(T)`$. The branch proof above works with any
$B$ tending to infinity for which $`B^{297}(\log N)^6=o(N)`$
and $`B\ge r+3+\lceil\log\log N\rceil`$ when bounding the
total number $r$ of minima on the full interval. Indeed the
only size comparison with $N$ needed for the auxiliary scales
is $`W^2/m_0=o(N)`$. If $`h<48t`$ there are at most
$`r+48t`$ minima in all and this already suffices.

Otherwise keep one edge ending at each of the $`m-r`$ distinct
upper endpoints in $`[1,m]`$. Their lengths are at most $m$.
Fix all the other edges to start with. This gives $r$ short
prescriptions besides the long prefix, and every tree of the
fixed forest meets $`[0,m]`$ since all the edges set aside lie
there.

Omit the least length $q$ among those set aside, so $`q\le r+1`$.
To make sure we can always put it back, temporarily identify
the labels of $`[0,m]`$ in each residue class modulo $q$.
There are now at most $q$ components, and the old edge of
length $q$ is a loop. Fix at most $`q-1`$ more edges from the
starting tree to connect these components. Undo the temporary
identifications. In any two-tree forest containing the fixed
edges, some pair of length $q$ within $`[0,m]`$ crosses the cut.
Otherwise the identifications would leave it disconnected.

Choose as many as possible of the spokes $`\{0,i\}`$ through
$t$, avoiding fixed lengths and $q$ and keeping independence
over the fixed edges. We lose at most $`2r+1`$ to lengths
and $`2r`$ to cycles. Indeed the fixed forest has at least
$`m+1-2r`$ trees, all meeting $`[0,m]`$, so it costs at most
$`2r`$ in rank there. Install the chosen spokes successively,
fixing them as we go. We always have $`s\le2r+t\le h/24`$.
The whole projected path uses $`O(t\log m)`$ exchanges.

#### Lifting inside the interval

Consider one exchange at length $d$. In the common forest
$`\Phi`$ missing $q,d$ all three trees meet $`[0,m]`$. Take
one target in each of two trees joined by neither choice of
$d$. Both forests have completions by length $q$. We can
choose these before lifting and change freely between such
completions at each stop.

Keep in $`\Phi`$ just the unchanged edges from the $`m-r`$
initially set aside. At most $`R=O(r+t\log m+1)`$ of the $m$
upper endpoints are missing, with the same bound for missing
lengths. This is precisely the [downward forest][carry-min]
on the local interval. In the forest of **all other edges**
of $`\Phi`$, every tree meets the interval, and there are at
least $`m+1-R`$ trees. Protect all the local labels sharing
one such tree with another local label. This costs at most
$`2R`$ labels. Also protect the local representatives of the
targets and the endpoints of the two positions each of $q,d$,
and the roots of the downward forest.

Excluding the paths from these labels to the roots as before
leaves the same branch construction. Indeed a selected subtree
meets only trees with a single local label in the forest of
other edges. It carries those trees along, and none contains
a protected endpoint. Use the local size $m$ and
$`B=O(m^\beta\log m)`$ large enough for the bounds on missing
and protected labels. We still have $`B^{297}(\log m)^6=o(m)`$.
In the [last attachments](#attaching-to-the-targets) choose
the two stops $`p,p+q`$ in place of $`p,p+1`$, using here
$q$ for the omitted length. This works since $`q=o(m)`$.
Both stops are uniform on translated windows of the same
size and their macroscopic gaps to the next stops are unchanged
up to $`o(m)`$. The targets need only be distinct.

The two stops now belong to the desired two trees. Change
length $q$ to their pair, exchange $d$, restore the chosen
completion at $q$ on the new side, then undo the preparations.
Thus every exchange lifts. In the final tree at most
$`4r+1=o(t/\log t)`$ spokes through $t$ are missing. The
[boundary theorem](spokes.md#some-initial-spokes-can-be-missing)
finishes the proof.

[carry-min]: #edges-available-to-carry-a-branch

The [checker][local-check] tested 40 paths of insertions,
32 with $`q>1`$, and a three-exchange example in which the
target length occurs twice. These tests check the projected
forests. Separately, for each $`1\le q\le5`$ it verified
an eleven-slide lift of an exchange with no common completion,
including branches carrying labels from outside the interval.

```sh
uv run scripts/graceful-sliding/check_local_minima.py
```

[local-check]: ../../scripts/graceful-sliding/check_local_minima.py

## Computational checks

The [local minima checker][minima] checks the change in repetitions
for each step from a forest missing 1 through 12 vertices. At 12
vertices there are 431,588 forests, and 264,469 strict decreases
after subtracting the number of pairs $`0i,1i`$. It also lifts
20 locks on 8,193 vertices, each with ends 1 and 7,372 and missing
lengths 1 and 9. A chain of edges with varying lower endpoints
gives the displacements. It finds the two starting sets of
increments by direct search and checks each of the 147–153 slides
per lift on the whole tree. This tests the
[paths and attachments](#attaching-to-the-targets) separately
from the asymptotic construction of the sets.

With `--jumps` the checker also merges paths at labels 51 and
69. It uses both starting increments after each merger, then
visits intermediate labels at increasing scales. On 65,537
vertices, each of 12 lifts takes 205–221 slides including the
reversal of the preparations. The forward paths make 10–12
jumps using increments larger than the initial sets provide.

```sh
uv run scripts/graceful-sliding/check_minima.py --max-vertices 12 --examples 20
uv run scripts/graceful-sliding/check_minima.py --jumps --examples 12
```

[minima]: ../../scripts/graceful-sliding/check_minima.py
[ref]: references.md
