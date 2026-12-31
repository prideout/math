# Shifting longer intervals

- [Overview](#overview)
- [Shifting a longer interval](#shifting-a-longer-interval)
- [A fourth power for inward shifts](#a-fourth-power-for-inward-shifts)
- [Periods on larger intervals](#periods-on-larger-intervals)
- [Placing a short edge outside the
  interval](#placing-a-short-edge-outside-the-interval)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

A [longer interval](#shifting-a-longer-interval) with $`m-O(\sqrt{m\log m})`$
extra labels can reach the middle for $`N\le(4-\eta)m^3`$, for any fixed
$`\eta>0`$. Combining a [count of translates](#counting-the-extra-paths) with
[widening](omissions.md#widening-the-middle-interval) gives an [inward
shift](#a-fourth-power-for-inward-shifts) within $`\delta m^4`$ positions of
an end using just a small fixed fraction of $m$ extra labels. Thus we can
reach the middle for $`N\le 2\delta m^4`$. In a blocked inward shift at
distance $`a\le c m^5`$, two [long end segments](#periods-on-larger-intervals)
of the blocking tree's indicator word must have a common period of order at
most $`\sqrt a/m`$. A [translation
argument](#a-restriction-inside-the-blocking-tree) also excludes close
ancestor and descendant pairs throughout a smallest blocking tree.

If a shift toward the middle fails, we can [prescribe all the
roots](#prescribing-all-the-other-roots) except the blocked endpoint. One
prescription forces at least one [edge near the
extremes](#paths-through-the-first-labels) per extra label, even if repeated
paths share edges. In a failed shift, [one more short
edge](#placing-a-short-edge-outside-the-interval) of any available length
suffices, even with both ends outside the interval. In that construction the
short edge holds a branch that would otherwise miss the interval.

**Builds on** the [two classes theorem](blocked-shifts.md#at-most-two-classes)
and its searches, the [value
lemma](omissions.md#how-many-short-edges-can-be-prescribed) and the [widening
theorem](omissions.md#widening-the-middle-interval).

## Shifting a longer interval

There is a way to increase the range of the [shift toward the
middle](blocked-shifts.md#how-close-to-an-end-can-a-shift-fail) if we allow a
slightly longer interval. This also gives a different problem of growing an
interval. The number of extra labels can stay the same as the interval grows.

Write $`P`$ for a prefix consisting of one edge of each length
$`m+1,\ldots,N`$, forming a forest. An interval *covers* $`P`$
if it meets each tree of $`P`$. Assume $`N\ge2m`$. For
sufficiently large $`m`$ consider intervals of length $`m+k`$,
that is, with $`m+k+1`$ labels, where

```math
 0\le k\le m-C\sqrt{m\log m}.
```

Here $`C`$ is a large absolute constant. There are $`k`$ extra
labels beyond one per tree. Use the value given by the
[arms](edge-intervals.md#moving-the-end-of-a-path), as detailed below. For
$`k=0`$ in a least failure this agrees with availability.

**Longer interval theorem.** *Fix $`\epsilon>0`$ and take $`m`$
sufficiently large. Suppose $`k\ge1`$, $`[a,a+m+k]`$ covers
$`P`$ and put $`b=N-a-m-k-1`$. If*

```math
 a\le b+1,\qquad a\le (1-\epsilon)km(m+k),
```

*then there is a prefix covered by $`[a+1,a+m+k+1]`$ with
the same value.*

In particular, for any fixed $`\eta>0`$ we can shift to the
middle for

```math
 N\le(4-\eta)m^3
```

by choosing the largest allowed $`k`$ and taking $`\epsilon`$
sufficiently small. Indeed $`k=(1-o(1))m`$. We can extend
an initial covering interval by either end, then shift toward
the middle, reflecting if necessary. Minimality of $`N`$ is
unnecessary for the shifts themselves.

Each path between two of the extra labels in a tree gives
lengths we can use in the search. On failure we obtain at
least $`k+1`$ distinct full translates of a word. All but
possibly one require almost $`m`$ distinct edges each to
connect back to the interval. These edges also come from
periods, and counting how many such periods can meet the
translates gives the bound.

### The value on a longer interval

Let $`W`$ be a covering interval of the indicated size, allowing
one more extra label. Permit also a bounded number $`b'`$ of
prescribed edges of lengths in $`[1,m]`$, with their union with
$`P`$ still a forest. We need the following two facts.

1. We can assign a global component to this forest independently
   of the covering interval. Adding or deleting a short prescription
   preserves this value when both forests are covered by $`W`$.
2. Replacing a single prescription, short or long, by one of
   the same length preserves the value if both forests are
   covered by $`W`$.

Both statements follow from the
[value lemma](omissions.md#how-many-short-edges-can-be-prescribed).
Take $`C`$ large enough to accommodate the extra label and
the bounded number of prescriptions. When $`k=0`$ in a
least failure we may use the short star on the interval,
so the recognition argument gives agreement with availability.

### More than one repeated pair

Use $`W=[a,a+l]`$ with $`l=m+k+1`$ for the rest of the proof.
Assume we cannot discard $`a`$. Call a length exposed when
its edge lies on a path between two labels of $`W`$. Deleting
an exposed edge leaves every tree meeting $`W`$. Replacing
it by any pair of the same length between different trees
therefore preserves the value by the exchange lemma.

We use the [search within
trees](blocked-shifts.md#changing-only-edges-within-rooted-trees) with the
following conventions. Remove one exposed edge to form $`R`$. The vertices of
$`W`$ now represent $`m+2`$ trees with $`k`$ identifications. Call a label
usable if it has contacts at distances in $`[2,m]`$ with at least 100
different trees of $`R`$. This includes every label of $`W`$. Indeed any label
there has at least $`m-O(1)`$ short neighbors within $`W`$, with at most $`k`$
identifications among them.

Start with the removed length. At a reached length use all
pairs between usable labels in the same tree of $`R`$ and
reach the lengths on their paths. As before a reached length
can give **any** join of different trees of $`R`$ other than
the old join. The new length is exposed and removing it
recovers the old partition. These assertions include
preservation of the value.

Here are details of the lift. Use a shortest path of discoveries
and the reverse order of changes as in the previous search.
Every subset of the internal replacements gives the same
partition as $`R`$, since each is within a tree and its path
avoids the edges removed for later discoveries. Before restoring
the old and new joins, a state or a common part of a step lacks
at most one or two internal pairs respectively, by the
[description of those cuts](omissions.md#moving-the-missing-length).
Every detached piece has an endpoint of such a pair. Indeed
orient each tree before these cuts toward one representative
in $`W`$ and take the child endpoints. Such an endpoint has
the same 100 trees available before the cuts.

Prescribe short contacts from the detached pieces of the common
part to distinct untouched trees, avoiding the trees on both
joins. Use distinct lengths. These contacts work on both
sides of the step since the two different joins form a forest
on the trees of $`R`$ and the contacts use fresh trees.
Use the exchange lemma and switch contacts between steps by
the same addition and deletion argument as for insertions
of a missing length. There are at most two trees cut and
four on the joins. Each forbidden distance costs at most two
candidates, so 100 suffices. This proves the assertions.

Keep using these operations at fixed $`W`$, always starting
a search with an exposed edge. Write $`S`$ for all lengths
reached over all the resulting prefixes and searches.
The tree at $`a`$ retains the same set of labels throughout.
Indeed the old join misses it, all internal changes preserve
the partition and a new join meeting it would allow us to
discard $`a`$. Thus every length of $`S`$ is a period of the
indicator word of this set. In particular all exceed $`l`$.

### Counting the extra paths

Draw the graph $`D`$ of the **initial** edges of lengths in
$`S`$ with $`W`$ identified. As in the
[simultaneous count](blocked-shifts.md#counting-copies-simultaneously), every
later position at these lengths is spanned by $`D`$. The
paths for internal replacements use only reached lengths.
For an inserted join, the paths from both ends to $`W`$
together with the join are exposed in the resulting prefix.
Thus we can induct on the operations.

Let $`q=|S\cap[1,\max(a,b)]|`$. We have

```math
 q\ge k+1 .
```

Indeed in the initial prefix each tree meeting $`W`$ in
$`j\ge2`$ labels provides at least $`j`$ exposed edges at
these labels. Take one from each toward another such label.
They are distinct since their lengths exceed $`l`$. The sum
of $`j-1`$ is $`k+1`$, so this gives at least $`k+2`$ lengths.
Each is at most $`\max(a,b)+l`$. Of those above $`\max(a,b)`$
at most one can occur when $`a\le b`$. Indeed two would give
two occurrences of the first symbol of $`W`$ by partial
translation to the right, less than $`l+1`$ apart. For
$`a=b+1`$ the same argument applies except for length
$`a+l`$. If this and a second such length were used, their
offsets would be $`b,t`$ with $`a\le t<b+l`$. The symbol
at $`a`$ equals the one at right index $`t-a`$, which can
be taken into $`[b,t]`$ by repeatedly adding $`t-b`$ as in
the [sweep argument](growing-intervals.md#sweeping-to-a-specified-position).
This would repeat the symbol in $`W`$.

For each of these $`q`$ lengths $`f`$ take $`W-f`$ if $`f\le a`$
and $`W+f`$ otherwise. These are disjoint full copies of the
indicator word on $`W`$. In each, at least $`m-O(1)`$ labels
lie in the component of $`W`$ in $`D`$. To see this use the
particular search that reached $`f`$. Take just **one** label
in $`W`$ for each of the $`m+2`$ trees of $`R`$. Match these
labels with their translates.

- If a matched pair lies in different trees of $`R`$, the
  insertion of their join gives the connection in $`D`$
  unless it is the old join. This costs at most two pairs.
- For pairs in the same tree both usable endpoints suffice,
  by the search rule. Divide the copy into three intervals
  as equal as possible. Each has length at most $`m`$.
  In one with 110 or more different trees every label is
  usable. A part with fewer trees has at most 109 matched
  pairs in the same tree, since the selected representatives
  all have different trees.

Omit the rightmost full copy if it is among our translates. Each retained one
has a later occurrence of the first mark. Use the [count of
periods](blocked-shifts.md#how-close-to-an-end-can-a-shift-fail) with $`l`$ in
place of $`c`$. Among lengths of $`S`$ at most

```math
 q+1+\left\lceil\frac{\min(a,b)}{l+1}\right\rceil
```

can meet a retained copy. Indeed a full translate of the
leftmost copy by a period greater than $`\max(a,b)`$ has
only $`\min(a,b)`$ candidate starts, spaced by at least
$`l+1`$. At most one length can translate the leftmost copy
partially to the right. A longer length meeting a retained
copy would take the last copy in full to a position before
the first one.

Take a spanning tree in the component of $`W`$ in $`D`$ and
charge each counted label its first edge toward $`W`$. Thus

```math
 (q-1)(m-O(1))\le q+1+\left\lceil\frac{a}{l+1}\right\rceil .
```

Since $`q-1\ge k\ge1`$, this requires
$`a\ge (1-o(1))km(m+k)`$, proving the theorem.

### When the shift gives growth

We can stop at any stage when length $`m+1`$ is exposed.
Deleting it still leaves every tree meeting the enlarged
interval of length $`m+k+1`$. Now take $`m+1`$ as the new
short parameter with the **same** number $`k`$ of extra
labels. Here we assume $`N\ge2(m+1)`$. Regarding the old edge
of length $`m+1`$ as one short prescription at the new stage
gives the old value. Indeed the prescribed forest and its
representatives have not changed, and arms for the old problem
still work for the new one. Compare them with fresh arms as
above. We may now drop the short prescription.

In particular if the entire position of length $`m+1`$ comes
within the interval during the shifts, we can grow. Until
then we may keep this position fixed. In the searches, if an
internal replacement would change this position, length $`m+1`$
is reached. Use it as the final length of a new search path.
If the pair $`\{a,a+m+1\}`$ joins different trees, insert
that join. If it represents the old join or is within a single
tree, we can already discard $`a`$ without making that search.

The remaining difficulty is a position on the far side of the
middle. The argument giving many full translates can fail when
the interval moves toward the closer end. Several exposed
lengths can then meet the interval only at that end.

### Prescribing all the other roots

A blocked shift gives considerable freedom **within** the interval.
Take $`W=[a,a+l]`$, $`b=N-a-l`$, with $`a\le b+1`$ and

```math
 m+1\le l\le 2m-C\sqrt{m\log m}
```

as above. Let $F$ be a prefix of lengths above $m$ covered by $W$.
Suppose no prefix of this value is covered by $`W\setminus\{a\}`$.
Write $U$ for the tree at $a$ and $D$ for the periods of its
indicator on $`[0,N]`$. In particular $U$ meets $W$ only at $a$.

**Root prescription.** *For any $m$ labels chosen from
$`[a+1,a+l]`$, there is a prefix of the same value with one
tree at each chosen label and one at $a$. We can keep $U$ and
all edges of lengths outside $D$ unchanged.*

Here the choices are simultaneous. We prove the assertion by
discarding the unwanted labels one by one. Let $J$ be the labels
still retained, initially all of $W$. We have a prefix covered
by $J$, with the required fixed edges. Suppose $`|J|\ge m+2`$
and let $`y\in J\setminus\{a\}`$ be the next label to discard.
We need only consider the case that its tree meets $J$ just at $y$.

Use three marks $A,Y,X$ for the tree $U$, the tree at $y$ and
all other trees, respectively. Use the **whole** word on $W$
for copies, including the labels already discarded. But identify
only $J$ when searching for paths. We give the details needed
to adapt the [two classes argument](blocked-shifts.md#at-most-two-classes).

#### The indices in a longer word

Use indices $`0,\ldots,l`$. At least $m$ have mark $X$, so
at least $`2m-l`$ in $`[1,m]`$ have this mark. We can again
choose ten disjoint pairs $i,j$ of indices of $X$ with the
[required contacts](blocked-shifts.md#choosing-two-indices). We need distances
in $`[2,m]`$ to 0 and a common index $t$ of $Y$, distinct
at each selected index and distinct for the two contacts to
$t$. We also need a common distance $r$ in that range to
some index of $A$ or $Y$.

- If at least 100 positions in $`[1,m]`$ have mark $Y$,
  the same counting argument within this interval gives a
  repeated distance from $X$ to $Y$. Indeed the two counts
  sum to $m$, each is at least 100 for large $m$, and we
  lose at most 19 candidates of $X$ and two contacts to $Y$
  per candidate. Each distance occurs at most twice per
  candidate. Choose $t$ among these $Y$ positions as before.
- If there are fewer but at least one, choose such a $t$.
  Use $`j=i+t`$ for $`t\le m/2`$ and $`j=t-i`$ otherwise,
  taking $`r=i`$. Only a bounded number of exclusions apply.
- If there are none, take any $t$ of mark $Y$. Again use
  $`j=t-i`$ and $`r=i`$. There are at least $`2m-l+1`$
  choices before the bounded exclusions.

In the last case the auxiliary index $z$ of $X$ can also be
chosen from $`[t-m,m]`$, excluding the bounded list of indices
and distances as in that proof. In the first two cases we
have at least $`2m-l`$ candidates in $`[1,m]`$.

#### Searching with a subset of roots

Call edges on paths between retained labels exposed. All their
lengths lie in $D$, since otherwise we can move one to join $U$
to another tree and discard $a$. In particular these lengths
exceed $l$. There is a path between two retained labels in the
same tree since $`|J|\ge m+2`$. Its two end lengths are distinct.
At least one is at most $`\max(a,b)`$ by the
[end length count](#counting-the-extra-paths). This needs only
two end edges and the isolated occurrence of $A$ in $W$.

Start the [alternating
searches](blocked-shifts.md#searching-with-alternating-indices) at **all**
exposed lengths. Use the paths after identifying $J$. All cycles there use
only exposed edges. Thus for each search pair the unexposed edges of its path
are independent of the choice of path. We claim that a search reaches a
nonperiod of the three marks.

Indeed, otherwise use the [rank count](blocked-shifts.md#combining-the-searches)
on the full copies of the three marks on $W$. Each drawing is
spanned by the reached lengths after identifying $J$, so also
after identifying $W$. The common starting length at most
$`\max(a,b)`$ gives a full translate. If the last copy is
omitted and differs from $W$, both end lengths of the path
above contribute in all ten searches, exactly as in that count.
The same rank contradiction follows.

Take a shortest chain to a nonperiod, starting at length $d$.
For its last position choose any pair $k$ of different marks.
Deleting the exposed edge of length $d$ leaves all trees rooted
in $J$. Some may have several roots. In each take the minimal
subtree spanning its retained labels and contract it to one root.
All these subtrees have a single mark apiece. They survive the
internal replacements, since the chain after $d$ avoids every
initially exposed length. Thus the
[reverse changes](blocked-shifts.md#searching-with-alternating-indices) apply
with these contracted roots. The old join connects two roots
of mark $X$. All internal replacements are among trees of mark
$X$, and the last join connects different marks.

In particular each detached tree still has a selected index in a full copy,
and two detached trees in the common part of a change can use different
indices. The [short contacts](blocked-shifts.md#carrying-the-detached-tree),
including the case [when $`A,Y`$
merge](blocked-shifts.md#when-the-other-two-marks-merge), work without change.
They use at most two prescribed edges. Their endpoints need not belong to $J$.
Every resulting forest with its contacts is covered by $J$, so the [value
lemma](omissions.md#how-many-short-edges-can-be-prescribed) applies with the
common interval $W$.

If $k$ meets $U$ we can discard $a$, contrary to hypothesis.
Otherwise it joins $Y$ to a tree of mark $X$ with a retained
label. We can discard $y$. The last length is exposed before
discarding $y$, so belongs to $D$ as well. This proves the
induction with the specified fixed edges.

### Paths through the first labels

Put $`q=l-m`$. Prescribe the last $m$ labels of $W$ together
with $a$, and take the resulting prefix. For $`1\le i\le q`$
let $`P_i`$ run from $`a+i`$ to the prescribed label of its
tree. This label is strictly after $`a+q`$. Let $p$ be the
least positive period of the indicator $u$ of $U$. We have
$`l<p\le\max(a,b)`$ by the end length count.

**Boundary restriction.** *For each $`1\le j\le q`$, the union
of $`P_1,\ldots,P_j`$ contains at least $j$ distinct edges
of lengths greater than $`N+1-p`$ with lower endpoints in
$`[0,j-1]`$. In particular $`P_1`$ passes through 0.*

This counts edges even when several paths share long segments.
Extend $u$ to the left by period $p$. At each label $x$ put

```math
 v(x)=(u(x-1),\ldots,u(x-j)).
```

On the paths all lengths $h$ belong to $D$. On an edge
$`\{x,x+h\}`$ with $`x\ge j`$ the vectors agree by periodicity.
They also agree if $`h+p\le N+1`$. Indeed at a negative
argument $t$ in the comparison, $`t+p\ge0`$ and
$`t+p+h\le N`$, so

```math
 u(t)=u(t+p)=u(t+p+h)=u(t+h).
```

But at the prescribed ends of the paths all vectors are zero.
At the other ends the first $j$ vectors form a triangular
matrix with diagonal entries one, since $`u(a)=1`$ and
$`u(a+1)=\cdots=u(a+l)=0`$. Summing differences along the
paths proves the bound by rank.

We have $`a>0`$ since $`P_1`$ cannot meet $U$. In fact
$`a\ge q`$, since for $`q\ge2`$ the
[longer interval theorem](#shifting-a-longer-interval) with
$`k=q-1`$ would otherwise give a shift. Its starting interval
$`[a,a+l-1]`$ covers a prefix by the root prescription.

None of the counted edges meets $W$. Indeed $`p\le b`$ unless
$`a=b+1=p`$, and in either case $`N+2-p>a+l`$. The
two edges incident to 0 on $`P_1`$ have lengths $`f,g`$ with
$`u(f-1)\ne u(g-1)`$. Thus $`f+g>N+1`$ by comparing both
values with $`u(f+g-1)`$ if it exists.

The [boundary checker](../../scripts/graceful-sliding/check_boundary.py)
uses **all** pairs at period distances, without choosing prefix
edges. Deleting the indicated pairs should separate each of
the first $j$ slots from every other slot in $`[a+1,a+l]`$.
This follows from the same vectors. Through 23 labels the
checker found 5,261 instances with a path for the first slot,
118 with paths for both of the first two and two with paths
for all three. The separations and the test at 0 held throughout.

```sh
uv run scripts/graceful-sliding/check_boundary.py --max-n 22
```

## A fourth power for inward shifts

We combine [widening](omissions.md#widening-the-middle-interval) with the
[count of translates](#counting-the-extra-paths). This improves
the cubic range for reaching the middle, using fewer extra
labels. As before a prefix has the lengths $`m+1,\ldots,N`$,
and we use its [value](omissions.md#how-many-short-edges-can-be-prescribed)
when covered by a suitable interval.

**Inward shift theorem.** *There are constants
$`0<\theta<1`$ and $`\delta>0`$. Take $m$ sufficiently large,
$`N\ge2m`$, $`q=\lfloor\theta m\rfloor`$ and $`l=m+q`$.
Let $`W=[a,a+l]`$ cover a prefix and put $`b=N-a-l`$.
If*

```math
 a\le b+1,\qquad a\le\delta m^4 ,
```

*there is a prefix of the same value covered by
$`[a+1,a+l]`$.*

Thus starting with an interval of length $`m+q-1`$ we can
adjoin a label, shift once and repeat. In particular for
$`N\le 2\delta m^4`$ we can reach the middle from either
side. This concerns **covering** a prefix. We need a further
argument to increase $m$ if the next edge lies beyond
the middle.

Here is the idea. A missing length can be used to join two
trees. By cutting some more edges, making one join and
restoring all but one of the cuts we can **change which
length is missing**. Widening lets us try this on order
$`m^2`$ different edges. In a blocked shift almost all of
their lengths have to be periods. Each forces a copy of a
word of length about $m$, and almost every label in such a
copy needs an incident edge whose length is itself a period.
We have to charge all these labels to the **same** prefix.

### Widening on the longer side first

Write $`P=[a,a+m]`$, $`g=N-2a-m`$ and suppose $`g\ge1`$.
Take $`w=\lfloor m/10000\rfloor`$. We use the following
version of the widening theorem. For small enough absolute
$`\epsilon,\kappa>0`$, take a positive multiple $L$ of $w$
with $`L\le\kappa m^2`$. Allow all the following roots.

- If $`g>L`$, take $`Q=[a,a+m+L]`$.
- If $`g\le L`$ and $`a\ge L+1002w`$, take
  $`Q=[a-L,N-a+L]`$.

For forests with distinct lengths allow up to $`\epsilon m`$
short edges and up to $`\epsilon m`$ missing long lengths
through $`N-a-w`$. Every tree must meet $Q$, and at most
$`\epsilon m`$ trees can miss $P$. We have the same value
and invariance as in the widening theorem.

To see this, take the [omission theorem](omissions.md#leaving-out-long-lengths)
with $`B=\lfloor\beta m\rfloor`$ in place of its allowance,
where $`C=10^5(B+1)\le w`$ by the choice of $`\beta`$.
Begin with roots $`[a,a+m+1]`$, cost at most $B$ as
[defined earlier](omissions.md#the-cost-of-a-change), and old lengths
through $`h=N-a-C`$. They are eligible since $`g\ge1`$.

First extend the roots to $`[a,a+m+\min(g,L)]`$ in steps
of at most $w$ to the right. Use the proof for
[attaching to the old interval](omissions.md#attaching-to-the-old-interval),
losing at most 200 in the bound per step. In that proof we
can always take destinations in $`[a+C,N-a-C]`$, untouched
by lengths greater than $h$. Indeed among the last
$`\lfloor m/2\rfloor`$ old roots we lose at most $C$ choices.
All remaining distances from the new labels are short. These
are the only destinations needed for comparisons, including
the common old deletions.

In the second case we have reached $`[a,N-a]`$. Run one
step of the widening proof to raise $h$ to $`N-a`$, keeping
this root interval at the end. In detail, use its larger
temporary interval with $`u=a,v=N-a`$ and the same
[two intervals](omissions.md#two-intervals-for-new-lengths). For attaching
on either side again omit the outermost $C$ destinations.
There are at most $`1002w+C`$ offsets below $`a+C`$
touching the two intervals, so at least $`990w`$ sites
remain. All $C$ new lengths translate both intervals in the
required directions and their differences are at most $w$.
Thus the preparation, rank and comparison arguments apply
with the same absolute loss. Continue for $`L/w`$ ordinary
steps, starting with the wider interval $`[a,N-a]`$. The
cost still counts trees missing **$P$**, and all estimates
use only the two ends of the widening interval.

Choose $`\kappa`$ sufficiently small compared with $`\beta`$.
All steps together use at most $`B/2`$ of the bound, giving
the assertion with $`\epsilon=\beta/10`$.

We take $`\theta`$ sufficiently small compared with $`\epsilon`$,
and decrease $`\kappa`$ further so $`\kappa<\theta/100`$.
Use the largest possible multiple $L$ of $w$ below
$`\kappa m^2`$. For a prefix covered by $W$ and with
$`W\subseteq Q`$ the two values agree. Send every tree
missing $P$ to a tree meeting $P$ by a distinct short length,
using its label in $W$. Each source has at least $`m-q`$
choices in $P$ and there are at most $q$ sources. Both
values are preserved, and agree when all trees meet $P$ by
the original omission theorem. Here we take $`\theta`$ small
enough also for the value lemma with $q$ short edges.

### Keeping track of the new edges

Assume the shift fails and let $F$ be the starting prefix.
An edge is exposed if it lies on a path between labels of $W$.
The tree $U$ at $a$ meets $W$ only there. Write $D$ for the
periods of its indicator word, $`M=\max(a,b)`$. Each exposed
length belongs to $D$, since otherwise we could move its
edge to join $U$ to a different tree. In particular all these
lengths exceed $l$.

The [end length count](#counting-the-extra-paths) gives $q$
or more exposed lengths through $M$. At least $`q-1`$ are
at most $b$. These give disjoint translates of $W$ to the
right, so their least member $d$ satisfies

```math
 d\le b-(q-2)(l+1)\le b-10L .
```

In particular $`g=b-a+q\ge q-1`$. When $`g\le L`$, we have
$`a\ge b-L\ge9L`$. Thus the required $Q$ is available, and
$`M\le N-a-w`$.

Call a forest a witness for $`m<f\le M`$ if it uses all long
lengths except $f$, uses no short edge, is covered by $W$,
has the original value and has the same label set $U$ at
$a$. Necessarily $`f\in D`$. Otherwise we can insert it
between $U$ and another tree. Here and below invariance for
forests with omissions uses $Q$.

For a set $S$ of such lengths let $`B(S)`$ consist of $W$
and the endpoints in **$F$** of the edges with lengths in

```math
 S\cup\{h\in D:h>M\}.
```

Choose the largest $`S\subseteq[m+1,M]`$ such that each
$`f\in S`$ has a witness in which at most **two labels**
outside $`B(S)`$ are endpoints of edges not present in $F$.
This set exists by unions. It includes the exposed lengths
through $M$ by simply dropping one edge. We will enlarge a
proposed set by presenting several witnesses at once. The
two exceptions allow the two endpoints of one final join.

### A search with an optional last join

We record the precise repair we use. Start with a forest
having a missing length $`f\le M`$ and possibly up to 100
further omissions through $M$. There are no short edges
and each tree meets $Q$. We use this only with at most
$`q+102`$ trees missing $P$.

Search from $f$. At any visited length allow specified pairs
of that length **within** individual trees. Each of their
endpoints must have short contacts to at least 90 different
other trees. Visit the lengths on each such pair's path.
Take a shortest chain $`g_0=f,g_1,\ldots,g_s`$, and write
$`u_i`$ for the pair giving each step. Replace

```math
 e_{g_{i+1}}\longmapsto u_i\qquad(0\le i<s)
```

inside the trees. We can finish in either of two ways,
preserving the value.

1. Put $`g_s`$ at any pair joining two different original trees.
2. Leave $`g_s`$ missing, provided $`g_s\le M`$.

Indeed every subset of the internal replacements keeps the
same tree partition, by shortestness and decreasing order.
To realize the changes by length, first move $`g_s`$ to its
join or delete it. Then in descending order move each
$`g_i`$ to $`u_i`$, inserting $f$ last. A chain with no
steps just makes the final choice directly.

Use the [comparison of insertions](omissions.md#moving-the-missing-length)
with no first repair in place. Before restoring the final
join, a state or the common part of a change lacks at most
one or two internal pairs respectively from a forest of the
original partition. In particular deleting $`g_s`$ instead
of moving it leaves just the cut at $`u_{s-1}`$ in that
description. Send each detached part to a fresh tree by a
short contact from a child endpoint of a missing pair,
avoiding the cut trees and both trees of the join. As there,
use common contacts across a change and switch them using a
fresh one between changes. This needs at most four short edges.
Every intermediate forest meets the bounds for $Q$, since
splitting at most twice and adding the join and contacts
costs at most a constant more. Thus even if internal lengths
are too long to omit, both asserted operations work.

### Changing the missing length by cutting branches

Remove $`e_d`$ from $F$ and call the result $R$. Root each
tree at one of its labels in $W$. We claim

```math
 |S|\ge L-O(m).
```

For $`g>L`$ use the labels from $`a+l+1`$ through
$`\min(b,a+m+L)`$. There are at least $`L-O(m)`$ of them
and every incident length is at most $M$. For $`g\le L`$
use the $L$ labels on each side immediately outside $W$.
Their $`2L`$ parent edges have lengths at most
$`N-a+L\le M+l+L`$, so at least $`L-l`$ have length at
most $M$. All labels used lie in $Q$ and translate by $d$
to the right within $`[0,N]`$.

Split these strips into $`O(L/m+1)`$ intervals of at most
$m$ labels. Suppose one contains 100 of the specified labels
whose parent lengths are at most $M$ but outside $S$. Cut
these 100 edges in $R$. None was exposed in $F$. Thus the
100 children represent different extra trees missing $W$,
each rooted in $Q$, even for cuts inside earlier branches.
Give these trees distinct names and all others one common
name. Keep the indicator of the **old** set $U$ separately.

Use the search just proved from $d$. Stop expansion at any
nonperiod of the names. At a period use corresponding named
positions, one per distinct extra name, in copies of the word
on the interval, with starts differing by that period. Shorten
the interval first to a shortest one containing all 100 names
of extra trees. Its first and last names each occur just once.
The [partial match count](omissions.md#counting-partial-matches) now
proves the search reaches a nonperiod of the names. Otherwise
the number $r$ of reached lengths giving a full translate of
the first copy satisfies

```math
 100r\le r+2,\qquad r\ge1 .
```

Indeed $d$ gives a full translate, and either kind of partial
match has at most one possible length. Each internal endpoint
has short contacts to the other 99 extra trees in its copy.

Every reached length is in $D$. Otherwise finish its chain
by a join from $U$ to its complement. These are different trees
even after the cuts. Restore all 100 cuts. Internal replacements
preserved the label sets of all pieces, and the join goes
between two different trees of $R$. Thus we have a prefix
allowing us to discard $a$, impossible.

Now include in $S$ **all** reached lengths through $M$.
For each one use the chain leaving it missing, then restore
all 100 cuts. This is a witness. In all these witnesses the
new internal pairs have both endpoints incident in $F$ to
edges of reached lengths. Indeed the whole original path of
each pair was searched. So all endpoints are covered by
$`B(S)`$ for the enlarged set. By maximality these lengths
were already included.

Finally take a reached nonperiod of the names and finish
with a join between different names. It meets at least one
extra tree. It preserves the indicator of $U$ at its two
ends since its length is in $D$. Restore all but **one**
of the 100 cuts. To choose the exception identify $W$ to a
point on the level of the pieces, so the cut edges form a
tree there. Omit any cut edge on the path of the new join.
This path is nonempty. Thus every tree again meets $W$.
The label set $U$ at $a$ is unchanged. A join inside $U$
just reconnects its pieces in a different tree, and a join
outside $U$ uses no cut in $U$ on its path.

This gives a witness for the omitted parent length. The new
internal pairs have already been accounted for, and only the
final join can require the two exceptional labels. Thus this
length too belongs to $S$, a contradiction. Fewer than 100
exceptions per interval prove the claim.

### Charging copies to the starting prefix

For each $`f\in S`$ take $`W-f`$ if $`f\le a`$, and
$`W+f`$ otherwise. These are disjoint copies of the indicator
word on $W$, consisting of a single 1 followed by $l$ zeros.
We show that at least $`m-O(1)`$ labels in **each** copy
belong to $`B(S)`$.

Use the witness for $f$ and choose one representative in $W$
per tree, taking $a$ for $U$. Match the representatives
other than $a$ with the corresponding labels of the copy.
Write $y,x$ for such a pair, $`y\in W`$. Neither belongs
to $U$.

- If their trees differ, insert $`yx`$. Take the first edge
  at $x$ toward its old representative. This edge is now
  exposed and its length $h$ belongs to $D$. For $`h\le M`$
  remove it, giving a witness for $h$.
- If their trees agree and both labels have short contacts
  to 90 other trees, take the first edge at $x$ on the path
  to $y$. Use the [one-step search](#a-search-with-an-optional-last-join)
  on the pair $`yx`$. The reached length $h$ belongs to $D$,
  since otherwise the final join could meet $U$ just once.
  For $`h\le M`$ leave it missing, again giving a witness.

All representatives have the required contacts in $W$, since
there are $`m+2`$ represented trees and only $`q-1`$ repeated
labels. Split the copy into two intervals of diameter at most
$m$. If one has fewer than 91 trees it costs at most 90
same-tree matches, since the chosen representatives are in
different trees. All other matches are treated above.

In either case with $`h\le M`$ we can include $h$ in $S$.
Indeed the only new edge relative to the witness for $f$ is
$`yx`$. If the old edge of length $h$ was in $F$, its endpoint
$x$ is covered by $`B(S\cup\{h\})`$. Otherwise $x$ was already
an endpoint of a changed edge, so the same two exceptions
suffice. This proves membership by maximality. For $`h>M`$
we already count every period. Therefore in the witness for
$f$, all matched $x$ treated above are in $`B(S)`$ except
possibly the same two labels, proving the assertion.

Omit the rightmost full copy if among our translates.
By the [period count](#counting-the-extra-paths), at most
$`1+\lceil a/(l+1)\rceil`$ periods greater than $M$ can meet
any retained translate. Thus, counting both endpoints of each
edge of $F$,

```math
 (|S|-1)(m-O(1))\le
 2\left(|S|+1+\left\lceil\frac{a}{l+1}\right\rceil\right).
```

Since $`|S|\ge L-O(m)`$ and $`L\sim\kappa m^2`$, this forces
$`a\ge(\kappa/2-o(1))m^4`$. Taking $`\delta=\kappa/4`$
proves the inward shift theorem.

The [cut checker](../../scripts/graceful-sliding/check_cut_repairs.py)
tests the restoration after the final join on 86,966 forests
of up to eight contracted pieces. It allows nested cuts and
tests every join touching an extra piece. There are 782,634
joins allowing the blocked root to be discarded and 3,108,747
choices of a join and a new omission, including 1,426,495
within $U$. The test concerns the partitions after cutting
and restoring edges. It assumes the internal replacements
preserve the pieces.

```sh
uv run scripts/graceful-sliding/check_cut_repairs.py --max-pieces 8
```

## Periods on larger intervals

A blocked inward shift imposes more structure when the distance
$a$ is as large as a small constant times $`m^5`$. We still take
$`a\le b+1`$ and the same $`m,q,l,W,U,L,Q`$ as in the
[inward shift theorem](#a-fourth-power-for-inward-shifts).
Write $`K=\lfloor L/4\rfloor`$ and $`n=N+1`$.

**Period restriction.** *There are absolute constants $`c,C>0`$.
Suppose $`a\le c m^5`$ and the shift fails. Read the indicator
word of $U$ on each of the two intervals*

```math
 [0,a+l+K],\qquad [b-K,N].
```

*These two words have a common period $p$ with*

```math
 l<p\le C\sqrt a/m .
```

*If $`b-a\le K`$ this is a period of the whole word. In that case
$U$ consists of at least two complete residue classes modulo $p$.*

For example, at the scale $`a=O(m^4)`$ the two words have
period $`O(m)`$. The argument counts two kinds of gaps.
A large gap between translates gives room to count more
labels in each. Large gaps between lengths of edges meeting
them limit the supply of edges.

### Translating roots outside the original interval

Redefine $`B(S)`$ in the [witness argument](#keeping-track-of-the-new-edges)
by including **all of $Q$** instead of just $W$. Use the largest
set $S$ with this new allowance. This can only increase $S$, so
$`|S|\ge L-O(m)`$. All of its lengths are still periods of $U$.

Use the $K$ labels in $`I=[a+l+1,a+l+K]`$. Every edge at a
label in $I$ can be omitted if the resulting trees meet $Q$.
Indeed for $`g>L`$ all its lengths are at most $`N-a-w`$.
For $`g\le L`$ we can use omissions through $`N-a+L`$, by the
last step of [widening](#widening-on-the-longer-side-first).

Fix $`f\in S`$ and use its witness $R$. Take a subinterval
of $I$ with at most $m$ labels whose translate by $f$ to the
right fits. We claim **all but at most 101** labels of the
translate belong to $`B(S)`$.

Take a pair $`x,y=x+f`$ with $x$ in the subinterval and
$`y\notin Q`$. If in different trees, insert the pair. The
first edge $h$ at $y$ toward an old representative in $W$ is
now exposed. We use an edge name also for its length. Thus
$`h\in D`$, and if $`h\le M`$ we can leave $h$ missing by
deleting that edge. Here and below this gives a witness for $h$.
In fact $f$ is a period so the insertion preserves $U$, and the
deletion in this case is outside $U$.

For a pair in one tree, let $e,h$ be the first and last edges
on its path from $x$ to $y$. They are distinct since $f$ is
absent. We want to replace $h$ by $`xy`$, leaving $h$ missing
if $`h\le M`$, or putting $h$ at any join of $U$ to its
complement if $`h\notin D`$. The latter would allow us to
discard $a$. Both operations preserve the value in the
following cases.

- If both sides of the cut at $h$ meet $Q$, delete or move $h$
  first and then insert $`xy`$.
- Otherwise the side containing $y$ misses $Q$. If the middle
  part on cutting $e,h$ meets $Q$, delete $e$, insert $`xy`$,
  delete or move $h$, then restore $e$. The first cut is
  allowed since $e$ meets $I$. When $h$ is removed the middle
  part has a root in $Q$, and the two other parts are together
  by $`xy`$ with root $x$.

In both cases the optional new position of $h$ joins two
different original trees, so cannot make a cycle. The end
result before that join has the tree partition of $R$.
All intermediate steps involve just a bounded number of
additional cuts and joins, within the allowance for $Q$.

For any remaining pair, the entire side of the cut at $e$
containing $y$ misses $Q$. Thus $x$ is the only label of $Q$
on the path. If there are 100 such pairs, orient toward one
representative in $W$ per tree. Cut the 100 parent edges at
their labels $x$. Each pair remains together and all 100 pairs
are in different trees. Indeed the cut edges have their child
in $Q$ and no path from $x$ to its $y$ uses any of them.
The pairs have short contacts to each other at **both** ends.
For each pair separately use the
[one-step search](#a-search-with-an-optional-last-join)
from $f$ to $h$, inside these pieces. Restore all 100 cuts.
This gives the same conclusions about $h$.

Thus except for fewer than 100 pairs we have $`h\in D`$
and for $`h\le M`$ a witness as claimed. The only new edge
relative to $R$ in that witness is $`xy`$, with $`x\in Q`$
and $y$ incident to the removed edge. As in
[charging the copies](#charging-copies-to-the-starting-prefix),
maximality gives $`h\in S`$ in this range. Hence in either
range $y$ belongs to $`B(S)`$ unless it is one of the two
exceptions of $R$. This proves the claim.

### The two spacings

Put $`T=a+l+K+1`$ and let $p$ be the least common period of
the first and last $T$ letters, allowing $T$ itself. We have
$`p>l`$ by the mark in $W$. The difference of two periods
$`f_1<f_2\le n-T=b-K`$ of the whole word is a period of
both blocks. On the first block compare the two positions
through their common translate to the right, and on the last
through their common translate to the left. Thus this
difference is at least $p$.

Let $`r=\max(S\cap[1,b])`$. Use those $`f\in S`$ with
$`f\le r-l-2K`$. This leaves $`|S|-O(m)`$ lengths, by
disjointness of the copies $`W+f`$ for $`f\le b`$.
In each $`I+f`$ take the first $`s=\min(p,K)`$ labels.
These intervals are disjoint by the first spacing. Splitting
them into groups of at most $m$ consecutive labels, we count
at least

```math
 (|S|-O(m))(s-O(1+s/m))-|Q|
```

distinct labels of $`B(S)`$ outside $Q$.

A period $`h>M`$ meeting one of these labels does so by its
upper endpoint. In particular $`h\le a+r`$ and
$`K\le n-h<T`$. Any two such periods differ by more than $l$
since their difference is a period on the suffix starting at
the larger one, containing the full copy $`W+r`$. There are
therefore $`O(1+a/l)`$ of them. Each counted label is supplied
by an edge of $F$ from $S$ or one of these longer periods.
Since $`|Q|=O(L)`$ and $`|S|\ge L-O(m)`$ this gives

```math
 |S|s=O(1+a/l).
```

If $`p>K`$ we obtain $`a=\Omega(m^5)`$, excluded by choosing
$c$ sufficiently small.

Now $`p\le K`$. The periods $`h>M`$ used in the count are
all congruent modulo $p$. In fact the prefix and suffix of
length $`n-h`$ agree. This identifies the first $p$ letters
of the first block with a rotation of the first $p$ letters
of the last block. Two different rotations giving the same
word would make both blocks periodic with a smaller period,
the gcd of $p$ and the difference of the rotations. Hence
the number of such $h$ is only $`O(1+a/p)`$. The same count
now gives $`|S|p=O(1+a/p)`$, proving the bound on $p$.

If $`b-a\le K`$ the blocks overlap by at least $p$ letters,
giving a global period. Each of the at least $`q-1`$ exposed
lengths through $b$ must be divisible by $p$, by the same
rotation argument with $`n-h\ge p`$. In fact here
$`n-b=a+l+1\ge p`$ by the inward shift theorem. If $U$ were
one residue class it would need at least
$`\lfloor N/p\rfloor-1`$ distinct multiples of $p$ for its
own tree. None of the exposed edges belongs to that tree.
This rules out a single class.

The [translate checker](../../scripts/graceful-sliding/check_translates.py)
tests the three cases for pairs in one tree. Up to eight vertices
it finds 451,803 direct cases, 726,466 needing the extra cut and
274,663 in which the pair stays together on cutting all parents
at the extra roots. It checks the partitions, without imposing
lengths or testing the subsequent search. It also tests the
spacings on all binary words through length 18 up to complement.
There are 12,777 choices of a word and block size with two or
more of the shorter matches long enough to test congruence.

```sh
uv run scripts/graceful-sliding/check_translates.py --trees 8 --words 18
```

### Both ends must be empty

Keep the hypotheses and notation of the period restriction and
suppose also $`b\le 2a`$. Put
$`A=\min U`$, $`B=N-\max U`$ and $`t=\min(A,B)`$. Then

```math
 2t\ge l+q-O(1+p/l).
```

Thus **each end** has a gap of at least $`m/2+q-O(\sqrt m)`$
before the first label of the blocking tree. This also holds
when the two periodic blocks do not meet.

To see why both gaps matter, write $f$ for the least positive
period of the whole word. We have $`f\le b-10L`$, as in the
[witness argument](#keeping-track-of-the-new-edges), and
$`T=a+l+K+1`$ satisfies $`T\ge p+l`$ and $`T\le n-f`$.
In particular $`p\le f`$. Call a period $h$ exceptional if
$`s=n-h<p`$. All other periods are congruent to $f$ modulo
$p$, and the colors on the two blocks match after a shift of
$f$. Here are details justifying the phase comparison even
with a gap between blocks.

If $`f\le T-p`$, then $p$ divides $f$ by minimality of $p$.
Indeed the periods $f,p$ on both blocks make each $p$-letter
pattern invariant under rotation by $f$. The whole word now
has period $p$ since the first $f$ letters repeat. The
congruence follows as before.

Otherwise every nonexceptional period $h$ satisfies

```math
 p\le n-h\le 2T-p,
```

since $`n\le 3T-2p`$ by the assumed bound on $b$. Hence the
translate by $h$ of the first block **overlaps the last block
in at least $p$ positions** within the word. This aligns the
two periodic extensions and all such shifts are congruent by
minimality of $p$.

Write *slots* for $`a+1,\ldots,a+l`$. We give the labels
colors in $`\mathbb Z/p\mathbb Z`$ so that the slots have
different colors, and only exceptional lengths can change
color on the [prescribed paths](#prescribing-all-the-other-roots).

- For $`2f\le n-p`$ the period $`2f`$ shows $`p\mid f`$.
  Use $`x\bmod p`$.
- For $`2f>n-p`$ use $`x\bmod p`$ below $f$ and
  $`(x-f)\bmod p`$ from $f$ on. We have $`a+l<f`$ by
  $`f\le b-10L`$. No path can visit $`[f,N-f]`$. An
  incident period length would be at most $`N-f<f+p`$
  and so equal to $f$, and a path would need two distinct
  ones. Hence every step goes between the two ranges of the
  coloring.

Choose any $q$ slots to discard. Prescribe the remaining $m$
and $a$ as roots, and follow the paths from the discarded
slots towards their roots. All path lengths are periods since
they are exposed. On each path take the **first change of
color**. These edges are distinct. If two paths share an
edge they traverse it in the same direction, and before a
first change their colors still differ. In particular the
$q$ exceptional lengths used this way are distinct too.
This injection also works for any smaller set of slots,
by filling out the choice arbitrarily.

First we bound $`A+B`$ from below. Call a copy of the pattern
on $W$ counted if a 1 follows it somewhere. Let $e$ be the
number of exceptional periods with a pair touching a counted
copy. By the [copy count](#counting-periods-on-copies),

```math
 e\le \lceil (p-1)/(l+1)\rceil+1.
```

Indeed all but at most one send the first copy to a full copy
starting among the last $`p-1`$ labels.

Consider the colors of $`[0,A-1]`$ and $`[N-B+1,N]`$.
If the color of $`a+i`$ is missing from both, any first
change from that slot costs one of these $e$ periods. In
fact its starting endpoint $x$ lies among the first or last
$p$ labels. In the periodic extension of its end block a
copy starts at $`x-i`$. If $`x-i<0`$, then $`[0,x]`$
consists of zeros, excluded. There must also be a later 1,
so this really is a counted copy. As $`e=O(1+p/l)=o(q)`$,
at most $e$ slots can have colors missing from both bands.
This gives $`A+B\ge l-e`$.

Now let $d$ count the exceptional periods with $`s>t`$.
Such a match of the first and last $s$ letters must contain
a 1, so $`s>\max(A,B)`$. The possible $s$ are spaced more
than $`\max(A,B)`$ apart. Indeed a difference is a period
of the longer match, which begins with $A$ zeros then a 1
and ends with a 1 then $B$ zeros. Consequently

```math
 d\le\left\lfloor\frac{p-1}{1+\max(A,B)}\right\rfloor
   =O(1+p/l)=o(q).
```

Take $`r=q-d-1`$. We have $`t>r`$ since $q$ different
exceptional lengths are needed. At most $`q-1`$ slots can
have colors missing from the two end bands of width $`t-r`$.
Otherwise choose $q$ of them. First changes can use only the
$d$ lengths above or the $r$ lengths with $`t-r<s\le t`$,
a contradiction. Therefore

```math
 l\le 2(t-r)+q-1,\qquad 2t\ge l+q-1-2d,
```

as claimed.

The [end gap checker](../../scripts/graceful-sliding/check_end_gaps.py)
takes every binary block of least period $`p\le12`$ and size
$`p+l`$ with $`l\ge3`$ and a copy of the pattern. It forms
longer words with these end patterns, testing Hall's condition
on the possible first changes. Of 195,535 cases, 13,773 allow
at least one change per slot, including 2,683 with a short
overlap $`0<n-2f<p`$ and 3,450 with $`2f>n`$. The last
inequality with the exact $d$ holds in all 13,034 tests with
$`q>d`$, with equality in 626. Here $q$ is the largest
size passing all the subset tests, which need not give any
actual prefix.

```sh
uv run scripts/graceful-sliding/check_end_gaps.py --max-p 12
```

### A restriction inside the blocking tree

Under the same hypotheses, take a prefix minimizing $`|U|`$
at this value among those covered by $W$. Root $U$ at $a$.
After any slides within $U$, the following hold.

- Every ancestor and proper descendant differ by more than $t$.
- With the other edges fixed, all possible positions of an
  edge of $U$ are spaced more than $t$ apart.
- Cut one such edge of length $h$, with detached part $Y$.
  If $`u,v\in Y`$ differ by at most $t$ and are distinct,
  **every** neighbor of either at distance $h$ lies in $Y$.

Indeed, no exit is possible. It would preserve the cover and the value, and
shrink $U$. The first two statements follow from [translation
balance](extremal-trees.md#balancing-translations-in-two-layers) for every
distance through $t$. For the last, an attachment outside $Y$ from $u$ would
either be an exit or allow us to make $u$ an ancestor of $v$. The argument
applies to $v$ too.

## Placing a short edge outside the interval

We give a variation of the
[shift toward the middle](#shifting-a-longer-interval).
One more short edge can always pay for a shift. Inside the
interval this is immediate, by joining the blocked endpoint
to another label of the interval. Here we put the new short
edge **entirely outside**. The old lengths alone now join
the blocked endpoint to another label inside the interval.

Take $`N\ge 2m`$ with $`m`$ sufficiently large. Use the
[value lemma](omissions.md#how-many-short-edges-can-be-prescribed)
with its constant $`D`$ and $`t_m=\sqrt{m\log m}`$. Put

```math
 W=[a,a+l],\qquad b=N-a-l,\qquad
 m+1\le l\le 2m-D(t_m+s+1).
```

Let $`F`$ be a forest covered by $`W`$, with the prefix of lengths
above $`m`$ and $`s`$ prescribed lengths in $`[1,m]`$. Suppose no
forest of this value using the same lengths is covered by
$`W\setminus\{a\}`$. In every such forest covered by $`W`$,
the tree $`U`$ of $`a`$ therefore meets $`W`$ just at $`a`$.

**Outside edge theorem.** *Suppose $`a\le b+1`$. Fix a forest
as above maximizing $`|U|`$. For **each** unused length
$`j\in[1,m]`$ we can make these two changes preserving the
value.*

1. *Prescribe one edge $`\{u,u+j\}`$ with $`[u,u+l]`$ disjoint
   from $`W`$, with $`u`$ the only label of $`U`$ in that copy.*
2. *Change the parent edge at $`u+j`$ toward $`W`$ to a new
   position of its length. Its new position joins $`U`$ to a
   tree meeting $`W\setminus\{a\}`$.*

*The result is covered by $`W\setminus\{a\}`$. Removing the
new short edge leaves exactly one tree missing $`W`$, the
original branch at $`u+j`$.*

In particular when $`s=0`$ the change is to a long edge. The
same initial forest works for all $`m-1`$ choices of $`j`$.
The missing step for an unrestricted shift is to reattach
that branch without using the extra length.

### Counting periods on copies

Write the binary word of membership in $`U`$. A copy means
a 1 followed by $`l`$ zeros, as on $`W`$. All copies are
disjoint. Count a copy if there is a later 1 after it.
Let $`r`$ count all copies and $`t`$ the counted ones. Write
$`v,z`$ for the first and last starts.

**Period count.** *At most $`t`$ periods can be lengths of
pairs with an endpoint in a counted copy.*

At most $`r-1`$ periods $`h`$ have $`v+l+h\le N`$, since each
gives a copy at $`v+h`$. Consider the others.

- For $`v+h\le N`$ there is at most one. Two such translates
  would put two ones in the last $`l`$ labels. Subtracting
  the smaller period from the later 1 contradicts the word
  of the first copy. This case requires the last copy to
  be counted.
- For $`v+h>N`$ only an upper endpoint can meet a copy. If
  it meets any copy before the last, shifting the last copy
  left by $`h`$ gives a full copy before $`v`$. So the last
  copy must again be counted and $`z<h\le z+l`$. Write $`B`$
  for the first 1 after that copy and $`A`$ for the first 1
  in the whole word, using their positions. The first 1 on
  $`[h,N]`$ is at $`B`$, so $`h=B-A`$.

These two cases are mutually exclusive. If both apply, write
$`p`$ for the period in the first case. Translating all ones in
$`[A,v]`$ by $`p`$ ends beyond $`z`$. Successive gaps in this
list are at most $`l`$, by the choice of $`v`$. Thus even
$`A+p`$ is at least $`B`$, since the gap after $`z`$ exceeds
$`l`$. This gives $`p\ge B-A=h`$, impossible. So we have at
most $`r-1`$ periods, plus at most one if $`t=r`$, as claimed.

### Two edges on the path

An edge on any path joining two labels of $`W`$ has length a
period. Otherwise cut it. Every tree still meets $`W`$, and
the edge was outside $`U`$. We could put it at a position
joining $`U`$ to another tree, allowing us to discard $`a`$.
The value lemma applies even if the changed length was short.

Since $`W`$ has more labels than there are trees, take such
a path. Its end edges are distinct since periods exceed $`l`$.
Their lengths are at most $`b+l`$, with the one possible
exception $`a+l`$ when $`a=b+1`$. Thus one of these periods
sends $`a`$ to a later 1. It follows that $`W`$ is counted.

Fix $`j`$ as in the theorem. Mark $`u+j`$ in each counted copy
other than $`W`$, where $`u`$ starts that copy. Root each tree
at a label of $`W`$ in it. We can choose these roots so neither
end edge of the path is the parent edge of any marked label.

Indeed an edge of period length joining two copies can only
join equal indices. For different indices, translating the
earlier start forward or the later one backward would put a 1
strictly inside the other's string of zeros. Thus only the end
edge at $`a+j`$ could be a parent edge of a marked label. If it
occurs, root that tree at the other end of the path.

The $`t-1`$ parent edges at the marked labels and the two end
edges are now $`t+1`$ different edges. All meet counted copies,
so one of the parent edges has length $`h`$ not a period.

### Moving the parent edge

Cut that edge, with child $`x=u+j`$. The part $`B`$ containing
$`x`$ misses $`W`$, since otherwise the edge was on a path
between labels of $`W`$. There is a position of length $`h`$
from $`U`$ to a label outside $`U`$. It cannot meet $`B`$,
since changing to it would attach $`B`$ to $`U`$, contradicting
maximality.

First add $`ux`$ and then change the parent edge to this
position. When the old edge is removed, $`B`$ stays attached
to $`U`$, and the new position joins this tree to another one
meeting $`W`$. Both changes preserve the value by the common
cover $`W`$. This gives precisely the two changes claimed.

## Computational checks

The [period checker](../../scripts/graceful-sliding/check_copy_periods.py)
tests the [count for all copies](#counting-periods-on-copies)
on every binary word of at most 20 labels. Among 6,956,956
choices of word and positive length with a counted copy,
551,592 attain equality.

```sh
uv run scripts/graceful-sliding/check_copy_periods.py --max-labels 20
```
