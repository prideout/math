# A counterexample to graceful sliding

- [Overview](#overview)
- [Testing a family of trees](#testing-a-family-of-trees)
- [A component on 53 vertices](#a-component-on-53-vertices)
- [How to build the branches](#how-to-build-the-branches)
- [Consequences for locks](#consequences-for-locks)
- [The staircase that fails](#the-staircase-that-fails)
- [Other obstructions](#other-obstructions)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md).

**Theorem.** *Kotzig's sliding conjecture is false. The slide graph
$`\mathcal S_{52}`$ has at least seven components. Six of them have
exactly $`1\,024`$ trees each.*

For the disproof it suffices to check the [table of parent
lengths](#a-component-on-53-vertices) and seven cuts. The
[Lean proof](../../lean/GracefulSliding/Counterexample.lean) checks
disconnection independently.

**Builds on** the [cut criterion](../graceful-sliding.md#introduction).
The [construction](#how-to-build-the-branches) came from the
[restrictions on singleton ends][walk]. The disproof is independent
of those restrictions.

[walk]: lock-ends.md#walking-the-isolated-label-through-the-middle

## Testing a family of trees

Root the tree at 0. Give each $`v\ne0`$ a length $`t(v)`$, using
$`1,\ldots,N`$ once each. Allow every possible parent at this distance.
Write

```math
 P(v)=\{v-t(v),v+t(v)\}\cap[0,N],\qquad M(v)=\max(v,N-v).
```

Choose two consecutive internal labels $`a,a+1`$ carrying 1 and
$`q>1`$, respectively. Include a second list interchanging these
two lengths. Write $`h`$ for the label carrying 1 and $`z`$ for the
one carrying $`q`$ in either list.

**Criterion.** *Suppose the following conditions hold in both lists.*

1. *At every nonzero label $`v`$ we have $`t(v)\le M(v)`$. For
   $`w\in P(v)`$, either $`w=0`$ or $`t(w)>t(v)`$.*
2. *No label outside $`\{a,a+1\}`$ can have either of them as a parent.
   Both $`h`$ and $`z`$ have two choices of parent.*
3. *At each $`v\notin\{0,a,a+1\}`$, put $`d=t(v)`$. In every choice
   of parents the proper descendants $`u`$ with $`M(u)\ge d`$ are
   absent, or $`d>N/2`$ and they form pairs at distance $`d`$.*

*Then the two lists give a single slide component. If $`k`$ other
labels have two choices of parent, its size is $`2^{k+3}`$.*

**Proof.** All parent sets are nonempty. For any choices, the parent
paths all reach 0 since lengths increase. Each choice gives a gracefully
labeled tree. Rooting at 0 recovers the list and the parents.

Cut the edge from $`v`$ to its parent. A replacement of length $`d`$
must have one endpoint in the branch at $`v`$. If it is $`v`$ itself,
we simply change the parent. Otherwise this endpoint must be a proper
descendant $`u`$ with $`M(u)\ge d`$. In condition 3 the two labels of
each pair are each other's **only** neighbors at that distance. Both
are in the branch, so neither can supply a slide.

The label $`h`$ is a leaf. At $`z`$ the branch is either a singleton
or $`\{a,a+1\}`$. In the latter case the unit edge joins the two
labels, and we may reattach either one by length $`q`$. Switching
labels reverses the unit edge toward the root. This is precisely the
interchange of the two entries. Thus the family is closed under slides.

For each list all choices are connected by changing one parent at a
time. We can always put the unit edge between the two labels, then
switch lists by a slide of length $`q`$. This proves connectivity.
The two lists give $`2\cdot 2^{k+2}`$ distinct trees in all.

**Checking condition 3.** Start at each $`u\ne0`$ and go to its possible
parents $`v`$. Stop at 0 or when $`t(v)>M(u)`$, since parent lengths
increase. Otherwise enter $`u`$ in row $`v`$ and continue up from
$`v`$ with the **same** bound $`M(u)`$. In the example below all paths
giving an entry outside the two middle labels are fixed. Only two
paths give more than one such entry.

## A component on 53 vertices

Take $`N=52`$, $`a=25`$, $`q=8`$. The first column gives the starting
label of each row. For example $`t(2)=3`$, $`t(25)=1`$ and $`t(26)=8`$.
The entry at 0 is a placeholder.

```text
  v    +0  +1  +2  +3  +4  +5  +6  +7  +8  +9
  0    0  51   3   4  48  44  46  45  10  13
 10   12  39  31  23  38  26  22  35  29  24
 20   14  20  30  11  28   1   8  27   6   7
 30   16  25  15  33  34  21  32  19  37  17
 40   18  40  42  36  43   9  41  47   5  49
 50   50   2  52
```

The second list interchanges the entries at 25 and 26. The sets of
parents at these two labels are

| $`h`$ | $`P(h)`$ | $`z`$ | $`P(z)`$ |
| ---: | :--- | ---: | :--- |
| 25 | 24, 26 | 26 | 18, 34 |
| 26 | 25, 27 | 25 | 17, 33 |

The lengths at the parents outside the middle exceed the bound for
the corresponding starting labels. For example $`t(24)=28>M(25)`$
and $`t(27)=27>M(26)`$. Apart from 25 and 26 the labels with two
choices are $`20,21,23,28,29,30,32`$. For each one either choice
stops the check immediately. At 23 the parents are 12 and 34, with
lengths 31 and 34, both above $`M(23)=29`$.

Here are all the nonempty rows of condition 3. The last column
groups the eligible descendants in pairs.

```text
 v  t(v)    pairs
 5    44    (2,46)
 7    45    (3,48)
18    29    (8,37)
22    30    (9,39) (10,40)
36    32    (13,45)
43    36    (12,48)
49    49    (2,51)
```

The entries two levels up come from $`2,5,49`$ and $`48,43,7`$.
For instance, after cutting $`\{0,49\}`$ the possible replacement
$`\{2,51\}`$ lies wholly in the branch. After cutting $`\{5,49\}`$
the same happens with $`\{2,46\}`$.

![The two cuts in the branch at 49](../../notes/0016/branch.svg)

*The dashed pair stays inside the blue branch in both cuts.*

Thus we have a component of size $`2^{7+3}=1\,024`$. It misses the
star at 0 since $`p_1\in\{24,25,26\}`$. More precisely it is the
Cartesian product of a seven-dimensional cube and the graph on the
following eight pairs $`(p_1,p_8)`$. Two distinct pairs are adjacent
when they agree in one coordinate.

```text
(24,18) (24,26)
(25,18) (25,26) (25,17) (25,25)
                (26,17) (26,25)
```

**Six copies.** We can replace the following four entries by either
of two other rows. The first row is the original choice.

| $`t(16)`$ | $`t(19)`$ | $`t(31)`$ | $`t(32)`$ |
| ---: | ---: | ---: | ---: |
| 22 | 24 | 25 | 15 |
| 25 | 22 | 24 | 15 |
| 22 | 15 | 24 | 25 |

No other label can hang on these four. In the second row the new
parents at 16, 19 and 31 are 41, 41 and 7. In the third row 19 can
hang on 4 or 34, while 31 and 32 hang on 7. In every case the path
test stops at the first step and just one of the four labels has
two choices. The three components are disjoint since rooting at 0
recovers the row.

Reflection $`v\mapsto52-v`$ gives three more components. The edge of
length 2 is $`\{49,51\}`$ in the first three and $`\{1,3\}`$ in
their reflections. All six miss the star at 0. This proves the theorem.

## How to build the branches

The idea was to turn the obstruction to a proof into a construction.
If a component away from the star always has a unit leaf at just two
labels, try keeping every other child fixed, except when the unit
length changes places with one other length. We then want the cut
calculation above to work for every possible parent.

Start from the [forced branch][walk], reflected to put the leaf of
length 2 at 51. Hang 51 on 49 and 49 on 0. To keep the pair
$`\{2,51\}`$ from replacing $`\{0,49\}`$ put 2 in the same branch,
hanging by length 3 on 5. The edge from 5 to 49 has length 44, so
we need 46 below 5 to account for $`\{2,46\}`$. Hang it directly
on 5. This gives the first and last rows of the cut table.
The same argument starts another branch at 7 with children 3 and
43 and grandchildren 12 and 48 below 43.

One edge can account for several pairs. To build the branch at 22,
put $`\{22,52\}`$ in the tree. Hang 9 and 10 on 22 and include
their partners 39 and 40 as two more children. The four incident
lengths 13, 12, 17 and 18 are distinct, and each child has a unique
possible parent. This accounts for both alternative pairs at
distance 30 that use those children.

A further leaf $`v`$ is easy to accommodate when at every possible
parent the next length towards the root exceeds $`M(v)`$. It does
not affect any cut on the rest of its path. For instance, we may
put 19 under 43 although this makes a third grandchild of 7.
We can also attach entire branches this way. The branch at 18
hangs on 47, whose length 47 is too long for 18, 8 or 37 to use.

This reduces the search to fitting branches and leaves together with
disjoint labels and lengths, reserving the two middle labels and their
attachments. A SAT solver found the packing. Only the displayed data
are needed to verify the proof.

## Consequences for locks

Give the first component $`\mathcal C`$ one mark and all other trees
the other. Color a forest missing 1 by any completion, as in the
[two-length test](locks.md#locks-involving-the-unit-edge).
**Every lock missing 1 that separates these marks has two singleton
ends.**

Take a forest of the first mark. Its isolated label $`h`$ is 25 or 26.
An exchange leaving it isolated preserves the mark, since both forests
admit the same unit edge. To change the isolation we must put the new
edge at $`h`$. Its length $`d`$ is at most $`M(h)`$.

After removing the unit edge, each length $`2\le d\le M(h)`$ hangs a
leaf directly from the tree of edges longer than $`M(h)`$. Indeed any
child below an edge of length at most 26 would appear in the cut
table since $`M(u)\ge26`$ for all $`u`$. There are no such rows
once the unit edge is gone. When $`h=25`$ the extra edge of length
27 hangs 27 on 0, and the only possible child of 27 was a unit leaf.
This works for every parent choice. Thus all possible parents of the
old leaf on length $`d`$ lie in the longer tree. In particular $`h`$
cannot be one. The exchange therefore isolates the old leaf. This
proves the assertion and disproves the [forest
claim](lock-ends.md#forests-missing-length-1).

Two particular locks illustrate the issue.

- Omit lengths 1 and 2 with $`h=25`$. The singletons are 25 and 51.
  Hanging 51 by length 2 and 25 by length 1 gives the first mark.
  Hanging 51 on 52 and 25 on 23 gives the second. Thus the [first
  split](lock-ends.md#the-smallest-active-length) is at 2, and
  slides cannot always make a [unit
  swap](unit-edge.md#only-swaps-with-the-unit-edge).
- Omit lengths 1 and 27 with $`h=25`$. The singletons are 25 and 27.
  Swap the two lengths by hanging 25 on 52 and 27 on 26. This changes
  the mark. No earlier lock in the [proposed
  order](unit-edge.md#which-order-works) can change it. A length above
  27 has no position at either possible $`h`$, and a gap below 2
  permits a unit edge between the ends. Even if we allow swaps across
  all earlier locks, each move still preserves the mark. This is a
  bad lock of [shape 1](unit-edge.md#reduction-to-a-single-leaf).

## The staircase that fails

Reflect $`\mathcal C`$. The two longest edges are now fixed at
$`\{0,52\}`$ and $`\{0,51\}`$. They form a
[staircase](staircases.md#staircases-and-token-classes)
with $`m=50`$, $`L=1`$ and $`R=2`$. The next edge stays at
$`\{2,52\}`$, while the two staircase positions have lower endpoints
0 and 1. The branch below this edge has just labels 2 and 41.
This disproves the [pulling and fixed edge
claims](staircases.md#what-is-left-of-the-staircase-induction).
We cannot clear 52 either, even if we allow new edges there. Both
extremes have several fixed incident edges.

## Other obstructions

Return to the unreflected component $`\mathcal C`$.

- **Paired reflections.** The leaves 8 and 44 hang on 18 and 1.
  Reflect their edges together to $`\{34,44\}`$ and $`\{8,51\}`$.
  This reattaches the leaves and so still gives a tree. It leaves
  $`\mathcal C`$, since the edge of length 10 has changed. Neither
  reflection works separately. This [paired
  reflection](reflections.md#reaching-an-extreme-leaf-by-paired-reflections)
  cannot be simulated by any sequence of slides.
- **Extreme leaves.** No edge at 0 or 52 moves and no new edge can
  arrive there. The only varying edges are those at the seven labels
  with two choices and the lengths 1 and 8, and none touches an
  extreme. Thus even with no limit on the [spoke
  count](extreme-spokes.md#reducing-the-number-of-edges-at-both-ends)
  neither extreme can become a leaf.
- **Intervals.** There is no [available
  interval](growing-intervals.md#growing-an-interval) of $`m+1`$
  labels for any $`2\le m\le51`$. For $`m=2`$ the unit edge is too
  far from $`\{49,51\}`$. For $`3\le m\le48`$ the edges of lengths
  2 and 3 already span $`[2,51]`$. For larger $`m`$, lengths
  27 and 28 together use both extremes.
- **Doubling.** Length 2 always joins two odd labels, ruling out
  [a doubled tree](doubling.md#graceful-labelings-by-doubling).
- **Extending a diameter.** Even allowing all six components, no order
  admits [insertion of a leaf at a diameter
  endpoint](../graceful-gaps.md#gaps-in-the-six-slide-components) while
  preserving the old relative order. No edge in these orders admits
  [subdivision](../graceful-gaps.md#subdivisions) either.

## Computational checks

The [checker](../../scripts/graceful-sliding/check_counterexample.py)
takes only the list of parent lengths. It separates the two lists by
the position of the unit edge, giving four products of choices. For
each label it computes which lengths occur on some path to 0 and
which occur on every such path. A slide at length $`d`$ needs exactly
one of the two proposed endpoints to have $`d`$ on its path. Whenever
the path bounds allow this, the program checks that the replacement
is covered by one of the four products. It also verifies their
connectivity, disjointness and total size. It repeats the check for
each of the three rows of lengths at 16, 19, 31 and 32.

```sh
uv run --no-project scripts/graceful-sliding/check_counterexample.py
```

The independent [Lean certificate
test](../../lean/GracefulSliding/ClosedFamily.lean) proves that any
replacement outside the products would join two labels already
connected without the removed edge. The [instance and
theorem](../../lean/GracefulSliding/Counterexample.lean) use kernel
reduction. They prove disconnection directly from the [graph
definition](../../lean/GracefulSliding/Basic.lean). The size and
description as a Cartesian product above are separate from the
formalized statement.

```sh
cd lean
lake build GracefulSliding
```
