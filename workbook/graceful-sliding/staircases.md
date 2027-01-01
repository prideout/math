# Staircases and upward trees

- [Overview](#overview)
- [Staircases and token classes](#staircases-and-token-classes)
- [Staircases with a shorter outer
  interval](#staircases-with-a-shorter-outer-interval)
- [Pulling an end label home](#pulling-an-end-label-home)
- [Sorting upward trees](#sorting-upward-trees)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

**All wide staircase fibres are connected.** Here $`L+R\ge m-2`$
means that there are at least $`m-2`$ labels in the two outer intervals
together, with $`m`$ lengths still free. The main step is to
[move a branch](#moving-a-branch-by-its-own-length) by its own length.
Applying this to [lengths 1 and 2](#using-the-two-shortest-edges) moves
the longest free edge toward a staircase position. For [short outer
intervals](#short-sides-in-a-wide-staircase) we also use a
[star at an end label](#a-star-at-the-end-label). With [one exceptional
label](#one-exceptional-label), when $`L+R=m-3`$ and $`L,R\ge6`$, a
detour using length 3 gives connectivity too. With [two exceptional
labels](#two-exceptional-labels), when $`L+R=m-4`$, lengths up to 5 are
enough for $`L,R\ge10`$. We expect a similar result for every fixed
[deficit](#larger-deficits) if $`L`$ and $`R`$ are large. The cases left for the
staircase induction have $`L+R\le m-3`$ and $`m\ge15`$. If a step of
the moving lemma fails there, the lengths on a [path to the
root](#periods-on-a-path-to-the-root) must all preserve membership in
the moving branch.

The proposed [gate induction](#a-counterexample-to-the-gate-induction) fails
on **15 vertices**. We give a component of 24 trees in which the longest free
edge always has an end outside the target interval. Moving one of the fixed
edges opens the component in two slides. Even for a
[staircase](#one-nested-position-can-be-out-of-reach) one of two target
positions can be inaccessible. The weaker staircase induction only needs a
move toward either target. A [puzzle
argument](#staircases-with-a-shorter-outer-interval) proves connectivity of
staircase fibres with $`m`$ free lengths when one outer interval has at least
$`m-\sqrt m/50`$ labels.

For staircases with **any** outer intervals we can often [pull an end
label](#pulling-an-end-label-home) of the free interval to the root, along a
chain of disjoint branches. This puts the longest free edge at a target position
by slides alone, which is the step that the induction needs. Every tree has a
sequence of branches for this, and it is a chain for more than 90 percent of the
trees in our tests. If some branches are nested, it still gives a target tree,
but the edges cannot always be moved one by one. Two slides can [turn a nested
branch](#turning-a-nested-branch) if a certain pair exists. More generally, it
is enough for all but a few trees to [move only branches with an end
label](#slides-along-the-paths-of-the-end-labels). The [pulling and
fixed edge claims](#what-is-left-of-the-staircase-induction) fail
for $`m=50`$ in the [component on 53
vertices](counterexample.md#the-staircase-that-fails). Here even
unrestricted slides keep both end labels outside the
[branch below this edge](#enlarging-the-branch-of-the-longest-free-edge). Three
kinds of short moves enlarge it or bring in an end label. They are [not always
enough](#trees-without-growth) in the cases that a proof needs. But for the most
common shape of a stuck tree we know no exception in these cases, and we can
settle some of these trees by [pulling a label inside the
branch](#pulling-a-label-inside-the-branch).

This component also refutes the claim that we can always
[clear the last label](#smaller-outer-intervals) of an outer interval.
It already fails for the smallest sizes $`L=1`$ and $`R=2`$. For
[wide staircases](#wide-staircases) even the fixed edge claim would follow
from a local claim on single branches. We prove this claim if at most [six
labels](#few-labels-outside-the-branch) are outside the branch, for all $`m`$.
In general we can often shorten a [chain of labels](#chains-of-an-end-label)
that begins at $`m`$, and only a few blocked trees are left.

For **any** outer intervals, only some of the free lengths greater than $`R`$
can keep the branch below the longest free edge from reaching $`m`$. We call
them [bad lengths](#bad-lengths). If there are none, then slides bring $`m`$
into this branch. For example, this is so if $`e_{m-1}=\{1,m\}`$ and the branch
contains $`[2,m-R-1]`$. If $`m`$ is a child of the root, then it seems that we
can always remove the longest bad length, but this step is open.

In a wide staircase, [pruning a branch](#pruning-a-branch) leaves only a
star. Each remaining leaf has just one possible neighbor at its length in
the whole interval. If the end label cannot hang on the root, we can
[isolate two labels](#the-second-edge-from-an-end-label) and move the
second edge of its path directly to the end label.
Another measure is to [grow a subtree](#matching-labels-to-lengths)
whose lengths are exactly the distances of its labels from the end. At a
maximum, every edge on one particular path satisfies one of two arithmetic
conditions. By [optimizing a star](#a-star-at-the-end-label) we prove
growth whenever at most two lengths in the system exceed the number of
root labels just beyond the chosen end. With [three consecutive large
lengths](#three-consecutive-large-lengths) and a [unit edge
argument](#one-label-on-the-other-side), $`m-4`$ root labels on one side
suffice for connectivity, at every order.

For [upward trees](#sorting-upward-trees) we have polynomial paths for every
outer interval size, quadratic when there are at least four labels on the
right. In another approach we can bring the [first five
lengths](#the-fifth-length) into the free interval in order for $`m\ge6`$. At
length 9 this strategy can fail.

A [cubic bound](#separated-descending-cycles) on the path to a star holds for
token permutations with one or two descending cycles on disjoint intervals,
with no limit on their lengths. This includes [every class with one
excedance](#one-excedance).

**Builds on** [double stars](near-stars.md#double-stars).

## Staircases and token classes

A *prefix* fixes one edge of every length above $`m`$, acyclically. In its
*fibre*, only the lengths at most $`m`$ slide. Contract the components of
the prefix to study the fibre. A *staircase* prefix satisfies
$`p_c-p_{c+1}\in\{0,1\}`$ for consecutive fixed lengths. Its only
nonsingleton component consists of two outer intervals, with a free interval
$`[a+1,a+m]`$ between them. The two ways to extend the staircase by length
$`m`$ have lower endpoints $`a`$ and $`a+1`$.

Here are the two useful induction statements.

- If the largest free edge can be moved toward its staircase position from
  each component with that edge held fixed, all staircase fibres are
  connected. The two staircase extensions are joined by taking a tree
  containing $`\{a,a+m\}`$ and $`\{a+1,a+m\}`$ and sliding length $`m`$ to
  $`\{a+1,a+m+1\}`$. [[4, T35–T38]][ref] In general the other
  positions [cannot always be freed](#what-is-left-of-the-staircase-induction).
- If at least $`m-1`$ fixed labels lie on one side of the free interval, the
  fibre is connected. This includes the fibre fixing $`\{0,c\}`$ for every
  $`c>m`$ when $`m\le\lceil N/2\rceil`$. The unrestricted conjecture has only
  one fixed label on each side. [[3, §6]][ref]

### Bringing the short edges inside

Translate the $`m`$ free labels to $`[1,m]`$. The two outer
intervals of $`L,R`$ labels are one root. Call a free edge
*internal* if both ends are free labels, and *external* otherwise.

One could try to make lengths $`1,\ldots,m-1`$ internal, in
order, allowing changes of all free edges while keeping the
previous lengths internal. At the end the internal edges make
a tree and $`e_m`$ can slide to either nested position. We give
the first steps and a limitation of this approach.

For $`L=R=1`$ this strategy works through
[20 vertices](#computational-checks), with every intermediate
restriction still giving a connected graph. This includes the
unrestricted graph as the initial stage. At the final stage the
graph is the product of the slide graph on the $`m`$ free labels
and a single edge, recording the two positions of $`e_m`$.

**Four internal lengths.** *For $`m\ge5`$, one can make
lengths 1 through 4 internal, in order as above.*

When trying to move an external $`e_k`$ inside, let $`B`$ be its
branch, the set of labels away from the root after cutting it.
Write $`C=[1,m]\setminus B`$. This set is nonempty for $`k<m`$
since $`e_m`$ is also external. If a length-$`k`$ pair joins
$`B,C`$, we are done. Otherwise both sets are unions of whole
residue classes modulo $`k`$ on $`[1,m]`$. This proves the
first step. A single class of size $`s>1`$ cannot be $`B`$,
since its tree would need $`s-1`$ lengths among
$`2k,\ldots,(s-1)k`$ divisible by $`k`$. This proves the
second step too.

### A unique attachment

Suppose the step at $`k`$ fails. Keep the shorter lengths
internal and minimize $`|B|`$ in this component. A label in
$`B`$ that can attach to the root by length $`k`$ is a
possible root of the tree on $`B`$. Sliding $`e_k`$ suffices.

**Claim.** *Let $`m\ge2k-1`$. If the binary word of membership
in $`B`$ on the residues has no nontrivial rotational symmetry,
there is only one possible root in $`B`$.*

Suppose there are two. Take the first edge $`e_h`$ on the path
between them, starting at one of them, $`y`$. No allowed pair
of length $`h`$ can join $`B`$ to its exterior. Indeed, root
$`B`$ on the side of $`e_h`$ opposite the endpoint in $`B`$
of such a pair. Sliding $`e_h`$ to it would shrink $`B`$.

If $`h<k`$, this says that membership in $`B`$ has period
$`h`$ on the free interval. Since $`m-h\ge k`$, this gives a
forbidden rotation. If $`h>k`$, reflect to put $`y-k`$ in
the left outer interval. Then $`y\le k`$, so the other end of
$`e_h`$ is $`y+h`$. Consequently $`y+h-k\in B`$, yet this label
can attach to $`y-k`$ by length $`h`$, also impossible.

**Consequence.** *For $`k\ge3`$ and $`m\ge2k`$, the set
$`C`$ cannot consist of a single residue.*

In this case the claim applies. Reflect so that the unique
attachment is on the left. The right interval offers the
first $`\min(R,k)`$ positions of $`[m-k+1,m]`$ as possible
attachments by length $`k`$. Since $`m\ge2k`$, all of these
must be in $`C`$. Thus $`R=1`$ and $`C`$ is the class of
$`m+1`$. On the left, just one of the last $`\min(L,k)`$
positions of $`[1,k]`$ belongs to $`B`$, giving $`L\le2`$.

Length $`m`$ must attach a label of $`C`$ among the first
$`R`$ or last $`L`$ free labels. Neither $`m`$ nor $`m-1`$
is in $`C`$, so it attaches 1. Thus $`k\mid m`$ and both
$`k-1,k`$ are in $`B`$, forcing $`L=1`$. Now length $`m-1`$
has no position. Its sole internal pair $`1,m`$ crosses
between $`C,B`$, and its external pairs attach 2 or $`m-1`$,
both in $`B`$.

To finish the four steps for $`m\ge2k`$, each set needs at
least two residues, settling $`k=3`$. For $`k=4`$ two pairs
of residues cannot supply both lengths 1 and 2 internally.
They are either both adjacent pairs or both opposite pairs.
The [finite check][internal] for $`5\le m<2k`$ completes
the proof.

The lower bound $`m\ge5`$ matters. With $`m=4,L=1,R=2`$
take the lower endpoints $`(3,1,0,2)`$. Keeping lengths 1 and 2
internal permits just $`p_3=0,3`$. The only length-three pair
inside is $`1,4`$ and both labels are in the branch of $`e_4`$.
Allowing $`p_1=4`$ permits $`p_3=1`$.

### The fifth length

**Theorem.** *For $`m\ge6`$, after bringing the first four
lengths inside one can bring length 5 inside as well.*

The [direct check][internal] covers $`m\le9`$. Suppose
$`m\ge10`$ and take a smallest branch $`B`$ as above for
$`k=5`$. Each of $`B,C`$ contains at least two residue classes.
The unique attachment claim applies since 5 is prime. Reflect
to put the attachment $`y`$ in $`[1,5]`$. Thus $`L,R\le4`$.

Orient the tree toward the root. Write $`S_d`$ for the
subtree of free labels cut off by $`e_d`$, so $`S_5=B`$.
Call a free label *forbidden* for $`d`$ if it is an endpoint
of an allowed length-$`d`$ pair crossing between $`B`$ and
its complement, which includes the root. For $`d\ne5`$ the
following restrictions apply.

- If $`S_d\subset B`$, it contains no forbidden label for
  $`d`$. Otherwise a slide would shrink $`B`$.
- If $`S_d\subseteq C`$ contains a forbidden label for $`d`$,
  a slide enlarges $`B`$ by $`S_d`$. The enlarged branch must
  still be a union of classes, so $`S_d`$ itself is one.
  It cannot be just one class since its tree misses length 5.
  It cannot be all of $`C`$, since length $`m`$ cannot come
  inside and $`d=m`$ could not give such a slide. Consequently
  $`C`$ has three classes of which $`S_d`$ has two.

The latter exception occurs for at most one length $`t`$ in a
given tree. Two such subtrees cannot be disjoint and neither
can properly contain the other.

We give a [finite enumeration][fifth] of partial forests at the
two ends. In the exceptional case try all pairs of classes
$`D=S_t`$ in $`C`$. All edges besides $`e_5,e_t`$ must stay
within the parts $`B,D,C\setminus D`$, putting the root in
the last part. In the ordinary case use just $`B,C`$ with
the root in $`C`$.

Use the eight lengths

```math
 1,2,3,4,\qquad m-3,m-2,m-1,m.
```

Omit $`t`$ if exceptional and listed. Try both orientations
of allowed pairs within the parts. The child cannot be the
root, $`y`$, or forbidden for that length. Omit a short length
$`d`$ entirely if some remaining child for it has both partners
in $`[1,m]`$. For the lengths retained choose one pair each.
Together with $`e_5`$ they must have distinct children and no
cycle. Reject any choice in which a path from a label forbidden
for $`d`$ already uses $`e_d`$ on its way toward the root.

This is a fixed calculation for $`m\ge20`$, one per remainder
modulo 5. For a short length, children with both partners
available occur at $`d+1,\ldots,m-d`$. Each class occurs at
least twice there, so excluding $`y`$ still leaves every class.
Every retained short pair lies among the first or last eight
labels. Every long pair uses only the first or last seven free
labels and possibly the root. Tests at these two ends depend
only on the remainder, including which partners lie in the
outer intervals. The smaller cases use the same rules directly.

No exceptional case passes. Here is the full list of parameters
that pass in the ordinary case, counting partial forests.

| $`m\bmod5`$ | Residues in $`B`$ | $`L`$ | $`R`$ | Count |
| ---: | --- | ---: | ---: | ---: |
| 2 | 0, 1 | 4 | 1 | 8 |
| 2 | 0, 1 | 4 | 2 | 26 |
| 3 | 0, 1 | 4 | 1 | 10 |
| 2 | 1, 2, 4 | 3 | 1 | 2 |

In the first three rows let $`j`$ be the last free label
congruent to 2. In every surviving forest $`e_3`$ points from
$`j`$ to $`j-3`$, and $`e_j`$ attaches $`j-3`$ to the root.
Move $`e_j`$ to attach $`j`$ instead. This preserves $`B`$
and reverses $`e_3`$. Now $`j-3`$ is forbidden for 3 by its
partner $`j-6\in B`$. This would be the excluded exception.

In the last row $`e_{m-1}`$ joins 1 and $`m`$, and one of these
points inward by $`e_1`$. The child $`x`$ of $`e_4`$ is 2 or
$`m-1`$. It is forbidden for 1, hence outside $`S_1`$. Slide
$`e_1`$ to attach the pair $`1,m`$ at $`x`$ by the nearer
endpoint. This preserves $`B`$ but puts 1 in $`S_4`$, impossible
since $`1+4\in C`$. This finishes the proof.

### A failed step at length nine

There is a larger example even if we stop as soon as the
longest edge reaches either nested position. Take
$`m=12,L=1,R=2`$, on $`[0,14]`$ with $`p_{13}=p_{14}=0`$.
Use

```math
 (p_1,\ldots,p_{12})=(11,1,4,2,3,3,4,3,5,0,0,2).
```

Under slides keeping the first eight lengths internal, the
component consists of the eight independent choices

```math
 p_3\in\{4,7\},\qquad p_4\in\{2,6\},\qquad p_{11}\in\{0,3\},
```

with all other positions fixed. In particular length 9 cannot
move inside, and length 12 cannot move at all.

Here is a cut check. The vertices 7 and 6 are leaves at lengths
3 and 4. The following
table gives the other detached sets, away from the root.
An optional label occurs for some of the eight choices.

| Length | Always present | Optional |
| --- | --- | --- |
| 1 | 12 | |
| 2 | 1 | |
| 5 | 8 | |
| 6 | 9 | |
| 7 | 4 | 7 |
| 8 with $`p_{11}=0`$ | 1, 3, 8, 9 | |
| 8 with $`p_{11}=3`$ | 4, 11, 12 | 7 |
| 9 | 5 | |
| 10 | 10 | 6, 7 |
| 11 | 1, 3, 4, 8, 9, 11, 12 | 7 |
| 12 | 2 | 6 |

Checking pairs crossing each cut gives exactly the choices
above. Allowing length 8 outside suffices to reach a nested
position by $`p_8=0,\ p_5=1,\ p_{12}=1`$.

### A counterexample to the gate induction

For a general prefix let $`\Omega`$ be the block containing $`0,N`$.
A window $`W`$ is an interval containing all labels outside $`\Omega`$.
The entry of an outside label is the first label of $`\Omega`$ on
its path to 0. The source proposes two steps [[4, T38]][ref].

1. **Gates (C40).** If an outside label $`u`$ has $`u-m`$ or $`u+m`$
   in $`W`$, every component of the fibre has a tree in which the
   entry of $`u`$ lies in $`W`$.
2. **Pairs (C41).** Suppose $`e_m`$ hangs a subtree from a label
   of $`\Omega`$ outside $`W`$, and both ends of a pair of length $`m`$
   in $`W`$ lie in this subtree. Then we can move within the fibre
   to a tree with both ends of $`e_m`$ in $`W`$.

The second assertion for all prefixes would give the first by induction
on $`m`$, and the first would imply the staircase step above.

**Both assertions are false for every** $`N\ge14`$. Take $`m=4`$,
$`W=[1,10]`$, and use the prefix

```math
 (p_5,\ldots,p_{10})=(8,1,3,1,1,4),\qquad p_k=0\quad(k\ge11).
```

Its blocks are $`\Omega=\{0,4,8\}\cup[11,N]`$,
$`B=\{1,3,7,9,10\}`$ and the singletons $`2,5,6`$.
Consider all 24 choices

```math
 p_1\in\{1,2\},\quad p_2\in\{3,5\},\quad p_3\in\{3,6\},\quad
 p_4\in\{7,9,10\}.
```

Lengths 1, 2 and 3 attach the three singletons to $`B`$ in order.
Both possible partners of each singleton lie in $`B`$. Length 4
attaches the resulting tree to $`\Omega`$. Its labels are precisely
the nonmultiples of 4 in $`W`$, so **no** pair of length 4 inside
$`W`$ crosses this cut. The only crossing pairs are $`7,11`$,
$`9,13`$ and $`10,14`$. This proves closure under every free slide,
and each coordinate can be changed independently.

All outside labels enter at 11, 13 or 14. In particular 2 and 6 are behind
$`e_4`$ together, refuting both statements. This also rules out the one-switch
version C42 [[5, §2c]][ref]. The [exhaustive
check](computation.md#computational-evidence) gives the first failures at this
order. In the full slide graph take the least displayed choice for each free
position. Slide $`e_5`$ from $`\{8,13\}`$ to $`\{3,8\}`$, then $`e_4`$ from
$`\{7,11\}`$ to $`\{4,8\}`$.

### Long outer intervals

The same construction works with at least $`m`$ root labels on
**each** side of the window. This refutes even the version C45
that asks for a split of a pair while holding $`e_m`$ fixed.
Use $`N=21`$, $`m=4`$, $`W=[4,17]`$ and

```math
 (p_5,\ldots,p_{21})=(5,8,10,6,5,6,0,3,4,7,0,2,1,0,0,0,0).
```

Here $`\Omega`$ is the complement of $`W`$ together with $`7,11,15`$.
The other blocks are $`B=\{4,5,6,8,10,14,16,17\}`$ and the three
singletons $`9,12,13`$. Attach these to $`B`$ by lengths 1, 2 and 3
in order. Both partners of each singleton are again in $`B`$.
The outside labels now omit just the residue 3 modulo 4 in $`W`$.
All six crossing positions $`p_4=0,1,2,14,16,17`$ attach $`B`$ to
the exterior. This gives a component of 48 trees. Both outer
intervals can be extended arbitrarily. To add a label on the right
join it to 0 by the new longest edge. To add one on the left first
translate the tree up by one and join 0 to the new maximum.

### One nested position can be out of reach

The staircase case itself also needs care. With $`e_m`$ held in
a nonnested position the proposed gates would give access to **each**
of the two nested positions by one slide of $`e_m`$, after suitable
shorter slides [[4, T38(c)]][ref].

Take $`N=15`$, $`p_{14}=p_{15}=0`$ and hold $`p_{13}=2`$.
The following component permits $`p_{13}=1`$ as a next move,
but never $`p_{13}=0`$. Start at

```math
 (p_1,\ldots,p_{12})=(0,5,5,9,4,0,3,2,0,5,0,0).
```

To check this by hand, allow $`p_1\in\{0,1\}`$, $`p_2\in\{5,7\}`$,
$`p_6\in\{0,6\}`$ and the eight triples

```math
\begin{aligned}
(p_3,p_8,p_{11})\in\{&
(5,2,0),(5,3,0),(5,3,3),(8,0,3),\\[2pt]
&(8,2,0),(8,3,0),(8,3,3),(11,0,3)\}.
\end{aligned}
```

Keep the other positions fixed. The triples are exactly the trees on
the four blocks $`\{3,10\},\{8\},\{11\}`$ and the rest, using
$`p_3\in\{5,8,11\}`$, $`p_8\in\{0,2,3\}`$ and
$`p_{11}\in\{0,3\}`$. They are connected by single-coordinate
changes. Here are the checks that no slide leaves this set.

- For lengths 1, 2 and 6 the detached labels are the singletons
  1, 7 and 6, respectively. For lengths 4 and 5 they are 13 and 4.
  Length 7 detaches just 3 or just 10. In each case all partners
  are accounted for.
- Length 3 detaches just 8 or just 11. For lengths 8 and 11 the
  detached labels lie in $`\{3,8,10,11\}`$. The listed positions
  include every crossing pair.
- The side away from 0 for length 9 is $`\{4,9,13\}`$ with 7
  optional. For length 10 it is $`\{5\}`$ with 7 and 8 optional,
  and for length 12 it is $`\{12\}`$ with 6 optional. None gives
  another crossing pair of its own length.

In all 64 trees the path from 13 to 0 goes through 9, avoiding
$`e_{13}`$. The path from 1 uses $`e_{13}`$ when $`p_1=1`$.
Indeed, starting with the displayed tree, the successive assignments
$`p_1=1,p_{13}=1,p_1=3,p_9=1,p_{13}=0`$ reach the other target
by moving length 13 twice. Thus this example still reaches one
target, unlike the [larger example](#what-is-left-of-the-staircase-induction).

### Token maps

For the second statement, root the contraction at the block containing
$`0,N`$. Give each other block the *token* equal to the length of its parent
edge. Trees with the same token map lie at slide distance exactly the number
of parent edges on which they differ. Change a parent edge of least depth in
the target tree first. Its new parent already has the target path to the
root, so the change is a legal slide.

In the thick case, after translation and reflection, the free labels are
$`1,\ldots,m`$, with $`0,m+1,\ldots,2m-1`$ in the root block. For any
permutation $`\sigma`$ of the tokens, use the parents $`i+\sigma(i)`$, with
parent 0 if $`i=\sigma(i)=m`$. This gives one tree of each class. Tokens
$`d<e`$ at positions $`i,i+d`$ can be exchanged by two slides between
these representatives. In the order with $`d`$ first, move the edge of
length $`e`$ to $`\{i,i+e\}`$, then move the edge of length $`d`$ to
$`\{i+d,i+2d\}`$. To sort the permutations, induct on $`d`$: the smaller
tokens can be placed between $`d`$ and its next larger neighbor in the
order restricted to tokens at least $`d`$, so the exchange can move $`d`$
past that neighbor.

In the full graph, token maps are permutations at the labels $`1,\ldots,N-1`$.
A permutation occurs exactly when every vertex reaches $`\{0,N\}`$ in the
digraph with arcs $`i\to i\pm\sigma(i)`$ inside the interval. A slide to a
new attachment vertex reverses the path from the old attachment vertex
inside its detached subtree to the new one, rotating the tokens along that
path. This yields the quotient used in the large computations. Attempts to
always climb in a lexicographic order or by the inner product
$`\sum_i i\sigma(i)`$, even after allowing the reflected tree to climb
instead, have counterexamples at **23 vertices**. There is a
**22-vertex** example whose token class needs three rotations to reach a
class that climbs lexicographically. [[5, §2u]][ref]

A separate induction deletes an extreme leaf. If every component reaches a
tree with 0 or $`N`$ a leaf and $`\mathcal S_{N-1}`$ is connected, then
$`\mathcal S_N`$ is connected. The two copies of $`\mathcal S_{N-1}`$ meet
by one slide: start with the star at 1 on $`[1,N]`$ and add $`\{0,N\}`$,
then slide $`\{1,N\}`$ to $`\{0,N-1\}`$. The missing step is reaching an
extreme leaf from every component. [[3, §5]][ref]

### One excedance

**Proposition.** A token class in the full graph with at most one
index $`a`$ such that $`\sigma(a)>a`$ reaches a tree with $`N`$ a leaf
in $`O(N)`$ slides. It reaches the star at 0 in $`O(N^3)`$ slides.

If there is no such index we have the identity permutation. Otherwise
there is just one nontrivial cycle, of the form

```math
d=i_0>i_1>\cdots>i_t=a,\qquad
\sigma(i_j)=i_{j+1}\ (j<t),\qquad \sigma(a)=d .
```

Indeed each nontrivial cycle requires an increase. Orient every
$`i\ne a`$ toward $`i-\sigma(i)`$, and $`a`$ toward $`a+d`$. This
last parent must exist by feasibility, and it is already attached
to 0 or is $`N`$. These choices therefore form a tree in the class.

Let $`D`$ be the branch cut off by $`e_d`$, initially containing $`a`$.
Bring $`i_{t-1},\ldots,i_0`$ into $`D`$ in order. If $`i=i_j`$ is
still outside, so is its parent $`h=i-i_{j+1}`$. Being smaller than
$`i`$, this parent cannot be in the cycle, since every smaller member
is in $`D`$. Its edge $`e_h`$ is still at $`\{0,h\}`$, since whenever
we move such an edge we add its whole branch to $`D`$. Slide it to
$`\{i,i_{j+1}\}`$, which does exactly that. Finally slide $`e_d`$
to $`\{0,d\}`$. Every edge of length larger than $`d`$ now hangs a
leaf from 0.

The polynomial path to a star follows from the
[descending cycle theorem](#separated-descending-cycles) below.
Thus every token class in **any** component missing the stars has
at least two excedances in each orientation of the label interval.

### How many minima can two excedances force?

Call $`i`$ an excedance if $`\sigma(i)>i`$. Let $E$ be the set of
excedances and $`k=|E|`$. In one token class we can simultaneously
bound the [numbers of positive local minima](local-minima.md#few-local-minima)
on all initial intervals. There is a representative $T$ with

```math
b_m(T)\le |E\cap[1,m]|+
\big|\{x-\sigma(x):x\notin E\}\cap[1,m]\big|,
\qquad b(T)(b(T)+1)\le k(2N-k-1).
```

Choose a representative minimizing the number of parents larger
than their children. A positive local minimum $`v\notin E`$ must
have a child, since otherwise we can point $v$ down. Each such
child $x$ satisfies $`v=x-\sigma(x)`$. This proves the first
inequality. The sum of all positive local minima is at most

```math
\sum_{i\in E}i+\sum_{x\notin E}(x-\sigma(x))
=\sum_{i\in E}\sigma(i)\le k(2N-k-1)/2,
```

which gives the second. In particular the first bound gives a test for the
[local theorem](local-minima.md#counting-minima-in-an-initial-interval)
directly on the permutation.

**Example.** Already for $k=2$ the order $`\sqrt N`$ is sharp.
For infinitely many $N$ there is a token class in which **every**
representative satisfies

```math
b_m(T)\ge \min(\lfloor m/2\rfloor,\ell)-2
\qquad(1\le m\le N),\qquad \ell\sim\sqrt N/4 .
```

One slide changing the permutation, followed by slides within the
new class, suffices to get down to at most two positive minima.

Take a power of two $`\ell\ge4`$. Put $`R=8\ell`$,
$`d=R\ell-2\ell`$ and

```math
y_0=d+1,\qquad y_i=1+R(\ell+i)\quad(1\le i<\ell),
\qquad N=y_{\ell-1}+2,\qquad t=\lfloor N/2\rfloor .
```

Write $`v_i=1+\mathrm{odd}(\ell+i)`$ for $`1\le i<\ell`$, using
the odd part, and $`v_\ell=2`$. This lists the even numbers from
2 to $`2\ell`$ once each, since each odd number in $`[1,2\ell)`$
has exactly one multiple by a power of two in $`[\ell,2\ell)`$.
Set $`z_i=y_i-v_{i+1}`$ for $`0\le i<\ell`$. Use two lists

```math
(1,3,4,\ldots,t,d),\qquad
(2,z_0,y_0,z_1,y_1,\ldots,z_{\ell-1},y_{\ell-1}).
```

Each slot holds the preceding number cyclically. Fix all other
slots. The lists increase and are disjoint since
$`t=R\ell-4\ell+1<z_0<d<y_0`$ and successive $y$'s differ by
at least $R$. The excedances are 1 and 2.

Follow parents from 1. The first step is to $`y_0`$. At each
$`y_i`$ the only option is down to $`v_{i+1}`$, since
$`2y_i-v_{i+1}>N`$. From $`v_i`$ with $`i<\ell`$ we must
iterate $`x\mapsto2x-1`$ until reaching $`y_i`$. Indeed the
intermediate slots, including $`v_i`$, are in $`[4,t]`$ and
carry $`x-1`$, so a downward step would return to 1. Doubling
$`x-1`$ reaches $`R(\ell+i)`$ exactly, and the different odd
parts prevent repetitions. Finally 2 points to $N$. Pointing
all unused slots down now proves feasibility.

Every even label in $`[6,2\ell]`$ points up on that path. No
smaller label can point up to it, since 1 and 2 jump beyond the
interval, 3 can go up only to 4, and the remaining upward
destinations are odd. This proves the lower bound.

In the representative just constructed, $`w=z_0+1`$ is fixed
and points to 0. Slide length $`z_0`$ from $`\{v_1,y_0\}`$ to
$`\{1,w\}`$. This reconnects the branch containing 1 and swaps
the tokens at 1 and $`y_0`$. We can now use the parents
$`1\to w`$, $`2\to N`$, $`y_0\to1`$ and point every other slot
down. These choices form a tree since $w$ points to 0. Thus
$`O(N)`$ slides suffice from any representative, and the
[few minima theorem](local-minima.md#few-local-minima) applies for large $N$.

The [check](../../scripts/graceful-sliding/check_two_excedances.py)
follows every possible parent on the forced path, checks the
change of permutation and verifies the new parent choices for
$`\ell=4,8,\ldots,128`$ (up to $`N=261123`$).

### Computing exact fibre components

There is also a recursion computing the components of an arbitrary
prefix fibre, including those in which some shorter fibres are
disconnected. The state is the word of component names, using the
least label of each component as its name. Two prefixes with the same
word have identical graphs of free position vectors. A choice for the
next edge is legal exactly when its endpoints have different names.
It replaces these names by their minimum. All resulting words admit
completions by descending lengths.

For a word $`w`$ with $`m`$ lengths free, return a function assigning
a component number to every completion. The function is constant
if the fibre is connected, in particular for $`m=1`$. Otherwise store
a branch for each choice of the length-$`m`$ edge, with a map from
the component numbers of that child to those of $`w`$.

1. Take one branch per distinct unordered pair of names at distance
   $`m`$. Parallel positions have identical completions linked by
   a slide. Recursively compute each child's function. Start each
   component of each child in a separate class.
2. For each two branches seek **identical** choices of all the shorter
   positions that work for both. Join the two classes for each common
   completion. These joins are precisely the missing slides of
   length $`m`$. The resulting classes therefore give the required
   component numbers.
3. In this search keep the word for the common edges, leaving out
   the two alternatives of length $`m`$. At each shorter length
   choose a nonloop join distinct from both alternatives, so both
   remain legal. Follow the two child functions and compose their
   maps. Stop a search if every possible answer on both sides already
   belongs to one class. If the alternatives become parallel, the two
   remaining words coincide. Pair up equal component numbers, assigned
   in a deterministic order. If one map has become constant, join
   its value to every value of the other map.

One can often stop after examining just a spanning forest of the
graph of length-$`m`$ joins. In every completed tree the length-$`m`$
edge can slide to a member of this forest. Indeed, the forest path
between its endpoint symbols must cross the cut of the deleted edge.
If all the classes for the selected joins have merged, this proves
connectivity. If they have not, the recursion includes all remaining
joins before reporting any split.

The optional `--compact` calculation switches to graphs on at most
eight symbols, in order of first occurrence. For each remaining
length store only the set of available pairs of symbols. To see why
this suffices even for a common completion, take the graph **before**
either of the two alternative contractions. A shorter choice is a
single pair in this graph. In each child follow the image of that
pair under the corresponding contraction. Any position realizing the
original pair works on both sides. Thus multiplicities can be dropped
even when the two children number their pairs differently. At the
transition from words to small graphs, read the two pair numbers for
each common physical position.

In particular, one may test connectivity with the second-longest edge held at
$`\{0,N-1\}`$. Reflection gives the result for its other position $`\{1,N\}`$.
For $`N\ge3`$ put the edge of length $`N-2`$ at $`\{1,N-1\}`$ in both. This
gives identical words, so some common completion joins the two fibres by a
single slide. [The computation](computation.md#computational-evidence) uses
this stronger test.

## Staircases with a shorter outer interval

We can improve the thick case using the graph version of the
15-puzzle [[16, Theorem 1]][ref]. The point is to find a large
set of labels on which we can permute tokens, even with many
lengths absent from that set.

**Staircase theorem.** *A staircase fibre with $`m`$ free lengths
is connected if one outer interval has at least*

```math
 m-\sqrt m/50
```

*labels.* The earlier bound $`m-1`$ remains useful at small orders.
In particular the improvement over it is unbounded.

Translate and reflect so that the free interval is $`[1,m]`$ and
the root contains 0 and $`[m+1,m+s]`$. Put $`q=m-s`$. We need
only handle $`q\ge2`$ with $`m\ge2500q^2`$. We will bring
$`e_m`$ to $`\{0,m\}`$. This leaves $`m-1`$ free lengths and a
right interval of size $`s+1`$, so induction applies.

### An interval on which to exchange tokens

Call lengths above $`s`$ among the free lengths *long*.
Keep their edges for now and contract their trees, including
the tree containing the root. Every nonroot tree has one outgoing
edge toward the root, of some length $`d\le s`$. If its maximum
label is $`x`$, put this edge at $`\{x,x+d\}`$. These choices
all work together, since the maximum strictly increases until
the root is reached. The [token map argument](#token-maps)
makes the changes by slides.

Use the middle interval

```math
 I=[q,s].
```

A long edge between two free labels misses $`I`$, since the two
labels must be below $`q`$ and above $`s`$, respectively. Any
long edge from $`i\in I`$ goes to the root. We may place it at
$`\{i,i+d\}`$ as well, since $`m<i+d\le m+s`$.

We are now using the parents $`i+d`$ throughout $`I`$, with
arbitrary tokens $`d`$ there. Any permutation of those tokens
gives a tree with everything else unchanged. In fact a path
leaving $`I`$ upwards goes to the root or to a long-edge tree
with maximum above $`s`$, from which it never returns to $`I`$.
Consequently we may use the [two slides](#token-maps) of the
thick case for the following operation on $`I`$.

*Exchange $`d`$ with any larger token at distance $`d`$.*

### Finding two consecutive tokens

At most $`2q-1`$ of all the tokens are outside $`I`$. Thus some
two consecutive tokens $`a,b=a+1`$ in $`[2,4q+1]`$ are present.
In particular $`m\ge100b^2`$.

Here is a way to move a token $`d`$ one step of size $`d`$ in
either direction if there are at least $`d(d+1)/2`$ positions
ahead in the interval. When the destination has a smaller
token $`c`$, move that token one step in the same direction,
recursively. It leaves a strictly larger token in its place.
Repeat until the exchange with $`d`$ is possible. The distance
needed is at most $`d+(d-1)d/2`$, and no position behind the
starting token is used.

Bring $`a`$ into the middle third of $`[1,m]`$ by such steps.
If $`b`$ is outside the middle half, bring it just inside that
half by the same rule. These latter steps stay within $`b^2`$
of the part traversed, so they miss $`a`$.
Now take the tokens $`c<a`$ still in $`I`$ in increasing order.
Walk each left by steps of size $`c`$ until it lies among the
first $`c`$ positions of the remaining interval. Set those
positions aside before proceeding. A token already set aside
needs no move. Each walk can shift either of $`a,b`$ to the right
by at most $`c`$.

Discard the first $`b^2`$ positions of $`I`$ for the moment.
On the remaining interval $`H`$, the tokens $`a,b`$ are the
smallest two and are still far from either end.

### A graph for the puzzle

List the positions in $`H`$ congruent to the position of $`a`$
modulo $`a`$ as $`x_0,x_1,\ldots,x_l`$ in order. Put $`a`$
at $`x_0`$ by successive exchanges. This shifts $`b`$ by
at most $`a`$.

Use $`b`$ as the empty square on a graph on
$`H\setminus\{x_0\}`$. For each pair of positions at distance
$`b`$ we have the following edges of this graph.

- If neither position is listed, use the pair itself.
- If one is $`x_i`$, join the other position to both $`x_i`$
  and $`x_{i+1}`$, whenever the indicated vertices exist.

Both positions cannot be listed since $`a\ge2`$ and $`b=a+1`$.
These puzzle moves can all be performed, returning $`a`$ to
$`x_0`$. For the extra edge to $`x_{i+1}`$, first walk $`a`$
to $`x_l`$, shifting the token at $`x_{i+1}`$ to $`x_i`$.
Make the exchange using $`b`$, then undo the walk.

The graph contains a 2-connected subgraph covering every
position at distance at least $`3b^2`$ from both ends of $`H`$.
To see this, take the consecutive listed vertices $`x_i`$ with
$`i\ge1`$ and $`x_i\pm b\in H`$. Join each to the next by
both two-step paths through $`x_i\pm b`$. Also join each to
the vertex $`b`$ indices later, when both are in the list
just chosen, by steps of size $`b`$ from $`x_i`$ to
$`x_{i+b}=x_i+ab`$. The internal positions on the latter
paths are unlisted by coprimality.

Deleting an unlisted vertex leaves the listed vertices connected
by the two-step paths. Deleting an interior listed vertex leaves
a path jumping over it because there are more than $`b`$ listed
vertices in the chosen range. All other surviving vertices still
reach a listed vertex, proving 2-connectivity. For coverage, start
at any unlisted position in the indicated interior. Stepping by
$`b`$ in both directions reaches the nearest listed positions
within $`ab`$, so this is one of the longer paths above.

This subgraph contains the position of $`b`$, has more than
seven vertices and has vertices of degree at least three.
Wilson's theorem therefore allows every even permutation
of its other tokens, returning $`b`$ to its position. Write
$`P`$ for these other positions. We have

```math
 |P|\ge m-2q-8b^2-1\ge 9m/10.
```

In particular we can specify the positions of any two of the
tokens on $`P`$, correcting parity on two unused positions.
This freedom persists if any token there is replaced by another
larger than $`b`$ while retaining the upward parents on $`I`$
and the same conditions outside.

### Bringing the longest free edge home

Here is a useful move on a long edge of length $`k`$ joining
a free label $`x`$ directly to the root. Suppose $`x\notin P`$.
Find $`y\in P`$ such that $`d=|x-y|`$ is a token on $`P`$ with
$`d>q`$. This is possible since each of the at most $`m/10`$
absent tokens excludes at most two positions, and at most
$`2q`$ more are too close. Put $`d`$ at $`y`$. If necessary,
slide it to $`yx`$, attaching $`y`$ directly to $`x`$.
Slide $`e_k`$ to $`\{y,y+k\}`$ at the root.

Now $`d`$ attaches the former branch of $`x`$ to $`y`$.
Put it in the usual upward position at the maximum of the
long-edge tree just separated from the root. This is possible by
the increasing maxima rule. In detail, $`y`$ had no other long
edge, and all previously nonroot long-edge trees outside $`I`$
keep their outgoing edges. The assignment to long-edge trees
therefore already agrees with the new upward choice, so the token
map argument applies. This move imports $`k`$ into $`P`$ in place
of $`d`$. The freedom on $`P`$ persists.

If $`m`$ is in the long-edge tree at the root, follow its path to
the root. If the last edge has length $`m`$, we can already slide
it to $`\{0,m\}`$ or it is there. Otherwise apply the move just
proved to this last edge. Its free endpoint is outside $`I`$
since $`m\notin I`$ and no internal long edge touches $`I`$.
Now $`m`$ is the maximum of a nonroot long-edge tree.

The edge $`e_m`$ always joins a free label directly to the root.
Import its token into $`P`$ by the same move if necessary. This
does not change the fact that $`m`$ is a nonroot maximum. Let
$`c\le s`$ be its token, so it points to $`m+c`$ in the root.
There are two cases.

1. For $`c\le m/2`$ choose $`y,y+c\in P`$ such that $`d=m-y`$
   is a token on $`P`$. Of the $`m-c`$ candidates, at most
   $`3m/10`$ are excluded. Put tokens $`d,m`$ at $`y,y+c`$,
   respectively. Now $`y`$ points to $`m`$ and $`y+c`$ to the
   root. Slide $`e_c`$ to $`\{y,y+c\}`$. The path from $`m`$
   to the root now uses $`e_m`$.
2. For $`c>m/2`$ choose $`y\in P`$ above $`m/2`$ with $`d=m-y`$
   a token on $`P`$, and put it at $`y`$. Slide $`e_c`$ to
   $`\{y,y+c\}`$, then $`e_d`$ to $`\{m,m+d\}`$. Both new
   upper endpoints are in the root. This exchanges $`d,c`$
   and keeps the upward form, with $`c>b`$. We can now put
   token $`m`$ at $`y`$ using the puzzle again. Slide $`e_d`$
   back to $`\{y,m\}`$.

Either way $`e_m`$ can slide to $`\{0,m\}`$. This proves the
staircase theorem.

## Pulling an end label home

The [staircase induction](#staircases-and-token-classes) asks us to
slide the longest free edge $`e_m`$ to one of its two staircase positions. Here
is a way to do this by slides along a chain of branches. It works directly for
most trees. For all trees it gives a target tree with such a position.

Translate the free labels to $`[1,m]`$. The two outer intervals have
$`L,R\ge1`$ labels, and we treat them as one root. It contains 0 and $`m+1`$.
Take a tree $`T`$ in the fibre where $`e_m`$ is neither $`\{0,m\}`$ nor
$`\{1,m+1\}`$. For a free length $`c`$ let $`F_c`$ be the part of $`T-e_c`$
missing the root, and write

```math
 Q(y)=F_{m-y}\qquad (0\le y\le m-1).
```

If $`Q(y)`$ contains $`m`$ but not $`y`$, then we can slide $`e_{m-y}`$ to
$`\{y,m\}`$. In particular $`m\in Q(0)=F_m`$ gives the position $`\{0,m\}`$ at
once.

A *sequence* consists of labels $`0=y_0,y_1,\ldots,y_n`$ in $`[0,m-1]`$ with
$`y_{i+1}\in Q(y_i)`$ for $`i<n`$ and $`m\in Q(y_n)`$. We call it a *chain* if
the branches $`Q(y_0),\ldots,Q(y_n)`$ are pairwise disjoint.

**Pulling theorem.** *If $`y_0,\ldots,y_n`$ is a chain in $`T`$, then we can
slide $`e_{m-y_i}`$ to $`\{y_i,m\}`$ for $`i=n,n-1,\ldots,0`$, in this order.
The last slide gives $`\{0,m\}`$.*

Suppose that this is done for all indices above $`i`$. Let $`X`$ be the set of
labels outside $`Q(y_i),\ldots,Q(y_n)`$. These branches are disjoint, so $`X`$
is connected and no edge inside $`X`$ has moved. It contains $`y_i`$, which is 0
or in $`Q(y_{i-1})`$. The label $`m`$ lies in $`Q(y_n)`$ and is joined to
$`y_{i+1},\ldots,y_n`$ now, where $`y_{j+1}\in Q(y_j)`$. So the branches
$`Q(y_i),\ldots,Q(y_n)`$ also form a connected set. Only $`e_{m-y_i}`$ joins it
to $`X`$, and $`\{y_i,m\}`$ joins them too.

By reflection we can also pull the label 1 to $`\{1,m+1\}`$.

**Every tree has a sequence.** Otherwise let $`W`$ be the smallest set that
contains 0, and with each label $`y`$ also all labels of $`Q(y)`$. Then
$`m\notin W`$. For $`y\in W`$ the end of $`e_{m-y}`$ in $`Q(y)`$ is a label of
$`W\setminus\{0\}`$. Each free label $`z`$ is such an end for only one length,
that of the first edge on the path from $`z`$ to the root. So this is an
injective map from $`W`$ to $`W\setminus\{0\}`$, which is impossible.

**Every tree has a target.** *Let $`y_0,\ldots,y_n`$ be a shortest sequence in
$`T`$. If we put all edges $`e_{m-y_i}`$ at $`\{y_i,m\}`$ at once, then we get a
tree.*

Put $`y_{n+1}=m`$. Cutting the edges $`e_{m-y_0},\ldots,e_{m-y_n}`$ leaves
$`n+2`$ *pieces*. We claim that the labels $`y_0,\ldots,y_{n+1}`$ are in
different pieces. Let $`i<j`$. If $`i\ge1`$, then $`Q(y_{i-1})`$ contains
$`y_i`$. It does not contain $`y_j`$, since otherwise there is a shorter
sequence. If $`i=0`$, then $`Q(y_{j-1})`$ contains $`y_j`$ but not 0. So the new
edges join each other piece to the one of $`m`$.

Thus $`T`$ differs from a tree with the edge $`\{0,m\}`$ only in edges that end
at $`m`$ there. But the edges cannot always be moved one at a time.

### How the pieces hang together

Let $`P_k`$ be the piece of $`y_k`$ for a shortest sequence. So $`P_0`$ contains
the root. Here is the structure of the tree of pieces.

**Lemma.** *For $`1\le k\le n+1`$ the first edge on the path from $`P_k`$ to the
root is $`e_{m-y_{k-1}}`$. It joins $`P_k`$ to $`P_0`$ or to some $`P_j`$ with
$`j>k`$. Also $`P_1`$ hangs on $`P_0`$.*

Use induction on $`k`$. The branch $`Q(y_{k-1})`$ contains $`y_k`$, but not 0
and no $`y_j`$ with $`j>k`$. So it consists of pieces $`P_j`$ with $`j\le k`$.
The edge $`e_{m-y_{k-1}}`$ is the first edge for one of them. By induction
$`P_1,\ldots,P_{k-1}`$ have other first edges, so this is $`P_k`$. If it hung on
$`P_j`$ with $`1\le j<k`$, then $`Q(y_{j-1})`$ would contain $`y_k`$, and the
sequence would not be shortest. Finally, $`e_m`$ always joins a free label to
the root.

So a shortest sequence is a chain if all pieces hang on $`P_0`$. Since
$`P_{n+1}`$ has to hang on $`P_0`$ as well, this is always true for $`n\le1`$.

**Two slides.** *If some $`y\in F_m`$ is such that $`e_{m-y}`$ is on the path
from $`m`$ to the root, then at most two slides give $`\{0,m\}`$.*

**Hanging a piece on the root.** *Let $`P_k`$ hang on $`P_j`$ with $`j>k\ge1`$.
Suppose that a pair of length $`m-y_{k-1}`$ joins a label of $`P_k`$ to one of
$`P_0`$. Then we can slide $`e_{m-y_{k-1}}`$ there. This keeps all pieces, and
now $`P_k`$ hangs on $`P_0`$. If we can do this for all such $`k`$, then
$`n+1`$ more slides give $`\{0,m\}`$.*

The pulling theorem only needs that the pieces hang on $`P_0`$. For example,
there is such a pair if $`P_k`$ contains $`y_{k-1}+1`$ or $`m-y_{k-1}`$, since
the first of these can be joined to $`m+1`$ and the second one to 0.

### Turning a nested branch

**Turning theorem.** *For $`1\le y<m`$ put $`c=m-y`$, and let $`b`$ be another
free length with*

```math
 F_c\subset F_b,\qquad m\in F_b\setminus F_c,\qquad y\notin F_b .
```

*Suppose that a pair of length $`b`$ joins a label of $`F_c`$ to the outside of
$`F_b`$. Then we can slide $`e_b`$ there and then $`e_c`$ to $`\{y,m\}`$.*

Cutting both edges leaves $`F_c`$, $`F_b\setminus F_c`$ and the rest. At first
both of the others are joined to $`F_b\setminus F_c`$. After the first slide
both are joined to $`F_c`$, and after the second one to the rest, which contains
$`y`$.

Now $`m`$ hangs on $`y`$, as after a slide in the pulling theorem. So suppose
that $`0=y_0,\ldots,y_k=y`$ satisfy $`y_{i+1}\in Q(y_i)`$, where
$`Q(y_0),\ldots,Q(y_{k-1})`$ and $`F_b`$ are pairwise disjoint. Then we can go
on with $`y_{k-1},\ldots,y_0`$ and reach $`\{0,m\}`$. The branch $`F_c`$ stays
behind, and this does not matter.

**Parallelogram.** There is such a pair if the lower end $`x`$ of $`e_c`$ is in
$`F_c`$ and $`b=m-(x+c)`$. Here $`x`$ and $`x+c`$ are joined by length $`c`$,
just as $`y`$ and $`m`$, so

```math
 \{x,y\},\qquad \{x+c,m\}
```

both have length $`b`$. We still need that $`F_b`$ contains $`x+c`$ and $`m`$,
but not $`y`$, and that $`m\notin F_c`$. Then $`F_b`$ also contains $`F_c`$,
which hangs on $`x+c`$. If instead the
upper end $`x+c`$ is in $`F_c=Q(y)`$, then the same length $`b`$ gives nothing
new: it is the usual step of a sequence from $`y`$ to $`x+c`$.

**One nested piece.** *Take a shortest sequence where exactly one piece $`P_k`$
does not hang on $`P_0`$. If a pair of length $`m-y_k`$ joins $`P_k`$ to some
$`P_i`$ with $`i<k`$, then $`n+1`$ slides give $`\{0,m\}`$.*

First slide $`e_{m-y_i}`$ to $`\{y_i,m\}`$ for $`i=n,\ldots,k+1`$ as in the
pulling theorem. Since $`P_k`$ hangs on some $`P_j`$ with $`j>k`$, the pieces
$`P_k,\ldots,P_{n+1}`$ now form one branch. It hangs on $`P_0`$ by
$`e_{m-y_k}`$, and it contains $`Q(y_{k-1})=P_k`$ and $`m`$, but not
$`y_{k-1}`$. So we can use the turning theorem with $`b=m-y_k`$ and
$`y=y_{k-1}`$, and go on with $`y_{k-2},\ldots,y_0`$.

Compare this with hanging $`P_k`$ on the root, which uses a pair of length
$`m-y_{k-1}`$ instead.

### Slides along the paths of the end labels

Call the slide of $`e_c`$ an *end slide* if $`F_c`$ contains 1 or $`m`$, which
means that $`e_c`$ is on the path from one of them to the root. The set $`F_c`$
stays the same in this slide, so an end slide can be undone by an end slide. All
slides in the pulling and turning theorems are end slides. Call a tree *stuck*
if no end slides lead from it to a tree where $`F_m`$ contains 1 or $`m`$. In
such a tree one more slide would give $`\{1,m+1\}`$ or $`\{0,m\}`$.

The *branch at* $`m`$ consists of all labels whose path to the root contains
$`m`$.

**Lemma.** *Among the trees that end slides reach from a stuck tree, take one
with the largest branch at $`m`$. If $`F_c`$ contains $`m`$ and is larger than
this branch, then $`c>R`$ and $`m-c\in F_c`$.*

The tree is stuck, so $`c<m`$. If $`c\le R`$ we could slide $`e_c`$ to
$`\{m,m+c\}`$, and if $`m-c\notin F_c`$ to $`\{m-c,m\}`$. In both cases
$`F_c`$ would become the branch at $`m`$, which is impossible.

By reflection we can also take a tree with the largest branch at 1. Then
$`c>L`$ and $`1+c\in F_c`$ whenever $`F_c`$ contains 1 and is larger than this
branch.

We can also treat both ends at once. Let the *joint branch* $`J`$ be the union
of the branches at 1 and at $`m`$.

**Joint branch lemma.** *Among the trees that end slides reach from a stuck
tree, take one where $`J`$ is largest. Let $`F_c\not\subset J`$. If $`F_c`$
contains 1, then $`c>L`$ and $`1+c\in F_c`$. If $`F_c`$ contains $`m`$, then
$`c>R`$ and $`m-c\in F_c`$.*

By reflection let $`1\in F_c`$, and suppose that one of the two conclusions
fails. Since $`c<m`$, we can slide $`e_c`$ to $`\{1-c,1\}`$ or to
$`\{1,1+c\}`$, and the branch at 1 becomes $`F_c`$. Before this slide, the
branch at $`m`$ was inside $`F_c`$ or disjoint from it, since
$`F_c\not\subset J`$. If it was disjoint, it loses no label. In both cases the
new $`J`$ contains the old one and $`F_c`$, so it is larger.

So an edge above both 1 and $`m`$, and not at one of them, has a length
$`c>\max(L,R)`$, and $`F_c`$ contains all of $`1,1+c,m-c,m`$.

Stuck trees are [rare](#checking-end-slides), and most of them have the same
*main shape*. Some label $`u`$ hangs on the root by length $`m-1`$, and both 1
and $`m`$ hang directly on $`u`$. Let $`L,R<m-1`$. Then 1 and $`m`$ have only
the pair $`\{1,m\}`$ of length $`m-1`$, which is inside the branch. So the
branch keeps hanging on the root by $`u`$ unless it has a further label in
$`[2,R+1]`$ or in $`[m-L,m-1]`$. For $`L=1`$, $`R=3`$ and $`m=9`$ the tree

```math
 \{4,5\},\{8,10\},\{1,4\},\{3,7\},\{4,9\},\{0,6\},\{0,7\},\{4,12\},\{2,11\}
```

has this shape with $`u=4`$. It needs five slides to a tree with a chain, and is
one of the hardest trees that we met. End slides take most of the other stuck
trees to one with the edge $`\{1,m\}`$, or with two short paths from 1 and
$`m`$ to the root that share their last edge. In a few classes 1 and $`m`$ are
always in different branches of the root. Since there are
[so many types](#checking-end-slides), we do not treat them one by one, but look
at the branch $`F_m`$ instead.

Wide outer intervals do not exclude stuck trees. For $`m\le8`$ there are none in
our lists with $`m-2\le L+R\le m+3`$, but for $`m=9`$ there are some with
$`L+R=m-2`$.

### Enlarging the branch of the longest free edge

Now $`e_m`$ stays in its place, and we want to bring 1 or $`m`$ into $`F_m`$ by
slides of the lengths below $`m`$. The number of labels in $`F_m`$ is a good
measure of progress. Two free labels differ by less than $`m`$, so $`F_m`$ is
always a branch of the root. Any other branch $`F_c`$ is inside $`F_m`$ or
disjoint from it. Suppose $`1,m\notin F_m`$.

**Growth.** If $`F_c`$ is disjoint from $`F_m`$ and a pair of length $`c`$ joins
them, then one slide enlarges $`F_m`$ to $`F_m\cup F_c`$.

For the next two lemmas let $`F_b\subset F_m`$, let $`F_c`$ be disjoint from
$`F_m`$, and suppose that a pair of length $`b`$ joins $`F_b`$ to $`F_c`$.

**Exchange lemma.** *If a pair of length $`c`$ joins $`F_b`$ to
$`F_m\setminus F_b`$, then two slides enlarge $`F_m`$ to $`F_m\cup F_c`$.*

Slide $`e_b`$ to the first pair. Now $`F_b`$ hangs on the other branch, so $`c`$
separates $`F_b\cup F_c`$ from the root, while $`F_m`$ has lost $`F_b`$. Then
slide $`e_c`$ to the second pair. This hangs $`F_b\cup F_c`$ on the rest of
$`F_m`$.

**Detour lemma.** *Put $`S=F_b`$ and $`X=F_c`$, and suppose that a pair of
length $`c`$ joins $`S`$ to a label outside $`F_m\cup X`$. Slide $`e_b`$ to a
pair between $`S`$ and $`X`$, and then $`e_c`$ to this pair of length $`c`$. If
now some $`F_d`$ outside $`F_m`$ contains 1 or $`m`$, or more labels than $`S`$,
and a pair of length $`d`$ joins it to $`F_m`$, then a third slide brings 1 or
$`m`$ into $`F_m`$ or makes $`F_m`$ larger than at the beginning.*

After the first slide, $`c`$ separates $`S\cup X`$ from the root. The second
slide moves these labels together, and then $`X`$ hangs on $`S`$. Now $`F_m`$
has lost exactly $`S`$, and the third slide adds $`F_d`$.

We call these three slides a *detour*. The simplest case is $`d=b`$, since
$`F_b=X`$ after the first two slides. So if $`X`$ contains 1 or $`m`$, it is
enough that a pair of length $`b`$ also joins $`X`$ to the labels of $`F_m`$
outside $`S`$.

#### Leaving the main shape

In the [main shape](#slides-along-the-paths-of-the-end-labels) a label $`u`$
hangs on the root by length $`m-1`$, and 1 and $`m`$ hang directly on $`u`$.
Call a label $`z`$ of $`[2,m-1]`$ *exposed* if length $`m-1`$ can join it to the
root, which means that $`z\le R+1`$ or $`z\ge m-L`$. So $`u`$, 2 and $`m-1`$ are
exposed. Put $`u^*=m+1-u`$.

**Theorem.** *Suppose that a tree has the main shape and that
$`u^*\in F_m`$.*

1. *If $`u\le L+1`$ or $`u\ge m-R`$, then three slides bring 1 and $`m`$ into
   $`F_m`$. In particular, this holds if $`L=R`$.*
2. *If some exposed label other than $`u`$ is below 1 or below $`m`$, then two
   slides bring 1 or $`m`$ into $`F_m`$.*

For the first part let $`u\le L+1`$, by reflection. Then $`2-u`$ is a root
label. We slide as follows.

- Length $`u-1`$ from $`\{1,u\}`$ to $`\{2-u,1\}`$. Now 1 hangs on the root.
- Length $`m-1`$ from $`u`$ and the root to $`\{1,m\}`$. Now the branch
  $`F_{u-1}`$ contains 1, $`m`$ and $`u`$.
- Length $`u-1`$ to $`\{u^*,m\}`$.

If $`L=R`$, then $`u`$ satisfies one of the two conditions since it is exposed.

For the second part let the exposed label $`z`$ be below 1. Slide length
$`m-1`$ to $`z`$ and the root. Now the path from $`u`$ to the root goes through
1, so $`F_{u-1}`$ contains $`u`$ and $`m`$. Slide length $`u-1`$ to
$`\{u^*,m\}`$. If $`z`$ is below $`m`$, use length $`m-u`$ and the pair
$`\{1,u^*\}`$ in the same way.

If $`2u-1\in F_m`$, the last slide of the first part can also go to
$`\{u,2u-1\}`$, so then we do not need $`u^*\in F_m`$. By reflection the same is
true for $`u\ge m-R`$ and $`2u-m\in F_m`$.

So if $`u^*\in F_m`$, the first part leaves only the trees where

```math
 L+2\le u\le R+1\qquad\text{or}\qquad m-L\le u\le m-R-1.
```

For these trees we can use the detour lemma with $`c=m-1`$. The labels at
distance $`b`$ from $`u`$, 1 and $`m`$ are $`u\pm b`$, $`1+b`$ and $`m-b`$. So
three slides are enough if $`e_b`$ is inside $`F_m`$ and separates two of these
labels within $`F_m`$, and $`F_b`$ contains an exposed label. For the unit edge
this is very simple.

**Corollary.** *Suppose that a tree has the main shape, and that $`F_m`$
contains 2 and $`m-1`$. If the unit edge is on the path between these two
labels, then three slides bring 1 and $`m`$ into $`F_m`$.*

Indeed $`F_1`$ contains exactly one of 2 and $`m-1`$. Both are exposed, and they
are next to 1 and to $`m`$.

#### Pulling a label inside the branch

We can also use the idea of the [pulling
theorem](#pulling-an-end-label-home) inside $`F_m`$, to bring $`m-1`$ below a
given edge. Put $`q=m-1`$ and suppose that $`q\in F_m`$.

**Lemma.** *Let $`y_1,\ldots,y_n<q`$ be labels of $`F_m`$ and $`c`$ a length
with*

```math
 q\in F_{q-y_1},\qquad y_i\in F_{q-y_{i+1}}\ (1\le i<n),\qquad y_n\in F_c .
```

*Suppose that these $`n+1`$ branches are disjoint and inside $`F_m`$. If we
slide $`e_{q-y_i}`$ to $`\{y_i,q\}`$ for $`i=1,\ldots,n`$, in this order, then
$`F_c`$ becomes the union of these branches, and $`F_m`$ does not change.*

Before the slide with index $`i`$, the first $`i-1`$ branches hang on
$`y_{i-1}`$ by the label $`q`$. So $`F_{q-y_i}`$ is the union of the first
$`i`$ branches. It contains $`q`$, but not $`y_i`$, which is in the next branch.

In the main shape let $`2\in F_m`$ too. If $`c=1`$ and 2 is not below $`e_1`$,
then the corollary applies after these $`n`$ slides. For other $`c`$ it is
enough that $`e_c`$ then separates two of the labels $`1+c`$, $`m-c`$ and
$`u\pm c`$ within $`F_m`$, since $`q`$ is exposed. By reflection we can pull 2
in the same way.

For $`u=3`$ one nested case is easy.

**Proposition.** *Suppose that a tree has the main shape with $`u=3`$, that
$`e_m`$ is at $`\{2,m+2\}`$, and that $`m-1\in F_m`$. Let $`F_1\subset F_m`$
contain a label $`y`$ with $`y+1\in F_m`$, and suppose that
$`m-1\in F_b\subset F_m`$ for $`b=m-1-y`$. Then at most two slides inside
$`F_m`$ lead to an exchange or a detour.*

Here 2 is not in any smaller branch. So if $`m-1\in F_1`$, we can use the
corollary. Otherwise $`F_1`$ is disjoint from $`F_b`$ or inside it.

- If they are disjoint, slide $`e_b`$ to $`\{y,m-1\}`$. Now $`m-1\in F_1`$.
- If $`F_1\subset F_b`$ and $`y+1\in F_b`$, there is an exchange already. Note
  that $`y+1=m-b`$. So a pair of length $`b`$ joins $`F_b`$ to $`m`$, and the
  pair $`\{2,m-1\}`$ of length $`m-3`$ joins $`F_b`$ to the rest of $`F_m`$.
  Since $`m`$ hangs on 3 by this length, we can use the exchange lemma with
  $`c=m-3`$.
- If $`F_1\subset F_b`$ and $`y+1\notin F_b`$, slide $`e_1`$ to
  $`\{y,y+1\}`$. This takes $`y`$ out of $`F_b`$, and $`m-1`$ stays there. Then
  slide $`e_b`$ to $`\{y,m-1\}`$ as in the first case.

The smallest case is $`L=1`$ and $`R=2`$, where $`F_m`$ contains all free labels
but 1, 3, 4 and $`m`$. Then the lengths in $`F_m`$ are 1 and
$`3,\ldots,m-4`$, and $`\{2,m-2\}`$ and $`\{2,m-3\}`$ are always edges, since
there is no other place for their lengths.

**Every tree of this family has a sequence.** *There are labels
$`m-2=y_0,y_1,\ldots,y_n`$ with $`y_{i+1}\in F_{m-1-y_i}`$ for $`i<n`$ and
$`m-1\in F_{m-1-y_n}`$.*

Otherwise let $`W`$ be the smallest set that contains $`m-2`$, and with each
label $`y`$ also $`F_{m-1-y}`$. Apart from $`m-2`$ its labels are in
$`[5,m-4]`$, so all these lengths are in $`F_m`$. Each $`y\in W`$ gives another
label of $`W`$, the end of $`e_{m-1-y}`$ in $`F_{m-1-y}`$. It is never
$`m-2`$. So we get an injective map from $`W`$ to $`W\setminus\{m-2\}`$, which
is impossible.

If these branches are disjoint or $`n\le1`$, then slides inside $`F_m`$ lead to
an exchange or a detour, for every $`m`$. What is left is the case of nested
branches with $`n\ge2`$, just as for the pulling claim. We do not know a proof
for it, but there are [no exceptions](#checking-growth) for $`m\le18`$.

#### Trees without growth

Say that a tree has *no growth* if slides of edges outside $`F_m`$ that keep the
set $`F_m`$ never lead to a growth slide. This is [rare](#checking-growth).

Let $`K`$ be the number of free labels below the smallest label of $`F_m`$ or
above its largest label, whichever is smaller. A pair of free labels of length
$`m-j`$ has its ends in $`[1,j]`$ and $`[m-j+1,m]`$. So the lengths from
$`m-K`$ to $`m-1`$ never give a growth slide. The next length joins 1 to
$`m-K`$ and $`K+1`$ to $`m`$, and one of $`m-K`$ and $`K+1`$ is in $`F_m`$. So
if there is no growth, then $`F_{m-K-1}`$ does not contain both 1 and $`m`$.

If $`2,m-1\in F_m`$ and there is no growth, then $`F_{m-2}`$ contains neither 1
nor $`m`$. So $`e_{m-2}`$ joins another label to the root, and for the main
shape at least four free labels are outside $`F_m`$.

For random trees without growth we nearly always saw the main shape, with
$`u`$ in one of the two ranges left by the theorem, even if
$`u^*\notin F_m`$. Usually $`F_m`$ contains 2 and $`m-1`$. But there are other
shapes too, where $`1,\ldots,K`$ and $`m-K+1,\ldots,m`$ hang on one label
$`u`$, and $`u`$ hangs on the root by length $`m-K`$. Random trees rarely have
them for $`K\ge2`$, but we can [start with such trees](#checking-growth), and
then many have no growth. In yet other trees these labels are in two or more
branches, such as 1, 2, $`m-1`$ and $`m`$ in one and 3 and $`m-2`$ in another.

**Long moves.** Growth slides, exchanges and detours are not always enough. For
$`L=1`$, $`R=5`$ and $`m=21`$ take the tree

```math
\begin{aligned}
 &\{4,5\},\{13,15\},\{9,12\},\{14,18\},\{3,8\},\{2,8\},\{1,8\}, \\ 
 &\{8,16\},\{17,26\},\{4,14\},\{8,19\},\{8,20\},\{8,21\},\{11,25\}, \\ 
 &\{0,15\},\{10,26\},\{9,26\},\{8,26\},\{7,26\},\{6,26\},\{4,25\}.
\end{aligned}
```

Here $`F_m=\{4,5,14,18\}`$ and $`K=3`$. No tree that we reach by keeping the set
$`F_m`$ has one of these moves. But four slides bring 1 and 21 into $`F_m`$.

- Length 10 goes to $`\{8,18\}`$, so 14 and 18 leave $`F_m`$.
- Length 18 goes to $`\{0,18\}`$.
- Length 10 goes to $`\{2,12\}`$.
- Length 3 goes to $`\{1,4\}`$.

### What is left of the staircase induction

**Pulling claim (false).** *From every tree of a staircase fibre where
$`e_m`$ is at neither staircase position, slides of the free lengths
lead to a tree where $`m`$ or, after a reflection, 1 has a chain.*

The [reflected component on 53 vertices](counterexample.md#the-staircase-that-fails)
has $`L=1`$, $`R=2`$, $`m=50`$ and $`F_m=\{2,41\}`$ throughout.
The edge $`e_m=\{2,52\}`$ stays fixed even if we permit slides
of the two longer lengths. Thus a chain cannot occur, by the
pulling theorem. This also refutes the fixed edge and clearing
claims below.

The pulling claim would suffice for the [staircase
induction](#staircases-and-token-classes), since a tree one slide
away from a staircase position has a chain with $`n=0`$. In the
[tests](#checking-chains) more than 90 percent of the trees have a chain,
hanging pieces on the root settles about half of the others, and turning the
only nested piece settles between 22 and 40 percent of the rest. An adversarial
search for $`6\le m\le10`$ met a few trees that need more than four slides to a
chain.

A smallest tree where neither a chain nor these two ways to move a piece work
has $`L=1`$, $`R=2`$ and $`m=5`$, with the edges

```math
 \{3,4\},\{5,7\},\{1,4\},\{0,4\},\{2,7\}.
```

The shortest sequence is $`0,2,1,3`$, and the pieces $`P_1,\ldots,P_4`$ are
$`\{2\},\{1\},\{3,4\},\{5\}`$. Here $`P_2`$ hangs on $`P_3`$, and length 3
joins the label 1 only to 4. No single slide reduces the total depth of this
tree or puts more edges at the root, so such local conditions do not exclude
nested pieces. But sliding the unit edge to $`\{2,3\}`$ gives the chain
$`0,3`$.

The same counterexample rules out the following stronger statement.

**Fixed edge claim (false).** *From every tree of a staircase fibre where
$`e_m`$ is at neither staircase position, slides of the lengths
$`1,\ldots,m-1`$ lead to a tree where $`F_m`$ contains 1 or $`m`$.*

So $`e_m`$ would stay in its place until the last slide. This held for
[every tree that we tested](#checking-end-slides), with at most six slides.
Suppose that $`e_m`$ joins $`a`$ to the root. Then the claim is about forests on
the root and $`[1,m]`$ with one edge of each length below $`m`$, where $`a`$ is
not in the tree of the root. They move by the slides that are possible when
$`a`$ is joined to the root, and we want to bring 1 or $`m`$ into the tree of
$`a`$.

The induction only uses some staircases. Connectivity holds for $`N\le24`$, and
a fibre is [connected](#staircases-and-token-classes) if $`L`$ or $`R`$ is at
least $`m-1`$. Otherwise $`N-m+1=L+R\le2m-4`$. So a proof needs only the
*critical* cases

```math
 L,R\le m-2,\qquad N=L+R+m-1\ge25.
```

They have $`m\ge10`$, and $`m=10`$ only with $`L=R=8`$.
We keep this definition for the computational checks. The
[two shortest edges](#using-the-two-shortest-edges) and the
[one-sided bound](#one-label-on-the-other-side) now leave only

```math
 L+R\le m-3,\qquad L,R\le m-5,\qquad 25\le N\le 2m-4.
```

In particular $`m\ge15`$. At $`L+R=m-3`$ the [detour with length
3](#one-exceptional-label) also gives $`\min(L,R)\le5`$ in a case
left to do, and at $`L+R=m-4`$ we have
[$`\min(L,R)\le9`$ left](#two-exceptional-labels).

**Growth claim for the main shape (open).** *In a critical case let
$`1,m\notin F_m`$, and suppose that the tree has the main shape. Then slides of
the lengths $`1,\ldots,m-1`$ that do not change the set $`F_m`$ lead to a tree
with a growth slide, an exchange or a detour.*

Growth slides and exchanges
[enlarge](#enlarging-the-branch-of-the-longest-free-edge) the branch $`F_m`$,
and a detour does this too or brings in 1 or $`m`$. So each move is real
progress toward the fixed edge claim. In the [tests](#checking-growth) there was
no exception in a critical case, even when we looked for trees with few moves.
Outside of the critical cases there are a few, with $`m=10`$ and $`m=15`$.

We cannot drop the condition on the shape, as the [tree with long
moves](#trees-without-growth) has $`N=26`$ and is critical. For the other shapes
the earlier tests always found a way to grow with a few more
slides. The example with $`m=50`$ lies outside the main shape,
since 1 hangs on 3 and 50 hangs on 47.

#### Smaller outer intervals

There is another way to use induction. The label $`m+R`$ belongs to the root.
If $`R\ge2`$, then the trees without an edge at $`m+R`$ are the trees of the
fibre with $`R-1`$ instead of $`R`$. In the same way, if $`L\ge2`$ we can omit
the label $`1-L`$. Call $`m+R`$ *extreme* if $`R\ge2`$, and $`1-L`$ if
$`L\ge2`$.

**Lemma.** *Suppose that all staircase fibres with a smaller $`m`$ are
connected, and also those with the same $`m`$ and a smaller $`L+R`$. Then all
trees with $`e_m`$ at a staircase position, and all trees without an edge at
some extreme label, are in one component.*

The trees with $`e_m`$ at a staircase position are connected by the staircase
induction. The trees without an edge at a given extreme label form a connected
fibre, and some of them contain $`\{0,m\}`$.

So to prove that **all** staircase fibres are connected, we only need to reach
one of these trees from each tree. Let $`R\ge2`$. We can try to remove the edges
at $`m+R`$ one after the other.

**Clearing claim (false).** *Let $`R\ge2`$. From each tree of a staircase fibre,
slides that never add an edge at $`m+R`$ lead to a tree with no edge at
$`m+R`$, or with $`e_m`$ at a staircase position.*

This fails for the component above since $`\{2,52\}`$ stays put.
It would have proved the conjecture by induction on $`m`$ and on
$`L+R`$. For $`L=R=1`$ the edge $`e_m`$ has only the two staircase positions.
For $`L+R\ge3`$ we can assume $`R\ge2`$ by reflection, and then the claim and
the lemma show that the fibre is connected.

The claim held in the [earlier tests](#checking-clearing-and-hooks). The
next lemma says what an exception looks like.

**Lemma.** *Put $`z=m+R`$, and suppose that from some tree such slides never
remove an edge from $`z`$. Let $`e_c`$ be at $`z`$.*

1. *$`F_c`$ is a union of residue classes modulo $`c`$ of the interval
   $`[1-L,z-1]`$. One of them is the class of $`z`$.*
2. *$`c\ge\max(L+1,R)`$, and the residue of $`z`$ modulo $`c`$ is between 1 and
   $`c-L`$.*
3. *If $`e_d`$ with $`d\ne c`$ is also at $`z`$, then the least common multiple
   of $`c`$ and $`d`$ is at least $`z`$.*
4. *If $`L+R\ge m+1`$, then $`c<m`$.*

The edge $`e_c`$ cannot slide to a pair in $`[1-L,z-1]`$. So each pair of length
$`c`$ in this interval is inside $`F_c`$ or outside of it, and $`F_c`$ contains
$`z-c`$. This gives the first part. All labels in $`F_c`$ are free. So
$`z-c\le m`$, and no label of $`[1-L,0]`$ is congruent to $`z`$. This gives the
second part, since these are $`L`$ consecutive labels. In the third part
$`F_c`$ and $`F_d`$ are different branches of the root, so they are disjoint. If
the least common multiple $`k`$ is less than $`z`$, then $`z-k`$ is a free label
in both of them. If $`c=m`$, then $`R`$ is in $`F_m`$, and $`R-m`$ is in the
same residue class. So $`R-m<1-L`$, which gives the last part.

So the edges at $`z`$ are rigid in an exception. Their lengths form a fixed set,
and the other edges slide without using $`z`$.

**The case $`L=1`$ and $`R=2`$.** Here $`e_m`$ is at $`\{2,m+2\}`$ or at a
staircase position. In the tests we could always remove all other edges from
$`m+2`$. Then we can delete this label. What is left is a forest on $`[0,m+1]`$
with one edge of each length $`1,\ldots,m-1`$ and three trees, which contain 0,
2 and $`m+1`$. Slides have to keep these three labels in different trees, and we
want to bring 1 or $`m`$ into the tree of 2. If the clearing claim holds for
$`L+R\ge4`$, then only the case $`L=1`$ and $`R=2`$ is left.

#### Wide staircases

Call a staircase *wide* if $`L+R\ge m-2`$. Then length $`m-1`$ can join
every label of $`[2,m-1]`$ to the root. We prove
[connectivity](#using-the-two-shortest-edges) below. For wide staircases
alone the stronger fixed edge claim is open. In all tests there was
[no tree without growth](#checking-growth) in this case.

We can reduce this to a local statement. For the induction we need a more
general situation, where we forget the edges in $`F_m`$.

**Systems.** Divide $`[1,m]`$ into two nonempty sets $`U`$ and $`Y`$, where
$`Y`$ does not contain both 1 and $`m`$. Let $`C`$ be a set of $`|U|`$ lengths
below $`m`$. We look at the trees on the root and $`U`$ with one edge of each
length in $`C`$, and at their slides. Say that such a tree

- *grows* if for some $`c\in C`$ a pair of length $`c`$ joins $`F_c`$ to
  $`Y`$,
- has a *hook* if for some $`c\in C`$ a pair of length $`c`$ joins $`F_c`$ to
  the root, where $`m\in U`$ and $`m-c\in Y`$, or $`1\in U`$ and $`1+c\in Y`$.

For a tree with $`1,m\notin F_m`$ we take $`Y=F_m`$ and the lengths $`C`$ of the
edges outside $`F_m`$. Then the tree grows if it has a growth slide.

**Theorem.** *Fix $`L`$, $`R`$ and $`m`$. Suppose that in every system, slides
lead from every tree to one that grows or has a hook. Then in every system,
slides lead from every tree to one that grows.*

We use induction on $`|U|`$. By reflection let the hook have $`m\in U`$ and
$`y=m-c\in Y`$. Slide $`e_c`$ to the root, and put $`G=F_c`$. If $`m\in G`$,
then the pair $`\{y,m\}`$ shows that the tree grows. Otherwise remove $`G`$ and
$`e_c`$. The rest of the tree belongs to the system with $`U\setminus G`$,
$`Y\cup G`$ and the other lengths, and $`m\notin Y\cup G`$. By induction,
slides of these lengths lead to a tree where a pair of some length $`f`$ joins
$`F_f`$ to $`Y\cup G`$. They are also slides of the whole tree, since $`G`$
hangs on the root and is never below another edge. If the pair leads to $`Y`$,
we are done. Otherwise slide $`e_f`$ to this pair. Now $`F_c`$ has become
larger, and it still hangs on the root. So we can repeat this until $`m`$ is in
$`F_c`$.

**Hook claim (open).** *If $`L+R\ge m-2`$, then in every system, slides lead
from every tree to one that grows or has a hook.*

There is always a suitable length. If $`m\in U`$, then only $`|Y|-1`$ lengths
below $`m`$ are not in $`C`$, so $`m-y\in C`$ for some $`y\in Y`$. If such a
length $`c`$ satisfies $`m/2\le c\le\min(L,R)`$, then it can join every free
label to the root, so there is a hook at once. Nearly all trees have a hook or
grow already, and [three slides](#checking-clearing-and-hooks) were always
enough.

The bound on $`L+R`$ has a simple reason.

**Lemma.** *Let $`L+R\ge m-2`$, and let $`y'<y`$ be free labels with
$`y+y'\le m`$. Then length $`m-y'`$ can join $`y`$ to the root.*

If $`y\le y'+R`$, then the other end is $`y+m-y'\in[m+1,m+R]`$. Otherwise
$`y\ge y'+R+1`$. Then the other end is $`y+y'-m\le0`$, and it is at least
$`2y'+R+1-m\ge R+3-m\ge1-L`$.

For $`L+R=m-3`$ this fails for just one pair, $`y'=1`$ and $`y=R+2`$. But this
is enough to break the hook claim whenever $`L\ne R`$. Let $`U=\{1,L+2,m\}`$ and
$`C=\{L+1,R+1,m-1\}`$. Then 1 and $`m`$ can hang on $`L+2`$ by the lengths
$`L+1`$ and $`R+1`$, and $`L+2`$ on the root by length $`m-1`$. This tree does
not grow, and it has no slides, since $`-L`$ and $`m+R+1`$ are just outside of
the root.

#### Systems with root labels

We can also allow that some free labels belong to the root. This more general
claim is easier to use in an induction.

Divide $`[1,m]`$ into $`U`$, $`X`$ and $`Y`$, where $`m\in U`$. The labels in
$`X`$ belong to the root. Let $`C`$ be a set of $`|U|`$ lengths below $`m`$ such
that $`m-c\notin X`$ for all $`c\in C`$. Trees, slides and growth are defined as
before. A length $`c\in C`$ is *suitable* if $`m-c\in Y`$.

The labels $`m-c`$ with $`c\in C`$ are in $`U\cup Y`$ but are not $`m`$. So at
least one length is suitable.

**Claim (open).** *Let $`L+R\ge m-2`$. In every system with root labels, slides
lead from every tree to one that grows.*

With $`X=\emptyset`$ and by reflection, this would give all that we need for
wide staircases. We know [no exception](#checking-systems). If $`m`$ is a child
of the root, then we know no exception for any $`L`$ and $`R`$. In this case the
claim is reduced to [one step](#bad-lengths).

**Lemma (least counterexample).** *Fix $`L`$, $`R`$ and $`m`$. Among all systems
where some tree does not lead to growth, take one with the least $`|U|`$. In all
trees that we can reach from this tree:*

1. *No edge at the root has a suitable length.*
2. *If $`v\ne m`$ is a child of the root, then $`m-v`$ is the length of some
   other edge, not the one between $`v`$ and the root.*
3. *If $`y=m-c`$ is in $`F_c`$, then length $`c`$ cannot join $`y`$ to the
   root.*

For the first part, suppose that $`e_d`$ is at the root and $`d`$ is suitable.
Then $`m\notin F_d`$, since otherwise the tree grows. As in the theorem on hooks
we remove $`e_d`$ and $`F_d`$, and add $`F_d`$ to $`Y`$. This system is smaller.
So we can enlarge $`F_d`$ until it contains $`m`$, or the tree grows before.

In the second part let $`e_f`$ join $`v`$ to the root. If $`m-v`$ is not the
length of another edge, then we can move $`v`$ to $`X`$ and remove $`f`$ from
$`C`$. The sets $`F_c`$ of the other lengths stay the same. So the smaller
system gives slides to growth in the larger one. In the third part, slide
$`e_c`$ to this pair. Then $`y`$ is a child of the root by length $`c=m-y`$,
which contradicts the second part.

#### Pruning a branch

Keep an edge fixed and let $`v`$ be its end away from the root. We may change
edges below $`v`$, including sliding them out of its branch. In a system with
root labels, stop if we find a pair giving growth. We can also use the
following result in the original staircase, without a set $`Y`$.

**Pruning theorem.** *Let $`L+R\ge m-2`$. If the branch at $`v`$ cannot be
made smaller by these moves, and they never give growth, then it is a star
at $`v`$. All its leaves are on the same side of $`v`$. For a leaf $`x`$ the
label $`2x-v`$ lies outside $`[1-L,m+R]`$.*

**Proof.** Write $`S`$ for the branch, including $`v`$. After any internal
slides, for any edge of length $`d`$ in it and any label $`x`$ below that
edge, both $`x\pm d`$ belong to $`S`$ whenever in range. Otherwise we have a
slide out or growth.

First, $`S`$ misses the labels $`v-t`$ for $`1\le t\le L`$ and $`v+t`$ for
$`1\le t\le R`$. For the latter assertion maximize the sum of the lower
endpoints inside $`S`$. If $`v+t\in S`$, take the first edge $`vu`$ toward it.
Translating by $`t`$ keeps both ends in range. Thus $`u+t`$ too is below
$`vu`$, since otherwise we could slide to the translate, or have growth.
Repeat with $`u`$ in place of $`v`$, an impossible descent. Reflect for the
other assertion.

If there were labels on both sides we would have $`m-1\ge L+R+2`$. So by
reflection take $`v=\min S`$. Now minimize the sum of lower endpoints.
For any $`x\in S\setminus\{v\}`$ and any internal length $`d`$,

```math
 x-d\ge v+R+1-(m-v)\ge 1-L .
```

We claim that each vertex is the least label in its subtree. This holds
at $`v`$. If it holds at $`u`$ and $`w`$ is a child of $`u`$, put $`d=w-u>0`$.
Any $`x<w`$ below $`uw`$ has $`x-d<u`$, outside the subtree at $`u`$. Sliding
to $`\{x-d,x\}`$ lowers the sum, a contradiction.

Take the least label $`x`$ that is neither $`v`$ nor a child of $`v`$, if one
exists. Its parent is a child $`v+h`$ of $`v`$. Hence $`x-h\in S`$, and this
is another child of $`v`$. But $`\{v,x-h\}`$ repeats the length of
$`\{v+h,x\}`$. Thus we have a star.

For a leaf $`x=v+h`$ suppose $`v+2h`$ is in range. Then it too is a leaf.
Since $`h>R`$ and $`v+2h\le m`$, we have $`h\le m-1-h\le L`$. Hang $`x`$
on $`v+2h`$ instead of $`v`$. Now $`x-2h=v-h`$ is in range and outside
$`S`$, contrary to the condition for length $`2h`$. Finally every internal
length exceeds $`(m-v)/2`$, so no two leaves can realize any of them.
The star was the only possible tree on $`S`$ with these lengths. This proves
the theorem for the original tree as well.

**Corollary.** *If every internal length is at most $`\min(L,R)`$, we can make
$`v`$ a leaf or find growth. For $`v=1`$ and $`v=m`$ it is enough that they are
at most $`m/2`$.* Indeed, apply the theorem at a smallest reachable branch. All
its internal lengths were in the original branch. By reflection let
$`v=\min S`$. A leaf $`v+h`$ has $`h>R`$ and $`v+2h>m+R`$, and for $`v=1`$ this
gives $`2h\ge m+R`$.

For other $`v`$ the bound $`m/2`$ is not enough. Let $`m=5`$, $`L=1`$ and
$`R=2`$. If 1 hangs on 3 by length 2, then it has no other place to go.

#### Moving a branch by its own length

Here use the original free interval $`[1,m]`$. The main argument will
use only lengths below $`m`$, with one or more free labels contracted
to the root. The labels not contracted are called active. The argument
also works with a set $`Y`$ as in a system, stopping if we find growth.

**Gap lemma.** *Suppose a connected set $`A`$ in a branch includes its
vertex nearest the root. Keep the attachment of the branch and the edges
in $`A`$ fixed. Minimize the branch by slides below its attachment, then
maximize the sum of the lower endpoints inside it. If $`z`$ is still in
the branch but outside $`A`$, and $`a`$ is the first label of $`A`$ on its
path toward the root, then $`z-a`$ is not in $`[1,R]`$. Minimizing the
sum instead rules out $`a-z`$ in $`[1,L]`$.*

Here and below minimizing a branch means minimizing its number of labels.
This is the translation argument in the [pruning
theorem](#pruning-a-branch). For $`t=z-a`$ translate the first edge from
$`a`$ toward $`z`$ by $`t`$. The other translated end must be below the
edge, or we can slide to the translate. Repeat in that smaller branch,
which is disjoint from $`A`$. In particular, when all the differences
$`z-a`$ for $`a\in A`$ are in $`[1,R]`$, we can get $`z`$ out of the
branch. Reflect for the last assertion.

**Moving lemma.** *Assume $`L+R\ge m-2`$. Suppose $`x\in F_c`$ and
$`y=x-c`$ is active. If $`R\ge2c`$, slides can bring $`y`$ into
$`F_c`$. For $`y=x+c`$ the condition is $`L\ge2c`$. In a system the
alternative is growth.*

If $`y`$ is outside $`F_c`$, put $`e_c`$ at $`\{y,x\}`$. The slides
from here on need only the branch at $`y`$ and its edge to its parent.
We give a slightly more general argument for later use. Suppose the path
from a vertex $`u`$ to $`x`$ runs away from the root and ends in $`e_c`$.
Write $`A`$ for its labels, $`e_k`$ for the parent edge of $`u`$ and
$`S=F_k`$. Suppose

```math
 1\le x+c-a\le R\qquad(a\in A).
```

This holds for $`u=y`$ in the lemma. By the gap lemma we can arrange
that $`w=x+c`$ is outside $`S`$ while keeping this path and $`e_k`$
fixed. Prune at $`x`$ with $`e_c`$ fixed. This cannot add anything to
$`S`$. Now $`B=F_c`$ is a star at $`x`$. At least one of $`x\pm k`$
is in range, since $`2k\le2m-2\le m+L+R`$. Such a label $`t`$ is not
in $`B`$, since a star edge to it would repeat length $`k`$.

- If $`t`$ is outside $`S`$, slide $`e_k`$ to $`\{x,t\}`$.
- If $`t\in S\setminus B`$, first slide $`e_c`$ to $`\{x,w\}`$,
  then $`e_k`$ to $`\{x,t\}`$.

Indeed, cutting both edges gives the three parts $`B`$,
$`S\setminus B`$ and the outside. In the first case the new branch
of $`e_c`$ is $`S\setminus B`$, and in the second it is $`S`$.
In particular both contain $`u`$.

**Consequence.** *In a wide system without extra root labels, if
$`L,R\ge2`$ and $`1\in C`$, slides lead to growth.* From any label
below the unit edge we can proceed one step at a time to the first label
of $`Y`$ in either direction in which there is one. At the last step
there is a growth pair.

#### Periods on a path to the root

Here is a necessary condition for a step of the moving lemma to fail
when the width hypothesis is dropped. Use the original interval, allowing
extra contracted labels. Put $`I=[1-L,n]`$, where $`n=m+R`$. Call $`k`$
a period of $`B`$ if every pair of length $`k`$ in $`I`$ has both ends
in $`B`$ or neither. We include periods too large to occur inside $`B`$.

**Path lemma.** *Suppose $`R\ge2c`$ and $`x\in F_c`$ but slides cannot
bring the active label $`y=x-c`$ into $`F_c`$. We can arrange the following
by slides, writing $`B=F_c`$.*

1. *The edge $`e_c`$ hangs $`x`$ on $`y`$. Write the path from $`y`$ to
   the root as $`u_0=y,u_1,\ldots,u_s`$, using the actual label of the
   root at the last edge.*
2. *Every length on this path is a period of $`B`$. For $`i<s`$ we have
   $`u_i+c\in B`$ and $`u_i+2c`$ outside the branch at $`u_i`$.
   At the root, either $`u_s+c\in B`$ or $`u_s>n-c`$.*
3. *We may further prune $`B`$ at $`x`$, keeping these conclusions.*

**Proof.** Put $`e_c`$ at $`\{y,x\}`$ and maximize the sum of the other
positions with this edge fixed. The orientation at $`x`$ cannot reverse.
None of $`x+1,\ldots,x+R`$ is in $`B`$, by the translation argument
of the gap lemma inside $`B`$. Thus even $`e_c`$ cannot slide to its
translate by $`2c`$, since $`x+c,x+2c`$ are both outside $`B`$.
Applying the argument now at every active label $`u`$ shows that $`u+2c`$
is outside the branch at $`u`$.

Suppose $`u=u_i`$ for $`i<s`$ and we know $`u+c\in B`$, as we do at
$`y`$. Let $`k`$ be the length to $`u_{i+1}`$ and $`S=F_k`$. Removing
$`e_k,e_c`$ gives three parts. From $`u+c`$ we have contacts of length
$`c`$ to both other parts, to $`u`$ in $`S\setminus B`$ and to
$`u+2c`$ outside $`S`$. If there is any length-$`k`$ pair from $`B`$
to either part, put $`e_c`$ at the contact to the opposite part and
slide $`e_k`$ to that pair. Now $`y\in F_c`$, a contradiction.
Thus $`k`$ is a period. It gives $`u_{i+1}+c\in B`$ whenever this label
is in range, completing the induction.

Finally, slides within $`B`$, including slides taking pieces out of
$`B`$, keep the path and cannot bring a label into any of its branches
from outside. Thus we retain the exclusions at distance $`2c`$ and
can repeat the induction after every such slide.

**The least possible unit label.** Contract $`e_m=\{v,v+m\}`$, and
assume $`R\ge2`$. Let $`x`$ be the least label that can occur in
$`F_1`$. Suppose $`x>v+1`$, so we cannot attach the unit edge at
$`v`$ from the right. Apply the path lemma with $`c=1`$. The last
label of the path has to be $`n`$, since no root label has its
successor in $`B`$. Thus adding one to the path gives a path from
$`x`$ to $`n+1`$ by distinct periods, staying in $`B`$ until its last
step.

Write $`a=x+L-1`$ and $`g=n-\max B`$. Then $`g\ge a`$. Indeed,
translate the shifted path back by any $`t\in[1,a]`$. All its labels
are now in range, so $`x-t\notin B`$ gives $`n+1-t\notin B`$. We may
use $`B`$ after pruning. Thus every other member is at least $`x+g+1`$
by the gap argument, since all translates by $`1,\ldots,g`$ stay in
range for edges in $`B`$.

If the path has just one edge, it is $`\{x-1,n\}`$. In particular
$`x\ge R+2`$ since its length is at most $`m-1`$. For two edges, put
$`M=n+1-x`$. Their lengths $`k,h`$ sum to $`M`$. Then the word of
membership in $`B`$ on $`[x,n]`$ is a repetition of a block of size
$`p=\gcd(k,h)`$. In fact adding $`k`$ cyclically preserves the word,
using period $`h`$ where we wrap around. There must be at least two
members per block. Otherwise all $`|B|-1`$ possible positive differences
would be needed in its tree, including $`k`$. The first two members are
at least $`g+1`$ apart and the last $`g`$ positions of the block are
empty. Hence $`p\ge2g+2`$. The lengths are distinct, so $`M\ge3p`$.

#### Using the two shortest edges

**Theorem.** *All wide staircase fibres are connected.*

We need only reach either staircase position. Induction on $`m`$ then
works since $`L+R\ge m-2`$ is preserved. First let $`L,R\ge4`$.
By reflection we can start
with $`e_m=\{v,v+m\}`$ for $`1\le v\le R`$. Take the least such
$`v`$ reachable by slides. Suppose $`v>1`$ and neither staircase position
is reachable. Contract this edge, making $`v`$ a root label. In this
proof $`F_c`$ for $`c<m`$ is unchanged by this contraction.

**The unit edge.** No label to the left of $`v`$ can be below the unit
edge. Otherwise use the moving lemma to bring $`v-1`$ below it, and put
the unit edge at $`\{v-1,v\}`$. Now $`e_m`$ can move from $`v`$ to
$`v-1`$, contrary to our choice. Thus we can work entirely to the right
of $`v`$ to bring $`v+1`$ below the unit edge. Put it at $`\{v,v+1\}`$
and contract it too.

**Length two.** If any label left of $`v`$ is below $`e_2`$, bring
$`v-1`$ or $`v-2`$ below it by steps of two, according to parity. In
the first case put $`e_2`$ at $`\{v-1,v+1\}`$. This puts $`v-1`$ below
the unit edge. In the second put $`e_2`$ at $`\{v-2,v\}`$, allowing
$`e_m`$ to move to $`v-2`$. Both are impossible.

So from the right we can bring $`v+2`$ or $`v+3`$ below $`e_2`$. Undo
the unit contraction. For brevity write $`a=v-1`$, $`b=v+1`$,
$`p=v+2`$, $`q=v+3`$. We will make the path

```math
 a\ \xrightarrow{2}\ b\ \xrightarrow{1}\ p
```

run away from the root. This finishes the proof by the path version of
the moving lemma, since $`q-a=4`$, $`q-b=2`$ and $`q-p=1`$. It would
bring $`a`$ below the unit edge.

**If we reached $`p`$.** Put $`e_2`$ at $`\{v,p\}`$, the unit edge
at $`\{p,b\}`$ and then $`e_2`$ at $`\{a,b\}`$. Indeed $`a`$ started
outside both branches, and $`b`$ hangs below $`p`$ after the second
slide. This gives the desired path.

**If we reached $`q`$.** Put $`e_2`$ at $`\{b,q\}`$, so that the path
from $`v`$ starts $`v,b,q`$. Apply the gap lemma to the branch at $`b`$
with $`A=\{b,q\}`$, maximizing the sum. If $`p`$ is still in the
branch then it must be below $`q`$, since $`p-b=1`$. This is the
previous case. Otherwise prune at $`p`$ to get $`a`$ out of its branch
if necessary, using $`p-a=3\le L`$. This does not move either short
edge, and $`a`$ cannot enter the unit branch.

Now move the unit edge to $`\{p,q\}`$, and $`e_2`$ to $`\{a,b\}`$.
The first slide hangs $`q`$ on $`p`$ and $`b`$ on $`q`$. The second
hangs $`b`$ on $`a`$ outside the branch at $`p`$. Use the moving lemma
from $`q`$ to $`p`$ on the unit edge. It leaves $`e_2`$ fixed since
that edge is neither in the branch at $`p`$ nor its parent edge. Now
$`a`$ is outside the unit branch, so $`b`$ is too. Put the unit edge
at $`\{b,p\}`$ to get the desired path.

#### Short sides in a wide staircase

We finish the proof of the theorem. The [one-sided
bound](#one-label-on-the-other-side) below covers
$`\max(L,R)\ge m-4`$, independently of this argument. This leaves only
the case where the smaller side is 3 and the larger is $`m-5`$, with
$`m\ge8`$. Keep the notation of the proof. The unit steps and the
argument for $`q`$ still work, since both sides have at least three
labels. We check the steps of two and the last use of the path.

**Steps of two.** With $`v,b`$ contracted, the parent length $`k`$ in
the moving lemma is at least 3. Consider a step to the left from
$`x`$ to $`y=x-2`$ when $`R=3`$. The step to the right when $`L=3`$
is its reflection. After putting $`e_2`$ at $`\{x,y\}`$, minimize
$`S=F_k`$ with this edge fixed. We claim that either the step works
or we can bring some label strictly below $`y`$ into $`F_2`$.

If $`x+2`$ is outside $`S`$, the proof of the moving lemma works.
Otherwise $`x\le m-2`$. Put $`t=x-k<y`$. If $`t<1-L=6-m`$ then
$`x\le4`$ and $`x+k>m`$ since $`x\ge3`$. The latter label is in range
by width and gives the slide of $`e_k`$ straight to the root. If
$`t`$ is in range but outside $`S`$, slide $`e_k`$ to $`\{x,t\}`$.
Otherwise

```math
 1\le y-t=k-2\le x-3\le m-5=L .
```

Minimize the sum in the gap lemma. The path from $`t`$ cannot reach
$`y`$ first, so $`t`$ is below $`x`$ as claimed.

For $`R=3`$, we have $`v\le3`$. Any label to its left in $`F_2`$
works at once. On the right, the claim lets us decrease the label until
we get $`p`$ or $`q`$ or pass to the left. For $`L=3`$, $`R\ge4`$,
we can use the original steps on the right. On the left the reflected
claim lets us increase the label until we get $`v-2`$ or $`v-1`$ or
pass to the right.

**The last path.** It remains to check the path $`a,b,p`$ for
$`R=3`$. Thus $`a\le2`$ and $`p=a+3`$. Let $`e_k`$ be the parent edge
at $`a`$ and minimize $`S=F_k`$ keeping the path and $`e_k`$ fixed.
Then $`a=\min S`$. Indeed the only possible smaller label is 1 when
$`a=2`$. It cannot be below $`p`$, by the unit edge argument, and
the gap lemma with the sum minimized excludes paths first meeting
$`a`$ or $`b`$.

If $`k\ge4`$, then $`p-k<a`$. If in range this gives the desired
slide of $`e_k`$ through $`p`$. Otherwise $`p+k`$ is in range and
above $`m`$ as in the steps of two. So let $`k=3`$. We need only
show that $`q=a+4`$ is outside $`S`$ to apply the last two slides
of the moving lemma with $`t=p-k=a`$.

Suppose $`q\in S`$ and minimize the sum. Every label larger than
$`q`$ exceeds it by at most $`m-5=L`$, so none can be its parent by
the translation argument. The only possible parent is $`a`$, since
$`v`$ is contracted and lengths 1 through 3 are taken. Therefore
$`e_4=\{a,q\}`$. The label $`z=q+4\le10\le m+R`$ belongs to
$`S`$, or we could shrink $`S`$ by moving $`e_4`$. Prune at $`q`$
to get $`z`$ out of $`F_4`$, keeping it in $`S`$ by minimality.
Slide $`e_4`$ to $`\{q,z\}`$. The parent edge of $`z`$ has some
length $`j\ge5`$. But now

```math
 1-L=6-m\le q-j\le a-1 .
```

Moving that edge to $`\{q-j,q\}`$ shrinks $`S`$, a contradiction.

#### One exceptional label

**Theorem.** *Every staircase fibre with $`L+R=m-3`$ and $`L,R\ge6`$
is connected.*

Put $`h=m-1`$ and $`s=R+2`$. Of the lengths below $`m`$, every one
can be used at every free label, with one exception. Neither of
$`s\pm h`$ is in range. Length $`h`$ can join every other interior
label to the root, and its only pair of free labels is $`\{1,m\}`$.

We adapt the proof with the [two shortest
edges](#using-the-two-shortest-edges). Once we reach a staircase
position we are in a wide staircase, so that proof supplies the
induction step. To deal with the exception we will also use length 3.

**The moving lemma with one exception.** We may use the
[moving lemma](#moving-a-branch-by-its-own-length), including its path
version, unless the label $`x`$ at the end of the path is $`s`$ and
the parent length $`k`$ is $`h`$. The proof works for a connected set
$`A`$ in place of the path, with $`x`$ a leaf in it and $`e_c`$ the
edge to that leaf. As before the whole set $`A`$ must be within the
stated distance of $`x+c`$, or of $`x-c`$ after reflection. Then
$`A\setminus\{x\}`$ comes below $`e_c`$.

We need only check the pruning at $`x`$. We can use *any* length-$`k`$
pair from the remaining $`B=F_c`$ to its exterior in the two slides
of the moving lemma. Suppose there is none, though $`x`$ has a neighbor
at distance $`k`$. In particular $`k>\max(L,R)`$ by the gap at $`x`$.

- If $`B`$ has labels on both sides of $`x`$, the gap forces
  $`x=L+2`$ and $`B=\{1,x,m\}`$. A neighbor of $`x`$ in this set
  at distance $`k`$ would require $`k=L+1`$ or $`k=R+1`$.
  Since the edge of length $`k`$ is already used outside, the two other
  edges of the triangle must be present. In particular $`e_h`$ is
  present. The endpoint below $`e_h`$ can attach to $`x`$ by length
  $`k`$. For the length of the other edge it too must have its
  neighbor in $`B`$, by minimality of $`B`$. This is impossible since
  the two distances to $`x`$ would then be equal.
- Otherwise reflect to take $`x=\min B`$. For $`x\ge2`$ the proof
  of the pruning theorem through the star conclusion still works,
  since $`2x+R+1-m\ge1-L`$. For $`x=1`$, every other label is
  at least $`s`$, and $`s-(m-2)=1-L`$. Thus only $`e_h`$ needs
  checking. If present it goes from 1 to $`m`$, and only $`s`$ can
  be below $`m`$, since all other interior labels can hang on the
  root by length $`h`$. But $`m-k`$ must be in $`B`$, so
  $`m-k\ge s`$ and $`k=L+1`$. Hence $`s`$ cannot hang from $`m`$,
  since this would use length $`k`$. So $`m`$ is a leaf, and the same
  proof gives a star. This contradicts the missing edge from $`x`$ to
  its neighbor at distance $`k`$.

**Getting past the exception.** Keep the notation $`v,a,b,p,q`$ of
the wide proof. In particular $`2\le v\le R`$ is least possible on
its side. A unit branch meeting the left of $`v`$ still lets us
decrease $`v`$, since the steps toward $`a`$ never start at $`s`$.
So again no such branch is possible.

When an exception occurs below, $`e_h`$ hangs from the root at an
interior label $`w`$. We can contract it, as well as $`e_m`$ and
the specified short edges hanging from them. All lengths still free
are at most $`m-2`$. In particular we can move the branch of length
2 or 3 by its own length, in either direction, without exception.
We use this to bring a new interior label $`z\ne s`$ below $`e_h`$,
then hang $`e_h`$ at $`z`$ instead. Whenever we refer to a step with
a contracted label as its destination, we stop just before it and
attach the moving edge there.

**First unit walk.** The only difficulty in bringing $`b`$ below the
unit edge is the step from $`s`$ to $`w=s-1`$. In the exceptional
case put the unit edge at $`\{w,s\}`$. Contract $`v,w,s`$. From any
label in $`F_2`$ step by twos toward the consecutive pair $`w,s`$.
If we meet $`v`$ first from the left, we can hang $`v-2`$ on $`v`$
and decrease $`v`$. Otherwise the last label $`z`$ before the pair
is one of

```math
 w-2,\quad w-1,\quad w+2,\quad w+3.
```

Hang it on the pair by length 2 and move $`e_h`$ to the root at
$`z`$. If it hung on $`s`$, the unit branch now contains $`w`$.
If it hung on $`w`$, the step from $`s`$ to $`w`$ now has parent
length 2 and works. Continue to $`b`$ and hang it on $`v`$ by length 1.

**Walk in steps of two.** Keep $`v,b`$ contracted. As before no label
to the left of $`v`$ can occur in $`F_2`$. On the right we may have
trouble going from $`s`$ to $`w=s-2`$ if $`w\ge p`$. In the exceptional
case put $`e_2`$ at $`\{w,s\}`$ and contract $`w,s`$ as well.

Use steps of three. To the left of $`v`$, reaching $`v-3`$ or
$`v-2`$ lets us hang it on $`v`$ or $`b`$, both impossible.
From $`v-1`$ we can step to $`v+2`$, stopping at the contact if it
is $`w`$. Thus we can proceed from the right of $`b`$ or have
a contact to $`w`$. For either residue of $`w,s`$ modulo 3 we can
hang a label $`z`$ on the pair. Move $`e_h`$ to the root at $`z`$.
This brings $`w`$ below $`e_2`$ or changes the parent length to 3,
as in the first unit walk.

In the third residue we can reach $`i=s+2`$ in $`F_3`$. Put $`j=s+3`$.
If $`j`$ is in $`F_3`$, hang it on $`s`$ and move $`e_h`$ to $`j`$
as above. If $`j`$ or $`i`$ is already in $`F_2`$, move $`e_h`$
there directly. Otherwise use these slides.

1. Move $`e_2`$ to $`\{s,i\}`$. This puts $`s`$ below $`e_3`$.
2. Move $`e_3`$ to $`\{s,j\}`$. Now the path $`j,s,i`$ runs away
   from the root.
3. Apply the path version of the moving lemma to this path. The
   differences of $`i+2`$ from the three labels are 1, 4 and 2.
   This puts both $`s,j`$ in $`F_2`$.
4. Hang $`s`$ on $`w`$ by length 2 and move $`e_h`$ to $`j`$.

This gets $`w`$ into $`F_2`$. Continue as in the wide proof to
reach $`p`$ or $`q`$.

**The unit step from $`q`$ to $`p`$.** This is needed in the second
case of the wide proof. The exception requires $`q=s`$ and $`e_h`$
at $`p`$. Handle it just before moving the unit edge off $`v`$.
At this point $`e_2`$ hangs $`q`$ on $`b`$. Contract the four
consecutive labels $`v,b,p,q`$ and step by threes toward them.
Again $`v-3`$ and $`v-2`$ are impossible contacts. We have the
following possibilities.

- If we reach $`a`$ or $`v+5`$, hang it on $`p`$ by length 3.
  Move $`e_h`$ to this new label. Now $`p`$ has parent length 3 and
  we can use the original proof, first pruning at $`p`$ to keep $`a`$
  outside its branch.
- If we reach $`z=v+4`$ or $`z=v+6`$, hang it on $`b`$ or $`q`$
  respectively. Again prune at $`p`$ so $`a`$ is outside. Slide the
  unit edge to $`\{p,q\}`$. This puts the whole branch at $`q`$,
  including $`b,z`$, below $`p`$. Move $`e_h`$ to $`z`$.

For $`z=v+6`$ the path now goes from $`z`$ to $`q`$, with $`p,b`$
hanging on $`q`$. Move $`e_2`$ to $`\{a,b\}`$ and the unit edge
to $`\{b,p\}`$, giving the desired path $`a,b,p`$.

For $`z=v+4`$ the path goes $`z,b,q,p`$. Slide $`e_3`$ to
$`\{a,p\}`$ and $`e_2`$ to $`\{a,b\}`$. Now $`q`$ hangs on $`p`$
by length 1 and $`p`$ on $`a`$ by length 3. We can take the original
unit step, with parent length 3, keeping $`e_2`$ fixed as required.

**The last path.** When using the moving lemma on $`a,b,p`$, the
exception requires $`p=s`$, so $`v=R`$, with $`e_h`$ at $`a`$.
Contract $`a,v,b,p`$. Reach a contact by steps of three as before.
A contact to $`v`$ from $`v-3`$ lets us decrease $`v`$. For a contact
to $`a,b`$ or $`p`$, hang the new label there and move $`e_h`$ to it.
An attachment to $`p`$ puts $`a`$ below the unit edge. For either
other attachment the connected set $`\{a,b,p\}`$ now has parent
length 3 and the moving lemma works.

Only the contact to $`v`$ from $`q`$ is left. Put $`e_3`$ at
$`\{v,q\}`$, the unit edge at $`\{q,p\}`$ and $`e_3`$ at $`\{a,p\}`$.
The unit edge now hangs $`q`$ on $`p`$, below $`a`$. Moving $`e_h`$
to $`q`$ puts $`a`$ below the unit edge. This finishes the proof. A
[program](#checking-systems) replayed all contacts of this section.

#### Two exceptional labels

**Theorem.** *Every staircase fibre with $`L+R=m-4`$ and $`L,R\ge10`$
is connected.*

Again put $`h=m-1`$ and $`s=R+2`$. Every free label can take every length
up to $`m-2`$, since $`2(m-2)=m+L+R`$. Length $`h`$ joins every label of
$`[2,R+1]`$ and of $`[R+4,m-1]`$ to the root. We call these sets the left
and the right group. The labels $`s`$ and $`s+1`$ between them are *bad*,
since they cannot take length $`h`$. The only free pair of this length is
$`\{1,m\}`$.

**Moving lemma with two exceptions.** *The [moving
lemma](#moving-a-branch-by-its-own-length) holds here, including its version
for a path or a connected set $`A`$, unless $`x`$ is bad and $`k=h`$.*

As [before](#one-exceptional-label) we need only find a pair of length
$`k`$ from the pruned branch $`B=F_c`$ to its exterior. Suppose there is
none. Then each label of $`B`$ has all its neighbors at distance $`k`$ in
$`B`$, and $`x`$ has one. In particular $`k>\max(L,R)`$. Also, if $`z`$ is
below an edge of length $`d`$ in $`B`$, then $`z\pm d`$ are in $`B`$ if they
are in range. It is enough to show that $`B`$ can be made a star at $`x`$.
Then the neighbor of $`x`$ would repeat length $`k`$.

- *Labels on both sides of $`x`$.* The gap at $`x`$ and a reflection allow
  us to take $`x=L+2`$ and $`B\subseteq\{1,x,m-1,m\}`$, with 1 and some
  $`r\in\{m-1,m\}`$ in $`B`$. There is no edge $`\{m-1,m\}`$, since
  $`m-2`$ and $`m+1`$ are not in $`B`$. If $`k=x-1`$, then
  $`r-k\in B`$ has to be $`x`$. So there is just one such $`r`$, and
  $`B=\{1,x,r\}`$ has only one pair whose length is not $`k`$. This is not
  enough for a tree. If $`k=r-x`$, then $`1+k\in B`$ has to be $`x`$, so
  $`k=x-1`$ again.
- *$`x=\min B\ge2`$.* For another label $`z`$ of $`B`$ and a length $`d`$
  in $`B`$ we have $`z-d\ge2x+R+1-m\ge1-L`$. So the proof of the
  [pruning theorem](#pruning-a-branch) gives a star.
- *$`x=\min B=1`$.* The other labels are at least $`s`$. This proof
  works for lengths up to $`m-3`$, since $`s-(m-3)=1-L`$. It also works for
  an edge that has only one label below it. An edge of length $`m-2`$ in
  $`B`$ is $`\{1,m-1\}`$. It has only $`m-1`$ below it, since the other
  labels of $`B`$ can use this length to reach the root or 2. An edge of
  length $`h`$ is $`\{1,m\}`$, and below $`m`$ there can only be bad labels.

  Suppose that there is one. From $`m-k\in B`$ we get $`m-k\ge s`$, so
  $`k`$ is $`L+1`$ or $`L+2`$. These are the lengths of $`\{s+1,m\}`$ and
  $`\{s,m\}`$. If $`k=L+1`$, then $`s`$ is a child of $`m`$, and
  $`s-(L+2)=R-L`$ is in $`B`$. So it is 1, and $`k=R`$, which is too small. If
  $`k=L+2`$, then $`s+1`$ is a child of $`m`$, and $`R+2-L\in B`$ has to
  be 1. Here $`s`$ cannot hang on $`s+1`$, since $`s-1\notin B`$. So we
  can move $`s+1`$ from $`m`$ to 1. This lowers the sum of the lower
  endpoints. So when this sum is least, $`m`$ is a leaf.

**The choice of the tree.** As in the wide proof let $`e_m=\{v,v+m\}`$,
with $`v\le R`$ least possible, and suppose $`v\ge2`$. Let $`f\le5`$. If
$`F_f`$ has a label left of $`v`$, we can move it to the right in steps of
$`f`$. There is no exception, since labels below $`R`$ are not bad. If we
reach $`v-f`$, we can decrease $`v`$. So we always pass $`v`$, and $`F_1`$
has no label left of $`v`$.

In the proof with the [two shortest edges](#using-the-two-shortest-edges)
there is an exception only if $`e_h`$ hangs from the root at a label $`w`$
of the left group, and we want to bring $`w`$ below $`e_1`$ or $`e_2`$ from a
bad label. This is $`w+1`$ or $`w+2`$, or $`p=w+3`$ for the last path, where
$`w=a`$. So $`R-1\le w\le R+1`$.

If no tree that we can reach with the same $`v`$ has $`e_h`$ at the left
group, then we are done. Otherwise take such a tree with the least $`w`$. Here
$`w\ne v`$, since $`e_m`$ and $`e_h`$ do not form a cycle.

- If $`w\le R-2`$, start the wide proof from this tree. If $`w>v`$, then
  $`F_1`$ and $`F_2`$ can pass $`w`$ once each, and this moves $`e_h`$ from
  $`w`$ to $`w+1`$ or $`w+2`$. So before $`F_1`$ or $`F_2`$ has passed, $`w`$
  is at most $`R-2`$ or $`R-1`$, and there is no exception. The unit step
  from $`q`$ to $`p`$ could have one only for $`v=R-1`$, and the last path
  only for $`v=R`$. In both cases $`w<v`$ has not changed.
- If $`w=R-1`$ and $`v=R`$, then $`w=a`$. The only possible exception is at
  the last path, and we treat it below.
- Otherwise $`w\in\{R-1,R,R+1\}`$ and $`w>v`$. We will move $`e_h`$ to a
  label of $`[R+4,R+8]`$. Then we start the wide proof. Now $`F_1`$ and
  $`F_2`$ can only move $`e_h`$ further to the right, by at most 3 in total.
  So it stays in the right group, and there is no exception.

**A block below $`w`$.** Contract $`e_m`$ and $`e_h`$. Now there are no
exceptions. We collect a set $`W\ni w`$ of contracted labels, joined by the
edges of lengths $`1,\ldots,f-1`$, where $`f=|W|\le5`$. In each round
we move a label of $`F_f`$ in steps of $`f`$ until we can hang it on $`W`$.
Suppose that the new label is $`z<w`$. Then $`z\ge w-5\ge4`$, and we could
move $`e_h`$ to $`z`$. This contradicts the choice of $`w`$. So $`z>w`$. If
$`z\ge R+4`$, then we move $`e_h`$ to $`z`$ and are done. Otherwise we add
$`z`$ to $`W`$.

We write the labels relative to $`w`$, so $`R+4`$ is 3, 4 or 5. We start with
$`\{0,1\}`$ and continue as follows.

| $`f`$ | $`W`$ | New label | Next $`W`$ |
| ---: | :--- | :--- | :--- |
| 2 | 0, 1 | 2, 3 | $`[0,2]`$ or 0, 1, 3 |
| 3 | $`[0,2]`$ | 3, 4, 5 | $`[0,3]`$ or 0, 1, 2, 4 |
| 3 | 0, 1, 3 | 4, 6, gap 2 | 0, 1, 3, 4 or $`[0,3]`$ |
| 4 | $`[0,3]`$ | 4, 5, 6, 7 | $`[0,4]`$ |
| 4 | 0, 1, 2, 4 | 5, 6, 8, gap 3 | $`[0,4]`$ |
| 4 | 0, 1, 3, 4 | 5, 7, 8, gap 2 | $`[0,4]`$ |
| 5 | $`[0,4]`$ | 5, 6, 7, 8, 9 | |

All labels from 5 on are in the right group. In the sets without 2, the label 3
hangs on 1 by length 2. In the sets with four labels that contain 4, it hangs on
1 by length 3. A *gap* $`g`$ means that
$`F_f`$ is only in the residue class of $`g`$ modulo $`f`$, which $`W`$
misses. Bring $`g`$ into $`F_f`$. The label $`y=g+f`$ is in the right group. If
it is below $`e_h`$, we move $`e_h`$ there and are done. Otherwise, if $`g`$ is
below $`e_h`$, we hang it on $`y`$. So let $`g\notin F_h`$.

The edge $`e_1`$ hangs 1 on 0, and $`f`$ hangs on 1. Move $`e_1`$ to
$`\{1,2\}`$ if $`g=2`$, and to $`\{3,4\}`$ if $`g=3`$. Now 1 and $`f`$ are
below $`g`$, so we can move $`e_f`$ to $`\{0,f\}`$. This gives the block
$`[0,f]`$.

**The last path.** Let $`v=R`$ and let $`e_h`$ hang $`a=R-1`$ on the root.
Then $`p=s`$ and $`q=s+1`$ are bad. We follow the last step in the proof for
[one exceptional label](#one-exceptional-label). All contacts of $`F_3`$ work
as there, except that $`q`$ can hang on $`v`$. Then contract
$`q`$ too, and use steps of four. Since $`a,v,b,p,q`$ are consecutive, we
always reach a contact $`z`$. It is $`v-4`$, which lets us decrease $`v`$,
or a label of the left or right group. If it hangs on $`a`$, $`b`$ or
$`p`$, we move $`e_h`$ to $`z`$ and continue as for length 3. Two contacts
are left.

- If $`z=v+7`$ hangs on $`q`$, put $`e_1`$ at $`\{p,q\}`$ and
  $`e_3`$ at $`\{a,p\}`$. This gives the path $`a,p,q,z`$.
- If $`z=v+4`$ hangs on $`v`$, put $`e_1`$ at $`\{p,q\}`$,
  $`e_3`$ at $`\{a,p\}`$, $`e_1`$ at $`\{q,z\}`$ and $`e_4`$ at
  $`\{a,q\}`$. This gives the path $`a,q,z`$.

Moving $`e_h`$ to $`z`$ turns the path around, and $`a`$ is below the unit
edge. So we can decrease $`v`$. This contradicts the choice of $`v`$, so we
reach a staircase position. The next fibre is wide, and this proves the
theorem. The slides with the block and the last path were [replayed by a
program](#checking-systems).

#### Larger deficits

Put $`t=m-2-(L+R)`$, and let $`t\ge0`$. A label $`x`$ cannot take the length
$`m-j`$ exactly when

```math
 R+1+j\le x\le m-L-j .
```

These are $`t+2-2j`$ labels. For $`t=1`$ and $`t=2`$ only length $`m-1`$ has
bad labels. For $`t=3`$ it has three, and length $`m-2`$ has one. In general
the lengths $`m-j`$ with $`1\le j\le(t+1)/2`$ have bad labels. The shorter
lengths are never a problem:

**Moving lemma for short lengths.** *Let $`t\ge0`$, and suppose that all edges
longer than $`L+R+1`$ are contracted. Then the [moving
lemma](#moving-a-branch-by-its-own-length) and its path version hold without
exceptions.*

Every label can take the parent length $`k`$, since
$`2k\le2(L+R+1)\le m+L+R`$. So we only need that the pruned branch $`B`$
becomes a star at $`x`$. By the gap at $`x`$ a pair of labels on different
sides of $`x`$ has length at least $`L+R+2`$. So below each child of $`x`$
all labels are on one side. For a label $`z\ge x+R+1`$ and a length $`d`$ in
$`B`$ we have $`z-d\ge x-L\ge1-L`$. So the proof of the [pruning
theorem](#pruning-a-branch) works on the right side, and by reflection on the
left side.

**Lemma (parent length).** *Let $`L,R\ge1`$ be arbitrary. Suppose that
$`e_c`$ hangs $`x`$ on the active label $`y=x-c`$, and that the next edge toward
the root has length $`k`$ with $`c<k\le L`$. Then slides can bring $`y`$ into
$`F_c`$. For $`y=x+c`$ the condition is $`c<k\le R`$.*

Keep $`e_c`$ and $`e_k`$ fixed. Minimize $`S=F_k`$, and then the sum of the
lower endpoints in it. The label $`t=x-k`$ is in range. By the [gap
lemma](#moving-a-branch-by-its-own-length) with $`A=\{x,y\}`$ it is not in
$`S`$, since $`x-t=k`$ and $`y-t=k-c`$ are both in $`[1,L]`$. So we can move
$`e_k`$ to $`\{t,x\}`$. Now $`F_c`$ is the part of $`S`$ that contains $`y`$.

This lemma has no condition on $`R`$ and allows all edge lengths. So if $`R`$ is
small and $`L`$ is large, a step to the left can fail only for $`k<c`$ or
$`k>L`$. This should help with the cases of the last two theorems where one
outer interval is short. They are still open, except for the
[one-sided bound](#one-label-on-the-other-side).

In the [tests](#checking-systems) there was no exception for any deficit if
$`x`$ itself can take all lengths of the system. So the trouble comes only from
bad labels. There are $`t`$ lengths between $`L+R+2`$ and $`m-1`$. If these
edges hang on the root, we can contract them as well. A short edge $`e_c`$ that
passes such a contact moves it by $`c`$, as in the proofs above. This
suggests the next step.

**Conjecture.** *For every $`t`$ there is a number $`f(t)`$ such that all
staircase fibres with $`L+R=m-2-t`$ and $`L,R\ge f(t)`$ are connected.*

This holds for $`t\le2`$. For $`t\ge3`$ there are several long edges whose
contacts can get in the way of each other near the bad labels. The blocks above
handle only one of them. We also need a way to hang the long edges on the root
in the first place. All of this uses long outer intervals, so it cannot reach
the case $`L=1`$ and $`R=2`$.

#### The second edge from an end label

Consider a system with root labels and $`L+R\ge m-2`$. For this argument
number the free labels by their distances from $`m`$. Thus they are
$`[0,n]`$ with $`n=m-1`$, the root includes $`[-R,-1]`$ and
$`[n+1,n+L]`$, and the distinguished label is 0. No length in $`C`$ is a
label in $`X`$, and the suitable lengths are those in $`Y`$.

**Second edge theorem.** *Suppose neither growth nor a tree with 0 a
child of the root is reachable. Minimize the size of the branch below the
second edge on the path from 0 to the root. The first two lengths $`f,g`$
then satisfy*

```math
 F_g=\{0,f\},\qquad f>R,\qquad g>R,\qquad g\in U .
```

*We can slide $`e_g`$ to $`\{0,g\}`$. In a least counterexample as in the
[lemma](#systems-with-root-labels), we also have $`2f\in U`$ or $`2f>n+L`$.*

**Proof.** The first edge is $`\{0,f\}`$, and $`f>R`$ since it cannot move
to $`\{-f,0\}`$. The same test gives $`g>R`$ and $`g\notin Y`$. Put
$`S=F_g`$, rooted at $`f`$.

No slide inside $`S`$ can change $`e_f`$. Indeed, cut it and let $`A`$ be
the part at 0. A new attachment must go from some $`x\in A\setminus\{0\}`$
to the outside of $`A`$, since 0 has only the one neighbor at distance
$`f`$. The path from 0 now runs through $`x`$ before leaving $`A`$, so the
branch at its second edge is contained in $`A\subsetneq S`$. This argument
also rules out moving $`e_f`$ out of $`S`$. Moving any other internal edge
out would shrink $`S`$ with the first two edges unchanged.

Consequently the pruning theorem applies at $`f`$. The star has leaf 0, so
all its leaves are less than $`f`$. Every leaf $`x`$ has $`2x-f<-R`$,
so $`2x<n-R\le L+1`$. In particular
$`x\le L`$. If there is a positive leaf, take the largest one $`x`$.
Then $`x+g\le n+L`$ and $`x+g\ne f`$ since length $`g`$ is already used.
Thus $`x+g`$ is outside $`S`$. Sliding $`e_g`$ to $`\{x,x+g\}`$ makes the
path start $`0,f,x`$, with a strictly smaller branch at the second edge.
This proves $`S=\{0,f\}`$.

Now $`g\notin S`$, so the promised slide works. It makes $`f`$ a leaf
at 0. If $`2f`$ were in the root, we could hang $`f`$ there by its own length,
contrary to part 2 of the lemma. For $`2f\in Y`$ there would be growth.

If 0 **can** hang on the root by length $`f`$, prune its branch with this
edge fixed. Unless there is growth, we get a star whose leaves $`p`$ satisfy
$`2p>n+L`$. None is $`f`$ since that length is already used. So again we
can slide $`e_f`$ to $`\{0,f\}`$. The two arguments do not by themselves
give an iteration. In the first one the new branch at the second edge may
be larger, and in the second one the parent of $`f`$ may have changed
during pruning.

#### Matching labels to lengths

Keep the numbering $`[0,n]`$ of the second edge theorem. Call a set $`P`$
of labels in $`U`$ *matched* if it contains 0, induces a tree and the lengths
in that tree are exactly $`P\setminus\{0\}`$. A star at 0 works, but the
edges need not form a star. The set $`\{0\}`$ works to start with.

Suppose growth is out of reach. Among all reachable trees maximize the
size of a matched set $`P`$. Let $`e_h`$ be the first edge from this subtree
toward the root. Keeping the maximum, minimize $`|S|`$ for $`S=F_h`$. Put
$`H=S\setminus P`$.

**Path theorem.** *We have $`h\in H`$. On the path from the label $`h`$ to
the subtree on $`P`$, each edge length $`d`$ satisfies one of*

1. *$`d\in H`$, $`|h-d|>R`$ and $`h+d\in S`$ with $`h+d\le n`$.*
2. *$`d\notin S`$, $`h+d>n+L`$ and $`z=h-d\in S\cap[1,R]`$. If $`z\in P`$,
   the edge of length $`z`$ does not separate 0 from $`z`$ in $`P`$.*

The first case requires $`2\min(h,d)\le n-R-1`$, and the second
$`2h>n+L`$. If $`H=\{h\}`$, only the second case works and $`P`$ cannot
be a star at 0.

**Proof.** Since $`h`$ has not been used in $`P`$, it is not in $`P`$.
If $`h\notin S`$, the pair $`\{0,h\}`$ gives growth or enlarges $`P`$ by
$`h`$. Thus $`h\in H`$.

For every $`x\in H`$, both $`x\pm h`$ are in $`S`$ whenever in range.
Indeed, if we can attach $`e_h`$ through $`x`$ to the outside, the new first
edge from $`P`$ toward the root is inside $`S`$ and its branch misses
$`x`$. This contradicts minimality. For the same reason, if $`d`$ is on
the stated path, both $`h\pm d`$ are in $`S`$ whenever in range. Otherwise
the branch below $`e_d`$ could leave $`S`$ without changing $`P`$. In both
tests a contact to $`Y`$ would give growth instead.

We have $`d\notin P`$. If $`d\in H`$, the two tests applied to $`d-h`$ and
$`h-d`$ give $`|h-d|>R`$. Consequently

```math
 h+d=2\max(h,d)-|h-d|\le 2n-R-1\le n+L .
```

So $`h+d\in S`$. This gives the first case.

Now suppose $`d\notin S`$. If $`b=h+d\le n+L`$, then $`b\in S`$. Since
$`b-h=d\notin S`$, we must have $`b\in P`$. Make these two slides,
omitting the first if the edge is there already.

1. Put $`e_d`$ at $`\{h,b\}`$, joining the part at $`h`$ back to $`P`$.
2. Put $`e_h`$ at $`\{b,d\}`$, joining $`S`$ to the outside.

This matches $`P\cup\{h,d\}`$, since the two new leaves of this subtree
use each other's lengths. Thus $`h+d>n+L`$, which forces $`|h-d|\le R`$
by the same inequality as before. The test at $`h-d`$ now gives
$`z=h-d\in S\cap[1,R]`$.

Finally suppose $`z\in P`$ and $`e_z`$ separates 0 from $`z`$ there. Put
$`e_d`$ at $`\{z,h\}`$ as in the first slide above. Then $`e_z`$ separates
0 from $`h`$. If $`h\in F_z`$, slide $`e_z`$ to $`\{h,d\}`$ and then
$`e_h`$ to $`\{0,h\}`$. Otherwise slide $`e_z`$ to $`\{-z,0\}`$, then
$`e_h`$ to $`\{0,h\}`$ and finally $`e_z`$ to $`\{h,d\}`$. In either
case the new edges restore the connection between the two parts of $`P`$
through $`h`$ and add $`d`$ as well, again matching $`P\cup\{h,d\}`$.

#### A star at the end label

**Theorem.** *In a wide system with root labels, slides lead to growth
if at most two lengths in $`C`$ exceed $`R`$.* Call such lengths *large*.

**Corollary.** *If $`R\ge m-3`$, slides of lengths below $`m`$ can bring
the label $`m`$ into $`F_m`$ from every tree. In particular the staircase
fibre is connected whenever $`\max(L,R)\ge m-3`$.*

Indeed $`L+R\ge m-2`$. Until $`m\in F_m`$, take $`Y=F_m`$, with no extra
root labels. At most two lengths outside this branch and below $`m`$
exceed $`R`$. Thus we can enlarge the branch repeatedly, keeping $`e_m`$
fixed. Then slide $`e_m`$ to $`\{0,m\}`$. Below this position the free
interval has one fewer label and the right outer interval one more.
Induction gives connectivity, with reflection for the other side.

**Proof of the theorem.** Number the labels by their distances from
$`m`$ as in the path theorem. Instead of
matching an arbitrary subtree we now want edges $`\{0,p\}`$ with
$`p\in U`$. Maximize their number and then the sum of their lengths.
Take $`P`$ to be this star, including 0, and again minimize the size of
the branch $`S`$ at the first edge $`e_h`$ above it. Put $`H=S\setminus P`$.

Suppose we cannot reach growth. The first two paragraphs of the path
theorem's proof still apply. In particular $`h\in H`$, and for any
length $`d`$ on the path from $`h`$ to $`P`$, the labels $`h\pm d`$ belong
to $`S`$ whenever in range. We claim that

```math
 d>h+R\qquad\text{or}\qquad
 h>d\text{ and }\max(d,h-d)>R .
```

Indeed, $`d>h`$ requires $`d>h+R`$ since $`h-d`$ cannot be a root label.
Suppose $`d<h`$ with both $`d,z=h-d\le R`$. Then $`z\in S`$ but
$`z-h=-d`$ lies in the root, so $`z\in P`$. Also $`d\notin P`$ since
$`e_d`$ is on the path to the star, and $`d\notin H`$ since
$`d-h=-z`$ is in the root. Thus $`d\notin S`$. The last construction
of the path theorem applies, since $`e_z=\{0,z\}`$. It replaces the
star edge of length $`z`$ by one of length $`h>z`$ without losing any
other star edge, a contradiction.

If $`d>h+R`$, then $`h\le n-R-1\le L`$. Thus $`d+h\in S`$, and as
long as this label is in $`H`$ we can keep adding $`h`$ and stay in
$`S`$. We must reach a label $`p=d+jh\in P`$ with $`j\ge1`$. Both
$`d`$ and $`p`$ are lengths above $`R`$.

If $`h>d>R`$, we already have two such lengths. Finally if $`d\le R`$
and $`z=h-d>R`$, then $`z\in S`$ and $`z-h=-d`$ forces $`z\in P`$.
Now $`h,z`$ are two such lengths. This proves the theorem for at most one
large length.

**Two large lengths.** First we show that the path from $`h`$ to $`P`$
has only one edge. If $`h\le R`$, each length $`d`$ on the path is large
and requires a still larger length $`p\in P`$, so there is just one.
Suppose $`h>R`$. Then $`d>h+R`$ would require three large lengths
$`h,d,p`$. Thus either $`d`$ itself is the other large length, or
$`z=h-d`$ is the other large length and is in $`P`$. A length in $`P`$
cannot be on the path, so again the path has just one edge.

We will use this conclusion also after slides preserving the star and
$`S`$. Write $`q\in P`$ for the neighbor of $`h`$. We cannot have
$`q=0`$ since length $`h`$ is already used.

- If $`q=h+d`$, then $`h\le R`$ since otherwise $`d<h`$ and
  $`h-d`$ or $`d`$ would be a third large length. Thus $`d>h+R`$.
- If $`q=h-d`$, then $`q>R`$. Indeed if $`q\le R`$, the label $`d`$
  is outside $`S`$ since $`d-h=-q`$ is in the root and $`d\notin P`$.
  The same exchange of $`q`$ for $`h`$ in the star works again. Thus
  $`q,h`$ are large and $`d\le R`$.

The second case is impossible. As $`h-d>R`$, the label $`b=h+d`$ is in
range, hence in $`S`$. It is larger than both large lengths, so it is
not in $`P`$. Prune the branch at $`h`$ keeping $`e_d`$ fixed. The star
is unchanged and no label can leave $`S`$ by minimality. At the end
$`b`$ is not below $`h`$ since the pruning theorem would require the
edge $`\{h,b\}`$ of length $`d`$. Now slide $`e_d`$ to that pair. The
path from $`h`$ to $`P`$ has at least two edges, a contradiction.

**Making a matched pair.** We are left with $`q=h+d`$ and $`d>h+R`$.
We will keep the star in the resulting tree and add the edges from
$`q`$ to $`h,d`$ of lengths $`d,h`$ respectively. If $`d\notin S`$, just
slide $`e_h`$ to $`\{q,d\}`$.

Suppose $`d\in S`$. Hang 0 on the root by $`\{-h,0\}`$ and prune the
branch at $`q`$. Again this preserves the star and $`S`$. The label
$`h`$ still hangs at $`q`$, since its path to $`P`$ must have just the
edge of length $`d`$, and $`h-d<-R`$. The label $`d`$ is no longer below
$`q`$, since that would require the edge $`\{d,q\}`$ of length $`h`$.
Let $`k`$ be the first length on the path from $`d`$ to $`P`$. This path
enters the star away from $`q`$, and $`k\le R`$ since both large lengths
are in use elsewhere.

No label above $`q`$ lies in $`S`$. Otherwise, since $`h\le L`$, we can
repeatedly add $`h`$ until we reach a still larger label of $`P`$.
Use these slides.

1. Move $`e_q`$ to $`\{h,h+q\}`$. The second label is in range and
   outside $`S`$. As usual a contact to $`Y`$ gives growth.
2. Move $`e_h`$ to $`\{0,h\}`$, rejoining the two parts of $`S`$.
3. Move $`e_q`$ to $`\{-h,d\}`$, hanging $`S`$ on the root at $`d`$.
4. Move $`e_h`$ to $`\{d,q\}`$. Its cut separates $`h,q`$ from $`0,d`$.
5. Move $`e_k`$ to $`\{-k,0\}`$. It is still on the path from $`d`$ to 0.
6. Move $`e_q`$ back to $`\{0,q\}`$. The last slide left $`q`$ on the
   side of $`d`$ opposite 0.

**Using the pair.** Keep the original star and this pair fixed. They
give a matched set $`P'=P\cup\{h,d\}`$. Write $`a`$ for the first length
above $`P'`$, and minimize $`|S'|`$ for $`S'=F_a`$ under these restrictions.
Every remaining length is at most $`R`$. Hang 0 at $`-a`$. If $`a\notin S'`$,
then $`\{0,a\}`$ gives growth or a larger star. Thus $`a\in S'\setminus P'`$.
Again every label in $`S'\setminus P'`$ has both its neighbors at distance
$`a`$ in $`S'`$ when in range, by minimality.

Take a length $`b`$ on the path from $`a`$ to $`P'`$. Then $`x=a-b\in S'`$
since $`b\le R`$ and otherwise we could shrink $`S'`$. Hence $`b<a`$, and
$`x\in P'`$ since $`x-a=-b`$. Also $`b\notin S'`$ since $`b\notin P'`$
and $`b-a=-x`$. Put $`e_b`$ at $`\{x,a\}`$. If $`x\in P`$, exchange the
star edge at $`x`$ for the longer one at $`a`$ as before.

Thus $`x=h`$, since $`x\le R<d`$. Now $`a`$ hangs below $`h`$ and hence
below $`e_d`$. If $`a-d\ge-R`$, slide $`e_d`$ to $`\{a-d,a\}`$ since
$`a-d<0`$. Otherwise $`a<d-R\le L+1`$, so $`a+d`$ is in range. It exceeds
$`q=h+d`$, and no label above $`q`$ is in $`S'`$ by repeated addition of
$`a`$. Slide $`e_d`$ to $`\{a,a+d\}`$. Either way, $`a`$ leaves $`S'`$
without moving a star edge. Sliding $`e_a`$ to $`\{0,a\}`$ now increases
the star, a final contradiction.

#### Three consecutive large lengths

**Theorem.** *In a system with root labels, suppose $`n=m-1\ge5`$,
$`R=n-3`$ and $`L\ge2`$. Then slides lead to growth.*

Use the same numbering, optimal star and minimum $`S`$ as in the
[star argument](#a-star-at-the-end-label). We may assume all three
large lengths $`n-2,n-1,n`$ occur. We show that we can keep the star
and make a matched pair consisting of 1 and $`n-1`$ at $`n`$.

**Small boundary length.** If $`h\le R`$, every length $`d`$ on the
path from $`h`$ to $`P`$ satisfies $`d>h+R`$ and $`d+h\le n`$. Hence
$`2h\le n-R-1=2`$, so $`h=1`$ and $`d=n-1`$. There is just one edge,
to $`q=n`$. Use the matched pair construction above. In the six slides
the only further check is that $`k\le R`$. After pruning at $`n`$, the
path from $`n-1`$ toward $`P`$ avoids the branch at $`n`$, which contains
1. Its first edge cannot have length $`n-2`$, since that would take
$`n-1`$ to 1.

**Large boundary length.** Suppose $`h>R`$. Every length $`d`$ on the
path from $`h`$ to $`P`$ is less than $`h`$, since $`n-h\le2\le R`$.
For $`d\le R`$ we need $`h-d>R`$ with $`h-d\in P`$. For $`d>R`$
we need $`h-d\in H`$, since if $`h-d\in P`$ the exchange at
$`h-d\le2\le R`$ improves the star.

- For $`h=n-2`$ neither possibility exists.
- For $`h=n`$ every interior label can hang on the root by length $`n`$,
  so $`H=\{n\}`$. This excludes $`d>R`$. For $`d\le R`$ we would have
  $`d\le2`$, so sliding to $`\{n,n+d\}`$ would shrink $`S`$.
- For $`h=n-1`$ the only possibilities are $`d=1`$ with $`n-2\in P`$
  and $`d=n-2`$ with $`1\in H`$. They are mutually exclusive since
  the star would already use length $`n-2`$. Thus the path has just
  one edge. Its end in $`P`$ cannot be 1, so $`d=1`$.

In this last case $`n\in S`$ by the contact of length 1 from $`n-1`$.
Prune at $`n-1`$, leaving its unit edge fixed. As before, $`n`$ cannot
remain below $`n-1`$, and sliding the unit edge to $`\{n-1,n\}`$ shows
that $`n\in P`$ since the path still has just one edge. Moreover
$`1\notin S`$. Otherwise 1 cannot be in $`P`$ and its parent edge has
length $`k\in[2,R]`$, all other lengths being accounted for. The pair
$`\{1-k,1\}`$ would shrink $`S`$. Hence we can now slide $`e_{n-1}`$
to $`\{1,n\}`$, giving the same matched pair.

**Finishing.** Again fix the star and the pair and minimize the branch
$`S'`$ at the first edge $`e_a`$ above their union $`P'`$. If $`a\le R`$,
the proof for two large lengths applies. Indeed, the only extra possible
length $`b=n-2`$ on the path from $`a`$ to $`P'`$ is excluded by
$`-R\le a-b<0`$.

This leaves $`a=n-2`$. As before $`a\in S'\setminus P'`$. If any of
$`[2,n-3]`$ is in $`P'`$, hang $`e_a`$ on the root there by subtracting
$`a`$. Otherwise 2 is outside $`S'`$ since it too could hang on the
root by length $`a`$. Hang $`e_a`$ from $`n`$ at 2. In both cases the
attachment is away from 1. Each length $`b`$ on the path from $`a`$ to
$`P'`$ is at most $`R`$, so $`x=a-b\in[1,R]`$ belongs to $`P'`$ as
before. Put $`e_b`$ at $`\{a,x\}`$. If $`x\in P`$, the same exchange
improves the star. If $`x=1`$, then $`a`$ is now below $`e_{n-1}`$,
since the attachment is away from 1. Slide $`e_{n-1}`$ to $`\{-1,a\}`$
and $`e_a`$ to $`\{0,a\}`$ to increase the star.

#### One label on the other side

**Theorem.** *Every staircase fibre with $`\max(L,R)\ge m-4`$ is
connected.*

When $`R\ge m-3`$ we already have the [corollary](#a-star-at-the-end-label).
For $`R=m-4`$ and $`L\ge2`$ the same proof works by the theorem on three
consecutive large lengths if $`m\ge6`$. If $`m=5`$, then $`R=1`$ and
we can apply the corollary after reflection. Reaching either end gives
connectivity by the staircase induction, since the bound only gets easier
at the next step.

Let $`R=m-4`$ and $`L=1`$. For $`m=5`$ there are only the two staircase
positions. Again number the free labels by their distances from $`m`$, so
$`n=m-1\ge5`$ and the root includes $`[-R,-1]`$ and $`n+1`$. The edge
of length $`m`$ joins some $`v`$ to the root. We can assume
$`4\le v\le n-1`$, as the other possible labels are 0 and $`n`$.
Suppose we cannot bring 0 or $`n`$ below the edge of length $`m`$.
Optimize over the whole slide component, allowing $`v`$ to change.
Until the last step of the proof we work with this edge contracted,
so that $`v`$ too is a root label.

**The contraction.** We can still use the optimal star argument. We are
not using a system with root labels here, since length $`v`$ is present.
Every pair to $`v`$ goes to the root. If a proposed new star edge is
$`\{0,v\}`$, this already puts 0 below the fixed edge, so it gives the
desired contradiction. In particular $`h\in H`$ as before. All the
tests at $`x\pm h`$ and $`h\pm d`$ still apply.

**Where width was used.** The proof for three consecutive large lengths
works unchanged except for $`h=n`$, with the following details.

- In the small boundary case $`d>h+R`$ already implies $`h=1`$.
  Indeed $`d=n`$ cannot occur on an internal path unless that edge joins 0 to
  $`n`$, which would be a star edge. Thus $`h=1`$ and $`d=n-1`$.
- The two prunings only need the gap at the start of the pruning proof,
  which holds without a lower bound on $`L+R`$. At a smallest branch at
  $`n`$ the label $`n-1`$ is absent, and at a smallest branch at
  $`n-1`$ the label $`n`$ is absent.
- In the six slides $`h+q=n+1`$ is in range. When using the pair, the
  only place needing an upper neighbor of $`a`$ at distance $`n-1`$
  has $`a<n-1-R=2`$, so that neighbor is in range too.

**The remaining branch.** Let $`h=n`$. Every interior label except 2
can hang on the root by length $`n`$, so $`H\subseteq\{2,n\}`$. A length
$`d\le R`$ on the path from $`n`$ to $`P`$ must be 1 or 2, and 1 is
excluded by the pair $`\{n,n+1\}`$. Length 2 requires $`q=n-2\in P`$.
A larger length would need $`n-d\in H`$, hence $`d=n-2`$. The two
possibilities are incompatible, and length $`n-2`$ alone does not take
$`n`$ to $`P`$. Thus $`n`$ hangs at $`q`$ by length 2.

Now $`2\notin P`$. If $`2\in H`$, its parent edge has length at most
1, since for $`3\le k\le n-1`$ the pair $`\{2-k,2\}`$ would shrink
$`S`$. But a unit edge there requires $`1\in S`$, hence $`1\in P`$,
using length 1 twice. So 2 is outside $`S`$. If $`P`$ has a positive
label other than $`q`$, hang $`e_n`$ on the root there. Slide $`e_q`$ to
$`\{n,2\}`$ and $`e_n`$ to $`\{0,n\}`$ to improve the star. Thus

```math
 S=\{0,q,n\},\qquad e_q=\{0,q\},\qquad
 e_2=\{q,n\},\qquad e_n=\{q,-2\}.
```

**Moving the unit edge.** Work outside these three labels, keeping their
edges fixed. Cut the unit edge and let $`B`$ be the side away from the
root. Minimize $`x=\min B`$ by such slides, again allowing $`v`$ to change.
If $`x=1`$, slide the unit
edge to $`\{0,1\}`$ to gain a star edge. If $`x=n-1`$ or $`x=n-3\ge3`$,
put the unit edge from $`x`$ to $`q`$ and move $`e_n`$ to $`\{x-n,x\}`$.
Now the unit edge separates 0 from 1, again giving a gain.

For $`n=5`$ we have $`v=4`$ and 1 can only be joined by length 1
among the remaining lengths 1 and 4, so $`x=1`$. Otherwise the cases
left have $`2\le x\le n-4`$. Put $`y=x-1`$ and $`w=x+1`$. We show that
we can make $`B`$ meet a label below $`x`$. Count the root as a vertex
below $`x`$ in testing cuts. If $`y=v`$, undo the contraction, so that
$`y`$ is distinct from the root and $`x\ge5`$. Otherwise leave the edge
contracted. Every remaining nonunit length $`k`$ other than $`m`$
satisfies

```math
 3\le k\le n-1,\qquad -R\le x-k<w-k<y .
```

When the contraction is undone, $`k=m=n+1`$ also satisfies the second
inequality since $`x\ge5`$.

First arrange that $`w`$ and $`y`$ are in the root tree of the unit cut,
and that some edge on their path separates two vertices below $`x`$.
If $`w\in B`$, put the unit edge at $`xy`$ and take the first edge from
$`w`$ toward $`x`$ in $`B`$. Slide it to $`\{w-k,w\}`$ for its length
$`k`$. Its new neighbor is below $`x`$ and distinct from $`y`$, which is
not in the root. If $`w-k=0`$, this slide uses the label 0
and is treated separately below. If $`w`$ is already in the root tree
but the path test fails, the side at $`w`$ of the first edge toward
$`y`$ contains no vertex below $`x`$. Make the same slide. In either
case the path now goes through $`w-k`$ on the way to $`y`$.

On a separating edge of length $`k`$, put the unit edge from $`x`$ to
whichever of $`w,y`$ lies opposite $`x-k`$. Slide the separating edge
to $`\{x-k,x\}`$. Both sides contained a vertex below $`x`$, so the
side now missing the root contains such a label. If either subtraction
gave 0, the indicated slide to 0 instead adds a star edge immediately,
using the side of the root for 0. This completes the proof.

#### Few labels outside the branch

For small $`U`$ we can prove the claim for all $`m`$ at once.

**Theorem (computer-assisted).** *Let $`L+R\ge m-2`$. In every system with root
labels and $`|U|\le6`$, slides lead from every tree to one that grows. So if at
most six free labels of a tree of the fibre are not in $`F_m`$, then slides lead
to a tree with 1 or $`m`$ in $`F_m`$.*

The second sentence follows from the first one. We can enlarge $`F_m`$ until it
contains 1 or $`m`$.

Call a tree *good* if it grows, or if it violates part 1 or 2 of the lemma on
least counterexamples, possibly after one more slide. By induction on $`|U|`$ it
is enough to reach a good tree from every tree.

If we forget the labels and lengths, then there are only finitely many trees on
the root and $`U`$, for example 16,807 for $`|U|=6`$. We treat each of them
separately. Whether a length can join two given vertices depends on some linear
conditions on $`m`$, $`L`$, $`R`$, the labels and the lengths, and on which
labels are in $`X`$. The solver z3 proposes numbers and a set $`X`$ for which
the tree is possible. For these numbers we look for a shortest sequence of
slides to a good tree. The sequence uses only a few of the conditions, and it
also works for all other numbers that satisfy them. We exclude all these numbers
and repeat this. [In the end](#checking-systems) z3 shows that no numbers are
left. There is no bound on $`m`$ here.

The same method gives two results without a condition on $`L`$ and $`R`$. It is
enough that $`|U|\le2`$, or that $`|U|\le6`$ and $`m`$ is a child of the root.
Here we ask for a tree that grows, and do not use the lemma.

#### Chains of an end label

For larger $`U`$ we have a measure of progress. In this section we look at a
system with root labels.

In any tree let $`c_1`$ be the length of the edge from $`m`$ to its
parent. If $`m-c_1\in U`$, let $`c_2`$ be the length of the edge from $`m-c_1`$
to its parent, and so on. Different labels have different edges to their
parents, so no length appears twice. The sequence can only end with a suitable
length. Call $`c_1,\ldots,c_{k+1}`$ the *chain* of $`m`$, and $`k`$ its length.
For $`k=0`$ the tree grows, since $`c_1`$ is suitable and $`m\in F_{c_1}`$.

We try to make the chain shorter. Put $`f=c_1`$ and $`x=m-f`$.

**Lemma (shorter chains).** *Let $`k\ge1`$. Choose a path $`P`$ and a tree
$`T'`$ in one of the following ways:*

- (a) *$`m`$ is not a child of the root, $`P`$ goes from $`m`$ to the root, and
  $`T'`$ is the given tree.*
- (b) *$`m`$ is a child of the root, $`x\notin F_f`$, $`P`$ goes from $`x`$ to
  the root, and $`T'`$ has $`e_f`$ at $`\{x,m\}`$.*
- (c) *$`m`$ is a child of the root, $`P`$ goes from $`m`$ to some
  $`z\in F_f\setminus\{m\}`$, and $`T'`$ has $`e_f`$ at a pair that joins $`z`$
  to the root.*
- (d) *$`m`$ is a child of the root, $`x\in F_f`$, and $`P`$ goes from $`m`$ to
  $`x`$. First slide $`e_e`$, for the $`e`$ below, to a pair that joins
  $`F_e`$ to a vertex outside $`F_f`$. Then slide $`e_f`$ to $`\{x,m\}`$.*

*Let $`m-c_r`$ with $`1\le r\le k`$ be the last label on $`P`$ in the order of
the chain, and put $`e=c_{r+1}`$. If $`e`$ is suitable, then $`T'`$ grows. If
$`e\le R`$, or if $`m-e`$ is not in the set $`F_e`$ of $`T'`$, then one more
slide gives a tree with the chain $`c_{r+1},\ldots,c_{k+1}`$.*

Such an $`r`$ exists in (a), (b) and (d), since $`x`$ is on $`P`$. In (a) this
holds because $`m`$ can only be joined to the label $`x`$ or to the root by
length $`f`$. In (c) we have to assume it. In $`T'`$ the label $`m`$ is always
in $`F_e`$. So if $`e`$ is suitable, then the pair $`\{m-e,m\}`$ shows that
$`T'`$ grows. Otherwise we slide $`e_e`$ to $`\{m,m+e\}`$ or $`\{m-e,m\}`$. Then
$`e_e`$ is the edge from $`m`$ to its parent. All other labels that now have a
different edge to their parent are on $`P`$. So the edges of the labels
$`m-c_i`$ with $`r<i\le k`$ are still the same, and we get this chain.

Call a tree *blocked* if it does not grow and the lemma does not apply, and if
it does not violate the first two parts of the lemma on least counterexamples.
To prove the claim it is enough to reach, from each blocked tree, growth, a
violation or a shorter chain. In the tests about one tree in 60 was blocked for
$`m=7`$ and one in 1000 for $`m=18`$, and [three slides](#checking-systems) were
always enough for $`L+R\ge m-2`$.

The simplest blocked trees belong to (a). Here $`e\ge R+1`$, and $`y=m-e`$ is in
$`F_e`$. If $`L+R\ge m-2`$, then $`y\le L+1`$, and $`e`$ can join every label of
$`F_e\cap[y+1,e]`$ to the root. In a least counterexample $`m-v`$ is then a
length in $`C`$ for each of these labels $`v`$.

#### Bad lengths

In this section $`L`$ and $`R`$ are arbitrary. We look at a system with
[root labels](#systems-with-root-labels) and number the free labels by their
distances from $`m`$, as in the [second edge
theorem](#the-second-edge-from-an-end-label). So the free labels are $`[0,n]`$
with $`n=m-1`$, the root includes $`[-R,-1]`$ and $`[n+1,n+L]`$, and the
distinguished label is 0. A length $`c\in C`$ is suitable if the label $`c`$ is
in $`Y`$. Otherwise $`c\in U`$.

A *star edge* is an edge $`\{0,c\}`$ with $`c\in U`$. Call a length $`c\in C`$
*bad* in a tree if $`c>R`$ and $`c\in U`$, but $`e_c`$ is not a star edge.

**Theorem.** *Slides lead to growth from every tree without bad lengths. They do
so from every tree if at most one length in $`C`$ is greater than $`R`$.*

In the next statement we use the original labels, so that $`m`$ is the end
label.

**Corollary.** *Take a tree of any staircase fibre with $`m\notin F_m`$. Suppose
that one of the following holds for each length $`c`$ with $`R<c<m`$.*

- *The label $`m-c`$ is in $`F_m`$.*
- *Both ends of $`e_c`$ are in $`F_m`$.*
- *The edge $`e_c`$ is $`\{m-c,m\}`$.*

*Then slides with $`e_m`$ fixed bring $`m`$ into $`F_m`$, and $`e_m`$ can move
to $`\{0,m\}`$.*

Here we take $`Y=F_m`$ and $`X=\emptyset`$. The condition still holds after
$`F_m`$ has grown, so we can apply the theorem until $`m\in F_m`$.

The interesting case is $`1,m\notin F_m`$, since $`e_m`$ can move to
$`\{1,m+1\}`$ if $`1\in F_m`$. If also $`R\le m-2`$, then the condition for
$`c=m-1`$ says that $`e_{m-1}=\{1,m\}`$. For example, it is enough that this
holds and that $`F_m`$ contains $`[2,m-R-1]`$.

**Proof of the theorem.** Suppose that growth is out of reach. Among the trees
without bad lengths that we can reach, maximize the number of star edges, and
then the sum of their lengths. Let $`P`$ consist of 0 and the other ends of the
star edges. Let $`e_h`$ be the first edge from $`P`$ toward the root, and put
$`S=F_h`$ and $`H=S\setminus P`$. Finally, minimize $`|S|`$.

The length $`h`$ is not suitable, since then the pair $`\{0,h\}`$ would give
growth. It is not bad, so $`h\le R`$. We can put $`e_h`$ at $`\{-h,0\}`$, which
does not change $`S`$. If $`h\notin S`$, then sliding $`e_h`$ to $`\{0,h\}`$
would give one more star edge. So $`h\in H`$.

Let $`x\in H`$. If $`x-h\notin S`$, then we slide $`e_h`$ to $`\{x-h,x\}`$. Now
the first edge from $`P`$ toward the root is inside $`S`$, and the branch below
it is smaller, a contradiction. So $`x-h\in S`$, and in particular $`x\ge h`$.

Let $`d`$ be a length on the path from the label $`h`$ to $`P`$. First suppose
that $`d<h`$, and put $`z=h-d`$. If $`z\notin S`$, then sliding $`e_d`$ to
$`\{z,h\}`$ makes $`S`$ smaller. So $`z\in S`$, and $`z<h`$ gives $`z\in P`$.
Also $`d\notin S`$, since $`d<h`$ and $`e_d`$ is not a star edge. Use these
slides.

1. Move $`e_d`$ to $`\{z,h\}`$, unless it is there already.
2. Move $`e_z`$ from $`\{0,z\}`$ to $`\{h,d\}`$. If $`d\in Y`$, this is growth.
3. Move $`e_h`$ to $`\{0,h\}`$.

They replace a star edge by a longer one. The length $`z`$ is not bad
afterwards, since $`z<h\le R`$. This is a contradiction.

So $`d>h`$. If $`h-d\ge-R`$, then sliding $`e_d`$ to $`\{h-d,h\}`$ makes $`S`$
smaller. Hence $`d>h+R`$, and $`d`$ is suitable, since it is not bad. Now let
$`e_d`$ be the first edge of the path. Its other end is $`u=h+d`$, since $`h-d`$
is out of range. If $`u\in H`$, then $`d=u-h\in S`$, but $`d\in Y`$. So
$`u\in P`$, and the pair $`\{d,u\}`$ of length $`h`$ gives growth.

*One length above $`R`$.* Let $`\ell`$ be the only one. We may assume that it is
bad in all trees that we can reach. Choose the tree as before, among all of
them. If $`h\ne\ell`$, then $`h\le R`$, and the proof still shows that every
length on the path is greater than $`h+R`$. So the path has just one edge, of
length $`\ell`$, and its end $`h+\ell`$ is in $`P`$. This is the length of a
star edge. So it is another length above $`R`$, a contradiction.

If $`h=\ell`$, then $`d\le R<h`$ for every length $`d`$ on the path. Put
$`z=h-d`$ again. As before $`z\in S`$. If $`z\in H`$, then sliding $`e_h`$ to
$`\{-d,z\}`$ makes $`S`$ smaller. So $`z\in P`$, and $`z\le R`$ since
$`z\ne\ell`$. Similarly $`d\in H`$ is impossible because of the pair
$`\{-z,d\}`$, so $`d\notin S`$. Move $`e_d`$ to $`\{z,h\}`$. If $`h\in F_z`$,
then the slides 2 and 3 work. Otherwise move $`e_z`$ to $`\{-z,0\}`$, then
$`e_h`$ to $`\{0,h\}`$, and then $`e_z`$ to $`\{h,d\}`$. Again there is growth
or a longer star edge.

**One bad length can be too much.** The [example](#wide-staircases) with
$`L+R=m-3`$ and $`L\ne R`$ has no slides and does not grow. The edge of length
$`R+1`$ is a star edge there, $`L+1`$ is suitable, and only $`m-1`$ is bad. So
for other trees we need a further condition.

**Claim (open).** *Let 0 be a child of the root, and let $`\ell`$ be the longest
bad length. Then slides that keep all star edges longer than $`\ell`$ fixed lead
to a tree that grows, or to one where $`e_\ell`$ is a star edge too and 0 is
again a child of the root.*

The claim has no condition on $`L`$ and $`R`$. We know [no
exception](#checking-systems), and six slides were always enough. It would imply
that slides lead to growth from every tree where 0 is a child of the root.
Indeed, each step makes the longest bad length smaller. In the end there is no
bad length, and the theorem applies. It is also enough that some length
$`c\le R`$ is on the path from 0 to the root, since $`e_c`$ can move to
$`\{-c,0\}`$.

One case is immediate. If $`\ell\in F_\ell`$, then $`e_\ell`$ can move to
$`\{0,\ell\}`$, and 0 stays a child of the root. There is also never a tree
without slides.

**Lemma.** *If $`e_f`$ joins 0 to the root, then the tree grows or $`e_f`$ can
slide.*

Suppose neither holds. Since $`f\le R`$, for every $`x\in F_f`$ other than 0 the
label $`x-f`$ is in range, and so it is in $`F_f`$. Thus
$`F_f=\{0,f,\ldots,kf\}`$ for some $`k`$. Its $`k`$ edges have different lengths
among $`2f,\ldots,kf`$, so $`k=0`$. Then $`f`$ is in $`U`$ or $`Y`$ but not in
$`F_f`$, and the pair $`\{0,f\}`$ gives a slide or growth.

## Sorting upward trees

The condition on the **outer interval** can be almost eliminated
if we can first arrange that all parents point the same way.
In fact the following problem just uses permutations.

Take $m$ free labels $`[1,m]`$ and suppose the root includes
0 and $`[m+1,m+s]`$. Call a permutation $P$ of $`[1,m]`$
*upward* if

```math
 x+P(x)\le m+s\qquad (1\le x\le m).
```

Its representative is the tree with parents $`x+P(x)`$. Again
paths stop on reaching the root. Any tree with this token
map reaches the representative by the [token map argument](#token-maps).

**Upward theorem.** *For every $`s\ge1`$ all upward representatives
are in the star component of the fibre. For $`s\ge3`$ they are
connected to one another even by pairs of slides that end
upward. Allowing arbitrary slides, the bounds for $`s=2,3`$
are $`O(m^3),O(m^4)`$ respectively. For $`s\ge4`$ we can use
$`O(m^2)`$ slides with the pairs restriction.*

For $`s=1`$ the only upward order is decreasing. For
$`s=3`$ and $`m\ge3`$ the test includes
$`6\cdot3^{m-3}`$ token maps, by filling slots from the right.
In the full problem there is just one root label on the right,
and many trees have tokens that must point down.

### An exchange with the unit on the right

Let $`y=x+d`$ and suppose both orders of $`d,e`$ at $`x,y`$
are upward. Starting with $d$ at $x$, slide $e$ from $y$ to
$`\{x,x+e\}`$ and then $d$ to $`\{y,y+d\}`$. This works as
long as the upward path from $`x+e`$ avoids $y$. Indeed $x$
points to $y$ before the first slide, and afterwards $y$
points back to $x$. For $`e>d`$ the path test is automatic.

We will also use $`e=1<d`$ when all tokens strictly between
$x$ and $y$ are larger than $d$. The path from $`x+1`$ then
jumps right over $y$. The moves can always be reversed.

### Growing a suffix

Induct on $m$, sorting the tokens into decreasing order.
An exchange at distance one moves 1 to the right past any
neighbor, since the larger token moves left. Thus we can put
1 last. Suppose the last $k$ slots now contain $`1,\ldots,k`$
in decreasing order. Use

```math
 a=m-k,\qquad y=a+1,\qquad t=k+1.
```

We can rearrange this suffix into **any** upward order by
induction, with the same $s$. Its slots translate to $`[1,k]`$
and its paths stay in the suffix until reaching the root.

Walk $t$ to the right by steps of $t$ while still within
$`[1,a]`$. This works since all other tokens there are
larger, and $`a+t=m+1`$. Write $x$ for the slot reached.
If $`x=a`$ we already have a sorted suffix of size $`k+1`$.
Otherwise

```math
 2\le c=y-x\le t .
```

We will put $c$ at $x$ and 1 at $y$.

- If $`c=t`$, just move 1 to the beginning of the suffix.
- If $`c<t`$, arrange the suffix as $`c,1`$ followed by the
  remaining tokens in decreasing order. This is upward since
  no token is shifted right by more than two slots from
  decreasing order. Exchange $c$ at $y$ with $t$ at $x$ by
  distance $c$. Move 1 one slot left past $t$. Here we use
  $`y+1+t=m+3\le m+s`$.

All tokens strictly between $x$ and $y$ still exceed $t$.
Use the exchange with 1 on the right, then move 1 right from
$x$ to $a$. The last $`k+1`$ slots now contain exactly
$`1,\ldots,k+1`$. For $`c=t`$ simply move 1 to the end.
Otherwise the suffix starts $`1,c,t`$, with the rest in
decreasing order. Exchange $`1,c`$ and undo the preparation of
a suffix starting $`c,1`$, this time on $`k+1`$ slots.
This is still a smaller problem since $`x<a`$ gives $`a\ge2`$.

This completes the induction. All free labels now hang from
$`m+1`$. The [double stars](near-stars.md#double-stars) on $`[0,m+1]`$,
with the ends identified, reach the star at 0.

### A linear preparation

For $`s\ge4`$ prepare $`c,1`$ at the front of a decreasing
list of $n$ tokens directly. Omit 1 for the moment. Token 2
can walk by steps of one or two on the shortened list. Insert
1 between the two slots for a step of one, or just after
both for a step of two. The exchange now has distance two.

For $`c=2`$ walk 2 left by single steps to the beginning.
Otherwise walk 2 left to just after $c$. Jump 2 left over
$c$, then take one step right. In the shortened list this
changes consecutive entries by

```math
 (d,c,2)\ \longrightarrow\ (2,c,d)
 \longrightarrow\ (c,2,d).
```

Repeat until $c$ is first, then walk 2 right by single steps
to the end. Insert 1 after $c$. All entries except these
first two are now in decreasing order.

No token larger than two ever moves more than two slots
right of its original slot on the shortened list. Even when
inserting 1 before it we have $`x+P(x)\le n+4`$. Thus we can
walk 1 between successive insertions, using only a bounded
number of steps per jump since we stay next to 2, plus
$`O(n)`$ steps at the ends. This gives $`O(n)`$ slides for
the preparation. Each growth step now takes $`O(m)`$ slides.

The [checker][upcheck] replays the intermediate trees and
orients them afresh. For $`1\le m\le8`$ it checked all 2,187
orders with $`s=3`$ and 8,193 with $`s=4`$, using 1,219,714
individual slides. It also tests random larger inputs.

```sh
uv run scripts/graceful-sliding/check_upward.py
```

[upcheck]: ../../scripts/graceful-sliding/check_upward.py

### Two adjacent labels in the root

Here is a way through the case $`s=2`$, where keeping the
representatives upward after every exchange is too restrictive.
For example at $`m=4`$, starting at $`(3,4,2,1)`$, even
allowing **all** distance exchanges with upward result only
adds $`(3,4,1,2)`$ and $`(2,4,3,1)`$.

Reflect by $`x\mapsto m+2-x`$ and put $`n=m+1`$.
Use only $`[0,n]`$ with 0 and 1 identified. We must sort
tokens on $`[2,n]`$ that permute $`[1,n-1]`$, with each
token $d$ at a slot $`i\ge d`$ pointing to $`i-d`$.
We want the star at 1.

Take the token $a$ at $n$ and put $`h=n-a`$. Every slot
strictly between $a$ and $n$ is fixed, meaning it has its
own token and points to 0. Indeed consider tokens larger
than $a$ in decreasing order. The slots $`[2,a]`$ have an
instance of the same problem. Sort them by induction, carrying
along any attached trees. If $`h=1`$ we are done. Otherwise
put $`m=n-1`$. We will sort the last slot by placing length
$m$ at $`\{1,n\}`$, leaving a downward instance on $`[2,m]`$.

If $`a=1`$, label $n$ hangs from $m$ by length 1. Put $m$
in place as claimed, then slide the unit edge from $`mn`$
to $`\{m-1,m\}`$.

#### When $h$ is in the sorted part

Suppose $`2\le h\le a`$. Make $h$ lie below the edge
$`\{1,a\}`$. If $`h=a`$ this is already true. Otherwise
move the complementary pair $`h,a+1-h`$ from center 1
to center $a$ on $`[1,a]`$. Use the reverse of the
[single pair path](near-stars.md#double-stars), or the middle singleton
move if the labels coincide. Keep length $`a-1`$ fixed.

Use the following new edges in order. The lengths are
$`a-1,m,a`$ respectively.

```math
 \{h,m\},\qquad \{1,n\},\qquad \{0,a\}.
```

Indeed the first slide takes $n$ along with the branch of $a$
to $m$. The second reattaches this branch, now including $m$,
at $n$. The third takes $a$ and its branch off $n$.
Now 1 and $a$ are connected through the root, so undo the
pair move with these two ends identified. This also carries
$m$ hanging from $h$. The smaller instance is sorted through
$`a-1`$, has all intermediate slots fixed, and has token
$`a-1`$ at $m$.

#### When $h$ is beyond the sorted part

Suppose $`h>a\ge2`$ and put $`b=h-1\ge a`$.
Use the two rows of new edges in order, **omitting the two
parenthesized moves** for $`b=a`$.

```math
 \begin{array}{cccc}
 \{a,n\} & \{h,m\} & \{1,n\} & \{b,m\} \\[2pt]
 (\{a,m\}) & \{0,h\} & (\{b-a,b\}) & \{1,a\}
 \end{array}
```

The first edge puts $h$ below $n$ and both below $a$.
Again move the branch at $a$ to $m$ and reattach through
$n$. Move the branch of $h$ containing $m$ to $b$.
For $`b>a`$, also move the branch at $b$ to $a$.
In either case $a$ now has $h$ below it, so its edge of
length $h$ can go to $`\{0,h\}`$. For $`b>a`$ the leaf $b$
can now point down by length $a$. Finally the branch at $m$
contains $a$, giving the last slide.

The smaller instance has token $b$ at $m$. If $`b>a`$
the slot $b$ has token $a$, while $`[2,a]`$ is already
sorted in both cases. This completes the induction.

#### Counting slides for two root labels

After sorting the prefix, call the remaining cost $`F(a,h)`$.
The cases $`h=1`$ and $`a=1`$ cost at most two slides.
When $`2\le h\le a`$ the pair operation costs $`O(a)`$ by
subtractive Euclid, and we recurse with $`(a-1,h)`$.
At $`h=a+1`$ the constant cost moves leave $`(a,a)`$.
Thus $`F(a,h)=O(a^2)`$ for $`h\le a+1`$.

For $`h>a+1`$ the remaining two calls are
$`(a,h-1-a)`$ and $`(h-1,a)`$. The second costs $`O(h^2)`$.
The first decreases $h$ until the earlier bound applies.
Thus in this range $`F(a,h)=O(h^3)`$. In the original
recursion sorting successive prefixes, the gaps $h$ sum to
$`n-1`$ and there are at most $n$ prefixes. The total cost
is $`O(n^3)`$.

This gives a polynomial cost for $`s=3`$ too, if we allow
intermediate trees of arbitrary shape. To prepare a suffix
starting $`c,1`$ followed by decreasing entries, sort that
target and reverse the path. First move 1 to the end. Every
token now fits the upward bound for just **two** root labels
on the right. Apply the two-label result on the suffix.
It uses no label to the left of the suffix. This gives
$`O(m^4)`$ slides over all growth steps.

The [two-label checker][twocheck] verifies 252,863 slides for
all 2,047 downward trees through $`n=12`$. It also checks 40
larger examples. The decreasing chain of tokens from $n$ to 1,
with all other slots fixed, enumerates the inputs.

```sh
uv run scripts/graceful-sliding/check_two_roots.py
```

[twocheck]: ../../scripts/graceful-sliding/check_two_roots.py

### Separated descending cycles

Call a nontrivial cycle **descending** if it has one excedance.
Write it in increasing order from $a$ to $d$. Each label after
$a$ has the previous label as its token, and $a$ has token $d$.
Call $`[a,d]`$ its interval.

**Theorem.** *Suppose there are $k$ nontrivial cycles, all descending
and with disjoint intervals. Order them from left to right. For
each interval $`[a,d]`$ suppose neither $`d+1`$ nor $`a+d`$ starts
a later interval other than the last. Then the tree reaches the
star at 0 in $`O(N+kN^3)`$ slides.*

In particular the extra condition is vacuous for one or two cycles.
Two cycles can have an unbounded number of displaced labels.

#### The attachment outside the interval

Use downward parents except for each $a$, which must go to $`a+d`$.
To see that these choices work, follow the path from $`a+d`$ until
it reaches $`[0,d]`$, counting $N$ as 0. A fixed label takes us to
0. A start of the last interval also leads to 0 since its parent
is beyond the last cycle. In every other case we step down by more
than $d$, arriving at a label $`r<a`$. This proves acyclicity
since each increase is followed by a return strictly below its
starting point. Similarly the path from $`d+1`$ goes to 0
without visiting any label in $`[1,d]`$.

Clear the cycles from left to right. Thus the current cycle is
the first one and every previous interval is fixed at 0. Delete
lengths 1 through $d$. Each remaining tree meets $`[0,d]`$
exactly once. Contract these trees. In this picture length $d$
links $a$ to $r$, and its position 1 would link 1 to 0.
These two facts about the outside trees are all we will use.

We will move length $d$ to position 1 and leave lengths
$`1,\ldots,d-1`$ pointing down from the distinct slots
$`2,\ldots,d`$. The [two-label theorem][two-root] then sorts
these lengths to the star at 1 on $`[1,d]`$. Slide length $d$
to $`\{0,d\}`$, and slide $`d-1,\ldots,1`$ in that order back
to 0. Each step moves the remaining branch at 1 through its
largest label. This clears the interval without moving a longer
edge. The cost per cycle is $`O(d^3)`$.

[two-root]: #two-adjacent-labels-in-the-root

#### Moving the attachment to 1

Write $`(i,x)`$ for setting $`p_i=x`$, and $S$ for the slide
$`(d,1)`$. Before $S$ we regard the link $`\{a,r\}`$ as
a fixed chord. The slide is legal precisely when the chord
lies on the path from 1 to 0. After $S$ we have 1 and 0
identified.

For $`a=1`$ we are already done. If $`r=0`$, use $`(i,1)`$
for $`i=1,\ldots,a-1`$ in order, then $S$. This is the
same branch move as above, in reverse. This case alone proves
the assertion for [one excedance](#one-excedance).

Here are all the other cases with $`a\ge3`$ except
$`(a,r)=(3,2),(4,2)`$. Use $S$ at the end of each.

- For $`r=1`$ do $`(1,a-1)`$. This pulls 1 under $a$.
- For $`r=a-1`$ do $`(a-1,1),(1,a-2)`$. The first
  slide brings both chord endpoints under 1. The second
  reattaches through $`a-1`$, leaving 1 under $a$.
- For $`2\le r\le a-3`$, use [Euclid](near-stars.md#double-stars)
  in reverse on $`[0,a-1]`$ to put the pair $`1,a-2`$
  at center $`a-1`$. The chord carries $a$ along at $r$.
  Do $`(a-1,1),(1,a-3)`$. The first slide takes this
  pair and its center to $a$ via 1. The second points
  $`a-2`$ down. The two slots $`1,a-1`$ are below $a$.
- For $`r=a-2`$ and $`a\ge7`$ use
  $`(1,1),(a-2,2),(2,a-4)`$. This puts 1 under 2, then
  $a$ below 2, then the whole branch under $`a-4`$ via $r$.
  For $`a=5,6`$ respectively use
  $`(1,1),(2,2),(4,1)`$ and $`(1,1),(2,1),(3,3)`$.
  In both cases 1 ends up below $a$, with $r$ still at 0.

In each case after $S$ all slots above 1 point down, as seen
by tracing the branches just moved.

For $`(a,r)=(3,2),(4,2)`$, let $b$ follow $a$ in the cycle.
Use the indicated row from left to right.

```math
\begin{array}{cl}
 b=a+1 & (1,a), S, (1,a-1) \\[2pt]
 b>a+2 & (1,1),(2,a), S,(2,a-2) \\[2pt]
 (a,b)=(3,5) & (2,1),(1,4), S,(1,1) \\[2pt]
 (a,b)=(4,6) & (3,3),(2,1),(4,0),(1,1), S
\end{array}
```

One can check the rows on $`[0,b]`$ alone. Initially $b$ hangs
from $`b-a`$ by length $a$, and all other labels except $a$
are at 0. In the first row $b$ hangs from 1, so the unit slide
attaches it to $a$. In the second, $`a+2`$ is fixed.
The first two slides put 1 under 2 and attach the branch
through $a$ at $`a+2`$. In the third row the chord ends and
5 move below 1 and then 5 attaches to 4. In the last row
3 first attaches to 6. The next slide takes this whole branch
to 1 via 3. Length 4 can now move to 0 via 4, putting 1
below 2 after the unit slide.

#### When the chord is the first unit pair off 0

It remains to handle $`a=2,r=1`$. Take the largest $k$ such
that the cycle starts with $`2,3,\ldots,k`$. Thus
$`3,\ldots,k`$ hang from 1, and $`k+1`$ is fixed at 0
or represents 0 when $`k=d`$.

Do $`(1,k)`$. This attaches the whole branch of 1 via $k$.

- If $`k=2`$, finish with $`S,(1,1)`$.
- If $`k=3`$, do $`(2,0),(1,2),S`$. This pulls 1
  under 2 and attaches 3 to 2.
- Otherwise do $`(k-1,0),(k-2,2),S,(1,1)`$. The branch
  at 1 moves to 0 via $`k-1`$, then 2 and 1 move to $k$
  via 2. After $S$, the branch at $k$ contains 2 and can
  move back to 1.

All three endings meet the required downward condition.

The [checker][desc-check] rebuilds the full tree after each slide.
With all displaced labels at most 11, it tested 8,045 inputs and
810,617 slides. This includes 957 cycles with $`r>0`$. It also
tests larger examples with this interaction forced.

```sh
uv run scripts/graceful-sliding/check_descending.py
```

[desc-check]: ../../scripts/graceful-sliding/check_descending.py

## Computational checks

### Checking chains

The [pulling checker][pulling] tests the results on [pulling an end label
home](#pulling-an-end-label-home). For each tree and its reflection it takes a
shortest sequence, checks the target tree and the lemma on the pieces, and then
hangs pieces on the root or turns the only nested piece where this is needed and
possible. It also looks for any chain, and tries the parallelogram slides for
every length. All slides are replayed. For the trees without a chain where
hanging pieces is not enough, it searches for the least number of slides of free
lengths to a tree with a chain.

Here are all trees where $`e_m`$ is at neither staircase position. The column
"Hanging" counts trees without a chain for which hanging pieces on the root is
enough. The next two columns split the other trees by the number of slides, and
"Turning" counts those among them where turning one piece is enough.

| $`L,R`$ | $`m`$ | Trees | Chain | Hanging | One slide | Two or three | Turning |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1, 2 | 6 | 616 | 576 | 22 | 15 | 3 | 4 |
| 1, 2 | 7 | 3,644 | 3,345 | 140 | 145 | 14 | 59 |
| 1, 2 | 8 | 24,130 | 22,138 | 951 | 1,000 | 41 | 294 |
| 1, 2 | 9 | 173,312 | 157,436 | 7,408 | 8,206 | 262 | 2,103 |
| 2, 2 | 7 | 12,952 | 11,928 | 602 | 410 | 12 | 168 |
| 2, 2 | 8 | 92,716 | 84,652 | 4,424 | 3,590 | 50 | 1,056 |
| 1, 3 | 8 | 87,642 | 79,408 | 4,622 | 3,457 | 155 | 1,368 |

The other modes take $`L+R\le7`$. In `random` the edges are placed at random,
longest first. In `hard` the trees are changed step by step to have only long
chains or none, and only trees without a chain with $`n\le8`$ count. It can meet
the same tree more than once. The numbered columns give the number of slides.

| Mode | $`m`$ | Trees | Chain | Hanging | 1 | 2 | 3 | 4 | More | Turning |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| random | 10–20 | 3,687,070 | 3,321,348 | 200,005 | 161,435 | 4,060 | 213 | 9 | 0 | 39,061 |
| random | 20–45 | 1,197,440 | 1,111,246 | 50,726 | 34,996 | 463 | 9 | 0 | 0 | 7,892 |
| hard | 6–10 | 4,463,103 | 0 | 2,528,059 | 1,871,083 | 62,539 | 1,350 | 58 | 14 | 625,623 |
| hard | 10–20 | 2,243,808 | 1,433 | 1,218,037 | 1,014,894 | 9,205 | 234 | 5 | 0 | 265,104 |
| hard | 20–45 | 212,794 | 1,466 | 130,088 | 80,849 | 391 | 0 | 0 | 0 | 19,536 |

The number of samples depends on the machine.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_pulling.cpp \
    -o /tmp/pulling
/tmp/pulling all 1 2 9
/tmp/pulling all 2 2 8
/tmp/pulling all 1 3 8
/tmp/pulling random 1 10 20 50
/tmp/pulling random 2 20 45 50
/tmp/pulling hard 1 6 10 50
/tmp/pulling hard 2 10 20 50
/tmp/pulling hard 3 20 45 50
```

[pulling]: ../../scripts/graceful-sliding/check_pulling.cpp

### Checking end slides

Another [checker][endpaths] looks for the least number of [end
slides](#slides-along-the-paths-of-the-end-labels) that bring 1 or $`m`$ below
$`e_m`$. If there are none, it lists the whole class of the stuck tree and
checks the lemma on the largest branch, also after a reflection. It can also use
$`m`$ alone, or all slides except those of $`e_m`$ as in the [fixed edge
claim](#what-is-left-of-the-staircase-induction). Each path that it finds is
replayed.

The table again has all trees where $`e_m`$ is at neither staircase position.
"Freed" counts the stuck trees from which one slide of some other edge leads to
a tree that is not stuck. "Shape" counts those with the label $`u`$ described
above. The last column is for all slides except those of $`e_m`$. It gives the
largest number that was needed. There was no stuck tree in that mode.

| $`L,R`$ | $`m`$ | Trees | Stuck for $`m`$ alone | Stuck | Freed | Shape | Most, $`e_m`$ fixed |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1, 2 | 7 | 3,644 | 46 | 9 | 8 | 7 | 5 |
| 1, 2 | 8 | 24,130 | 214 | 26 | 24 | 24 | 3 |
| 1, 3 | 8 | 87,642 | 678 | 106 | 104 | 106 | 4 |
| 2, 2 | 8 | 92,716 | 805 | 8 | 8 | 0 | 4 |
| 2, 3 | 8 | 231,882 | 1,588 | 97 | 95 | 96 | 4 |
| 3, 3 | 8 | 479,580 | 2,238 | 0 | 0 | 0 | 4 |
| 1, 2 | 9 | 173,312 | 1,257 | 150 | 130 | 150 | 4 |
| 2, 2 | 9 | 729,924 | 4,905 | 0 | 0 | 0 | 4 |
| 1, 4 | 9 | 1,739,796 | 8,079 | 1,078 | 1,019 | 1,041 | 4 |
| 3, 3 | 9 | 4,333,588 | 22,165 | 72 | 72 | 0 | 4 |
| 2, 5 | 9 | 7,093,292 | 31,987 | 30 | 30 | 0 | 4 |
| 3, 4 | 9 | 8,076,516 | 37,700 | 124 | 124 | 0 | 4 |

There are 8,250 stuck trees in 17 lists, which are the twelve above and those
with $`(L,R,m)=(1,3,9),(2,3,9),(1,2,10),(1,3,10),(2,2,10)`$. We sort them by the
first of these properties that some tree of their class has.

| Property | Stuck trees |
| :--- | ---: |
| main shape | 7,507 |
| edge $`\{1,m\}`$ | 322 |
| 1 and $`m`$ in one branch of the root | 344 |
| 1 and $`m`$ always in different branches | 77 |

Here each class has a tree where the paths from 1 and $`m`$ to the root have at
most three edges. In larger samples there was also a class that needs four. The
program checks the joint branch lemma on every class too.

There are also no stuck trees in the 81 lists with $`3\le m\le8`$,
$`L\le R\le m`$ and $`m-2\le L+R\le m+3`$. With $`e_m`$ fixed, three lists for
$`m=10`$ have no stuck tree either. They have $`(L,R)=(1,2),(1,3),(2,2)`$ and
13,370,090 trees together.

The next table is for larger $`m`$. Here $`L+R`$ is at least $`m`$ plus the
given number, and at least 3. In `random` the edges are placed at random,
longest first. In `hard` such trees are changed step by step to need many
slides, and it can meet the same tree more than once. Every search ran to its
end.

| Mode | $`m`$ | $`L+R-m`$ | Trees, end slides | Stuck | Freed | Trees, $`e_m`$ fixed | Stuck | Most |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| hard | 7–12 | –6 | 15,894,748 | 3,965 | 3,903 | 7,657,814 | 0 | 6 |
| hard | 10–20 | –14 | 11,143,150 | 1,333 | 1,310 | 3,287,922 | 0 | 5 |
| hard | 20–40 | –35 | 6,325,898 | 215 | 213 | 718,023 | 0 | 4 |
| random | 10–30 | –25 | 4,580,681 | 3,779 | 3,519 | 1,967,301 | 0 | 5 |

The number of samples depends on the machine.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_end_paths.cpp \
    -o /tmp/endpaths
/tmp/endpaths all 2 3 4 9
/tmp/endpaths all 1 3 4 9
/tmp/endpaths all 0 3 4 9
/tmp/endpaths all 0 2 2 10
/tmp/endpaths hard 2 1 7 12 -6 45
/tmp/endpaths hard 2 2 10 20 -14 45
/tmp/endpaths hard 2 3 20 40 -35 45
/tmp/endpaths random 2 4 10 30 -25 45
/tmp/endpaths hard 0 1 7 12 -6 45
/tmp/endpaths hard 0 2 10 20 -14 45
/tmp/endpaths hard 0 3 20 40 -35 45
/tmp/endpaths random 0 4 10 30 -25 45
```

[endpaths]: ../../scripts/graceful-sliding/check_end_paths.cpp

### Checking growth

The [growth checker][growth] tests the results on [enlarging the
branch](#enlarging-the-branch-of-the-longest-free-edge) $`F_m`$. For each tree
with $`1,m\notin F_m`$ it first slides only edges outside $`F_m`$ until a growth
slide is possible. If there is no such way, it also slides edges inside
$`F_m`$, and looks for an exchange or a detour. If this fails too, it searches
for the least number of slides to a tree where $`F_m`$ is larger or contains 1
or $`m`$. It replays all growth slides, exchanges and detours, and both escapes
of the theorem on the main shape. For trees of the main shape without growth it
also looks for a chain that pulls 2 or $`m-1`$ inside $`F_m`$, and replays it.

Here are all trees in some small cases. The numbered columns give the number of
slides before the exchange or detour. In the trees of the last column neither of
them can be reached without changing the set $`F_m`$.

| $`L,R`$ | $`m`$ | Trees | No growth | 0 | 1 | Neither |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1, 2 | 9 | 108,380 | 3 | 3 | 0 | 0 |
| 1, 2 | 10 | 859,349 | 32 | 30 | 2 | 0 |
| 1, 2 | 11 | 7,265,510 | 212 | 209 | 3 | 0 |
| 1, 3 | 8 | 58,671 | 8 | 8 | 0 | 0 |
| 1, 3 | 9 | 471,705 | 25 | 24 | 1 | 0 |
| 1, 3 | 10 | 3,989,874 | 160 | 158 | 2 | 0 |
| 1, 4 | 9 | 1,223,651 | 43 | 41 | 2 | 0 |
| 1, 4 | 10 | 11,416,524 | 551 | 544 | 3 | 4 |
| 2, 3 | 8 | 159,944 | 10 | 9 | 1 | 0 |
| 2, 3 | 9 | 1,351,667 | 55 | 55 | 0 | 0 |

There is one tree without growth for $`(L,R,m)=(1,2,7)`$ and one for
$`(1,2,8)`$, both with an exchange or detour at once, and none for
$`(1,2,6)`$, $`(2,2,8)`$, $`(2,2,9)`$, $`(2,2,10)`$, $`(2,5,9)`$, $`(3,3,8)`$,
$`(3,3,9)`$ and $`(3,4,9)`$. These 20 lists have 46,142,938 trees together. All
1,101 trees without growth have the main shape with $`u`$ in one of the two
ranges left by the theorem. From each of the four trees in the last column, five
slides enlarge $`F_m`$ or bring in an end label.

None of these cases is critical. The mode `needed` samples critical cases, where
$`L+R`$ exceeds its least value by at most the given number. It starts with
random trees and enlarges $`F_m`$ step by step, so it can meet a tree more than
once.

| $`m`$ | $`L+R`$ above least | Cases | Trees | No growth | 0 | 1 | Neither |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 10–12 | 4 | 36 | 17,630,779 | 0 | 0 | 0 | 0 |
| 11–14 | 6 | 155 | 16,062,099 | 0 | 0 | 0 | 0 |
| 13–17 | 4 | 256 | 15,392,467 | 2,197 | 2,197 | 0 | 0 |
| 16–20 | 3 | 170 | 14,839,127 | 6,496 | 6,490 | 6 | 0 |
| 19–23 | 2 | 75 | 15,027,762 | 7,581 | 7,581 | 0 | 0 |
| 22–24 | 1 | 17 | 15,183,142 | 6,157 | 6,156 | 1 | 0 |
| 23–30 | 2 | 72 | 12,909,385 | 3,448 | 3,447 | 1 | 0 |
| 25–40 | 6 | 560 | 9,507,875 | 1,666 | 1,666 | 0 | 0 |

Here too all trees without growth have the main shape with $`u`$ in one of the
two ranges. But this only says that random trees rarely have another shape. The
mode `planted` takes the same critical cases, and it starts with trees where
$`1,\ldots,K`$ and $`m-K+1,\ldots,m`$ hang on one label, which hangs on the root
by length $`m-K`$. The column "other" counts the trees without growth that do
not have this shape for any $`K`$.

| $`K`$ | $`m`$ | $`L+R`$ above least | Trees | No growth | Other | 0 | 1 | Neither |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 23–30 | 2 | 10,567,534 | 228,010 | 0 | 227,987 | 23 | 0 |
| 2 | 15–24 | 3 | 11,817,187 | 51,533 | 1,329 | 51,526 | 7 | 0 |
| 3 | 16–22 | 4 | 10,503,206 | 14,382 | 4,391 | 14,375 | 7 | 0 |
| 3 | 20–30 | 3 | 10,203,517 | 22,923 | 8,668 | 22,916 | 7 | 0 |
| 3 | 20 | 0 | 11,799,180 | 47,741 | 13,895 | 47,736 | 5 | 0 |
| 3 | 19–21 | 1 | 11,327,547 | 38,898 | 12,827 | 38,849 | 49 | 0 |
| 4 | 18–30 | 4 | 8,771,435 | 6,709 | 1,963 | 6,709 | 0 | 0 |
| 5 | 16–30 | 5 | 7,810,135 | 2,975 | 662 | 2,975 | 0 | 0 |

If a detour may only use $`d=b`$, some of these trees have neither an exchange
nor a detour. For example, take $`L=1`$, $`R=5`$, $`m=20`$ and the lower ends
9, 9, 10, 5, 3, 2, 1, 9, 7, 8, 8, 8, 12, 0, 0, 7, 8, 4, 6 and 5 for the lengths
$`1,\ldots,20`$.

The mode `walk` starts with such trees too, and then walks among trees without
growth. It prefers trees with few exchanges and detours, and only tests those
where there are very few. For $`K=1`$ it walks only among trees of the main
shape.

| $`K`$ | $`m`$ | $`L+R`$ above least | Trees | 0 | 1 | Neither |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| 1 | 23–25 | 0 | 241,978 | 234,215 | 7,763 | 0 |
| 1 | 20–24 | 1 | 298,655 | 289,964 | 8,673 | 0 |
| 1 | 16–20 | 2 | 453,517 | 444,447 | 9,070 | 0 |
| 2 | 17–22 | 1 | 75,744 | 75,258 | 486 | 0 |
| 3 | 20–22 | 1 | 35,236 | 35,074 | 162 | 0 |
| 3 | 17–20 | 2 | 19,480 | 19,257 | 223 | 0 |
| 4 | 20–26 | 2 | 7,538 | 7,494 | 44 | 0 |

In the second row 18 trees need two slides before. The [tree with long
moves](#trees-without-growth) comes from another walk of this kind, with
$`K=3`$ and $`20\le m\le22`$. For this tree the program confirms that there is
no growth, exchange or detour, and that four slides are the minimum. So these
samples cannot exclude further exceptions. The mode `walkall` also allows cases
that are not critical. For $`m=15`$ and $`L+R=3`$ it met trees with neither an
exchange nor a detour 239 times in 1,027,593 tests.

The mode `climb` samples trees with small $`L+R`$ in the same way as `needed`.
Among 171,942,215 trees with $`7\le m\le40`$ it met 144,594 without growth.
Three of them, all with $`m=10`$, have neither an exchange nor a detour, and for
the others at most two slides were needed before. Here 55 trees without growth
do not have the main shape with $`u`$ in these ranges. In all modes that take a
time, the number of samples depends on the machine.

For $`L=1`$ and $`R=2`$ we also tested all trees with the main shape where
$`F_m`$ contains [all free labels](#pulling-a-label-inside-the-branch) but
1, 3, 4 and $`m`$. The next columns give the number of slides before an exchange
or detour.

| $`m`$ | Trees | 0 | 1 | 2 | 3 | 4 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 11 | 34 | 33 | 1 | 0 | 0 | 0 |
| 12 | 131 | 127 | 4 | 0 | 0 | 0 |
| 13 | 597 | 589 | 8 | 0 | 0 | 0 |
| 14 | 2,967 | 2,907 | 60 | 0 | 0 | 0 |
| 15 | 17,453 | 17,118 | 334 | 1 | 0 | 0 |
| 16 | 108,792 | 106,598 | 2,184 | 10 | 0 | 0 |
| 17 | 763,066 | 751,518 | 11,533 | 15 | 0 | 0 |
| 18 | 5,767,874 | 5,686,367 | 81,396 | 102 | 6 | 3 |

For $`m=18`$ there are 81,507 trees without an exchange or detour at once. Of
these, 73,511 have a chain that pulls 2 or $`m-1`$, always with at most two
slides, and 7,996 have none.

The mode `middle` allows all sets $`F_m`$ with $`1,3,4,m\notin F_m`$, where 1
and $`m`$ hang on 3, and 3 and 4 hang on the root by lengths $`m-1`$ and
$`m-2`$. For $`m=12,13,14`$ every tree without growth leads to an exchange or
detour. For $`m=15`$ there are 65,323,506 trees, and 295,541 have no growth.
Twelve of these have neither an exchange nor a detour, and need three or four
slides to a larger $`F_m`$ or an end label. This case is not critical.

The mode `outer` tests the induction on the [outer
intervals](#smaller-outer-intervals). It takes all trees with $`e_m`$ at no
staircase position, and counts the slides to a tree with $`e_m`$ at such a
position or without an edge at some extreme label.

| $`L,R`$ | $`m`$ | 0 | 1 | 2 | 3 | 4 | 5 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1, 2 | 9 | 0 | 64,932 | 87,436 | 19,951 | 977 | 16 |
| 1, 3 | 9 | 173,312 | 235,680 | 220,518 | 63,867 | 2,989 | 24 |
| 1, 4 | 8 | 87,642 | 64,331 | 41,109 | 9,723 | 429 | 0 |
| 1, 5 | 8 | 203,234 | 93,319 | 48,100 | 12,680 | 526 | 13 |
| 2, 2 | 9 | 346,624 | 263,922 | 104,702 | 14,198 | 472 | 6 |
| 2, 3 | 8 | 156,228 | 61,683 | 12,956 | 998 | 17 | 0 |
| 2, 4 | 8 | 347,474 | 85,734 | 14,025 | 1,119 | 16 | 0 |
| 3, 3 | 8 | 371,048 | 92,768 | 14,678 | 1,070 | 16 | 0 |

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_growth.cpp \
    -o /tmp/growth
/tmp/growth all 1 4 10
/tmp/growth needed 1 10 12 4 55
/tmp/growth needed 2 11 14 6 55
/tmp/growth needed 3 13 17 4 55
/tmp/growth needed 4 16 20 3 55
/tmp/growth needed 5 19 23 2 55
/tmp/growth needed 6 22 24 1 55
/tmp/growth needed 7 23 30 2 55
/tmp/growth needed 8 25 40 6 55
/tmp/growth planted 1 1 23 30 2 55
/tmp/growth planted 2 2 15 24 3 55
/tmp/growth planted 3 11 16 22 4 55
/tmp/growth planted 3 12 20 30 3 55
/tmp/growth planted 3 15 20 20 0 55
/tmp/growth planted 3 16 19 21 1 55
/tmp/growth planted 4 4 18 30 4 55
/tmp/growth planted 5 5 16 30 5 55
/tmp/growth walk 1 2 23 25 0 50
/tmp/growth walk 1 3 20 24 1 50
/tmp/growth walk 1 4 16 20 2 50
/tmp/growth walk 2 5 17 22 1 50
/tmp/growth walk 3 6 20 22 1 50
/tmp/growth walk 3 7 17 20 2 50
/tmp/growth walk 4 8 20 26 2 50
/tmp/growth walkall 1 1 15 15 0 50
/tmp/growth climb 1 7 10 8 55
/tmp/growth climb 2 9 13 8 55
/tmp/growth climb 3 12 20 8 55
/tmp/growth climb 4 20 40 8 55
/tmp/growth climb 5 9 14 20 55
/tmp/growth climb 6 15 30 40 55
/tmp/growth climb 7 13 17 6 55
/tmp/growth climb 8 14 18 5 55
/tmp/growth family 18
/tmp/growth middle 15
/tmp/growth outer 1 2 9
/tmp/growth tree 1 5 20 9 9 10 5 3 2 1 9 7 8 8 8 12 0 0 7 8 4 6 5
/tmp/growth tree 1 5 21 4 13 9 14 3 2 1 8 17 4 8 8 8 11 0 10 9 8 7 6 4
```

[growth]: ../../scripts/graceful-sliding/check_growth.cpp

### Checking clearing and hooks

The [clearing checker][clearing] tests the [clearing
claim](#smaller-outer-intervals) and the [hook claim](#wide-staircases).

The mode `all` lists all trees of a fibre. We tested $`5\le m\le8`$ for
$`(L,R)=(1,2)`$, $`(1,3)`$, $`(1,4)`$, $`(1,5)`$, $`(2,2)`$, $`(2,3)`$,
$`(3,2)`$ and $`(3,3)`$, then $`m=9`$ for all of these but the last, and
$`m=10`$ for $`(1,2)`$ and $`(1,3)`$. These 41 fibres have 38,643,482 trees.
From each tree, slides that never add an edge at $`m+R`$ lead to one without
edges at $`m+R`$ or with $`e_m`$ at a staircase position. They also lead to one
with at most one edge at $`m+R`$ or with $`e_m`$ at such a position. This is the
condition that we need for $`L=1`$ and $`R=2`$.

The mode `rigid` looks for larger exceptions. It fixes a set of lengths at
$`m+R`$ that satisfies the conditions of the lemma, and never moves these edges
or uses $`m+R`$ for the others. An *escape* is a slide of a fixed edge, or of
$`e_m`$ to a staircase position. The program changes the tree at random, and
prefers trees without an escape where few slides lead to a tree with one. Then
it searches for the nearest escape.

| $`L,R`$ | $`m`$ | Trees without escape | 1 | 2 | 3 | 4 | Stuck |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| $`L+R\ge4`$ | 8–11 | 1,859,757 | 429,372 | 1,283,260 | 40,041 | 352 | 0 |
| $`L+R\ge4`$ | 11–15 | 696,447 | 162,308 | 507,547 | 7,516 | 17 | 0 |
| $`L+R\ge4`$ | 15–24 | 277,461 | 70,096 | 191,892 | 497 | 0 | 0 |
| $`L+R\ge4`$ | 24–40 | 68,517 | 17,687 | 46,592 | 43 | 0 | 0 |
| 1, 2, two or more fixed | 8–13 | 4,569,316 | 1,922,856 | 2,142,854 | 46,245 | 0 | 0 |
| 1, 2, two or more fixed | 13–20 | 901,235 | 282,092 | 511,879 | 1,608 | 0 | 0 |
| 1, 2 | 8–13 | 2,729,006 | 950,098 | 1,543,265 | 73,972 | 21 | 0 |
| 1, 2 | 13–20 | 398,395 | 98,384 | 270,810 | 4,154 | 0 | 0 |

The numbered columns give the slides to the nearest escape. We only searched
from the trees with few such slides, so these columns do not add up to the third
one. The number of samples depends on the machine, here and below.

The last two modes test systems with sets $`U`$, $`Y`$ and $`C`$. The mode
`systems` takes all of them for given $`L`$, $`R`$ and $`m`$, and `sample` takes
random ones with $`|U|\le7`$. The numbered columns give the slides to the
nearest tree that grows or has a hook. Here $`L+R`$ is between $`m-2`$ and
$`m`$, and for $`m=30`$ up to $`m+2`$.

| $`m`$ | Without 1 in $`Y`$: trees | 0 | 1 | 2 | With 1 in $`Y`$: trees | 0 | 1 | 2 | 3 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 45,784,954 | 45,302,995 | 481,589 | 370 | 45,662,751 | 45,652,240 | 10,263 | 248 | 0 |
| 10 | 56,839,448 | 56,831,818 | 7,630 | 0 | 56,769,938 | 56,734,446 | 35,262 | 222 | 8 |
| 14 | 67,262,765 | 67,262,653 | 112 | 0 | 68,441,774 | 68,440,597 | 1,177 | 0 | 0 |
| 20 | 73,557,038 | 73,557,036 | 2 | 0 | 75,615,170 | 75,615,152 | 15 | 3 | 0 |
| 30 | 75,776,691 | 75,776,691 | 0 | 0 | 79,283,458 | 79,283,458 | 0 | 0 | 0 |

In these samples every tree leads to one that grows. The same holds for all
systems with $`m=7`$ and $`(L,R)=(1,4)`$, $`(2,3)`$, $`(3,2)`$, $`(4,1)`$ or
$`(3,3)`$. Below the bound this often fails. For $`m=10`$ and $`4\le L+R\le7`$
it failed for 87 of 26,403 sampled systems with $`1\in U`$, and 12 of these 87
had $`L+R=7`$.

For whole trees we used the mode `all` of the [growth
checker](#checking-growth). Besides the cases there, we took $`m=7`$ with
$`(L,R)=(1,6)`$, $`(2,5)`$, $`(3,4)`$, $`(3,5)`$, $`(4,4)`$, then $`m=8`$ with
$`(2,5)`$, $`(3,4)`$, $`(4,4)`$, $`(3,5)`$, $`(2,6)`$, $`(4,5)`$, and $`m=9`$
with $`(3,5)`$ and $`(4,4)`$. Every one of these 26,435,613 trees leads to a
growth slide, after at most three slides.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_clearing.cpp \
    -o /tmp/clearing
/tmp/clearing all 1 3 10
/tmp/clearing rigid 0 1 8 11 55
/tmp/clearing rigid 0 2 11 15 55
/tmp/clearing rigid 0 3 15 24 55
/tmp/clearing rigid 0 8 24 40 55
/tmp/clearing rigid 1 4 8 13 55
/tmp/clearing rigid 1 5 13 20 55
/tmp/clearing rigid 2 6 8 13 55
/tmp/clearing rigid 2 7 13 20 55
/tmp/clearing sample 0 1 8 7 6 8 50
/tmp/clearing sample 1 2 8 7 6 8 50
/tmp/clearing sample 0 3 10 7 8 10 50
/tmp/clearing sample 1 4 10 7 8 10 50
/tmp/clearing sample 0 5 14 7 12 14 50
/tmp/clearing sample 1 6 14 7 12 14 50
/tmp/clearing sample 0 7 20 7 18 20 50
/tmp/clearing sample 1 8 20 7 18 20 50
/tmp/clearing sample 0 15 30 7 28 32 50
/tmp/clearing sample 1 16 30 7 28 32 50
/tmp/clearing sample 0 9 10 7 4 7 50
/tmp/clearing systems 0 2 3 7
/tmp/clearing systems 1 2 3 7
```

[clearing]: ../../scripts/graceful-sliding/check_clearing.cpp

### Checking systems

The [prover][systems-z3] shows that systems with few labels lead to growth, for
all $`m`$. We take $`m\in U`$. A tree here is a tree on the root and $`U`$
without labels or lengths. The table says how many trees need which number of
slides, for the worst numbers and the worst set $`X`$ of root labels. The goal
is a tree that grows, or a good tree as defined for the theorem on [few
labels](#few-labels-outside-the-branch).

| $`\lvert U\rvert`$ | Condition | Goal | Trees | 0 | 1 | 2 | 3 | 4 | 5 |
| ---: | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | none | grows | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| 2 | none | grows | 3 | 2 | 1 | 0 | 0 | 0 | 0 |
| 3 | $`L+R\ge m-2`$ | good | 16 | 14 | 1 | 1 | 0 | 0 | 0 |
| 4 | $`L+R\ge m-2`$ | good | 125 | 93 | 28 | 4 | 0 | 0 | 0 |
| 5 | $`L+R\ge m-2`$ | good | 1,296 | 785 | 403 | 96 | 12 | 0 | 0 |
| 6 | $`L+R\ge m-2`$ | good | 16,807 | 8,729 | 6,480 | 1,315 | 229 | 54 | 0 |
| 3 | $`L+R\ge m-2`$ | grows | 16 | 8 | 6 | 2 | 0 | 0 | 0 |
| 4 | $`L+R\ge m-2`$ | grows | 125 | 48 | 55 | 19 | 3 | 0 | 0 |
| 3 | $`m`$ a child of the root | grows | 8 | 3 | 4 | 1 | 0 | 0 | 0 |
| 4 | $`m`$ a child of the root | grows | 50 | 14 | 20 | 15 | 1 | 0 | 0 |
| 5 | $`m`$ a child of the root | grows | 432 | 81 | 140 | 164 | 44 | 3 | 0 |
| 6 | $`m`$ a child of the root | grows | 4,802 | 618 | 1,357 | 1,926 | 746 | 146 | 9 |

The condition on $`L+R`$ is needed. For $`L+R\ge m-3`$ and $`X=\emptyset`$ there
is one tree with $`|U|=3`$, and there are four with $`|U|=4`$, for which four
slides are not enough for some numbers.

```sh
uv run scripts/graceful-sliding/prove_small_systems.py 2 any all+ 2
uv run scripts/graceful-sliding/prove_small_systems.py 6 2 step 4 9
uv run scripts/graceful-sliding/prove_small_systems.py 6 any root+ 5 9
uv run scripts/graceful-sliding/prove_small_systems.py 4 3 all 4 9
```

The [checker][systems] takes random systems with [root
labels](#systems-with-root-labels) and $`|U|\le6`$, and builds all of their
trees. In the mode `claim` the numbered columns give the slides to the nearest
tree that grows. The last column counts the trees that cannot grow.

| $`m`$ | $`L+R`$ | Trees | 0 | 1 | 2 | 3 | 4 | 5 or more | Stuck |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 5–7 | 53,771,379 | 41,106,079 | 11,766,478 | 865,303 | 33,143 | 376 | 0 | 0 |
| 9 | 7–9 | 56,021,847 | 43,354,376 | 10,411,989 | 2,021,546 | 222,009 | 11,695 | 232 | 0 |
| 13 | 11–13 | 63,464,916 | 49,145,465 | 10,285,359 | 3,244,476 | 679,935 | 100,117 | 9,564 | 0 |
| 18 | 16–18 | 57,186,161 | 45,251,993 | 8,108,707 | 2,919,616 | 747,728 | 142,377 | 15,740 | 0 |
| 7 | 2–4 | 51,209,333 | 41,000,477 | 9,407,121 | 766,421 | 33,236 | 100 | 0 | 1,978 |
| 10 | 2–7 | 53,543,494 | 42,141,449 | 9,282,765 | 1,876,501 | 223,329 | 14,107 | 441 | 4,902 |
| 15 | 2–12 | 55,988,457 | 44,028,208 | 8,629,899 | 2,664,999 | 563,967 | 89,606 | 6,706 | 5,072 |

Below the bound some trees are stuck, but none of them has $`m`$ as a child of
the root.

The mode `chain` tests the lemma on shorter chains. It makes the slides of the
lemma and compares the new chain. The reductions are the first two parts of the
lemma on least counterexamples. From each blocked tree it looks for the nearest
tree that grows, has a reduction or has a shorter chain.

| $`m`$ | $`L+R`$ | Trees | Grow | Reductions | (a)–(d) | Blocked | 1 slide | 2 | 3 |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 5–7 | 50,766,921 | 38,773,168 | 8,105,643 | 3,046,684 | 841,426 | 834,711 | 6,715 | 0 |
| 9 | 7–9 | 53,404,434 | 41,274,955 | 9,579,498 | 2,206,793 | 343,188 | 338,609 | 4,579 | 0 |
| 13 | 11–13 | 46,018,560 | 35,589,184 | 9,260,870 | 1,067,920 | 100,586 | 98,214 | 2,368 | 4 |
| 18 | 16–18 | 51,909,838 | 41,100,828 | 10,064,689 | 693,548 | 50,773 | 49,070 | 1,701 | 2 |

The mode `single` takes all systems without root labels where $`1\in Y`$ and
only one length is suitable. Then $`C`$ consists of this length and of $`m-u`$
for all $`u\in U\setminus\{m\}`$. With $`L+R=m-2`$ there are 422 systems with
44,843 trees for $`m=7`$, and 1,235 systems with 658,024 trees for $`m=8`$. For
$`m=9`$ and $`|U|\le7`$ there are 3,372 systems with 5,653,762 trees. At most
two slides lead to a tree that grows or has a hook.

The mode `star` tests the results on [bad lengths](#bad-lengths), for all kinds
of $`L`$ and $`R`$. No tree without bad lengths is stuck, and no tree of a
system with at most one length above $`R`$. The last column shows that other
trees of these systems can be stuck.

| $`m`$ | $`\lvert U\rvert\le`$ | $`L+R`$ | Trees | No bad length | At most one length above $`R`$ | Stuck |
| ---: | ---: | :--- | ---: | ---: | ---: | ---: |
| 8 | 6 | 2–7 | 63,374,568 | 7,069,033 | 6,565,554 | 1,030 |
| 11 | 6 | 2–9 | 64,565,536 | 9,014,998 | 6,763,165 | 5,077 |
| 15 | 6 | 2–14 | 63,221,271 | 13,346,285 | 10,857,181 | 4,058 |
| 10 | 7 | 2–9 | 48,883,120 | 3,899,724 | 3,607,603 | 434 |

In the same systems we tested the open claim there, for all trees with a bad
length where $`m`$ is a child of the root. The columns give the number of
slides. They do not count a last slide that hangs $`m`$ on the root again.

| $`m`$ | $`\lvert U\rvert\le`$ | 0 | 1 | 2 | 3 | 4 | 5 | Never |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 6 | 12,861,228 | 3,773,491 | 698,050 | 54,529 | 1,089 | 0 | 0 |
| 11 | 6 | 12,253,062 | 2,855,059 | 1,027,434 | 180,132 | 16,601 | 706 | 0 |
| 15 | 6 | 11,698,961 | 2,339,515 | 1,132,418 | 279,387 | 39,151 | 3,493 | 0 |
| 10 | 7 | 9,934,245 | 2,679,461 | 603,388 | 64,287 | 3,095 | 26 | 0 |

The mode `moving` tests the [moving lemma](#moving-a-branch-by-its-own-length)
in systems without $`Y`$, with any root labels. For $`m=9`$ and $`7\le L+R\le9`$
there were 52,996,976 pairs of a tree and a label $`x`$, and for $`m=13`$ and
$`11\le L+R\le13`$ there were 54,258,022. Three slides were always enough. The
bound on $`L+R`$ is needed. For $`m=9`$ and $`3\le L+R\le6`$ the lemma fails for
16,340 of 28,516,303 pairs.

Below the bound the program counts the labels $`x`$ that cannot take the longest
length in $`C`$ separately. This is the [condition](#larger-deficits) for
exceptions. The first four rows are for the cases with one or two [exceptional
labels](#two-exceptional-labels).

| $`m`$ | $`\lvert U\rvert\le`$ | $`L+R`$ | Pairs, $`x`$ can take all lengths | Fail | Other pairs | Fail |
| ---: | ---: | :--- | ---: | ---: | ---: | ---: |
| 12 | 6 | 8–9 | 64,803,300 | 0 | 3,298,116 | 68,788 |
| 16 | 6 | 12–13 | 70,382,874 | 0 | 1,970,723 | 96,408 |
| 20 | 6 | 16–17 | 74,168,828 | 0 | 1,200,585 | 91,552 |
| 14 | 7 | 10–11 | 35,820,985 | 0 | 2,112,764 | 26,712 |
| 16 | 6 | 8–11 | 50,600,179 | 0 | 5,758,458 | 253,312 |
| 20 | 6 | 8–15 | 51,618,223 | 0 | 5,315,415 | 331,550 |

The same mode tests the lemma on the [parent length](#larger-deficits), for
steps of $`c`$ where the moving lemma does not apply. There was no exception
among 3,316,680 pairs for $`m=9`$ and $`3\le L+R\le9`$, and 3,426,570 pairs for
$`m=14`$ and $`4\le L+R\le12`$, with $`|U|\le6`$.

In the mode `one`, the [replay][replay-long] makes the slides in the
proof for [one exceptional label](#one-exceptional-label), and in the mode `two`
those for [two exceptional labels](#two-exceptional-labels), in random trees of
whole staircases. It replaces the steps of the moving lemma by random slides,
until it finds the contact that the proof needs. Then it checks each slide and
the conclusion. We used $`(L,R)`$ equal to (6,6), (6,9), (9,6), (8,8) and (7,11)
with 2,500 trees for each of the four parts of the first proof, and (10,10),
(10,12), (13,10) and (12,12) with 1,500 trees for each part of the second one,
with $`L+R=m-3`$ and $`L+R=m-4`$. All cases occurred, and there was no failure.
In 7 of these trees the random slides did not find a contact.

The mode `fibre` lists all trees of a staircase fibre. For $`4\le m\le7`$ every
fibre with $`L+R`$ equal to $`m-2`$ or $`m-1`$ is connected, and for $`m=8`$
every fibre with $`L+R=6`$. This is independent of the
[theorem](#using-the-two-shortest-edges) on wide staircases. Below the bound,
the fibres with $`m=7`$ and $`2\le L+R\le4`$ and those with $`m=8`$ and
$`L+R\in\{4,5\}`$ are connected as well.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_root_systems.cpp \
    -o /tmp/roots
/tmp/roots claim 11 7 6 5 7 25
/tmp/roots claim 22 10 6 2 7 25
/tmp/roots chain 1 7 6 5 7 15
/tmp/roots single 9 7 7
/tmp/roots star 42 11 6 2 9 20
/tmp/roots moving 46 13 6 11 13 20
/tmp/roots moving 2 16 6 12 13 25
/tmp/roots moving 11 9 6 3 9 25
/tmp/roots fibre 7 5 6
/tmp/roots fibre 8 4 5
uv run scripts/graceful-sliding/replay_exceptional_length.py one 6 6 2500
uv run scripts/graceful-sliding/replay_exceptional_length.py two 10 10 1500
```

[systems]: ../../scripts/graceful-sliding/check_root_systems.cpp
[systems-z3]: ../../scripts/graceful-sliding/prove_small_systems.py
[replay-long]: ../../scripts/graceful-sliding/replay_exceptional_length.py

### Gates and nested positions

With `--gates` the [prefix program](computation.md#computational-evidence)
also computes all possible entries for each outside label in each component.
Merge the symbols at the ends of the longest free edge and use the child
component numbers as above. If a block joins the root, all entries in this new
block map to the endpoint in the old root. The labels of the block itself have
that same entry. Take unions over all branches of the component, including
parallel positions.

For each eligible label and direction it suffices to check the
smallest window containing the outside labels and the specified
partner. For C41 it suffices to use the hull of the outside labels.
If no position of $`e_m`$ in the component lies inside the hull,
then in every tree the branch behind $`e_m`$ is a union of residues
modulo $`m`$ in the hull. Otherwise a pair across the cut would give
such a position. So to detect a pair behind $`e_m`$ just test whether
some label behind it has a partner in the hull. This is read off
before mapping entries in the newly added block to the old root.

The counts are of components over distinct words with at least
one free edge. A component failing several tests for the same
assertion counts once. Both assertions hold through 14 vertices.

| Vertices | Words | Components | Fail C40 | Fail C41 |
| ---: | ---: | ---: | ---: | ---: |
| 14 | 67,311 | 84,872 | 0 | 0 |
| 15 | 255,735 | 312,645 | 4 | 4 |
| 16 | 1,046,669 | 1,248,218 | 40 | 24 |

The `--stairs` test starts at a staircase and holds a nonnested
position $`b`$ of the largest free length. It tests each component
for a common completion with each nested position, and with the
set of positions strictly between $`b`$ and the nearer nested one.
By reflection take the left outer interval no longer than the right.
Through 21 vertices the nearer nested position is always possible.
The first failure for the other position occurs on 16 vertices.
Of 683 cases on 21 vertices, six allow only the nearer choice.

Build `/tmp/prefixes` as in the [prefix
computation](computation.md#computational-evidence).

```sh
cd scripts/graceful-sliding
/tmp/prefixes 15 --gates
/tmp/prefixes 20 23 --stairs
/tmp/prefixes 21 23 --stairs
```

The [internal edge checker][internal] handles the small cases of
[bringing short edges inside](#bringing-the-short-edges-inside).
Contract the root and merge parallel choices for each length.
The outer intervals may be capped at $`m`$ and reflection allows
$`L\le R`$. For each union $`B`$ of residue classes, enumerate
all trees in which exactly $`e_k`$ joins $`B`$ to its complement.
These are exactly the trees with $`e_k`$ external and no direct
move inside. Repeatedly delete trees with a legal slide to any
tree outside the remaining set. No trees survive in these cases.

| $`k`$ | $`m`$ | Trees before deletion |
| ---: | ---: | ---: |
| 3 | 5 | 402 |
| 4 | 5 | 738 |
| 4 | 6 | 5,209 |
| 4 | 7 | 28,277 |
| 5 | 6 | 7,410 |
| 5 | 7 | 66,449 |
| 5 | 8 | 562,472 |
| 5 | 9 | 4,420,984 |

The checker also verifies both closed components and escape
paths at $`m=4,12`$. The [end calculation][fifth] handles
all $`m\ge10`$ for the [fifth length](#the-fifth-length),
including the forced positions used after the table.

```sh
uv run scripts/graceful-sliding/check_internal.py
uv run scripts/graceful-sliding/check_fifth.py
```

For the [internal lengths](#bringing-the-short-edges-inside) test with the
[prefix program](computation.md#computational-evidence), omit **both** end
positions for each length from 1 through $`k`$, for every $`0\le k\le N-2`$.
At each restricted step $`d`$, all $`d+1`$ trees have representatives on
$`[1,N-1]`$ since $`e_{N-1}`$ joins this interval to the extremes. So the
[extension argument](extreme-spokes.md#testing-forbidden-edges) works. These
graphs are connected through **20 vertices**, including 18 restrictions at
that order. The compact audit on 10 vertices checks 3,470 words and 482,086
completion vectors.

```sh
/tmp/prefixes 10 18 --internal --audit --compact
/tmp/prefixes 20 20 --internal --compact
```

[fifth]: ../../scripts/graceful-sliding/check_fifth.py
[internal]: ../../scripts/graceful-sliding/check_internal.py
[ref]: references.md
