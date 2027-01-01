# The unit edge and its leaves

- [Overview](#overview)
- [Reaching a leaf on the unit edge](#reaching-a-leaf-on-the-unit-edge)
  - [Reduction to a single leaf](#reduction-to-a-single-leaf)
    - [The second kind of lock](#the-second-kind-of-lock)
  - [Swapping two leaves](#swapping-two-leaves)
  - [Opening a lock with two singleton
    ends](#opening-a-lock-with-two-singleton-ends)
    - [A third leaf](#a-third-leaf)
    - [A branch or a smaller distance](#a-branch-or-a-smaller-distance)
    - [Opening directly](#opening-directly)
    - [Locks missing length 1](#locks-missing-length-1)
    - [Which order works?](#which-order-works)
    - [What is left of these locks](#what-is-left-of-these-locks)
  - [Only swaps with the unit edge](#only-swaps-with-the-unit-edge)
    - [Exchanging through a cut](#exchanging-through-a-cut)
    - [Which unit leaves open the lock](#which-unit-leaves-open-the-lock)
    - [What is left of the unit swap
      claim](#what-is-left-of-the-unit-swap-claim)
  - [A tree with a hole](#a-tree-with-a-hole)
    - [Descending one edge at a time](#descending-one-edge-at-a-time)
    - [Chains of branches](#chains-of-branches)
    - [Short sequences](#short-sequences)
    - [Other ways to descend](#other-ways-to-descend)
    - [What is left of claim A](#what-is-left-of-claim-a)
    - [Good leaves](#good-leaves)
    - [Gaining at a good leaf](#gaining-at-a-good-leaf)
    - [Gaining by two slides](#gaining-by-two-slides)
    - [What is left of the gain claim](#what-is-left-of-the-gain-claim)
  - [The next spoke at 0](#the-next-spoke-at-0)
  - [Exchanging a leaf with a branch](#exchanging-a-leaf-with-a-branch)
    - [Moves for an exchange](#moves-for-an-exchange)
    - [Lengths that every label takes](#lengths-that-every-label-takes)
    - [Leaves that are not blocked](#leaves-that-are-not-blocked)
    - [Small branches](#small-branches)
    - [What is left of the exchange claim](#what-is-left-of-the-exchange-claim)
- [Moving the unit edge past the middle](#moving-the-unit-edge-past-the-middle)
- [Reaching a leaf on the second edge](#reaching-a-leaf-on-the-second-edge)
- [A third unit leaf label](#a-third-unit-leaf-label)
- [Keeping one leaf label](#keeping-one-leaf-label)
- [Computational checks](#computational-checks)
  - [Checking leaf swaps](#checking-leaf-swaps)
  - [Checking locks with two singleton
    ends](#checking-locks-with-two-singleton-ends)
  - [Checking the third leaf](#checking-the-third-leaf)
  - [Checking locks missing length 1](#checking-locks-missing-length-1)
  - [Checking swaps with the unit edge](#checking-swaps-with-the-unit-edge)
  - [Checking trees with a hole](#checking-trees-with-a-hole)
  - [Checking the next spoke](#checking-the-next-spoke)
  - [Checking the exchange claim](#checking-the-exchange-claim)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

Every tree [reaches a unit leaf](#reaching-a-leaf-on-the-unit-edge) in a
linear number of slides. From four vertices on we can realize [two different
leaf labels](#a-leaf-outside-the-original-side) with at most $`2N-2`$ slides
summed over the two paths. We can also move the unit edge [past the
middle](#moving-the-unit-edge-past-the-middle) in either direction in a linear
number of slides. A [sweep](#a-sweep-through-the-middle) reaches an outer
third unless the starting tree has two particular opposing spokes. If the unit
cut in a component is confined to the middle third, all labels on its side
missing the extremes can occur as unit leaves, and these labels form an
interval. If [every unit cut](#sweeping-when-every-unit-cut-isolates-a-label)
is a singleton on its side missing the extremes, the sweep preserves the order
of the other parent lengths on a central interval. All their outside neighbors
are joined by long edges.

For five or more vertices we can also reach [a leaf on the second
edge](#reaching-a-leaf-on-the-second-edge) in at most $`2N-7`$ slides. If only
two unit leaf labels occur in a component it must meet a [lock for 1 and
2](#a-third-unit-leaf-label) with an end of at most two labels. Moreover, when
deleting the unit edge leaves a side away from the extremes with at least two
labels, that side must contain a [full residue pair](#passing-to-a-pair)
extending into an outer third. If this side always has one label, the two leaf
labels are [consecutive](#when-the-unit-cut-always-isolates-a-label) and
deleting one further edge always isolates both. For connectivity it suffices to
open [two kinds of locks](#reduction-to-a-single-leaf), each with a singleton
end. For the second kind, a [staircase prefix](#the-second-kind-of-lock) settles
the case $`N-d\ge d-1`$, and the reduction itself gives $`N-d\ge3`$. Locks with
**two** singleton ends may already [suffice](#swapping-two-leaves). For
$`N\le11`$ all of them open by chains of transfers. A [third
leaf](#a-third-leaf) on a length below both missing lengths reduces such a lock
to ones with a smaller missing length. We also describe exactly when [one more
free length](#opening-directly) opens a lock with two singleton ends. For locks
missing **length 1** we [increase the other missing
length](#locks-missing-length-1), or keep it and bring the two singletons closer
together. The [proposed order](#which-order-works) fails for a
[lock missing 1 and 27](counterexample.md#consequences-for-locks) that
cannot be opened by slides, even allowing swaps across earlier locks.
It remains open whether slides and [swaps with the unit
edge](#only-swaps-with-the-unit-edge) connect all trees. To study
this we treat a unit leaf as a [movable
hole](#a-tree-with-a-hole) in the tree of the other edges, and [lower these
edges](#descending-one-edge-at-a-time), the longest ones first. In all tests at
most two moves were needed to lower an edge without raising a longer one. Let
$`m`$ be the longest length without a spoke at 0. If no single move lowers an
edge, then a [chain of branches](#chains-of-branches) often gives the spoke
$`\{0,m\}`$. There are [three other ways](#other-ways-to-descend), and with at
most one preparing slide one of these settles every tree in our tests. It is
[open](#what-is-left-of-claim-a) whether this is always so. The only obstacle is
a branch of a chain that contains an earlier one. If the hole is $`m`$, we can
deal with this for [short sequences](#short-sequences). One can also try to gain
spokes without giving any up, at [good leaves](#good-leaves). Another approach
opens the locks with larger missing lengths one at a time. It works for a lock
with two singleton ends if its third tree has a unit leaf, apart from [four
kinds of labels](#which-unit-leaves-open-the-lock). If we exchange the edges at
**any** two leaves, we can try to add the spokes at 0 [one by
one](#the-next-spoke-at-0), from the longest down. The next spoke $`\{0,M\}`$ is
always within reach once $`M`$ is a leaf on the unit edge and the branch $`S`$
below the edge of length $`M`$ has at most seven labels, or only edges of length
at most $`\lceil N/2\rceil`$, or is a path or star of any size hanging by its
end or center. An [exchange claim](#exchanging-a-leaf-with-a-branch) would
settle every $`S`$. It also applies to both kinds of [singleton
locks](#reduction-to-a-single-leaf). We prove it for branches of any size in
which **every label takes every length**, so in particular for lengths up to
$`\lceil N/2\rceil`$. Suppose that all locks with two singleton ends open. Then
the other singleton locks can only be bad if their larger end contains an edge
longer than that.

An alternative is to [keep one leaf label](#keeping-one-leaf-label) and vary
its incident length. We give a rank bound for this problem with a label
removed.

**Builds on** the [extension theorem](projection.md#prescribing-many-edges),
[locks](locks.md#locks-involving-the-unit-edge), [token
maps](staircases.md#token-maps), [pulling an end label
home](staircases.md#pulling-an-end-label-home) and the [bound on the first
obstruction](first-obstruction.md#a-sublinear-bound-on-the-first-obstruction).

## Reaching a leaf on the unit edge

For a tree $`T`$ write $`B`$ for the side of $`T-e_1`$ missing $`0,N`$,
and $`A`$ for the other side. We call a leaf incident to the unit edge
a *unit leaf*. For $`N\ge2`$ the condition $`|B|=1`$ is exactly that
$`T`$ has a unit leaf.

**Unit leaf theorem.** *If $`|B|>1`$, at most three slides give a tree
whose corresponding side is a proper subset of $`B`$. Every tree
reaches a unit leaf in at most $`2|B|-1`$ slides.*

The key is to replace an edge of the tree on $`A`$ temporarily by
an edge to $`B`$. The path then runs through $`B`$, allowing one of
its edges to slide back to $`A`$. The two new positions need not be
near the original ones.

### The residue class

First recall the reduction in [[5, Proposition 12.24(a)]][ref].
Call a pair between $`A`$ and $`B`$ a *contact*. Let $`H`$ be the
minimal subtree on the $`B`$ side spanning the labels with a unit
contact. If any edge of $`H`$ has the length of a contact, delete it
in thought. Both pieces have a unit contact. Place the unit edge at
a contact from one piece and slide the deleted edge to a contact of
its length from the other. This cuts off the first piece, as desired.

Otherwise each length used in $`H`$ is a period of the binary word
recording membership in $`A,B`$. Along an edge of $`H`$ the two labels
have the same membership flags at their immediate neighbors on the
left, and likewise on the right. Both neighbors exist since
$`B\subseteq[1,N-1]`$. As $`\min B,\max B`$ belong to $`H`$, both
neighbors of every label of $`H`$ lie in $`A`$. In particular every
run of $`B`$ has length one, so $`H`$ is the whole tree on $`B`$.

Put $`a=\min B`$. Each of its $`|B|-1`$ edge lengths $`k`$ satisfies
$`a+k\in B`$, so these lengths exhaust the positive differences from
$`a`$ in $`B`$. In particular the smallest gap from $`a`$, say $`p`$,
is a period. Subtracting and adding $`p`$ repeatedly gives

```math
 B=\{a,a+p,\ldots,a+(s-1)p\},\qquad
 s=|B|,\quad 0<a<p,\quad 0<N-\max B<p.
```

Thus the lengths used in $`B`$ are precisely $`p,2p,\ldots,(s-1)p`$.
It remains to shrink this full residue class.

### A three-slide exchange

Fix **any** edge $`bc`$ of the tree on $`B`$, of length $`h`$.
Suppose an edge of length $`d`$ in the tree on $`A`$ splits it into
parts $`X,Y`$ with a length-$`h`$ pair between them.

If $`b`$ has a unit neighbor in $`X`$ and $`c`$ has a length-$`d`$
neighbor in $`Y`$, do the following.

1. Put the unit edge from $`b`$ to that neighbor in $`X`$.
2. Slide the edge of length $`d`$ to the pair from $`c`$ to $`Y`$.
3. Slide $`bc`$ to the length-$`h`$ pair from $`X`$ to $`Y`$.

Step 2 reconnects $`Y`$ to $`B\cup X`$. In step 3 the path between
$`X`$ and $`Y`$ uses $`bc`$, so the slide is legal. The new unit
edge cuts off exactly the part of $`B-bc`$ containing $`b`$, where
we write $`B-bc`$ for the tree on $`B`$ with that edge deleted.

We can also interchange $`b,c`$ or $`X,Y`$. Therefore, if both
$`b,c`$ have length-$`d`$ contacts and no such exchange works,
the two unit neighbors of $`b`$ are on the same side of the split,
namely the side containing every length-$`d`$ neighbor of $`c`$.
The same holds with $`b,c`$ interchanged.

### Two incompatible splits

Write $`M(i)=\max(i,N-i)`$ and name the endpoints so that
$`M(b)\le M(c)`$. Choose a unit neighbor $`w=b+\epsilon`$ of $`b`$,
where $`\epsilon=\pm1`$, such that **every** edge incident to $`w`$
in the tree on $`A`$ has length at most $`M(b)`$. When $`b`$ is off
center choose the neighbor towards the center. When $`b=N/2`$ the only
possible exception has length $`N/2+1`$, and that one edge cannot be
incident to both neighbors.

For each such incident edge of length $`d`$, both $`b,c`$ have contacts
of length $`d`$. Indeed each has a partner at that distance, and no
pair in $`B`$ has length $`d`$, by the list of lengths above.

Suppose the exchange never works. In the tree on $`A`$ take the first
edge from $`w`$ towards $`c+\epsilon`$. Its cut separates these labels
at distance $`h`$. Hence it keeps the two unit neighbors of $`b`$
together and those of $`c`$ together. Now take the first edge from
$`w`$ towards $`b-\epsilon`$. It is a different edge. Its cut leaves
$`c-\epsilon`$ on the side of $`w`$, so separates $`b-\epsilon`$
from $`c-\epsilon`$, again at distance $`h`$. But this cut separates
the two unit neighbors of $`b`$, a contradiction.

### Counting the slides

Write $`s=|B|`$ and induct on $`s`$. A direct shrink in at most two
slides suffices for the bound $`2s-1`$. In the full residue class case
we have proved that we can cut **any** edge of the tree on $`B`$ in
at most three slides, retaining one of the two pieces. If there is an
edge between two nonleaves, use it. Either piece has size at most
$`s-2`$, which suffices.

Otherwise the tree on $`B`$ is a star. Use its longest edge. For
$`s=2`$ this finishes. For $`s\ge3`$ the center must be one of the
two extremes of $`B`$. Reflect so it is $`a`$. If the remaining piece
is not a singleton, it is the star on $`a,\ldots,a+(s-2)p`$ with
spacing $`p`$. A pair of length $`p`$ joins its last label to the
removed label. For $`s\ge4`$ we can therefore keep just the leaf
$`a+p`$ by a direct shrink at the length-$`p`$ edge. For $`s=3`$
the same pair allows a direct shrink keeping the center. This costs
at most five slides in all, proving the bound.

Three slides are sometimes necessary even to reach **any** unit
leaf. On $`[0,9]`$ start at $`(8,3,1,3,1,2,0,1,0)`$. The 32 trees
within two slides all have $`|B|\ge2`$. One route cuts down
$`B=\{2,8\}`$ to $`\{2\}`$ by
$`89\to23,\ 37\to48,\ 28\to39`$.

In particular, it suffices to join all trees with a unit leaf, allowing
the leaf to disappear on the way. Requiring a unit leaf throughout
already gives a disconnected graph on seven vertices
[[5, following Proposition 12.25]][ref].

### Choosing which member of a pair to keep

**Pair theorem.** *Suppose $`B=\{b,y\}`$ and the pair can
be extended, in at least one direction, to a three-term
arithmetic progression in $`[0,N]`$. Either member can be
made a unit leaf in at most five slides.*

We want to keep $y$. Reflect to take $`b<y`$. Put
$`h=y-b`$, so the tree on $B$ consists of $`by`$. For
$`b\ge h`$ use the unit edge at $y$ and slide $`by`$ to
$`\{b-h,b\}`$. Otherwise we have

```math
 b<h,\qquad z=y+h\le N.
```

Put $`t=y-1`$ and $`u=y+1`$. Each edge incident with $t$
or $u$ in $A$ has length at most $`N-b`$, since
$`b\le t<u\le N-b`$. Hence $b$ has a contact of its length.
Indeed the only other label of $B$ is at distance $h$,
already in use.

Consider the path from $t$ to $u$ in $A$. We can finish in
three slides if the cut of any edge on this path, of length
at most $`N-b`$, splits a pair of length $h$ in $A$. Put
the unit edge from $y$ to whichever of $`t,u`$ is opposite
the contact from $b$. Use that contact and then the split
pair in the [three-slide exchange](#a-three-slide-exchange).

**Shifting the first edge.** Let $i$ be $t$ or $u$ with
$`i+h\le N`$. If the first edge from $i$ along the path
goes to $`v\ne z`$, we can finish in at most four slides.

Suppose the cut test has failed. If $`v<i`$, shift the
edge $`iv`$ by $h$ to the right. If $`v>i`$, shift it by
$h$ to the left. Both shifted ends lie in $A$. For a right
shift, $`v+h=y`$ would require $`v=b`$. For a left shift,
$`v-h=b`$ or $`v-h=y`$ would require $`v=y`$ or $`v=z`$.
The unshifted cut puts each endpoint with its translate,
by the failed test. Thus the slide is legal. On the new
path the first edge out of $i$ separates $i$ from its
translate, so now the test works.

**Propagating the cut.** It remains to consider $`tz`$ and,
if $`z<N`$, $`uz`$ as the first edges. Suppose we cannot
finish in five slides. For each first edge just listed,
there can be no slide in $A$ of that edge to a pair missing
its initial vertex $i$. The new path would have to start
from $i$ towards a vertex other than $z$, since the length
of $`iz`$ has just moved. This would leave at most four
slides.

Delete $`tz`$ in thought and let $X$ be the part at $t$.
It contains $`b-1,t,z-1`$ by the failed cut test. For
$`1\le j<b`$, if $`z-j\in X`$ then also
$`y-j-1\in X`$. Otherwise we can slide $`tz`$ to these
two labels at distance $`h+1`$, missing $t$. The failed
test at distance $h$ now puts $`b-j-1,z-j-1`$ in $X$ as
well. All labels used here lie in $A$ by $`b<h`$. Thus
$`0\in X`$.

If $`z=N`$, this already separates the extremes. Otherwise
in the part at $u$ cut off by $`uz`$, start with $`z+1`$.
For $`1\le j<N-z`$, membership of $`z+j`$ forces membership
of $`y+j+1`$ by the forbidden slide of length $`h-1`$, then
of $`z+j+1`$ by the failed test. This gives $N$ in the part
at $u$, disjoint from $X$. Either way the edge $`\{0,N\}`$
gives a contradiction.

The [checker][pairleaf] tests both choices for every extendible
pair through $`N=11`$, including 300,224 choices at that order.
The first cut test suffices there after the direct cases.
The checker also tries the two later steps on examples at
$`N=15,19`$. For instance the latter starts at

```math
 p=(1,9,4,5,9,2,7,3,4,0,1,3,6,3,4,0,1,1,0).
```

Here $`b=2`$, $`y=8`$ and the path is $`7,14,9`$.
Sliding $`\{9,14\}`$ to $`\{10,15\}`$ exposes a cut of
length three. We can then put the unit edge at $`7,8`$
and take $`p_3=2`$, $`p_6=1`$.

```sh
uv run scripts/graceful-sliding/check_pair_leaf.py --max-n 11
```

[pairleaf]: ../../scripts/graceful-sliding/check_pair_leaf.py

### A leaf outside the original side

The initial cut gives **two** choices of where to reach
a unit leaf.

**Disjoint sides theorem.** *For $`N\ge3`$ there is a path
to a unit leaf in the original $`B`$ and another to one
in the original $`A`$. The respective lengths are at most
$`2|B|-1`$ and $`2|A|-3`$, so their sum is at most
$`2N-2`$. In particular every slide component realizes
at least two different labels as unit leaves.*

The first assertion is the unit leaf theorem. For the other
direction we prove that we can always perform its direct
two-slide operation with the roles of $`A,B`$ exchanged.

In the tree on $`A`$ take the minimal subtree $`H`$ spanning
the labels with unit contacts. We claim some edge of $`H`$
has the length of a contact. Suppose otherwise. Every length
in $`H`$ is a period of the binary word recording $`A,B`$.

Write $`C_0,\ldots,C_t`$ for the runs of $`A`$ in order,
so $`0\in C_0`$ and $`N\in C_t`$. Each run meets $`H`$,
and an interior run has both of its end labels there.

Suppose $`t\ge2`$. There are at most $`t-1`$ periods
$`d`$ that can occur on edges meeting the interior runs.
Indeed the equal words on $`[0,N-d]`$ and $`[d,N]`$ must
each contain a label of $`B`$, since otherwise these edges
just join the two exterior runs. Thus translation by $`d`$
takes the final label of $`C_0`$ to the final label of
some $`C_j`$ with $`1\le j<t`$. This determines $`d`$.

Identify all vertices of $`H`$ in the exterior runs with
one vertex. The resulting connected graph has at least
$`t-1`$ further vertices, with at most $`t-1`$ nonloop
edges by distinctness of lengths. Hence each interior
run is a singleton and **every** index $`j`$ occurs. For
$`j=1`$ the first run maps into the second, and the last
run translates back into the penultimate one, by equality
of the two words. Thus both exterior runs are singletons
as well. But the edge of length $`N-1`$ puts either 1 or
$`N-1`$ in $`A`$, a contradiction.

This leaves $`t=1`$. Now $`B`$ is one interval. Its tree
cannot use length 1, so $`B=\{b\}`$ by counting differences.
The path in $`H`$ from $`b-1`$ to $`b+1`$ must use only
lengths greater than $`\max(b,N-b)`$, since each smaller
or equal positive length has a contact. For $`b`$ off center
the neighbor towards the center has no incident edge this
long. At the center both neighbors would need the same
length $`N/2+1`$, and a single such edge cannot join them
since $`N\ge4`$. This proves the claim.

Cut the resulting edge of $`H`$ in thought. Place the
unit edge from $`B`$ to one part and slide the cut edge
to a contact from the other, choosing the parts according
to the available contact. One part contains both extremes.
If it receives the unit edge then the new side missing the
extremes strictly contains $`B`$. Otherwise the new side is
disjoint from $`B`$.

Repeat until the disjoint case occurs. Each growth step
uses up at least one label of the original $`A`$. After
$`g`$ growth steps the disjoint step gives a side of size
$`s\le |A|-g-2`$, since the extremes remain together. Shrink
this side to a unit leaf. This takes at most
$`2(g+1)+2s-1\le2|A|-3`$ slides in all.

For example, starting at $`(2,3,0,0,1,0)`$, use
$`23\to12,\ 03\to25,\ 16\to05`$. The side missing the
extremes grows from $`\{2\}`$ to $`\{2,3,5\}`$, then
changes to $`\{1\}`$. The growth is necessary if we
cannot change other edges first. The initial tree on
$`A`$ has just one edge on the path from 1 to 3 with
a contact of its length, namely $`03`$, and its only
contact is $`25`$.

### Passing to a pair

Here is a restriction on the *original* unit cut, even when
$B$ is large.

**Residue pair lemma.** *Suppose $`|B|\ge2`$ and only one
label $b$ in $B$ can occur as a unit leaf in the slide
component. There is a $`y\in B`$ such that $`\{b,y\}`$
is a full residue class in $`[0,N]`$ modulo $`|b-y|`$.
In at most $`3(|B|-2)`$ slides we can shrink to such a pair
or to a triple of the following form up to reflection, with
edges $ab,az$ on it.*

```math
 0<a<b<z<N,\qquad a<z-b<N-b<b-a.
```

While $`|B|>2`$ we try to shrink to a proper subset of size
at least two in at most three slides. The new side must
still contain $b$ since we can reach a unit leaf on it.
If $B$ is a full residue class, choose
an edge of its tree whose deletion does not isolate $b$.
The [two splits](#two-incompatible-splits) cut this edge and
keep one part. This must be the part containing $b$.

Otherwise use the subtree $H$ spanning the unit contacts
as in the [residue argument](#the-residue-class). At least
one edge in $H$ has a nonperiod length. Suppose every direct
shrink keeps just $b$. Then each nonperiod edge in $H$ must
isolate $b$ on deletion, so there is just one, say of length
$h$. Also $b$ itself has no length-$h$ contact, since then
we could retain the opposite part.

All vertices of $`H-b`$ have the same two membership flags
at offsets $`\pm1`$, by the periods. A run of $B$ of size
at least two would contribute its two ends with different
flags. One end would have to be $b$, and no other run is
possible. But a single interval of size greater than one
cannot support the required tree without length 1. Thus
$B$ has no consecutive labels, and $`H=B`$.

Use the following observation, also useful below. Write the
members as $`x_0=a<x_1<\cdots<x_L=z`$ with gaps
$`\Delta_i=x_i-x_{i-1}`$. A period $p$ used on an edge
of $B$ translates an initial segment of this list onto a
final segment in order. Thus for a unique $`1\le j\le L`$

```math
 x_i+p=x_{i+j}\quad(0\le i\le L-j),\qquad
 a<\Delta_j,\qquad N-z<\Delta_{L-j+1}.
```

Indeed $`x_{j-1}<p`$ and $`x_{L-j+1}+p>N`$. In particular
$j$ is a period of the gap word. No other edge of $B$ can
span $j$ indices, since it would have the same length.

Here we have $`L-1`$ such periods. The gaps are nonconstant,
since constant gaps with even one such period give a full
residue class. Thus the missing index is 1. For $`L\ge4`$
periods 2 and 3 would make the word constant.

For $`L=3`$ the gaps have the form $`r,s,r`$ with
$`r\ne s`$. We have the edge $az$ and one spanning two
indices. Since $b$ meets neither, reflect to take $`b=a+r`$,
with the latter edge from $a$ to $`a+r+s`$. We cannot join
$b$ to $a$ since $`b+r\in A`$ would be a contact of its
length. So $b$ joins $`a+r+s`$. Slide the edge of length
$`r+s`$ to $bz$. Now the nonperiod edge isolates
$`a+r+s`$, and $a$ has a contact to $`a+s\in A`$ of its
length. We could keep just $`a+r+s`$, a contradiction.

For $`L=2`$ we have the edge $az$ and the middle label $b$
joins, say, $a$. Write $`h=b-a`$, $`e=z-b`$. The period
of index 2 gives $`a<e`$. Since $b$ has no contact of
length $h$, we need $`b+h>N`$ (the gaps differ). This
gives the stated triple, with $`\{a,b\}`$ a full pair.
If instead we reached a pair, the
[pair theorem](#choosing-which-member-of-a-pair-to-keep)
forces it to be a full residue class as well.

In particular, if the diameter of $B$ is at most $`N/3`$
and $`|B|\ge2`$, at least two of its labels can be unit
leaves. A full pair of step $h$ would need $`N<3h`$. By
the [disjoint sides theorem](#a-leaf-outside-the-original-side)
this gives at least three unit leaf labels in the component.

### Reduction to a single leaf

There is a sharper use of the exchange. It brings the problem down to
two particular kinds of lock, both with one end a single label.

**Singleton reduction.** *If $`N`$ is the first failure of the sliding
conjecture, some bad lock missing $`1,d`$ has one of these forms.*

1. *One end is $`\{d\}`$ and the third component contains $`0,N`$.
   Here one available length-$`d`$ edge at the singleton is $`0d`$.*
2. *One end is $`\{1\}`$ and the third component contains every star
   edge $`\{0,j\}`$ for $`d<j\le N`$. The length-$`d`$ edge at the
   singleton is $`\{1,d+1\}`$. The other end lies in $`[3,d-1]`$ and
   $`N-d\ge3`$.*

The argument uses the star moves of [[5, Proposition 12.19(a)]][ref].
Work with forests missing just length 1, assigning each the component
of its completions. Choose a component missing the star at 0.
For a forest in this component, call a length $`j\ge2`$ correct if its
edge is $`\{0,j\}`$. First maximize the number of correct lengths.
Break ties by preferring correctness at the **smallest** length on
which the sets of correct lengths differ. Call this the score.

Again $`B`$ is the component of the forest missing the extremes.
Among the best forests, prefer those with $`1\notin B`$ if any exist,
then minimize $`|B|`$. Thus no sequence of slides can preserve the
score and replace $`B`$ by a proper subset.

If $`B=\{b\}`$, $`b>1`$, put the edge of length $`b`$ at $`0b`$.
This gives another forest, since adding the pair before removing
the old edge gives a tree. The score improves. Hence the two forests
have different values, giving a bad lock of the first kind on deleting
that length. If $`B=\{1\}`$, take the largest incorrect length $`d`$,
which exists since the component misses the star. Replace its edge
by $`\{1,d+1\}`$. This preserves the score and puts 1 into the component
of 0 through the correct edge of length $`d+1`$. Again the values must
differ, giving a bad lock with $`\{1\}`$ as an end.

For the other end $`B'`$ let $`\{y,y+d\}`$ be the original edge of length
$`d`$. It is incorrect and misses the isolated label 1, so $`y\ge2`$.
The labels above $`d`$ are joined to 0, hence $`y\in B'`$. The unit pair
$`\{1,2\}`$ cannot join the two ends, so $`2\notin B'`$. Thus $`y\ge3`$ and
$`N-d\ge y\ge3`$. Finally $`d\notin B'`$. Otherwise $`\{0,d\}`$ would join the
same two components as $`\{y,y+d\}`$, and sliding to it would improve the
score. This gives the second kind.

Now let $`|B|\ge2`$. A direct shrink from the residue class argument
moves only the unit edge and an edge within $`B`$. It would preserve
or improve the score, so $`B`$ is a full residue class. The same
reason rules out any three-slide exchange whose edge in $`A`$ is
incorrect.

Choose consecutive members $`b,c`$ of the progression so that
$`M(b)\le M(c)`$, taking $`b<c`$ in case of equality. For at least
three members take $`b`$ to be an interior member nearest the center
and $`c`$ an adjacent member farther from the center. For two members
these instructions still give $`2\le b\le N-2`$. Indeed the only
exception would have both 1 and $`N-1`$ in $`B`$, impossible since
the length-$`N-1`$ edge must connect one of them to an extreme.

Make $`b`$ a leaf in the tree on $`B`$, joined to $`c`$. For two
members this already holds. Otherwise the tree on $`B`$, rescaled by
the spacing, is a smaller gracefully labeled tree and we can apply
induction. The desired smaller tree exists by taking a staircase
leaving just $`b`$ free and using the final edge to $`c`$. These
slides within $`B`$ lift with a fixed unit attachment and preserve
the score.

Put $`w=b+1`$, $`t=b-1`$ and $`h=|b-c|`$. We will find a
three-slide exchange cutting $`bc`$ and retaining just $`b`$,
at the cost of at most the correct edge of length $`w`$.

- Every edge at $`w`$ in the tree on $`A`$ has length at most $`M(c)`$,
  by the choice in case of equality. The only possible length
  exceeding $`M(b)`$ there is $`w`$, at the correct edge $`0w`$.
- Take the first edge at $`w`$ towards $`c+1`$. If it is incorrect,
  both $`b,c`$ have contacts of its length. Since we cannot use it
  for the exchange, the two-neighbor argument above places $`w,t`$
  together and $`c+1,c-1`$ together on the other side. The first
  edge from $`w`$ towards $`t`$ then separates $`t,c-1`$. This
  second edge must be correct, since it splits the neighbors of
  $`b`$ and an incorrect edge would allow an exchange.
- If the first edge is correct, its cut must separate $`w,t`$ as
  well. Otherwise $`t`$ lies in the branch at $`w`$. Take the first
  edge at $`t`$ towards $`c-1`$. It is not incident to 0 or $`N`$,
  since $`t`$ is strictly below $`w`$. Its length is at most $`M(b)`$,
  so both $`b,c`$ have contacts of this length. As it separates
  $`t,c-1`$, the same argument forces it to separate $`w,c+1`$.
  Yet the path from $`w`$ to $`c+1`$ starts by going to 0 and never
  reaches $`t`$.

In either case $`0w`$ splits both the two unit neighbors of $`b`$
and a pair of length $`h`$. Choose a length-$`w`$ neighbor of $`c`$
and a unit neighbor of $`b`$ on opposite sides. The exchange works,
giving $`B'=\{b\}`$. Replacing the length-$`b`$ edge in this new
forest by $`0b`$ improves the original score, since $`b<w`$. So this
last exchange gives a bad lock of the first kind. This proves the
reduction.

The reduction allows unrestricted slides in opening the two kinds of
lock. It does not require a monotone path to the star.

#### The second kind of lock

Put $`s=N-d`$. The edges above $`d`$ form a
[staircase](staircases.md#staircases-and-token-classes) with $`d`$ free
lengths and outer intervals $`\{0\}`$ and $`[d+1,N]`$. If $`s\ge d-1`$,
the whole fibre is connected by [token moves](staircases.md#token-maps).
This opens the lock without moving any longer edge. The
[linear deficit theorem][long-side] also applies when $`s\ge(1-c)d`$
for its absolute constant $`c>0`$.

[long-side]: token-permutations.md#a-larger-range-of-connected-staircases

At the other extreme, the reduction gives $`s\ge3`$. The available edges of
length $`d`$ at the end opposite $`\{1\}`$ are pairs $`\{y,y+d\}`$ with
$`3\le y\le s`$, since $`d`$ is not in this end. The first open case is $`s=3`$.
Then the only such pair is $`\{3,N\}`$ and the long edges are
$`\{0,N\},\{0,N-1\},\{0,N-2\}`$.

**Open question.** *For $`3\le s<d-1`$, does every lock of the second
kind admit a chain of [transfers](locks.md#transferring-a-lock) to a
direct opening, keeping the missing lengths $`1,d`$ throughout?*
Intermediate locks may have either shape or neither. The
[finite checks](locks.md#transfers-from-the-two-singleton-shapes) give
a positive answer through 12 vertices. Even a negative answer would
allow transfers that change $`d`$.

### Swapping two leaves

Let $`x,y\notin\{0,N\}`$ be leaves of a tree on its edges of lengths 1 and
$`d`$, respectively, with $`\lvert x-y\rvert\ne1,d`$. A *leaf swap* replaces
these edges by an edge of length $`d`$ at $`x`$ and a unit edge at $`y`$, at any
available positions. The result is a tree in which both labels are still
leaves. Without these two edges we have a forest with singleton trees
$`\{x\},\{y\}`$. If it is not locked, slides of the two lengths suffice for the
swap. So the leaf swaps are available as sequences of slides exactly when every
lock missing 1 and another length opens if **both** its ends are singletons.

**Open question.** *Do slides and leaf swaps together connect all gracefully
labeled trees on $`[0,N]`$?* If they do for every $`N`$, the sliding conjecture
is equivalent to opening the locks with two singleton ends. There is a
[plan](#the-next-spoke-at-0) for a proof.

**Locks with two singleton ends.** The plan below needs these locks for **any**
two missing lengths $`d,e`$. The [next
section](#opening-a-lock-with-two-singleton-ends) reduces nearly all of them to
locks missing length 1. Swaps with the unit edge alone may already
[suffice](#only-swaps-with-the-unit-edge) for the whole problem. All of them
open for $`N\le11`$, by chains of [transfers](locks.md#transferring-a-lock) with
one more free length at a time. The
[checker](#checking-locks-with-two-singleton-ends) also finds the following.

- Nearly all chains can be chosen with two singleton ends throughout. The only
  exceptions are 4 locks for $`N=6`$, 32 for $`N=10`$ and 120 for $`N=11`$. This
  last number is out of 2,075,276.
- About two thirds open with one more free length. Some need three, even next to
  the star at 0. An example is the star for $`N=8`$ without the edges at 1
  and 7. However, a lock with at most two edges missing 0 opens for every $`N`$,
  by the [theorem on four misplaced
  edges](near-stars.md#four-misplaced-star-edges).
- A transfer need not reduce $`d+e`$. For $`N=6`$ there are 10 locks that
  neither open with one more length nor have a transfer to such a lock with a
  smaller $`d+e`$.

**Increasing the number of spokes at 0.** Count the lengths $`j\ge2`$ with
$`p_j=0`$. Call a class of trees *closed* if no move that keeps this
count leaves the class and no move from it increases the count. The star
is always such a class. The [checker](#checking-leaf-swaps) finds the
following numbers of other closed classes.

| Vertices | Slides only | With a unit leaf | Slides and swaps | With a unit leaf |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 2 | 2 | 0 | 0 |
| 7 | 6 | 6 | 0 | 0 |
| 8 | 13 | 13 | 0 | 0 |
| 9 | 30 | 30 | 0 | 0 |
| 10 | 76 | 76 | 0 | 0 |
| 11 | 199 | 198 | 1 | 0 |
| 12 | 582 | 578 | 4 | 0 |
| 13 | 1,656 | 1,646 | 10 | 0 |

A class counts as having a unit leaf if one of its trees does, at a label
other than 0 and $`N`$. Thus swaps remove **every** obstruction that has a unit
leaf. The 15 others have no swap at all, since a swap needs a unit leaf. All of
them reach a larger count by at most five slides, if we allow one spoke fewer
on the way. The smallest is the class of
$`(9,0,5,0,1,3,0,0,1,0)`$, where the side of the unit cut missing 0 and 10 is
always the residue class $`\{3,9\}`$.

**Decreasing the number of spokes at both ends.** Here the obstruction without a
unit leaf disappears. By the
[unit leaf lemma for a fixed set of spokes](extreme-spokes.md#a-unit-leaf-without-extra-spokes)
we can reach a unit leaf or a smaller count without ever increasing the count.
So it would suffice to show that once we have a unit leaf, slides and swaps
keeping the count always lead to a smaller count or an extreme leaf. In the
[one class on 26 vertices](extreme-spokes.md#a-necessary-increase-at-26-vertices)
known to be stuck under slides, one swap and one slide decrease the count. At
the displayed tree there, swap the leaves 12 and 1 by $`p_2=10`$ and $`p_1=1`$.
Then 1 hangs from 2 and we can slide $`\{3,25\}`$ to $`\{1,23\}`$.

**A leaf cannot leave its class.** This is a first restriction on a class
$`\mathcal C`$ closed under slides and swaps keeping the set $`S`$ of spokes,
with no decrease. Use the trees $`B_d`$ from the [arithmetic
restrictions](extreme-spokes.md#arithmetic-restrictions), so each $`B_d`$ is
a union of residue classes modulo $`d`$ on $`[1,N-1]`$. Suppose a tree of
$`\mathcal C`$ has a unit leaf $`b`$ and another leaf $`v\in B_d`$, on
edges missing 0 and $`N`$. Let $`j`$ be the length of the edge at $`v`$. Assume
$`\lvert v-b\rvert\notin\{1,d,j\}`$ and that $`v\pm d`$ and
$`b\pm j`$ each have a member in $`[1,N-1]`$ for some choice of sign.

*Then every member of $`\{v\pm1,v\pm j\}`$ in $`[1,N-1]`$ is in $`B_d`$.*

Take a label $`v'=v\pm d`$ in $`[1,N-1]`$. It is in $`B_d`$ and differs from
$`b,v`$. Move $`v`$ to its neighbor $`w`$ in question, by a swap with $`b`$ for
$`w=v\pm1`$ and by a slide for $`w=v\pm j`$. Choose the position of length
$`j`$ at $`b`$ away from 0 and $`N`$, so that $`S`$ stays fixed. The trees
containing the labels other than $`b,v`$ stay the same. The new $`B_d`$ is
again a union of residue classes and contains $`v'`$. So it contains $`v`$ and
hence $`w`$.

In particular a label of $`B_d`$ next to another $`B_e`$ can never become such a
leaf. A proof could try to bring one there by swaps inside $`B_d`$, reducing the
number of labels below it. Here is a local obstacle. Suppose $`h,z,y`$ is a full
residue class modulo $`j`$, with $`y`$ on length $`j`$ below $`z`$. If $`h`$ is
the unit leaf and the only other leaf $`x`$ has length $`2j`$, swaps alone never
make $`z`$ a leaf. Length $`j`$ attaches $`h`$ or $`y`$ only to $`z`$, and
length $`2j`$ attaches them only to each other. A fourth leaf whose length fits
at $`h`$ can break this pattern.

### Opening a lock with two singleton ends

Take a lock with the ends $`\{x\},\{y\}`$, missing $`d<e`$, where
$`x,y\notin\{0,N\}`$. Let $`T`$ be its third tree, which contains all other
labels. In one completion $`x`$ hangs by $`d`$ and $`y`$ by $`e`$, and in the
other $`x`$ hangs by $`e`$ and $`y`$ by $`d`$. We write these as
$`(x{:}d,\ y{:}e)`$ and $`(x{:}e,\ y{:}d)`$. In this section a *neighbor* of a
label at distance $`\ell`$ is any label of $`[0,N]`$ at this distance, whether
or not an edge joins them. As before, $`x`$ *takes* $`\ell`$ if it has one. So
$`x,y`$ take $`d`$ and $`e`$, and $`\lvert x-y\rvert\ne d,e`$.

Slides of edges of $`T`$ that avoid $`x`$ and $`y`$ are possible in both
completions alike. They replace $`T`$ by another tree on the same labels and do
not change whether the lock opens. We call them slides *inside* $`T`$.

#### A third leaf

**Third leaf lemma.** *Let $`b`$ be a leaf of $`T`$ on a length $`k`$ that
$`x`$ and $`y`$ take. Suppose that $`b`$ has a neighbor at distance $`d`$ other
than $`x,y`$, and that $`x`$ and $`y`$ have neighbors at distance $`e`$ other
than $`b`$. Then the lock opens if all locks with two singleton ends missing
$`\{k,d\}`$ or $`\{k,e\}`$ do. The same holds if we interchange $`d`$ and
$`e`$ in the hypothesis.*

**Proof.** We have $`b\notin\{0,N\}`$, since such a leaf would be on length
$`N`$, which $`x`$ does not take. Use the steps

```math
(x{:}d,\ y{:}e,\ b{:}k)\to(x{:}k,\ y{:}e,\ b{:}d)
 \to(x{:}e,\ y{:}k,\ b{:}d)\to(x{:}e,\ y{:}d,\ b{:}k).
```

Each step exchanges two lengths between two of the labels $`x,y,b`$, while the
third one keeps its edge. By hypothesis we can choose this edge so that it leads
to the tree $`T-b`$. So both sides of each step complete the same forest, whose
other trees are two singletons. The first and the last step are for
$`\{k,d\}`$, the second for $`\{k,e\}`$. If such a forest is not a lock, slides
of its two lengths suffice. The last claim follows by running the steps with
$`d,e`$ interchanged from the second completion to the first.

We call the label $`b`$ *usable* if it satisfies one of the two hypotheses on
neighbors at distances $`d`$ and $`e`$. Now let $`k<d`$. Then $`x,y`$ take
$`k`$, and both locks needed have a smaller missing length than $`d`$. So we can
**induct on** $`d`$, as long as slides inside $`T`$ lead to a usable leaf on a
length below $`d`$. This would end at the locks missing length 1.

**Few labels are not usable.** *If $`2d\le N+1`$, at most four labels other than
$`x,y`$ are not usable.* The conditions are linear in $`N,x,y,d,e`$ and the
label. The [solver](#checking-the-third-leaf) shows for all $`N`$ that five such
labels do not exist. Four are possible, and without the condition on $`d`$ also
five.

**Consequence.** *Among the locks with two singleton ends whose completions lie
in different components take one with $`d`$ minimal. Then no tree reached by
slides inside $`T`$ has a usable leaf on a length below $`d`$. So if
$`2d\le N+1`$, each of these trees has at most four leaves on lengths below
$`d`$.*

**Short leaf claim (open).** *If $`d\ge3`$, slides inside $`T`$ lead to a usable
leaf on a length below $`d`$, or to a tree for which one more free length opens
the lock.*

This claim would leave only the locks missing 1 or 2. It [holds for all
locks](#checking-the-third-leaf) with $`N\le12`$ and for 43 million random ones
with $`N\le60`$. Most of them have a usable leaf already in $`T`$. The second
case is needed, but it is very rare and first occurs at $`N=12`$.

For $`d=2`$ the leaf has to be on the unit edge, and there are exceptions. For
$`N=10`$ these are one class of trees $`T`$ and its reflection. One of its trees
has the edges $`\{7,8\},\{5,8\},\{4,8\},\{0,6\},\{3,10\}`$ and
$`\{0,8\},\{0,9\},\{0,10\}`$, with $`x=1`$, $`y=2`$ and $`e=5`$. There are no
exceptions if the edge we free need not hold a leaf.

**Smaller length claim (open).** *Let $`d\ge2`$. Slides inside $`T`$ lead to a
tree with an edge of some length $`k`$ such that slides of $`d,e,k`$ open the
lock, if we may also use the locks with two singleton ends that miss a length
below $`d`$.*

This follows from the short leaf claim for $`d\ge3`$. The [evidence is
stronger](#checking-locks-missing-length-1). It holds for all locks with
$`N\le12`$ and for 23 million random ones with $`N\le60`$, and over 95 percent
of these need no slide inside $`T`$. For $`d=2`$ this means that we free the
unit edge, or an edge for which the lock opens directly. If we free the unit
edge and two more, we seem to need [no slides inside
$`T`$ first](#only-swaps-with-the-unit-edge) and only locks missing 1.

#### A branch or a smaller distance

We can replace the leaf $`b`$ by a branch of any size.

**Branch lemma.** *Let an edge of $`T`$ of length $`k`$ split it into $`A`$ and
$`B`$, and suppose that some pair between $`A`$ and $`B`$ has length $`d`$.
Suppose also that $`x`$ has a neighbor at distance $`k`$ in one of $`A,B`$ and a
neighbor at distance $`d`$ in the other, and that the same is true for $`y`$.
Then the lock opens if all locks with two singleton ends missing $`\{k,e\}`$ do.
The same holds with $`d`$ and $`e`$ interchanged.*

**Proof.** From $`(x{:}d,\ y{:}e)`$ slide the edges of lengths $`d`$ and then
$`k`$ to the two given positions at $`x`$. Now $`x`$ links $`A`$ and $`B`$.
Slide length $`d`$ to the pair between $`A`$ and $`B`$. This gives
$`(x{:}k,\ y{:}e)`$ with $`A`$ and $`B`$ joined by $`d`$. Exchange the lengths
$`k,e`$ of $`x,y`$. Then undo the three slides with $`y`$ in place of $`x`$.

Here only the one lock in the middle has to open. For $`k<d`$ this is again a
step of the induction, but the conditions on $`x`$ and $`y`$ are more
restrictive. There may be a common statement, since a branch of three or more
labels helps in almost every case. Suppose that $`k<d`$, that all lengths in the
branch are greater than $`d`$, and that $`x,y`$ and all its labels take all the
free lengths. The [checker](#checking-the-third-leaf) moves
just these edges, by slides and by swaps that involve length $`k`$. With one or
two labels it often fails to open the lock. With three it failed in only 8 of
160,264 cases with $`12\le N\le14`$, and with four in none of 263,576.

The next lemma decreases the distance between $`x`$ and $`y`$ instead of
$`d`$. So it also applies to locks missing length 1.

**Distance lemma.** *Let $`b`$ be a leaf of $`T`$ on length $`k`$ that lies
strictly between $`x`$ and $`y`$ and takes $`d`$ and $`e`$. Suppose that $`x`$
has a neighbor at distance $`k`$ other than $`b,y`$, and that $`y`$ has
neighbors other than $`b`$ at both distances $`d`$ and $`e`$. Then the lock
opens if all locks with two singleton ends at a smaller distance do.*

**Proof.** As before, each step of

```math
(x{:}d,\ y{:}e,\ b{:}k)\to(x{:}k,\ y{:}e,\ b{:}d)
 \to(x{:}k,\ y{:}d,\ b{:}e)\to(x{:}e,\ y{:}d,\ b{:}k)
```

completes one forest. The singletons are $`\{x\},\{b\}`$ in the first and last
step and $`\{y\},\{b\}`$ in the second.

#### Opening directly

Now free one more length $`k`$. Deleting its edge splits $`T`$ into $`A`$ and
$`B`$. Whether slides of lengths $`d,e,k`$ open the lock depends only on which
of $`A,B,\{x\},\{y\}`$ are joined by each of the three lengths. So this is a
finite question.

**Theorem.** *Let $`k\ne\lvert x-y\rvert`$. Slides of the lengths $`d,e,k`$ open
the lock exactly if one of the following holds, up to interchanging $`x,y`$ or
$`A,B`$.*

1. *Both distances $`d`$ and $`e`$ lead from $`x`$ to neighbors in $`A`$. One of
   them leads from $`y`$ to $`A`$ and the other to $`B`$. Also $`x`$ has a
   neighbor at distance $`k`$ in $`B`$.*
2. *Each of $`x`$ and $`y`$ has a neighbor at distance $`d`$ in one of $`A,B`$
   and a neighbor at distance $`e`$ in the other. Also $`x`$ has neighbors at
   distance $`k`$ in both $`A`$ and $`B`$.*

**Proof.** In case 1 suppose that $`e`$ joins $`y`$ to $`B`$. Start with $`x`$
hanging from $`A`$ and $`y`$ from $`B`$. Slide $`k`$ to join $`x`$ to $`B`$,
then $`d`$ to join $`y`$ to $`A`$, then $`e`$ to join $`x`$ to $`A`$, and
finally $`k`$ back. If $`d`$ joins $`y`$ to $`B`$, interchange $`d`$ and $`e`$
and read this backwards. In case 2 let $`x`$ hang from $`A`$ by $`d`$, up to
interchanging $`A,B`$. Slide $`k`$ to join $`x`$ to $`B`$, then $`d`$ to the
position at $`y`$, then $`k`$ to join $`x`$ to $`A`$, then $`e`$ to join $`x`$
to $`B`$, and finally $`k`$ back. The [checker](#checking-the-third-leaf) goes
through all sets of joins and finds that nothing else opens the lock.

In both cases $`d`$ and $`e`$ need not join $`A`$ to $`B`$. If
$`k=\lvert x-y\rvert`$ there are seven more minimal ways to open the lock, which
the checker lists. The simplest one is that $`x,y`$ both have neighbors in
$`A`$ at distance $`d`$ and in $`B`$ at distance $`e`$.

**Slides inside $`T`$ first.** About two thirds of the locks open in this way at
once. If we first allow slides inside $`T`$, nearly all do, for example
19,127,098 of 19,137,484 for $`N=12`$. But they do not always suffice.

**Extreme leaves.** At a least failure of the sliding conjecture, all trees in
which 0 or $`N`$ is a leaf lie in one component, by
[induction](staircases.md#token-maps). So a lock has both completions in the
same component if slides inside $`T`$ make 0 a leaf, and $`x,y`$ have neighbors
other than 0 at both distances $`d`$ and $`e`$. The same holds for $`N`$. This
applies to about 40 percent of the classes of trees $`T`$. Most of these also
open directly.

**The smallest hard locks.** For $`N=6`$ there are 82 locks, and 16 of them do
not open directly even after slides inside $`T`$. Up to reflection they form
three classes.

| $`x,y`$ | $`d,e`$ | Edges of one tree $`T`$ | Usable leaf on length 1 |
| :--- | :--- | :--- | :--- |
| 1, 4 | 1, 2 | $`\{3,6\},\{2,6\},\{0,5\},\{0,6\}`$ | |
| 1, 2 | 2, 4 | $`\{4,5\},\{3,6\},\{0,5\},\{0,6\}`$ | 4 |
| 1, 5 | 2, 5 | $`\{2,3\},\{3,6\},\{0,4\},\{0,6\}`$ | 2 |

The first one contains the [test case](locks.md#locks-involving-the-unit-edge)
for locks, which is one slide away from this tree. The last class and its
reflection are the four locks that are not connected by a chain of transfers
through locks with two singleton ends. The third leaf lemma still applies to
them, since it may use several locks at once.

#### Locks missing length 1

Let $`d=1`$ and write $`g=\lvert x-y\rvert`$, so $`g\ge2`$ and $`g\ne e`$. Here
we cannot decrease $`d`$. Instead we increase $`e`$, or keep $`e`$ and decrease
$`g`$. Neither of the next two lemmas uses any other kind of lock.

**First lemma.** *Let an edge of $`T`$ of length $`k>e`$ split it into $`A`$ and
$`B`$, and let $`pq`$ be a pair of length $`e`$ between $`A`$ and $`B`$. Suppose
that each of $`x,y`$ has a neighbor at distance $`e`$ in one of $`A,B`$ and a
neighbor at distance $`k`$ in the other. Then the lock opens if the lock with
the same ends missing $`1,k`$ does whose third tree has $`pq`$ instead of the
edge of length $`k`$.*

This is the [branch lemma](#a-branch-or-a-smaller-distance) with $`d`$ and $`e`$
interchanged. Its proof uses just this one lock.

**Second lemma.** *Let $`g\ge3`$, and let $`b`$ be a leaf of $`T`$ on a length
$`k>e`$ that lies strictly between $`x`$ and $`y`$. Suppose that $`x`$ and $`y`$
have neighbors in $`T-b`$ at both distances $`e`$ and $`k`$, and that $`b`$ has
one at distance $`e`$. Then the lock opens if all locks with two singleton ends
do that miss $`1,k`$, or miss $`1,e`$ and have a smaller gap than $`g`$.*

**Proof.** All three labels also have a neighbor in $`T-b`$ at distance 1. For
$`x<y`$ these are $`x-1`$, $`y+1`$ and one of $`b\pm1`$, since $`g\ge3`$. Hang
$`x,y,b`$ from $`T-b`$ and go the long way round:

```math
\begin{aligned}
(x{:}1,\ y{:}e,\ b{:}k)&\to(x{:}k,\ y{:}e,\ b{:}1)
  \to(x{:}k,\ y{:}1,\ b{:}e)\to(x{:}1,\ y{:}k,\ b{:}e)\\[2pt] 
 &\to(x{:}e,\ y{:}k,\ b{:}1)\to(x{:}e,\ y{:}1,\ b{:}k).
\end{aligned}
```

Each step exchanges two lengths between two labels. The first, third and fifth
step exchange 1 and $`k`$. The second and fourth exchange 1 and $`e`$, between
$`y,b`$ and between $`x,b`$, which are closer together than $`x,y`$. As in the
third leaf lemma, slides suffice if the common forest is not a lock.

The [distance lemma](#a-branch-or-a-smaller-distance) takes a shorter way with
fewer conditions, but it also needs a lock missing $`e,k`$. For $`d=1`$ that
lock has a larger $`d`$.

**The gap as a free length.** If the lock is bad, then so is some lock missing
$`1,g`$, by the [gap theorem](lock-ends.md#the-gap-between-two-singleton-ends).
So $`e_g`$ is the first edge to free. This is what happens in the [first
example](#opening-directly) for $`N=6`$, where $`g=3`$.

#### Which order works?

We have two ways to make progress, and they can undo each other. For $`d\ge2`$
we decrease $`d`$, but the distance of the singletons can grow. For $`d=1`$ we
can always decrease the distance for $`N\le11`$, but then $`d`$ can grow. So
these two facts do not combine to an induction. The distance alone does not
suffice either. It cannot drop below 1, where $`d\ge2`$, and for $`N=10`$ there
are 28 classes with $`d\ge2`$ for which it cannot decrease.

Instead order all locks with two singleton ends first by **increasing** $`d`$,
then by **decreasing** $`e`$, then by increasing distance
$`\lvert x-y\rvert`$. To *reduce* a lock to earlier ones means to open it by
slides inside $`T`$ followed by slides of $`d,e`$ and one more length $`k`$, if
we assume that all earlier locks with two singleton ends open. If every lock
reduces to earlier ones, all of them open by induction along this order.

**Order claim (false).** *For $`N\ge25`$ every lock with two singleton ends
reduces to earlier ones.*

Take $`N=52`$ and the [lock missing 1 and
27](counterexample.md#consequences-for-locks) that isolates 25 and 27.
It has completions inside and outside the constructed component.
Every earlier lock preserves membership in that component, even if
we allow all its assignments as moves. The claim fails for $`d=1`$.

The part for $`d\ge2`$ is the [smaller length claim](#a-third-leaf).
For $`d=1`$ there are exceptions at small orders. The first ones
are at $`N=10`$, such as $`x=1,y=9,e=9`$, where no larger $`e`$ is
possible. The largest exception in the earlier tests was at
$`N=23`$. All 2.3 million random locks
with $`d=1`$ and $`22\le N\le60`$ [reduce to earlier
ones](#checking-locks-missing-length-1). So do 2.0 million more with
$`\lvert x-y\rvert=2`$, the distance in most of the exceptions. Random trees are
far from the star at 0, where the exception for $`N=23`$ lies. So we also tested
1.3 million locks with $`24\le N\le50`$ on trees close to the two stars. All of
them reduce.

**The least bad lock.** *Suppose that bad locks with two singleton ends exist
and take one that comes first in this order. If $`d=1`$, no tree reached by
slides inside $`T`$ satisfies the hypotheses of either of the two lemmas above.
If $`d\ge2`$, no such tree has a usable leaf on a length below $`d`$.*

The order depends only on $`x,y,d,e`$. Some order of this kind works for all
$`N\le12`$. Call a choice of $`x,y,d,e`$ easy if every class of trees $`T`$
contains one that opens directly. For $`7\le N\le11`$ all other locks reduce to
easy ones, and for $`N=12`$ all but ten choices do, which then reduce to these.

#### What is left of these locks

- *Locks missing 1.* The two lemmas above and the
  [direct opening theorem](#opening-directly) give sufficient
  conditions. Some locks of this kind never open.
- *Locks with $`d\ge2`$.* The [next section](#only-swaps-with-the-unit-edge)
  replaces the smaller length claim by a stronger one that leads to
  length 1 in one step.
  Freeing only the unit edge is not always enough, even after slides inside
  $`T`$. An example is $`N=9`$, $`x=1,y=3`$, $`d=3,e=4`$ and the tree with the
  edges $`\{7,8\},\{4,6\},\{0,5\},\{0,6\},\{2,9\},\{0,8\},\{0,9\}`$.

One might hope to use only locks missing 1 with a **larger** end.
The [failure of the forest claim](lock-ends.md#forests-missing-length-1)
shows the limitation of this approach. A marking can separate components
while agreeing across all such locks. The [exchange
theorem](#exchanging-a-leaf-with-a-branch) uses swaps across locks
with two singleton ends.

### Only swaps with the unit edge

A *unit swap* is a [leaf swap](#swapping-two-leaves) between the unit edge and
another length. So it uses a lock with two singleton ends that misses 1. The
sliding conjecture splits into two claims about such swaps.

- **Claim A (open).** *Slides and unit swaps connect all gracefully labeled
  trees on $`[0,N]`$.*
- **Claim B (false).** *Slides can make every unit swap. So every lock that
  misses 1 and has two singleton ends opens.*

Together they say that $`\mathcal S_N`$ is connected. Claim A concerns
connectivity with additional moves and is still meaningful on its own.

- *Claim B* fails for the [swap of lengths 1 and
  2](counterexample.md#consequences-for-locks) at leaves 25 and 51.
  It would follow from the [order claim](#which-order-works) for
  $`d=1`$, which also fails.
- *Claim A* does not involve locks with $`d\ge2`$. Slides connect the forests
  that miss [only length 1](locks.md#locks-involving-the-unit-edge). So claim A
  holds exactly if slides and unit swaps open every lock that misses 1 and has
  an end with at least two labels. The [next section](#a-tree-with-a-hole) has a
  more direct approach, without locks.

For claim A we can therefore omit the locks with two singleton ends
and $`d\ge2`$. The rest of this section is about a stronger claim,
which also opens the locks with $`d\ge2`$.

**Unit swap claim (open).** *Take a forest with three trees that misses the
lengths $`d<e`$. If $`d=1`$, suppose that at most one of the trees is a single
label. Then slides and unit swaps join all its completions, moving only the
edges of lengths $`1,d,e`$ and of at most three other lengths.*

This implies claim A, already by its case $`d=1`$. It fixes all but at most six
edges of a tree.

[All locks](#checking-swaps-with-the-unit-edge) with $`N\le11`$ satisfy it, with
just two other lengths. So do 22.7 million random ones with $`N\le40`$, most of
them on trees close to a star or with labels of large degree. Only 11 of these
need three other lengths, and none of those has $`d\ge2`$ and two singleton
ends.

**Few slides alone do not suffice.** In random trees with $`N\ge17`$, slides of
$`d,e`$ and three more lengths always opened the lock. This fails near the star.
For $`N=24`$ take the star at 0 with $`\{3,6\}`$ instead of $`\{0,3\}`$, and
delete the edges of lengths 1 and 22. No three more lengths suffice to open this
lock by slides.

#### Exchanging through a cut

A branch and a leaf can exchange their lengths if the rest of the tree has a
suitable edge. We say that a set of labels *has a neighbor* at a distance if one
of its labels does.

**Exchange lemma.** *Let a gracefully labeled tree consist of a subtree
$`H`$, a leaf $`z`$ that hangs from $`H`$ by length $`\ell\ge2`$, and a branch
$`W`$ that hangs from $`H`$ by the unit edge. In each of the following cases,
slides lead to a tree in which $`z`$ is a leaf on the unit edge, $`W`$ hangs
from $`H`$ by length $`\ell`$, and the other edges are the same.*

1. *$`z`$ has a neighbor at distance 1 in $`W`$, and $`W`$ has one at distance
   $`\ell`$ in $`H`$.*
2. *$`z`$ has a neighbor at distance $`\ell`$ in $`W`$ and one at distance 1 in
   $`H`$, and $`W`$ has one at distance $`\ell`$ in $`H`$. Here $`z`$ may also
   hang from $`W`$ at the start.*
3. *An edge of $`H`$, of length $`j`$, splits it into $`P`$ and $`Q`$. The label
   $`z`$ has neighbors at distances 1 and $`\ell`$ in different parts. And
   $`W`$ has neighbors at distances 1 and $`\ell`$ in one part, and at distance
   $`j`$ in the other.*

**Proof.** In case 1 slide the unit edge to join $`W`$ and $`z`$, and then
length $`\ell`$ to join $`W`$ and $`H`$. Here $`z`$ ends up hanging from $`W`$.
In case 2 slide length $`\ell`$ to join $`W`$ and $`z`$ unless it already does,
then the unit edge to join $`z`$ and $`H`$, and then length $`\ell`$ to join
$`W`$ and $`H`$.

In case 3 let $`W`$ have its neighbors at distances 1 and $`\ell`$ in $`P`$, and
hang $`W`$ from $`P`$. Suppose first that $`z`$ has a neighbor at distance
$`\ell`$ in $`Q`$ and one at distance 1 in $`P`$. Hang $`z`$ from $`Q`$. Now
slide $`j`$ to join $`W`$ and $`Q`$, then 1 to join $`z`$ and $`P`$, then
$`\ell`$ to join $`W`$ and $`P`$, and finally $`j`$ back. Otherwise hang $`z`$
from $`P`$. Slide $`j`$ to join $`W`$ and $`Q`$, then 1 to join $`z`$ and
$`Q`$, then $`\ell`$ to join $`W`$ and $`P`$, and finally $`j`$ back. The parts
always form a path before the last slide, so each slide is legal.

The [checker](#checking-swaps-with-the-unit-edge) replays all these slides on
random trees.

#### Which unit leaves open the lock

Take a lock with the ends $`\{x\},\{y\}`$ missing $`2\le d<e`$, and its third
tree $`T`$, as in the [last section](#opening-a-lock-with-two-singleton-ends).
Let $`b`$ be a leaf of $`T`$ on the unit edge. We may use unit swaps, so a
[usable](#a-third-leaf) leaf $`b`$ opens the lock. Here we also settle most of
the others. Write $`\ell,\ell'`$ for the lengths $`d,e`$ in either order, and
put $`H=T-b`$.

**Pair lemma.** *Suppose that $`\lvert b-x\rvert=\ell\ne\lvert b-y\rvert`$. Let
$`W=\{b,x\}`$, joined by the edge of length $`\ell`$. If the exchange lemma
applies to $`W`$ on the unit edge and the leaf $`y`$ on length $`\ell'`$, then
slides and one unit swap open the lock.*

**Proof.** Start with $`(x{:}\ell,\ y{:}\ell')`$, where $`x`$ hangs from
$`b`$. After the exchange $`y`$ is on the unit edge and $`W`$ on length
$`\ell'`$. Now $`x`$ takes $`\ell'`$, and its neighbor at this distance is
neither $`b`$ nor $`y`$. So slides let $`W`$ hang from $`H`$ by $`x`$, and
$`y`$ from a label other than $`b`$. Then $`b`$ is a leaf on length $`\ell`$.
Swap it with $`y`$. Since $`y`$ has no neighbor at distance $`\ell`$ in
$`\{b,x\}`$, both can hang from $`H`$ afterwards. This is
$`(x{:}\ell',\ y{:}\ell)`$ with the original tree $`T`$. If
$`\lvert b-y\rvert=1`$, slides make this swap. Join $`b,y`$ by the unit edge,
move $`\ell`$ to $`y`$ and then 1 to $`b`$.

**Middle lemma.** *If $`\lvert b-x\rvert=\lvert b-y\rvert=\ell`$ and $`b`$ takes
$`\ell'`$, then slides and one unit swap open the lock.*

**Proof.** Start with $`(x{:}\ell',\ y{:}\ell)`$, where $`y`$ hangs from $`b`$.
Slide 1 to hang $`y`$ from $`H`$, then $`\ell`$ to join $`b`$ and $`x`$, then
$`\ell'`$ to hang $`b`$ from $`H`$. Now $`x`$ is a leaf on $`\ell`$ below
$`b`$, and $`y`$ is a leaf on the unit edge. Swap them, and make the three
slides backwards with $`x,y`$ interchanged.

**Theorem.** *Suppose that all unit swaps are possible. If $`b`$ is a leaf of
$`T`$ on the unit edge, then slides and unit swaps of the lengths $`1,d,e`$ open
the lock, except possibly in the following cases, up to interchanging
$`x,y`$.*

1. *$`b`$ takes neither $`d`$ nor $`e`$.*
2. *$`x`$ and $`y`$ are both at distance $`d`$ from $`b`$, and $`b`$ does not
   take $`e`$.*
3. *$`b`$ and $`x`$ are each other's only neighbors at distance $`e`$.*
4. *$`x`$ is the only neighbor of $`b`$ at distance $`d`$. Also $`b`$ is the
   only neighbor of $`x`$ at distance $`d`$, or $`b`$ does not take $`e`$.*

*In cases 3 and 4 also $`\lvert b-y\rvert\notin\{1,d,e\}`$ and
$`\lvert x-y\rvert\ne1`$.*

**Proof.** If neither $`x`$ nor $`y`$ is at distance $`d`$ or $`e`$ from
$`b`$, then $`b`$ is usable as soon as it takes one of these lengths. If both
are at the same distance $`\ell`$, use the middle lemma. Only case 2 is left,
since $`b`$ takes $`d`$ if it takes $`e`$.

Otherwise let $`\lvert b-x\rvert=\ell\ne\lvert b-y\rvert`$ and use the pair
lemma. The label $`x`$ has a neighbor at distance $`\ell'`$ in $`H`$, so $`W`$
does. If $`\lvert b-y\rvert=\ell'`$, the second case of the exchange lemma
applies. Indeed one of $`y\pm1`$ is in $`H`$. If $`y`$ is next to $`b`$ or
$`x`$, the first case applies.

So suppose that $`\lvert b-y\rvert\notin\{1,d,e\}`$ and
$`\lvert x-y\rvert\ne1`$, and that $`b`$ is not usable. For $`\ell=e`$ the
label $`b`$ takes $`d`$ as well. The hypotheses on $`y`$ hold, and so do those
on distance $`d`$. The first version fails only if $`b`$ is the only neighbor of
$`x`$ at distance $`e`$, and the second only if $`x`$ is the only one of
$`b`$. This is case 3. For $`\ell=d`$ the first version fails only if $`x`$ is
the only neighbor of $`b`$ at distance $`d`$. The second one fails only if
$`b`$ does not take $`e`$, or is the only neighbor of $`x`$ at distance $`d`$.
This is case 4.

For $`N\le24`$ the [checker](#checking-swaps-with-the-unit-edge) confirms this.
It also finds that these moves never suffice in the four exceptional cases. The
exceptional labels are not usable, so there are [at most four](#a-third-leaf) of
them if $`2d\le N+1`$.

**Corollary.** *Let $`3e\le N`$, or let $`e\le x,y\le N-e`$. If $`T`$ has a unit
leaf and all unit swaps are possible, the lock opens.* In both cases
$`2e\le N`$, so every label takes $`d`$ and $`e`$. In cases 3 and 4 then $`b`$
and $`x`$ are each other's only neighbors at a distance $`\ell\le e`$. So the
smaller one is below $`\ell`$ and the larger one above $`N-\ell`$, which gives
$`N<3\ell`$. Also $`x`$ has only one neighbor at distance $`\ell`$, which the
second condition excludes.

#### What is left of the unit swap claim

- *Two singleton ends and $`d\ge2`$.* Slides inside $`T`$ always lead to a unit
  leaf for $`N\le11`$, but not always to one as in the theorem. The exceptions
  are 4, 8 and 26 classes for $`N=9,10,11`$, out of 395, 903 and 2,027. They all
  open if we also free other edges.
- *The exceptional cases 3 and 4.* Here $`W=\{b,x\}`$ is a pair, and we need the
  third case of the exchange lemma. So we want an edge on the path in $`H`$ from
  a neighbor of $`y`$ at distance 1 to one at distance $`\ell'`$. It should
  separate a neighbor of $`W`$ at the distance $`j`$ from those at the distances
  1 and $`\ell'`$. One such edge need not exist, which is why the claim allows
  more lengths.
- *No unit leaf.* The [proof for whole trees](#the-residue-class) has to be
  adapted to the two missing labels $`x,y`$. But there is more freedom now,
  since a branch $`B`$ on the unit edge can take the place of $`b`$.
- *Larger ends.* The exchange lemma does not use that the ends are small. One
  could look for a proof of the claim that treats all shapes of locks alike.

### A tree with a hole

Here is an approach to claim A of the [last
section](#only-swaps-with-the-unit-edge). Take a tree with a unit leaf $`h`$ and
delete this leaf. What remains is a tree on $`[0,N]\setminus\{h\}`$ with one
edge of each length $`2,\ldots,N`$. We call it a *hole tree* with the *hole*
$`h`$. Here $`1\le h\le N-1`$. There are two kinds of moves.

- A *slide* replaces an edge by another one of the same length.
- A *hole move* takes a leaf $`y`$ on an edge of some length $`k`$. It removes
  $`y`$ and joins $`h`$ to another label by an edge of length $`k`$. Now $`y`$
  is the hole.

Both come from slides and unit swaps of the full tree. During a slide the leaf
$`h`$ keeps its unit edge. For a hole move, first slide the unit edge at $`h`$
to a neighbor other than $`y`$. Now $`h`$ and $`y`$ are leaves on the lengths 1
and $`k`$, and a unit swap exchanges these. It puts $`y`$ next to a neighbor
other than $`h`$.

A *star edge* is an edge $`\{0,c\}`$ with $`c\ge2`$. Only one hole tree has star
edges alone. We call it the star, and its hole is 1. In a hole tree $`H`$ let
$`e_c=\{x_c,x_c+c\}`$ be the edge of length $`c`$, and write $`F_c`$ for the
part of $`H-e_c`$ that misses 0.

Every tree reaches a [unit leaf](#reaching-a-leaf-on-the-unit-edge) by slides.
So claim A holds for $`N`$ if the moves lead from every hole tree to the star.
Unlike the [singleton reduction](#reduction-to-a-single-leaf) this needs no
induction on $`N`$. We describe two ways to measure the progress.

- The [descent claim](#descending-one-edge-at-a-time) lowers the edges, the
  longest ones first. Here we know more, and there are [explicit
  moves](#what-is-left-of-claim-a) for every tree in our tests.
- The [gain claim](#good-leaves) adds star edges and never gives one up.

#### Descending one edge at a time

Compare hole trees by $`(x_N,x_{N-1},\ldots,x_2)`$ in lexicographic order. So
the longest edge in which two trees differ decides, and the tree where it is
lower comes first. The star comes before all other trees.

**Descent claim (open).** *From every hole tree other than the star, slides and
unit swaps lead to an earlier one.*

This implies claim A for the same $`N`$, since there are only finitely many hole
trees. Short star edges may get lost on the way.

A move changes only one edge. So we call a hole tree *stuck* if no single move
lowers an edge. In all [tests](#checking-trees-with-a-hole) two moves lead from
a stuck tree to an earlier one.

Let $`H`$ be a hole tree other than the star, with the hole $`h`$. Let $`m`$ be
the longest length without a star edge. All labels above $`m`$ are joined to 0,
so $`h\le m`$.

**Lemma on stuck trees.** *Let $`H`$ be stuck.*

1. *If $`0\le x<x_c`$ and $`x,x+c\ne h`$, then $`x`$ and $`x+c`$ are both in
   $`F_c`$ or both outside.*
2. *The end of $`e_m`$ in $`F_m`$ is $`x_m`$, and
   $`F_m\subseteq[x_m,m-1]`$.*
3. *If $`h=m`$ and $`r`$ is the end of $`e_c`$ in $`F_c`$, then
   $`r-1\notin F_c`$.*

If part 1 fails, we can slide $`e_c`$ down to $`\{x,x+c\}`$.

For part 2 note that $`x_m\ge1`$, so the upper end of $`e_m`$ is joined to 0,
like all labels above $`m`$. They are not in $`F_m`$. Neither is $`m`$, by part
1 for $`x=0`$ if $`h\ne m`$. So for $`0<x<x_m`$ the label $`x+m`$ is not in
$`F_m`$, and by part 1 neither is $`x`$.

In part 3 suppose first that $`c>m`$. Then $`r=c`$, and $`c-1`$ is the hole or
joined to 0. So let $`c\le m`$, which gives $`F_c\subseteq[1,m-1]`$. Suppose
that $`r-1\in F_c`$, and let $`e_l=\{r,s\}`$ be the first edge on the path from
$`r`$ to $`r-1`$. Then $`r-1\in F_l`$. The labels $`r,s`$ lie in $`[1,m-1]`$,
so we can use part 1 for the pair $`\{r-1,s-1\}`$. It gives $`s-1\in F_l`$.
But $`s`$ is the end of $`e_l`$ in $`F_l`$, and $`F_l`$ is a proper subset of
$`F_c`$. So we can repeat this forever, which is impossible.

Thus if the hole is $`m`$, each branch $`F_c`$ of a stuck tree could also hang
on the unit edge $`\{r-1,r\}`$.

#### Chains of branches

Let $`h\ge2`$. Then $`e_h`$ is not a star edge, as $`h`$ is not a label of
$`H`$. If we can hang $`h`$ at a label of $`F_h`$, we get the star edge
$`\{0,h\}`$ by a slide of $`e_h`$. More generally, suppose that $`h`$ hangs in
the branch $`F_{\lvert h-y\rvert}`$ for some $`y\in F_h`$ outside this branch.
Then first slide the edge of length $`\lvert h-y\rvert`$ to $`\{y,h\}`$.

To repeat this, write $`Q(y)=F_{\lvert h-y\rvert}`$ for a label $`y\ne h\pm1`$.
So $`Q(0)=F_h`$. A *chain* consists of labels $`0=y_0,y_1,\ldots,y_n`$ with
$`n\ge0`$ and

- $`y_i\in Q(y_{i-1})`$ and $`y_i<2h`$ for $`1\le i\le n`$, where
- the branches $`Q(y_0),\ldots,Q(y_{n-1})`$ are pairwise disjoint.

**Hopping lemma.** *Let $`h`$ be a leaf at $`y_n`$ in a full tree $`T`$, and
let $`y_0,\ldots,y_n`$ be a chain in $`T-h`$. Then we can slide the edges of the
lengths $`\lvert h-y_i\rvert`$ to $`\{y_i,h\}`$ for
$`i=n-1,n-2,\ldots,0`$, in this order.* The last one is $`\{0,h\}`$.

Suppose that this is done for all indices above $`i`$. Let $`X`$ be the set of
labels of $`T-h`$ outside $`Q(y_i),\ldots,Q(y_{n-1})`$. These branches are
disjoint, so $`X`$ is connected, and no edge inside $`X`$ has moved. It contains
$`y_i`$, which is 0 or in $`Q(y_{i-1})`$. Now $`h`$ is joined to
$`y_{i+1},\ldots,y_n`$, so $`h`$ and the branches
$`Q(y_i),\ldots,Q(y_{n-1})`$ form a connected set as well. Only the edge of
length $`\lvert h-y_i\rvert`$ joins the two sets, so its slide is legal.

**Chain theorem.** *Let $`y_0,\ldots,y_n`$ be a chain in $`H`$. In these cases
slides and unit swaps lead to an earlier hole tree with the star edge
$`\{0,h\}`$.*

1. *$`Q(y_n)`$ is a single label $`v\notin\{y_1,\ldots,y_n\}`$.*
2. *$`h=m`$ and $`y_n=m-1`$.*
3. *$`h=m`$ and $`n\le3`$, and $`Q=Q(y_n)`$ contains $`Q(y_{n-1})`$ as a proper
   subset. Also a unit pair joins a label $`x\in Q`$, outside all $`Q(y_i)`$
   with $`i<n`$, to a label $`x'`$ of $`H`$ outside $`Q`$.*

*If $`H`$ is stuck, then there always is such a unit pair in case 3.*

*Case 1.* Put the unit edge of $`h`$ at a neighbor other than $`v`$. Then
exchange the edges of the leaves $`h`$ and $`v`$, by a unit swap. Now $`h`$
hangs at $`y_n`$, and $`v`$ hangs on the unit edge at a neighbor other than
$`h`$. Apart from $`h`$ only the leaf $`v`$ has moved. It is not one of the
$`y_i`$, and no $`Q(y_i)`$ with $`i<n`$ is $`\{v\}`$, as it contains
$`y_{i+1}`$. So we still have a chain, and the hopping lemma applies. Afterwards
$`v`$ is still a unit leaf, and we make it the hole. Besides $`e_h`$ only edges
shorter than $`h`$ have changed.

*Case 2.* Slide the unit edge to $`\{m-1,m\}`$ and use the hopping lemma.

*Case 3.* Note that $`y_n\in Q(y_{n-1})\subset Q`$. Put the unit edge at
$`\{m,m+1\}`$, where $`m+1`$ is joined to 0. Slide the edge of length
$`m-y_n`$ to $`\{y_n,m\}`$, and then the unit edge to $`\{x,x'\}`$. Now
$`m`$ is a leaf at $`y_n`$, and $`Q`$ hangs on the unit edge.

The branch $`F_m=Q(0)`$ hangs at a label above $`m`$, which is joined to 0. So
$`Q`$ does not contain it. Neither does any $`Q(y_i)`$ with $`i<n`$ contain
$`Q`$, as these branches are disjoint. Hence $`Q(0)`$ is disjoint from $`Q`$,
and $`n\ge2`$.

Suppose first that no $`Q(y_i)`$ with $`i<n`$ contains $`x'`$. Those inside
$`Q`$ do not contain $`x`$. So all of them are unchanged, and we still have a
chain. Otherwise one $`Q(y_i)`$ contains $`x'`$. It is disjoint from $`Q`$, so
$`i\le n-2\le1`$. This branch has grown by $`Q`$ and contains $`y_n`$ now. So
$`y_0,\ldots,y_i,y_n`$ is a chain, also for $`i=1`$, since $`Q(0)`$ is disjoint
from both $`Q(y_1)`$ and $`Q`$. In both cases use the hopping lemma.

If $`H`$ is stuck, take $`x=r`$ and $`x'=r-1`$ for the end $`r`$ of the edge of
length $`m-y_n`$ in $`Q`$. By the lemma on stuck trees $`r-1\notin Q`$, and
$`r`$ is in no smaller branch inside $`Q`$.

*End of the cases 2 and 3.* We have all star edges of length at least $`m`$. But
the unit edge need not have a leaf. The following lemma gives one, and we make
it the hole. This tree is earlier than $`H`$, where $`x_m>0`$.

**Lemma on long star edges.** *Let $`2\le m\le N`$. If a tree contains
$`\{0,c\}`$ for all $`c\ge m`$, then the slides of the [unit leaf
theorem](#reaching-a-leaf-on-the-unit-edge) keep these edges.*

The side $`B`$ of the unit cut that misses 0 contains no label above $`m-1`$.
The [first step](#the-residue-class) moves only $`e_1`$ and edges inside
$`B`$. The [three-slide exchange](#a-three-slide-exchange) also moves one edge
at a neighbor $`w=b\pm1`$ of some $`b\in B`$. If it was one of our star edges,
we would have $`w=0`$ or $`w\ge m`$. So $`b`$ would be the smallest or largest
label of $`B`$, and $`w`$ the neighbor outside $`[\min B,\max B]`$. But
there $`B`$ is a full residue class with
$`\lvert B\rvert\ge2`$, whose period $`p`$ exceeds $`\min B`$ and
$`N-\max B`$. Hence $`\min B<N/2<\max B`$, and $`w`$ was chosen on the side of
$`b`$ towards the center.

**Corollary.** *Let $`H`$ be stuck with the hole $`m`$. Suppose that no chain is
as in the theorem. Then some chain has $`n\ge3`$, and its $`Q(y_n)`$ contains a
branch $`Q(y_i)`$ with $`1\le i<n`$ as a proper subset.*

Let $`W`$ be the set of all labels $`y_i`$ with $`i\ge1`$ in all chains. Then
$`m-1\notin W`$. Map each $`y\in W\cup\{0\}`$ to the end of the edge of length
$`m-y`$ in $`Q(y)`$. This map is injective, so not all images can lie in
$`W`$. Choose $`y`$ with $`Q(y)\not\subseteq W`$. We have $`Q(0)\subseteq W`$ by
definition, so $`y`$ is the last label $`y_n`$ of a chain with $`n\ge1`$. If
$`Q(y)`$ was disjoint from all earlier branches, each of its labels would extend
the chain. So it meets some $`Q(y_i)`$ with $`i<n`$. It is not contained in
$`Q(y_i)\subseteq W`$, so it contains $`Q(y_i)`$ as a proper subset. Here
$`i\ge1`$, since $`Q(0)=F_m`$ lies in no such branch. If $`n\le2`$, then
$`i=n-1`$, which is case 3.

For example, $`H`$ cannot be an exception if all labels without a star edge are
in $`F_m`$. Put $`b=\min F_m`$ and suppose that $`\lvert F_m\rvert\ge2`$. Labels
of $`F_m`$ differ by at most $`m-1-b`$. So the edge of length $`m-b`$ is not
inside $`F_m`$, and it can only be a star edge with $`Q(b)=\{m-b\}`$. Then
$`0,b`$ is a chain as in case 1.

#### Short sequences

If the hole is $`m`$, then nested branches do no harm for short sequences.

**Theorem.** *Let $`H`$ be stuck with the hole $`m`$. Let
$`0=y_0,\ldots,y_n=m-1`$ be a shortest sequence of labels with
$`y_{i+1}\in Q(y_i)`$. If $`n\le3`$, then slides lead to an earlier tree with
the star edge $`\{0,m\}`$.*

Such a sequence always exists. To see this, take the full tree with the unit
edge $`\{m,m+1\}`$. Its long star edges form a staircase with the free labels
$`[1,m]`$. So this is a sequence as for [pulling $`m`$
home](staircases.md#pulling-an-end-label-home), and $`\{m\}`$ is the last
branch.

Cut the edges of the lengths $`m-y_0,\ldots,m-y_n`$, and let $`P_k`$ be the
[piece](staircases.md#how-the-pieces-hang-together) of $`y_k`$. The last piece
is $`\{m\}`$, and nothing hangs on it. So $`P_1`$ and $`P_n`$ hang on $`P_0`$.
If all pieces do, then we have a chain, and the pulling theorem gives
$`\{0,m\}`$.

Otherwise $`n=3`$, and $`P_2`$ hangs on $`P_3`$. Let $`r`$ be the end of the
edge of length $`m-y_2`$ in $`Q(y_2)=P_2\cup P_3`$. So $`r\in P_3`$. By the
lemma on stuck trees $`r-1`$ is in $`P_0`$ or $`P_1`$. Make these slides.

1. Length $`m-y_2`$ goes to $`\{y_2,m\}`$. It joined $`P_3`$ to $`P_0`$, and
   now $`m`$ joins $`P_2`$ to $`P_0`$.
2. Length 1 goes to $`\{r-1,r\}`$. It joined $`m`$ and $`P_2,P_3`$ to
   $`P_0`$.
3. Length $`m-y_1`$ goes to $`\{y_1,m\}`$. It joined $`P_2`$ to $`P_3`$. Now
   $`P_2`$ and $`m`$ are on one side, and the other pieces on the other one.
4. Length $`m`$ goes to $`\{0,m\}`$. It joined $`P_1`$ to $`P_0`$. Now
   $`P_1`$, $`P_2`$ and $`m`$ are on one side, and $`P_0`$ is on the other one.

In both cases the lemma on long star edges gives a unit leaf, which we make the
hole.

So if neither theorem settles a stuck tree with the hole $`m`$, then
$`n\ge4`$ here, and some $`P_k`$ hangs on a $`P_j`$ with $`2\le k<j\le n`$.

#### Other ways to descend

Let $`H`$ be stuck with any hole $`h`$. Here are three more ways to reach an
earlier tree.

**Pulling $`m`$ home.** *Put the unit edge at $`\{h-1,h\}`$ or $`\{h,h+1\}`$.
If the label $`m`$ has a [chain](staircases.md#pulling-an-end-label-home) in
this full tree, then slides lead to an earlier tree with $`\{0,m\}`$.*

The pulling theorem gives $`\{0,m\}`$ and keeps the longer star edges. By the
lemma on long star edges we can return to a unit leaf. For example, take
$`N=9`$, the hole 4, the edges $`\{2,5\},\{1,5\},\{1,6\},\{3,9\}`$ and the
star edges of the lengths 2, 7, 8 and 9. This is the smallest stuck tree with
$`h<m`$, and case 1 of the chain theorem does not apply. But $`3\in F_6`$, and
length 3 is on the path from 6 to 0. So we can slide $`\{2,5\}`$ to
$`\{3,6\}`$ and then $`\{3,9\}`$ to $`\{0,6\}`$.

**Lowering another edge.** Chains can also lower an edge $`e_j`$ other than
$`e_h`$, if $`h`$ can take the length $`j`$ at a label $`p=h\pm j`$ with
$`\min(h,p)<x_j`$. For $`y\ne h\pm1`$ let $`Q_p(y)`$ be the part of
$`H-e_{\lvert h-y\rvert}`$ missing $`p`$. Suppose that
$`p=y_0,y_1,\ldots,y_n`$ satisfy these conditions.

- $`y_i\in Q_p(y_{i-1})`$ and $`2\le\lvert h-y_i\rvert<j`$ for
  $`1\le i\le n`$.
- The branches $`Q_p(y_0),\ldots,Q_p(y_{n-1})`$ are pairwise disjoint.
- $`Q_p(y_n)`$ is a single label $`v\notin\{y_1,\ldots,y_n\}`$.

*Then slides and unit swaps lead to an earlier tree with $`e_j=\{h,p\}`$ and
the hole $`v`$.* The proof is that of case 1 of the chain theorem, with $`p`$ in
the role of 0. Only $`e_j`$ and shorter edges change. Case 1 itself is
$`p=0`$ and $`j=h`$.

**Making $`m`$ the hole.** Let $`h<m`$. Suppose that $`m`$ is a leaf on an edge
of some length $`i`$, and that $`h\pm i`$ is a label other than $`m`$ for one of
the signs. Then a hole move puts $`h`$ on length $`i`$ and makes $`m`$ the hole.
Here $`i<m`$, since the longer edges are star edges and $`m`$ is not an end of
$`e_m`$ by the lemma on stuck trees. So this moves no edge of length $`m`$ or
more. If the new tree has a chain as in the chain theorem or for pulling $`m`$
home, then we get $`\{0,m\}`$ and an earlier tree than $`H`$.

#### What is left of claim A

In the [tests](#checking-trees-with-a-hole) every stuck tree has a chain as in
the chain theorem, or one of the three other ways works, sometimes after one
more slide of a length below $`m`$. That slide was needed for 102 of 2.7 million
stuck trees in random descents, and for none with $`N\le12`$. What is missing is
a proof that there always is such a way. We can use the following freedom.

- *Shorter lengths are free.* It is enough to gain $`\{0,m\}`$ while keeping
  the longer star edges. So we may move all edges shorter than $`m`$ first, and
  need not start at a stuck tree.
- *Only long edges matter.* Once all star edges longer than
  $`\lceil N/2\rceil`$ are present, slides lead to the star, by the result for
  [long outer intervals](staircases.md#staircases-and-token-classes). So we may
  assume that $`m>\lceil N/2\rceil`$.
- *The hole $`m`$.* All stuck trees with the hole $`m`$ that we met have a chain
  as in the chain theorem, with $`n\le3`$. By the results above only trees with
  nested branches are open, and only for $`n\ge3`$ in the corollary and
  $`n\ge4`$ for short sequences.
- *Other holes.* Here the chains for $`m`$ need no unit leaf and no swap. Their
  only obstacle is again a branch that contains an earlier one.

If we can always reach a chain for $`m`$ or 1 by slides, as in the [pulling
claim](staircases.md#what-is-left-of-the-staircase-induction), then we need
neither claim A nor claim B.

The case 1 chains and the chains for the hole $`m`$ can be missing in trees that
are not stuck, though this is rare. An example with the hole $`m`$ has
$`N=14`$, the hole 10, the edges
$`\{3,5\},\{4,7\},\{1,5\},\{3,8\},\{2,8\},\{2,9\},\{6,14\},\{4,14\}`$ and the
star edges of the lengths 9 and 11 to 14.

#### Good leaves

Now we look for a route that keeps all star edges.

**Gain claim (open).** *From every hole tree other than the star, moves that
keep all star edges lead to a hole tree with more star edges.*

This also implies claim A for the same $`N`$. In all
[tests](#checking-trees-with-a-hole) at most three moves were needed. They
include all hole trees with $`N\le12`$.

**Direct gains.** Suppose that $`e_c`$ is not a star edge. In two cases one move
gives the star edge $`\{0,c\}`$.

- If $`c\ne h`$ and $`c\in F_c`$, slide $`e_c`$ to $`\{0,c\}`$.
- If $`c=h`$ and $`F_h`$ is a single label $`y`$, a hole move removes $`y`$ and
  puts $`h`$ on the edge $`\{0,h\}`$.

Contract the star edges. So the *root* consists of 0 and all $`c\ge2`$ for which
$`e_c=\{0,c\}`$. Call the other labels of $`H`$ *free*. Each free label $`y`$
has a parent, and we write $`\sigma(y)`$ for the length of the edge to it. The
free labels are 1 and all $`c\ge2`$ without a star edge, except for $`h`$. So
$`\sigma`$ is a bijection from the free labels to the lengths without a star
edge, and all these lengths except $`h`$ are themselves free labels.

A free leaf $`w`$ is *good* if $`\sigma(w)\ne h`$ and the label $`\sigma(w)`$
has at most one child.

**Counting lemma.** *Suppose that $`H`$ is not the star and has no direct gain.
Then there are at least as many good leaves as the root has children, and the
root has at least two.*

Let $`r`$ be the number of children of the root, and let $`D`$ be the set of
free labels with at least two children. Each free label is a child of exactly
one other label or of the root. So the number of free leaves is $`r`$ plus the
sum of the number of children minus one, over all free labels with children.
This is at least $`r+|D|`$. At most $`|D|`$ of these leaves $`w`$ have
$`\sigma(w)\in D`$, since $`\sigma`$ is injective. None has $`\sigma(w)=h`$,
since then $`F_h=\{w\}`$ would give a direct gain. All others are good.

Now suppose that the root has only one child $`y`$, and put $`c=\sigma(y)`$.
Then $`F_c`$ contains all free labels. If $`c\ne h`$, it contains the label
$`c`$, a direct gain. So $`c=h`$, and the edges of all other lengths without a
star edge join two free labels. If there are such lengths, let $`\ell`$ be the
largest one. The upper end of its edge is a free label larger than $`\ell`$.
But this is also such a length, a contradiction. Hence $`F_h`$ has just one
label, again a direct gain.

#### Gaining at a good leaf

Let $`w`$ be a good leaf. Put $`v=\sigma(w)`$ and $`j=\sigma(v)`$. We want to
make $`v`$ the hole while only $`w`$ lies below the edge of length $`v`$. If
$`v`$ has a child, call it $`c`$ and put $`k=\sigma(c)`$. Write $`Z=F_k`$ for
the labels below $`v`$, and $`A`$ for the labels of $`H`$ outside
$`Z\cup\{v\}`$.

**Lemma.** *In each of these cases we gain the star edge $`\{0,v\}`$ and keep
the others.*

1. *The label $`v`$ is a leaf, and $`\lvert v-w\rvert=j`$.*
2. *The label $`v`$ is a leaf, and we can make it the hole by hole moves that
   keep all star edges and do not change the edges at $`w`$.*
3. *There is a child $`c`$, and a pair of length $`j`$ that contains $`w`$ joins
   $`A`$ to $`Z`$.*
4. *There is a child $`c`$, and a pair of length $`j`$ or $`k`$ without $`w`$
   joins $`A`$ to $`Z`$. After sliding the edge of this length there, $`v`$ is a
   leaf as in case 2.*

In case 1 slide $`e_j`$ to $`\{v,w\}`$. Then $`v\in F_v`$, a direct gain. In
case 2 we get $`F_v=\{w\}`$ for the hole $`v`$, also a direct gain. In case 3
slide $`e_j`$ to the given pair. Before this, $`e_v`$ was the only edge at
$`w`$. Now the path from 0 to $`v`$ enters $`w`$ by one of its two edges and
leaves by the other, so it contains $`e_v`$. Again $`v\in F_v`$. In case 4 both
slides are legal, since $`e_j`$ joins $`A`$ to $`Z\cup\{v\}`$ and $`e_k`$ joins
$`Z`$ to $`A\cup\{v\}`$. Afterwards $`v`$ has lost one of its two edges, and
$`w`$ is still a leaf on length $`v`$.

One hole move is enough in case 2 if $`h`$ has a partner at the distance
$`\sigma(v)`$ other than $`v`$ and $`w`$.

**The fourth corner.** Let $`\pi`$ be the parent of $`v`$ and put
$`q=\pi+c-v`$. So $`q`$ has distance $`j`$ from $`c`$ and distance $`k`$ from
$`\pi`$. *There is a pair as in case 3 or 4 unless $`q\notin[0,N]`$, or
$`q=h`$, or $`q=w\in Z`$.* Otherwise $`q`$ is a label of $`H`$. It is not
$`v`$, since $`j\ne k`$. If $`q\in A`$, take the pair $`\{q,c\}`$ of length
$`j`$. If $`q\in Z`$, take the pair $`\{\pi,q\}`$ of length $`k`$.

If $`q`$ lies outside $`[0,N]`$, then $`\pi`$ and $`c`$ are on the same side of
$`v`$, and $`q=v\pm(j+k)`$. So this exception needs long edges at $`v`$.

#### Gaining by two slides

**Lemma.** *Let $`c\ne h`$ be a free label without a direct gain. Let $`e_k`$
with $`k\ne c`$ be an edge that is not a star edge, on the path from 0 to
$`c`$. We can slide it so that $`c\in F_c`$ if a pair of length $`k`$ joins*

- *$`F_c`$ to $`F_k`$, where these are disjoint, or*
- *$`F_c`$ to a label of $`H`$ outside $`F_k`$, where $`F_c\subset F_k`$.*

Without $`e_c,e_k`$ the tree has three parts. One contains 0, one contains
$`c`$, and the third is $`F_c`$. In the first case $`e_c`$ and $`e_k`$ join the
other two parts to that of 0. In the second case they join them to that of
$`c`$. In both cases we slide $`e_k`$ so that they join the other two parts to
$`F_c`$. Then the path from 0 to $`c`$ contains $`e_c`$.

#### What is left of the gain claim

These steps almost always suffice. For $`N=12`$ they fail for just one of the
2,623,177 hole trees. In [random tests](#checking-trees-with-a-hole) they failed
for 523 of 15.9 million trees, all with $`N\le30`$. Even then another route
gives a star edge in at most three moves. For a proof we have to show that not
all good leaves are blocked at once, or find a gain in this case.

- *The hole may not reach $`v`$.* It takes every length up to $`N/2`$, so only
  long edges can prevent this.
- *The fourth corner may be missing.* Then use other pairs of length $`j`$ or
  $`k`$. If there are none, translations by $`j`$ and by $`k`$ preserve $`Z`$,
  except at $`v,w,h`$. Without these exceptions, two such periods with
  $`j+k\le N`$ would make $`Z`$ a union of residue classes modulo their greatest
  common divisor. This is impossible, as $`\pi\in A`$ and $`c\in Z`$ are
  congruent.
- *Several good leaves.* The lemma uses them one at a time. But the root has at
  least two children, so there are always at least two. We can also exchange
  good leaves by hole moves.

### The next spoke at 0

This is a plan for the question above that adds the spokes at 0 one by one, from
the longest down. It needs no induction on $`N`$. We now allow swaps of leaves
on **any** two lengths. So let $`x,y\notin\{0,N\}`$ be leaves on lengths
$`d\ne e`$. A swap gives length $`e`$ to $`x`$ and length $`d`$ to $`y`$, at any
available positions that do not join $`x`$ to $`y`$. As before, slides of the
two lengths can do this unless they are the missing lengths of a lock with the
ends $`\{x\},\{y\}`$.

Fix $`1\le M<N`$ and put $`s=N-M`$. Consider the trees containing every spoke
$`\{0,j\}`$ with $`j>M`$. We only move edges of length at most $`M`$. The labels
in $`R=\{0\}\cup[M+1,N]`$ always stay connected by the spokes.

**Top spoke claim (open).** *From each of these trees, slides and swaps of
lengths at most $`M`$ lead to a tree containing $`\{0,M\}`$.*

Using this for $`M=N-1,N-2,\ldots,1`$ takes every tree to the star at 0. So the
claim and the opening of all locks with two singleton ends would together prove
the sliding conjecture.

**Two branches.** If $`\{0,M\}`$ is missing, the edge of length $`M`$ is
$`\{x,x+M\}`$ with $`1\le x\le s`$. It hangs $`x`$ from $`R`$. Let $`S`$ be the
branch below it, so $`S`$ is the side of its cut that contains $`x`$. The edge
can slide to $`\{y,y+M\}`$ for every $`y\in S\cap[1,s]`$. Let $`U`$ be the
branch at $`M`$, which consists of $`M`$ and all labels whose path to 0 passes
$`M`$. If $`M\in S`$ we can slide the edge of length $`M`$ to $`\{0,M\}`$ and
are done. The idea is to shrink $`S`$ and $`U`$ to one label each.

**First lemma.** *If $`S=\{x\}`$ and $`M`$ is a leaf, at most two moves lead to
$`\{0,M\}`$.*

Let $`k<M`$ be the length at $`M`$. Then $`x+k\le s+M-1<N`$. If $`x+k\ne M`$,
swap $`x`$ and $`M`$, using the edges $`\{0,M\}`$ and $`\{x,x+k\}`$. If
$`x+k=M`$, slide the edge of length $`k`$ to $`\{x,M\}`$. Now $`M\in S`$.

**Exchange step.** *Let $`M\notin S`$ be a leaf on length $`k`$ and let
$`w\in S`$ be a leaf of the tree on length $`i`$. For either sign, if
$`c=w\pm k`$ is a label in $`[0,N]`$ other than $`M`$, at most two moves hang
$`w`$ from $`c`$ and make $`M`$ a leaf on length $`i`$ instead.*

If $`M+i\le N`$ or $`M-i\ne w`$, swap $`w`$ and $`M`$, using $`\{M,M+i\}`$ or
$`\{M-i,M\}`$. Otherwise slide the edge of length $`i`$ to $`\{w,M\}`$ and then
the edge of length $`k`$ to $`\{w,c\}`$.

If $`M`$ now hangs from a label of $`S`$, it is in $`S`$ and we are done.
Otherwise, if $`c\notin S`$, the branch $`S`$ has lost exactly the label $`w`$.

**Star lemma.** *Let $`M`$ be a leaf on the unit edge. Suppose that
$`\lvert S\rvert\ge2`$ and that $`S`$ is a star with center $`x`$, the end of
the edge of length $`M`$. Then at most $`2\lvert S\rvert-1`$ moves lead to
$`\{0,M\}`$.*

If $`M-1\in S`$ slide the unit edge there. Otherwise take the leaves
$`u_1,\ldots,u_r`$ of $`S`$ by increasing lengths $`i_1<\cdots<i_r`$ and put
$`i_0=1`$. Use the exchange step for $`u_1,u_2,\ldots`$ in this order, until
$`M\in S`$. At $`u_j`$ the label $`M`$ is on length $`i_{j-1}<i_j`$. Choose
$`c`$ between $`x`$ and $`u_j`$. Then $`c<M`$, and $`c\notin S`$ since the
leaves closer to $`x`$ have already left $`S`$. At the end $`S=\{x\}`$ and $`M`$
is on length $`i_r`$. Now swap $`x`$ and $`M`$ by $`\{x,u_r\}`$ and $`\{0,M\}`$.

**Path lemma.** *Let $`M`$ be a leaf on the unit edge and let $`S`$ be a path
with the end $`x`$ on the edge of length $`M`$. Then at most
$`3\lvert S\rvert-1`$ moves lead to $`\{0,M\}`$.*

Again we may assume $`M-1\notin S`$. Let the path be $`x=a_0,a_1,\ldots,a_r`$
and let $`\ell_c`$ be the length of $`\{a_{c-1},a_c\}`$. We turn the path around
from its far end. For $`c=r,r-1,\ldots,1`$ we give $`a_c`$ the length at $`M`$
and give $`\ell_c`$ to $`M`$. Before this step $`M`$ is a leaf on
$`\ell_{c+1}`$, and the path $`H=\{a_{c+1},\ldots,a_r\}`$ hangs by the unit edge
from $`a_0,\ldots,a_c`$ or from a label outside $`S`$. For $`c=r`$ instead $`M`$
is on the unit edge and $`H`$ is empty.

- If $`H`$ hangs from $`a_c`$, move it away first. The labels $`\min H-1`$ and
  $`\max H+1`$ are both in $`[0,N]`$, so one of them is not $`a_c`$. Slide the
  unit edge there. If this label is $`M`$, slide the edge of length
  $`\ell_{c+1}`$ back to $`\{a_c,a_{c+1}\}`$. Then $`M\in S`$ and we are done.
- Now $`a_c`$ is a leaf. Use the exchange step for it, with the contact
  $`a_{c+1}`$, or for $`c=r`$ with one of $`a_r\pm1`$ other than $`M`$. Stop if
  $`M\in S`$. Otherwise $`a_c`$ has joined $`H`$ and $`M`$ is on $`\ell_c`$.

After $`c=1`$ move $`H`$ away from $`x`$ in the same way if necessary. Then
$`x`$ is a leaf. Swap $`x`$ and $`M`$ by $`\{x,a_1\}`$ and $`\{0,M\}`$.

**Other branches.** Let $`M`$ be a leaf on a length $`k`$, and let length $`k`$
join $`S`$ to a label outside $`S\cup\{M\}`$. This always holds for $`k=1`$. The
[exchange theorem](#exchanging-a-leaf-with-a-branch) reaches $`\{0,M\}`$ if
$`k`$ and all lengths in $`S`$ are at most $`\lceil N/2\rceil`$, or if $`k=1`$
and $`\lvert S\rvert\le7`$. The proofs swap leaves on two longer lengths, so
they need more than swaps with the unit edge.

**Swaps with the unit edge only.** *Let $`S=\{x\}`$, let $`M`$ be a leaf on
length $`k\ge2`$ and $`b`$ a leaf on the unit edge. If $`b-k`$ or $`b+k`$ is in
$`[0,N]\setminus\{x,M\}`$, two swaps with the unit edge lead to $`\{0,M\}`$ as
well.* First swap $`b`$ and $`M`$, giving $`\{M,M+1\}`$. Then swap $`x`$ and
$`M`$ by $`\{x-1,x\}`$ and $`\{0,M\}`$.

**What remains.** A removal can leave $`M`$ on a longer edge. There are two
gaps.

1. *Bring $`M`$ onto the unit edge without enlarging $`S`$, or shrink $`S`$ with
   $`M`$ on a longer edge.* One hard case is a leaf $`M`$ on a length $`k`$ and
   a unit leaf $`b`$ with $`N-k<b<k`$. No edge of length $`k`$ fits at $`b`$, so
   these two cannot be swapped.
2. *Shrink $`S`$ when $`M`$ is on the unit edge, $`\lvert S\rvert\ge8`$ and some
   length in $`S`$ is greater than $`\lceil N/2\rceil`$.*
   This is a case of the [exchange claim](#exchanging-a-leaf-with-a-branch)
   below. Consider only three kinds of moves, which exist whatever the rest of
   the tree looks like. Slide a part of $`S`$ to a label outside $`S`$, join
   $`M`$ to $`S`$ by a slide or a swap, or swap two leaves of $`S`$ so that one
   leaves it. The [checker](#checking-the-next-spoke) finds that the trees on
   $`S`$ allowing none of these are very rare.

| $`M`$ | $`s`$ | Trees on $`S`$, $`\lvert S\rvert\ge2`$ | None of the moves, $`\lvert S\rvert=2`$ | $`\lvert S\rvert\ge3`$ |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 1 | 1,740 | 3 | 2 |
| 10 | 1 | 11,585 | 2 | 1 |
| 11 | 1 | 85,676 | 4 | 7 |
| 12 | 1 | 715,305 | 3 | 4 |
| 12 | 2 | 800,981 | 6 | 5 |
| 13 | 1 | 6,525,244 | 5 | 20 |
| 13 | 3 | 7,326,225 | 9 | 5 |

They consist mostly of long edges, such as the path $`\{1,9\},\{3,9\}`$ for
$`M=11`$.

**Evidence for the claim.** It holds for all $`M,s\le8`$, always within three
moves, and within four if only swaps involving the unit edge are allowed. In
random trees with $`M\le40`$ we lowered the pair
$`(\lvert S\rvert,\lvert U\rvert)`$ in lexicographic order until one of the
lemmas applied. Among 26.3 million steps, 220 needed two moves and all others
needed one. A proof could try to show that this pair can always be lowered.

### Exchanging a leaf with a branch

The second gap is one case of a question about [locks][unit-locks] that also
covers most of the [singleton reduction](#reduction-to-a-single-leaf). Take a
tree and let $`W`$ be the side missing 0 and $`N`$ of the cut at the edge of
length $`d`$. Let $`x\in W`$ be its end there. Let $`m\notin W\cup\{0,N\}`$ be a
leaf on another length $`k`$. We say that a label $`y`$ *takes* length $`e`$ if
$`y-e`$ or $`y+e`$ is in $`[0,N]`$, so if $`e\le\max(y,N-y)`$.

**Exchange claim (open).** *Suppose that $`m`$ takes $`d`$ and all lengths in
$`W`$, that $`k`$ is less than all lengths in $`W`$, and that some $`f\in W`$
has a neighbor $`o=f\pm k`$ in $`[0,N]`$ outside $`W\cup\{m\}`$. Then slides and
leaf swaps lead to a tree in which $`m`$ is a leaf on length $`d`$. They only
move the edges in $`W`$ and those of lengths $`k`$ and $`d`$.*

For $`k=1`$ the last two conditions always hold, since one of $`\min W-1`$ and
$`\max W+1`$ is not $`m`$.

**Theorem.** *Keep the hypotheses of the claim, but let $`k`$ also be greater
than lengths in $`W`$. The conclusion holds in each of these cases.*

1. *Every label of $`W\cup\{m\}`$ takes $`k`$ and all lengths in $`W`$.*
2. *$`k`$ is less than the lengths at all leaves of $`W`$ other than $`x`$. If
   two labels of $`W\cup\{m\}`$ differ by $`k`$ or by a length in $`W`$, they
   are joined by an edge in $`W`$.*
3. *$`k=1`$ and $`\lvert W\rvert\le7`$.*

Case 1 applies whenever $`k`$ and all lengths in $`W`$ are at most
$`\lceil N/2\rceil`$, for branches of any size. The length $`d`$ may be longer.
Cases 1 and 3 use a computer for a finite step. The proofs are below.

**Consequences.** Suppose that all locks with two singleton ends open, so that
swaps amount to slides. Call an edge *long* if its length is greater than
$`\lceil N/2\rceil`$.

- *Next spoke.* Take $`m=d=M`$ and $`W=S`$. The label $`M`$ takes every length
  up to $`M`$.
- *Locks of the second kind.* Take $`k=1`$ and $`m=1`$, which takes every length
  below $`N`$. If a best forest of the [singleton
  reduction](#reduction-to-a-single-leaf) had $`B=\{1\}`$, the exchange would
  give $`\{1,d+1\}`$ without moving a correct edge. Then 1 would be joined to 0
  without the unit edge. This contradicts the preference for $`1\notin B`$. So
  by case 1 the other end contains a long edge, and the claim would exclude
  these locks altogether.
- *Locks of the first kind.* Take $`k=1`$ and $`m=d`$. The exchange would give
  $`\{0,d\}`$ and improve the score. So by case 1 the other end contains a long
  edge. With the claim it would contain a length above $`\max(d,N-d)`$.

So by induction on $`N`$, slides connect all trees if two kinds of locks open:
those with **two singleton ends**, and those of the two kinds above whose other
end contains a **long edge**.

**Two limits.** For $`N=8`$ let $`m=d=4`$ be on the unit edge, and let the edges
$`\{1,5\}`$ and $`\{1,6\}`$ form the rest of the lock. So $`W=\{1,6\}`$ has
length 5, which 4 does not take. No moves of these three edges give $`\{0,4\}`$.
This happens in whole trees, so such a lock of the first kind can only open by
moving other edges.

Swaps with the unit edge alone do not suffice either. For $`N=7`$ let $`m=5`$ be
on the unit edge and let $`W=\{1,3\}`$ hang by $`\{1,6\}`$. Slides and swaps
with the unit edge never make 5 a leaf on length 5. The full claim needs swaps
of leaves on two longer lengths. So the locks with two singleton ends may miss
any two lengths, not just 1 and another. But swaps with the unit edge [seem to
suffice](#only-swaps-with-the-unit-edge) if a few other edges may move as well.

#### Moves for an exchange

Let $`S`$ be a part of $`W`$ connected by a tree $`T`$ of edges in $`W`$.
Suppose that $`S`$ hangs by length $`D`$ from a label outside $`S\cup\{m\}`$ and
that $`m`$ is a leaf on length $`K`$. For a length $`e`$ let $`C_e`$ be the set
of labels in $`S`$ with a neighbor at distance $`e`$ outside $`S\cup\{m\}`$. We
always assume that $`C_K`$ and $`C_D`$ are nonempty and that $`m`$ takes $`K,D`$
and all lengths in $`T`$.

A *clean exchange* $`(S,K\to D)`$ makes $`m`$ a leaf on length $`D`$, keeps
$`T`$ and hangs $`S`$ by length $`K`$ from a label outside $`S\cup\{m\}`$. We
may choose where $`S`$ hangs before and after it, since $`S`$ can slide to any
label of $`C_D`$ or $`C_K`$. There are four rules.

1. *Three slides.* Suppose one of the lengths $`K,D`$ joins $`m`$ to a label of
   $`S`$ and the other joins it to a label outside $`S`$. Slide $`K`$ and then
   $`D`$ to these positions, so that $`m`$ carries both edges. Finally slide
   $`K`$ to a contact of $`S`$ outside $`S\cup\{m\}`$.
2. *One label.* Let $`S=\{x\}`$. If $`m`$ has a neighbor at distance $`D`$ other
   than $`x`$, swap $`x`$ and $`m`$. Otherwise slide $`D`$ to $`\{x,m\}`$ and
   then $`K`$ away from $`m`$ to $`x`$.
3. *Splitting.* Let an edge of $`T`$ of length $`\ell`$ split $`S`$ into $`A`$
   and $`B`$.
   - (a) If $`C_K`$ meets $`B`$ and $`C_D`$ meets $`A`$, let $`S`$ hang at
     $`A`$. Exchange $`(B,K\to\ell)`$, then $`(A,\ell\to D)`$. For the second
     one, $`A`$ has a contact of length $`\ell`$ with $`B`$, which has left.
     Slide $`\ell`$ back.
   - (b) If $`C_\ell`$ meets $`B`$, while $`C_K`$ and $`C_D`$ meet $`A`$, let
     $`B`$ leave by length $`\ell`$. Exchange $`(A,K\to D)`$ and slide $`\ell`$
     back.
4. *Swinging.* Let $`A`$ and $`B`$ be as in rule 3. Suppose that $`A`$ contains
   labels $`f\in C_K\cap C_D`$ and $`z\in C_\ell`$ with $`z\ne f`$, and that
   both $`K`$ and $`D`$ join $`B`$ to $`A`$. Now $`B`$ can hang from $`A`$ by
   any of $`\ell,K,D`$, and $`S`$ can hang by any of them too. Make five
   exchanges.
   - $`(B,K\to\ell)`$, so that $`B`$ hangs from $`A`$ by $`K`$.
   - $`(S,\ell\to D)`$, so that $`S`$ hangs at $`z`$ by $`\ell`$.
   - $`(B,D\to K)`$, so that $`B`$ hangs from $`A`$ by $`D`$.
   - $`(S,K\to\ell)`$, so that $`S`$ hangs at $`f`$ by $`K`$.
   - $`(B,\ell\to D)`$, so that $`B`$ hangs from $`A`$ by $`\ell`$ again.

   In the second and fourth, apply rule 3(a) to the current tree on $`S`$ at an
   edge on the path in $`A`$ from $`z`$ to $`f`$.

Every exchange used by rules 3 and 4 concerns a smaller set. So they fit into an
induction on $`\lvert S\rvert`$.

#### Lengths that every label takes

**Clean exchange theorem.** *If every label of $`S\cup\{m\}`$ takes $`K,D`$ and
all lengths in $`T`$, there is a clean exchange $`(S,K\to D)`$.*

The hypothesis passes to all exchanges in the rules. So take a smallest
counterexample, to which no rule applies. Then $`\lvert S\rvert\ge2`$. By rule
3(a) we have $`C_K=C_D=\{f\}`$ for some $`f`$. Put $`V=S\setminus\{f\}`$. All
neighbors of $`V`$ at distances $`K`$ and $`D`$ are in $`S\cup\{m\}`$. By rule 1
the neighbors of $`m`$ at these distances are all outside $`S`$ or all in $`S`$.
Put $`P=V`$ in the first case and $`P=V\cup\{m\}`$ in the second. In both cases
all neighbors of $`P`$ at distances $`K`$ and $`D`$ are in $`P\cup\{f\}`$.

*Residue classes.* Let $`h=\gcd(K,D)`$. *Then $`P`$ is a union of full residue
classes modulo $`h`$ in $`[0,N]`$, none of them containing $`f`$.* Let $`G`$ be
the graph on $`[0,N]`$ joining labels at distance $`K`$ or $`D`$. If
$`K+D\le N+1`$, the members of a class among any $`K+D`$ consecutive labels form
a cycle of $`G`$, by steps $`+K`$ and $`-D`$. It has at least three labels, so
the whole class is 2-connected in $`G`$. If $`K+D>N+1`$, consider the same
cycles on $`[0,K+D-1]`$ and delete the labels above $`N`$. If this breaks the
cycle of some $`w\in P`$, walk from $`w`$ along it to an end, in a direction
avoiding $`f`$. The last label is in $`P`$ but does not take both $`K`$ and
$`D`$, a contradiction. So in each case the class of $`w`$ stays connected
without $`f`$, and $`P`$ contains all its labels other than $`f`$. Since $`f`$
has a neighbor at distance $`K`$ outside $`P`$, it is not in this class.

Let $`h'`$ be the least divisor of $`h`$ such that $`P`$ is a union of full
classes modulo $`h'`$. A class of $`q`$ labels takes length $`eh'`$ only if
$`e\le q/2`$. This holds for the two multiples $`K,D`$ of $`h'`$, so every class
in $`P`$ has $`q\ge4`$ labels, and $`N\ge3h'+2`$. Let $`q`$ be the least class
size. Apart from $`K,D`$ there are at most $`\lfloor q/2\rfloor-2`$ multiples of
$`h'`$ among the lengths in $`T`$. Call the other edges of $`T`$ *cross edges*.
All edges at $`f`$ are cross edges.

*Contacts of cross edges.* *If $`\ell`$ is the length of a cross edge,
$`C_\ell`$ contains a label other than $`f`$.* Since $`h'`$ is least, there are
classes $`Y_1,Y_2`$ modulo $`h'`$ outside $`P`$ such that $`Y_1+\ell`$ and
$`Y_2-\ell`$ are classes of $`P`$. Put $`A_1=Y_1\cap[0,N-\ell]`$ and
$`A_2=Y_2\cap[\ell,N]`$. If the statement fails, each $`y\in A_1`$ is $`f`$ or
$`m`$, or $`y+\ell=m`$. Similarly each $`y\in A_2`$ is $`f`$ or $`m`$, or
$`y-\ell=m`$. No label of $`P`$ lies strictly between $`N-\ell`$ and $`\ell`$.
So $`2\ell-N\le h'`$ and $`N-\ell\ge(N-h')/2\ge h'+1`$. Hence $`A_1`$ contains
the least label of $`Y_1`$, and $`A_2`$ the greatest of $`Y_2`$.

- Suppose $`A_1=\{f\}`$. Then $`f<h'`$ and $`N-\ell<f+h'`$, so $`f+\ell`$ is the
  greatest label of a class of $`P`$. Thus $`f+\ell\ge3h'+1`$ and
  $`\ell\ge2h'+2`$. But $`f+\ell-h'\in P`$ takes $`\ell`$ only upwards, so
  $`f+2\ell-h'\le N<f+\ell+h'`$ and $`\ell<2h'`$, a contradiction. By reflection
  $`A_2\ne\{f\}`$.
- Suppose $`m\notin P`$. Then $`A_1`$ and $`A_2`$ are subsets of $`\{f,m\}`$
  containing $`m`$, so $`Y_1=Y_2`$. This class has at least three labels. Its
  least and greatest labels are in $`\{f,m\}`$, and $`A_1`$, $`A_2`$ are
  intervals of the class at its two ends. So $`A_1=A_2=\{m\}`$, which is absurd.
- Suppose $`m\in P`$. Then $`m-\ell\in A_1`$ and $`m+\ell\in A_2`$. If
  $`A_1=\{m-\ell\}`$, we get $`m>N-h'`$ and hence $`\ell<h'`$. Then
  $`[0,N-\ell]`$ contains two labels of $`Y_1`$, a contradiction. So $`f`$ is in
  $`A_1`$ and likewise in $`A_2`$. Both $`m-\ell`$ and $`m+\ell`$ differ from
  $`f`$ by $`h'`$, so $`\ell=h'`$, a contradiction.

*Counting.* For an edge of $`T`$ let $`B`$ be its side without $`f`$. By rules
3(b) and 4, for every cross edge one of the lengths $`K,D`$ does not join $`B`$
to $`S\setminus B`$. We call $`B`$ closed for this length. Delete all cross
edges and call the remaining trees *clusters*. One of them is $`\{f\}`$. Each of
the others lies in one class modulo $`h'`$.

- Let $`\rho`$ be a class of $`P`$ modulo $`h`$ with $`m\notin\rho`$. Suppose
  that $`\{s\}`$ is a cluster with $`s\in\rho`$. Let $`B_s`$ be the branch of
  $`T`$ at $`s`$, and $`B_1,B_2,\ldots`$ the branches below it. Say $`B_s`$ is
  closed for $`K`$. Let $`X\subset\rho`$ consist of the labels of $`\rho`$ in
  those $`B_i`$ that are not closed for $`K`$. It contains the neighbors of
  $`s`$ at distance $`K`$. All neighbors of $`X`$ in $`G`$ are in
  $`X\cup\{s\}`$, so $`X=\rho\setminus\{s\}`$ as $`\rho`$ is 2-connected. But
  these $`B_i`$ are closed for $`D`$, and $`s`$ has a neighbor in $`\rho`$ at
  distance $`D`$, a contradiction.
- So every cluster meeting $`\rho`$ has at least two labels. If $`P`$ has a
  class modulo $`h'`$ without $`m`$, its clusters contain at least $`q/2`$ edges
  of $`T`$ whose lengths are multiples of $`h'`$. This is too many.
- The remaining case is that $`P`$ is a single class modulo $`h'`$ with
  $`m\in P`$. Let $`\{f,w\}`$ be an edge of $`T`$ of length $`\ell`$. Neighbors
  of $`P`$ at distance $`\ell`$ are outside $`P`$. By rule 3(b) its side $`B`$
  contains only labels whose neighbors at distance $`\ell`$ are all $`f`$. These
  are among $`w`$ and $`2f-w`$. Thus $`2w-f\notin[0,N]`$, and the same holds for
  $`2f-w`$ in place of $`w`$ if it is in $`B`$. So no label of $`V`$ is in
  $`J=[f/2,(N+f)/2]`$. As $`N/2>h'`$ this interval meets $`P`$, so it contains
  $`m`$ and no other label of $`P`$. So $`N/2<2h'`$. Hence $`q=4`$,
  $`\{K,D\}=\{h',2h'\}`$ and $`T`$ is a star with center $`f`$. Let $`a`$ be the
  least label of $`P`$. If $`m=a`$, then $`(N+f)/2<a+h'`$ contradicts
  $`N>a+3h'`$ and $`a<h'`$. So by reflection $`m=a+h'`$. Now $`N+f<2a+4h'`$
  gives $`f<a+h'`$. Then $`m`$ does not take the length $`a+3h'-f`$ of the edge
  from $`f`$ to $`a+3h'`$, a contradiction.

**Arbitrary $`d`$.** *If every label of $`S\cup\{m\}`$ takes $`K`$ and all
lengths in $`T`$, and $`m`$ takes $`D`$, then slides and swaps make $`m`$ a leaf
on length $`D`$.* This is case 1 of the theorem. Now the edges in $`S`$ may
change. The rules become simpler. In rule 3(a) the exchange of $`B`$ is still
clean, by the last theorem. In rule 3(b) it is enough that $`C_\ell`$ meets
$`B`$ and $`C_K,C_D`$ meet $`A`$. Rule 4 becomes the following.

- *Half swing.* Suppose that $`C_D\ni g`$ and $`C_\ell\ni z`$ for two labels
  $`g\ne z`$ of $`A`$, and that $`K`$ joins $`B`$ to $`A`$. Exchange
  $`(B,K\to\ell)`$, so that $`B`$ hangs from $`A`$ by $`K`$. Then use rule 3(a)
  for $`\ell\to D`$ at an edge on the path from $`z`$ to $`g`$.

Again suppose that no rule applies. Define $`g`$ by $`C_K=C_D=\{g\}`$, put
$`V=S\setminus\{g\}`$ and define $`P`$ as before. *Then $`P`$ is a union of full
classes modulo $`K`$, none containing $`g`$.* For $`K+D\le N+1`$ this follows as
before. Otherwise suppose that $`K`$ joins $`g`$ to a label of $`P`$, say to
$`g-K`$. Then $`g+K\le N`$ is outside $`S\cup\{m\}`$. Let $`u=g\pm D`$ be
outside $`S\cup\{m\}`$. If $`u\ge K`$, then $`u-K`$ is a neighbor of $`g-K`$ at
distance $`D`$, so it is in $`P`$, and then its neighbor $`u`$ is in
$`P\cup\{g\}`$, a contradiction. So $`u<K\le g`$ and $`u=g-D`$. Hence
$`K+D\le(N-g)+g=N`$, a contradiction.

For an edge of $`T`$ let $`B`$ be its side without $`g`$. Call the edge closed
if $`K`$ does not join $`B`$ to $`S\setminus B`$. If it is not closed,
$`C_\ell\subset\{g\}`$ by rule 3(b) and the half swing. Let $`\Lambda`$ consist
of $`K`$ and the lengths of the edges that are not closed. So for
$`e\in\Lambda`$ all neighbors of $`V`$ at distance $`e`$ are in
$`V\cup\{g,m\}`$. Delete the closed edges and let $`c`$ be the number of
remaining trees without $`g`$. Each of these *clusters* is closed for $`K`$, and
$`\lvert\Lambda\rvert-1=\lvert V\rvert-c`$.

Let $`L=\max\Lambda`$, $`a=\min V`$ and $`b=\max V`$. No label taking $`L`$ is
both less than $`L`$ and greater than $`N-L`$. We bound the number of labels in
$`[0,L)`$ and in $`(N-L,N]`$ from below by means of $`a`$ and $`a+e`$, and of
$`b`$ and $`b-e`$, for $`e\in\Lambda\setminus\{L\}`$.

*The case $`m\notin P`$.* Every cluster has at least three labels, since it
contains a full class and no edge has length $`K`$. So
$`\lvert\Lambda\rvert-1\ge\frac23\lvert V\rvert`$. We show
$`\lvert V\rvert\ge2\lvert\Lambda\rvert-2`$, which is a contradiction.

- Let $`\{g,w\}`$ be an edge of $`T`$ of length $`\ell`$. If $`g+K\le N`$, then
  $`w+K>N`$. Otherwise $`w+K\in V`$ has the neighbor $`g+K`$ at distance
  $`\ell`$, and rule 3(b) or the half swing applies. Similarly $`g-K\ge0`$
  implies $`w-K<0`$. Since $`w`$ takes $`K`$, only one of these happens, say
  $`g<K`$ and $`g+K\le N`$.
- Let $`z\in V`$ and $`e\in\Lambda`$. If $`z\pm e=g`$, then $`z+K>N`$, since
  otherwise $`z+K\in V`$ has the neighbor $`g+K`$. So $`z-e=g`$. In the same way
  $`z\pm e=m`$ implies either $`z-e=m<K`$ and $`z>N-K`$, or $`z+e=m>N-K`$ and
  $`z<K`$.
- We have $`a<K`$ and $`b>N-K`$. So $`a-e<0`$ and $`a+e\in V\cup\{m\}`$ for all
  $`e\in\Lambda`$. If $`L\le a+e\in V`$ with $`e\ne L`$, then
  $`a+e-L\in\{g,m\}`$. Similarly $`b+e>N`$, and $`b-e\in V\cup\{g,m\}`$. If
  $`N-L\ge b-e\in V`$, then $`b-e+L=m`$.
- So we lose at most the following labels. For $`g`$ these are $`a+e=g+L`$ and
  $`b-e'=g`$. Both together would give $`g+L\le b=g+e'<g+L`$. For $`m<K`$ they
  are $`a+e=m+L`$ and $`b-e'=m`$, which exclude each other in the same way. For
  $`m>N-K`$ they are $`a+e=m`$ and $`b-e'+L=m`$. Both together would give
  $`a+L>m>b`$, but $`a+L\in V\cup\{m\}`$. So we lose at most two labels.

*The case $`m\in P`$.* Here we only bound $`\lvert P\rvert`$. At least two
labels of a single class modulo $`K`$ cannot form a cluster. Its edges would
have lengths $`eK`$ with $`e\ge2`$, and too few of them fit or are taken. So a
cluster is one label $`m\pm K`$ or contains a full class and another label. In
the second case it has at least four labels, unless it contains a label whose
only neighbor at distance $`K`$ is $`m`$. There are at most two such labels. So
$`c\le(\lvert V\rvert+6)/4`$ and
$`\lvert\Lambda\rvert-1\ge\frac34\lvert V\rvert-\frac32`$.

- Let $`P`$ contain at least two classes modulo $`K`$. Then again $`a<K`$ and
  $`b>N-K`$. If $`a-e\ge0`$, then $`e<K`$ and $`a+e<a+K\le N`$. So always
  $`a+e\in P\cup\{g\}`$, and similarly for $`b-e`$. We count labels of $`P`$.
  The label $`g`$ causes at most one loss at each end. The label $`m`$ causes a
  loss at both ends only for $`a+e=m\ge L`$ and $`b-e'=m\le N-L`$, but then
  $`m\in P`$ is in neither interval. If $`m<a`$, it causes a loss at each end
  but is itself a new label in $`[0,L)`$, and similarly for $`m>b`$. So we lose
  at most three labels in total and $`\lvert P\rvert\ge2\lvert\Lambda\rvert-3`$.
  Together with the previous bound this gives $`\lvert V\rvert\le10`$.
- Let $`P`$ be a single class of $`q\ge4`$ labels. If some $`e\in\Lambda`$ is
  not a multiple of $`K`$, all labels of $`V`$ have distance $`e`$ from $`g`$,
  but $`\lvert V\rvert\ge3`$. So $`\lvert\Lambda\rvert\le q/2`$, which gives
  $`q\le5`$.

So $`\lvert P\rvert\le11`$. The sizes of the classes, which differ by at most
one, and the place of $`m`$ leave 164 patterns. For each of them the conditions
on $`N,K,D,g`$, the classes and the lengths in $`\Lambda`$ are linear. The
[solver](#checking-the-exchange-claim) shows that they contradict each other for
all $`N`$.

#### Leaves that are not blocked

Here is the proof of case 2, which allows long edges. It gives a clean exchange
with at most $`2\lvert W\rvert`$ moves. The case $`\lvert W\rvert=1`$ is rule 2.

Root the tree on $`W`$ at $`x`$ and write $`e_v`$ for the length of the edge
from $`v`$ to its parent. Take the leaf $`v_0\ne x`$ with the least $`e_{v_0}`$.
Let $`v_0,\ldots,v_s`$ be the longest path towards $`x`$ in which each
$`v_{i+1}`$ is the parent of $`v_i`$, has no other child and is not $`x`$.
Choose $`i`$ with the least $`e_{v_i}`$.

Let $`v_0,\ldots,v_i`$ leave $`W`$ in this order. Each leaves by a swap with
$`m`$, which passes its length on to $`m`$. First $`v_0`$ moves to the label at
distance $`k`$ on the side of its parent. It lies strictly between the two since
$`k<e_{v_0}`$, and it is outside $`W\cup\{m\}`$ by hypothesis. Then $`v_{j+1}`$
hangs from $`v_j`$ by their old edge. The neighbors of $`m`$ are outside $`W`$
by hypothesis.

Now $`m`$ is on length $`e_{v_i}\le e_{v_0}`$. This is less than the length at
every leaf that remains. Only the parent of $`v_i`$ can be a new leaf. Then it
is $`v_{i+1}`$, whose length is greater by the choice of $`i`$. So we can repeat
this until only $`x`$ is left, with its contact to the last label that left.
Exchange $`x`$ and $`m`$ by rule 2. Finally slide the edges in $`W`$ back, the
last one first.

#### Small branches

For case 3 we use the rules with two additions. They change the edges in $`S`$.

- *Leaf pairs.* Let $`u,v`$ be leaves of $`T`$ on lengths $`i,j`$ with
  $`u\in C_j`$ and $`v\in C_i`$. Suppose that $`C_D`$ meets
  $`A=S\setminus\{u,v\}`$ and that $`m`$ has a neighbor at distance $`K`$ other
  than $`u,v`$. Swap $`u`$ and $`v`$, so that both leave. Continue with $`A`$ if
  it has a contact of length $`K`$.
- *Inner moves.* Let $`w`$ be a leaf of $`T`$ on length $`i`$. Let an edge of
  length $`\ell`$ split $`S\setminus\{w\}`$ into $`A`$ and $`B`$. Suppose that
  $`K`$ joins $`w`$ to $`B`$, that $`w\in C_\ell`$ and that $`C_D`$ meets $`A`$.
  Hang $`w`$ from $`B`$ by $`K`$, which puts $`m`$ on length $`i`$. Slide
  $`\ell`$ to the contact at $`w`$, so that $`B\cup\{w\}`$ leaves. Continue with
  $`(A,i\to D)`$ if $`A`$ has a contact of length $`i`$.

A *pattern* is a tree on $`\lvert W\rvert`$ vertices with a direction for each
edge, which tells which end is larger. For one pattern the labels, $`N`$, $`m`$
and $`d`$ are integer variables, and the statement that the recursion by these
rules fails is a combination of linear inequalities. The
[solver](#checking-the-exchange-claim) shows that it has no solution. In a few
patterns there are solutions. For each one a search finds other moves. These
moves work under linear conditions, which we exclude before asking again. This
ends after finitely many steps.

| $`\lvert W\rvert`$ | Patterns | Patterns that need a search |
| ---: | ---: | ---: |
| 2 | 1 | 0 |
| 3 | 2 | 0 |
| 4 | 5 | 0 |
| 5 | 15 | 0 |
| 6 | 49 | 4 |
| 7 | 180 | 9 |

For $`\lvert W\rvert\le4`$ rules 1–3 suffice, so there is a clean exchange.

#### What is left of the exchange claim

For $`k=1`$ the claim is open only if $`\lvert W\rvert\ge8`$, some label of
$`W`$ does not take some length in $`W`$, and the hypothesis of case 2 fails. So
$`W`$ contains a long edge, and two labels of $`W\cup\{m\}`$ differ by 1 or by a
length in $`W`$ without being joined. We know no counterexample.

- Long edges only fit at labels near the ends. Let $`\ell`$ be the longest
  length in $`W`$. Every label of $`W`$ in the open interval from $`N-\ell`$ to
  $`\ell`$ fails to take it. A proof could first let such labels leave $`W`$, or
  remove the long edges one by one.
- The rules do not always suffice then, already for $`\lvert W\rvert=6`$. In the
  missing cases a label that has left on the unit edge comes back in a later
  swap.
- For $`k\ge2`$ a clean exchange need not exist, even in whole trees. Let
  $`N=13`$, $`m=d=11`$ and $`k=5`$. Let $`W`$ have the edges $`\{2,9\}`$,
  $`\{4,12\}`$, $`\{2,12\}`$ and hang by $`\{2,13\}`$. For $`k=1`$ the
  [checker](#checking-the-exchange-claim) always found one.

[unit-locks]: locks.md#locks-involving-the-unit-edge

## Moving the unit edge past the middle

**Midpoint theorem.** *For $`N\ge2`$, from any graceful tree
we can reach $`p_1\ge\lceil N/2\rceil`$ in at most*

```math
 5\lfloor (N-1)/2\rfloor+1
```

*slides. By reflection we can instead reach
$`p_1\le N-1-\lceil N/2\rceil`$.*

Delete the unit edge, writing $A$ for the tree containing
$`0,N`$ and $B$ for the other one. Put $`b=\max B`$ and call
the labels above $b$ high. We can always put the unit edge
at $`b,b+1`$. We show how to make $B$ contain a high label in
at most four more slides whenever $`2b<N`$. Repeat with the
new maximum, then place the unit edge one last time.

### A cut between high labels

Suppose $`b-1\in A`$. In $A$ take the first edge from $`b+1`$
toward $`b-1`$, of length $d$. Its removal leaves two parts.
Let $U$ be the one containing $`b-1`$. If $U$ contains a high
label we can finish this step in two slides.

Indeed $`2\le d\le\max(b+1,N-b-1)\le N-b`$, so $`b+d`$ is a
high label. Place the unit edge at $b$ to whichever of
$`b-1,b+1`$ is opposite $`b+d`$ across the cut. Slide the
cut edge to $`\{b,b+d\}`$. Both parts contained a high label,
so whichever one now misses the extremes has such a label.

Two reductions produce this cut.

1. If $`b-1\in B`$, its path to $b$ in $B$ has at least two
   edges, so we can choose an edge on it of length $`h>2`$.
   Slide it to $`\{b-1,b-1+h\}`$, keeping the unit edge at
   $`b,b+1`$. This works because $`b-1+h`$ is above $`b+1`$
   and at most $`2b-2`$. The part at $`b-1`$ now hangs from
   that high label, so the first edge test succeeds.
2. If $`b-1\in A`$ but $U$ contains no high label and $`d>2`$,
   slide the first edge to $`\{b-1,b-1+d\}`$. Its other end is
   above $`b+1`$ and at most $`2b`$, since the old edge went
   from $`b+1`$ down into $U$. Again the part at $`b-1`$ hangs
   from a high label different from $`b+1`$, as required.

### When the first edge has length two

It remains to consider $`U\subseteq[1,b-1]`$ with $`d=2`$.
Indeed if 0 were in $U$ then $N$ would be there as well.
The edge runs from $`b+1`$ to $`b-1`$.

If some $`u\in U`$ has $`u\ge2`$ and $`u-2\notin U`$, slide
this edge to $`\{u-2,u\}`$. The unit edge at $`b,b+1`$ keeps
the rest connected. If $`u-2\in B`$, use reduction 1.
Otherwise the first edge on the new path cannot have length
two, since the new length-two edge misses $`b+1`$. Use the
cut test or reduction 2. This costs at most four slides in all.

Otherwise $U$ contains no even label, since repeated subtraction
would give 0. It contains **every** odd label through $`b-1`$
by the same subtraction. If there are $s$ of them with $`s>1`$,
their tree needs $`s-1`$ distinct lengths, but length two is
unavailable, leaving only $`s-2`$. Thus $`b=2`$ and $`U=\{1\}`$.

Now $`B=\{2\}`$ and $`N\ge5`$. Put the unit edge at $`1,2`$
and slide $`\{1,3\}`$ to $`\{2,4\}`$. The new unit cut isolates
1. In the other tree take the first edge from 4 toward 0, of
length $`h<N`$. Its cut separates 0 from both 4 and 2.
Place the unit edge from 1 to whichever of $`0,2`$ is opposite
$`1+h`$, and slide the cut edge to $`\{1,1+h\}`$. The new
side missing the extremes contains 4. This proves the bound.

The [path checker][midpath] verifies every intermediate tree
for all starting trees through $`N=11`$. At that order the
longest of its 1,112,032 paths has 13 slides.

```sh
uv run scripts/graceful-sliding/check_middle.py --max-n 11
```

[midpath]: ../../scripts/graceful-sliding/check_middle.py

### A sweep through the middle

We can sometimes move considerably farther. For $`N\ge4`$ put

```math
 I=[L,U]\subseteq[2,N-2],\qquad U-L<\min(L,N-U).
```

The main example is the open middle third, with
$`L=\lfloor N/3\rfloor+1`$ and $`U=N-L`$. Call the labels
outside $I$ the set $W$. In a tree $T$, write $K$ for the
minimal subtree containing $W$. As before $B$ is the side
of the unit cut missing the extremes.

**Sweep theorem.** *From any $T$, one of the following is possible.*

- *Reach a tree with $`B\cap W\ne\varnothing`$.*
- *Find two edges $`\{a,N\},\{0,c\}`$ of the original tree, with*

```math
 L-1\le a<\min B\le\max B<c\le U+1,\qquad
 a<N/2<c,\qquad a+c\ne N.
```

*In the second case $K$ misses the entire interval $`[a+1,c-1]`$.
Each label of that interval can be made a unit leaf while
keeping $K$ fixed. In either case each walk takes at most
$`3|I|+1`$ slides.*

In particular, unless the original tree has these two opposing
spokes, we can make the unit cut meet an outer third. The
unit edge itself can then go there, by taking the unit contact
below the minimum or above the maximum of the new side.

**Proof.** Suppose $`B\subseteq I`$, so the unit edge is
outside $K$. Direct all edges outside $K$ toward it, with
each label outside $K$ carrying the length of its parent edge
as a [token](staircases.md#token-maps). We will start with token 1 at
$`x=\min B`$ or $`x=\max B`$. Put the unit edge at the
corresponding contact just outside $B$. This leaves $K$
unchanged.

For each $`i\ne x`$ outside $K$ give it the parent at its token
distance on the side away from $x$. If the step would go out
of range, take the opposite step instead. This last step
lands in $W$, since the token exceeds the distance to one
extreme and hence exceeds the width of $I$. In fact it lands
strictly outside $`[L-1,U+1]`$. All paths reach $K$, and none
of these steps hits $x$. We may choose either unit neighbor
as parent of $x$. The token map allows us to make these
changes in at most $`|I|-1`$ slides with the chosen unit
edge fixed. Now $x$ is a unit leaf.

Sweep to the right, putting $`y=x+1`$. The reverse works
by reflection. Put $`M(x)=\max(x,N-x)`$.

1. If $`y\notin K`$, let $d$ be its token. For
   $`d\le M(x)`$, place the unit edge at $`xy`$. Move the
   edge of length $d$ to start at $x$ and step left, or
   right if the left step is out of range. Its target has
   a path to $K$ avoiding $`x,y`$, by the choice of parents.
   This exchanges the two tokens. The new unit leaf is $y$,
   with all other parents already chosen by the same rule.
   Continue the sweep.
2. If $`y\in K`$, take the first edge on the path from $y$
   to $`x-1`$ in the tree without the unit leaf. This edge
   belongs to $K$. Indeed the path from $`x-1`$ to $K$ first
   hits it somewhere other than $y$, by the rule for parents.
   Let its length be $d$. If $`d\le M(x)`$, take a label $t$
   at distance $d$ from $x$. Attach $x$ by the unit edge to
   whichever of $`x-1,y`$ is opposite $t$ across the cut. Slide
   the cut edge to $`xt`$. Both parts of $K$ contained a label
   of $W$, so the first conclusion holds.

The only other possibility in either case is
$`M(x)<d\le M(y)`$. Thus $`y>N/2`$ and $`d=y`$. We stop
at the spoke $`\{0,y\}`$. This edge was present in the
**original** tree. If in $K$, it was never changed. Otherwise
the token at $y$ stayed fixed since the initial unit choice,
which itself did not change any edge of length above 1.
Its only possible parent is 0.

Start in both directions at each end of $B$. The initial
choice and normalization cost at most $`|I|`$ slides, the
exchanges at most $`2(|I|-1)`$, and the last step at most
three. If no walk gives the first conclusion, use the left
stop from $`\min B`$ and the right stop from $`\max B`$.
The two spokes have distinct lengths, so $`a+c\ne N`$.
Each pair of sweeps from the same start covers an interval
containing the middle label or labels. Their union covers
$`[a+1,c-1]`$, proving the result.

**Consequence.** *In any slide component in which $`B\subseteq I`$
always holds, the union of the sets $B$ is an interval and
equals the set of unit leaf labels.* Indeed all the intervals
obtained from individual trees contain the middle. The union
has at least two labels for even $N$ and at least three for
odd $N$, since the two spokes have different lengths.

The [sweep checker][sweep] tests all the steps on the open
middle third through $`N=11`$. At that order 684,176 starting
trees already meet the outside, 425,104 walks reach it and
the remaining 2,752 trees give the two spokes and the walks
to unit leaves. A separate check through $`N=10`$ uses
every interval allowed in the theorem.

```sh
uv run scripts/graceful-sliding/check_sweep.py --max-n 11
uv run scripts/graceful-sliding/check_sweep.py --max-n 10 --intervals
```

[sweep]: ../../scripts/graceful-sliding/check_sweep.py

### An improvement using free lengths

Let $C$ be any slide component with the following property for some $`r\ge5`$.
For each prefix of lengths above $r$ with a completion in $C$, **all** its
completions are in $C$. For instance we can use any $r$ smaller than the
[first
obstruction](first-obstruction.md#a-sublinear-bound-on-the-first-obstruction)
for $C$.

**Wider bound.** *If $`N\ge3r`$, the largest unit position
$b$ in $C$ satisfies $`2b\ge N+r-1`$.* Reflection gives the
bound at the other end. Here we do not bound the number of
slides between completions.

Over the prefixes meeting $C$, $b$ is also the largest label
outside the tree $A$ at $N$. Indeed every unit edge needs
an endpoint outside $A$. Conversely from the largest such
label one can take the unit edge to the next, by
[extension](projection.md#prescribing-many-edges). Fix a prefix attaining
$b$, with $b$ in tree $S$. Every label above $b$ is called
high and belongs to $A$.

Suppose $`s=2b-N\le r-2`$. Then $`s\ge0`$ by the midpoint
theorem and $`g=N-b\ge r+1`$. Consider the path in $A$ from
$`b+1`$ to $`b+2`$. No edge on this path can slide to a
pair between two different prefix trees in any completion.
Such a slide would separate the high labels, since it splits
$A$ and merges two trees without rejoining the parts.

In particular no such edge of length $d$ has a length-$d$
pair from $S$ to $A$. Otherwise attach $S$ from $b$ to the
one of $`b+1,b+2`$ on the opposite side from the end in
$A$. The pair $`\{b,b+d\}`$ therefore gives $`d>g`$.

Write $`d_i`$ for the length at $`b+i`$ on the path,
$`i=1,2`$. These lengths are distinct since the endpoints
are at distance one. Put $`v_i=b-d_i`$, so the other endpoint
of the edge is $`v_i+i`$ and $`-i\le v_i<s`$.

**Claim.** *If $`v=v_i\ge0`$ then $`v\in S`$.*

It cannot be in $A$ by the pair $`\{v,b\}`$. Let it be in a
third tree $T$. Look at $`v+3`$. It cannot belong to $S$ by
the pair $`\{v+3,b+3\}`$. If in $A$, attach $v$ there by
length 3 and $b$ on the opposite side of the cut at one of
$`b+1,b+2`$. Otherwise attach $T$ to $`v+i`$ via $`v+3`$,
omitting the first step if $`v+3\in T`$. Attach $b$ to
$`b+i`$. The possible lengths $`3,3-i,i`$ are distinct.
In both cases at most three prescriptions extend and let us
slide to $`\{v,b\}`$, proving the claim.

We cannot have both $`v_i`$ nonnegative. The larger would
reach a high label by the length corresponding to the smaller
since their difference is at most $g$. Nor can just one be
nonnegative. It would reach a high label by the other length,
which is at most $`b+2`$, since $`s-1+2\le g`$. Thus
$`d_1=b+1`$ and $`d_2=b+2`$, both spokes at 0.

Put $`t=g-1`$. We have $`b+1-t=s+2\le r`$.
If $t$ were outside $A$, we could attach it to $`b+1`$ and
slide the spoke at $`b+1`$ to $`\{t,N\}`$, separating the
high labels. This applies in any prefix for $C$ with these
two spokes.

We can make exactly this situation. Take the first edge from
$t$ toward $`b+1`$. Its length $h$ is at most $`N-t=b+1`$
and that last length is already used. Its cut puts $t$ opposite
0 and both high labels. If $`h\le g`$, slide it to
$`\{b,b+h\}`$, attaching $b$ at $t$ or $`b+1`$ opposite
$`b+h`$. Otherwise put $`u=b-h\in[0,s-1]`$. It cannot be in
$S$ since $`u+b+1`$ is high and the spoke at $`b+1`$ is on
the path. If $`u\in A`$ use the same choice of attachment
opposite $u$. If in another tree, attach $u$ at 0 by length
$u$ and $b$ at $t$ by length $`s+1`$. Slide to $`\{u,b\}`$.
Each slide leaves $t$ outside the tree at $N$ and preserves
the two spokes. This contradiction proves the wider bound.

## Reaching a leaf on the second edge

**Length-two leaf theorem.** *For $`N\ge4`$ every tree reaches
a leaf on the edge of length two in at most $`2N-7`$ slides.*

Delete $`e_2`$. In this section $`B`$ denotes the side missing
$`0,N`$ and $`A`$ the other side. The aim is $`|B|=1`$. At
$`N=4`$ the only larger possibilities are the pairs
$`\{1,2\},\{2,3\}`$, by length 3. Slide the unit edge from the
vertex of the pair off $`e_2`$ to its other neighbor. Henceforth
$`N\ge5`$.

Use the [direct shrink](#the-residue-class) with step **two**.
On either side take the minimal subtree spanning its labels with
a length-two contact to the other side. Call these labels anchors.
If an edge of this subtree has the length of a contact, we can
retain a proper part of the chosen side in at most two slides.
Attach $`e_2`$ at an anchor in one piece and slide the cut edge
to a contact from the other. Thus if we cannot do this, the
subtree uses only periods of the binary word for $`A,B`$.

### Away from the ends

Suppose $`B\subseteq[2,N-2]`$ has size $`s\ge2`$. We can
shrink to a singleton inside $`B`$ in at most $`2s-1`$ slides.

Indeed if the direct shrink fails, all labels of the subtree in
$`B`$ have identical membership flags at offsets $`-2,+2`$.
The minimum and maximum belong to it, so both flags point
outside $`B`$. A chain of two or more labels of $`B`$ spaced
by two would give a contrary flag at the start of a maximal
such chain. Thus every label is an anchor. As in the
[unit case](#the-residue-class), $`B`$ is a full residue class
of some spacing $`p`$, necessarily at least 3, and all
positive multiples through its diameter occur on its edges.

We can cut any edge $`xy`$ of this tree with neither endpoint
at $`N/2`$. In fact it suffices that both endpoints lie in
$`[2,N-2]`$ and are off center, even if other labels of the
class are nearer the ends. Use the
[three-slide exchange](#a-three-slide-exchange), replacing the
unit neighbors by neighbors at distance two. Name the endpoints
so $`M(x)\le M(y)`$, where $`M(i)=\max(i,N-i)`$. Take
$`w=x+\epsilon`$ at distance two. If $`|2x-N|\ge2`$ choose
the sign towards the center, so $`M(w)\le M(x)`$. For
$`|2x-N|=1`$ try both signs. Then $`M(w)\le M(x)+2\le M(y)`$
since $`|x-y|\ge3`$.

For either allowed choice, take the first edge from $`w`$
toward $`y+\epsilon`$ in $`A`$. Its length $`d`$ has a contact
from $`y`$, since all multiples of $`p`$ within the span are
already used in $`B`$. Its cut separates a pair at distance
$`|x-y|`$. If the exchange fails, $`x\pm2`$ stay together.
For $`d\le M(x)`$ we also have a contact from $`x`$, so
$`y\pm2`$ stay together on the other side. Now take the
first edge at $`w`$ towards $`x-\epsilon`$. Its cut separates
$`x-\epsilon,y-\epsilon`$ and splits $`x\pm2`$, so its contact
from $`y`$ gives the exchange.

The only remaining case has $`2x=N-1`$ after reflection,
with both first edges longer than $`M(x)`$. By distinctness
they must join $`x+2`$ to 0 and $`x-2`$ to $`N`$. But
$`0,N`$ are adjacent. Each of these cuts splits $`x\pm2`$,
a contradiction.

Use the longest edge of $`B`$. Neither endpoint is central since
the class is full. If we remove just one label and $`s\ge3`$,
the remaining progression has lost one end. Every remaining
edge length now has a contact to that lost label. For $`s=3`$
one direct shrink finishes. For $`s\ge4`$ cut an edge between
nonleaves to discard at least two labels, or in a star cut
the length-$`p`$ edge keeping its leaf. The center of the star
is an extreme of the remaining progression, so the vertex next
to the lost label in the progression differs from this leaf.
Hence the length-$`p`$ contact works. This gives the stated
bound by induction as in [counting the slides](#counting-the-slides).

### Keeping the second longest edge

Now suppose $`1\in B`$ and $`|B|\ge2`$, reflecting if necessary.
Then $`0,N-1,N`$ are in $`A`$. We claim a direct shrink of $`A`$
is possible **without using length** $`N-1`$ as the cut edge.
Assume to the contrary that in its subtree of anchors every
edge apart from this exception has length a period.

First suppose $`B`$ contains consecutive labels. Group the
labels of $`A`$ by breaking at gaps greater than two. There
are $`t+1`$ groups where $`t\ge1`$ is the number of runs in
$`B`$ of size at least two. Each group meets the subtree, and
each interior group has both extremes there.

If $`t\ge2`$, at most $`t-1`$ periods can occur on edges meeting
the interior groups. Indeed for such a period $`d`$ the equal
prefix and suffix of length $`N+1-d`$ both contain two consecutive
labels of $`B`$. Translation by $`d`$ must take the last label
of the first group to the last label of some interior group.
As in the [disjoint sides theorem](#a-leaf-outside-the-original-side),
identify the two exterior groups with one vertex. The exceptional
edge does not meet an interior group. Thus every interior group
is a singleton and every shift occurs. The first shift takes the
first group into the second and carries part of the penultimate
group onto the entire last group. This contradicts $`N-1,N\in A`$.

For $`t=1`$ let $`[a,b]`$ be the unique long run in $`B`$. Put
$`x=a-1`$ and $`y=b+1`$. Both are anchors. Any period must
satisfy

```math
 d\ge\max(N-a+1,b+1).
```

Indeed the pair $`a,a+1`$ cannot translate forward in range,
nor $`b-1,b`$ backward, since the equal words would give
another long run. Equality $`d=N-a`$ or $`d=b`$ is excluded
by membership of $`N,0`$ in $`A`$. Thus a subtree edge at
$`x`$ of period length must go to $`N`$, and one at $`y`$
to 0. Neither is possible at length $`N-1`$ since it is
not a period.

If $`x>0`$ the edge at $`x`$ cannot be the exceptional edge.
If $`y<N-1`$ neither can the edge at $`y`$. When both are
periods, the bound forces equal lengths on different edges.
If only $`x=0`$ or only $`y=N-1`$, the other edge would
have to be a period at least $`N-1`$ and less than $`N`$.
Finally $`x=0,y=N-1`$ would give $`B=[1,N-2]`$, too few
available differences for its tree with length two missing.

### When all gaps are at least two

It remains to justify the claim when no two labels in $`B`$
are consecutive. List them in groups of step two, with gaps
larger than two between groups. Denote the first and last
labels of group $`i`$ by $`a_i,b_i`$, so

```math
 1=a_1\le b_1<a_2\le\cdots\le b_q=z\le N-2 .
```

We have $`q\ge2`$. A single group cannot have a tree without
using length two.

There are at most $`q-1`$ period lengths on edges of $`A`$
meeting an open gap $`(b_i,a_{i+1})`$. To see this, every
period $`d<N`$ translates the initial part of the list in
range onto its final part. In particular $`1+d\in B`$ and
$`z-d\in B`$. Write $`j`$ for the group of $`1+d`$. We have
$`j>1`$, since otherwise $`b_1,b_1+2`$ would translate back
to two members of the first group despite $`b_1+2\notin B`$.

For $`j<q`$ we must have $`b_1+d=b_j`$ by matching the first
gap. For $`j=q`$ we have
$`d\ge\max(a_q-1,z-b_1)`$ since the entire overlap in the
list is between the first and last groups. If the lower end
of the edge lies in a gap then $`b_1+d`$ is in range and
belongs to the last group. It must be $`z`$ since
$`b_1+2\notin B`$. If the upper end lies in a gap then
$`d\le a_q-1`$. Thus again there is at most one choice.

Each open gap contains the anchors $`b_i+2,a_{i+1}-2`$,
possibly equal. The subtree also contains $`z+2`$. Identify
all its vertices outside the gaps. The exceptional edge
cannot meet a gap. Thus the $`q-1`$ period lengths must all
occur, with only one anchor per gap. Every gap has size
four, so all labels of $`B`$ are odd.

Write $`s=|B|`$. Then $`z-1=2(s-1)+2(q-1)`$. Of the
$`s+q-2`$ positive even lengths through this diameter, we
have used $`q-1`$ in $`A`$, since $`1+d\in B`$ for each of
these periods. Length two is also unavailable. This leaves
only $`s-2`$ lengths for the tree in $`B`$, a contradiction.

### Finishing the walk

As in the disjoint sides theorem, the direct shrink of $`A`$
either grows $`B`$ or gives a new side disjoint from it.
Repeat until the latter happens. The disjoint side avoids
$`1,N-1`$ since we kept $`0,N-1,N`$ together. After $`g`$
growth steps its size $`s`$ is at most $`|A|-g-3`$ with
$`A`$ denoting the initial side. Finishing by the interior
argument takes at most

```math
 2(g+1)+2s-1\le2|A|-5\le2N-7
```

slides in all. If we started away from the ends we already
had $`s\le N-3`$, giving the same bound.

For example, from $`(6,1,4,5,2,3,0,0,1,0)`$ slide
$`07\to29`$, $`13\to68`$ and $`08\to19`$. The side
$`\{3,5,9\}`$ grows to $`\{2,3,4,5,6,7,9\}`$, then changes
to $`\{8\}`$.

## A third unit leaf label

Here is a restriction on any component attaining the lower
bound of two labels in the
[disjoint sides theorem](#a-leaf-outside-the-original-side).

**Two-label obstruction.** *Suppose $`N\ge4`$ and a slide
component $`C`$ realizes only two labels as unit leaves.
Then $`C`$ meets a bad lock missing 1 and 2. In the assignment
in $`C`$, the end attached by length two can be taken to be
either a singleton or, up to reflection,*

```math
 \{1,z\},\qquad (N+1)/2<z\le N-2 .
```

*In particular any component with
[first split](first-obstruction.md#a-sublinear-bound-on-the-first-obstruction)
above 2 realizes at least three labels.*

Let $`b,c`$ be the two labels. Every cut at the unit edge in
$`C`$ separates them, since we can realize a unit leaf on
each side. We can take $`N\ge9`$ by the
[prefix computation](staircases.md#computing-exact-fibre-components).
In a connected slide graph every interior label occurs,
by the [staircase construction](#keeping-one-leaf-label).

### Reversing the order

In some tree of $`C`$ the length-two edge is **off** the path
from $`b`$ to $`c`$. Otherwise the two shortest edges always
occur on this path. Their order cannot change in one slide.
For a slide of either one, its cut stays fixed and the other
edge stays on the same side. For a slide of a third edge, the
part of the path on either side of the cut runs from its
fixed terminal to a possibly changing attachment. Any edges
present on both such routes occur in the same order from
that terminal. Yet the two leaf trees give opposite orders.

Choose such a tree minimizing the size of the side $`X`$
of the length-two cut missing $`b,c`$. The unit edge lies on
the other side. Write $`L,R`$ for the two parts of that side
on deleting the unit edge, containing $`b,c`$ respectively.

If a length-two pair joins $`L,R`$, there is a completion
placing it there. Indeed some unit pair touches $`X`$ from
outside. This completion lies outside $`C`$ since its unit
cut keeps $`b,c`$ together. Thus we have a
[bad lock](locks.md#locks-involving-the-unit-edge), with $`X`$ an end
since the original unit edge joins $`L,R`$. It remains to
bound $`|X|`$ and to exclude the absence of that pair.

### The minimum side

Use the anchors for the length-two cut. In $`X`$ the
subtree spanning the anchors uses only periods, by minimality.
In particular $`X`$ misses the extremes. Indeed, if it
contained them its complement would contain consecutive
labels from the unit edge. Apply the
[long run argument](#keeping-the-second-longest-edge)
with $`A=X`$. There is no need to except length $`N-1`$
here. In the single long run case the edges at $`x,y`$
would both have period lengths, forcing the same edge
and $`x=0,y=N`$, impossible by length $`N-1`$.

Suppose $`|X|\ge2`$. If it avoids $`1,N-1`$ we can already
shrink it [inside the interval](#away-from-the-ends).
Otherwise reflect so $`1\in X`$, $`N-1\notin X`$. Then
$`X`$ is a full residue class of spacing at least three.
Here are the details.

Group its labels at gaps greater than two. With at least
two groups apply the period count in the
[least diameter theorem](lock-ends.md#an-end-of-least-diameter)
at $`m=2`$. Its argument for two or more groups needs
only that the two labels at every break are anchors
and their spanning subtree uses only periods. With
one group the largest member $`z`$ is an anchor. No
period $`d`$ of an incident edge in the subtree is
possible. It would carry the gap at $`z+1,z+2`$ back
to a gap just above $`z-d`$ inside the group. Thus $`z`$
is the sole anchor. All of $`X`$ must then be a single
chain $`1,3,\ldots,z`$, since the last label of
each chain of step two is an anchor.
This chain has too few differences without length two.

With at least three members in the full class we can
arrange an edge of its tree missing 1. If necessary
the tree is a star at 1 and we slide its shortest edge
to the next pair of the class. Neither endpoint is
central since the class would then also contain $`N-1`$.
The [exchange at step two](#away-from-the-ends) now
shrinks $`X`$, a contradiction. This leaves just the
displayed pair, with the bound on $`z`$ by fullness.

### Forcing the lock

Suppose there is no length-two pair from $`L`$ to $`R`$.
Take $`R`$ to contain $`0,N`$, relabeling the terminals if
needed. It also contains 1 or $`N-1`$. Every consecutive
segment of either parity path after removing $`X`$ belongs
entirely to $`L`$ or to $`R`$.

If $`X=\{1,z\}`$, the labels $`0,N-1,N`$ are in $`R`$.
For even $`z`$ there is no segment left for $`L`$. For
odd $`z`$ the only one is $`3,5,\ldots,z-2`$. Its tree
cannot use length two, so it must be a singleton. But
$`z=5`$ violates the bound for $`N\ge9`$.

If $`X`$ is a singleton, reflect so $`0,N-1,N`$ belong
to $`R`$. The only segment left for $`L`$ starts at 1
and ends just before $`X`$ on the odd path. Again it
must be a singleton. Thus $`L=\{1\}, X=\{3\}`$.

Take any edge of length $`h<N`$ on the path from 2 to
4 in $`R`$. Such an edge exists, and $`h\ge3`$. Let $`w`$
be the one of $`2,4`$ separated from $`1+h`$ by this edge.
Place $`e_2`$ at $`13`$, then the unit edge at $`3w`$.
Slide the edge of length $`h`$ to $`\{1,1+h\}`$. The path
from 2 to 4 now uses $`13`$, so we can slide that edge
to $`24`$. This makes 3 a third unit leaf label, finishing
the proof.

### Where the two labels can occur

Suppose still that $C$ has just two unit leaf labels.
Whenever $`|B|=2`$, the pair has the following form after
reflection if needed.

```math
 b<y,\qquad h=y-b>b,\qquad g=N-y,\qquad b\ge g+2,
```

where $b$ is the unit leaf label on that side. In particular
$`3g\le N-5`$. In a tree with exactly this pair as $B$, the
label $`y-1`$ must have an incident edge longer than $`N-b`$.

Indeed, $`B=\{b,y\}`$ is a full pair by the
[pair theorem](#choosing-which-member-of-a-pair-to-keep).
Write $c$ for the other unit leaf label,
so $`c\in A`$. Put $`l=b-1`$, $`r=b+1`$, $`t=y-1`$,
$`u=y+1`$. Fullness gives $`b,g<h`$. In particular $`2b<N`$.

Consider a cut of $A$ by an edge of length $`d\le N-b`$.
There is a length-$d$ contact from $b$. If the cut separates
$t,u$, it cannot split any pair of length $h$ in $A$, by
the [three-slide exchange](#a-three-slide-exchange) keeping
$y$. Thus it keeps $`l,t`$ together and $`r,u`$ together.

Conversely, if the cut separates $l,t$ or $r,u$, it keeps
$t,u$ together, with **every** length-$d$ neighbor of $b$.
Otherwise the same exchange keeps $y$. Moreover $c$ must
lie on the opposite side. Indeed use the unit edge from
$b$ to its neighbor on that opposite side, then slide the
cut edge to the contact from $b$. The new unit cut must
separate $b,c$.

Suppose some edge of the path from $t$ to $u$ has length
at most $`N-b`$. Its cut puts the paths from $l$ to $t$
and from $r$ to $u$ in disjoint parts. The second path has
an edge of length at most $`N-b`$, namely the one at $r$.
Hence $c$ lies in the second part by the converse. No edge
of the first path can have length at most $`N-b`$, since
that would put $c$ in the first part. Thus $t$ has an edge
longer than $`N-b`$ in either case. As $`t\ge b`$, this
requires $`t>N-b`$, proving the restriction.

### When the unit cut always isolates a label

If every $B$ is a singleton in this same two-label situation,
then after reflection

```math
 N=2m,\qquad x=m,\qquad y=m+1
```

are the order parameter and the two labels. In **every**
tree the edges of lengths $`m+1,m+2`$ are respectively

```math
 \{m-1,N\},\qquad\{0,m+2\}.
```

There is one length $`5\le q\le m`$, fixed throughout $C$,
such that deleting lengths 1 and $q$ isolates $x,y$ and
leaves a tree on all other labels.

First, in going from one leaf label to the other, the slide
where the label changes must keep the unit edge fixed.
This edge must contain both labels, so they are consecutive.
By the [midpoint theorem](#moving-the-unit-edge-past-the-middle)
they straddle the middle, allowing equality. Take the two
labels as the interval $I$ in the
[sweep theorem](#a-sweep-through-the-middle). The bounds
on $N$ above ensure that this is allowed. Odd $N$ would
give at least three labels. For even $N$ the only possible
two stops give exactly the displayed edges.

By the sweep theorem the subtree on the remaining labels
misses $x,y$. The two lengths outside this subtree are 1
and a length $q$ that must stay fixed. Indeed the number of
edges touching $x$ or $y$ is constant, so the set of their
lengths cannot change in one slide. Also $`q\le m`$ since
length $`m+1`$ is already used. With the unit edge at
$`xy`$ we can put the edge of length $q$ at **any** pair
of that length touching $x$ or $y$.

For the lower bound, let $Q$ be the tree containing 0 in
the forest of lengths above $m$. We claim every length-$q$
neighbor of $x$ or $y$ is in $Q$. Indeed take a cut in the
subtree on the remaining labels at any length $`d\le m`$.
Hang $y$ by length $q$. As a unit leaf, $x$ can now attach
to $`m-1`$ or $y$. These anchors must be on the same side
of the cut. Otherwise attach $x$ on the side opposite a
length-$d$ neighbor of $x$ and slide to that pair. This
would put a third length at $x,y$. Since $`m-1`$ is
joined to $N$ by a long edge, this proves the claim for
the neighbors of $y$. Interchange $x,y$ and use $`m+2`$
to prove the other half.

For $`q=2,3`$ one of the required labels is $`m-2`$, whose
only possible lengths above $m$ are already used. For $`q=4`$
the labels $`m-4,m-3,m+4`$ all need distinct parent lengths
in $Q$ rooted at 0. Only $`m+3,m+4`$ remain available. This
proves the lower bound.

### Sweeping when every unit cut isolates a label

We can allow **any number** of unit leaf labels if every unit
cut in $C$ isolates a label. Here is a necessary condition on
the whole middle interval of an individual tree. The interval
can depend on the tree.

Take $`N\ge8`$ and write $`c=\lfloor N/2\rfloor`$ and
$`M(j)=\max(j,N-j)`$. If $B$ is always a singleton, the possible
labels in $B$ form an interval. A slide changing the singleton
keeps the unit edge, which must join the old and new labels.
By the [midpoint theorem](#moving-the-unit-edge-past-the-middle)
the interval contains $c$ and $`N-c`$.

Use **any** tree with $`B=\{c\}`$. Let $a$ be the last label
below $c$ adjacent to $N$ and $b$ the first label above $`N-c`$
adjacent to 0. Use the interval

```math
 J=[L,R]=[a+1,b-1].
```

It has at least two labels, since the two stopping spokes
cannot have equal lengths unless they are both $`0N`$.

**Interval theorem.** *The labels outside $J$ induce a tree
$S$. Besides $S$ and the unit edge there is one distinct
length $`t_i`$ for each $`L\le i<R`$, satisfying*

```math
 \max(i+1-L,R-i)<t_i\le\min(M(i),M(i+1)).
```

*We may take any $`x\in J`$ as unit leaf. Length $`t_i`$
joins $i$ if $`i<x`$, or $`i+1`$ if $`i\ge x`$, to an
outside label. Every in-range choice of these outside labels
and of the unit neighbor works independently, with $S$ fixed.
The original tree is one such choice.*

*Every possible outside neighbor for length $`t_i`$ is joined
to 0 in $S$ by edges longer than $`\min(M(i),M(i+1))`$.
In particular they all belong to one tree on lengths
above $`\lfloor N/2\rfloor`$. Length two belongs to $S$.*

#### One step

Delete the unit leaf $x$ and write $A$ for the remaining tree.
Let $y,w$ be the two unit neighbors of $x$. Take the first
edge of the path in $A$ from $y$ to $w$, of length $d$.
If $`d\le M(x)`$, take any label $z$ at distance $d$ from $x$.
Attach $x$ by the unit edge to whichever of $y,w$ lies
opposite $z$ across the cut, then slide the cut edge to $xz$.
The part containing $`x,z`$ has at least two labels. Hence the
other part is a singleton. Thus either $y$ is a leaf in $A$,
or $w$ is a leaf joined directly to $y$ by length two.

Root at 0. Sweep from $`x=c`$ to the right in $J$, with
$`y=x+1`$ and $`w=x-1`$. The left sweep from the original tree
works by reflection, also starting at $c$. All labels ahead
of us still have their original parent. In particular **every**
edge at $y$ in $A$ has length at most $`M(x)`$. An exception
would be the spoke $`0y`$ with $`y>N-c`$, excluded by $b$.

If $y$ is not a leaf, first move the edge of length two at $w$
to $`\{w-2,w\}`$. The target is in range since $`x\ge c`$.
Apply the same test again. Now $y$ must be a leaf.
Put the unit edge at $xy$ and move the parent edge of $y$ to
join $x$ to **any** label at its length from $x$. This works
since after cutting that parent edge the pair $x,y$ is
a separate tree. It makes $y$ the new unit leaf.

Thus the parent lengths of the labels in $J$ other than the
unit leaf keep their original order. Call this list
$`t_L,\ldots,t_{R-1}`$. The upper bound follows from the
exchange at each step. The possible adjustment at $w$ changes
no parent length, and cannot involve an outside label since
the boundary labels $a,b$ retain their spokes.

#### The outside contacts

No outside label can have parent in $J$. Such a child would
still be present when we reach its parent, and could not be
the exceptional $w$. This gives the tree $S$.

Consider a length $`t=t_i\ge3`$ with $`i\ge c`$. At the step
from $i$ to $`i+1`$ we must have $`i+t>R`$. Otherwise put
the new edge at $`i,i+t`$. This would give a child at $i$
still present on reaching $`i+t`$, again impossible. This also
excludes an original parent farther right in $J$ for $`i+1`$.
An original parent to its left in $J$ is impossible too. The
child would still be present on reaching that parent, using
the other sweep if necessary. The parent cannot be $c$.

The reflected argument gives the same exclusion on the left.
So in the original tree without the unit edge the only
possible internal edge of $J$ has length two. Now if
$`i+1-t\in J`$, we can redirect the original edge at $`i+1`$
to this label. Indeed apart from the unit leaf its only
possible descendant is a child at distance two. If the target is $c$,
we have $`i+1\ge c+3`$, so we can first attach $c$ to
$`c-1`$ and the slide enlarges the unit cut. Any other target
contradicts the exclusion just proved for the new tree, with
the same $J$. This proves the lower bound on the right, and
reflection gives the other half.

If $`t_i=2`$ and $`|J|\ge3`$, sweep to $`x=i+2`$ or $`x=i-1`$,
whichever lies in $J$. The label carrying length two is then
$`z=i`$ or $`z=i+1`$, respectively. All other non-unit parent
edges in $J$ go outside. Attach $x$ to the label between $x,z$
and move length two to $xz$. The unit cut now isolates a pair.
For $`|J|=2`$ the lower bound already holds for length two.
We will exclude it below.

Thus every parent choice at the prescribed distance goes
outside $J$. Once we have swept to $x$, we can change these
edges independently and choose either unit neighbor of $x$.

#### Which paths must be long

Cut an edge of length $d$ in $S$. Call the side containing 0
the root side. Use just those $`x\in J`$ with $`d\le M(x)`$.
With $x$ as unit leaf, both unit neighbors and **all** labels
at distance $d$ from $x$ must be on the same side of the cut.
Otherwise use a unit neighbor opposite one of these labels
and move length $d$ to join that label to $x$. Neither part
of the new unit cut is a singleton. Indeed the chosen neighbor
has its own outside attachment or is a boundary label retaining
its spoke. For $`x=L`$ the spoke at $a$ has length
$`N-a>M(L)`$, and similarly at $b$.

Write $`s_x`$ for this common side. It is independent of the
choices. There is at least one label at distance $d$, distinct
from both anchors, and all the attachments can be chosen
independently.

For adjacent $`x,y`$ in use, we have $`s_x=s_y`$. To see
this, keep the unit edge at $xy$ and exchange the two parent
lengths so $y$ becomes the unit leaf. All labels at distance
$d$ from $x$ keep their sides. If $`s_x\ne s_y`$, we can
therefore slide length $d$ to join $x$ to one of them. Now
in the tree without $y$, label $x$ has two edges, both of
length at most $`M(y)`$. The one-step test forces the other
unit neighbor of $y$ to be a leaf joined directly to $x$
by length two. This is impossible. Its own outside attachment
is still present if it is in $J$, and a boundary neighbor
would have retained its spoke.

Every run of labels in use meets $L$ or $R$, where the common
side is the root side by the stopping spoke. Hence

- every outside label at distance $d$ from some label of $J$
  is on the root side,
- if $`d\le\min(M(i),M(i+1))`$, so are **all** outside choices
  for $`t_i`$, using first $i$ and then $`i+1`$ as unit leaf.

This proves the path assertion. Finally if $`|J|=2`$, then up
to reflection $`N=2c`$ and $`J=[c,c+1]`$. Length two in the
list would require $`c-2`$ in the tree at 0 on lengths above
$c$. Its only possible lengths there are already spent on
the two stopping spokes. This finishes the proof.

The [checker][singcheck] enumerates the forests without length
one isolating $c$, for $`8\le N\le12`$. It searches for a
nonsingleton unit cut, keeping the successive unit leaves in
$J$ and requiring the old or new edge of each slide to touch
$J$. Count only slides of non-unit edges, allowing a choice
of unit neighbor before each. For every failure of the stated
conditions it finds a walk of cost at most three.

At $`N=12`$, 170 of the 358,036 forests pass all the tests,
the first such examples. For **each** of these the restricted
search exhausts its states without success. Lifting the two
restrictions gives 154 walks of cost two and 16 of cost three.
Thus slides entirely outside the interval deserve attention
even at small orders.

```sh
uv run scripts/graceful-sliding/check_singleton_sweep.py --max-n 12
```

[singcheck]: ../../scripts/graceful-sliding/check_singleton_sweep.py

## Keeping one leaf label

Here is another possible continuation of the unit leaf theorem. Fix
$`b\in[1,N-1]`$ and put $`M=\max(b,N-b)`$. For $`1\le k\le M`$
take the trees on $`[0,N]\setminus\{b\}`$ with each length except
$`k`$ used once. Call this *layer* $`k`$. A tree in the layer
represents all its extensions by hanging $`b`$ on an edge of length
$`k`$. They differ by at most one slide.

Use slides within each layer. Between layers use just the following
exchange, a case of [[5, Proposition 12.49(b)]][ref]. Suppose a tree
in layer 1 and one in layer $`k>1`$ share a forest $`F`$ missing
$`1,k`$. Allow the exchange if the labels

```math
 \{b-1,b+1,b-k,b+k\}\cap[0,N]
```

meet both components of $`F`$. Choose a unit neighbor of $`b`$ in one
component and a length-$`k`$ neighbor in the other. Start with $`b`$
attached to the unit neighbor. Slide the length-$`k`$ edge to the
chosen pair at $`b`$, then the unit edge to its position in the other
tree. In the intermediate tree $`b`$ has degree two. If the displayed
set meets only one component, these two lengths alone cannot perform
the exchange.

**Fixed leaf question.** *For each $`b`$, are all the trees of layer 1
connected using these moves?* Other layers need only supply paths
between the trees of layer 1.

An affirmative answer implies the conjecture. By the unit leaf theorem it
would suffice to connect one representative for each $`b`$. Take a
[staircase](staircases.md#staircases-and-token-classes) leaving $`b`$ as the
last free label. All staircases are connected. In descending order of length
record whether the new label enters on the left or the right of the free
interval. Two successive opposite choices can be interchanged by a slide of
the longer edge. The shorter edge still joins the same two labels. The last
choice can be flipped by sliding the unit edge. Thus every staircase reaches
the star.

### A rank bound with a label removed

Identify $`0,N`$, omit their edge and delete $`b`$. For a set
$`I\subseteq[1,N-1]`$ let $`r_b(I)`$ be the size of a largest forest
using only lengths in $`I`$, with repetitions permitted.

**Punctured rank bound.** *For $`k=|I|`$ we have*

```math
 r_b(I)\ge\min(2k-1,N-2).
```

*Deleting the label costs at most one in the lower bound of
[[10, Corollary 5.4]][ref].* This is sharp. For example, take the
$`k`$ largest lengths, $`b=1`$ and $`2k<N`$. The extremes touch
$`2k-1`$ remaining labels by these lengths, and all other labels
are isolated.

If $`I`$ is disjoint from $`N-I=\{N-d:d\in I\}`$, the edges at the
identified vertex already reach at least $`2k-1`$ labels. Otherwise
some $`d,N-d`$ both occur, possibly equal. Before deleting $`b`$,
these lengths include every step by $`d`$ around $`\mathbb Z/N`$.
Each orbit remains connected after one label is removed.

Write the component names as a word on $`\mathbb Z/N`$, filling the
hole at $`b`$ with the name on the rest of its orbit. Let $`h`$ be
the number of names. The rank is $`N-1-h`$, so assume $`h>1`$.
The least positive cyclic period $`g`$ of the word divides $`N`$
and $`d`$. Write $`N=qg`$ with $`q,g\ge2`$.

For any $`s\in I`$ with $`N-s\ge g-1`$ we claim that $`g\mid s`$.
If not, consider the comparisons of positions $`i,i+s`$ for
$`0\le i\le N-s`$. The starting positions cover all residues
modulo $`g`$. Only $`i=b,b-s`$ can fail to give equal names, and
these belong to different residues. They cannot both be the sole
representatives of their residues in the range. That would require
$`b<g`$ and $`b-s>N-s-g`$, whereas $`N-g\ge g`$. Thus all but at
most one step of the permutation $`x\mapsto x+s`$ modulo $`g`$
preserve the name. The last step does too, by following its orbit.
This would make $`s`$ a cyclic period, proving the claim.

Let $`t`$ count the lengths not divisible by $`g`$. Their complements
$`N-s`$ are distinct members of $`[1,g-2]`$. The two end intervals
of this size are disjoint, so at one end all $`t`$ comparisons to
the extreme avoid $`b`$. They put $`t`$ distinct nonzero residues
into the class of the extreme. Thus $`h\le g-t`$ and
$`k\le q-1+t`$. Now

```math
 2k+h\le 2q-2+g+t\le 2q+2g-4\le qg=N,
```

where the last inequality is $`(q-2)(g-2)\ge0`$. This gives the
bound.

### What the bound gives for slides

**Corollary.** *Suppose $`N\ge5`$. On the labels other than $`b`$,
fix the longest edge and prescribe any at most $`N-3`$ lengths from
$`[1,N-1]`$. The forests using each prescribed length once and no
other edges besides the longest edge are nonempty and connected by
same-length exchanges.*

For each nonempty subset of $`k`$ prescribed lengths the graphic
rank is at least $`k+1`$ after identifying the extremes, by the bound
when $`k\ge2`$. For a single length $`d>N/2`$ the positions are
a matching before identification. At least $`N-d`$ remain after
deleting $`b`$ and they still form a forest. For $`d\le N/2`$
there are at least $`N-1-d`$ positions left, forming paths before
identification. Identifying the extremes costs at most one in rank.
This gives rank at least two for $`N\ge7`$. At $`N=5,d=2`$ the
extremes are in different paths, and at $`N=6,d=3`$ deleting two
positions breaks the path between the extremes.

The only exception is the single length $`N-1`$ when $`b=1`$ or
$`b=N-1`$. If prescribed it has just one position, which we contract.
For a set of $`k`$ other prescribed lengths the rank including this
forced edge was at least $`\min(2k+1,N-2)`$. After contraction
the rank is still at least $`k+1`$.

Now use Rado's independent transversal theorem for existence. For
connectivity use the [homological argument](homology.md#the-homology-reduction)
of [[6, Lemma 3.3]][ref] on the forest complex itself. The rank bound
gives the required vanishing for every nonempty subset of the colors,
including the full set of prescribed colors.

In particular the forests missing $`1,k`$ are connected when
considered on their own. Lifting a path through them is a further
problem. Each admits an internal unit edge, since the path of unit
pairs still connects the labels after identifying the extremes and
removing $`b`$. Two successive forests may need different choices
of that edge.

### Projecting layer 1

On the labels other than $`b`$, take the forests with one edge of each
length $`3,\ldots,N`$. Call a forest *usable* if it extends to a tree
in layer 1 by adding length 2.

**Projection with a label removed.** *For $`N\ge11`$ the usable
forests are connected by same-length exchanges through usable forests.
The only exclusions are the forests with 1 isolated if $`b=3`$, and
their reflections if $`b=N-3`$.*

Indeed, in an unusable forest each path of length-two pairs must lie
in one component. The forest has two components and its length-three
edge joins parities. On deletion of $`b`$, one parity path stays
intact and the other splits into at most two segments. Thus one
component is a single segment of the split path. With $`s\ge2`$
labels it would need $`s-1`$ distinct lengths among
$`4,6,\ldots,2s-2`$, which is impossible. The singleton cannot be
0 or $`N`$, so it is 1 or $`N-1`$ as claimed. Conversely these
isolated labels have no available length-two pair.

The preceding corollary gives connectivity when there are no
exclusions. By reflection it remains to treat $`b=3`$. A usable
forest has an edge at 1, necessarily $`\{1,j+1\}`$ for some
$`3\le j\le N-1`$. We will show that the families prescribing one
such edge are connected and any two of them intersect.

After deleting 3 and identifying the extremes, any $`k`$ lengths
in $`[3,N-1]`$, for $`2\le k\le N-4`$, have rank at least $`k+2`$.
For $`k\ge3`$ this follows from the punctured bound. In the case of
two lengths, each length at most $`N-4`$ alone has rank at least
four by the path and matching counts above. Of the last three
lengths, any two reach at least four nonroot labels from the root
in their union. Each single length has rank at least three with the
exception of $`N-1`$, of rank two.

Fix one edge at 1 and contract it. Each set of remaining colors has
rank at least its size plus one, except possibly the single color
$`N-1`$. If this has dropped to rank one, its available edges are
parallel and interchangeable. Fix one and contract again. For any
$`k\ge1`$ remaining colors the rank before the two contractions,
including the color $`N-1`$, was at least $`k+3`$. Thus the rank
condition for connectivity still holds.

Finally two prescribed edges at 1 of different lengths are independent
even after identifying the extremes. Contract both. Every remaining
color set still has rank at least its size. For a single color this
follows from its rank of at least three, except for $`N-1`$. If
this color remains, neither of the contracted edges reaches the
root, so the pair $`\{1,N\}`$ still works. Rado's theorem now gives
an intersection, proving the assertion.

**Consequence.** *Any first failure of sliding has a witness with a
unit leaf at $`b`$ and a lock on the remaining labels for lengths
$`2,d`$ with $`d>2`$.* The two assignments remain disconnected
even after restoring $`b`$ at either of its unit neighbors and
allowing all slides.

Indeed, some layer 1 must meet two global components, since every
tree reaches such a layer and every layer 1 contains a staircase.
The smaller orders have already been checked. Each usable forest
has a unique value, the global component of its completions.
Along a path of usable forests some exchange of length $`d`$
changes this value. Removing that edge leaves a forest with three
components on the labels other than $`b`$. The
[two-length argument](locks.md#locks-involving-the-unit-edge) applies.
This gives a second form of obstruction with one specified leaf.
Here both missing lengths of the lock avoid the unit edge.

## Computational checks

The [unit leaf checker][leaf] constructs both paths and checks every
intermediate tree. Of the 1,112,032 trees on 12 vertices, 680,124
already have a unit leaf and 67,480 have a larger full residue class
as the side cut off by the unit edge. At that order the longest
constructed paths to a leaf inside and outside the original side take
five and seven slides, respectively. The checker also verifies the
ten-vertex example by exploring its ball of radius two.

```sh
uv run scripts/graceful-sliding/check_unit_leaf.py --max-vertices 12
uv run scripts/graceful-sliding/check_unit_leaf.py --tree 8 3 1 3 1 2 0 1 0
uv run scripts/graceful-sliding/check_unit_leaf.py --opposite --tree 2 3 0 0 1 0
```

The [length-two checker][second] verifies the constructive
bound through 12 vertices. At that order 685,554 trees have
a leaf on length two already. The outer case occurs 128,654
times, including 42 growth steps in total. In the interior
case the checker performs 259,205 direct shrinks and 42,253
three-slide exchanges. The longest route takes five slides.

```sh
uv run scripts/graceful-sliding/check_second_leaf.py --max-vertices 12
uv run scripts/graceful-sliding/check_second_leaf.py --tree 6 1 4 5 2 3 0 0 1 0
```

The [fixed leaf question](#keeping-one-leaf-label) has a positive
answer through **16 vertices**. In fact, between leaving layer 1 and
returning to it, at most two internal slides of nonunit lengths in
the other layer suffice. Internal unit slides are free in this count.

The [layer checker][layers] starts with the components within layer 1,
counted separately for each choice of $`b`$. The tree count includes
both choices of the unit neighbor of $`b`$. The last column counts
the joins still needed after allowing all trips with at most one
internal nonunit slide. All of them can be made with two.

| Vertices | Unit-leaf trees | Initial components | Joins left |
| ---: | ---: | ---: | ---: |
| 7 | 124 | 11 | 2 |
| 8 | 520 | 18 | 2 |
| 9 | 2,700 | 27 | 4 |
| 10 | 15,140 | 34 | 2 |
| 11 | 97,468 | 41 | 2 |
| 12 | 680,124 | 40 | 2 |
| 13 | 5,246,356 | 93 | 2 |
| 14 | 43,457,012 | 164 | 4 |
| 15 | 391,291,840 | 299 | 10 |
| 16 | 3,748,039,840 | 422 | 16 |

Already at $`N=6,b=4`$ the two vectors $`(1,0,2,0,0)`$ and
$`(1,3,2,0,0)`$ for lengths $`2,\ldots,6`$ form a component that
survives the first round. Here layer 1 has 14 trees in three
components of sizes 2, 4 and 8 before any trips.

Within each layer omit the shortest internal length and store the
mask of positions completing each forest. Each mask represents a
clique, and two forests differing in one position are joined if their
masks intersect. At an exchange between layers any internal completion
by the missing length can serve, since all such choices are joined by
slides. The checker uses reflection and an exact mixed-radix index
for layer 1. For each other layer it searches from the smaller
components of layer 1. Every trip between distinct initial components
has at least one endpoint outside the largest.

The [rank checker][punctured] verifies the punctured rank bound for all
sets of lengths through 36 vertices. It merges states with the same
component partition, number of chosen lengths and remaining interval,
and stops a branch at full rank.

```sh
cd scripts/graceful-sliding
clang++ -O3 -std=c++20 check_fixed_leaf.cpp -o /tmp/leaf
/tmp/leaf 16
uv run check_punctured.py --max-vertices 36
```

### Checking leaf swaps

The [swap checker][leafswaps] enumerates all trees, joins those related by a
slide or a [leaf swap](#swapping-two-leaves) with the same count and reports the
classes from which no move increases the count. For the classes closed under
swaps too it also finds the fewest slides increasing the count if we may lose
one spoke on the way. These numbers are between 3 and 5.

At larger orders it starts from random trees with $`N\le60`$ and at most 10
lengths $`j\ge2`$ off 0, and explores the class until the count increases. The
runs below have a time limit, so the number of samples depends on the machine.
More than 3.3 million starts led to an increase. The other 3,397 classes were
closed, **none** of them with a unit leaf.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_leaf_swaps.cpp \
    -o /tmp/leaf_swaps
/tmp/leaf_swaps all 12
/tmp/leaf_swaps all 12 --no-swaps
/tmp/leaf_swaps random 11 8 14 2 6 45
/tmp/leaf_swaps random 12 12 20 2 9 45
/tmp/leaf_swaps random 13 16 28 2 10 45
/tmp/leaf_swaps random 14 24 60 2 5 45
```

### Checking locks with two singleton ends

The [lock counter][twosingle] lists all locks with two singleton ends missing
any two lengths $`d<e`$. With `count` it finds how many other lengths have to
move to open each of them.

| $`N`$ | Locks | One other length | Two | More than two |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 12 | 12 | 0 | 0 |
| 6 | 82 | 56 | 26 | 0 |
| 7 | 546 | 374 | 172 | 0 |
| 8 | 3,832 | 2,556 | 1,230 | 46 |
| 9 | 29,304 | 19,278 | 9,482 | 544 |
| 10 | 235,504 | 154,698 | 78,138 | 2,668 |

With `chains` it builds all [transfers](locks.md#transferring-a-lock) between
locks missing any two lengths. The next table shows how many of the same locks
have a chain to one that opens with one more length. With `two` only locks with
two singleton ends may occur in a chain. The last column counts the locks that
neither open with one more length nor have a transfer to such a lock with a
smaller $`d+e`$.

| $`N`$ | Locks | Any chain | Chain with `two` | No smaller $`d+e`$ |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 12 | 12 | 12 | 0 |
| 6 | 82 | 82 | 78 | 10 |
| 7 | 546 | 546 | 546 | 66 |
| 8 | 3,832 | 3,832 | 3,832 | 614 |
| 9 | 29,304 | 29,304 | 29,304 | 5,106 |
| 10 | 235,504 | 235,504 | 235,472 | 44,270 |
| 11 | 2,075,276 | 2,075,276 | 2,075,156 | 406,690 |

All locks with larger ends have a chain as well, such as the 1,324,190 ones with
$`N=11`$.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_two_singletons.cpp \
    -o /tmp/two_singletons
/tmp/two_singletons count 8 10
/tmp/two_singletons count 10
/tmp/two_singletons chains 11
/tmp/two_singletons chains 11 two
```

### Checking the third leaf

The [third leaf checker][thirdleaf] considers all [locks with two singleton
ends](#opening-a-lock-with-two-singleton-ends). With `classes` it finds all
third trees $`T`$ and their classes under slides inside $`T`$. The first table
shows how many locks [open directly](#opening-directly), at once or after such
slides. The next columns count the classes in which some tree opens directly or
has an extreme leaf that the completions can avoid.

| $`N`$ | Locks | At once | After slides | Classes | Direct | Extreme leaf | Either |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 82 | 56 | 66 | 29 | 23 | 15 | 23 |
| 7 | 546 | 374 | 522 | 101 | 89 | 46 | 89 |
| 8 | 3,832 | 2,556 | 3,760 | 262 | 236 | 145 | 246 |
| 9 | 29,304 | 19,278 | 28,842 | 719 | 625 | 338 | 647 |
| 10 | 235,504 | 154,698 | 234,256 | 1,689 | 1,486 | 815 | 1,541 |
| 11 | 2,075,276 | 1,359,188 | 2,071,826 | 3,823 | 3,317 | 1,555 | 3,435 |
| 12 | 19,137,484 | 12,502,518 | 19,127,098 | 8,475 | 7,343 | 3,218 | 7,611 |

The next table counts the classes containing a tree with a [usable
leaf](#a-third-leaf) on a length below $`d`$. The columns "Other" count classes
without one that open directly or have a suitable extreme leaf. For $`d\ge3`$
both of these open directly.

| $`N`$ | $`d\ge3`$ | Short leaf | Other | $`d=2`$ | Short leaf | Other | None | $`d=1`$ | Other | None |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 5 | 5 | 0 | 12 | 12 | 0 | 0 | 12 | 10 | 2 |
| 7 | 28 | 28 | 0 | 34 | 32 | 2 | 0 | 39 | 33 | 6 |
| 8 | 71 | 71 | 0 | 82 | 78 | 4 | 0 | 109 | 101 | 8 |
| 9 | 190 | 190 | 0 | 205 | 189 | 16 | 0 | 324 | 286 | 38 |
| 10 | 462 | 462 | 0 | 441 | 415 | 24 | 2 | 786 | 712 | 74 |
| 11 | 1,087 | 1,087 | 0 | 940 | 888 | 50 | 2 | 1,796 | 1,626 | 170 |
| 12 | 2,482 | 2,480 | 2 | 2,126 | 2,024 | 98 | 4 | 3,867 | 3,499 | 368 |

In the classes with $`d=2`$ counted under "None", other sequences of slides and
swaps with a unit leaf of $`T`$ open the lock. They move only the edges at
$`x`$, $`y`$ and this leaf.

With `random` the program counts the slides inside $`T`$ before there is a
usable short leaf. It gives up after 20,000 trees and then tests whether one of
them opens directly.

| $`N`$ | $`d`$ | Locks | No slide | One | Two | More | Opens directly | Neither |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12–16 | 2 | 1,478,363 | 1,182,365 | 196,972 | 64,482 | 34,018 | 491 | 35 |
| 17–60 | 2 | 306,439 | 272,654 | 25,344 | 6,308 | 1,826 | 307 | 0 |
| 12–16 | 3 | 21,172,899 | 19,933,757 | 1,109,212 | 120,101 | 9,815 | 14 | 0 |
| 17–60 | 3 | 4,542,159 | 4,441,870 | 93,503 | 6,304 | 480 | 2 | 0 |
| 12–20 | 4–18 | 16,643,912 | 16,484,361 | 152,999 | 6,203 | 348 | 1 | 0 |
| 21–60 | 4–58 | 1,132,949 | 1,131,527 | 1,274 | 124 | 11 | 13 | 0 |

The number of samples depends on the machine. Exceptions for $`d=2`$ were only
found for $`N\le16`$.

With `branch` the leaf is replaced by a [branch of a given
size](#a-branch-or-a-smaller-distance). All other labels are merged into one
vertex.

| $`N`$ | One label | Failed | Two labels | Failed | Three labels | Failed | Four labels | Failed |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 12 | 15,446 | 2,628 | 12,461 | 3,287 | 15,090 | 0 | | |
| 13 | 28,844 | 4,556 | | | 43,568 | 4 | 66,658 | 0 |
| 14 | 49,063 | 7,536 | | | 101,606 | 4 | 196,918 | 0 |

With one label it never fails if this label is usable, as the lemma says. All
failures with three labels have $`k=d-1`$.

With `patterns` the program goes through all sets of joins for three free
lengths and prints the minimal ones that open a lock.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_third_leaf.cpp \
    -o /tmp/third_leaf
/tmp/third_leaf patterns
/tmp/third_leaf classes 6 10
/tmp/third_leaf classes 11 10
/tmp/third_leaf classes 12
/tmp/third_leaf random 1 12 16 2 2 60
/tmp/third_leaf random 2 17 60 2 2 60
/tmp/third_leaf random 3 12 16 3 3 60
/tmp/third_leaf random 4 17 60 3 3 60
/tmp/third_leaf random 5 12 20 4 18 60
/tmp/third_leaf random 6 21 60 4 58 60
/tmp/third_leaf branch 14 3 4
/tmp/third_leaf branch 14 4
```

A [solver script][prove-third] proves for all $`N`$ that at most four labels are
not usable if $`2d\le N+1`$.

```sh
uv run scripts/graceful-sliding/prove_third_leaf.py
```

### Checking locks missing length 1

The [unit lock checker][unitlocks] uses the same trees $`T`$ and classes as the
third leaf checker. With `orders` it counts the classes that do not reduce to
locks with two singleton ends which come earlier in a given order. The columns
"Direct" count those that do not open directly. The next ones allow a larger
$`e`$ with $`d=1`$, the same with ties broken by a smaller distance
$`\lvert x-y\rvert`$, and a smaller distance with any $`d`$. The last column
allows a smaller $`d`$.

| $`N`$ | $`d=1`$ | Direct | Larger $`e`$ | Ties | Distance | $`d\ge2`$ | Direct | Smaller $`d`$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 12 | 2 | 0 | 0 | 0 | 17 | 4 | 0 |
| 7 | 39 | 6 | 0 | 0 | 0 | 62 | 6 | 0 |
| 8 | 109 | 12 | 0 | 0 | 0 | 153 | 14 | 0 |
| 9 | 324 | 50 | 0 | 0 | 0 | 395 | 44 | 0 |
| 10 | 786 | 107 | 24 | 12 | 0 | 903 | 96 | 0 |
| 11 | 1,796 | 224 | 18 | 10 | 0 | 2,027 | 282 | 0 |
| 12 | 3,867 | 486 | 68 | 26 | 2 | 4,608 | 646 | 0 |

With `randorder` it does this for random locks and counts the slides inside
$`T`$ that are needed first. The rows for a larger $`e`$ break ties by distance,
which is the order of the [claim](#which-order-works).

| Order | $`N`$ | $`d`$ | Locks | No slide | One | Two | More | Not reduced |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Larger $`e`$ | 12–21 | 1 | 3,508,535 | 3,169,542 | 314,320 | 22,868 | 1,693 | 112 |
| Larger $`e`$ | 22–60 | 1 | 2,357,818 | 2,154,939 | 196,121 | 6,619 | 139 | 0 |
| Larger $`e`$, $`\lvert x-y\rvert=2`$ | 22–60 | 1 | 2,022,961 | 1,713,882 | 295,355 | 13,319 | 405 | 0 |
| Larger $`e`$, close to a star | 24–50 | 1 | 1,292,775 | 929,940 | 270,593 | 82,671 | 9,571 | 0 |
| Distance | 12–16 | 1 | 11,177,125 | 10,914,225 | 250,586 | 11,403 | 860 | 51 |
| Distance | 17–60 | 1 | 1,191,806 | 1,167,878 | 23,378 | 536 | 14 | 0 |
| Smaller $`d`$ | 12–40 | 2 | 13,572,784 | 13,021,270 | 534,745 | 16,606 | 163 | 0 |
| Smaller $`d`$ | 12–60 | 3–58 | 10,246,568 | 10,228,679 | 17,846 | 43 | 0 | 0 |

The number of samples depends on the machine. For every lock that is not reduced
we searched the whole class of $`T`$. These classes are small. Close to a star
there is one more exception with $`N=23`$. It has $`x=19,y=21`$, $`e=4`$, and
its class has 4,608 trees.

With `rounds` the program groups the locks by $`x,y,d,e`$. In each round it
opens the groups in which every class reduces to groups opened before. In the
first round these are the groups that always open directly.

| $`N`$ | Groups | First round | Second | Third | Left |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 22 | 17 | 4 | 1 | 0 |
| 7 | 61 | 51 | 10 | 0 | 0 |
| 8 | 127 | 105 | 22 | 0 | 0 |
| 9 | 249 | 191 | 58 | 0 | 0 |
| 10 | 425 | 308 | 117 | 0 | 0 |
| 11 | 702 | 462 | 240 | 0 | 0 |
| 12 | 1,069 | 643 | 416 | 10 | 0 |

With `lemmas` and `randlemmas` it checks the two
[lemmas](#locks-missing-length-1) and those in [another
file](lock-ends.md#cuts-of-the-third-tree-that-cannot-occur) on each tree $`T`$
and each length $`k`$ that satisfy the hypotheses. It searches for a way to open
the lock by slides of $`1,e,k`$, using only the locks that the lemma names. This
succeeds for all 362,536 locks with $`d=1`$ and $`N=11`$, all smaller ones, and
4.4 million random ones with $`N\le60`$. The remaining modes belong to the
[other file](lock-ends.md#checking-locks-with-two-singleton-ends).

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_unit_locks.cpp \
    -o /tmp/unit_locks
/tmp/unit_locks orders 11
/tmp/unit_locks orders 12 1 1
/tmp/unit_locks orders 12 2 11
/tmp/unit_locks randorder 5 34 12 21 1 1 50
/tmp/unit_locks randorder 5 31 22 24 1 1 50
/tmp/unit_locks randorder 5 32 25 40 1 1 50
/tmp/unit_locks randorder 5 33 41 60 1 1 50
/tmp/unit_locks randorder 5 41 22 24 1 1 50 2
/tmp/unit_locks randorder 5 42 25 28 1 1 50 2
/tmp/unit_locks randorder 5 43 29 60 1 1 50 2
/tmp/unit_locks randorder 5 51 22 30 1 1 50 0 1
/tmp/unit_locks randorder 5 61 31 50 1 1 50 0 1
/tmp/unit_locks randorder 5 62 31 50 1 1 50 0 2
/tmp/unit_locks randorder 5 72 24 26 1 1 55 2 1
/tmp/unit_locks randorder 5 73 27 30 1 1 55 2 1
/tmp/unit_locks randorder 5 74 31 40 1 1 55 2 1
/tmp/unit_locks randorder 5 75 24 26 1 1 55 2 2
/tmp/unit_locks randorder 5 76 27 34 1 1 55 2 2
/tmp/unit_locks randorder 5 77 24 30 1 1 55 0 1
/tmp/unit_locks randorder 5 78 24 30 1 1 55 0 1
/tmp/unit_locks randorder 1 6 12 16 1 1 50
/tmp/unit_locks randorder 1 5 17 60 1 1 50
/tmp/unit_locks randorder 2 1 12 16 2 2 50
/tmp/unit_locks randorder 2 2 17 40 2 2 50
/tmp/unit_locks randorder 2 3 12 30 3 28 50
/tmp/unit_locks randorder 2 4 31 60 2 58 50
/tmp/unit_locks rounds 11
/tmp/unit_locks lemmas 11
/tmp/unit_locks randlemmas 1 12 20 50
/tmp/unit_locks randlemmas 2 21 60 50
```

### Checking swaps with the unit edge

The [unit swap checker][unitswaps] tests the [unit swap
claim](#only-swaps-with-the-unit-edge). It contracts the parts of the tree that
stay fixed and explores all slides and unit swaps of the free lengths. With
`all` it takes every tree and every $`d<e`$. Here are the locks for
$`N=10`$ and $`N=11`$. The last three columns count those that do not open if we
free only $`1,d,e`$, or also one or two other lengths.

| $`N`$ | $`d`$ | Singleton ends | Locks | Only $`1,d,e`$ | One more | Two more |
| ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| 10 | 1 | 0 | 260 | 260 | 0 | 0 |
| 10 | 1 | 1 | 13,730 | 13,730 | 30 | 0 |
| 10 | $`\ge2`$ | 0 | 11,526 | 6,958 | 0 | 0 |
| 10 | $`\ge2`$ | 1 | 113,282 | 36,832 | 40 | 0 |
| 10 | $`\ge2`$ | 2 | 189,386 | 33,840 | 24 | 0 |
| 11 | 1 | 0 | 3,690 | 3,690 | 14 | 0 |
| 11 | 1 | 1 | 121,926 | 121,926 | 298 | 0 |
| 11 | $`\ge2`$ | 0 | 125,178 | 79,068 | 76 | 0 |
| 11 | $`\ge2`$ | 1 | 1,073,396 | 406,818 | 848 | 0 |
| 11 | $`\ge2`$ | 2 | 1,712,740 | 345,172 | 180 | 0 |

For $`N\le9`$ one more length always suffices. With `random` it takes random
trees, and with a bias from 1 to 4 trees close to a star, or with labels of
large degree. The next table adds up all five kinds of trees.

| $`N`$ | $`d`$ | Singleton ends | Locks | One more | Two more | Three more |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| 11–20 | 1 | 0 | 107,139 | 9,712 | 0 | 0 |
| 11–20 | 1 | 1 | 3,984,238 | 20,829 | 0 | 0 |
| 11–20 | $`\ge2`$ | 0 | 503,163 | 5,970 | 0 | 0 |
| 11–20 | $`\ge2`$ | 1 | 3,937,624 | 17,827 | 0 | 0 |
| 11–20 | $`\ge2`$ | 2 | 5,777,410 | 1,172 | 0 | 0 |
| 21–40 | 1 | 0 | 67,673 | 7,557 | 4 | 0 |
| 21–40 | 1 | 1 | 2,488,032 | 36,179 | 0 | 0 |
| 21–40 | $`\ge2`$ | 0 | 472,085 | 26,309 | 2 | 0 |
| 21–40 | $`\ge2`$ | 1 | 2,370,477 | 43,662 | 5 | 0 |
| 21–40 | $`\ge2`$ | 2 | 2,980,712 | 1,454 | 0 | 0 |

The number of samples depends on the machine.

- `climb` changes a tree step by step to lower the number of pairs of other
  lengths that open the lock. In 192 runs with $`10\le N\le24`$ at least four
  pairs were always left.
- `slides` allows no swaps. Three more lengths opened all 445,743 locks on
  random trees with $`17\le N\le40`$. Close to the star at 0 they failed for 525
  of 60,112.
- `leaves` confirms the [theorem on unit
  leaves](#which-unit-leaves-open-the-lock), including the exceptional cases,
  for all 1,983,587 choices of $`N,x,y,d,e,b`$ with $`N\le24`$.
- `classes` lists the third trees with $`d\ge2`$ and counts the classes with no
  unit leaf as in the theorem.
- `exchange` replays the slides of the [exchange
  lemma](#exchanging-through-a-cut) for 7.2 million exchanges on random trees.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_unit_swaps.cpp \
    -o /tmp/unit_swaps
/tmp/unit_swaps all 10
# all N MOD REST takes one tree in MOD, here for REST from 0 to 3
/tmp/unit_swaps all 11 4 0
# for each bias from 0 to 4, with the seeds 10 to 14 and 20 to 24
/tmp/unit_swaps random 10 11 20 45 0
/tmp/unit_swaps random 20 21 40 55 0
/tmp/unit_swaps climb 41 10 13 50
/tmp/unit_swaps climb 42 14 18 50
/tmp/unit_swaps climb 43 19 24 50
/tmp/unit_swaps slides 31 17 40 45 0
/tmp/unit_swaps slides 32 17 40 45 1
/tmp/unit_swaps leaves 6 24
/tmp/unit_swaps classes 11
/tmp/unit_swaps exchange 1 6 14 40
/tmp/unit_swaps exchange 2 15 50 40
```

### Checking trees with a hole

The [hole checker][unitholes] tests the [gain claim](#good-leaves). For
every tree other than the star it looks for a direct gain, then for a gain at a
good leaf, then for a gain by two slides. It replays what it finds and tests
every tree on the way, also that each hole move comes from a slide and a unit
swap of the full tree. It checks the counting lemma and the remark on the fourth
corner as well. Then it searches for the least number of moves that gain a star
edge. Here are all hole trees.

| $`N`$ | Trees | Direct gain | Good leaf | Two slides | None of these | Most moves |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 259 | 220 | 38 | 0 | 1 | 3 |
| 8 | 1,349 | 1,198 | 150 | 0 | 1 | 2 |
| 9 | 7,569 | 6,639 | 927 | 2 | 1 | 3 |
| 10 | 48,733 | 44,104 | 4,622 | 5 | 2 | 3 |
| 11 | 340,061 | 306,654 | 33,384 | 16 | 7 | 3 |
| 12 | 2,623,177 | 2,407,116 | 216,022 | 38 | 1 | 3 |

For $`N=12`$ two moves suffice except for 105 trees. Random trees have many
leaves, and then good leaves are easy to find. So `paths` changes the trees step
by step to have few leaves, few star edges and no direct gain. It counts only
trees without a direct gain. With `random` a bias of 50, 80 or 93 percent
prefers star edges, and the table adds up all kinds.

| Mode | $`N`$ | Trees | Direct gain | Good leaf | Two slides | None of these | Most moves |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| random | 12–30 | 9,078,073 | 7,802,478 | 1,275,502 | 26 | 67 | 3 |
| random | 30–60 | 2,585,180 | 2,293,085 | 292,095 | 0 | 0 | 3 |
| paths | 10–14 | 3,473,557 | – | 3,455,274 | 17,827 | 456 | 3 |
| paths | 15–20 | 516,760 | – | 516,760 | 0 | 0 | 2 |
| paths | 21–32 | 144,969 | – | 144,969 | 0 | 0 | 2 |
| paths | 33–50 | 55,757 | – | 55,757 | 0 | 0 | 2 |

The other three modes test the [descent claim](#descending-one-edge-at-a-time).
For every stuck tree they check the lemma on stuck trees, look for a shortest
[chain](#chains-of-branches) as in the chain theorem, and look for two moves
that lead to an earlier tree. Without such a chain they try the [other
ways](#other-ways-to-descend), and finally a slide of a length below $`m`$ after
which we can pull $`m`$ home. For the hole $`m`$ they also make the slides for a
[short sequence](#short-sequences) if $`n\le3`$. All chains are replayed in the
full tree, including the slides back to a unit leaf.

- `stuck` lists all hole trees.
- `descend` goes down to the star from random trees. It uses single moves as
  long as possible, and two moves at a stuck tree. All 833,574 descents arrived.
- `hard` changes trees step by step to have few moves that lower an edge, and no
  chain or only long ones. Its option `SMALL` prefers holes other than $`m`$.

Here are the stuck trees with the hole $`m`$, by the length $`n`$ of a shortest
chain as in the chain theorem. They all have one.

| Mode | $`N`$ | Stuck trees | $`h=m`$ | $`n=1`$ | $`n=2`$ | $`n=3`$ |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| stuck | up to 6 | 0 | 0 | 0 | 0 | 0 |
| stuck | 7 | 2 | 2 | 2 | 0 | 0 |
| stuck | 8 | 8 | 8 | 8 | 0 | 0 |
| stuck | 9 | 24 | 23 | 23 | 0 | 0 |
| stuck | 10 | 80 | 77 | 73 | 4 | 0 |
| stuck | 11 | 300 | 283 | 271 | 12 | 0 |
| stuck | 12 | 1,152 | 1,093 | 1,032 | 61 | 0 |
| descend | 10–60 | 2,706,564 | 2,533,381 | 2,481,665 | 51,609 | 107 |
| hard | 10–60 | 40,903 | 37,413 | 35,959 | 1,453 | 1 |

And here are the other stuck trees, by the first way that works. Every tree is
settled, and two moves always lead to an earlier tree as well.

| Mode | $`N`$ | $`h<m`$ | Case 1 | Pull $`m`$ | Lower | Hole $`m`$ | Slide first |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| stuck | 9 | 1 | 0 | 1 | 0 | 0 | 0 |
| stuck | 10 | 3 | 0 | 3 | 0 | 0 | 0 |
| stuck | 11 | 17 | 4 | 11 | 1 | 1 | 0 |
| stuck | 12 | 59 | 31 | 23 | 1 | 4 | 0 |
| descend | 10–60 | 173,183 | 165,519 | 5,608 | 480 | 1,474 | 102 |
| hard | 10–60 | 3,490 | 1,906 | 1,438 | 37 | 94 | 15 |

The modes `stuck` and `hard` also look for chains in all other trees with the
hole $`m`$. They exist for all 215,462 such trees with $`7\le N\le12`$, and for
all but two of the 2.1 million trees in `hard`. Those two are the same tree, the
[example with 15 vertices](#what-is-left-of-claim-a) above.

The number of samples depends on the machine, and `paths` and `hard` can meet
the same tree more than once.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_unit_holes.cpp \
    -o /tmp/unit_holes
/tmp/unit_holes stuck 12
/tmp/unit_holes descend 1 10 30 50
/tmp/unit_holes descend 2 30 60 50
/tmp/unit_holes descend 3 10 60 50 80
/tmp/unit_holes hard 1 10 16 50
/tmp/unit_holes hard 2 17 30 50
/tmp/unit_holes hard 3 31 60 50
/tmp/unit_holes hard 4 10 20 50 1
/tmp/unit_holes hard 5 21 50 50 1
/tmp/unit_holes all 12
# with the biases 0, 50, 80, 93 and two ranges
/tmp/unit_holes random 150 12 30 45 50
/tmp/unit_holes random 250 30 60 45 50
# two seeds for each of the four ranges
/tmp/unit_holes paths 1 10 14 45
/tmp/unit_holes paths 11 10 14 45
/tmp/unit_holes paths 2 15 20 45
/tmp/unit_holes paths 3 21 32 45
/tmp/unit_holes paths 4 33 50 45
```

[unitholes]: ../../scripts/graceful-sliding/check_unit_holes.cpp

### Checking the next spoke

The [spoke checker][topspoke] works with the trees containing all spokes
$`\{0,j\}`$ for $`j>M`$, as in [the plan](#the-next-spoke-at-0) above. It has
five modes.

- `claim` finds the distance of every tree to one with $`\{0,M\}`$, using all
  swaps or only those involving the unit edge. All $`M,s\le8`$ pass with both
  kinds of swaps. With all swaps $`(M,s)=(9,1),(9,3),(10,1)`$ pass as well.
- `lemmas` starts from every tree with $`M`$ a leaf and $`\lvert S\rvert=1`$, or
  with $`M`$ a unit leaf and $`\lvert S\rvert=2`$, and checks each move to
  $`\{0,M\}`$. For $`\lvert S\rvert=2`$ it follows a longer proof, by a path
  argument. `random` does this for random trees with $`M\le60`$. About 18
  million trees passed, using at most six moves.
- `descend` lowers $`(\lvert S\rvert,\lvert U\rvert)`$ from random trees by up
  to three moves at a time. None of 29.8 million trees got stuck.
- `branches` lists the trees on $`S`$ allowing none of the three kinds of moves,
  when $`M`$ is a leaf on the unit edge.

The random modes have a time limit, so the number of trees depends on the
machine.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_top_spoke.cpp \
    -o /tmp/top_spoke
/tmp/top_spoke claim 8 4
/tmp/top_spoke claim 8 4 unit
/tmp/top_spoke lemmas 8 3
/tmp/top_spoke random 1 4 12 20
/tmp/top_spoke random 2 10 30 20
/tmp/top_spoke random 3 30 60 20
/tmp/top_spoke descend 1 4 12 40
/tmp/top_spoke descend 2 10 24 40
/tmp/top_spoke descend 3 20 40 40
/tmp/top_spoke branches 12 1
```

### Checking the exchange claim

The [exchange checker][exchange] merges all labels outside $`W\cup\{m\}`$ into
one vertex and moves only the edges in $`W`$ and those of lengths $`k`$ and
$`d`$. It checks each move of the constructive proofs.

- `paths` and `stars` run the proofs of the two [lemmas](#the-next-spoke-at-0)
  on every path or star $`S`$. They passed for all $`(M,s)`$ in the commands
  below. `randpaths` did so on 7.1 million random paths with $`M\le60`$. The
  largest numbers of moves were exactly $`3\lvert S\rvert-1`$ for paths and
  $`2\lvert S\rvert-1`$ for stars with $`\lvert S\rvert\ge2`$.
- `unit` checks the two swaps with the unit edge.
- `short` runs the induction for [lengths that every label
  takes](#lengths-that-every-label-takes), for every $`k`$ and $`d`$. Swinging
  is rarely needed. So in every other case the program tries it before rule
  3(b). `randshort` takes half of its branches from residue classes modulo
  $`k`$, where it occurs more often.
- `generic` runs the proof for [leaves that are not
  blocked](#leaves-that-are-not-blocked). It never used more than
  $`2\lvert W\rvert`$ moves.
- `split` takes $`k`$ less than all lengths in $`W`$ and applies rules 1–3, then
  also leaf pairs, and then also inner moves. The last table shows what this
  leaves open.
- `search` looks for the exchange by breadth-first search. It succeeded for all
  $`W`$ with $`N\le9`$ in at most four moves, and for $`k=1`$ also with
  $`N=10`$. It never failed on 1.1 million random branches with
  $`\lvert W\rvert\le7`$ and $`N\le45`$, using at most five moves.
- `unitsearch` allows only swaps with the unit edge and takes $`k=1`$. It fails
  for 8 of 546 branches with $`N=7`$ and for 32 of 2,566 with $`N=8`$. Of these
  8 and 22 occur in whole trees.
- `clean` looks for clean exchanges. They always exist for $`N\le9`$. In random
  tests they failed for about one branch in 25,000, always with $`k\ge2`$.
- `first` takes $`k=1`$ and $`m=d`$, where $`m`$ does **not** take some length
  in $`W`$. It fails for 10, 16 and 44 branches with $`N=8,9,10`$, out of 139,
  1,318 and 9,381. Of these 4, 6 and 16 occur in whole trees.

| `short`, `generic` | $`k`$ | Branches $`W`$ | Rule 3(b) | Rule 4 |
| :--- | :--- | ---: | ---: | ---: |
| `short`, all with $`N=8`$ | any | 10,048 | 21 | 25 |
| `short`, all with $`N=9`$ | any | 54,452 | 37 | 50 |
| `short`, random, $`N\le60`$, $`\lvert W\rvert\le10`$ | any | 25,410,899 | 681,361 | 680,486 |
| `generic`, all with $`N=9`$ | any | 2,660 | | |
| `generic`, random, $`20\le N\le60`$, $`\lvert W\rvert\le8`$ | any | 9,731,091 | | |

| Range of `split` | $`k`$ | Branches $`W`$ | Leaf pairs | Inner moves | Open |
| :--- | :--- | ---: | ---: | ---: | ---: |
| all with $`N=9`$ | any | 22,900 | 0 | 0 | 0 |
| all with $`N=10`$ | 1 | 92,632 | 0 | 0 | 0 |
| random, $`N\le60`$, $`\lvert W\rvert\le7`$ | 1 | 17,654,289 | 0 | 0 | 0 |
| random, $`N\le60`$, $`\lvert W\rvert\le7`$ | any | 13,894,797 | 293 | 282 | 73 |

The number of random samples depends on the machine.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_exchange.cpp \
    -o /tmp/exchange
/tmp/exchange paths 14 1
/tmp/exchange paths 14 6
/tmp/exchange paths 12 12
/tmp/exchange randpaths 1 6 30 15
/tmp/exchange randpaths 2 30 60 15
/tmp/exchange stars 18 8
/tmp/exchange stars 22 3
/tmp/exchange unit 12 7
/tmp/exchange short 8
/tmp/exchange short 9
/tmp/exchange randshort 1 8 16 6 40
/tmp/exchange randshort 2 12 60 9 40
/tmp/exchange randshort 3 11 30 10 40
/tmp/exchange generic 9
/tmp/exchange randgeneric 31 20 60 8 40
/tmp/exchange split 9
/tmp/exchange split 10 1
/tmp/exchange randsplit 21 8 60 7 40 1
/tmp/exchange randsplit 22 8 60 7 40
/tmp/exchange search 9
/tmp/exchange search 10 1
/tmp/exchange randsearch 11 8 20 5 50 1
/tmp/exchange randsearch 15 8 20 5 50
/tmp/exchange randsearch 17 20 45 5 50
/tmp/exchange clean 9
/tmp/exchange randclean 18 12 40 5 50
/tmp/exchange unitsearch 8
/tmp/exchange examples
/tmp/exchange first 10
```

The [solver][prove-exchange] uses z3 for the steps of the proofs that hold for
all $`N`$ at once. It has the following modes.

- A number proves case 3 of the theorem for branches of this size. All patterns
  with up to seven labels are proved. With `clean` it only uses rules 1–3. This
  proves all patterns with up to four labels and 14 of 15 with five. Each
  sequence of moves found by the search is replayed on the tree in which all
  labels outside $`W\cup\{m\}`$ are merged.
- `classes` refutes the 164 patterns left in the proof for [arbitrary $`d`$
  above](#lengths-that-every-label-takes).
- `controls` checks that the formulas are not contradictory for a trivial
  reason. Each weaker variant must leave some pattern open. These are rules 1–3
  with five labels, $`k\ge2`$, and one length fewer in `classes`.

```sh
uv run scripts/graceful-sliding/prove_exchange.py 6
uv run scripts/graceful-sliding/prove_exchange.py 7
uv run scripts/graceful-sliding/prove_exchange.py 4 clean
uv run scripts/graceful-sliding/prove_exchange.py classes
uv run scripts/graceful-sliding/prove_exchange.py controls
```

[exchange]: ../../scripts/graceful-sliding/check_exchange.cpp
[layers]: ../../scripts/graceful-sliding/check_fixed_leaf.cpp
[leaf]: ../../scripts/graceful-sliding/check_unit_leaf.py
[leafswaps]: ../../scripts/graceful-sliding/check_leaf_swaps.cpp
[prove-exchange]: ../../scripts/graceful-sliding/prove_exchange.py
[prove-third]: ../../scripts/graceful-sliding/prove_third_leaf.py
[punctured]: ../../scripts/graceful-sliding/check_punctured.py
[ref]: references.md
[second]: ../../scripts/graceful-sliding/check_second_leaf.py
[thirdleaf]: ../../scripts/graceful-sliding/check_third_leaf.cpp
[topspoke]: ../../scripts/graceful-sliding/check_top_spoke.cpp
[twosingle]: ../../scripts/graceful-sliding/check_two_singletons.cpp
[unitswaps]: ../../scripts/graceful-sliding/check_unit_swaps.cpp
[unitlocks]: ../../scripts/graceful-sliding/check_unit_locks.cpp
