# The unit edge and its leaves

- [Overview](#overview)
- [Reaching a leaf on the unit edge](#reaching-a-leaf-on-the-unit-edge)
  - [Reduction to a single leaf](#reduction-to-a-single-leaf)
    - [The second kind of lock](#the-second-kind-of-lock)
  - [Swapping two leaves](#swapping-two-leaves)
  - [The next spoke at 0](#the-next-spoke-at-0)
- [Moving the unit edge past the middle](#moving-the-unit-edge-past-the-middle)
- [Reaching a leaf on the second edge](#reaching-a-leaf-on-the-second-edge)
- [A third unit leaf label](#a-third-unit-leaf-label)
- [Keeping one leaf label](#keeping-one-leaf-label)
- [Computational checks](#computational-checks)
  - [Checking leaf swaps](#checking-leaf-swaps)
  - [Checking the next spoke](#checking-the-next-spoke)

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
deleting one further edge always isolates both. For connectivity it suffices
to open [two kinds of locks](#reduction-to-a-single-leaf), each with a
singleton end. For the second kind, a [staircase
prefix](#the-second-kind-of-lock) settles the case $`N-d\ge d-1`$, and the
reduction itself gives $`N-d\ge3`$. Locks with **two** singleton ends may
already [suffice](#swapping-two-leaves). In every case tested, exchanging the
edges at two leaves lets the number of spokes at 0 grow whenever there is a
unit leaf. We can try to add these spokes [one by
one](#the-next-spoke-at-0), from the longest down. The next spoke
$`\{0,M\}`$ is always within reach once $`M`$ is a leaf on the unit edge and the
branch below the edge of length $`M`$ has at most two labels.

An alternative is to [keep one leaf label](#keeping-one-leaf-label) and vary
its incident length. We give a rank bound for this problem with a label
removed.

**Builds on** the [extension theorem](projection.md#prescribing-many-edges),
[locks](locks.md#locks-involving-the-unit-edge), [token
maps](staircases.md#token-maps) and the [bound on the first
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
is equivalent to opening the locks with two singleton ends. The [next
section](#the-next-spoke-at-0) has a plan for a proof.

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

**Second lemma.** *If $`M`$ is a leaf on the unit edge and $`\lvert S\rvert=2`$,
at most seven moves lead to $`\{0,M\}`$.*

Let $`S=\{x,u\}`$ with $`x<u`$ and put $`j=u-x`$. Then $`j\ge2`$ since the unit
edge is at $`M`$. We may assume that the edge of length $`M`$ is at $`x`$.
Otherwise $`x<u\le s`$ and we can slide it there. We may also assume
$`M\notin S`$.

First let $`M-j\ne u`$. Then swap $`M`$ and $`u`$ by the edges $`\{M-j,M\}`$ and
$`\{u-1,u\}`$. Here $`M-j\ne x`$ since $`u\ne M`$, and $`u-1\ne x`$. So both
edges lead out of $`S`$ and the first lemma applies.

Now let $`M-j=u`$, and let $`A`$ be the tree without its two leaves $`u,M`$. It
has all lengths except 1 and $`j`$. The labels $`u+1`$ and $`M+1`$ are in $`A`$
and at distance $`j`$. Let $`e_g`$ be the first edge on the path in $`A`$ from
$`u+1`$ to $`M+1`$. Since $`1<u+1<M`$ it is not one of the fixed spokes. It is
not the edge of length $`M`$ either, as $`x`$ is a leaf of $`A`$. Deleting
$`e_g`$ splits $`A`$ into $`X\supseteq R\cup\{x\}`$ and $`Y\ni u+1`$. The label
$`M-g`$ is in $`A`$ since $`g\ne j`$.

- For $`M-g\in X`$ slide the edges of lengths $`j,1,g,j`$, in this order, to
  $`\{u,M\}`$, $`\{u,u+1\}`$, $`\{M-g,M\}`$ and $`\{u+1,M+1\}`$. The first two
  slides hang the path $`u+1,u,M`$ from $`Y`$. The third joins its end $`M`$ to
  $`X`$, and the last replaces the edge between $`u`$ and $`M`$. Now $`Y`$ hangs
  from $`R`$ and $`M`$ is a leaf at $`M-g`$. If $`M-g=x`$ then $`M\in S`$.
  Otherwise $`S=\{x\}`$ and the first lemma applies.
- For $`M-g\in Y`$ slide the unit edge to $`\{M,M+1\}`$ if necessary, then
  $`e_g`$ to $`\{M-g,M\}`$ and the unit edge to $`\{u,u+1\}`$. After the second
  slide $`Y`$ hangs from $`M`$. The third hangs both from $`u`$, so
  $`M\in S`$.

**Larger branches.** The same moves remove one leaf $`u`$ of the tree from a
larger $`S`$ when $`M`$ is a leaf on the unit edge. Let $`j`$ be the length at
$`u`$ and suppose that $`S\setminus\{u\}`$ meets $`[1,s]`$. If $`M-j\ne u`$ and
$`u-1`$ or $`u+1`$ is outside $`S\cup\{M\}`$, or if $`M-j=u`$ and
$`u+1\notin S`$, then we can reach a tree with $`M\in S`$ or replace $`S`$ by
$`S\setminus\{u\}`$ and keep $`M`$ a leaf. In the second case the path from
$`u+1`$ to $`M+1`$ avoids $`S`$, since $`S`$ is joined to the rest only at
$`R`$. So $`Y`$ misses $`S`$ and the argument above applies.

**What remains.** A removal can leave $`M`$ on a longer edge, and then the
second lemma no longer applies. There are two gaps.

1. *Bring $`M`$ onto the unit edge without enlarging $`S`$, or shrink $`S`$ with
   $`M`$ on a longer edge.* One hard case is a leaf $`M`$ on a length $`k`$ and
   a unit leaf $`b`$ with $`N-k<b<k`$. No edge of length $`k`$ fits at $`b`$, so
   these two cannot be swapped.
2. *Shrink $`S`$ when $`M`$ is on the unit edge and $`\lvert S\rvert\ge3`$.*
   Here almost nothing is left. Consider only three kinds of moves, which exist
   whatever the rest of the tree looks like. Slide a part of $`S`$ to a label
   outside $`S`$, join $`M`$ to $`S`$ by a slide or a swap, or swap two leaves
   of $`S`$ so that one leaves it. The [checker](#checking-the-next-spoke) finds
   that the trees on $`S`$ allowing none of these are very rare.

| $`M`$ | $`s`$ | Trees on $`S`$, $`\lvert S\rvert\ge2`$ | None of the moves, $`\lvert S\rvert=2`$ | $`\lvert S\rvert\ge3`$ |
| ---: | ---: | ---: | ---: | ---: |
| 9 | 1 | 1,740 | 3 | 2 |
| 10 | 1 | 11,585 | 2 | 1 |
| 11 | 1 | 85,676 | 4 | 7 |
| 12 | 1 | 715,305 | 3 | 4 |
| 12 | 2 | 800,981 | 6 | 5 |
| 13 | 1 | 6,525,244 | 5 | 20 |
| 13 | 3 | 7,326,225 | 9 | 5 |

The second lemma settles those with $`\lvert S\rvert=2`$. The others consist
mostly of long edges, such as the path $`\{1,9\},\{3,9\}`$ for $`M=11`$.

**Evidence for the claim.** It holds for all $`M,s\le8`$, always within three
moves, and within four if only swaps involving the unit edge are allowed. In
random trees with $`M\le40`$ we lowered the pair
$`(\lvert S\rvert,\lvert U\rvert)`$ in lexicographic order until one of the
lemmas applied. Among 26.3 million steps, 220 needed two moves and all others
needed one. A proof could try to show that this pair can always be lowered.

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

### Checking the next spoke

The [spoke checker][topspoke] works with the trees containing all spokes
$`\{0,j\}`$ for $`j>M`$, as in [the plan](#the-next-spoke-at-0) above. It has
five modes.

- `claim` finds the distance of every tree to one with $`\{0,M\}`$, using all
  swaps or only those involving the unit edge. All $`M,s\le8`$ pass with both
  kinds of swaps. With all swaps $`(M,s)=(9,1),(9,3),(10,1)`$ pass as well.
- `lemmas` carries out the moves in the proofs of the two lemmas on every tree
  to which they apply and checks each move. `random` does this for random trees
  with $`M\le60`$. About 18 million trees passed, using at most six moves.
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

[layers]: ../../scripts/graceful-sliding/check_fixed_leaf.cpp
[leaf]: ../../scripts/graceful-sliding/check_unit_leaf.py
[leafswaps]: ../../scripts/graceful-sliding/check_leaf_swaps.cpp
[punctured]: ../../scripts/graceful-sliding/check_punctured.py
[ref]: references.md
[second]: ../../scripts/graceful-sliding/check_second_leaf.py
[topspoke]: ../../scripts/graceful-sliding/check_top_spoke.cpp
