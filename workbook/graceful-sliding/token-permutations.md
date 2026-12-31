# Permuting tokens

- [Overview](#overview)
- [Permuting tokens with lengths
  missing](#permuting-tokens-with-lengths-missing)
- [A larger range of connected
  staircases](#a-larger-range-of-connected-staircases)
- [Permuting tokens with slots missing](#permuting-tokens-with-slots-missing)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

The [puzzle argument](staircases.md#staircases-with-a-shorter-outer-interval)
connects a staircase fibre with $`m`$ free lengths when one outer interval has
at least $`m-\sqrt m/50`$ labels. A more general [permutation
theorem](#permuting-tokens-with-lengths-missing) reduces this to
$`m-cm/\log m`$ for some absolute $`c>0`$ and sufficiently large $m$. Using
[exchanges outside the interval](#a-larger-range-of-connected-staircases) too,
we can now allow a **linear deficit**. One outer interval of at least
$`(1-c')m`$ labels suffices for an absolute $`c'>0`$.

For a starting tree whose [unit cut meets the
middle](#a-unit-token-in-the-middle-interval) on the side missing the root,
one outer interval of at least $`169m/170`$ labels suffices to reach the star
component. With a unit contact in the indicated interval we can allow a
deficit as large as $`(m-2)/6`$.

The argument with [missing slots](#permuting-tokens-with-slots-missing) gives
a path to the star for any token permutation with at most $`N^\alpha`$
excedances for $`0\le\alpha<1/34`$ and sufficiently large $N$. The same holds
if every token is within $`N^\beta`$ of its slot for fixed $`0\le\beta<1/10`$,
even with linearly many excedances.

**Builds on** [token maps](staircases.md#token-maps), the [puzzle on an
interval](staircases.md#an-interval-on-which-to-exchange-tokens), [double
stars](near-stars.md#double-stars) and, for missing slots, the theorem on
[missing spokes](spokes.md#some-initial-spokes-can-be-missing).

## Permuting tokens with lengths missing

We can improve the staircase theorem much further for large
intervals. We first solve a question about permutations in its
own right.

Fill the slots $`[1,L]`$ with distinct positive integer tokens.
A move exchanges a token $`d`$ with a larger token at distance
$`d`$. Call a token missing if it belongs to $`[1,L]`$ but is
absent from the slots.

**Permutation theorem.** *For some absolute $`\lambda>0`$ and
all sufficiently large $`L`$, suppose at most $`\lambda L/\log L`$
tokens are missing. After some moves, there are $`b<L/10`$ and
a set of at least $`0.98L`$ slots holding tokens larger than
$`b`$ on which every even permutation is possible, restoring all
other slots. This freedom persists on replacing any of the tokens
larger than $`b`$ by other distinct tokens larger than $`b`$.*

**Corollary.** *For some absolute $`c>0`$, a staircase fibre is
connected for all large $`m`$ if one outer interval has at least*

```math
 m-cm/\log m
```

*labels.* Indeed use the [middle
interval](staircases.md#an-interval-on-which-to-exchange-tokens) $`I=[q,s]`$
of size $`L=m-2q+1`$ as the slots. At most $`2q-1`$ tokens are missing. For
$`q\le cm/\log m`$ we can apply the permutation theorem, taking $`c`$
sufficiently small. This gives the set $`P`$ of size at least $`9m/10`$ needed
for [bringing the longest free edge
home](staircases.md#bringing-the-longest-free-edge-home). All tokens exchanged
into or out of the set during the argument that needs this freedom are larger
than $`b`$. If a token is imported from outside the middle interval, the token
it replaces there is larger than $`b`$ as well. The induction can use the same
bound at $`m-1`$ since the deficit decreases by two. For the finitely many
smaller orders take $`c`$ small enough that the original thick case applies.

The proof of the permutation theorem uses tokens in increasing
order as the empty square of a graph puzzle. We show that their
movements eventually reach all remaining slots. Then we find
a large 2-connected block, allowing us to apply
[[16, Theorem 1]][ref] again.

### Removing a token

For each token $`d`$ maintain a graph $`G_d`$ on the remaining
slots. Along an edge of $`G_d`$ we can exchange $`d`$ with
a larger token, restoring all tokens already removed from
consideration. Initially its edges are all pairs at distance
$`d`$.

Let $`i`$ be the smallest remaining token and $`A`$ its
component in $`G_i`$. Take a spanning tree $`T`$ of $`A`$.
Walk $`i`$ to any chosen root of $`T`$ and reserve that slot
for it. Identify the other slots of $`A`$ with their parent
edges in $`T`$.

Here is the new graph for any $`d>i`$. For each walk of $`i`$
along a simple path from its root in $`T`$, include every
old $`G_d`$ edge avoiding the new position of $`i`$, pulled
back by the permutation of the walk. In other words, make
the walk, perform the exchange, then undo the walk. During
the walk every other token is larger than $`i`$, including
$`d`$ itself. The exchange rule therefore persists. In
particular old edges avoiding the reserved slot remain.

Suppose $`|A|\ge2`$ and $`G_d`$ had no isolated vertex.
The new components of $`G_d`$ are obtained by uniting all
those touching $`A`$, then omitting the reserved slot.

To see this, represent each old vertex $`x\in A`$ by the set
$`S_x`$ of tree edges incident to it. Use $`S_x=\{x\}`$
outside $`A`$. When $`i`$ has walked to $`w\ne x`$ in $`A`$,
the occupant at $`x\in A`$ came from the slot represented by
the first edge from $`x`$ toward $`w`$. For an old edge
$`xz`$ of $`G_d`$ the new graph connects $`S_x\cup S_z`$.

- If just one endpoint is in $`A`$, walk to each of its neighbors
  in $`T`$ to see a star. If neither is in $`A`$, the edge stays.
- For both in $`A`$, let $`t_z`$ be the first tree edge from
  $`z`$ toward $`x`$. Every slot in $`S_x`$ equals $`t_z`$ or
  is adjacent to it in the new graph. Indeed walk to the
  corresponding tree neighbor of $`x`$. If that neighbor is
  $`z`$, the slot is $`t_z`$. Apply the same argument at $`z`$.

Each set $`S_x`$ is thus connected within the union for some
old edge, and the sets along $`T`$ overlap. No exchange can
give a connection outside the stated union. This proves the
component rule.

### Counting residue classes

We will only need graphs for $`d\le L/5`$. Keep a partition of
the **original** interval, initially into singletons. For any
remaining $`d`$ under consideration, take the connected components
obtained by joining each part internally and adding all pairs at
distance $`d`$. Omitting the reserved slots then gives precisely
the components of the current $`G_d`$.

At removal of $`i`$, combine the parts in the component containing
$`i`$ into a single part $`C_i`$, recording this same set again if
there was no change. The component rule proves the description
inductively, provided the graphs have no isolated vertices. Here
is a simultaneous proof of that provision.

Each $`C_i`$ consists of $`r_i`$ whole residue classes modulo
$`i`$. Call the last recorded sets among the parts combined to
form $`C_i`$ its children $`C_h`$, omitting original singletons.
In every window of $`i`$ labels there are $`r_i`$ labels of $`C_i`$
and at least $`r_h`$ of each child. If there is a child, one
window has an extra label of that child, since $`h<i`$ and the
window can start at one of its first $`h`$ positions in the
interval. Thus

```math
 \delta_i=r_i-1-\sum_h r_h\ge0.
```

This applies also to every proposed component for a remaining
$`d`$, before making it a part. By induction each child contains
at most $`r_h`$ reserved slots. A proposed component of $`r`$
residues modulo $`d`$ therefore has at least $`5r-(r-1)`$
unreserved slots. This proves the provision.

For any $`K\le L/5`$, sum the display for all present $`i\le K`$
after their removal. The $`r_h`$ cancel except on the final
parts. Their sum is at most $`K`$ by counting in one window of
size $`K`$. If $`u`$ tokens are missing up to $`K`$, we get

```math
 \sum_{i\le K}\delta_i\le u,
```

where the sum uses only present tokens.

### Equality forces a progression

Suppose $`\delta_i=0`$. Then $`C_i`$ is a single residue class
modulo a divisor $`p`$ of $`i`$. Here is why equality is so
restrictive.

Give each $`y\in C_i`$ the number $`h(y)=h`$ of its child if
it belongs to one, and 0 otherwise. In the window starting at
$`x`$, the last $`h`$ positions already account for $`r_h`$
members of child $`C_h`$. There is exactly one position left to
count in $`C_i`$. Equivalently each possible start $`x`$ belongs
to exactly one of the integer intervals

```math
 [y-i+h(y)+1,y],\qquad y\in C_i .
```

For $`2i\le y\le4i`$ in $`C_i`$, these intervals show that the
preceding member of $`C_i`$ is $`y-i+h(y)`$. Indeed its interval
must end just before the one ending at $`y`$, since all these
positions are possible starts.

The backward gaps of $`C_i`$ in the interior repeat with period
$`i`$. If there is only one residue the claim follows. Otherwise
take $`2i\le y<3i`$ in $`C_i`$. Its gap is less than $`i`$, so
$`h=h(y)>0`$. Then $`y+h`$ belongs to the same child and has
the same gap $`i-h`$. But it is congruent modulo $`i`$ to the
predecessor of $`y`$. Thus every gap equals the preceding gap
cyclically. They all equal a divisor $`p`$ of $`i`$, as claimed.

### When all slots can be reached

Put $`K=\lfloor 10^{-11}L\rfloor`$. We claim some $`C_i`$ with
$`i\le K`$ is the entire interval. Suppose otherwise. Among the
sets $`C_i`$ with $`\delta_i=0`$, take the distinct maximal ones.
These are disjoint because the recorded sets are laminar. Write
$`p`$ for their spacings, counting with multiplicity, all at least
two.

Every present token $`i\le K`$ with $`\delta_i=0`$ is divisible
by the spacing of the maximal set containing $`C_i`$. Indeed
$`C_i`$ contains two labels at distance $`i`$. Thus in **every**
window of size $`K`$, the maximal sets account for at least

```math
 \sum_p\lfloor K/p\rfloor\ge K-2u
```

labels. Each prime $`i`$ between $`2K/3`$ and $`3K/4`$ that is
present and has $`\delta_i=0`$ requires a different maximal set
with $`p=i`$. Such a set gives **two** labels instead of one
for at least a quarter of the windows. Indeed in each full
period of starts, $`K-p`$ starts give two, and the incomplete
period costs at most $`K`$ starts out of $`L-K+1`$.

Averaging the counts, there are at most $`8u`$ such primes.
Including missing or exceptional tokens gives at most $`10u`$
primes in that interval. This contradicts the prime number
theorem [[11]][ref] for $`u\le\lambda L/\log L`$ and sufficiently
small absolute $`\lambda`$. Thus the claim holds. Every later
$`G_d`$ under consideration is connected at its turn.

### Keeping short cycles

Take a present token $`10^{-6}L\le b\le2\cdot10^{-6}L`$.
We may assume the total number of missing tokens is less than
$`10^{-5}b`$ by taking $`L`$ large. Remove the remaining tokens
below $`b`$ in order. Since their graphs are connected, reserve
each one's slot in the first $`2b`$ positions. When removing
$`d`$, choose the tree $`T`$ to include **all** original pairs
at distance $`d`$ between the current slots. These pairs remain
edges and form a forest.

Use the interval $`W=[4b+1,L-2b]`$. Call a residue modulo $`b`$
good if no slot reserved in the first $`K`$ steps lies in it.
At most $`K\le10^{-5}b`$ residues are lost. All positions of
each good residue in $`W`$ remain connected in the final $`G_b`$
by their original path.

Fix a present token $`d`$ with $`b/2\le d<b`$. Take two labels
$`x,y`$ in $`W`$ at distance $`d`$ on good residues.
At deletion of $`d`$ this pair belongs to $`T`$. Name the parent
$`x`$ and the child $`y`$. In the resulting graph both slots
$`x,y`$ belong to $`S_x`$, since $`x`$ is not the root.

Before the deletion, $`x`$ has two neighbors $`x-b,x+b`$ in
$`G_b`$. They are in good residues and above $`2b`$. Use the
two slots $`t_z`$ from the [removal rule](#removing-a-token)
for these two neighbors $`z`$. They are distinct since two
different vertices cannot start toward $`x`$ on the same tree
edge. Neither slot is $`y`$, since $`d\ne b`$. Each is equal
or adjacent to both $`x,y`$. This gives a triangle or a
four-cycle through $`x,y`$.

Call this pair successful if both slots $`t_z`$ survive all
later removals below $`b`$. Then the cycle remains in $`G_b`$.
There are at most $`8b`$ unsuccessful pairs for this $`d`$.
Indeed each later reserved slot represents one edge of the tree
used at step $`d`$. If it is $`t_z`$, either endpoint could
be $`z`$, so there are at most four choices of $`x`$ and two
of its distance-$`d`$ neighbors per choice.

### One large block

Form a graph on good residues by joining two whenever a successful
pair links them for some $`b/2\le d<b`$. Fewer than $`4\cdot10^{-5}b^2`$
pairs of good residues are nonadjacent. To see this, for each
pair use the larger of the two cyclic distances around the
residues as $`d`$, with either direction in a tie. Missing
lengths cost at most $`10^{-5}b^2`$ pairs. For each present
$`d`$, every pair of residues counted as nonadjacent would
need at least $`L/b-8`$ unsuccessful pairs, one per possible
start in $`W`$ leaving room for the step. Thus we lose at most

```math
 \frac{8b^2}{L/b-8}<3\cdot10^{-5}b^2
```

more pairs in total.

Retain the good residues with fewer than $`b/10`$ nonneighbors
among the good residues. At least $`0.999b`$ are retained, and
their induced graph is connected even on deleting any one vertex,
by the degree bound.

Let $`U`$ consist of the labels in $`W`$ on retained residues
that have a successful pair to another retained residue.
Then $`|U|>0.99L`$. Indeed, in $`[5b+1,L-3b]`$ each label
of a retained residue has at least $`0.9b`$ potential partners
using the two directions at the present lengths from $`b/2`$
to $`b-1`$, even excluding all discarded residues. At most
$`16b^2`$ such ordered pairs are unsuccessful, costing fewer
than $`20b`$ labels. The ends and discarded residues together
cost at most $`8b+0.001b\lceil L/b\rceil`$.

All of $`U`$ is in a single block of $`G_b`$. Delete any one
slot. The original paths of retained residues in $`W`$, omitting
the residue of this slot, still connect to one another. This
uses the residue graph and the short cycles, each of which
keeps its two specified ends connected if both survive.
Every surviving member of $`U`$ on the omitted residue reaches
one of the other paths by its own successful pair. Thus no one
vertex separates any two others in $`U`$.

This block contains a short cycle through a successful pair
in $`U`$, so cannot itself be a polygon. Walk token $`b`$ into
the block as the vacancy. Wilson's theorem [[16, Theorem 1]][ref]
now permits every even permutation on the remaining slots of
the block. All their tokens exceed $`b`$. The removed tokens
are restored at each move and the proof never uses the values
of tokens above $`b`$. This proves the permutation theorem.

The order of the bound on missing tokens is sharp for this permutation
problem. Use the [stopping
products](near-stars.md#a-limit-on-using-spare-leaves) with $`N=L`$, allowing
the last label too if it has a stopping product. Start each available token in
its own slot and replace all forbidden ones by distinct tokens above $`L`$.
The latter cannot initiate exchanges. Each available token stays in the part
of its stopping product, since a step by its length stays in that part. There
are only $`O(L/\log L)`$ missing tokens and every part has size at most
$`\sqrt L`$, since a stopping product exceeds $`\sqrt L`$. This rules out even
permutations on a set of size $`0.98L`$. The example concerns the stated
exchanges alone. Other slides remain available in a staircase fibre.

### A unit token in the middle interval

Here is a different way to handle missing tokens. It allows
a linear deficit in the size of the outer interval, subject
to a condition on the **starting tree**. All the walks below
stay in the staircase fibre.

Translate the free labels to $`[1,m]`$. Suppose the root
contains 0 and $`[m+1,m+s]`$, where $`q=m-s\ge2`$. Use
$`I=[q,s]`$. Let $B$ be the side of the unit cut missing
the root. Call the component containing the tree with all
free edges at 0 the star component of the fibre.

**Middle interval theorem.**

- *For $`m\ge6q+2`$, a unit contact from $`B\cap I`$ to the
  other side suffices to reach the star component.*
- *For $`m\ge170q`$, just $`B\cap I\ne\varnothing`$ suffices.*

In particular in the second range, in **every tree** of any
other component the unit cut misses the entire middle interval
on its nonroot side. For example, take $`m=1000`$ and $`s=840`$.
The first part applies with a contact at any one of 681 labels,
even if the other short tokens are poorly distributed.

#### Arbitrary permutations

Put the unit edge at the stated contact. Use the
[upward form](staircases.md#an-interval-on-which-to-exchange-tokens).
In detail, call the free lengths above $s$ long. Each nonroot
tree on long edges attaches at its maximum $x$ with its
assigned short length $d$, using $`\{x,x+d\}`$. Every label
in $I$ is either a singleton before making these attachments
or joined directly to the root by a long edge, which we can
also put in upward form. Thus 1 is a token in $I$. Its label
was a singleton since it was in $B$.

For **any** list of these $`m-2q+1`$ tokens containing 1, we
can permute the list arbitrarily. Move token 1 by adjacent
exchanges. In the list with 1 omitted, let $d$ be the smallest
remaining token. We have $`2\le d\le2q+1`$. It can exchange
with any token at distance $d$ or $`d-1`$ in the shortened
list. Put 1 outside or between the two, respectively, and
use the distance-$d$ exchange.

The resulting puzzle graph has $`m-2q\ge2d`$ vertices and
at least ten. The first $`2d-1`$ form an odd cycle by stepping
by $d$ modulo $`2d-1`$. Each later vertex has at least two
neighbors earlier. The graph therefore stays connected on
deleting one vertex, is nonbipartite and is not a polygon.
With $d$ as the vacancy, Wilson's theorem [[16, Theorem 1]][ref]
gives every permutation. Insert 1 wherever desired.

#### Moving all the long edges

For any $`x\in[1,m]\setminus I`$ we can put a short token
$`d=|x-y|>q`$ at a label $`y\in I`$. Indeed all distances
from $x$ into $I$ are distinct and at most $`m-q\le s`$.
At most $q$ are too short and at most $`2q-1`$ are absent.

Consider **any** long edge of length $k$ outside $I$, even
one with both ends free. Root the tree at the contracted root
and write $x$ for its child. This child stays the same while
we permute the tokens in $I$. A nonroot long tree is oriented
toward its maximum, and the root tree toward the root.
Put the token $d$ just found at $y$.

Attach $y$ to $x$ by length $d$ if necessary. The path from
$x$ to the root avoids $y$. Indeed it goes along long edges
to the root or to a maximum above $s$, from which it never
returns to $I$. Now slide length $k$ to $`\{y,y+k\}`$.
The path from $y$ used this length, so this works.

The piece of the old long tree containing $x$ is now a
nonroot long tree with outgoing length $d$. Normalize that
attachment at its maximum. The other nonroot long trees
retain their upward attachments, including the other piece
if the old tree was nonroot. Thus the
[token map argument](staircases.md#token-maps) applies. This imports $k$
in place of $d$ in the interval, keeping 1 available.
Repeat until **every** long length is in $I$.

#### Filling the first slots

For $`x=q-1,q-2,\ldots,1`$ put $`k=m+1-x`$ at $x$ with
parent $`m+1`$. Keep all parents upward between steps.
If the current token at $x$ gives a parent $`y\in I`$, we
are ready. Otherwise put $`d=y-x>q`$ at $`y\in I`$ as above.
Write $c$ for the token at $x$. Its path avoids $y$ since
$`x+c`$ is either above $s$ or in an already filled slot.
Slide $d$ to $xy$, then $c$ to $`\{y,y+c\}`$. This exchanges
the tokens at $x,y$ and gives $x$ the desired parent $y$.

In either case put $k$ at $y$ by the puzzle. Slide $k$ to
$`\{x,m+1\}`$, then put the length of $xy$ at its upward
position from $y$. These are legal since $x$ pointed to $y$
and now has its own edge to the root. This step keeps 1
in the interval. Finally put $`s+1`$ at $q$ by the puzzle.

We now have all short tokens on $`[q+1,m]`$. This interval
of $s$ slots admits all exchanges of a token with a larger
one at its distance. Use the [thick case](staircases.md#token-maps) to
put $`m+1-x`$ at every remaining $x$. All free labels now
hang from $`m+1`$. The [double stars](near-stars.md#double-stars) on
$`[0,m+1]`$ with $`0,m+1`$ identified finish the proof of
the first assertion.

#### A bound on how far a token can point

For the second assertion we need an interval calculation
that uses only the distance exchanges. On $`[1,L]`$ take
any $L$ distinct positive tokens. If $`g\ge1`$ and
$`L\ge12g`$, some reachable arrangement has a slot $x$
with token $d$ satisfying

```math
 x+d>L+g .
```

Suppose otherwise. The tokens belong to $`[1,L+g-1]`$,
so at most $`g-1`$ of the first $`K=\lfloor L/2\rfloor`$
are missing. Apply the [removal rule](#removing-a-token)
through $K$. The [residue calculation](#counting-residue-classes)
still gives $`r_i\ge1+\sum_h r_h`$ over the children of
each part $`C_i`$. Indeed a window of size $i$ can still
start at any of the first $h$ slots for $`h<i`$. A proposed
component on $r$ residues has at least $`2r-(r-1)\ge2`$
unreserved slots, enough for the rule.

Every original slot of $`C_i`$ can hold token $i$ at some
time. We can walk it to every unreserved slot of the part.
To include earlier reservations, go backwards through the
removals. At a removal of $h$ whose tree is inside this
part, the reserved slot was the root of that tree. Put $i$
at a neighboring slot of the tree and exchange with $h$
using the rule just before that removal. This recovers the
reserved slot for the reachability assertion. The walk to
each slot may be different.

Take the disjoint final parts, each named by its last
removal $i$. Charge the earlier removals inside it, and
$i$ itself, to this part. There are at most $`r_i`$ charges.
For each charged token $d$ we have

```math
 i\le d+g-1 .
```

Indeed the part contains a full residue class modulo $d$
from $`C_d`$, hence one of the last $d$ slots. Token $i$
can visit it. This gives the inequality by the assumed bound.

Each part contains at least $`r_i\lfloor L/i\rfloor`$ slots.
Summing and allowing the smallest $`g-1`$ tokens to be
missing gives

```math
 L\ge\sum_{d=g}^{K}\left\lfloor\frac L{d+g-1}\right\rfloor .
```

Count just the first six layers of this sum. Every term
contributes at least one. For $`2\le j\le6`$ there are
$`\lfloor L/j\rfloor-2g+2`$ terms contributing at least
$j$. Thus the sum is at least

```math
 K-g+1+\sum_{j=2}^6(\lfloor L/j\rfloor-2g+2)
 \ge \frac{39}{20}L-11g > L ,
```

a contradiction.

#### When the whole interval is behind the unit edge

Now suppose $`m\ge170q`$ and $B$ meets $I$. If it contains
only part of $I$, take a unit contact within $I$. Otherwise
$`I\subseteq B`$. Take a path from $I$ to the root and let
$j$ be its **last** label in $I$. Hold the path from $j$
to the root fixed, including the unit edge. All of $I$
consists of singleton long trees, since long edges there
could only attach to the root.

Normalize all short attachments off this path at the
maxima of their long trees, keeping the others as they
were. This is legal by the token map argument. The maxima
increase until the root or a long tree on the fixed path
is reached. Hence on either interval of $`I\setminus\{j\}`$
we can still make the distance exchanges. A path reaching
the fixed part cannot return to a slot being permuted.

Choose such an interval $`[u,v]`$ of length $L$ and put
$`g=m-v`$. We can ensure $`L\ge12g`$. If $`s-j\ge12q`$
take $`[j+1,s]`$. Otherwise take $`[q,j-1]`$, for which
$`g\le13q`$ and $`L=j-q>m-14q`$.

The calculation gives an upward parent beyond $m$, after
translating the slots back. That slot now lies on the root
side of the unit cut, while $j$ is still in $B$. Use a unit
contact in $I$ and apply the first part. This proves the
middle interval theorem.

The [checker][middlecheck] expands the puzzle moves into
slides, finding paths for a specified token by keeping just
its position and the vacancy in the shortened list. On
108 sampled trees with the unit token already in the interval
it checked 821,888 slides up to the thick case. The imports
used 291 long edges with two free ends and 68 external ones.

```sh
uv run scripts/graceful-sliding/check_middle_tokens.py
```

[middlecheck]: ../../scripts/graceful-sliding/check_middle_tokens.py

## A larger range of connected staircases

**Theorem.** *There is an absolute $`c>0`$ such that a staircase
fibre with $m$ free lengths is connected if one outer interval
has at least $`(1-c)m`$ labels.*

The constant obtained here is very small. The point is that
the allowed deficit is a fixed fraction of $m$, even as
$`m\to\infty`$.

The [stopping products](near-stars.md#a-limit-on-using-spare-leaves) limit
how much we can do by permuting an interval independently of
its surroundings. Here we let the permutations reach **out of**
the interval. The extra room to exchange a token with a
**smaller** one is also useful.

Use free labels $`[1,m]`$ with 0 and $`[m+1,m+s]`$ in the
root. As in the [middle interval theorem](#a-unit-token-in-the-middle-interval)
put

```math
 q=m-s,\qquad I=[q,s],\qquad L=m-2q+1,\qquad
 K=\lfloor L/8\rfloor .
```

By the [thick case](staircases.md#token-maps) we may take $`q\ge2`$.
It suffices to prove connectivity for $`K/q\ge R`$ with
some absolute $`R\ge256`$. We can then use $`c=1/(8R+2)`$.

Suppose some component misses the star at 0. Use normalized
trees as [before](staircases.md#an-interval-on-which-to-exchange-tokens).
Lengths above $s$ are long. Each nonroot long tree points
out at its maximum $x$ by a short token $d$ to $`x+d`$.
Every long edge with a free endpoint in $I$ goes upwards
to the root. Among the normalized trees of the component
maximize the number of long tokens in $I$. Use **all** trees
attaining this maximum for now.

All tokens in $I$ are upward. No token there is 1, by the
first part of the middle interval theorem. We will count
how many other short tokens must be absent too.

### Both orders of a distance exchange

On $I$ we can exchange a token $d$ with **any** token $e$ at
distance $d$. The following proof also works between two
singleton long trees in $`[1,s]`$ carrying short tokens, even
if other labels between them belong to bigger long trees.

Write $`y=x+d`$. With $d$ at $x$ and $e$ at $y$, the
[two slides](staircases.md#token-maps) work whenever the upward path from
$`x+e`$ avoids $y$. The same test applies to the reverse
exchange. The path up to a possible first hit of $y$ depends
on neither of the two tokens. In particular if $`e>d`$ we
are done. A path reaching a high label above $s$ cannot
return to a singleton in $`[1,s]`$.

If the test fails we have an increasing sequence

```math
 x,\ z_1=x+e,\ z_2,\ldots,z_l,\ z_{l+1}=y
```

with token $`z_{i+1}-z_i`$ at each $`z_i`$ for $`1\le i\le l`$.
In the singleton version these intermediate slots must
themselves be singletons. Otherwise a long edge takes us
to the root or to a tree with high maximum, with no return.

Induct on $d$. Starting with $e$ at $y$, move it back to
$`z_1`$ by the displayed steps in reverse order. Exchange it
with $d$ at $x$ by distance $e$. Undo the steps, this time
transporting $d$ to $y$. All the exchange distances used
are smaller than $d$. This proves the rule in both orders.

### Moving several tokens together

For the moment work only on $I$, using tokens of length at
most $K$ to initiate distance exchanges. Call these tokens
small. For a nonempty set $D$ of small tokens consider
the arrangement

```math
 \text{token }e\text{ at }v+e\quad(e\in D),
 \qquad v\in I,\qquad b=\max D,\qquad g=\gcd D.
```

We call $v$ the center. We also allow the reflected arrangement,
using $`v-e`$ throughout. We claim the group can visit the
whole residue class of $v$ modulo $g$ in $I$, and **any other
small token in this class can be added to the group**.
All moves before the addition use just the tokens of $D$ to
initiate exchanges.

Here is the step from $v$ to $`w=v+d`$ for $`d\in D`$ when
$`w+b\le s`$. Keep $d$ at $w$ between operations. For each
$`e\in D\setminus\{d\}`$ in **decreasing** order make these
four moves, exchanging with whatever occupies the destination.

1. Move $e$ from $`v+e`$ to $v$.
2. Move $d$ from $w$ to $v$, putting $e$ at $w$.
3. Move $e$ from $w$ to $`w+e`$.
4. Move $d$ from $v$ back to $w$.

The order ensures no waiting token is disturbed. Finish by
moving $d$ from $w$ to $`w+d`$. The reverse walk is allowed.

Thus we can visit every center of the residue in $`[q,s-b]`$.
Indeed move by $b$ to the first $b$ positions, then add any
$d$ modulo $b$ there, subtracting $b$ if needed. These additions
generate the residues reached by steps of $g$. There is room
for the first two blocks of $b$ positions. We can also reflect
the arrangement at any center with room on both sides by
walking each token through the center to its opposite slot.
Consequently we can visit every center in $I$ of the stated
residue, with the group pointing into the interval.

### Adding a token during a step

Work in the positive orientation, reflecting the whole
argument if needed. Visit all its possible centers. Together
with the positions of $b$ these cover the whole residue in $I$.
Thus a further small token $h$ there must occur at a center
or be displaced during a step. At a center put $h$ in its own
slot $`v+h`$. If there is no room, put it at $`v-h`$ and
reflect the other tokens to the left.

During a step, any displaced token outside $D$ appears at
$v$ between the four-move operations or at one of the complete
centers. Indeed the occupant of $`w+e`$ goes to $w$ then $v$,
and the last exchange puts its displaced token at $w$.
This description works backwards as well.

Suppose $h$ is at $v$ between operations, with $d$ at $w$.
We may finish the step or retrace it. If $`w+h>s`$, move $h$
to $`v-h`$ and go back to the arrangement at $v$, then reflect.
There is room since $`L\ge8K`$. Otherwise try putting $h$ at
$`v+h`$ and returning to the arrangement at $v$.

The only obstruction is that $`v+h=w+e`$ for an already
processed $e$ in the forward description. Indeed $`h\notin D`$.
In this case $`e=h-d<h`$. Move $d$ to $v$, putting $h$ at $w$.
Move $h$ to $`w+h`$ and return $d$ to $w$. Finish the forward
step. All waiting tokens are smaller than $e$, so neither
their old nor their new slots disturb $`w+h`$. Nor does the last
move of $d$. This incorporates $h$ at the new center and proves
the claim.

### Disjoint classes in the middle

Choose such a group $`D_1`$ of **maximum cardinality** in
any of the normalized trees under consideration. Break ties
by **minimum greatest common divisor**, then by **minimum sum**
of the lengths in the group. A single small token always
allows a group, by one step if necessary.
Fix the chosen group in place, with its center and orientation.
Among the remaining small tokens of $I$ choose $`D_2`$ by
the same rules over all trees respecting the first choice.
Continue until no small token in $I$ remains unassigned.

Write $`g_i=\gcd D_i`$ and let $`R_i`$ be the residue class
of the center modulo $`g_i`$, now viewed on **all** of
$`[1,m]`$. We claim that the $`R_i\cap I`$ are disjoint.
In a state respecting the first $i$ choices, no unassigned
small token in $I$ can even step into one of the first $i$
classes within $I$.

To prove this by induction, all the movements for group $i$
in $I$ are free of the earlier classes by the inductive
assertion. In particular the whole class in $I$ misses those
earlier classes, since each slot can be occupied by a member
of the group. For example walk to that center with room on
one side and move a token to the center.

An unassigned small token in the class could now be added,
contradicting maximality. If it could step into the class
from outside, first move the group far enough from the
destination to leave that slot free of the group. This does
not disturb the incoming token. Make its step and apply the
same argument, still respecting all earlier choices. This
proves the induction. It also justifies making singleton
groups at later stages.

From now on take one tree realizing the final choices.
Any group can be moved independently within its own class
on $I$. In particular, at any slot $x$ of that class we can
put a specified member $e$ of the group, keeping all other
members at $`x+d`$ or all at $`x-d`$ as desired, provided
there is room. Just center the group at $x$ and move $e$
to the center.

### Exchanging with an outside label

Take $`y\in R_i\setminus I`$ and $`e\in D_i`$ with $`e\ge q`$.
Let $x$ be the slot of $I$ at distance $e$ from $y$, and put
$e$ at $x$ by the preceding construction. Keep the rest of
the group pointing away from $y$.

The token at $y$ must be short. Otherwise import its long
edge into $I$ in place of $e$, just as in
[moving all the long edges](#moving-all-the-long-edges).
The path from $y$ avoids $x$. Thus we can
attach $x$ to $y$ by length $e$, move the long edge to $x$
with its other end in the root, and put $e$ at the maximum
of the newly separated long tree. This contradicts the first
maximization.

Let $a$ be the short token at $y$. We can exchange $e,a$
exactly, ending in normalized form, whenever

```math
 a>e\qquad\text{or}\qquad a\le e-q .
```

On the left, $y$ is a singleton long tree and the
[two-order rule](#both-orders-of-a-distance-exchange) applies
without the extra condition. On the right, $y$ is a nonroot
long-tree maximum. If $`a>e`$, the ordinary exchange works.
Indeed no path going above $y$ can reach this maximum.

For $`a\le e-q`$, put $`z=x+a\in I`$. We want the path from
$z$ to avoid $y$. While the token $f$ at $z$ is smaller than
$e$, exchange it with the occupant of $`z-f`$. These slots
lie in $I$ since $`z>s-K`$. None is $x$, since $`f\ne a`$.
No $f$ can recur. Its new slot could be used again only by
the same $f$. So the token at $z$ eventually exceeds $e$.
Its path now jumps above $y$. Move $a$ to $`\{x,z\}`$ and
$e$ to $`\{y,y+e\}`$. Reverse all the preparatory exchanges,
which avoided $x$. The upward attachments at the maxima
again give a normalized tree. Only $e,a$ have traded slots.

### Which outside tokens count

Call $`e\in D_i`$ removable if there is another member and
$`\gcd(D_i\setminus\{e\})=g_i`$. Call a group good if it
has a removable member in **each** of

```math
 [K/4,K/2],\qquad [3K/4,K].
```

Consider an outside label $`y\in R_i`$ for a good group.
For either removable member $e$ we can do the preparation
above. If the token $a$ at $y$ is small and we can make
the exchange, put $a$ into the group at center $x$ by
moving it one step away from $y$. This slot is available
because $a$ is distinct from the remaining members. Earlier
groups stay fixed by the assertion about unassigned small
tokens. The new size is the same, and the new greatest common
divisor is $`\gcd(g_i,a)`$.

Hence $`a\le e-q`$ is impossible, since either the greatest
common divisor decreases or it stays the same and the sum
decreases. Applying this with the upper member gives
$`a>K/2`$. Thus we can exchange with the lower member. For
$`a\le K`$ this gives

```math
 g_i\mid a.
```

The good classes are disjoint even outside $I$. Suppose
$`i<j`$ and $`y\in R_i\cap R_j`$ is outside, carrying $a$.
Choose $e$ in the upper band for group $i$ and $h$ in the
lower band for group $j$, both removable. Then $`a>K/2\ge h`$.

Present both tokens at the slots in $I$ at their respective
distances from $y$. The preparations are independent.
Exchange $h$ with $a$, then $e$ with $h$, since $`h\le e-q`$.
As before we can now put $h$ in group $i$ in place of $e$.
This improves one of the two tie breakers for group $i$.
We no longer have to respect group $j$, since it was chosen
later. This proves disjointness.

### Missing lengths and repeated multiples

Count every small token in $I$ with its group. Also count
each outside small token belonging to a good class with
that group. All tokens counted with group $i$ are multiples
of $`g_i`$. Write $`n_i`$ for their number and $Y$ for
the number of small tokens **not** counted. In particular
$`Y\ge1`$, since token 1 is outside and no good class has
an outside token that small.

For positive integers through $K$ put

```math
 r(d)=\#\{i:g_i\mid d\},\quad
 U(u)=\#\{d\le u:r(d)=0\},\quad
 E(u)=\sum_{d=1}^u\max(0,r(d)-1).
```

Any window of $u$ slots in $I$ contains at least
$`\lfloor u/g_i\rfloor`$ members of each class $i$. By
disjointness in $I$,

```math
 \sum_i\lfloor u/g_i\rfloor
 =u-U(u)+E(u)\le u,\qquad 1\le u\le K .
```

Thus $`E(u)\le U(u)`$ at every scale. Also $`U(K)\le Y`$
and the total number of unused multiples satisfies

```math
 \sum_i\left(\lfloor K/g_i\rfloor-n_i\right)\le Y .
```

For each group that is not good this last sum includes at
least $`8\lfloor q/g_i\rfloor`$ unused multiples. To see this
we need only consider $`g_i\le q`$. Put $`M=K/g_i\ge256`$.
At most $`1+\log_2 M`$ members are not removable. Indeed
divide the group by $`g_i`$. For each such member in a
nonsingleton group there is a prime dividing all the others
and missing from that member. These primes are distinct
and any one member contains all but at most one of them.
The singleton case is immediate. So one of the two bands
has at least

```math
 \lfloor M/4\rfloor-1-\log_2 M\ge M/8
 \ge 8\lfloor q/g_i\rfloor
```

unused multiples, since only good groups count outside tokens.

Now take the two outside windows of sizes $`u=q-1,q`$.
In either one, after counting the disjoint good classes,
at most

```math
 u-\sum_{i\ \mathrm{good}}\lfloor u/g_i\rfloor
 \le U(q)+Y/8
```

slots remain. All $Y$ uncounted tokens are on such slots.
We conclude that

```math
 Y\le 2U(q)+Y/4,\qquad U(q)\ge 3Y/8>0.
```

To finish we prove that the zeros of $r$ cannot be so
concentrated near the beginning.

### A bound for a set of multiples

Here is the arithmetic assertion, independently of the puzzle.
Take any finite list of positive spacings, with repetitions
allowed, and use $`r,U,E`$ as above.

**Lemma.** *There is an absolute $R$ such that if
$`E(u)\le U(u)`$ for every integer $`1\le u\le K`$, then*

```math
 U(\lfloor K/R\rfloor)\le U(K)/4 .
```

Call $d$ uncovered if $`r(d)=0`$. Every divisor of an uncovered
number is uncovered. For $`x>0`$ write

```math
 w_x(n)=\min(1,x/n),\qquad
 V(x)=\sum_{\substack{n\le K\\ r(n)=0}}w_x(n).
```

The total weight on $`r(n)\ge2`$ is at most $`V(x)`$.
Indeed $`w_x`$ is decreasing and the assertion for initial
segments holds by hypothesis. We will also use
$`V(2x)\le2V(x)`$.

#### One change of scale

Put $`W(t)=V(2^{-t}K)`$. Choose a large positive integer
$H$ so that $`H\ge256`$ and for all integers $`h\ge H`$
there are at least $`2^{h/2}`$ primes in $`(2^{h-1},2^h]`$,
using the prime number theorem [[11]][ref].

Take $`h\ge H`$ and $`4h\le t\le8h`$, with $h$ integral.
Suppose that for some $`1\le A\le 2^{h/4}`$,

```math
 W(t)\ge 2^{-t/4}W(0),\qquad
 W(t-h)\le A W(t),\qquad W(t-2h)\le A^2 W(t).
```

We claim that

```math
 W(t+h)\ge W(t)/(128 A).
```

Assume $`W(0)>0`$. Put $`x=2^{-t}K`$, $`P=2^h`$, and let
$l$ be the number of primes in $`(P/2,P]`$. For $d$ let
$`\omega(d)`$ count how many of these primes divide it.
Uncovered $`d>K/P^2`$ contribute at most

```math
 2^{2h-t} W(0)\le W(t)/8
```

to $`W(t)`$. Among the rest first consider those with
$`\omega(d)<l/(32A)`$. For every ordered pair of different
primes $p,b$ in the chosen interval, at least one of the
following holds.

- $pd$ is uncovered.
- $bd$ is uncovered.
- $`r(pbd)\ge2`$.

Indeed spacings covering $pd$ and $bd$ must be different
since $`\gcd(pd,bd)=d`$. All products here are at most $K$.

Give each such triple $`(d,p,b)`$ weight $`w_x(d)`$.
For $`n=pd`$ the weight is at most $`w_{Px}(n)`$, and
there are at most $`\omega(n)(l-1)`$ preimages. The same
holds for $`n=bd`$. For $`n=pbd`$ the corresponding bounds
are $`w_{P^2x}(n)`$ and $`\omega(n)(\omega(n)-1)`$.
All these outputs satisfy

```math
 \omega(n)\le l/(32A)+2\le l/(16A).
```

Divide by $`l(l-1)`$ to count the input weight. By the
bound on the weight of the repeated multiples, this gives
at most

```math
 \frac{2 W(t-h)}{16 A}
 +\frac{W(t-2h)}{(16 A)^2}
 \le W(t)/4 .
```

Hence at least half of $`W(t)`$ comes from uncovered $d$
with $`\omega(d)\ge l/(32A)`$. On the other hand, dividing
by each prime that occurs gives

```math
 \sum_{\substack{d\le K\\ r(d)=0}} \omega(d)w_x(d)
 \le\sum_p V(x/p)
 \le 2l W(t+h).
```

Together these two inequalities give the claim. The single power
of $A$ in the denominator is important when we repeat the
estimate.

#### Doubling the step size

Suppose $`W(4H)\ge W(0)/4>0`$. We will show that $W$
decreases too slowly for a finite list. Start with the four
steps of size $H$ from 0 to $`4H`$. The ratio of each earlier
value to the next is at most $`2^2`$ by monotonicity.

For each $`h=H,2H,4H,\ldots`$, extend the bounds from
$`4h`$ to $`8h`$ by four steps of size $h$. If the preceding
four ratios at this step size are at most $`2^B`$, the
claim gives bounds

```math
 2^{B+7},\quad 2^{B+14},\quad 2^{B+21},\quad 2^{B+28}
```

for the next four. At the next stage pair up the eight
steps and take $`B'=2(B+28)`$. Starting at $`B=2`$, this
gives $`B+28=58h/H-28\le h/4`$.

This verifies the hypotheses as we go. At each application
take $A$ to be the current ratio bound for the preceding
steps. It is at most $`2^{h/4}`$, and multiplying the bounds
up to $t$ gives $`W(t)\ge2^{-t/4}W(0)`$. But eventually
$`2^{-t}K<1`$ and $`W(t)\le 2^{-t}K W(0)`$, a contradiction.
Taking $`R=2^{4H}`$ proves the lemma, since $`W(4H)`$ counts
all uncovered integers through $`K/R`$ with full weight.
The case $`W(0)=0`$ is immediate.

In the staircase application take $`K/q\ge R`$. This gives
$`U(q)\le U(K)/4\le Y/4`$, contradicting $`U(q)\ge3Y/8`$.
This completes the proof of connectivity.

### Checking the exchanges and the count

The [checker][groupcheck] tests every order of eight tokens.
There are 141,120 round trips, each starting with the moving
token on the left. It also tests 2,516 exchanges across the
boundary, including the two exchanges at each of two overlaps
constructed with spacings 32 and 33. It checks the tree at
each of the 622,252 slides.

Separately it takes all nonempty groups on the first eight
tokens on 64 slots. It tests all 53,505 forward center steps,
including the possible insertions between operations, and
checks the count of products on 500 lists of spacings.

```sh
uv run scripts/graceful-sliding/check_token_groups.py \
  --length 8 --bound 8 --samples 500
```

[groupcheck]: ../../scripts/graceful-sliding/check_token_groups.py

## Permuting tokens with slots missing

Here is a second proof for few local minima, giving a larger range
and also a bound on **excedances**. We do not get a slide count
comparable to the [branch construction](local-minima.md#few-local-minima).

**Theorem.** *For fixed $`\alpha\ge0`$ each of the following
conditions suffices to reach the star at 0.*

- *For some sufficiently large $`m\le N`$ there are at most
  $`m^\alpha`$ positive local minima in $`[0,m]`$, with
  $`\alpha<1/14`$.*
- *For sufficiently large $N$ the token permutation has at most
  $`N^\alpha`$ excedances, with $`\alpha<1/34`$.*
- *For sufficiently large $N$ we have
  $`|x-\sigma(x)|\le N^\alpha`$ at every slot with $`\alpha<1/10`$.*

In particular this handles **all** token classes with two
excedances at large orders. The [forced minima example][forced-min]
explains why the second assertion needs a separate argument.

[forced-min]: staircases.md#how-many-minima-can-two-excedances-force

The main step is to find many labels on which we can permute
edge lengths. We allow missing slots as well as missing lengths.
Even the entire initial segment of slots up to a large power of
the order may be unavailable.

### A condition on the displacements

Let $`r\ge2`$ be a fixed integer, $`\delta=1/(r+1)`$ and
$`\alpha,\gamma\ge0`$. Suppose we can mark distinct edges
in $`[0,m]`$, one at each of the positive labels $x$ with at
most $`O(m^\gamma)`$ exceptions. Direct a marked edge **from**
the label where it was marked. Let $`f(x)`$ be its length.
Assume

```math
 \sum_{x\le u}|x-f(x)|=O(u m^\alpha)\qquad(1\le u\le m),
```

counting only marked labels. Use the first applicable bound.

```math
 B=\begin{cases}
 \max(\gamma,\alpha)&\text{if }|x-f(x)|=O(m^\alpha)
                        \text{ at every mark},\\[3pt]
 \max(\gamma,\alpha+\delta)&\text{if all the arrows point down},\\[3pt]
 \max(\gamma,(1+\alpha)/2)&\text{in general}.
 \end{cases}
```

**Displacement criterion.** *For sufficiently large $m$, uniformly
in $`N\ge m`$, it suffices for reaching the star that*

```math
 B+2\delta+(r+1)\alpha<1 .
```

Here are three applications.

- For few minima mark any one edge at each available upper
  endpoint. Through $u$ the marked lengths are distinct in
  $`[1,u]`$, missing at most $`m^\alpha`$ values. Comparing the
  sums gives the required bound. Take $`\gamma=\alpha`$ and
  $`r=6`$. The test is $`3/7+8\alpha<1`$.
- For few excedances take $`m=N`$. Mark the parent edges at
  the nonexcedances, including $`N\to0`$. They can point either
  way. The same sum argument works since the length at each
  marked slot is still at most the slot. Take $`\gamma=\alpha`$
  and $`r=7`$. The test is $`1/2+1/4+(8+1/2)\alpha<1`$.
- For a uniform bound $`|x-\sigma(x)|=O(N^\alpha)`$ take
  $`m=N`$, mark all parent edges and take $`\gamma=0`$,
  $`r=3`$. The test is $`1/2+5\alpha<1`$. In fact for any
  fixed $`\gamma<1`$ there is an $`\alpha>0`$ for which we
  can allow $`O(N^\gamma)`$ arbitrary exceptions. Leave them
  unmarked and choose $r$ with $`2/(r+1)<1-\gamma`$ first.

The third condition can hold even with linearly many excedances
and linearly many local minima **in every representative**.
Take $`N=4\ell`$, $`\ell\ge4`$ even, interchange $`2i-1,2i`$ for
$`1\le i<\ell`$ and give $`2\ell-1,2\ell,2\ell+1`$ the
respective tokens $`2\ell+1,2\ell-1,2\ell`$. Fix all others.
Point up at the excedances and down elsewhere. This gives a
tree since the even slots through $`2\ell`$ and $`2\ell+1`$
point to 1, and the upward path from 1 ends at a fixed label
or $N$. More explicitly, it iterates $`x\mapsto 2x+1`$ on
the smaller odd slots, so it misses $`2\ell+1`$, and jumps to $N$
at $`2\ell-1`$ if it visits that label. Every $`x\equiv1\pmod4`$ through
$`2\ell-3`$ must point up, and no smaller slot can have it
as a parent. Also $`2\ell+1`$ has to point down.

### Slots free to point up

Choose $`a>\alpha`$ and $`g>B`$ so that

```math
 g+2\delta+(r+1)a<1 .
```

In particular $`a<\delta`$. Put

```math
 M=m/(\log m)^2,\qquad R=(M/(50000r))^\delta,\qquad
 P=R^r,\qquad L=\lfloor m/2\rfloor .
```

We will select slots among the marked labels in $`[1,L]`$ with
$`f(x)\le L`$, losing at most $`O(m^g)`$ labels in $`[P/2,L]`$.
Contract all edges other than the selected arrows. We require
that the selected labels are distinct vertices and that every
other local label, meaning a label of $`[0,m]`$ outside the
selection, lies in the vertex of 0.

First contract all unmarked edges. Every resulting vertex meets
$`[0,m]`$, since we deleted only edges within this interval.
There are $`m+1-O(m^\gamma)`$ vertices, so only $`O(m^\gamma)`$
local labels share a vertex with another local label. Protect
these labels, 0 and the labels without a mark.

**Downward case.** Take all unprotected slots in $`[P/2,L]`$
except those receiving an arrow. There are only
$`O(m^{1+\alpha}/P)=o(m^g)`$ such arrivals by the sum bound,
since a downward arrow ends at $`x-f(x)`$. Under a uniform
bound there are no such arrivals, since $`m^\alpha=o(P)`$.
The slots are leaves.

**General case.** Protect also the following labels.

- Protect every $`x\le L`$ with $`f(x)>L`$. There are
  $`O(m^{(1+\alpha)/2})`$ by summing the distinct lower bounds
  $`L+1-x`$ on the displacements.
- Protect the arrival labels of all downward arrows. Again
  there are $`O(m^{(1+\alpha)/2})`$ distinct arrivals since
  their sum is $`O(m^{1+\alpha})`$.
- Protect the arrivals of upward steps from $x$ with
  $`f(x)<x/2`$. There are $`O(m^\alpha)`$ such steps on
  each dyadic interval by the sum bound.

With a uniform displacement bound, the sources in the first
item lie within $`O(m^\alpha)`$ of $L$ and the arrivals in
the second lie within $`O(m^\alpha)`$ of 0. Thus both items
also cost just $`O(m^\alpha)`$ labels in this case.

From every protected label follow and protect the successive
upward steps with $`f(x)\ge x/2`$. These paths have length
$`O(\log m)`$ since each step multiplies the label by at least
$`3/2`$. Altogether this costs $`o(m^g)`$ labels.

Select all the unprotected labels of $`[1,L]`$. No unselected
arrow ends there. Indeed the arrows from protected labels stay
protected, and from above $L$ a step into this interval must
point down.

In both cases, removing the selected arrows now leaves the slots
isolated in the contracted tree. Since we remove one edge per
slot, everything else is in a single tree, as required.

Start slot $x$ with token $`f(x)`$. Call the unselected labels in
$`[P/2,L]`$ holes. For $`T=2P`$ or $`T=L`$, among integer lengths
in $`[P,T]`$ at most

```math
 O(m^g+Tm^{\alpha-a})
```

fail to occur at a slot with $`|x-f(x)|\le m^a`$. Indeed
there are this many lost or high-displacement slots in $`[P,T]`$,
and at most $`2m^a+2`$ of the remaining slots there can carry
a length outside that interval. This cost is absorbed in
$`O(m^g)`$.

All the slots can point up, using parents $`x+f(x)`$, in **any**
order of their tokens. The paths strictly increase until leaving
the slots and all the other vertices are already attached.
To get to this form, first note that the arrows on the slots
must already lead out of the slots. A directed cycle would
contradict acyclicity of the original tree. Change parents in
decreasing order of slots, so that each new parent already has
its target path out.
Within this form we can exchange a token $d$ with the occupant
of either slot at distance $d$ by the
[two-order rule](#both-orders-of-a-distance-exchange).
Its proof still works across holes. If an increasing path is
to hit the other slot, it must stay on slots up to the hit.

We show that in this puzzle we can arrange for all but $`o(M)`$
labels of

```math
J=[0.01M,0.48m]
```

to lie in one set admitting arbitrary even permutations. Its
tokens will also include all but $`o(M)`$ lengths in $J$.

### A group with a common lower endpoint

Take $`r`$ disjoint fixed subintervals of $`[1,1+\epsilon]`$
of positive length, with $`(1+\epsilon)^{r+1}<1.04`$. Choose
distinct primes $`p_i,s_i`$ in the $i$-th interval scaled
by $R$. Each list of choices has size $`m^{\delta+o(1)}`$ by [[11]][ref]. Put

```math
d_i=s_1\cdots s_i p_{i+1}\cdots p_r\quad(0\le i\le r),
\qquad M_i=s_{i+1}d_i=p_{i+1}d_{i+1}\quad(0\le i<r).
```

The $`d_i`$ are in $`[P,1.04P]`$ and the $`100r M_i`$ in
$`[0.002M,0.00208M]`$. We need the tokens $`d_i`$ all to
start at $`h+d_i`$ with the **same** $`|h|\le m^a`$.

**Counting choices.** Among all the $`2r`$-tuples of primes
the fraction with this property is at least
$`m^{-ra-o(1)}`$. Consider the grid of $r$-tuples using one
prime per coordinate. Almost every tuple has product $d$
starting at $`h+d`$ with $`|h|\le m^a`$. This follows from the
estimate at $`T=2P`$ and unique factorization.

Color each such tuple by $h$. Repeatedly delete any nonempty
color class on a coordinate line that has fewer than
$`L/(4r(2\lfloor m^a\rfloor+1))`$ members left, where $L$ is
the size of that coordinate list. Over all lines and colors
this deletes at most a quarter of the grid, since each
line-color pair is charged once. Start the $p$ tuple in the
remaining grid and change coordinates to $s$ in order, at each
step using a different prime of the same color in the remaining
grid. There are $`m^{\delta-a+o(1)}`$ or more choices at
each step, proving the fraction claimed.

**Assembly.** Bring the first two tokens up their progressions
of step $`d_0,d_1`$ to $`h+M_0+d_0,h+M_0+d_1`$. Each step is
a distance exchange. The first token's destination is off the
second progression. The rest of the group is still untouched
since all the lengths are less than twice the shortest.

Now use the [group step](#moving-several-tokens-together).
When the group through $`d_i`$ is centered at $`h+M_{i-1}`$,
walk it to $`h+M_i`$ in steps of $`d_i`$, forwards or backwards.
Bring in $`d_{i+1}`$ by walking it along its own progression
to $`h+M_i+d_{i+1}`$. This misses each occupied slot
$`h+M_i+d_j`$ of the group, since $`d_{i+1}\nmid d_j`$.
Finish by stepping further by $`d_r`$ until centered
at $`Y=h+100r M_{r-1}`$.

These walks need $`O(R)`$ places of the forms

```math
h+j d_i,\qquad h+j d_i+d_l,\qquad 1\le j\le C R,\quad l\le i ,
```

for a sufficiently large fixed $C$. Over all choices of the
primes the fraction hitting any hole is at most

```math
m^{a+g+\delta-r\delta+o(1)}=o(m^{-ra})
```

where the comparison has a fixed power saving. To see this,
fix $h$, a hole, the indices and $j$. A hit costs a factor
$`O(R^{-r}(\log m)^r)`$. For a single product this is unique
factorization. For two, their common factors divide the hole
minus $h$, giving only boundedly many choices of those primes.
Indeed the integer is positive and at most $m$ and the primes
are at least $R$. Fix also the factors exclusive to $`d_l`$.
The equation now specifies the factors exclusive to $`d_i`$.
Thus in all we determined $r$ primes given the others.

### Visiting almost all centers

After assembly the group can follow sums of the $`d_i`$.
For an integer $`X\in[0.0025M,0.48m]`$ write

```math
 X=Y+\sum_{i=0}^r c_i d_i,\qquad
 0\le c_i<s_{i+1}\ (i<r).
```

Determine $`c_0`$ modulo $`s_1`$, subtract and divide by $`s_1`$,
then repeat with the successive primes. Since
$`\sum_{i<r} c_i d_i\le\sum_{i<r}M_i`$ is
less than $`0.00003M`$, we have $`0<c_r=O(m/P)`$.
Take the steps in **decreasing index** order.

We can choose the primes so that assembly succeeds and all but
$`o(M)`$ destinations have their whole route free of holes,
including the translates of the centers by each $`d_l`$.
To prove this, allow **all** lists of $`r+1`$ digits between
0 and $`Cm/P`$, giving $`m^{1+o(1)}`$ lists. Fix the digits, an
intermediate step, an optional translate and a hole. A hit
specifies

```math
 h+\sum_{i=0}^r e_i d_i
```

with nonnegative integer coefficients and $`e_r>0`$. Here the
term $`100r p_r d_r`$ is included. Fixing the primes $p$ fixes
$h$ from the initial position of $`d_0`$ and fixes the coefficients.
There are now only boundedly many choices for the primes $s$.
Indeed subtract $`h+e_0d_0`$ from the hole. The remainder must
be positive and divisible by $`s_1`$. Having chosen this prime,
subtract the next term to get a positive multiple of $`s_2`$,
and so on.

Thus the expected number of spoiled digit lists over all prime
tuples, counting only tuples with the required initial positions,
is at most

```math
 m^{1+g+\delta-r\delta+o(1)}.
```

This is still $`o(M/m^a)`$ after dividing by the fraction of tuples
with valid initial positions and assembly. For a fixed tuple each
digit list gives just one destination. Choose such a tuple and
use the positions **after assembly** as the reference order.

### Two witnesses for each step

Choose one further token $b$ in $`[0.0015M,0.0016M]`$.
We give a graph $G$ on the slots outside the group in the
reference order. For any walk of the group, pull back all
distance-$b$ pairs of slots then outside the group by the
permutation of that walk. Include these pairs as edges of $G$.
Thus $b$ can serve as the vacancy in a graph puzzle on $G$.
Make the walk, make the exchange, undo the walk. Only group
members initiate exchanges during the walk, so it and its
inverse work for any order of the other occupants.

Require the two additional slots $`u-b,u+b`$ at each center
$u$ on a route. Consider a single step $`u\to w=u+d`$.
At the start the group occupies $`u+e`$ for its lengths $e$.
The slots $`u\pm b,w\pm b`$ are outside this group. They do not
move during the step since $`b>3\max_i d_i`$. In $G$ the four
corresponding vertices have **two common neighbors**.

- The occupant of $u$ can also visit $w$ by one exchange with $d$.
- For any other group member $e$, the occupant of $`w+e`$ can
  visit $w$ and $u$. Use the [four moves][four-moves] for $e$
  first. Just after the third move this occupant is at $w$, and
  after the fourth it is at $u$. Indeed $`d+e>\max_i d_i`$,
  so $`w+e`$ was outside the group.

[four-moves]: #moving-several-tokens-together

These are distinct reference vertices and give a copy of $`K_{2,4}`$.
Successive copies share both vertices for $`w\pm b`$. All routes
share the two initial vertices for $`Y\pm b`$. Thus all these
copies are in a single 2-connected block, which is not a polygon.
In particular the block contains the **original** slot $`X+b`$
of each successful destination, since the increasing route to
$X$ moves nothing that far to the right.

### Getting the vacancy into the block

We check that we can choose $b$ so that almost all routes keep
the two extra slots and $b$ can enter the block too. For uniform
$b$ a fixed route loses one of the slots to a hole with probability
$`m^{\delta+g-1+o(1)}=o(1/\log^4 m)`$. All fit in $`[P,m/2]`$ by the choice of
$Y,b$. Thus for almost all $b$ we lose $`o(M)`$ further
destinations.

By the estimate on the starting positions and the $`O(R)`$
assembly moves, almost all $b$ are still at $`b+h'`$ for some
$`|h'|\le m^a`$. We want to walk by steps of $b$ from there
to $`3b+h'`$ in $G$. The intermediate label $`2b+h'`$ and
the final one avoid holes for almost all $b$, even counting
over the possible $`h'`$, and neither is a reference group slot.
It remains to check the route to $`X=2b+h'`$.

Before testing the extra slots, only $`o(M)`$ choices of $b$
can fail here. Indeed we bounded the number of spoiled lists
by $`o(M/m^a)`$, enough to sum over all $`h'`$.

For the extra slots take a center at stage $i$,

```math
 u=Y+\sum_{j>i}c_jd_j+l d_i,\qquad 0\le l\le c_i .
```

Fix a hole $Z$, $`h',i,l`$ and a sign $`\sigma=\pm1`$. Then
$`u+\sigma b=Z`$ determines the digits uniquely. Substitute
$`2b=Y-h'+\sum c_jd_j`$ into $`2Z=2u+2\sigma b`$.
The coefficients of $`c_jd_j`$ are $`\sigma`$ for
$`j\le i`$ and $`2+\sigma`$ otherwise. All are invertible
modulo every $`s_j`$ since these primes exceed 3. Thus the
same successive reductions recover the digits, including the
last one by equality. The number of $b$ lost is
$`O(m^{g+a}m/P)=o(M)`$.

Choose a surviving $b$ and walk it into the block, using just
the two original distance-$b$ edges. By Wilson's theorem
[[16, Theorem 1]][ref] we can permute the other tokens there
by any even permutation, restoring $b$. The block contains all
but $`o(M)`$ slots of $J$ by the coverage of $`X+b`$. The
small-displacement estimate, the interval endpoints and the
$`O(R)`$ assembly moves show that the same holds for lengths
in $J$. This proves the promised permutation result.

### Installing the spokes directly

Take $`t=\lfloor0.4m\rfloor`$. All but $`O(M)`$ labels $i$
through $t$ are both available slots and available tokens of
the block. Place each such token in its own slot. Two unused
slots above $t$ suffice for the parity correction. For each
matched slot change its parent from $`2i`$ to 0. All these
slides are legal since the other local labels are contracted
to 0.

This leaves at most $`O(m/(\log m)^2)=o(t/\log t)`$ missing
spokes through $t$. The
[boundary theorem](spokes.md#some-initial-spokes-can-be-missing)
now proves the displacement criterion.

### Reattaching the tips

The same puzzle can also lift an individual exchange of
forests missing $`q=o(m)`$, even if both choices of the
exchanged edge are outside the interval. Here are sufficient
hypotheses for this separate application.

- In the common forest $`\Phi`$ missing $q$ and the exchanged
  length, keep downward arrows as in the displacement criterion.
- Each tree left after removing these arrows from $`\Phi`$ meets
  $`[0,m]`$. Both forests admit completions by $q$.

If the exchanged edges join the same two trees of $`\Phi`$, we
can use a common completion. Otherwise choose one target label
in $`[0,m]`$ in each of the two trees not joined by either choice.
Write them as $`v<w`$. If $`w-v=q`$ we are done too. Protect
$v,w$ and all local endpoints of the two exchanged edges and
the chosen completions.

Apply the downward case of the slot selection to $`\Phi`$,
keeping these extra labels protected. The count of identifications
still works since the contraction now has two **more** vertices
for the same number of arrows. We have leaves attached to three
trees. In either completion we can use precisely the same puzzle
moves, since those trees are connected outside the slots.
Write $`h_x=x-f(x)`$.

Pick two positions at distance $q$, namely $`p,p+q`$
with $`0.36m\le p\le0.45m`$. They will be tips in the two
trees of $`\Phi`$ containing $v,w$ respectively. For either
tip $x$ and its target $z$ make the following prescriptions on
the freely permutable slots and lengths.

- For $`z<0.8m`$ prescribe $`|z-x|`$ at $x$. Require
  $`|z-x|\ge0.01m`$.
- For $`z\ge0.8m`$ choose a fresh leaf $y$ in
  $`[0.53m,0.54m]`$ with $`h_y<0.01m`$. Write $`k=z-y`$,
  $`t=y-k`$. Prescribe $`y-x`$ at $x$ and $k$ at $t$.

All prescribed slots and lengths are in $J$ for large $m$.
There is room to choose $p$ since the two exclusions for the
short distances together cost at most $`0.04m+O(1)`$ choices.
The two direct prescriptions could agree in length for at most
one $p$ since $`w-v\ne q`$. For a high target all but $`o(m)`$
choices of $y$ are suitable leaves by the same count as before,
also excluding protected labels. Its three expressions
$`y-x,k,t`$ vary injectively with $y$ and the first two
can coincide for at most one choice. Thus we can avoid all
other collisions and the $`o(m)`$ missing slots and lengths.

Implement these prescriptions, correcting parity freely on
two unused slots. Leave all the parents pointing up for now.
For a direct prescription change the parent to $z$ if necessary.
This works because $z$ is outside the slots. For a high target
we have $`x\to y`$ and $`t\to y`$. Put $`j=y-h_y`$.
Make the two slides

```math
 \{h_y,y\}\longrightarrow\{t,t+j\},\qquad
 \{t,y\}\longrightarrow\{y,z\}.
```

The first takes the branch at $y$ through $t$ to a label in
$`[0.58m,0.82m]`$, outside the slots and the extra leaves.
The second detaches $y$ with $x$ and connects it to $z$.
Both extra leaves, if needed, were pendant before any of these
operations. All the movable vertices are still in trees each
with just one attachment to the untouched vertices.

Now change length $q$ to the pair of tips, make the exchange
and restore the chosen completion on the other side. Undo
the preparations. They lift on both sides since the protected
vertices have been left undisturbed, and the contracted trees
represented by the moving leaves go along with them.

### Checking the moves

The [checker][hole-check] uses four products of three primes.
With 800 slots missing, one of 32 routes hits a hole. On the
other 31 it verifies 7,098 copies of $`K_{2,4}`$ by following
the occupants through the exchanges. Separately it builds the
puzzle graph for two small tokens, finds actual vacancy walks
and verifies 16 lifts on 449 labels. These use 179,080 slides
including the preparations and their reversals, with
$`q=1,5,7,13`$. A third test uses the mixed example above
on 252 local intervals, sometimes omitting or reversing arrows.
It checks the contraction at 24,241 selected slots, carries out
13,395 exchanges and installs 1,546 spokes before undoing the
changes. The tests check the moves, leaving the asymptotic
counting arguments to the proof.

```sh
uv run scripts/graceful-sliding/check_missing_slots.py
```

[hole-check]: ../../scripts/graceful-sliding/check_missing_slots.py

[ref]: references.md
