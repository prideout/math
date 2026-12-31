# Extremal trees and short leaves

- [Overview](#overview)
- [A maximum of the non-unit positions](#a-maximum-of-the-non-unit-positions)
- [Balancing translations in two layers](#balancing-translations-in-two-layers)
- [A first spoke at a lexicographic
  minimum](#a-first-spoke-at-a-lexicographic-minimum)
- [Many short leaves or a short star](#many-short-leaves-or-a-short-star)
- [Simultaneous short leaves](#simultaneous-short-leaves)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

Order the positions lexicographically, longest length first. Any nonstar tree
with $`p_1=0`$ has a [decrease](#a-first-spoke-at-a-lexicographic-minimum) in
$`O(\log N)`$ slides. Thus the least tree of a component missing the star must
have $`p_1>0`$. In a least failure the [branch at this
edge](#the-tree-behind-the-unit-edge) must itself be a star at its smallest
label. More generally, if we minimize subject to the first $r$ spokes ending
in leaves, the [next spoke](#choosing-which-spoke-to-borrow) must be missing
unless the tree is the star. Using [only one-place
slides](#monotone-motion-of-the-unit-edge), we can reach a specified kind of
boundary occurrence at either end with the unit position monotone throughout
the walk.

At a [maximum of the non-unit
positions](#a-maximum-of-the-non-unit-positions), write $B$ for the side of
the unit cut missing $N$. The labels of $B$ are at least $`N-\max B+2`$ apart.
Each of their immediate predecessors is adjacent to $N$. A translation trace
on subtrees and an induction extend this to [any
number](#several-free-lengths) of free short lengths. If $`r+1`$ is the first
number of free lengths that can put a component missing the star together with
another component over one prefix, then for $`r\ge14`$ all $r$ short lengths
can occur [simultaneously on leaves](#simultaneous-short-leaves) in the former
component. For $`2k\le r-1`$ we can prescribe the actual edges at any $k$ of a
common set of $r$ leaf labels, with distinct lengths and avoiding edges
between the prescribed leaves.

**Builds on** the [unit leaf
theorem](unit-edge.md#reaching-a-leaf-on-the-unit-edge), the [extension
theorem](projection.md#prescribing-many-edges) and, for short leaves, the
[first
obstruction](first-obstruction.md#a-sublinear-bound-on-the-first-obstruction)
and
[packing](first-obstruction.md#packing-the-symbols-into-consecutive-labels)
theorems.

## A maximum of the non-unit positions

Here is a way to force a set of spokes starting in **any** slide
component. Delete length 1 and call the two trees $A,B$, with
$`0,N\in A`$. Suppose that in **every** completion of this forest
there is no slide increasing any $`p_d`$ with $`d>1`$. We can
arrange this in a given component by maximizing the sum of these
positions. We need only a local maximum in the stated sense.

**Predecessor theorem.** *Write $`z=\max B`$ and $`g=N-z`$.
Then*

- *the lengths used within $B$ are exactly $`z-b`$ for
  $`b\in B\setminus\{z\}`$,*
- *for every $`b\in B`$ the edge $`\{b-1,N\}`$ is present,*
- *distinct members of $B$ are at least $`g+2`$ apart.*

In particular, the labels of $B$ are a set of possible endpoints
of the unit edge. The theorem yields
$`|B|\le 1+(z-1)/(g+2)`$. Reflection gives the corresponding
result for minima. We use a trace as in the
[reflection argument](reflections.md#reflecting-individual-edges), this time
for a translation with zeros beyond the end of the interval.

### The translation trace

Root a tree at $N$. For any vertex $`u\ne N`$ let $U$ be the
subtree of descendants including $u$. Suppose we cannot slide
any of the edges **within** $U$ to its translate to the right
by $h>0$, and $`\max U+h\le N`$. Then

```math
 u+h\notin U .
```

In the coordinate space on $U$ send the coordinate vector at
$x$ to the one at $`x+h`$ if still in $U$, and to zero otherwise.
This map has trace zero. Change basis to the vector at $u$ and
the differences child minus parent on the internal edges.
The coefficient at the first basis vector is the sum of
coordinates. At an edge it is the sum over the descendants
of its child. Consequently the first diagonal entry is 1 if
$`u+h\in U`$ and 0 otherwise. A nonzero diagonal entry for
an edge would say that its translate crosses the cut of that
edge in the **whole** tree. All these entries vanish, proving
the assertion.

In particular at a maximum of the sum of **all** positions no
label has its successor as a descendant. A local maximum works
again. With $h=1$ the bound on $`\max U`$ is automatic.

### The forced spokes

First take the unit edge at $`b-1,b`$ wherever $`b\in B`$ and
$`b-1\in A`$. Use the trace at $b$ with $`U=B`$ and $`h=1`$.
It follows that every run of $B$ is a singleton. Thus we can
attach $B$ at **any** of its labels. Using the same argument for
$`1\le h\le g`$ shows that no gap in $B$ is at most $g$.

For a length $d$ in $B$, $`z-d`$ belongs to $B$. Otherwise
attach $B$ by the unit edge on the side of its length-$d$
cut opposite $z$. We could slide to $`\{z-d,z\}`$, a strict
increase. Counting the $`|B|-1`$ lengths gives the first
conclusion.

Put the unit edge at $`z,z+1`$. It too has no increasing
slide. Let $`x=b-1`$ for any $`b\in B`$. Write $u$ for the
parent of $x$ in $A$ with root $N$. If $`u\ne N`$, the trace
at $u$ in this completion shows that $`u+1`$ is outside its
subtree. In particular, if $`u+1\in A`$, put the unit edge at
$`x,x+1`$. The translate $`\{x+1,u+1\}`$ crosses the cut of
$xu$, impossible.

So $`u+1\in B`$ too. Put $`d=|x-u|`$. It is used in $A$,
so $`z-d`$ is in $A$, by the first conclusion and
$`0<z-d`$. Attach $B$ at $x$ or $u$ on the side of the cut
opposite $`z-d`$. We could again move to $`\{z-d,z\}`$, a
strict increase. This proves $`u=N`$.

Finally $B$ cannot contain $b$ and $`b+g+1`$. Otherwise the
two conclusions just proved use length $`z-b`$ both in $B$
and from $`b+g`$ to $N$. This proves the spacing bound.

### Separating the attachments

Root $A$ at $N$. For each $`l\in B`$ the branch at
$`x=l-1`$ contains **no other label with a unit contact**.
Indeed the path from $x$ to such a label would start with
an edge $xv$ with $`v\ne N`$. We have $`v+1\in A`$ since
otherwise $v$ has its own spoke. Put the unit edge on the
side of this cut opposite $`v+1`$, using one of the two
contacts. The slide to $`\{l,v+1\}`$ is then a strict
increase.

**Leaf choices.** *If $`|B|\ge2`$, any leaf $l$ of the tree
on $B$ with $`l>g`$ can be made a unit leaf in three slides.
If $`|B|\ge3`$, the slide component has at least three unit
leaf labels.*

For the first claim let $w$ be the neighbor of $l$ in $B$.
Cut the spoke at $`x=l-1`$ in thought. This separates
$x$ from both $`w-1`$ and $`l+1`$. For the
[three-slide exchange](unit-edge.md#a-three-slide-exchange) we need
a contact of length $`k=N-l+1`$ from the remaining part
of $B$. When $`l<z`$ use $`z-k=l-g-1`$ from $z$.
When $`l=z`$ use $`w+k=w+g+1`$ from $w$. Both targets
are in $A$ by the gaps. Put the unit edge at $l$ on the
side opposite the target. Use that contact and slide
$lw$ to $`\{l-1,w-1\}`$.

At most one leaf fails $`l>g`$, and it can only be the minimum. Thus two
choices in $B$ follow unless its tree is a path with the minimum as one end.
The edge joining the minimum and maximum is present, being the only one of
that length. So in the exceptional case $z$ is the neighbor of the minimum.
Use the same exchange with $`l=z`$ and $w$ its other neighbor. Both parts have
a unit contact and the length-$k$ contact from $w$ works just as before. The
part kept now consists of $z$ and the minimum. It gives a unit leaf disjoint
from the other end of the path by the [unit leaf
theorem](unit-edge.md#reaching-a-leaf-on-the-unit-edge). In all cases use the
[disjoint sides theorem](unit-edge.md#a-leaf-outside-the-original-side) for a
further choice in $A$.

Consequently in a component with just two unit leaf labels
every maximum as above has either a singleton or a pair
$`\{a,z\}`$ with $`a\le g`$. In the pair case it is $z$
that can be a unit leaf. Applying the
[pair restriction](unit-edge.md#where-the-two-labels-can-occur) after
reflection strengthens this to $`a\le g-2`$.

### Several free lengths

Here is the version suggested by the [first
obstruction](first-obstruction.md#a-sublinear-bound-on-the-first-obstruction).
Take a prefix $F$ of lengths above $r$, $`1\le r<N`$. Assume that in **every**
completion no edge of $F$ can slide to a higher position. For a component
missing the star we can use $`r=m-1`$ in the notation there, maximizing the
sum for the prefix. All completions stay in the component by minimality of
$m$.

Write $A$ for the tree containing $N$. Call its edges to $N$
*spokes*. We can now give the result for all $r$.

**Prefix maximum theorem.** *For each tree $S$ other than $A$ put
$`z=\max S`$ and $`g=N-z`$. Then*

- *the lengths in $S$ are exactly $`z-s`$ for $`s\in S`$ below $z$,*
- *for $`s\in S`$, every $`x\in A\cap[s-r,s-1]`$ has a spoke,*
- *the minimum gap in $S$ is at least $`g+r+1`$.*

A singleton satisfies the gap condition vacuously. We give a
proof by induction on $r$. There is also a
[finite check](#testing-maxima-of-long-positions).

In a completion we can prescribe an edge of any short length
$`1,\ldots,r`$ between different trees. We can also prescribe two
short edges of different lengths if they make no cycle with $F$,
for $`2\le r\le N-2`$. This is immediate for $`r=2`$ and otherwise
follows from the [extension theorem](projection.md#prescribing-many-edges).
We call a pair at distance $h$ a contact of length $h$.

### The induction step

The predecessor theorem gives $`r=1`$. We can dispose of
$`r\ge3`$ with at most three edges in $F$ directly. They must all
be spokes. Indeed if length $`N-1`$ is present at position 0, we
can join 1 to $`N-1`$ and slide it to position 1. With two edges
in $F$ use length $`N-2`$. With three edges this pair is either
already present or we can join through a singleton $k$ in
$`[2,N-2]`$ with $`2k\ne N`$. At most one label in that interval
lies in $F$ on a long edge. Once length $`N-1`$ is a spoke, a
misplaced edge of length $`N-2`$ has upper end $`N-2`$ or
$`N-1`$. Attach 2 there to allow the slide.

Henceforth take $`r\ge2`$, with $`N\ge r+4`$ if $`r\ge3`$.
The case $`r=2,N=3`$ consists of the longest edge alone.
Adjoin to $F$ the **highest** position of length $r$ between
different trees, forming $`F'`$. Such a pair exists by descending
completion. The new edge cannot increase in any completion, so
the induction hypothesis applies to $`F'`$. By its gap bound the
new edge cannot lie outside the tree of $N$. It therefore joins
$A$ to some $B$. Call the remaining $`r-1`$ trees the $C$'s.

Here are consequences we will use repeatedly.

- Each $C$ already has the claimed length set. Its gaps are
  at least $`N-\max C+r\ge r+1`$.
- For $`c\in C`$, any label in $`A\cup B`$ in the preceding
  $`r-1`$ places has a spoke in $`F'`$. In particular a label
  of $B$ there must be $`N-r`$. If $`c>N-r`$, we have
  $`N-r\in B`$ by the choice of the new edge. The label $`N-r`$
  itself is never in a $C$.
- Every $`c\in C`$ has a contact to $A$ of length at most
  $`r-1`$. For $`c>N-r`$ use $N$. Otherwise look at the
  preceding $`r-1`$ labels, stopping at 0. They cannot belong
  to $B$ or to this $C$, and the other $C$'s can fill at most
  $`r-2`$ places.
- For $`r\ge3`$ and $`r\le c\le N-r`$, there are **two**
  such contacts to $A$ if we allow lengths up to $r$.
  Indeed among the previous $r$ labels only the first could be
  in $B$. If it is, none of the next $`r-1`$ can be in a $C$,
  so they are all in $A$ or $B$. In this case we already know
  none of those $`r-1`$ can be in $B$. Otherwise use the gaps
  in the $C$'s.

We need a consequence of the translation trace. If $x$ and
$`x+1`$ belong to the same tree of $F$, in **every** completion
the path from $x$ to $N$ starts with the first edge on the path
from $x$ to $`x+1`$. Otherwise keep the path to $N$ and maximize
the sum of all positions subject to keeping that path and $F$.
The subtree at $x$ includes $`x+1`$. No internal edge there can
slide one place right, since such a slide preserves the path if
it uses a short length. This contradicts the trace.

Consequently $B$ has **no consecutive labels**. The first label
of any run in $B$ has a contact to $A$ among the previous $r$
places, by the gaps in the $C$'s and $`0\in A`$. Attach it there
and apply the path assertion. Every $`b\in B`$ has a contact to
$A$ of length at most $r$. Use $N$ if $`b\ge N-r`$. Otherwise
$`b+1\in A`$.

Root $A$ at $N$. If $`x\in A`$ and $`x+1\notin A`$, its parent
$`u\ne N`$, if any, satisfies $`u+1\notin A`$ too. Indeed if
$`u+1\in A`$, it lies outside the subtree at $u$ by the path
assertion. Attach $`x+1`$ at $x$ and slide $xu$ one place right,
a contradiction.

### The lengths in the newly joined tree

Write $`z=\max B`$. First let $`r\ge3`$. For each length $d$
used in $B$ we claim $`z-d\in B`$. Otherwise put $`t=z-d`$.
Choose $b$ on the side of the length-$d$ cut of $B$ opposite
$z$, and attach $b$ to $A$. If $t$ lies in a $C$ we can also
attach $t$ to $A$ by a different short length. Indeed $t$ is
strictly above the lower end of the edge of length $d$ in $B$,
so $`t\ge r`$ by the predecessor restriction in $`F'`$. Also
$`t<N-r`$, giving the two contacts above. This allows a slide
to $`\{t,z\}`$, a strict increase. Counting proves the length
assertion.

This also proves that **no other label of $B$ is within $r$
of $z$**. So every $`b\in B`$ below $z$ has two contacts to
$A$ of distinct short lengths. We have $`b+1\in A`$, and if
$`b+2\notin A`$ it is in $B$, giving $`b+3\in A`$. Here
$`b+2<N-r`$ if $`b+2\in B`$ and $`b+2<z`$, by the same
length assertion.

The gaps in $B$ are greater than $`N-z`$. Apply the translation
trace on $B$ rooted at any $`b<z`$ for $`1\le h\le N-z`$.
In checking a diagonal entry we may choose a **different**
completion for each edge. A nonzero entry would put one translated
endpoint in the child subtree and the other outside. Attach $b$
to $A$ and, if the other endpoint is in a $C$, attach it to $A$
by a different length. This would realize the forbidden increase.
Thus the trace gives $`b+h\notin B`$.

### Two free lengths

For $`r=2`$ we prove the length assertion and the preliminary
gap bound for $B$ together with the spoke assertion for distance
one. Both $B$ and the single $C$ have unit contacts to $A$ at
each of their labels. For $B$ this uses the gap of at least three
in $C$ and the absence of consecutive labels in $B$. There is a
length-two contact between $A$ and $B$ by construction.

**If $A,C$ have a length-two contact**, attach $C$ there and
$B$ to $A$ by the unit edge at any desired label of $B$.
The preceding proof for $B$ works unchanged using these
attachments. In particular we have its length assertion and
the gaps greater than $`N-z`$.

Suppose a predecessor $`x\in A`$ of a label outside $A$ has
parent $`u\ne N`$. We know $`x+1\in B`$ by induction and
$`u+1\notin A`$ by the path assertion. Put $`d=|x-u|`$. Write
$P,Q$ for the sides of $`A-xu`$ containing $x,u$, respectively.
In any completion every pair of length $d$ higher than $xu$
must have both ends on the same side of its cut.

If $`u+1\in B`$, then $`z-d`$ is a label outside $B$ by its
length assertion. Keep the attachment of $C$ and put the unit
edge from $x$ or $u$ to $B$ opposite $`z-d`$. This permits the
increase to $`\{z-d,z\}`$.

Thus $`u+1\in C`$. Now $B,C$ have to be on the same side
in every completion. Each side can occur by using the unit
edge from $x$ or $u$. Consequently every length-two contact
from $B$ to $A$ goes to $Q$, and every one from $C$ goes
to $P$. Hence every unit contact from $B$ to $A$ goes to
$P$, and every one from $C$ goes to $Q$.

Consider $`x+2,u+2`$. They cannot both lie in $A$, by the
unit contacts just found, or just one in $A$, since we can put
$B,C$ on either side. So $`x+2\in C`$ and $`u+2\in B`$.
The first forces $`x+1=N-2`$ by induction. Now $`x+3=N`$
and $`u+3\in A`$ by the gaps in $C$ and no consecutive $B$.
But $`u+3\in P`$ by its length-two contact with $C$, again
giving an increase.

**If $A,C$ have no length-two contact**, each $`c\in C`$ has
$`c+2\in B`$ and, if $`c\ge2`$, also $`c-2\in B`$. Indeed
$`c=N-1`$ would force both $`c-1`$ and $`c-2`$ into $B$.
Both unit neighbors of $c$ are therefore in $A$, using the
spoke at $`c-1`$ in $`F'`$ as well. Thus all labels in
$`S=B\cup C`$ have their predecessors in $A$ and $`\max S=z`$.

Join $B,C$ by their highest length-two contact. We may attach
$S$ to $A$ by a unit edge at any label of $S$. Therefore for
each of the $`|S|-2`$ lengths $d$ internal to $B$ or $C$,
$`z-d\in S`$. Otherwise attach $S$ opposite $z$ across its
length-$d$ cut and increase to $`\{z-d,z\}`$. Similarly for
any edge of $A$ between two predecessors of $S$, its length
$d$ satisfies $`z-d\in S`$, by attaching $S$ at one or the
other predecessor. So **at most one** edge can join two such
predecessors.

If $`z=N-1`$ then $`x=N-2`$ must use that one edge to its
parent, as $x$ has no spoke. Every other predecessor has a
spoke. All lengths $`z-s`$ with $`s\in S`$ below $z$ have
now been used up. Thus if $`s,s+2\in S`$, then $`s+1=x`$,
since a spoke there would repeat $`z-s`$. Applying this to
$`c,c+2`$ and, when possible, $`c-2,c`$ forces $`c=1=N-3`$.
But at $`N=4`$ the label $`N-2`$ cannot have a parent edge
longer than two.

Thus $`z\le N-2`$. When $S$ hangs by the unit edge at a
label $`b\in B`$, its length-two edge cannot increase, since
this would need a higher contact of $C$ with $B$ or a contact
of $C$ with $A$ of length two. Apply the trace to $S$ at $b$
for $`1\le h\le N-z`$. It gives $`b+h\notin S`$. This proves
the preliminary gap bound and rules out $`c-2\in B`$, so
$`C=\{1\}`$. For a length $d$ in $B$, $`z-d`$ cannot be 1
since $`\min B>1`$. Thus $B$ has its claimed length set.

The only possible edge between predecessors in $A$ now has
length $`z-1`$, hence is $`\{0,z-1\}`$. But $`3\in B`$ and
$`z+2\in A`$. Attach $S$ at the end of this edge opposite
$`z+2`$ and slide to $`\{3,z+2\}`$. This contradiction
finishes the proof for distance one.

### A pair of shifted endpoints

Take $`r\ge3`$. We record how to use **three** short edges
of distinct lengths forming a forest with $F$ and joining
three other trees to $A$, possibly indirectly. For $`r\ge5`$
this is the [extension theorem](projection.md#prescribing-many-edges), and
for $`r=3`$ the tree is complete. For $`r=4`$ the one tree
still to be attached has a contact of the remaining length $q$
at its maximum $v$. Use $`v-q`$ if nonnegative, by the length
assertion, and otherwise use $`v+q\le7\le N`$.

Consider an edge $xu$ of $A$, with sides $P,Q$ containing
$x,u$ as above. Suppose $`x+h,u+h`$ for $`1\le h\le r`$
lie in **different** trees $S,T$ outside $A$. Then in every
completion $S,T$ are on the same side of the cut. Moreover
either side can occur, by prescribing the length-$h$ edge
at $x$ or $u$.

**Interchange.** *If $`x+k,u+k`$ are labels and*
$`h,k,|h-k|`$ *are distinct short lengths, then*
$`x+k\in T,\ u+k\in S`$.

To see this, $`u+k`$ cannot lie in a third tree outside $A$.
Otherwise take the three edges

```math
 \{x,x+h\},\qquad \{u,u+k\},\qquad \{u+k,u+h\}.
```

These separate $S,T$. Nor can $`u+k\in T`$, by the first
two edges alone. If $`u+k\in A`$, the first and third edges
force $`u+k\in P`$. Interchanging $x,u$ gives the symmetric
conclusions. We cannot have one shifted label in $A$ and the
other outside, since $S,T$ can go to either side. And if
both were in $A$, we could slide $xu$ by $k$. This proves the
interchange.

### All the predecessors

For distance $h$ from 1 to $r$ we prove that if $`x\in A`$
and $`x+h\in S`$ outside $A$, then $x$ has a spoke. For
$`r=2`$ start at $`h=2`$.

Suppose otherwise and let $u$ be the parent of $x$. Write
$`d=|x-u|`$ and $P,Q$ for the two sides as before. Every
$`x+i`$ with $`1\le i<h`$ lies in $A$ and has a spoke, by
the results for shorter distances, so lies in $Q$. If
$`u+h>N`$, the spoke at $`x+N-u`$ repeats length $d$.
If $`u+h\in A`$, for $`h=1`$ we already have a contradiction
by the path assertion. For $`h>1`$ we can put $S$ on either
side by attaching $`x+h`$ to $x$ or $`x+h-1`$. Thus
$`u+h`$ also lies outside $A$.

**The same tree.** Suppose $`u+h\in S`$ too. Put $`v=\max S`$.
Then $`t=v-d`$ is outside $S$ by its length assertion. Also

```math
 \min(x,u)+h<t<N-r .
```

The lower inequality is strict since equality would put
$t$ in $S$. We can put $S$ on either side using length $h$.
If $t$ lies outside $A$, we also attach its tree to $A$ by
a different length, as follows.

- For $`h=r`$ use the contact of length at most $`r-1`$ for
  a $C$, or $`t+1\in A`$ if $`t\in B`$.
- For $`h<r`$ we have $`r\ge3`$ and $`S=B`$, since otherwise
  $x$ has a spoke by induction in $`F'`$. Thus $t$ lies in a
  $C$ and follows a label of $B$, forcing $`t\ge r`$. Use
  the two contacts at $t$.

Choosing the side opposite $t$ permits the increase to
$`\{t,v\}`$, impossible.

**Different trees.** Write $`u+h\in T`$. For $`r=2,h=2`$
take the pair from $x$ to $`x+2`$. If $`u+1\in A`$, it
has a spoke and we may attach $T$ there by the unit edge,
separating $S,T$. Otherwise $`u+1\in S`$, since $T$ has no
consecutive labels. Then we may slide $xu$ by one, as
$`x+1\in Q`$.

Now take $`r\ge3`$. If $`h\ge3`$ apply the interchange with
$`k=1`$. It forces $`x+1\in T`$, impossible. If $`h=2`$ use
$`k=3`$, valid since $`x+2,u+2`$ are both below $N$.
Then $`x+3\in T`$ and $`u+3\in S`$. Prescribe the edges
$`\{x,x+3\}`$ and $`\{u+1,u+3\}`$. The latter connects $S$
to a different tree, since $S$ cannot contain $`u+1`$.
Indeed $`u+1\in S`$ would allow an increase by one on attaching
$S$ at $x$ by length two. Nor is $`u+1\in T`$, by the absence
of consecutive labels. The two prescribed edges therefore
extend. In this completion $`u+1`$ is on the side of $S,T$,
hence in the part containing $x$. Increasing $xu$ by one
is again possible.

Finally let $`h=1`$. Here $`S=B`$ by induction, and $T$ is
a $C$. If both $`x+3,u+3`$ are labels, the interchange with
$`k=3`$ puts $`x+3\in T`$. This forces $`x+1=N-r`$, since
$`x+1\in B`$. But now $`x+2`$ must belong to a $C$, as it
cannot be in $B$ or have a spoke in $`F'`$. This would give
$x$ a spoke by induction at distance two.

We cannot have $`u=N-2`$, since $`u+1\in T`$ requires a
spoke at $u$ in $`F'`$. It remains to handle $`x=N-2`$.
Then $B$ can attach on either side by a unit edge from
$`N-1`$ to $x$ or $N$. It suffices to join $T$ to $A$,
avoiding $B$ and length one, by at most two short edges of
different lengths.

If $`u+3\notin B`$, use the path from $`u+1`$ through
$`u+3`$ to $u$, stopping on reaching $A$. Otherwise for
$`r\ge4`$ use $`u+4`$ instead, since it is not in $B$.
These labels exist since $`x-u>r`$. For $`r=3`$ with
$`u+3\in B`$, neither $`u+2`$ nor $`u+4`$ belongs to $B$
or $T$. At least one is in $A$, by the gaps in the one other
$C$. Use the edge from $`u+1`$ to $`u+4`$, followed if
needed by the edge from there to $`u+2`$. This completes the
spoke proof.

### The extra spacing

We know $`z=\max B\le N-r`$. Otherwise $`z-1`$ cannot lie
in $A$ by the spoke assertion or in $B$ by the path assertion.
It must lie in a $C$, forcing $`N-r\in B`$ and violating the
length assertion for $B$.

Let $S$ be any tree outside $A$, $`v=\max S`$ and $`g=N-v`$.
We already have gaps greater than $g$ for $B$ and at least
$`g+r`$ for the $C$'s. In particular **all** these trees have
gaps greater than $r$. Suppose $S$ contains

```math
 b,\qquad b'=b+g+j,\qquad 1\le j\le r .
```

Put $`w=b'-j`$. Then $`w\notin S`$ and $`d=N-w=v-b`$
is used inside $S$. If $`w\in A`$, its spoke repeats $d$.
So $w$ lies in another tree $T$ outside $A$.

Take any label $a$ on the side of the length-$d$ cut in $S$
opposite $`b'`$. If $a$ has a contact to $A$ of a short
length other than $j$, use it and join $w$ to $`b'`$. Then
we can increase the length-$d$ edge to $`\{w,N\}`$.

- If $S$ is a $C$, we have $`j=r`$ and can use the contact
  of length at most $`r-1`$.
- If $`S=B`$ and $`r\ge3`$, we have already found two
  different lengths to $A$ at each label below $z$. At $z$
  itself, use $`z+1,z+2`$ if $`z<N-r`$. If $`z=N-r`$,
  use $N$ and a label of $A$ within distance $`r-1`$ of
  $z$. Such a label exists since $`[z-r+1,z+r-1]`$ contains
  at least $`r+1`$ consecutive labels if $`z\ge r-1`$,
  and otherwise we have 0. In $`r+1`$ consecutive labels
  the $r$ trees outside $A$ take at most one each.
- If $`S=B`$ and $`r=2`$, a unit contact is always available.
  For $`j=1`$ use $`a+2`$, which exists since $`z\le N-2`$.
  If $`a+2\notin A`$ then $`a+2\in T`$. Reverse the
  attachments, joining $a$ to $`a+2`$ and $`b'`$ to $A$
  by a unit edge. The same increase is possible.

This proves the gap assertion, completing the induction.

## Balancing translations in two layers

A trace argument at a local maximum rules out a descendant.
By keeping the **signs** and using two layers at a time, we
get a restriction at *every* tree in a component.

Let $U$ be a rooted tree on a subset of $`[0,N]`$, also
denoting its vertex set, and write $r$ for the root. Assume
the edge lengths are distinct. Fix $`d>0`$. Translate both
ends of one edge by $d$ or by $`-d`$. Deleting the edge
detaches a part $Y$ from the root. We distinguish two
possibilities for a translate in range.

- An *internal slide* joins $Y$ back to $`U\setminus Y`$.
- An *exit* joins $Y$ to a label outside $U$.

In a larger tree with $U$ attached only at $r$, either change
is a slide. An exit makes the branch smaller.

**Translation theorem.** *Suppose $`U\subseteq[d,N-d]`$.
If there is an internal slide by $`\pm d`$, or two comparable
vertices at distance $d$ in the ancestor order, one can reach
an exit using only translations by $`\pm d`$.*

*If $`r-d,r+d\notin U`$, we can alternate the signs. Given
any one internal slide, the search can use just the two sums
of positions at its ends, up to the exit. If instead
$`r+d\in U`$, we can use just positive steps. Likewise for
$`r-d\in U`$ and negative steps.*

Thus when an exit is impossible, even two different legal
positions for **one** edge with the others fixed cannot be
$d$ apart. The proof puts no bound on the number of steps
in the alternating case.

### Signed moves

Write $`y,z`$ for the child and parent of an edge, and $Y$
for its detached part. For $`s=\pm d`$ give the proposed
move the number

```math
 \sigma_s=1_{y+s\in Y}-1_{z+s\in Y}.
```

The number on an internal slide is $`\pm1`$ according as
the old child translates to the new child or the new parent.
It is the same on reversal. For any rooted tree the
[translation trace](#the-translation-trace) says

```math
 1_{r+s\in U}+\sum_{e\in E(U)}\sigma_s(e)=0.
```

This holds even with translates outside the label interval,
provided we use the displayed difference on **all** edges.
When all translates fit, the nonzero summands are exactly
internal slides and exits. Thus if $`r+s\in U`$ there is
always a step of this sign. Repetition must give an exit by
strict monotonicity of the sum of the positions.

Suppose henceforth $`r-d,r+d\notin U`$. If two vertices
at distance $d$ are comparable, use the trace in the
subtree at the ancestor with the sign pointing to the
descendant. It gives a step, possibly already an exit.

### Balance at each position

For any internal slide take the two layers of trees with
these sums of positions on the given vertices and lengths.
Use increasing steps from the lower layer and decreasing
steps from the upper, giving an undirected bipartite graph.
Consider the connected component of the slide. Assume there
is no exit in the indicated direction at any of its trees.
Then at every vertex the sum of signs on the incident edges
is zero.

Here is the key use of the two layers. For any length $h$
and lower position $p$, the sum of signs on **all** slides
in this component from $p$ to $`p+d`$ at $h$ is zero. In
fact sum the vertex equations with multiplier

```math
 1_{p_h\equiv p\bmod d,\ p_h>p}
```

at upper vertices and its negative at lower vertices. Only
the indicated slides remain.

We propagate from the root. Call a vertex fixed if its entire
path to the root is fixed throughout this component. We will
also maintain that its translate in the indicated direction
at each tree is outside its own subtree. Both assertions
hold at the root.

Let $z$ have these properties. A slide moving an edge to a
child of $z$ away from its current position can only have
positive sign, since the translate of $z$ misses the detached
part. This applies at **every** occurrence of this position.
The edge cannot point the other way in any of them, since
the path from $z$ to the root is fixed. The same reasoning
on reversal covers a slide into the position. Balance for
each pair of positions therefore forbids any of these slides.
All the child edges at $z$ are fixed. For each such child $y$,
its translate at each tree lies outside its subtree, since
otherwise there would be a slide or exit on $`yz`$. This
proves the induction. The resulting component has no edge,
contrary to the original slide.

### Two ends of a graceful tree

There is a version on **all** labels without the margin.
Keep only slides changing one position by 1, in two layers
of consecutive sums as above. For a tree $T$ let $`b_N(T)`$
count neighbors $u$ of $N$ such that $`u+1`$ belongs to
the branch at $u$ when rooted at $N$. Define $`b_0`$ by
reflection. Include the longest edge in both tests.

**Boundary balance.** *For each connected component in these
two layers that has at least one slide,*

```math
 \sum_{T\text{ lower}} b_N(T)
   =\sum_{T\text{ upper}} b_0(T)>0 .
```

At a lower vertex root at $N$ and use the trace for $`s=1`$.
The only out-of-range contributions sum to $`b_N(T)`$, each
nonzero one positive. Thus the incident signs sum to
$`-b_N(T)`$. At an upper vertex they sum to $`-b_0(T)`$.
The sign is independent of the root, since it tests if the
two orientations across the same cut agree. Summing over each
layer proves equality.

If both sides were zero, we have balance at each pair of
positions again. Keep the edge $`\{0,N\}`$ fixed and grow
the two rooted parts from its ends. In the lower layer,
$`b_N=0`$ implies 1 lies on the $N$ side of that edge.
In the upper layer, $`b_0=0`$ puts $`N-1`$ on the 0 side.
Thus at **both** roots the translate in the indicated
direction lies outside its own part. The same propagation
fixes every edge. At each step an out-of-range contribution
would have been counted at the boundary and is zero. This
proves strict positivity.

Every tree for $`N\ge2`$ belongs to some such nontrivial
component. Root the two parts at $`0,N`$. The unit edge is
in one part. Use the subtree at its parent and the translation
towards its child. For a positive step this subtree misses
$N$, and for a negative step it misses 0. The trace gives
a slide. Thus alternating one-place translations suffice to
reach each kind of boundary occurrence, possibly in different
trees.

### Monotone motion of the unit edge

In fact orient every negative slide upwards and every positive
slide downwards. The outdegree minus indegree is $`b_N`$ in
the lower layer and $`-b_0`$ in the upper layer.

**Directed walks.** *Every vertex and every slide of a
nontrivial two-layer component lies on a directed walk from
a lower tree with $`b_N>0`$ to an upper tree with $`b_0>0`$.
Throughout the walk $`p_1`$ is nondecreasing.*

Indeed, from any vertex the set reachable forwards has no
outgoing arc. If it missed all the indicated upper trees, the
sum of outdegrees minus indegrees there would be nonnegative.
So no arc enters it either. This contradicts strict positivity
in the component. Apply the same argument backwards and join
the walks, inserting the chosen slide if desired.

Finally a unit slide between consecutive positions has negative
sign. The common label belongs to one side of the cut and its
two immediate neighbors to the other. Thus the slide goes up.
For example, for any $j$, summing indegrees minus outdegrees
over $`p_1>j`$ counts exactly the unit slides across that
threshold. In each such component we have

```math
 \#\{\text{slides taking }p_1\text{ from }j\text{ to }j+1\}
  =\sum_{\substack{T\text{ upper}\\ p_1>j}} b_0(T)
   -\sum_{\substack{T\text{ lower}\\ p_1>j}} b_N(T).
```

### When just one label goes out of range

Suppose $U$ has largest label $x$ as root, smallest label 1,
$`x+2\le N`$ and $`x-2\in U`$. Suppose no exit is possible
even after arbitrary internal slides. Write $s$ for the parent
of 1. Then **in every reachable tree**

```math
 s-2\ \text{is a descendant of }1
```

where descendants include the vertex itself. Further, for
each child $v$ of 1, $`v-2`$ is outside its subtree.

Indeed sum the trace equations for $`+2`$ and $`-2`$
separately over all reachable trees. Internal contributions
sum to the same number by reversal. For $`+2`$ this number
is zero. For $`-2`$ the root contributes 1 at each tree.
Out-of-range terms can only come from edges at 1. Only the
parent edge there can contribute $`-1`$, and all the child
edges contribute nonnegative terms. Hence every parent edge
must contribute $`-1`$ and every child edge zero.

The [balance
checker](../../scripts/graceful-sliding/check_translation_balance.py) uses
tree determinants to check the signs on all 184,202 graceful trees with
$`2\le N\le10`$. There are 16,313 nontrivial components in pairs of layers.
The greatest distance from a vertex to the nearest occurrence of a specified
boundary type in its component is 13 slides, even with the orientation above
(reversed for the lower target). A separate test of 194,629 rooted
configurations through seven vertices finds 5,282 choices of a direction with
an internal step but no immediate exit in that direction. All have an
alternating route to one. This test even allows repeated lengths, and checks
the route directly. It uses an isolated root and all unordered lists of sizes
of chains of labels spaced by $d$. The last test checks the assertions about
the parent and children of 1 on small trees with only the two-step
translations allowed.

```sh
uv run scripts/graceful-sliding/check_translation_balance.py \
  --max-n 10 --branches 7
```

### A leaf from a margin on just one side

The following argument needs neither a gap on the left nor any
assumption on the root. It extends the argument for a
[smallest branch](extreme-spokes.md#short-edges-inside-a-smallest-branch).

**One-sided leaf theorem.** *Let $U$ be rooted at $r$ with
distinct edge lengths. Suppose $d$ occurs in $U$ and
$`\max U+d\le N`$. In at most $`2N(|U|-2)+1`$ slides,
we can exit or make the edge of length $d$ a leaf edge
$`\{y,y+d\}`$ with $`0\le y<d`$ and leaf $y$ away from $r$.*

*We may move length $d$ freely. For all other edges it suffices
to translate to the right by amounts in $`[1,d]`$.*

Cut the edge of length $d$, leaving $X$ at the root and $Y$
away from it. Stop if this edge allows an exit or if it is
already as claimed. Otherwise try one of its positions and
a permitted translation on a different edge. Each successful
round takes at most two slides and, unless we exit, increases
the sum of the other positions. This gives the bound, counting
a possible final exit as well. It remains to see why we can
always make a round if we have not stopped.

Suppose none works. Temporarily take the rightmost attachment
of $Y$. No edge can now translate right by $d$, so by the
[trace](#the-translation-trace) no vertex has its translate by
$d$ in its subtree. In particular $`r+d\notin U`$.

We claim that $`y\in Y`$ and $`y\ge d`$ imply $`y-d\in Y`$.
Otherwise $`v=y-d\in X`$, since there is no exit. Take its
parent $u$ in $X$. By the temporary attachment $`u+d`$ cannot
lie below $v$ in $X$. Now attach $Y$ at $vy$. Translating
$vu$ to $`\{y,u+d\}`$ works unless $`u+d\in Y`$. But then
we can repeat the argument with $u$ in place of $v$,
eventually contradicting $`r+d\notin U`$.

Thus $Y$ is a union of initial segments of residue classes
modulo $d$. At the last label $z$ of each we can attach by
$`\{z,z+d\}`$. With this attachment no larger label of $Y$
can be within $d$ of $z$, by the trace in $Y$. If a second
segment ends higher, it has a label in $`[z+1,z+d]`$.
Hence $Y$ is just one progression. Its tree cannot use $d$,
so it has too few distinct differences unless it is a singleton.
This proves the claim and the theorem.

In particular, if there is no exit even after arbitrary internal
slides, every edge short enough for the right margin can be
made a leaf edge in the first $`2d`$ labels. The assertion is
for one chosen length at a time.

The [local check](../../scripts/graceful-sliding/check_branch_leaf.py)
tests all 818,836 choices of a tree on two to six labels from
$`[0,8]`$ with distinct lengths, a root and a marked length.
There are 15,906 cases with no exit at the marked length and no
immediate permitted translation on another edge, where moving
the marked edge makes a translation possible. In all 8,603
cases without either option the marked edge is already the
required leaf.

```sh
uv run scripts/graceful-sliding/check_branch_leaf.py --max-label 8 --size 6
```

## A first spoke at a lexicographic minimum

Order trees by the word $`(p_N,p_{N-1},\ldots,p_1)`$,
lexicographically with the longest length first. Here the
preferred star is at 0. Call a slide sequence that ends at
a smaller word a *decrease*.

**First spoke theorem.** *If $`p_1=0`$ then the tree is the
star at 0 or has a decrease in at most
$`2\lfloor\log_2 N\rfloor+1`$ slides. In fact, if $c$ is
the first missing spoke length and $q$ is any divisor of
$c$ greater than 1, the bound can be replaced by*

```math
 \lfloor\log_2 q\rfloor + \mathrm{wt}(q),
```

*where $`\mathrm{wt}`$ counts ones in binary. In particular,
two slides suffice for even $c$.*

Thus it suffices to show that the least tree of every
component has the edge $`\{0,1\}`$. The theorem concerns
this particular representative. A decrease may lose the
unit spoke.

### A nontrivial branch takes two slides

Suppose the spokes through $m$ are present and
$`1,\ldots,m-1`$ are leaves, where $`1\le m<N`$.
If $m$ is not a leaf, we can lower a position of length
greater than $m$, after at most one slide of length $m$.
We can avoid all labels $`1,\ldots,m-1`$ throughout.

Assume otherwise. Delete $`\{0,m\}`$ to give trees $A,B$
at 0 and $m$. Ignore the earlier leaves in all tests for
new positions. Call the endpoints of length-$m$ pairs
between the trees *anchors*. We can put the deleted edge
at any such pair. In each tree take the minimal subtree
spanning its anchors, say $`H_A,H_B`$. Write $E$ for the
anchors in $B$, including $m$.

Consider every edge in $`H_B`$ and every nonspoke in
$`H_A`$. Its length $d$ exceeds $m$, since all shorter
edges are spokes. **No lower position of length $d$ can join
$A,B$.** Indeed cut the edge in its tree. We could place
the length-$m$ edge at an anchor in the part opposite the
proposed join, then slide to that join.

For each such edge we therefore have

```math
 d\in A,\qquad m+d\in B .
```

Indeed its position is at least $m$, so test position 0
and then position $m$ (which may already be the edge in
$B$). Thus each such length gives a different member
$`m+d`$ of $`E\setminus\{m\}`$.

But $`H_B`$ alone has at least $`|E|-1`$ edges. Hence
$`H_A`$ consists of spokes. For any length $d$ used in
$`H_B`$ the label $d$ is an anchor in $A$, so this forces
a second edge of length $d$, a contradiction. Consequently
$`E=\{m\}`$. If $B$ has any member above $m$, take the
largest $y$. Since $y$ has no spoke and its length has
position at least $m$, we have $`y+m\le N`$. The pair
$`\{y,y+m\}`$ then makes $y$ another anchor, impossible.

### A chain to the missing label

We may now take $`1,\ldots,c-1`$ to be leaves. Put
$`s=c/q`$. The path from $c$ to 0 includes a nonspoke of
some length $`d\ge c`$. Its position is at least $c$.
We will move it to $`\{s,s+d\}`$. The label $`s+d`$
is in range and greater than $c$. If it is on the side
of $c$ in the cut we are done.

Otherwise start at $s$ and reach $c$ by a chain in which
each step adds a previous or current term $t$. For each
step $`i\to i+t`$ slide

```math
 \{0,i\}\longrightarrow\{t,i+t\}.
```

The terms through $i$ form one branch attached by
$`\{0,i\}`$, so every step is legal. Now $s$ hangs from
$c$ and we can make the promised slide. Only shorter
lengths were changed first.

For the bound read the bits of $q$ after the leading 1,
doubling at each bit and adding $s$ for each 1. This takes
$`\lfloor\log_2 q\rfloor+\mathrm{wt}(q)-1`$ steps before
the final slide. Any shorter star addition chain for $q$
works as well, scaled by $s$.

The [checker][firstspoke] tries every divisor in the chain
case and verifies every intermediate tree through $`N=12`$.
At that order it checks 168,204 paths from 168,163 nonstar
trees. Three slides are sometimes necessary. At $`N=14`$ take

```math
 (p_1,\ldots,p_{14})=(0,0,6,0,3,0,0,0,5,0,0,0,0,0).
```

None of the 47 trees within two slides has a smaller word.
Use $`01\to12`$, $`02\to13`$, $`38\to16`$.

```sh
uv run scripts/graceful-sliding/check_first_spoke.py --max-n 12
```

[firstspoke]: ../../scripts/graceful-sliding/check_first_spoke.py

### Choosing which spoke to borrow

Suppose $c$ is the first missing spoke and **all** the labels
$`1,\ldots,c-1`$ are leaves. Let $d$ be the length of the
first edge from $c$ toward 0. Then $`d\ge c`$ and $`p_d=c`$.

**Choice lemma.** *For any $`1\le s<c`$ there is a decrease
ending with $`p_d=s`$. At the end only lengths $s,d$ may
have changed and every other label below $c$ except 0 is
still a leaf. At most $`3(c-1)`$ slides suffice, or
$`O(\log c)`$ by the bound for trees close to a star.*

Cut $`e_d`$ in thought, naming the sides $A,B$ at $0,c$.
If $`s+d\in B`$, slide directly to $`\{s,s+d\}`$.

Otherwise use just the lengths below $c$. They can slide
as in a tree on $`[0,c]`$ with $`\{0,c\}`$ present. Indeed
deleting these lengths leaves the positive labels below
$c$ isolated and all other labels together. In that smaller
tree move the complementary pair $`s,c-s`$ to the star at
$c$, leaving the other spokes at 0. This is the reverse
of [clearing one bit](near-stars.md#double-stars) by subtractive Euclid.
It costs at most three slides per subtraction, and each
subtraction decreases the sum by at least one. For
$`2s=c`$ simply slide once.
We can also use the [near-star bound](near-stars.md#trees-close-to-a-star)
on the smaller tree, since at most two edges miss 0.

Now $s$ hangs from $c$. Slide $d$ to $`\{s,s+d\}`$. For
$`2s\ne c`$ restore the spoke of length $`c-s`$, replacing
$`\{s,c\}`$ by $`\{0,c-s\}`$. This works since $s$ is now
joined to 0 through the new edge and $`c-s`$ hangs from
$c$. In either case length $s$ is the only attachment of
$B$. Put $`y=\max B`$. All lengths above $`N-c`$ had their
spokes at 0, since no lower endpoint in $`[1,c-1]`$ was
available. Thus $`y\le N-c`$ and $`\{y,y+s\}`$ is a legal
final position for $s$. This proves the lemma.

**Initial leaves.** *In any component consider the least
tree among those having the spokes $`1,\ldots,r`$ with
all $r$ outer labels leaves, assuming one exists. For
$`0\le r<N`$ this tree is the star at 0 or is missing
the spoke of length $`r+1`$.*

Indeed if this next spoke is present, the first nonleaf
among the spokes before $c$ gives a
[two-slide decrease](#a-nontrivial-branch-takes-two-slides)
preserving the initial leaves. If all are leaves use
$`s=r+1`$ in the choice lemma. In both cases it suffices
to restore the leaves at the end of the path.

At $`N=12`$ the [checker][firstspoke] tests all 65,107
choices of $s$ over 64,029 trees in the choice lemma.
On the other 104,134 nonstar trees with the unit spoke
it avoids every earlier leaf in the two-slide construction.

### The tree behind the unit edge

There is a second use for the argument, on labels with
unequal gaps.

**Star theorem.** *Suppose $N$ is the least failure of
sliding. Take the lexicographically least tree in a
component missing the star at 0. Let $B$ be the side of
its unit cut missing 0 and let $`b=\min B`$. Then
$`b\ge2`$, the unit edge is $`\{b-1,b\}`$ and the tree on
$B$ is a star at $b$, possibly just the one vertex.*

In particular, $B$ consists of $b$ and all neighbors of $b$
other than $`b-1`$. Every label in $`B\setminus\{b\}`$ is
a leaf of the whole tree.

**The distances in the branch.** The position of the
unit edge follows by minimality, and $`b\ge2`$ by the
first spoke theorem. Apply the
[predecessor theorem](#a-maximum-of-the-non-unit-positions)
after reflection. In particular all members of $B$ have
both unit neighbors outside $B$. In this proof use offsets

```math
 X=\{v-b:v\in B\}
```

within the branch. Its lengths are exactly the positive
members of $X$. Call $`\{0,d\}`$ in **offsets** a spoke.
If length $d$ in the branch is at offset $p$, we have

```math
 t\in X\quad\Longleftrightarrow\quad t+d\in X
 \qquad(0\le t\le p).
```

Indeed, for $`t<p`$ a pair touching the branch just once
would give a lower slide. First put the unit edge at a
member on the opposite side of the length-$d$ cut. For
$`t=p`$ both endpoints are in $X$.

One consequence is that replacing the members of $X$ by
their ranks starting at 0 gives a graceful tree. Translation
by $d$ takes the members through $p$ in order onto those
from $d$ through $`p+d`$. Thus the rank difference of the
edge is the rank of $d$. In general one has to check that
a slide on the ranks preserves the original length.

**The first gap.** Suppose $X$ has a least positive member
$r$. Take the longest initial list
$`0,r,2r,\ldots,jr`$ of consecutive members of $X$.
For each $`d=r,2r,\ldots,jr`$, its edge is entirely
within this list. Indeed the equivalence above forces
membership through its upper endpoint to be exactly the
multiples of $r$, by subtraction of $d$.

The $j$ edges thus make a graceful tree after scaling.
By minimality of $N$ it can slide to the star on the list.
These slides lift, keeping all other edges fixed. Every
component left by removing the $j$ edges contains exactly
one label of the list. As any change to the star would
decrease our word, all these spokes are present already.

**Earlier spokes are leaves.** Suppose $f$ is the first
positive member of $X$ without its spoke. For each
$`m\in X`$ with $`0<m<f`$, in increasing order, apply
the [two-slide argument](#a-nontrivial-branch-takes-two-slides)
within the branch. We explain the two adjustments for a
set with holes.

First, the test at position $m$ is legitimate. Every
nonspoke has position at least $m$, since the earlier
spokes have already been shown to be leaves. Thus
$`m+d\in X`$ for each nonspoke length $d$, by the
equivalence. The counting argument gives just the anchor
$m$ on its side of the cut. Second, if this side had a
larger member $y$, length $y$ would be a nonspoke, so
$`y+m\in X`$. By the single anchor this larger member
would be on the same side. Taking $y$ largest gives a
contradiction.

**Crossing a gap.** Now $`f>r`$. Let $j$ be the first
positive index with $`jr\ge f`$ or $`jr\notin X`$.
We have $`j\ge2`$. Length $f$ has position at least $f$,
so $`b+2f\le N`$. For $`jr>f`$ the equivalence for $f$
gives $`jr\notin X`$, since $`0<jr-f<r`$.

Use the chain $`r,2r,\ldots,jr`$, sliding the spoke at
each term $i$ before the last to $`\{r,i+r\}`$. If
$`jr=f`$, the [chain argument](#a-chain-to-the-missing-label)
works unchanged. The first edge from $f$ toward 0 has
length $`d\ge f`$ and position $f$, so $`r+d\in X`$.
Slide it to $`\{r,r+d\}`$, either directly or after
the chain.

Otherwise $`b+jr`$ is outside $B$. The last step of the
chain attaches all its earlier terms to the other tree
of the unit cut. The remaining branch still contains
$`r+f`$, by the equivalence for $f$. Place the unit edge
at a remaining member opposite $`r+f`$ across the
length-$f$ cut, using a unit neighbor outside the original
$B$. Slide length $f$ to $`\{r,r+f\}`$ in offsets. This
strictly lowers its position, with all preliminary changes
at shorter lengths. This final contradiction proves the
star theorem.

The [gap checker][gapstar] contracts the outside tree to
one vertex. It takes every set $`X`$ containing 0 with
$`\max X\le19`$ and every nonstar on it with the stated
lengths, translation equivalence and initial list of
spokes. One can scale all offsets to leave room for unit
contacts. This checks the last two steps on 109,653 trees,
including all the slides that attach a chain across a hole.

```sh
uv run scripts/graceful-sliding/check_gap_star.py --max-span 19
```

[gapstar]: ../../scripts/graceful-sliding/check_gap_star.py

## Many short leaves or a short star

Fix a slide component $C$ missing the star. Let $`r+1`$ be the least number of
free lengths at which some prefix has completions in and out of $C$, as in the
[first obstruction
argument](first-obstruction.md#a-sublinear-bound-on-the-first-obstruction). In
particular $`N\ge2r+2`$ and for a prefix $F$ above $r$ meeting $C$ we can
choose its short edges afresh after each change of prefix within $C$.

**Dichotomy.** *For $`r\ge150`$, put $`b=\lceil r/5\rceil-1`$.
Some tree in $C$ has the lengths $`1,\ldots,b`$ all on leaf
edges, or some tree in $C$ has these lengths forming a star on
$`b+1`$ consecutive labels.*

The sparse case gives more. In $C$ maximize the sum of positions
above $r$. Take the corresponding prefix $F$ and write $A$ for
its tree at $N$. Put

```math
 s=\max_{|I|=r}|I\setminus A| ,
```

where $I$ runs over intervals. By the [prefix maximum
theorem](#several-free-lengths) the labels outside $A$ in such an interval
belong to distinct trees. If $`s\ge30`$, the [packing
theorem](first-obstruction.md#packing-the-symbols-into-consecutive-labels)
gives a star on $s$ consecutive labels.

**Sparse case.** *Any set of at most $`r-4s-1`$ short lengths
can occur simultaneously on leaf edges in a tree of $C$.* With
packing this gives the dichotomy. In fact we find **one** prefix
in $C$ with at least $`r-3s-1`$ singleton trees in $`[r,N-r]`$
that works for every such request.

There are also many spokes at the initial maximum. In the list
of maxima of the $r$ trees outside $A$, at least $`r-s`$ are
at least $r$. Choose the largest, delete it and the next
$`r-1`$ places below it from consideration and repeat. Each
choice accounts for at most $s$ maxima and gives at least
$`r-s`$ spokes, by looking at the preceding $r$ labels. These
sets of spokes are disjoint. Thus $N$ has degree at least
$`(r-s)\lceil(r-s)/s\rceil`$.

### Isolating a label by two changes

Assume $`r>4s+1`$. Choose any $`L=r-3s-1`$ trees outside
$A$ wholly in $`[r,N-r]`$, possible since at most $`2s`$
meet the two omitted end intervals. We will isolate one label
in each chosen tree. The operation on a nonsingleton $S$
moves **all its other labels** into $A$ without affecting
any other outside tree. It costs just one of the original
spokes. In this argument $A$ keeps its name as it grows.

Let $`z=\max S`$, $`g=N-z`$ and choose any leaf $l$ of $S$
other than its minimum. Write $c$ for its neighbor. We will
replace one spoke $`\{x,N\}`$ and the edge $lc$. Take

```math
 1\le j\le r,\qquad x=l-j,\qquad y=c-j,\qquad k=N-x .
```

We need $x,y$ to have retained their original spokes. We also
need a length-$k$ contact $vw$ with $`v\in S\setminus\{l\}`$
and $`w\in A`$. Use

```math
 (v,w)=
 \begin{cases}
 (z,l-g-j) & l<z,\\[3pt]
 (c,c+g+j) & l=z.
 \end{cases}
```

Both formulas stay in range by the gaps in $S$, which are at
least $`g+r+1`$. Each of $`x,y,w`$ misses the original root
tree for at most $s$ choices of $j$. The ranges for $x,y$
are disjoint, so each previously spent spoke costs at most
**one** further choice. Thus we still have at least
$`r-3s-(L-1)=2`$ choices.

Cut $`\{x,N\}`$ in thought. It separates $x$ from $y$, since
$y$ has its own spoke. Attach $l$ by a short edge on the side
opposite $w$. We can use $x$ or the label $`x'`$ from a second
choice of $j$, since $`x'`$ has its own spoke too. Complete
arbitrarily by the [extension theorem](projection.md#prescribing-many-edges).
Now make the slides

```math
 \{x,N\}\ \longrightarrow\ vw,\qquad
 lc\ \longrightarrow\ xy .
```

The first crosses the spoke cut. After it, the path from $x$
to $y$ uses $lc$ because the two attachments of $S$ are at
$l$ and $v$. On deleting the short lengths, $xy$ has rejoined
the parts of $A$ and $vw$ has attached $`S-l`$. This proves
the claim. The cost counts changes to the prefix. Rearranging
the short positions between operations only uses membership
in $C$, with no bound here on the number of slides.

### Completing with prescribed leaves

Write $X$ for the $L$ isolated labels. For any other outside
tree choose one representative. From each representative use
one fixed direction in which all $r$ short steps are possible.
At most $s$ of those steps miss $A$. Thus we can attach all
$`r-L`$ such trees directly to $A$ with distinct lengths,
avoiding any requested set of at most $`L-s`$ lengths.
Indeed there are at least $`s+1`$ choices even at the last
representative before checking the endpoint.

Use the remaining $L$ lengths at $X$, in increasing order of
**labels**. At a label $x$ choose any remaining length $h$
with $`x+h\notin X`$. Only larger labels of $X$ can rule out
a choice, and there are fewer of them than lengths. This proves
the sparse case.

We can also specify which leaves to use. Prescribe edges at $k$
distinct labels of $X$ to labels outside $X$, using distinct
short lengths, where $`2k\le L-s`$. We can realize these edges
with those $k$ labels leaves. Again attach the other outside
trees directly to $A$, avoiding these $k$ lengths. On the
remaining $`L-k`$ labels of $X$ match the remaining lengths,
allowing $h$ at $x$ if $`x+h`$ avoids the $k$ prescribed
labels. A row forbids at most $s$ columns and a column at most
$k$ rows. Hall's condition holds since $`L-k\ge s+k`$. A
nonempty set of at most $`L-k-s`$ rows sees at least that
many columns and any larger set sees all columns. The matching
works since following these new edges strictly increases the
label until leaving $X$. On adding the prescribed edges last
we get the desired leaves.

The [exchange check](#testing-the-two-changes) exercises both
locations of $w$ relative to the spoke cut.

## Simultaneous short leaves

Keep $C,r,F,A$ from the [dichotomy](#many-short-leaves-or-a-short-star).
Thus $C$ misses the star, $`r+1`$ is the first number of free
lengths that can give two different answers to membership
in $C$ over one prefix, and $F$ maximizes the sum of the
positions above $r$ in $C$. Here is a stronger result which
also works when the outside labels are crowded together.

**Short leaf theorem.** *For $`r\ge14`$ there is one prefix
for $C$ above $r$ with a set $X$ of $r$ singleton trees.
It has both of the following properties.*

- *Some completion has all $r$ short lengths on leaf edges.*
- *For $`2k\le r-1`$, prescribe edges from any $k$ labels
  in $X$ to any labels outside those $k$, using distinct short
  lengths. There is a completion with the prescribed edges and
  those $k$ leaves.*

A short length is one of $`1,\ldots,r`$. In particular
**each** short length can occur at **each** leaf label in $X$,
with either choice of neighbor in range. We need at most
two changes of long edges per singleton created, with one
extra change allowed in total. As before there is no bound
here on the paths between completions.

### Separation at a maximum

Call a tree of $F$ other than $A$ an outside tree. Call one
with at least two labels nontrivial. Write $`z_S=\max S`$ and
$`g_S=N-z_S`$ for an outside tree $S$. We use all three conclusions
of the [prefix maximum theorem](#several-free-lengths).

We can attach any specified label in an outside tree to $A$
by at most two short edges. We can avoid three short lengths
and three other outside trees. Indeed look in one direction
for $r$ steps, possible since $`N\ge2r+2`$. Some label there
belongs to $A$ by the gaps. If no direct contact works, choose
such a label and try to reach it in two steps via one of the
$r$ places. At most three choices fail the first distance,
including all labels of $A$. At most six fail the second,
one is the midpoint, and at most three belong to excluded trees.
Thus we can use a fresh outside tree as intermediate.

**Separation rule.** *All labels of all nontrivial outside
trees, taken together, are more than $r$ apart. Moreover
the next $r$ places after each such label, as far as they
exist, all belong to $A$.*

Suppose a nontrivial $S$ has a short contact to another
outside tree $T$. For any length $d$ used in $S$, no higher
pair of that length can run from $T$ to a label outside
$`S\cup T`$. Indeed attach $T$ by the contact to one side
of the length-$d$ cut of $S$. Attach the other side to $A$,
avoiding $T$ and the outside tree of the other end of the
pair, if any. Attach that tree to $A$ too, avoiding $S,T$
and the first intermediate. At each step avoid the short
lengths used so far. At most five short edges have been
prescribed, forming a forest with $F$. They
[extend](projection.md#prescribing-many-edges) and allow the higher slide.

In particular $`z_S<z_T`$ is impossible. Take any such $d$
and use the pair

```math
 \{z_T-d,z_T\}.
```

It is higher than the present position. Moreover $`z_T-d`$
is outside $T$, since otherwise $T$ uses length $d$. It
is also outside $S$, since $`z_S-d\in S`$ and the shift
$`z_T-z_S`$ is at most $`g_S`$. This proves separation for
two nontrivial trees by taking the one with smaller maximum
first. Within one tree it follows from the gaps.

It remains to rule out a singleton $`u+h`$ following
$`u\in S`$, with $`1\le h\le r`$. We now know $`u+h<z_S`$.
Use $`d=z_S-u`$. If $`h\le g_S`$, the pair joining the
singleton to $`z_S+h`$ is a forbidden higher pair. Otherwise
$`u+g_S`$ is within $r$ before the singleton. It cannot be in
$A$, since its spoke would repeat $d$. But then its tree
has a short contact to $S$ at $u$, and the forbidden higher
pair is $`\{u+g_S,N\}`$. This proves the rule.

### Sharing the spokes

First process all nontrivial outside trees $S$ except for a
possible pair with minimum below $r$. Put $`z=\max S`$ and
$`g=N-z`$. Choose a leaf $l$ other than the minimum $a$,
with neighbor $`c\ge r`$.

Such a leaf always exists. If $`a<r`$, every other label of
$S$ exceeds $r$, so we need only rule out a star centered
at $a$ on at least three labels. In such a star the lengths
$`z-s`$ and $`s-a`$ for any $`a<s<z`$ in $S$ are both used,
possibly equal. Take the smaller $d$. The leaf $`a+d`$ can
reach $`a+2d\le z`$ by a length-$d$ pair. If the new label
is in $S$, this is a higher slide. Otherwise attach $a$ and,
if necessary, the tree of the new label to $A$ by disjoint
short paths as above, again allowing the slide.

Put $`d=|l-c|`$. We use the
[two changes](#isolating-a-label-by-two-changes) with

```math
 1\le j\le r,\qquad x=l-j,\qquad y=c-j,\qquad k=N-x .
```

We want $x,y$ with original spokes and a length-$k$ contact
$vw$ from $`S-l`$ to $A$. We can make all our choices in the
original prefix. Only singletons can block spokes in the $r$
places before $l$ or $c$, by separation and the predecessor
assertion. The preceding intervals of all the labels in
nontrivial outside trees are disjoint. Therefore no spent
spoke interferes with another exchange and $A$ only grows.

We need a way to attach $l$ on either side of the cut of
the spoke at $x$. We can use $x$ itself or any second spoke
in the preceding $r$ places. If no second spoke is available,
all $`r-1`$ other outside trees were singletons in these places.
Then $`l-r-1`$ exists by the gap below $l$, belongs to $A$,
and has a spoke since it precedes one of the singletons.
Reach it from $l$ through any one of these singletons except
a possible midpoint. These two distinct short lengths work
just as well for the exchange. After removing all short edges
the intermediate label is again a singleton.

**If $`c<l`$**, take $`v=c`$ and

```math
 w=c+k=b+g+j,\qquad b=z-d .
```

We have $`b\in S`$ and $w$ lies strictly between $b$ and
the next label of $S$ by the gaps. Each other outside tree
rules out at most one index $j$ at $w$. Only a singleton
can also block $x$ or $y$. The ranges for $x,y$ are disjoint
and $`w>c`$. We claim that a singleton at $w$ blocking $x$
must block the **same** index.

Indeed suppose $`w=l-h`$ with $`1\le h\le r`$ and $`h\ne j`$.
Then $`p=b+g=N-d`$ precedes the singleton by $j$ places.
It is outside $A$ since its spoke would repeat $d$. It is
outside $S$ by the gaps. Take the two short edges from $p$
through $w$ to $l$. Attach $c$ to $A$ by the short path above,
avoiding those two trees and lengths. These prescriptions
extend and allow the length-$d$ edge to increase to
$`\{p,N\}`$, a contradiction. Thus at most $`r-1`$ indices
are lost.

**If $`l<c`$**, take $`v=z`$ and

```math
 w=z-k=l-g-j,\qquad j>\max(0,r-g).
```

The label $w$ lies strictly between $l$ and its predecessor
in $S$. Now the three ranges for $`x,y,w`$ are disjoint, since
$`w<l-r`$. Each other outside tree again costs at most one
index. If $`g<r`$, the $`r-g`$ places from $`N-r`$ through
$`z-1`$ are all singletons. Indeed they cannot have spokes
although they precede $z$, and we have separation. They miss
all three ranges by the restriction on $j$. So at least one
index works in this case too.

### A pair near zero

At most one pair $`S=\{a,z\}`$ remains, with $`a<r`$ and
$`a<z`$. It has not changed. Apart from this pair all trees
outside the current $A$ are singletons. Write

```math
 d=z-a,\qquad x=d,\qquad k=N-x,\qquad w=a+k .
```

These are the same formulas with $`l=z,c=a,j=a`$, so
$`y=0`$ and $`a<k<w<z`$. The last inequality follows from
$`d\ge N-z+r+1`$.

If $x$ is a singleton, attach it at $z$ by length $a$ and
attach $a$ to $A$ by a different short length, stepping
right. Slide $`az`$ to $`\{0,x\}`$. This absorbs $x$ and
leaves both $a,z$ singletons on removing the short edges.

Otherwise $x$ has its original spoke, since it precedes $z$
and no other nontrivial tree could meet these $r$ places.
If $`w\in A`$, use the two changes with the choice of attachment
just proved.

Finally suppose $w$ is a singleton. Then $k$ is another
singleton. Indeed $w$ was outside the original root tree, and
$k$ preceded it by $a$ places. Its spoke would repeat $d$,
and by separation it could not be in a nontrivial outside tree.
As $`k<z-r`$, we have at least two spokes in the $r$ places
before $z$.

Cut $`xN`$ in thought. Attach $w$ to $A$ by a short path
avoiding $S$ and reserving both lengths from $z$ to $x$ and
to a second such spoke. This uses the same short path argument
as before, since the remaining outside trees still have gaps
greater than $r$. Attach $z$ on the side opposite the attachment
of $w$. Complete and slide

```math
 \{x,N\}\longrightarrow aw,\qquad
 az\longrightarrow\{0,x\}.
```

The second slide works since the path from $x$ to 0 uses
$az$. The long edges now leave $z$ isolated and $`\{a,w\}`$
as the only nontrivial outside tree. Attach $k$ to $w$ by
length $a$ and $a$ to $A$ by another short length stepping
right. Slide $aw$ to $`\{0,k\}`$. This leaves $a,w$ isolated
and absorbs $k$, as required.

Thus the new prefix has exactly $r$ singleton labels $X$,
all outside the original root tree.

### A gap in the singleton labels

**Claim.** *Some $r$ consecutive labels miss $X$.*

If $F$ had a nontrivial outside tree, take the $r$ places
after its minimum. They belonged to $A$ by separation and
remain there. Suppose then that every outside tree was a
singleton from the start. Assume for a contradiction that
every $r$ consecutive places meet $X$. Write $`M=\max X`$,
so $`M>N-r`$. Each label of $A$ below $M$ has a spoke by the
predecessor assertion. In particular $`[N-r,M]\subseteq X`$.

There is an $`x\in X`$ below $`N-r`$ by the first $r$ labels.
Take the largest such $x$, so $`t=N-r-x\le r`$. The edge of
length $`d=N-x`$ cannot be a spoke. Both ends are in $A$,
so its upper end $y$ must exceed $M$ or both ends would have
spokes. Its lower end is below $x$ and has a spoke.

We can attach $x$ to $y$ through a singleton in $`[N-r,M]`$
by two distinct short lengths. First try $`N-r`$. If the
distances agree then $`t=y-(N-r)<r`$, and $`N-r+1`$ works.
This prescription extends. The path from $x$ to $N$ now uses
the length-$d$ edge, so we can increase it to $`\{x,N\}`$,
a contradiction. This proves the claim.

### Completing on either side of the gap

Point the labels of $X$ toward the gap, rightward on the left
and leftward on the right. All $r$ steps in the indicated
direction exist, and none go across the gap. Starting farthest
from the gap, at each label choose a remaining length that
misses all labels in $X$. Only unprocessed labels can forbid
a step, and there are fewer of them than remaining lengths.
Thus all $r$ edges go on leaves.

For the second assertion let $Y$ be the $k$ prescribed labels.
Match the other $`n=r-k>k`$ singleton labels to the remaining
$n$ lengths, allowing any step in the indicated direction
that avoids $Y$. If Hall's condition fails, there are nonempty
sets $B$ of labels and $D$ of lengths with $`|B|+|D|>n`$ for
which all these steps hit $Y$.

On the left of the gap the targets are $`B_++D`$, where
$`B_+`$ is the part of $B$ on that side. If nonempty there
are at least $`|B_+|+|D|-1`$ different targets by increasing
the first summand and then the second. On the right use
the same bound for differences. Since the target sets are
disjoint, $Y$ has at least $`|B|+|D|-1\ge n`$ labels,
impossible. The matching gives no cycle since each step moves
closer to the gap until leaving $X$. Adding the prescribed
edges last proves the theorem.

The [finite check](#testing-the-two-changes) includes all
three cases of the pair near zero.

## Computational checks

### Testing maxima of long positions

The [checker][maxima] tests the
[prefix maximum theorem](#several-free-lengths) on every
prefix admitting no increasing slide of a long edge in **any**
completion. It adds edges in decreasing order of length, storing
the lengths on each tree path as bits. As soon as a higher pair
of a long length is joined by a path using that length, every
completion admits an increase. We may prune at once since
descending lengths always finishes the forest.

All three tests pass for every $`1\le r<N`$ through $`N=16`$.
Here are some counts at $`N=16`$. The last column counts maxima
where at least one tree outside the tree of $N$ has two or more
labels.

| Free lengths | Maxima | With a nonsingleton |
| ---: | ---: | ---: |
| 1 | 4,700,891 | 39,769 |
| 2 | 182,872 | 442 |
| 3 | 6,210 | 1 |
| 4 | 312 | 0 |

```sh
cd scripts/graceful-sliding
clang++ -std=c++20 -O3 check_maxima.cpp -o /tmp/maxima
/tmp/maxima 2 16
```

### Testing the two changes

The [leaf exchange checker][exleaves] constructs maxima with
outside trees of two and three labels. It certifies maximality
by cuts. Each long edge away from its spoke either uses the
largest label of an outside tree with no higher pair meeting
that tree or any outside tree reachable from it by short
edges among outside trees, or detaches a single label at which no short edge
can leave the root tree and no higher pair can meet it.

The checker runs the [two changes](#isolating-a-label-by-two-changes)
on full trees, checking acyclicity after each slide and comparing
the resulting partition with the predicted one. The examples
include both choices for the label $v$ and both locations of
$w$ relative to the spoke cut. With $`s=1`$ it tests every
request for $`r-5`$ leaf lengths at $`r=6,8,10,12`$ and 50
sampled requests each at $`r=20,50`$. All 83 exchanges and
1,206 completions pass. These are local tests. They do not
assume or exhibit a component missing the star.

The [second checker][simultaneous] uses $`N=2000`$ with
$`r=14,15,20`$. It runs each of the three exchanges for a
[pair near zero](#a-pair-near-zero), including the move of
the length-$k$ edge a second time. A fourth case puts all
$`r-1`$ singletons just before $z$, testing the alternative
two-edge attachment when only one nearby spoke remains.
In each case the checker tests the resulting all-leaf
completion, every one-leaf request with a neighbor in range,
and 50 sampled requests at $`k=\lfloor(r-1)/2\rfloor`$
leaves. All 12 all-leaf completions and 7,076 prescribed
requests pass.

```sh
uv run scripts/graceful-sliding/check_prefix_leaves.py
uv run scripts/graceful-sliding/check_simultaneous.py
```

[exleaves]: ../../scripts/graceful-sliding/check_prefix_leaves.py
[maxima]: ../../scripts/graceful-sliding/check_maxima.cpp
[simultaneous]: ../../scripts/graceful-sliding/check_simultaneous.py
