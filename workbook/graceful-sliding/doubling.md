# Doubling

- [Overview](#overview)
- [Graceful labelings by doubling](#graceful-labelings-by-doubling)
- [A reflected doubling on 22 vertices](#a-reflected-doubling-on-22-vertices)
- [Why direct projection fails](#why-direct-projection-fails)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

A construction of graceful labelings by doubling the labels of a smaller core,
and the corresponding reduction of the slide problem. Some components
contain no doubled tree.

The [reflected projection](#a-reflected-doubling-on-22-vertices) of
[[27, §5]][ref] works on an example where doubling fails. A single
11-vertex tree has all three of its order classes lift to the 22-vertex
tree. For this choice of smaller tree, direct projection cannot do this.

## Graceful labelings by doubling

The source's earlier project studied the existence of graceful labelings for
trees of maximum degree three. One reusable construction uses a graceful
core and places the remaining vertices as leaves. Double the labels of the
core. If it has $`\lceil n/2\rceil`$ vertices, its labels now occupy all the
even positions in $`[0,n-1]`$ and its edge lengths are all the even lengths.

If $`w_i`$ leaves are to be attached at the core label $`2i`$, make $`w_i`$
slots at that position. Assign the odd labels to the slots bijectively so
that the absolute differences are precisely the odd lengths. This exact
matching formulation retains the multiplicities $`w_i`$ and allows the
same matching to be used for every graceful core with the prescribed slots.
The source obtains a recursion for complete binary trees, yielding
graceful labelings with every internal vertex even. It uses a fixed pattern
of defects around the middle and a finite set of matching certificates
[[4, T20 and T24–T32]][ref].

With only [two parents](../graceful-leaf-extensions.md#two-parents) one
can find every feasible split in linear time. For general sets of missing
labels the [prescribed matching
problem](../graceful-leaf-extensions.md#one-interval-of-missing-labels)
can already be NP-complete on stars. That construction uses an interval
of missing labels and does not settle the case of the odd labels here.

The slide problem has a halving reduction using the same construction. In a
doubled tree on $`[0,N]`$, every edge of even length joins even labels, and
every odd label is a leaf. If the slide graph on the even labels, rescaled
by two, is connected, all doubled trees are in one slide component. The
source moves between the matchings by temporarily sliding one even edge onto
two odd labels, exchanging their odd lengths and restoring the even edge.
A strategy that never increases the number of even lengths on odd labels
has dead ends already at 10 vertices. [[5, Propositions 12.39–12.40]][ref]

Even unrestricted slides cannot reach a doubled tree in the
[component on 53 vertices](counterexample.md#other-obstructions).
Its edge of length 2 is always $`\{49,51\}`$.

Doubling can fail for a full unrooted binary tree, in which each nonleaf has
degree three. A 22-vertex example is obtained from a path on three
vertices by subdividing each path edge once, adding a leaf at each subdivision
vertex, and attaching a cherry for each unused incidence at an original path
vertex. Here a cherry consists of a new neighbor and its two leaf children.
The source independently rechecked the obstruction to doubling this tree.
It also records an infinite family extending the example [[7]][ref].
For another positive result on the earlier problem, the source has a separate
Lean formalization for subcubic lobsters, using a finite certificate for the
spine language [[8]][ref].

## A reflected doubling on 22 vertices

Here is a less restrictive proposal for an induction on order
[[27, §5]][ref]. For a tree $`T`$ of order $`2h`$, seek a tree $`J`$ of
order $`h`$ such that **every** graceful order of $`J`$, up to
complementation, lifts to $`T`$. In a lift, project all the even-length
edges of the gracefully labeled $`T`$ onto the given labeled $`J`$.
Each edge can lie on either parity class. Use one of these projections.

- **Direct.** Both $`2i`$ and $`2i+1`$ project to $`i`$.
- **Reflected.** $`2i`$ projects to $`i`$ and $`2i+1`$ to $`h-1-i`$.

Either convention halves the even lengths. The odd lengths must all
occur but need not come from a matching. With a perfect matching the
[strongly graceful construction][bh] gives a reflected lift of every
order of the contracted tree. The 22-vertex example has no perfect
matching, since two sibling leaves cannot both be matched.

**Theorem.** *The 22-vertex tree above admits a reflected lift of every
order class of the tree $`J`$ consisting of two four-leaf stars with a
two-edge path between their centers. Direct projection fails for one
of those classes, even with both parity classes available.*

### Three orders suffice

More generally take two stars with $`s\ge2`$ leaves each. Write $`A,c,B`$
for the path between the centers and $`m=2s+2`$. Every edge meets $`A`$
or $`B`$. By the longest edge, complementing and interchanging stars
as necessary, put $`A=0`$. Write $`B=b`$, and let $`R`$ be the labels
of the leaves at $`B`$.

Cancel the lengths used at 0. The map $`x\mapsto |x-b|`$ is a bijection

```math
R\cup\{c\}\longrightarrow R\cup\{b\}.
```

Follow $`c`$ until reaching $`b`$. This must happen by injectivity
since $`c`$ has no predecessor. Below $`b`$ the map stays below $`b`$,
so $`c=qb`$ for $`q\ge2`$, with $`2b,\ldots,(q-1)b`$ in $`R`$.
The other $`s+2-q`$ entries are in cycles below $`b`$. Hence

```math
s+3-q\le b,\qquad qb\le2s+2,\qquad (q-2)(q-s-1)\ge0.
```

Together with $`q\le s+2`$, these force the following three cases.

| $`q`$ | $`b`$ | $`c`$ | $`R`$ |
| ---: | ---: | ---: | :--- |
| $`2`$ | $`s+1`$ | $`2s+2`$ | $`[1,s]`$ |
| $`s+1`$ | $`2`$ | $`2s+2`$ | $`\{1\}\cup\{4,6,\ldots,2s\}`$ |
| $`s+2`$ | $`1`$ | $`s+2`$ | $`[2,s+1]`$ |

Each row does give the bijection. For $`s=4`$ the values of $`b`$ are
$`5,2,1`$. The argument uses the same orbit as the six-vertex example
in [[28, p. 2]][ref].

### The lifts

Call the path of five vertices of the target $`P,Q,R,S,T`$, using
$`R`$ now as a vertex. In each group of three labels the first labels
the root of a cherry, adjacent to the indicated vertex of the path.
The other two label its leaves. The single entries at $`Q,S`$ are their
extra leaves.

```text
b  P  Q  R  S  T     P         P      Q     R      S     T         T
1  0 21 16  3 13  19  8 10  20  2  5  4  18 12 14 11   1 15 17   6  7  9
5  0 10 12 11  3  20  6  8  21  2  4 14   1 17 19  5  16  7  9  18 13 15
2  2  9 18  5 21  13 10 14  20  3  6  4  16  8 12 17   0 15 19   1  7 11
```

Each row after $`b`$ uses $`0,\ldots,21`$ once and gives differences
$`1,\ldots,21`$. To compare directly with the smaller table, complement
the reflected projection, sending $`2i`$ to $`10-i`$ and $`2i+1`$ to
$`i`$. The ten even edges project to the edges given by that row of the
smaller table. For instance in the first row the edge $`0,20`$ goes
to $`10,0`$, and the edge $`3,13`$ goes to $`1,6`$. This proves the
positive assertion.

## Why direct projection fails

Take the smaller order with $`b=1`$. Complementing all 22 labels
complements its direct projection, so we need only rule out this one
representative. Its two centers have labels 0 and 1 and their common
neighbor has label 6.

The target has a bipartition $`X,Y`$. Put $`P,R,T`$ and all twelve
leaves in $`X`$. The seven vertices of $`Y`$ all have degree three,
each adjacent to at least one of $`P,R,T`$. Call these three vertices
the hubs. Every internal vertex has degree three.

**The first four labels.** In a direct lift, the ten even edges all
have exactly one end in $`\{0,1,2,3\}`$. Each pair $`0,1`$ and $`2,3`$
takes five such edges, so its members are internal and have just one
incidence with an odd edge in total. Length 21 uses $`0,21`$. Length 19
is now forced at $`2,21`$, and length 17 at $`4,21`$. Thus 0 and 2
have two even edges each, and 1 and 3 have three each.

There are exactly four even-labeled internal vertices. Indeed the
degree sum on even labels is $`2\cdot4+11`$, from the four even edges
on even labels and the eleven odd edges. Subtract 11 and divide by two.

**Which side.** If 21 were in $`Y`$, then 0 and 2 would be hubs. Their
four further neighbors would all be even and internal, distinct since
we have a tree. This exceeds four even internal vertices. Thus 21 is a
hub, and $`0,2,4`$ belong to $`Y`$.

Also 1 and 3 belong to $`Y`$. Of the six odd internal labels, three are
$`1,3,21`$. If 1 or 3 were a hub, its three neighbors would use all
three remaining odd internal labels, all in $`Y`$. The other of 1 and 3
cannot also be a hub since they would share three neighbors. It cannot
belong to $`Y`$ either, since it needs an odd hub as neighbor, 21 is
full, and the smaller centers are nonadjacent.

The fourth even internal label must be a hub. Otherwise all hubs would
be odd, and some odd member of $`Y`$ besides 1 and 3 would have to
meet one of them by an even edge. This is impossible since every even
edge meets the first four labels, all in $`Y`$.

**Finishing the count.** Now 1 and 3 must both meet the one odd hub
other than 21, necessarily 13 since the common neighbor projects to 6.
The third neighbor of 13 must be 4. Indeed 1 and 3 account for all
possible even edges at 13, and 0 and 2 have used their odd edges.
The edge $`4,13`$ uses length 9.

The smaller edge $`1,2`$ must lift to $`3,5`$ since 2 and 4 both belong
to $`Y`$. The edge $`0,10`$ must lift to $`0,20`$ since 21 is full.
So 5 and 20 are in $`X`$. Length 15 can only be $`4,19`$, since the
other possibilities meet a full vertex or join 5 to 20. Thus 19 too
is in $`X`$. The three even edges at 1 must now go to $`13,15,17`$.

Only two members of $`Y`$ remain, both among $`7,9,11`$. They supply all
remaining odd lengths and must meet the even hub, since they have no
even edges. Length 13 forces $`7,20`$, so 20 is that hub. The second
parent cannot be 11 since length 9 is used, leaving 9. The two edges
to 20 use lengths 13 and 11.

The remaining four lengths $`1,3,5,7`$ must go from 7 and 9 to four
even leaves. The smaller edges $`1,3`$ and $`1,4`$ force $`2,6`$ and
$`2,8`$ since 7 and 9 are in $`Y`$. Thus 2 is full and $`1,5`$ lifts
to $`3,11`$. The four leaves are $`10,12,14,16`$. Their lengths sum to

```math
10+12+14+16-2(7+9)=20>1+3+5+7.
```

This contradiction finishes the proof. $`\square`$

## Computational checks

The [checker][check] reads the table above. It checks the gracefulness
of each row and the projection of each even edge, and independently
finds the three smaller orders by choosing the labels at the stars.
It does not search for a labeling of the 22-vertex tree.

```sh
uv run scripts/graceful-sliding/check_reflected_doubling.py
```

[bh]: ../labeling-conjectures.md#an-equivalent-form
[check]: ../../scripts/graceful-sliding/check_reflected_doubling.py
[ref]: references.md
