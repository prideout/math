# Bands of edge midpoints

- [Overview](#overview)
- [A band of edge midpoints](#a-band-of-edge-midpoints)
  - [Moving the edges in pairs](#moving-the-edges-in-pairs)
  - [Isolated trees](#isolated-trees)
  - [The boundary of a prefix](#the-boundary-of-a-prefix)
  - [A fixed tree in the middle](#a-fixed-tree-in-the-middle)
  - [Extending the base tests](#extending-the-base-tests)
  - [A six-tree component](#a-six-tree-component)
  - [One component besides the isolated
    trees](#one-component-besides-the-isolated-trees)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

If all edge midpoints are within one unit of $`N/2`$ to begin with, we can
[reach a staircase](#a-band-of-edge-midpoints) without leaving that band. With
radius $`3/2`$ there are [isolated trees](#isolated-trees) at infinitely many
orders. An extra half-unit suffices for all trees starting in the band of
radius $`3/2`$ or 2. Starting at radius $`5/2`$, an extra unit suffices and
[can be necessary](#a-six-tree-component).

**Builds on** [reflections](reflections.md#reflecting-individual-edges) and
[staircases](staircases.md#staircases-and-token-classes).

## A band of edge midpoints

Write $`W_h`$ for the trees satisfying

```math
 |2p_d+d-N|\le h\qquad(1\le d\le N),
```

with all slides that stay in this set. Thus every edge midpoint
lies within $`h/2`$ of $`N/2`$. The trees of $`W_1`$ have maximum
depth in every length.

**Band theorem.** *Both $`W_1`$ and $`W_2`$ are connected,
with diameter at most $`4N`$. For $`h=3,4`$, all of $`W_h`$
belongs to one component of $`W_{h+1}`$. In $`W_3`$ itself,
all [nonisolated trees](#one-component-besides-the-isolated-trees)
lie in one component. The extra room is necessary at $`h=3`$
for infinitely many $`N`$. All of $`W_5`$ belongs to one
component of $`W_7`$, and $`W_6`$ can be insufficient.*

All these paths reach the component of the stars in
$`\mathcal S_N`$, since $`W_1`$ contains a
[staircase](staircases.md#staircases-and-token-classes).

### Moving the edges in pairs

Call the label pair $`L_i=i,R_i=N-i`$ layer $`i`$,
with a single label if $`2i=N`$. Let $`a_i,b_i`$ be
the edges of lengths $`N-2i+1,N-2i`$, respectively,
for $`i\ge1`$ while the lengths are positive.

In $`W_2`$, edge $`a_i`$ joins layer $`i-1`$ to layer
$`i`$, with the two choices exchanged by reflection.
Edge $`b_i`$ either joins the two labels in layer $`i`$
or goes from layer $`i-1`$ to layer $`i+1`$. In these
descriptions edges always join an $`L`$ to an $`R`$.
For $`N=2k+1`$ use $`L_{k+1}=R_k,R_{k+1}=L_k`$.
In $`W_1`$ every $`b_i`$ is central. Contracting the
central edges, including the longest, leaves a path with
two independent choices at each step. This proves the claim
for $`W_1`$.

To get there in $`W_2`$, make the $`b_i`$ central in order.
Contract the preceding layers to a root. If $`b_i`$ is
off center, two edges leave the root, $`a_i`$ to a label
$`x`$ of layer $`i`$ and $`b_i`$ to a label $`z`$ of
layer $`i+1`$. Write $`y`$ for the mate of $`x`$.

If $`y`$ lies in the branch at $`z`$, slide $`b_i`$ to
$`xy`$. Otherwise $`x,y`$ are in one branch and we can
set $`a_i`$ at either one. In this case $`i`$ cannot be
the final pair for odd $`N`$, since then $`z=y`$.
The path between $`x,y`$ avoids the root, so it must use
$`a_{i+1}`$. Indeed only $`a_{i+1}`$ and possibly
$`b_{i+1}`$ can supply its two end edges. Hence $`a_{i+1}`$
ends at the mate of $`z`$, which must be distinct from $`z`$.

Put $`a_i`$ at the end of this path incident to $`a_{i+1}`$.
Reflect $`a_{i+1}`$. This reconnects the other part of the
path via $`z`$, putting $`x,y`$ on opposite branches.
Now slide $`b_i`$ to $`xy`$.

This uses at most three slides per $`b_i`$. For two
trees do this at both, then use at most one slide per
$`a_i`$ in $`W_1`$.

### Isolated trees

Let $`u_N`$ count isolated vertices of $`W_3`$ for $`N\ge2`$.
Set $`u_N=0`$ for $`N<2`$ as a convention. Then

```math
 u_N=u_{N-4}+u_{N-10}+2[\,N=11\,]\qquad(N\ge2).
```

For example, one of the first two isolated trees is

```math
 p=(4,5,5,2,4,1,3,0,2,0,0).
```

The other is its reflection. In $`W_4`$ one may set
$`p_1,p_3,p_1`$ in turn to $`3,4,5`$. The last tree is
back in $`W_3`$ with greater total depth.

Here is a derivation of the recurrence by
[enumerating small partitions][isolated]. By the
[reflection count](reflections.md#reflections-and-signs) isolation requires
odd $`N=2k+1`$ and no central edge besides the longest.
At $`N=3`$ a unit slide always works. Take $`k\ge2`$.
Process $`a_j,b_j`$ together, for $`j=1,\ldots,k`$, writing
their positions as a pair of deviations $`2p_d+d-N`$.
For $`a_j`$ we now have two additional choices joining
layer $`j-2`$ to layer $`j+1`$, when $`j\ge2`$.

Just before step $`j`$, for $`2\le j\le k`$, record two
partitions of the six labels in layers $`j-2,j-1,j`$, in
that order with $`L`$ before $`R`$. One records connections
by earlier edges including the longest, the other by all
remaining edges. On layers $`0,\ldots,j`$ the earlier forest
has three components by counting edges. On layers
$`j-2,\ldots,k`$ the remaining forest has four. Each component
meets the six labels since the whole tree is connected.

To find the transitions take any three-block partition on
the first three of four successive layers and any four-block
partition on the last three. Use trees on their blocks to
represent the two forests. Try each pair $`a_j,b_j`$, keeping
it if the eight labels form a tree and no change of just one
of the two edges gives a tree. Include the pair in the
earlier forest to read the next three-block partition, and
in the later forest to read the current four-block partition.
Discard a transition if a component misses its boundary.
For the first step use just the longest edge as the earlier
forest. For the last step use the empty later forest, with
the two labels of layer $`k+1`$ interpreted in reverse order
as before.

These tests suffice. On any accepted walk the earlier partitions
are correct by forward induction and the later ones by backward
induction. Replacing the two forests by trees on the same blocks
preserves the tree test, including for every one-edge alternative.

After dropping states on no accepting walk, the list up to
reflection is as follows. Equal digits within one word indicate
labels in the same block.

| State | Earlier | Later |
| --- | --- | --- |
| A | 000120 | 012113 |
| B | 012000 | 011213 |
| C | 011120 | 012322 |
| D | 001200 | 012232 |
| E | 012220 | 012131 |

The initial pair $`(1,-2)`$ leads to A. All five transitions

```math
 A\to B\to C\to D\to E\to A
```

use $`(3,-2)`$. At D we may also finish with $`(-1,2)`$
or use that same pair to go to the reflection of C.
Include every reflected rule, negating both deviations.
Thus at the first visit to D we can finish at $`N=11`$,
or insert any sequence of excursions of five or two
steps between visits to D or its reflection. The walk
is determined by the tree, so we obtain the stated count.

[isolated]: ../../scripts/graceful-sliding/check_isolated.py

### The boundary of a prefix

We prove the assertions about passing to a larger band
for $`h=3,4,5`$ by a [finite induction][bands]. Put
$`H=h+1`$. Choose edges in
decreasing order of length using $`W_h`$. With $`d`$ lengths
left and $`i=N-d`$ edges chosen, the next edge joins $`L_p`$
to $`R_{i-p}`$. In $`W_t`$ the possible $`p`$ form the interval

```math
 [b_t(i),e_t(i)],\qquad
 b_t(i)=\max(0,\lceil(i-t)/2\rceil),\qquad
 e_t(i)=i-b_t(i).
```

Our induction statement at a prefix with sufficiently
many lengths left is that **all** its $`W_h`$ completions
are connected with the prefix fixed. The allowed band
is $`W_H`$ for $`h=3,4`$ and $`W_7`$ for $`h=5`$. We
will use $`W_H`$ for most of the construction in all
three cases.

For $`d>H`$, record the partition by the prefix forest of
the pairs of labels at depths $`b_H(i),\ldots,e_H(i)`$.
These labels are distinct since $`2e_H(i)<N`$.
All more central labels are singletons, as earlier edges
have both ends at depths at most $`e_H(i)`$. No remaining
edge in $`W_H`$ can use any shallower label. Every component
must still be represented, or there is no completion.

Initially we have two different symbols in layer 0. To
advance, use any allowed $`W_h`$ position joining distinct
symbols and merge them. Discard the choice if any symbol
would disappear on dropping layers below $`b_h(i+1)`$.
For the stored partition drop only layers below $`b_H(i+1)`$
and add two fresh symbols if $`e_H`$ increases. This gives
a finite list of states. In fact for $`i\ge H`$ increasing
$`i`$ by two and $`N`$ by two simply shifts all the depth
indices by one. We can store $`i`$ as $`H`$ or $`H+1`$
according to parity, with the partition in its new indices.

Mark the possible next positions, omitting also a choice
that admits no following step by the preceding test.
For $`d\ge H+2`$ every next position in an actual $`W_h`$
completion is marked. This uses the partition only down to
$`d-1\ge H+1`$. Testing whether a symbol disappears after
the following step just uses the interval still available
to the remaining labels.

### A fixed tree in the middle

Suppose the assertion holds for the prefixes one step longer.
It suffices to exhibit one component containing a $`W_h`$
completion for each mark. With fewer than two marks there is
nothing to check.

Choose $`r`$ from $`H+1,H+2`$ to make $`i+r=2T`$ even.
If the test below fails, increase $`r`$ by two and retry.
We have $`T>e_H(i)`$. Provided $`d\ge r`$, fix edges of
lengths $`1,\ldots,d-r`$ in a tree of maximum depths on
$`[T,N-T]`$ and contract it. This could be a singleton.
For each of the $`r`$ remaining choices, restrict both
offsets from the extremes to at most $`T`$. The two labels
at depth $`T`$ are identified. These restricted choices give
exactly the same graph as on $`[0,i+r]`$ using the recorded
partition and keeping only edges containing $`T`$ in their
intervals. Indeed for the $`j`$th choice starting at $`j=0`$
the two offsets still sum to $`i+j`$. Their difference
determines membership in each band. A path in this small
graph therefore lifts with all the middle edges fixed.

For the **bridge test** enumerate the position vectors
in the restricted graph using $`W_H`$. Keep the trees and
join those differing in just one coordinate. Check for a
component meeting every mark at vectors in $`W_h`$.
This suffices for the induction step.

For the **base test** take $`d=H+1`$ in each state. Enumerate
the whole graph in $`W_H`$, allowing positions on either
side of the middle. Keep one $`W_h`$ vector per component
meeting $`W_h`$. Also check the initial state at
$`N=1,\ldots,H`$.

Here are two details of the enumeration, used in both tests.
Positions giving the same unordered pair after contraction
are interchangeable by one slide. We can keep one choice
for each such pair, remembering which input positions it
represents. For the last two rows of choices, in any order,
there are three components left before adding either edge.
Thus each row offers a subset of three nonloop types, the
pairs of components. A valid ending chooses distinct types.
There is at most one component of endings unless the rows
offer the **same two** types. In that case there are two,
according to which type comes first. Indeed three choices
in either row let us avoid any two specified types, and a
single choice fixes one type. Store the set of endings in
each component as a bit mask. Two such components with
earlier choices differing in one row can be joined exactly
when their masks intersect. Use the same row order throughout
a test and index the bits by the choices before contracting
the earlier rows.

### Extending the base tests

At each state maintain a list of $`W_h`$ completions such
that every $`W_h`$ completion can reach one on the list.
At the base we just constructed such a list. At the next
size, take the lists from the marked children and prepend
their respective positions. These lists still suffice by
induction. To shorten the combined list use two rules.

1. When the bridge fits, combine all children with one
   representative each into one group. Each representative
   can reach the corresponding end of the bridge.
2. Try slides from each remaining representative to one
   already kept or to **any** $`W_h`$ completion with a
   first position in the group. Discard it only on finding
   such a path. A search limit can only leave more entries
   on the list.

The searches in rule 2 use $`W_H`$ for $`h=3,4`$ and
$`W_7`$ for $`h=5`$. In the latter case allow only edges
inside $`[b_6(i),N-b_6(i)]`$, so the same partition still
suffices. In passing from a child to its parent this
restriction can only weaken. It also respects normalization
since $`b_7(i+2)=b_7(i)+1`$ for $`i\ge6`$.

The two columns of bridge counts distinguish the initial
choice of $`r`$ from the retry with $`r+2`$. The last
column counts lists with more than one entry, starting at
$`d=H+1`$ and increasing $`d`$ by one at a time.

| $`h`$ | States | Bridges | Longer bridges | Lists with a split |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 163 | 144 | 0 | 0 |
| 4 | 2,660 | 2,411 | 0 | 62, 0 |
| 5 | 61,557 | 56,097 | 44 | 737, 110, 0 |

The initial state never has a split. At the last size shown
for each row, all lists have at most one entry, and from
the next size on all bridges fit. This proves the claimed
connections in the larger bands.

[bands]: ../../scripts/graceful-sliding/check_bands.cpp

### A six-tree component

The larger allowance at $`h=5`$ is sharp. For $`N=18`$
take the positions in increasing order of length

```math
 (8,6,5,8,8,4,8,7,2,6,1,2,4,3,0,2,0,0).
```

This tree lies in $`W_5`$. Its component in $`W_6`$ varies
only $`(p_1,p_6)`$ and consists of

```math
 (8,4),\ (9,4),\ (9,3),\ (9,9),\ (10,3),\ (10,9).
```

To check, join pairs agreeing in either coordinate. The
result is connected. In each of the six trees delete one
edge at a time and list the positions in $`W_6`$ crossing
the cut. For $`d=1,6`$ this gives exactly the replacements
on the list, and for all other lengths only the old edge.
None is a staircase since $`p_{16}-p_{17}=2`$. None belongs
to $`W_4`$ either. In $`W_7`$ one can reach $`W_4`$ from
the displayed tree by these successive assignments
$`(d,p_d)`$.

```math
 (7,2),\ (16,0),\ (7,4),\ (9,5),\
 (10,4),\ (3,8),\ (17,1),\ (11,4).
```

### One component besides the isolated trees

In fact $`W_3`$ has **just one component of size greater
than one** for every $`N\ge2`$. Here we only allow slides
in $`W_3`$. We use a different finite calculation, keeping
track of the intersections of components.

Use the [prefix partitions](#the-boundary-of-a-prefix) with
$`h=H=3`$, without the extra test of the following step.
Call each reachable pair of a normalized index and a partition
a state. There are 98 states. Fix $`d\ge4`$ remaining lengths.
For each state form all its completions, represented by words
of $`d`$ deviations in decreasing order of length. Form the
components under slides of these lengths. Take these components
for **all** states as vertices of one graph $`Q_d`$. Label each
vertex with its state and size. Join vertices when they have
a common word, including a loop at every vertex. Using the
deviations makes equality of words independent of shifts used
to normalize the states.

**Recursion.** To compute $`Q_{d+1}`$ from $`Q_d`$ take one
state at a time. Create nodes $`(x,v)`$ for each first
deviation $`x`$ and vertex $`v`$ belonging to the state
obtained by choosing $`x`$. Connect two nodes for different
deviations when their vertices are adjacent in $`Q_d`$.
Take the connected components of this graph for the new
vertices, adding sizes within each. Finally put an edge
between new vertices if they contain nodes with **equal**
deviations and adjacent old vertices.

Indeed, holding the first deviation fixed gives exactly the
components of the child state. Changing it needs a common
tail. An intersection of the resulting components also
needs a common tail, now with the same first deviation.

**Forgetting multiplicities.** Call a vertex large at size
at least four. Keep the graph on the large vertices with their
states, forgetting their sizes. On deleting these vertices,
keep each connected piece with its states, sizes and the
contacts of each vertex with the named large vertices.
Keep just the **set** of types of these pieces, where a type
includes the entire labeled graph up to isomorphism.

This information suffices for the next such record provided
every new large vertex contains a node coming from an old
large vertex. The proviso is itself testable from the record.
In fact nodes from different copies of pieces cannot be
adjacent. Within a fixed state in the recursion, copies of
one type give identical graphs with identical contacts to
the large nodes. Thus one copy suffices to find all mergers
of large nodes. Any component avoiding them uses just one
copy and its exact size can be checked.

For the final intersection test a new small vertex also
comes from just one copy. Two such vertices from different
copies cannot intersect, even across states. Their contacts
with new large vertices depend only on their own copy and
the old large vertices. Intersections between large vertices
use either the old large vertices or at most one piece
at a time. Thus repeating a type changes neither the test
nor the next set of types.

The [overlap calculation][overlap] starts by enumerating words
at $`d=4`$. At every step through $`d=22`$ it verifies the
proviso, and in the initial state there is just one large
vertex and all other vertices have size one. The last
three graphs give these counts.

| $`d`$ | Vertices | Large | Types of pieces |
| ---: | ---: | ---: | ---: |
| 20 | 574 | 100 | 54 |
| 21 | 714 | 100 | 64 |
| 22 | 616 | 100 | 54 |

The **full records** at 20 and 22 are equal with a consistent
naming of the large vertices. The two steps therefore repeat
indefinitely. This proves the assertion, since the initial
state at $`d=N`$ describes $`W_3`$ itself and $`N=2,3`$ are
immediate.

[overlap]: ../../scripts/graceful-sliding/check_overlap.py

## Computational checks

For the [band theorem](#a-band-of-edge-midpoints), the
first two commands check the transition graph for isolation
and the overlap of components in $`W_3`$. The last two run
the induction with extra room.

```sh
uv run scripts/graceful-sliding/check_isolated.py --direct 17
uv run scripts/graceful-sliding/check_overlap.py
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_bands.cpp -o /tmp/bands
for h in 3 4 5; do /tmp/bands "$h" || break; done
```
