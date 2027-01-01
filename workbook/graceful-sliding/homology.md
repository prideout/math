# Homology

- [Overview](#overview)
- [The homology reduction](#the-homology-reduction)
- [Merging parallel edges](#merging-parallel-edges)
- [Repeating a length](#repeating-a-length)
- [Links of rank one](#links-of-rank-one)
- [Eliminating a color](#eliminating-a-color)
- [Induction from both ends](#induction-from-both-ends)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

A sufficient condition for connectivity uses [one homology
group](#the-homology-reduction). We prove that every [rank-one
link](#links-of-rank-one) passes the corresponding test. We check the full
vanishing condition through 14 vertices by [merging parallel
edges](#merging-parallel-edges). Conversely, $`c`$ components force
dimension at least $`c-1`$. For $`N=52`$ this gives dimension at
least six.

**Builds on** a [cut lemma for the ends of the
interval](movable-lengths.md#a-cut-at-the-ends-of-the-interval).

## The homology reduction

For $`N\ge3`$, contract $`\{0,N\}`$ in the complete graph on $`[0,N]`$ to
obtain the multigraph $`H_N`$. Keep the original lengths as edge colors,
including on parallel edges. A cycle is *rainbow* if its colors are distinct.
Parallel edges can form a cycle of length two. Let $`\Delta_N`$ be the
simplicial complex of edge sets with no rainbow cycle, and let $`K_N`$ be the
subcomplex of sets with at most one cycle. Thus $`K_N`$ allows forests and
sets whose only cycle repeats a color. In this section use coefficients in
$`\mathbb F_2`$.

**Sufficient condition.** *If $`\widetilde H_{N-2}(\Delta_N)=0`$, then
$`\mathcal S_N`$ is connected.* The same condition with $`K_N`$ in place
of $`\Delta_N`$ is equivalent. [[5, Propositions 12.76 and 12.103]][ref]

For the first implication, use the homological colorful reconfiguration
argument of [[6, Lemma 3.3]][ref]. A face containing one edge of every
color is a tree. The union of two such trees is a face of size $`N`$ exactly
when they differ by a slide. For a nonempty proper set $`I`$ of colors,
the forest complex on those colors has rank at least $`\lvert I\rvert+1`$.
Start with the star edges $`\{0,c\}`$ for $`c\in I`$. If $`1\notin I`$,
extend the forest at the isolated vertex 1 by an edge of any color in $`I`$.
If $`1\in I`$, use a unit edge at any isolated label in $`[1,N-1]`$.
Consequently the homology of that forest complex vanishes in degree
$`\lvert I\rvert-1`$ by matroid shellability. For any two colorful trees,
fill the difference of their restrictions to each $`I`$ recursively,
adding the fillings from the subsets with one color removed to form a
cycle. For the full set of colors, the resulting filling has a colorful
boundary consisting of the two trees. Each simplex of the filling that
contains all colors gives a slide, and those slides have odd degree only at
the two trees. They therefore join the trees.

For the equivalence, filter the relative chains of $`(\Delta_N,K_N)`$ by
the number of edges lying on cycles. Fix the set $`Q`$ of these edges in
one filtration layer. If $`Q`$ has $`k`$ connected components, counting
isolated vertices, and cycle rank $`b\ge2`$, then
$`\lvert Q\rvert=N-k+b`$. The remaining edges form any forest of $`H_N/Q`$,
with loops discarded. Deleting such an edge stays in the layer, and deleting
an edge on a cycle lowers the filtration. The summand for $`Q`$ is thus the
augmented forest chain complex of the contraction, shifted by
$`\lvert Q\rvert`$. Below its top homology degree
$`\lvert Q\rvert+k-2=N+b-2`$ it is acyclic. The relative homology vanishes
through degree $`N-1`$ and the inclusion gives the claimed isomorphism.
The same proof applies to any connected loopless multigraph and any family
of forbidden cycles.

**Lower bound.** *If $`\mathcal S_N`$ has $`c`$ components, both
homology groups above have dimension at least $`c-1`$.*

For a chain in degree $`N-2`$ record, in each slide component, the
parity of the colorful trees in the chain. Every boundary has zero
record. Indeed an $`N`$-edge face either misses a color or repeats
exactly one color. In the latter case its two colorful facets form a
slide.

Fix a tree $`T_0`$ and take a tree $`T_i`$ in each other component.
Use the proper-color fillings above for $`T_0,T_i`$ and stop just
before filling the cycle on all colors. Explicitly, for each nonempty
set $`I`$ of colors form the chain

```math
 Z_I=T_0|_I+T_i|_I+\sum_{a\in I}F_{I\setminus\{a\}},
 \qquad F_\varnothing=0 .
```

The first two terms restrict the trees to $`I`$. The chain is a cycle
since $`\partial F_J=Z_J`$ for nonempty proper subsets and the terms
from deleting two colors cancel in pairs. For proper $`I`$, choose
$`F_I`$ in the forest complex on $`I`$ as before. For the full set
of colors only $`T_0,T_i`$ contribute to the record of $`Z_I`$. These
$`c-1`$ records are independent, proving the bound. In particular
the [seven components](counterexample.md#a-component-on-53-vertices) force

```math
 \dim\widetilde H_{50}(\Delta_{52})
 =\dim\widetilde H_{50}(K_{52})\ge6 .
```

One consequence of the source's cycle-deletion argument is that if rainbow
triangles through one chosen vertex of $`H_N`$ are allowed, the modified
one-cycle complex has zero homology in degree $`N-2`$. Thus one can always
route through sets with one edge of each length that are trees or have one
cycle, a rainbow triangle through the chosen vertex. This holds for any
choice of the vertex. Some such detour is necessary between trees
of different components at $`N=52`$. The source
reduces the vanishing for $`K_N`$ to a sufficient ordering condition on the
rainbow triangles through the contracted vertex. [[5, §2ad and §2ai]][ref]

## Merging parallel edges

There is a way to simplify the one-cycle calculation after a
contraction. It keeps all the choices of lifts through an allowed pair
of parallel edges. This matters when different cycles need different
lifts.

Work in a connected multigraph $`G`$ of graphic rank $`r`$. Specify any
family $`\mathcal A`$ of *allowed* cycles. Let $`K`$ consist of forests
and sets with just one cycle, which must be allowed. Write $`V`$ for
the assertion $`\widetilde H_{r-1}(K)=0`$. We use binary coefficients.

Let $`Z(G)`$ be the space of top cycles of the forest complex, so its
elements are sums of spanning trees with zero boundary. For an allowed
cycle $`C`$ and $`w\in Z(G/C)`$, call $`(\partial C)*w`$ a *piece*,
where $`*`$ takes unions and expands linearly. Then

```math
 \widetilde H_{r-1}(K) \cong Z(G)/
 \langle (\partial C)*w:C\in\mathcal A,\ w\in Z(G/C)\rangle .
```

Indeed, every homology class here has a representative in the forest
complex. For a fixed $`C`$ the relative chains of sets with that cycle
are the augmented forest chains of $`G/C`$, shifted by $`|C|`$.
Their only possible homology is in degree $`r`$, and the connecting map
takes $`C*w`$ to the piece above. This is the presentation in
[[5, Proposition 12.80]][ref].

**Parallel pair lemma.** *If parallel edges $`p,q`$ form an allowed
cycle, identify them to one edge. Allow a cycle of the new graph if
at least one of its lifts was allowed. This preserves the displayed
quotient.*

On forests the identification is a simplicial map and is onto on top
cycles, since we can lift by choosing $`p`$ everywhere. A top cycle
in the kernel is of the form $`(p+q)*w`$. In fact every tree avoiding
the pair has coefficient zero, and the two versions of each remaining
tree have equal coefficients. The zero-boundary condition on terms
containing $`p`$ says precisely that $`w\in Z(G/\{p,q\})`$. Hence the
kernel consists of pieces of the allowed pair.

All other pieces project to pieces. For a cycle using one of the pair,
the unused parallel edge is a loop after contraction. For a cycle
avoiding the pair, its contraction leaves the two edges parallel or
makes them both loops. Conversely, for any new piece choose an allowed
lift of its cycle, and lift the forest cycle in the contraction using
one fixed representative if needed. This proves the lemma. In
particular a whole connected class of allowed parallel pairs can be
merged, taking the union of the allowed possibilities.

### Two parallel choices

Here is a complementary rule for a **forbidden** parallel pair. Let
$`p,q`$ be the only edges between two vertices $`A,B`$. Suppose every
other simple path from $`A`$ to $`B`$ closes an allowed cycle with
at least one of $`p,q`$. Identify $`A,B`$ to a vertex $`R`$, discarding
$`p,q`$. In this smaller graph use the following test for a cycle.

- If it was already a cycle before identification, keep its status.
- If it came from a path between $`A,B`$, require **both** closures
  to be allowed.

**Two choices lemma.** *Vanishing in the smaller graph with these
rules implies vanishing in the original graph.*

Take $`z\in Z(G)`$. For each simple path $`P`$ as in the hypothesis,
the terms of $`z`$ containing $`P`$ have the form $`P*w_P`$, where
$`w_P\in Z(G/P)`$. This follows by looking at the boundary terms
containing $`P`$. Choose a closure edge $`e\in\{p,q\}`$ making the
cycle allowed. Add the piece $`\partial(P+e)*w_P`$. This eliminates
exactly the terms for that path among the trees avoiding $`p,q`$.
Every such tree has just one path. The result has the form
$`(p+q)*w`$ for a top forest cycle $`w`$ in the smaller graph, by
the boundary equation on terms avoiding the pair and then on terms
containing $`p`$.

Write $`w`$ as a sum of pieces. For a piece $`(\partial C)*u`$ of
the first kind, multiplying by $`p+q`$ gives the piece for the same
cycle with argument $`(p+q)*u`$. For the second kind, use

```math
 (p+q)*\partial C=\partial(C+p)+\partial(C+q).
```

Both terms give allowed pieces with argument $`u`$, as required.

### A test in every rank

Here we use the original coloring, before any parallel classes are
merged. The same test works in a graph with any edge coloring. Write
$`E_c`$ for the set of edges of color $`c`$ and let $`F`$ be a forest.
On contracting $`F`$, allow a cycle if the unique cycle obtained by
adjoining it to $`F`$ repeats a color.

**Bridge lemma.** *If some $`e\in F\cap E_c`$ is not a bridge of
$`F\cup E_c`$, then $`V`$ holds after contracting $`F`$.*

To see this, use the complex on the contracted graph that avoids
the forbidden cycles, with no restriction on the number of cycles.
It gives the same homology in the degree of interest, by the
filtration in the [homology reduction](#the-homology-reduction).
Take the union of the closed stars of the remaining edges of color
$`c`$ that are vertices of the complex. Any forbidden cycle uses at
most one such edge. Hence any intersection of these stars is the
star of the corresponding set of edges. These intersections are
cones, so the union is contractible if nonempty.

Every spanning tree of the contraction lies in the union. Otherwise
its lift together with $`F`$ is a tree $`T`$ with no additional edge
of color $`c`$. For every $`f\in E_c\setminus F`$ the path in $`T`$
between the ends of $`f`$ avoids all edges of color $`c`$. Otherwise
$`f`$ could be added and the tree would be in its star. Thus every
such $`f`$ stays on one side of the cut of $`T-e`$, contradicting
the hypothesis. Since the top forest cycles represent all classes,
this proves the lemma.

In particular a color class can be reduced to any spanning forest
of that class as a sufficient test. Delete its extra edges one at a
time. Each contraction passes by the lemma and the deletion and link
sequence applies. For the interval, a contraction fixing a unit edge
as well as $`\{0,N\}`$ always passes.

### A recursion using only edges at the root

In the graph $`H_N`$ of the homology reduction, call the contracted
vertex the root and its incident edges *spokes*. The other vertices
form a complete graph on their original labels. We use the following
rules.

- If every cycle through some edge is allowed, then $`V`$ holds. Cone
  any top forest cycle to that edge. Each resulting set is a spanning
  tree plus the edge, with its unique cycle allowed. This includes the
  case of a bridge.
- For an edge $`e`$ that is neither a loop nor a bridge, it suffices
  to prove $`V`$ after deletion and after contraction of $`e`$. In the
  contraction allow a cycle when its unique cycle after adjoining
  $`e`$ in the old graph is allowed. This is the deletion and link
  sequence of $`K`$ [[5, Proposition 12.81]][ref].
- After contracting a spoke, discard forbidden loops and apply the
  parallel pair lemma. In particular every allowed triangle through
  that spoke gives a merge.

Only spokes are deleted or contracted. With at least two spokes we
may branch on either one, since the nonroot vertices still form a
clique. At two nonroot vertices, if every triangle is allowed then
$`V`$ holds. Indeed, the top forest cycles are graph cycles in the
complete multipartite graph whose parts are the parallel classes.
One part consists of the single edge between the nonroot vertices.
Coning each edge between the other two parts to this singleton writes
every graph cycle as a sum of allowed triangle boundaries.

The recursion has a small description even though the set of cycles
can be large. For two spokes $`i,j`$ at distinct vertices keep a set
$`D_{ij}`$ of lengths or the symbol $`\top`$. An interior path between
their vertices closes an allowed cycle precisely if some length repeats
on the path, a path length belongs to $`D_{ij}`$, or $`D_{ij}=\top`$.
Initially use the two spoke lengths, with $`\top`$ if they coincide.
Merge equal parallel spokes initially. Interior cycles are always
tested for repetition of a length.

Suppose we contract spoke $`i`$ at $`x`$. Each old interior edge $`xy`$
of length $`d`$ becomes a new spoke at $`y`$.

- For two surviving old spokes the set is unchanged.
- For the new spoke and an old spoke $`j`$ at a vertex other than $`y`$,
  adjoin $`d`$ to $`D_{ij}`$, switching to $`\top`$ if $`d`$ is
  already present. The symbol $`\top`$ remains unchanged.
- For two new spokes use their lengths, again giving $`\top`$ for
  equality. The original cycle was interior.
- At $`y`$ merge the new spoke with all old spokes $`j`$ there for
  which $`D_{ij}=\top`$ or $`d\in D_{ij}`$. For a pair of merged
  classes take the union over all representatives, with $`\top`$
  absorbing.

These rules follow by lifting a cycle through the contraction and
then applying the lemma. Thus the recursion needs only pairwise data.
A successful run proves vanishing. An unsuccessful choice of edges
gives no obstruction to vanishing.

## Repeating a length

Here is an all-size result about the contractions that have to pass
the homology test. Let $`F`$ be any forest on $`[0,N]`$ containing
$`\{0,N\}`$. The rank of the contraction is one less than the number
of trees in $`F`$. For any cycle after contraction, use the unique
cycle in its union with $`F`$ to test for a repeated length.

**Repeated length theorem.** *If any two edges of $`F`$ have the same
length, then $`V`$ holds after contracting $`F`$.*

In particular, in **every rank** one need only study rainbow
forests. The proof uses four contacts between two trees, and a
third pair of the repeated length. The location of that pair
determines the reduction.

### The two cut edges

Suppose length $`h`$ repeats. If two such edges are in one tree,
close a path through them by a chord. This gives an allowed loop,
so assume the edges lie in different trees $`A,B`$. Write them as
$`aa',bb'`$, with $`a'-a=b'-b=h`$ and $`a<b`$. A *contact* between
two trees is an edge joining their label sets.

There is a third pair of length $`h`$. Indeed $`h=N`$ occurs only
once, and the two pairs of length $`N-1`$ would be in the same tree
by $`\{0,N\}`$. The following argument will also work after some
other edges have been deleted. Always retain the four contacts
between the two pairs of cut endpoints.

Cut $`A,B`$ at the two length-$`h`$
edges, numbering each tree's two sides 0 and 1. An $`A,B`$ contact
has *parity* the sum modulo two of its sides.

Merge parallel contacts between $`A,B`$ as in the
[parallel pair lemma](#merging-parallel-edges). All contacts of
a given parity belong to a single class. Indeed, contacts in
diagonally opposite cells of the two-by-two array of sides form
an allowed pair, using both cut edges. If there is just one class,
every cycle through it is allowed. Choose a contact on the sides
opposite the ends of the rest of the cycle. This gives vanishing
by coning. Thus there are two classes, one per parity. Equal
lengths between $`A,B`$ always have equal parity.

Every other pair at distance $`h`$ inside $`A`$ crosses its cut. To see
this, compare the contacts from the lower and upper labels of the
pair to the lower and upper labels, respectively, of the cut edge
in $`B`$. These contacts are translates and have equal length. Equal
parity forces the two labels in $`A`$ onto opposite sides. Thus the
cut edge is the only such pair, since no replacement is possible.
The same holds in $`B`$. No length-$`h`$ contact joins $`A,B`$.
Such a contact would form an allowed parallel pair with a contact
differing in its $`A`$ side only, joining opposite parities.

Apply the [two choices lemma](#two-parallel-choices) to the two
classes. A path starting on side $`i`$ of $`A`$ and ending on side
$`j`$ of $`B`$ closes an allowed cycle with the class of parity
$`i+j`$ by choosing the opposite sides. In the graph with $`A,B`$
identified to $`R`$ we need both closures. The other parity uses
one cut edge, so both closures work whenever the path already
uses length $`h`$.

### Two ways to merge every edge to a third tree

We show that two possible locations of another length-$`h`$ pair
each give vanishing in the graph with $`A,B`$ identified. In each
case we can merge all contacts between $`R`$ and some third tree
$`C`$ and every cycle through the resulting edge is allowed.

1. Suppose the pair lies within $`C`$. There are two equal-length
   contacts from $`A`$ to $`C`$ meeting opposite sides of $`A`$,
   by translating the cut edge against the pair. They merge.
   This class then forms an allowed parallel pair with every
   contact from $`B`$ to $`C`$, since the choice of side gives
   either required parity. Similarly there is a class meeting
   both sides of $`B`$. Thus all contacts merge. On any longer
   cycle choose a representative from the tree opposite the
   returning edge at $`R`$, varying the side as needed.

2. Suppose the pair is $`ac`$ with $`a\in A,c\in C`$, temporarily
   using $`a`$ for an arbitrary label of $`A`$. Say $`a`$ lies on
   side $`i`$. The edge $`ac`$ forms an allowed pair with every
   contact from $`B`$ to $`C`$ by the length-$`h`$ rule. It also
   forms one with every contact from side $`1-i`$ of $`A`$, since
   the path inside $`A`$ uses the cut edge.

   Write the cut edge in $`B`$ as $`bb'`$ with $`b'-b=a-c`$, and
   let $`j`$ be the side of $`b`$. On any path from side $`i`$
   to $`C`$ followed by $`cb`$, the closure at parity $`1+i+j`$
   works too. Indeed $`ab'`$ has that parity and the same length
   as $`cb`$. Thus the remaining contacts merge via $`cb`$.
   The very same choices work on longer cycles. Use $`ac`$ when
   returning to $`B`$ or side $`1-i`$ of $`A`$, and $`bc`$ when
   returning to side $`i`$.

The arguments also work with some edges deleted. They need the
four contacts between the cut endpoints to give both parities.
In the first case they need the four translated contacts, and in
the second they need $`ac,bc,ab'`$. They work for every other
contact still present. We use this observation below.

### A pair between two further trees

It remains to deal with a third pair $`cd`$ of length $`h`$ between
two other trees $`C,D`$, with $`d=c+h`$. We reduce to just five
edges incident to $`C,D`$. They are

```math
 cd,\qquad ac,\quad bc,\quad a'd,\quad b'd.
```

Delete all other edges incident to $`C`$ or $`D`$, **before**
applying the two choices lemma. Discard forbidden loops as usual.
We check the contraction required at each deletion. The five edges
above, together with the four contacts between the cut endpoints,
are all we need to retain.

- A contraction into a tree outside $`A,B,C,D`$ preserves the
  situation with one fewer tree. Continue the same argument.
- A contraction joining $`C,D`$ puts $`cd`$ within a single tree.
  The first case above applies, using the four contacts
  $`ac,bc,a'd,b'd`$ in the two translated pairs.
- A contraction joining $`C`$ to $`A`$ makes $`cd`$ a contact
  from the enlarged $`A`$ to $`D`$. The second case applies,
  using $`b'd`$ and $`bc`$ of equal length, since
  $`b-b'=c-d`$. For $`D`$ joining $`A`$ the same two contacts
  work in reverse. For either tree joining $`B`$ use $`a'd,ac`$.

This is induction on the number of trees and, at a fixed order,
on the number of extra edges incident to $`C,D`$. A bridge or an
allowed loop gives vanishing immediately. The four contacts
between the cut endpoints still suffice in each contraction,
since the two original cut edges still lie in distinct trees.

At the end apply the two choices lemma. Once $`A,B`$ are identified
to $`R`$, every cycle through $`cd`$ is a triangle through $`R`$.
If its two contacts come from different trees $`A,B`$, both
closures work since the path contains $`cd`$. If they come from
the same tree, they use opposite ends of its cut edge, again
repeating $`h`$. Thus every cycle through $`cd`$ is allowed.
Coning to this edge proves vanishing and finishes the proof.

## Links of rank one

Here is an all-size result for a necessary test of the homology
approach. It deals with every contraction leaving two vertices.

Work on $`[0,N]`$ before contracting the extremes, with $`N\ge3`$.
Let $`F`$ be a two-component forest containing $`\{0,N\}`$, with
components on $`A,B`$ and $`0,N\in A`$. A *contact* is a pair between
$`A`$ and $`B`$. A *period* is a length with no contacts, a period of
the binary word recording membership in $`A,B`$.

If an unused edge internal to a component closes a non-rainbow cycle,
the contraction has an allowed loop, so $`V`$ holds. Otherwise form
the graph on contacts in which two are adjacent when their union with
$`F`$ has a non-rainbow cycle. Now $`V`$ is exactly connectivity of
this graph. Call either way of obtaining $`V`$ a *pass*.

Vanishing for $`K_N`$ implies a pass for every $`F`$. Indeed, $`V`$
implies $`V`$ after any nonbridge contraction. In the deletion and
link sequence the group after the link is in degree $`r-2`$ of the
deletion, which vanishes by the relative-chain argument above.
The complete graph remains bridgeless under contraction.
[[5, Proposition 12.85(b)]][ref]

**Rank-one theorem.** *Every such $`F`$ passes.* This proves
vanishing for all rank-one contractions. The higher ranks are
still needed for $`K_N`$ itself.

We first show that a failure would use exactly the lengths
$`2,\ldots,N`$ once each. We then reduce $`B`$ to one or two
labels and use the paths of each length to force leaves near the
extremes.

### Edges of a failing forest

The [repeated length theorem](#repeating-a-length) says $`F`$ is
rainbow. Also no tree edge can be replaced within its component by
another of the same length. That would give an allowed loop.

Color the components of the contact graph red and blue, with both
colors present and the unit contacts red. Contacts of the same length
are adjacent, so we may speak of the color of a nonperiod. In
particular a red and a blue contact always close a rainbow cycle.

For any nonperiod $`d`$ occurring in $`F`$, deleting its edge in
one tree splits that tree in two. On this tree all the contacts of
length $`d`$ and all contacts of the opposite color meet the **same**
part. A pair meeting different parts would close a cycle repeating
$`d`$. Call the other part $`D_d`$. All its contacts have the color
of $`d`$, and none has length $`d`$. Exactly one length-$`d`$ edge
on the entire interval crosses the cut of $`D_d`$, since an internal
alternative would replace the deleted edge.

The forest cannot use length 1, since the unit path must cross the
cut of $`D_1`$ an even number of times, with 0 and $`N`$ together.
This leaves precisely $`2,\ldots,N`$.

### Counting periods

If a red nonperiod other than 1 exists, there are detached parts
$`D_d`$ of both colors. They must all be in one tree, since two
parts of opposite colors in different trees would share a contact.
Thus the other tree uses periods only.

If the only red length is 1, consider the labels in $`B`$ adjacent
to $`A`$ along the unit path. None lies in a detached part. Their
paths in the tree on $`B`$ therefore use only periods. Moving between
two labels in $`B`$ by a period preserves whether the preceding
label belongs to $`A`$. So a run of $`B`$ of length at least two is
impossible, by considering its first and last labels. Every label
in $`B`$ is now adjacent to $`A`$, and again one tree uses periods
only.

Suppose that tree has labels $`t_1<\cdots<t_s`$. Each period used
by the tree shifts an initial segment of this list to a final segment
in order. For shift by $`j`$ places the length must be
$`t_{1+j}-t_1`$. Thus $`s-1`$ distinct periods require every shift,
including 1 if $`s\ge2`$. The labels form an arithmetic progression.
For $`s\ge3`$ the largest step joins the extremes, so the cut of the
one-step edge is crossed at least twice by consecutive pairs in the
progression. This would allow a replacement.

The tree on $`A`$ cannot be the small tree. If $`A=\{0,N\}`$, then
$`B=[1,N-1]`$, whose tree would require a unit edge by the count of
available lengths. Hence $`|B|\le2`$. With two labels their difference
$`h`$ is a period, so neither label can be translated by $`h`$ away
from the other within the interval. Writing $`B=\{b,b+h\}`$ gives

```math
 1\le b<h,\qquad b+h<N<b+2h .
```

### Forcing pairs of labels at the extremes

Suppose we have a failure with $`N`$ as small as possible. Write

```math
 t=\min_{b\in B}\min(b,N-b).
```

The following induction will reach at least $`j=t-1`$. At step $`j`$,
put $`d=j+1`$. Assume $`d<N-j`$ and $`d`$ is a nonperiod.
For the steps we use, the edge of length $`d`$ is in the tree on
$`A`$, since the tree on $`B`$ uses only periods.

**Claim.** *One of $`j,N-j`$ is joined to an extreme by the edge
of length $`N-j`$. The other is a leaf on the edge of length $`d`$,
attached towards the interior.*

Suppose this holds at all earlier steps. Take the cut of $`D_d`$ on the whole
interval, and let $`U`$ be its side missing the extremes. The [cut
lemma](movable-lengths.md#a-cut-at-the-ends-of-the-interval) applies. Reflect
so that $`N-j`$ is joined to 0. Then $`U`$ is an initial segment of the
progression of step $`d`$ starting at $`j`$.

If $`U=D_d`$, its tree lacks length $`d`$. It can span only one
label of this arithmetic progression with distinct lengths. So $`j`$
is a leaf on $`e_d`$, as claimed.

Otherwise $`U`$ consists of $`B`$ and the remaining part of the tree
on $`A`$. Every label of $`B`$ has a unit neighbor outside $`U`$, so
the contacts of $`D_d`$ are red. Hence $`U`$ contains a blue contact,
and it also contains the red contacts of length $`d`$. Relabel the
progression $`U`$ consecutively. The induced two trees use distinct
lengths and lack length 1. With $`q+1`$ labels they must therefore
use exactly $`2,\ldots,q`$, including the edge between their extremes.
Here $`q\ge3`$, since two contact lengths are needed and $`q`$ is
internal. Tree paths are unchanged, and relabeling divides every
length by $`d`$. No internal chord closes a non-rainbow cycle and no
red and blue contacts close one together. This gives a smaller
failure, a contradiction. The claim follows.

### The middle labels

If $`B`$ has two labels their spacing $`h`$ exceeds $`t`$. We can
run the induction for $`1\le j<t`$ since all lengths from 2 through
$`t`$ occur as contacts. At $`j=t`$ the high edge of length $`N-t`$
must again use an extreme. If $`h=t+1`$, both $`t,N-t`$ belong to
$`B`$, making this impossible. Otherwise $`t+1<h`$ is a nonperiod
and the claim puts both labels in $`A`$, again impossible.

With one label in $`B`$ the same induction works through $`j=t`$
if $`N\ge2t+2`$. Thus $`N=2t`$ or $`2t+1`$ and the exceptional
label is central. The claim still holds for $`1\le j<t`$.
If $`N=2t+1`$ there is one unaccounted label of $`A`$ in the
middle, and the remaining edge has length $`t+1`$. It must attach
this label to an extreme, since none of the prescribed leaves
can be used again. Thus every label of $`A`$ other than the extremes
is either a prescribed leaf or joined directly to an extreme.

For $`N=3`$, up to reflection $`B=\{1\}`$ and $`A=\{0,2,3\}`$.
The contacts from 1 to 2 and 3 close a cycle repeating length 2,
joining the two contact lengths. For $`N\ge4`$ reflect so that 1
is a leaf attached to 3. Then 3 is joined directly to an extreme.

- For $`N=4,5`$ the edge from 3 to 0 can be replaced by the pair
  $`1,4`$. For $`N=6`$ the middle label 3 is in $`B`$, impossible.
- For $`N\ge7`$ the edge at 3 to an extreme is $`\{3,N\}`$.
  Its alternative $`\{1,N-2\}`$ would work unless $`N-2`$ is
  another leaf attached to 3. That would require $`N-5=3`$ by
  the claim. At $`N=8`$ the pair $`3,5`$ forces 5 to be a leaf
  attached to 1, which is itself a leaf.

These contradictions prove the rank-one theorem.

### What the bridge test alone forces

Here is a further restriction on the forests of rank one. It
does not require any hypothesis about the colors of contacts.

**Two-tree theorem.** *Suppose $`F`$ uses lengths $`2,\ldots,N`$
once each and $`e_d`$ remains a bridge after adding all pairs of
length $`d`$, for every $`d`$. Either $`N\le12`$ or $`N\ge61`$.
In the latter case, up to reflection, $`B=\{N-8\}`$ and the
following edges are forced, writing $`R_i=N-i`$.*

```math
\begin{array}{c|cccccc}
 d & N-1 & N-2 & 2 & 3 & 6 & 9 \\[2pt]
 e_d & \{0,R_1\} & \{2,N\} & \{1,3\} &
 \{R_{11},R_{14}\} & \{R_5,R_{11}\} & \{R_2,R_{11}\}
\end{array}
```

The theorem leaves open whether this last case occurs.
One consequence for slides is that for $`13\le N\le60`$
some nonunit edge of every forest missing length 1 can
either move inside its own tree or has contacts of its length
on both sides of its cut there. Indeed, these are the two ways
an edge can fail the bridge test. In the second case, from
**any** unit completion we can slide that edge onto a contact,
by using one on the side away from the unit edge.

We give a computer-assisted proof by induction. Suppose $`N\ge13`$
and use the theorem on shorter intervals. For each $`d<N`$ take
a cut separating the endpoints of $`e_d`$ crossed by no other
forest edge or pair of length $`d`$. Write $`U_d`$ for the side
missing the extremes.

**Short progressions.** For $`2\le d\le N/2`$ suppose $`U_d`$
misses the first or last $`d`$ labels. It consists of one
progression starting at the other end. Number its labels in
order $`0,\ldots,q`$, so $`e_d`$ joins index $`q`$ to the next
label, of index $`q+1`$. A singleton is a leaf in $`F`$. For
$`q\ge1`$ the progression cannot induce a tree by the length
count. Thus it contains all of $`B`$ and part of $`A`$, and
on rescaling we get a two-tree forest with lengths
$`2,\ldots,q`$ and the same bridge property.

All further labels on this residue path lie in $`A`$ and are
connected to index $`q`$ outside the progression. Hence for
each internal edge the cut at its length must keep these
further labels on the side of $`q`$. In particular $`q\le12`$.
Otherwise the inductive conclusion cannot accommodate even
one further label. At its right end the cut of length 3
separates $`q-2`$ from $`q`$ by the displayed edges, whereas
the pair $`q-2,q+1`$ forbids this. In the reflected case use
the cut of length 2 separating index $`q-1`$ from $`q`$.

For $`q\le12`$ the [checker][bridges] enumerates the two-tree
forests, allowing both reflections. It tests the cuts again
with one extra label on the side of $`q`$. These are all the
possibilities, listing the internal edges by pairs of indices.

| $`q`$ | Indices of $`B`$ | Edges |
| ---: | --- | --- |
| 1 | 0 | |
| 2 | 1 | 02 |
| 3 | 2 | 13, 03 |
| 5 | 1 | 35, 25, 04, 05 |
| 5 | 1, 3 | 13, 25, 04, 05 |

Neither row at 5 survives three further labels.

**First departure from the leaf rule.** Run the
[cut lemma](movable-lengths.md#a-cut-at-the-ends-of-the-interval) until the
first nonsingleton progression. Reflect so the first step
joins $`R_1`$ to 0. The only possible starting labels at the
first departure, by step, are

```math
 1,\qquad 2\text{ or }R_2,\qquad R_3,\qquad 4\text{ or }R_4 .
```

Indeed on reaching step 3 the cut at length 4 cannot have
3 in its progression since 1 is already attached to 3.
Thus $`e_{N-3}=\{3,N\}`$. The alternative pair $`1,R_2`$
forces $`R_2`$ to be on the side of 3. So step 2 made $`R_2`$
a leaf attached to $`R_5`$. Reaching step 5 is impossible.
The progression at $`R_5`$ could not contain $`R_2`$, and
joining $`R_5`$ directly to 0 contradicts the same alternative
pair. These rules also specify the preceding singleton steps
in each case.

**Finite test.** For $`13\le N\le60`$ the checker tries all
initial cases just listed. Choose one edge per length, a bit
at each label for membership in $`B`$, and a bit for each cut.
For every $`d<N`$ the unique pair of length $`d`$ with different
bits for that cut is the chosen edge. Its ends agree for every
other cut and for membership in $`B`$. After restriction to
$`A`$, the sets $`U_d`$ are laminar since they are subtrees
away from 0 or empty. Impose the short progression rules above
whenever one terminal list is missed. All cases are unsatisfiable.

**Unbounded test.** For $`N\ge61`$ the two rows at 5 are
impossible at the first departure, since $`d\le5`$ there and at
least three further labels would fit. Thus $`B`$ is a singleton
at depth at most 14. Use two strips of depth 55 as in the
[terminal list calculation](rank-two-links.md#the-terminal-lists), keeping the
lengths $`2,\ldots,28`$ and $`N-32,\ldots,N-1`$. Identify the
extremes, which agree in every retained cut. The constraints
allow the strips to overlap. Impose laminarity only on labels
known to differ from the singleton.

For a short progression containing $`B`$ in the first position,
the first row of the table applies. Otherwise, if the singleton
is in the progression, its index is 1 or 2. In this case
$`d\le14`$, since one more step is available and at least
one step precedes it. Its depth from the starting end is at most
$`3d-1`$, so it cannot be on the opposite strip at depth at
most 14. This justifies testing these indices in the starting
strip alone. A progression avoiding $`B`$ must be a single leaf.

Of the 18 initial cases, 17 are excluded. The remaining case
starts at $`R_2`$ with $`q=3`$ and gives exactly the stated
restriction. This completes the induction.

```sh
uv run scripts/graceful-sliding/check_bridges.py
```

[bridges]: ../../scripts/graceful-sliding/check_bridges.py

### A limitation of the test

The rank-one theorem and the rank bound for color classes together
cannot prove connectivity for general edge colorings, even on a
complete graph. On $`K_5`$ take four colors, listed here in order.

```math
 (01,12,23,34),\qquad (02,14),\qquad (03,24),\qquad (04,13).
```

The first color spans and the others are matchings of size two.
Any two of the matchings form a spanning tree. Thus every set of
$`k`$ colors has rank at least $`\min(2k,4)`$.

Choose one edge of each of the last three colors, encoding the
first option by 0 and the second by 1. The table gives the possible
first-color edges of a rainbow spanning tree.

| Bits | Edges | Bits | Edges |
| --- | --- | --- | --- |
| 000 | 01, 12 | 001 | 34 |
| 010 | none | 011 | 01, 12, 23, 34 |
| 100 | 12, 23 | 101 | 12, 23 |
| 110 | 23, 34 | 111 | 01 |

Two rows of choices one bit apart are joined if their edge lists
intersect. There are two components, one on $`000,100,101,110`$
and one on $`001,011,111`$, comprising eight and six trees,
respectively. Nevertheless, of the 110 two-component forests, 81
give an allowed loop and the other 29 have connected contact graphs.
A [short enumeration][colors] verifies these counts.

Thus even the rank bound, a spanning path in one color and vanishing
in every rank-one link leave room for a global obstruction. Here
the last three colors are not given by distances on the interval.

```sh
uv run scripts/graceful-sliding/check_colors.py
```

[colors]: ../../scripts/graceful-sliding/check_colors.py

## Eliminating a color

The source eliminates the unit edges to give a boundary-matrix presentation
of $`\widetilde H_{N-2}(\Delta_N)`$ [[5, Proposition 12.77]][ref]. The same
presentation works with **any color class that is connected and spanning**.
The following proof uses a union of stars. In particular, it gives a
second presentation for odd $`N`$.

For a color $`c`$, let $`B_c`$ be the union of the closed stars of its
edges in $`\Delta_N`$. The closed star of $`e`$ consists of the faces
$`F`$ for which $`F\cup\{e\}\in\Delta_N`$. The intersection of the stars
indexed by any nonempty set $`A`$ of color-$`c`$ edges is the closed star
of the face $`A`$. In fact, a rainbow cycle of $`F\cup A`$ uses at most one
edge of $`A`$, so adjoining the edges separately suffices. Each such
intersection is a cone. The nerve is a simplex, hence $`B_c`$ is
contractible and the relative homology of $`(\Delta_N,B_c)`$ is the reduced
homology of $`\Delta_N`$.

Call a face *good for $`c`$* if it avoids $`c`$ and contains a rainbow path
between the ends of every edge of color $`c`$. These are precisely the
faces outside $`B_c`$, since adjoining any edge of color $`c`$ would close a
rainbow cycle. If the color class is connected and spanning, every good face
is connected and spanning. The relative chain complex starts at
degree $`N-2`$, with the good spanning trees as its basis. Its next
boundary takes a good unicyclic set to the sum of its good tree deletions.

```math
\widetilde H_{N-2}(\Delta_N)
 \cong
 \frac{\mathbb F_2^{\{\text{good trees}\}}}
      {\langle\,\sum_{e:\,S-e\ \text{good}}[S-e]
       : S\ \text{good},\ \lvert S\rvert=N\,\rangle}.
```

For $`c=1`$ the color class in $`H_N`$ is a Hamiltonian cycle. For
$`c=2`$ and odd $`N`$ it is a Hamiltonian path. Before contraction the
length-two edges give one path on each parity class, and the contraction
identifies an endpoint of each. This replaces the consecutive-pair path
conditions by distance-two pair conditions. In the small computations
below it gives more generators and different singleton boundaries.

To transfer a generator $`T`$ from the unit-edge presentation to the
length-two presentation, fill $`\partial T`$ by a chain $`D`$ in the
contractible $`B_1`$. Then $`T+D`$ is a cycle in $`\Delta_N`$ and deleting
its terms in $`B_2`$ gives the corresponding class for length two. Can one
choose a small filling for the near-stars that are hard to eliminate in the
unit-edge presentation? The source gives explicit boundary identities for
one infinite near-star family. [[5, §2ag]][ref]

## Induction from both ends

Work before contracting the extremes. Let $`G`$ be the complete graph on
$`[0,m]`$ with lengths as colors and let $`Z_m=Z(G)`$. Take the
[pieces](#merging-parallel-edges) for the family of non-rainbow cycles.
Each is a product $`(\partial C)*w`$ with $`w\in Z(G/C)`$.

The open two-ended induction asks whether two types of chains span $`Z_m`$.

- pieces of non-rainbow cycles through 0 or $`m`$;
- shorter-interval forest cycles attached as a leaf at either end. For the
  endpoint $`m`$ these are $`\sum_i \{i,m\}*w_i`$ with
  $`w_i\in Z_{m-1}`$ and $`\sum_i w_i=0`$, and there is a reflected version
  at 0.

If $`Z_{m-1}`$ is spanned by non-rainbow cycle pieces, then the leaf terms
also lie in the span of such pieces at $`m`$, by expanding them as
$`(\{i,m\}+\{0,m\})*w_i`$. Spanning by pieces fills the top forest cycles in
the one-cycle complex. The vanishing in the uncontracted complex implies
the vanishing for $`K_m`$ via the link of the unique longest edge
$`\{0,m\}`$. [[5, §2aa and §2ai]][ref]

The two-ended step passed the exact tests through $`m=8`$ (nine labels).
The one-ended version already misses two dimensions at $`m=6`$. Keeping
only cycles with a repeated length incident to an endpoint also fails at
$`m=6`$, and adding all repetitions of length 1 still misses 14 dimensions
at $`m=8`$. Using every endpoint cycle of at most six edges sufficed at
$`m=7,8`$. An all-size proof would need to account for repeated lengths on
interior edges.
[[5, E122–E125]][ref]

## Computational checks

For homology, the source computes
$`\widetilde H_{N-2}(\Delta_N)=0`$ through 13 vertices. It also finds
shellings of the subcomplex of $`\Delta_N`$ with at most $`N`$ edges
through 10 vertices. [[5, §2w and §2y]][ref]

The [recursion on spokes](#merging-parallel-edges) proves vanishing
through **14 vertices**. The [checker][pieces] replays the two children
of every branch, without memoization. The [certificate][hints] saves
only the exceptions to a default ordering. A block starts with a row
of the table below, then gives pairs of indices for the branching node
and the spoke in its local ordering. Count both from zero. Visit
branching nodes in preorder, contraction before deletion. A node
without a hint uses the first spoke.

| Vertices | Leaves | Hints |
| ---: | ---: | ---: |
| 4 | 1 | 0 |
| 5 | 3 | 0 |
| 6 | 8 | 0 |
| 7 | 42 | 0 |
| 8 | 147 | 0 |
| 9 | 542 | 1 |
| 10 | 2,014 | 5 |
| 11 | 8,639 | 16 |
| 12 | 34,469 | 108 |
| 13 | 146,712 | 278 |
| 14 | 632,119 | 1,169 |

The ordering tries to remove spokes that participate in few allowed
cycles. Score a spoke by summing the sizes of its sets $`D_{ij}`$,
counting only lengths still present in the interior clique and scoring
$`\top`$ as the number of interior vertices. Prefer smaller scores,
then longer spokes, then insertion order. A merged class takes the
length of its new spoke. Backtracking among the first three choices
sufficed to find these proofs. The validity of a proof is independent
of the search.

```sh
cd scripts/graceful-sliding
clang++ -O3 -std=c++20 check_pieces.cpp -o /tmp/check_pieces
/tmp/check_pieces piece_choices.txt
```

There is also a finite check of the
[rank-one theorem](#links-of-rank-one) through **36 vertices**.
The [link checker][links] uses the reduction to at most two labels
and a Boolean satisfiability solver. It is independent of the
induction forcing the leaves. It tries each possible $`B`$ up
to reflection, including the singleton cases next to an extreme.
There are 113 choices on 36 vertices.

For each length assigned to the tree on $`A`$ it chooses the edge and
a cut of $`A`$. That edge must be the unique pair of its length
crossing the cut, and every other chosen edge stays on one side.
These equations pair the cuts and chosen edges by an identity matrix,
so the edges are independent and give a tree. For a nonperiod $`d`$
the checker orients the cut by marking the part $`D_d`$. No marked
label has a contact of length $`d`$, and every contact at a marked
label must have the color of $`d`$. It requires both colors, with
length 1 red. Each failure would give a satisfying assignment by
the rank-one reduction. All instances were unsatisfiable.

```sh
uv run scripts/graceful-sliding/check_links.py --max-vertices 36
```

The [small checker](../../scripts/graceful-sliding/check_small.py) enumerates
all position vectors for the slide graph. In homology mode it enumerates
the good trees, adds one edge at a time, and takes the binary rank of the
boundary matrix. Any unicyclic set contributing a nonzero column contains a
good tree, so this finds every such column. Reproduce the small checks with

```sh
uv run scripts/graceful-sliding/check_small.py --max-vertices 10
uv run scripts/graceful-sliding/check_small.py --homology
```

The direct slide enumeration gives one component at every order through 10,
including all 23,576 trees at order 10. For the two presentations of the
homology at even orders, the checker gives the following counts. A singleton
boundary count is the number of distinct trees occurring alone in a column.

| Order | Trees (1) | Singletons (1) | Trees (2) | Singletons (2) | Dimension |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 0 | 0 | 1 | 1 | 0 |
| 6 | 6 | 6 | 12 | 12 | 0 |
| 8 | 700 | 586 | 1,181 | 990 | 0 |

[hints]: ../../scripts/graceful-sliding/piece_choices.txt
[links]: ../../scripts/graceful-sliding/check_links.py
[pieces]: ../../scripts/graceful-sliding/check_pieces.cpp
[ref]: references.md
