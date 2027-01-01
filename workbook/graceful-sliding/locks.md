# Locks and active lengths

- [Overview](#overview)
- [Forests with a missing length](#forests-with-a-missing-length)
- [Locks involving the unit edge](#locks-involving-the-unit-edge)
- [Projecting away other lengths](#projecting-away-other-lengths)
- [How many lengths must be active?](#how-many-lengths-must-be-active)
- [Computational checks](#computational-checks)
  - [Transfers from the two singleton
    shapes](#transfers-from-the-two-singleton-shapes)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

A failure of the conjecture would require locks involving [every
length](#projecting-away-other-lengths) below $`N/8`$. In fact, [counting
pairs](#how-many-lengths-must-be-active) gives at least
$`N^2/1280-O(N^{3/2})`$ different pairs of missing lengths. Each of lengths 1
through 5 would have at least $`N/4-O(N^{2/3})`$ partners.

Through 12 vertices, [transfers](#transferring-a-lock) open every lock.
For the [two singleton shapes](#transfers-from-the-two-singleton-shapes),
the first sometimes needs a change of the missing length in this test.
The second always passes with that length fixed in the range checked.

**Builds on** the [projection theorem](projection.md#the-longest-free-edge).

## Forests with a missing length

For $`D\subseteq[1,N]`$, let $`G_D`$ be the graph of forests on $`[0,N]`$
with one edge of each length in $`D`$ and no others. Two forests are adjacent
if they differ in one edge.

**Theorem.** *If $`D\subsetneq[1,N]`$ then $`G_D`$ is nonempty and connected.*
Use the common-extension argument of [[3, §3]][ref], with a shorter
count for the tight step from [[9, Lemma 3]][ref].

Fix $`j\ge1`$ and take $`D'\subseteq[j+1,N]`$. A forest of lengths $`D'`$
has at least $`j+1`$ components. Since the length-$`j`$ edges form $`j`$
residue-class paths, some length-$`j`$ edge joins two of its components.
In particular, an acyclic choice of all the longest lengths extends to a
gracefully labeled tree by adding lengths in descending order.

To lift an adjacency of $`G_{D'}`$, we need one length-$`j`$ edge that works
on both sides. Write the adjacent forests as $`F=\Psi+e`$ and
$`F'=\Psi+e'`$, and let $`q`$ be the number of components of $`F`$. On the
$`q+1`$ components of $`\Psi`$, merge the ends of each of $`e,e'`$. Any
length-$`j`$ edge across the resulting partition is legal in both forests.
There are at least $`q-1`$ blocks, so one exists when $`q\ge j+2`$, or when
$`e,e'`$ merge the same two components.

The only other case is $`D'=[j+1,N]`$. Suppose $`j\ge2`$ and no common
extension exists. The merged partition has at least $`j`$ blocks, and
each residue class lies in one block. But the edge of length $`j+1`$
puts two different residues together, a contradiction.

Now induct by adjoining $`j=\min D`$ to $`D'=D\setminus\{j\}`$. Completions
of any one forest form a clique, and the common extension lifts every step
of a path in $`G_{D'}`$. The sole exception to the common-extension argument
occurs when the resulting set of lengths is all of $`[1,N]`$.

As a consequence, any two gracefully labeled trees on $`[0,N]`$ are joined
by same-length exchanges through forests if the extra label $`N+1`$ is
allowed. The missing length on the larger interval is $`N+1`$.

Another useful count comes from the enumeration of graceful trees
[[10, §5]][ref]. After contracting $`\{0,N\}`$, the edges in any set
of $`k`$ remaining lengths have graphic rank at least
$`\min(2k,N-1)`$. The proof reads the component names as a word in
which each of these lengths is a period. This gives short augmenting
paths for a rainbow forest, but an augmentation can temporarily use a
length twice. The projection theorem below instead keeps track of when
two choices have the same completion.

## Locks involving the unit edge

Delete the unit edge from a gracefully labeled tree. Every forest in
$`G_{[2,N]}`$ occurs, since the path of unit pairs crosses its two components.
Each fibre of this projection is a clique. An exchange in $`G_{[2,N]}`$
lifts to a single slide exactly when the two forests admit a common unit
edge.

To describe the obstruction, take a forest $`\Phi`$ using every length
except 1 and $`d`$. It has three components. A completion chooses one join
between components of each missing length, with the two joins distinct.
The graph of completions under slides of these two lengths is disconnected
exactly when the two sets of available joins coincide and have size two.
Call such a forest *locked*. Indeed, for equal sets of size three, the ordered
pairs of distinct joins form a six-cycle. If the sets differ, use a join
available in one set only to connect every completion by changing one
coordinate at a time. A singleton set fixes one of the joins.

**Equivalent problem.** *For every locked forest, the two ways to assign its
joins to the missing lengths are connected in the full slide graph.* A
component cut in $`\mathcal S_N`$ would project to a cut in the connected
$`G_{[2,N]}`$. A projected edge crossing the cut must have completions on
opposite sides. Those completions can differ only in lengths 1 and $`d`$,
so their common forest is locked. Conversely, connectivity would join all
completions. The same reduction works with length 2 in place of the unit
edge, since a forest missing only length 2 contains a unit edge and hence
its two components cannot be the parity classes. [[3, §4]][ref]

**Test case.** On $`[0,6]`$, abbreviate $`\{i,j\}`$ as $`ij`$. The forest
$`\Phi=\{06,05,26,03\}`$ is locked for 1 and 2. Its two classes contain
$`T=\Phi+\{13,34\}`$ and $`T'=\Phi+\{24,01\}`$. Both missing lengths can
attach each of the singleton components $`\{1\}`$ and $`\{4\}`$ to the
large component. Neither length joins the two singletons directly.
Even freeing any one additional length leaves $`T`$ and $`T'`$ disconnected
under the allowed slides. This is [[3, Example 4.5]][ref]. Here is a
route that illustrates how to change the missing length.

```math
\begin{gathered}
34\to45,\quad 03\to14,\quad 45\to23,\quad 13\to24, \\[2pt]
26\to15,\quad 14\to03,\quad 23\to12,\quad 15\to26,\quad 12\to01.
\end{gathered}
```

### Transferring a lock

Instead of looking for a path that opens one lock outright, we can
ask when opening one would open another. The following test takes
the transfer principle of [[5, Proposition 12.51(d)]][ref] and uses
all slides of three lengths to find such implications.

From a lock missing $`1,d`$ remove an edge of length $`k\ne N`$.
Contract the resulting four components. Form the graph of triples of
joins of lengths $`1,d,k`$ that give a tree on these four vertices.
There are at most six possible joins for each length. Connect triples
that differ in one coordinate. This small graph records exactly the
components under the three free lengths. Parallel choices for the same
join can be interchanged at any time.

Fixing a particular $`k`$-edge leaves the original two classes. Mark
the lock by the unordered pair of components of the triple graph
containing them.

- If these components coincide, the lock opens directly.
- If another lock over this same four-component forest has the same
  mark, then the first lock opens if and only if the second opens.
  Indeed, paths in the triple graph join their classes in pairs.
  The other lock may fix a different $`k`$-edge or fix a $`d`$-edge,
  changing the missing lengths to $`1,k`$.

One may now chain these implications through different four-component
forests. Every chain ending at a direct opening gives a proof by
ordinary slides. For example, in the seven-label test case, freeing
length 3 transfers the lock to one with positions
$`e_2=24,e_4=26,e_5=05,e_6=06`$, missing 1 and 3. Freeing length 4
then opens this new lock, as witnessed by the last five slides
of the displayed path.

**Open question.** Does every lock have such a chain? A negative answer
would still leave the possibility of a route through larger sets of
free lengths.

Through 12 vertices the answer is yes, even for locks missing any two
lengths. For locks with [two singleton
ends](unit-edge.md#checking-locks-with-two-singleton-ends) nearly all chains
can stay within locks of this kind.

### Which missing lengths could fail?

Call a lock *bad* if its two classes are in different components
of $`\mathcal S_N`$. Call $`d`$ *active* if some lock missing $`1,d`$
is bad. The ends of a lock are the two components $`A,B`$ with
no available join to one another. Call the third component $`R`$.
Both missing lengths join $`A`$ to $`R`$ and $`B`$ to $`R`$.

**Bridge test.** *Suppose a bad lock $`\Phi`$ is missing $`1,d`$.
Take $`a\in A,b\in B`$ and let $`k=|a-b|`$. If $`k`$ is inactive,
then $`e_k`$ is a bridge even after adding to $`\Phi`$ all edges
of length $`d`$. Replacing $`e_k`$ by $`ab`$ gives another bad lock
missing $`1,d`$.*

To prove this, color each forest missing just the unit edge by the
component of its completions. Exchanging length $`k`$ cannot change
this color, by inactivity and the equivalent problem. Put
$`\Phi'=\Phi-e_k+ab`$. For each length-$`d`$ join $`u`$ of $`\Phi`$,
the set $`\Phi+ab+u`$ is a tree. Thus $`\Phi'+u`$ is a forest and
has the color of $`\Phi+u`$. The joins to $`A`$ and $`B`$ give
different colors. Hence $`\Phi'`$ is bad and these two kinds of joins
must still be distinct in it.

- If $`e_k`$ splits $`R`$ into $`X,Y`$, the length-$`d`$ joins
  from $`A`$ all go to one part, say $`X`$, and those from $`B`$
  to $`Y`$. There is no length-$`d`$ or unit edge between $`X,Y`$,
  since these are now the ends. So the bridge separates $`A\cup X`$
  from $`B\cup Y`$.
- Otherwise say $`e_k`$ splits $`A`$ into $`X,Y`$ with $`a\in X`$.
  All length-$`d`$ joins from $`A`$ to $`R`$ must start in $`Y`$,
  since $`X`$ has merged with $`B`$. There is no length-$`d`$ edge
  between $`X,Y`$ by the new lock, or between $`X,B`$ by the old
  one. So the bridge separates $`X`$ from the rest.

In particular these bridges survive contraction of every residue
class modulo $`d`$. There are at most $`d-1`$ distinct inactive
distances between the ends. None can be a multiple of $`d`$.

**Gap test.** *If $`a<b`$ have only labels of $`R`$ strictly between
them and $`b-a>d`$, then $`b-a`$ is active.* Indeed, $`a+d,b-d`$
are in the intervening run. Their length-$`d`$ contacts to $`a,b`$
exclude a split of either end in the bridge test. A split of $`R`$
would put these two labels on opposite sides with no unit edge
between the sides, impossible within a run.

Thus in a bad lock at the **largest** active length the minimum
distance between ends is smaller than the missing length. At the
**smallest** active length it must be larger, by the
[projection theorem](projection.md#the-longest-free-edge) as shown below.

## Projecting away other lengths

Fix $`1\le a<N`$. Delete the edge of length $`a`$ and consider
the resulting graph of forests, with the usual same-length
exchanges. A forest using all lengths but $`a`$ is *usable* if
some length-$`a`$ pair joins its two components. These are
exactly the forests in the image of the projection.

**Projection with one length omitted.** *The usable forests
are connected by exchanges through usable forests if either*

- *$`a\le5`$ and $`N\ge2a-1`$, or*
- *$`N>8a`$.*

Consequently, in any disconnection of the full slide graph,
**each** such $`a`$ occurs in a bad lock. Here the two missing
lengths can be any $`a,b`$. We require that both lengths give
the same two joins on three components, and that interchanging
the joins changes the global component. Indeed the projection
has clique fibres, so the [unit edge argument](#locks-involving-the-unit-edge)
applies verbatim.

### When every forest is usable

Suppose $`F`$ is unusable. Each residue class modulo $`a`$ lies
in one component. Neither component can consist of just one class
when $`N\ge2a-1`$. Such a class has $`b\ge2`$ labels, but its
tree would need $`b-1`$ lengths among $`2a,3a,\ldots,(b-1)a`$.
This settles $`a\le3`$, including the case in [[5, Proposition
12.35]][ref]. For $`a=4`$ the residues must split into two pairs.
Length 1 requires an adjacent pair and length 2 an opposite pair,
impossible.

For $`a=5`$ write $`N=5q+t`$, $`0\le t<5`$. The smaller set
of residues is $`Y=\{r,r+h\}`$ with $`h=1`$ or 2, taking the
arithmetic modulo 5. In the other component put

```math
 U=\{r+2h,r+4h\}.
```

Every length congruent to $`\pm2h`$ must join the two classes
in $`U`$. If they have $`s`$ labels in all, they give at most
$`s-1`$ distances. Indeed subtracting two progressions of step 5
gives a progression of $`s-1`$ terms. Conversely every distance
between them is one of the required lengths. Thus exactly
$`s-1`$ lengths occur and their edges form a tree on those labels.

In particular the number of residues of $`U`$ in $`[0,t]`$ must
exceed by one the number of residues $`\pm2h`$ in $`[1,t]`$,
by counting the labels and lengths beyond the first $`5q`$.
For $`t=0`$ this puts 0 and $`N`$ in the tree just found, so
length $`N`$ makes a cycle. For $`t=4`$ the count is impossible.

Here are the remaining cases up to reflection, requiring also that
0 and $`t`$ belong to the same component. In the last column $`u`$
denotes the contraction of the tree on $`U`$. For every listed
offset $`j`$, all possible pairs of length $`N-j`$ within the
components have both ends among the displayed vertices.

| $`t`$ | $`Y`$ | $`U`$ | Offsets $`j`$ | Vertices |
| --- | --- | --- | --- | --- |
| 1 | 2, 3 | 1, 4 | 0, 1, 2 | $`u,0,N-1`$ |
| 1 | 2, 4 | 0, 1 | 1 | $`u`$ |
| 2 | 3, 4 | 0, 2 | 1, 2, 3 | $`u,1,N-1`$ |
| 3 | 2, 4 | 0, 1 | 0, 1 | $`u,N`$ |
| 3 | 0, 3 | 1, 2 | 1 | none |

These checks use just the pairs $`i,N-j+i`$ for $`0\le i\le j`$.
None of the listed lengths was used in the contraction, and in
each row they require more edges than a forest permits.

### A sharp cutoff at five

For **every** $`a\ge6`$ there are unusable forests at arbitrarily
large orders. Take $`N=qa-1`$ for $`q\ge2`$ and let one tree
consist of the labels congruent to 1 or 2 modulo $`a`$. Join 1
to every label congruent to 2, and 2 to every other label
congruent to 1. This uses exactly the lengths congruent to
$`\pm1`$, except $`N`$.

In the other tree, join $`a-3`$ to all labels congruent to $`-1`$.
This uses every length congruent to 2. Put the edge of length
$`a-3`$ at $`\{3,a\}`$ and all other remaining lengths except
$`a`$ at 0. To see the tree, start with $`0,N,a-3`$ in a path.
The other labels congruent to $`-1`$ hang from $`a-3`$. Label 3
is either $`a-3`$ or joined to 0, so $`a`$ can hang from 3.
All unaccounted labels hang from 0.

Thus one cannot just take a path through all forests missing
a length. We give two ways around this problem. The first gives
the linear bound. The second allows fixed edges under different
hypotheses.

### A linear bound for projection

Here is a form that allows some fixed edges. Fix a forest of
distinct lengths consisting of the longest edge and $`f`$ others. Let
$`a,j`$ be distinct unfixed lengths. Write $`E_i`$ for all edges
of length $`i`$ and $`E_I`$ for their union over $`i\in I`$.
Make two assumptions after contracting the fixed edges.

- $`E_j`$ is connected and spanning.
- For every nonempty proper subset $`I`$ of the unfixed lengths,
  $`E_I`$ has graphic rank at least $`|I|+1`$.

**Claim.** *If $`N>8(a+f)`$ then the usable forests with
these fixed edges are connected.* Taking $`f=0,j=1`$ gives the
second bound in the theorem for $`a>1`$, by the
[rank bound](#forests-with-a-missing-length). For $`a=1`$
every forest is usable.

First omit **both** $`a,j`$. Keep precisely the forests $`F`$
in which some edge of $`E_a`$ joins distinct trees. These have
three trees, including the fixed edges in the count. They are
connected by exchanges. Indeed the sets of unfixed edges that
are independent and leave such a join form a matroid. Its rank
on $`S`$ is

```math
 \min\{r(S),r(S\cup E_a)-1\},
```

where $`r`$ is graphic rank after the contraction. For instance,
use oriented incidence vectors over the reals and quotient
by a generic line in the span of $`E_a`$. The line
lies in the span of $`S`$ exactly when that span contains all
of $`E_a`$, since there are only finitely many sets $`S`$.
This gives the formula. For any nonempty set $`I`$ of the
remaining lengths, apply the second assumption to $`I`$ and
$`I\cup\{a\}`$. The new rank on $`E_I`$ is at least
$`|I|+1`$. Thus the
[homological argument](homology.md#the-homology-reduction) on this matroid's
independence complex gives connectivity.

Write $`c(S)`$ for the number of components of $`S\cup E_a`$
before contraction, including the fixed edges in $`S`$.
Each $`F`$ has $`c(F)=1`$ or 2. In the first case we can add
any length-$`j`$ edge between trees, and in the second we can
add any length-$`j`$ edge between the two components of
$`F\cup E_a`$. These are precisely the usable extensions.
They exist by the first assumption and form a clique. Give
$`F`$ the value of their component in the usable graph.

### Two ways a value could change

Suppose adjacent $`F=Q+e_k`$ and $`F'=Q+e'_k`$ have different
values. Choose such a pair minimizing $`c(Q)`$. The forest
$`Q`$ has four trees and $`1\le c(Q)\le3`$.

- If $`c(Q)=1`$, both sides have a common extension. Indeed
  identifying the ends of both $`e_k,e'_k`$ still leaves at
  least two blocks, and $`E_j`$ crosses these blocks.
- If $`c(Q)=2`$, the same argument works if both edges cross
  the two components. If neither crosses, we can use any
  length-$`j`$ edge across them. Hence just one crosses, say
  $`e'_k`$.
- If $`c(Q)=3`$, the two edges must give distinct joins of
  components. Otherwise both sides allow any length-$`j`$
  edge across the same cut.

Thus $`c(F)=2`$. Name the trees of $`F`$ by $`X,Z,H`$, so
that the components after adding $`E_a`$ are $`G=X\cup Z`$
and $`H`$. In both cases $`e'_k`$ crosses from $`G`$ to $`H`$.
Choose the names so that its endpoint in $`G`$ is $`x_0\in X`$.
When $`c(Q)=2`$, **every** length-$`j`$ edge across this cut
must go from $`X`$ to $`H`$. One from $`Z`$ to $`H`$ would
work on both sides since $`c(F')=1`$.

Choose a set $`C`$ of at most $`a-c(Q)`$ lengths of $`Q`$
whose edges together with $`E_a`$ give the same components as
$`Q\cup E_a`$. Just take a spanning forest on the residues
modulo $`a`$. Let $`L`$ consist of $`C`$, the $`f`$ extra
fixed lengths and $`j,k`$, and put $`b=a+f`$. Thus $`|L|\le b`$.

### Counting the displaced labels

**Restriction.** *All distances between $`Z`$ and $`H`$
belong to $`L`$.* Suppose $`z\in Z,y\in H`$ give a distance
$`h`$ outside $`L`$. It is neither $`a`$ nor $`N`$, since
these cannot cross the cut. Replace $`e_h`$ by $`zy`$ on
both sides. These are forests, since even in $`Q+e'_k`$
the tree containing $`z`$ is separate from $`H`$.
Deleting $`e_h`$ preserves the components after adding $`E_a`$
by the choice of $`C`$. Hence both new forests have values.

Both replacements preserve the values as well. If $`c(Q)=3`$,
this follows from minimality, since $`c(F-e_h)=c(F'-e_h)=2`$.
If $`c(Q)=2`$, use $`c(F'-e_h)=1`$ on the primed side.
On the other side a length-$`j`$ edge from $`X`$ to $`H`$
works before and after the replacement. This contradicts
minimality since $`zy`$ decreases $`c(Q)`$.

Let $`U`$ be the set of all labels whose distances to **every**
member of $`H`$ belong to $`L`$. Thus $`Z\subseteq U`$.
Counting signed differences gives

```math
 |Z|+|H|-1\le |U|+|H|-1\le |U-H|\le 2b.
```

Here $`U-H`$ denotes the difference set. Fix $`z\in Z`$ and
this time take all $`x\in X`$ giving $`h=|x-z|`$ outside
$`L\cup\{a\}`$. Again $`h\ne N`$. Replace $`e_h`$ by
$`zx`$ on both sides. The new edges join separate trees on
each side. The same proof preserves both values, using any
length-$`j`$ edge across $`G,H`$ on the unprimed side when
$`c(Q)=2`$. The new common forest must have the same component
partition after adding $`E_a`$, by minimality and the retained
edges in $`C`$. In particular we can use the **same** $`C,L`$
for the new pair.

The edge $`e_h`$ cannot be in $`H`$. Then the unprimed forest
would have $`G`$ as its single tree on one side, forcing
$`|G|\le2b`$ by the restriction for the new pair. But
$`|H|\le2b`$ already. Root $`X`$ at $`x_0`$ and $`Z`$ at
$`z`$. If $`e_h`$ lies in $`Z`$, its child endpoint lies in
the new tree separate from $`x_0`$. If it lies in $`X`$,
the child endpoint is again separate from $`x_0`$, whether
or not the detached branch takes $`Z`$ with it. In both cases
this endpoint belongs to $`U`$ by the restriction for the
new pair. It differs from $`z`$.

Distinct lengths give distinct child endpoints, and each
length accounts for at most two choices of $`x`$. Hence

```math
 |X|\le 2(b+1)+2(|U|-1)\le6b+2-2|H|.
```

Adding $`|Z|+|H|\le2b+1`$ gives $`N+1\le8b+1`$, a
contradiction. Thus every exchange preserves the value, proving
the claim.

### Connecting the residues of a second length

We can drop the spanning assumption on $`E_j`$ in exchange
for some rank. Again fix the longest edge and $`f`$ others
in a forest of distinct lengths. Let $`j`$ be the least
unfixed length different from $`a`$, so $`j\le f+2`$.
Write $`m=N-1-f`$ for the number of unfixed lengths.

**Claim.** *The usable forests with these fixed edges are
connected if $`N>8(a+f+j)`$ and for every nonempty subset
$`I`$ of the unfixed lengths we have*

```math
 r(E_I)\ge\min(|I|+j,m)
```

*after the fixed edges are contracted.*

Take a usable forest $`F`$. We can arrange that $`F\cup E_j`$
is connected. Otherwise the two trees of $`F`$ are still
separate on adding $`E_j`$. Keep at most $`j-2`$ edges of
$`F`$ witnessing this partition on residues modulo $`j`$,
and at most $`a-1`$ witnessing connectivity on residues
modulo $`a`$. The distances between the trees number at least
$`N/2`$, by counting signed differences. Choose one avoiding
the two lists of lengths, the fixed lengths and $`a,j`$.
Move that edge between the trees. This preserves usability
and gives the desired connectivity.

After contracting the fixed edges and $`E_j`$, we can now
choose a spanning tree $`S`$ from $`F`$. It has at most
$`j-1`$ edges, all of unfixed lengths other than $`a,j`$.
With $`S`$ also fixed we can apply the
[linear bound](#a-linear-bound-for-projection). Indeed $`E_j`$
now spans, and the rank hypothesis survives with surplus one
on proper subsets of the remaining lengths. Thus all usable
forests containing $`S`$ are connected.

It remains to compare any two choices $`S,S'`$. Build a third
spanning tree $`T`$ with fresh lengths other than $`a,j`$,
so that each of $`S\cup T`$ and $`S'\cup T`$ is a forest
with the original fixed edges, before contracting $`E_j`$.
At each step partition the labels into two nonempty sides
respecting all components of the fixed edges, $`E_j`$ and
$`T`$ so far, taken together. We want an edge across these
sides.

In the union of the fixed edges, $`S,S'`$ and the current
$`T`$, there are at most $`p=1+f+3(j-1)`$ edges. Choose
one label per component of this union, meeting both sides.
This is possible since there are at least two components.
There are at least $`N+1-p`$ chosen labels. Again by signed
differences there are at least $`(N-p)/2>p+2`$ distances
between chosen labels on opposite sides, using $`j\le f+2`$.
So we can add an edge as required.

Exchange from $`S`$ to $`T`$ one edge at a time by ordinary
spanning tree exchange, and likewise from $`S'`$ to $`T`$.
Two consecutive choices have a union of at most $`j`$ edges.
This union extends to a full tree by the rank hypothesis and
Rado's theorem. Indeed contraction loses at most the number
of prescribed edges. Deleting length $`a`$ gives a usable
forest common to both choices. This proves the claim.

### Getting around one unusable forest

For the argument with fixed edges in the
[density theorem](#how-many-lengths-must-be-active), it helps
to have a proof that does not need a connected spanning length
among those left free.

Let $`N\ge2a^2+3a-2`$, $`a\ge6`$. Write $`X,Y`$ for the trees
of an unusable forest $`F`$ and $`E_a`$ for all pairs of length
$`a`$. In a graph containing $`E_a`$ there are at most $`a`$
components before adding any further edges. More particularly,
after contracting $`E_a`$ at most $`a-2`$ edges of $`F`$ can be
bridges, even if we first remove some edges of $`F`$. The two
trees are still separate.

Say a length $`k`$ of $`F`$ gives a *repair* if

1. there is a pair of length $`k`$ between $`X,Y`$, and
2. the edge $`e_k`$ is not a bridge in $`F\cup E_a`$.

For such a length, replacing $`e_k`$ by **any** pair as in 1
gives a usable neighbor. Indeed $`e_k`$ separates the ends of a
pair $`x,x+a`$ in its own tree, by 2. This pair still crosses
the cut after the replacement. Conversely every usable neighbor
arises this way, since an internal exchange leaves the partition
unchanged. All repairs at one length give a clique.

**Each tree has a repair.** Let $`p`$ be the least positive
period of the cyclic binary word of memberships on the $`a`$
residues. Thus $`p\mid a`$. Each tree contains at least two
residue classes modulo $`p`$, by the same count of lengths as
before, since length $`a`$ is missing. Put $`b=\lfloor N/p\rfloor`$.
Each tree has at least $`2b-1`$ edges. A length $`k\le N-p+1`$
without a pair between the two trees is divisible by $`p`$, by
checking starts $`0,\ldots,p-1`$. This excludes at most $`b-1`$
lengths of $`F`$. There are only $`p-1`$ longer lengths and
at most $`a-2`$ bridges. The claim follows from

```math
 2b-1>(b-1)+(p-1)+(a-2).
```

**Joining repairs.** It now suffices to connect any two repairs
at lengths $`k,l`$ whose original edges belong to different trees.
Choose pairs $`x,x+a`$ in $`X`$ and $`y,y+a`$ in $`Y`$ separated
by $`e_k,e_l`$, respectively.

Put $`M=\lfloor(N-a)/2\rfloor`$. For each pair separately,
choose a direction in which both labels can be translated by
every distance up to $`M`$ without leaving the interval.
Consider the residues modulo $`a`$ of distances taking the first
pair into $`Y`$ in its chosen direction. There are as many as
there are residues in $`Y`$. For the second pair there are as
many as there are residues in $`X`$. Neither set contains 0,
so they intersect.

A common residue gives at least $`a+1`$ lengths in $`[1,M]`$,
since $`M\ge a^2+a-1`$. Choose one, $`c`$, different from $`k,l`$
and with $`e_c`$ not a bridge in

```math
 (F-e_k-e_l)\cup E_a .
```

This is possible by the bridge count. In particular $`c`$ gives
a repair. We can join the repairs at $`k,c`$ through usable forests.
Fix a replacement pair for $`k`$. Choose one of the two pairs of
length $`c`$ starting at $`x,x+a`$ and going into $`Y`$, taking
the one whose start lies on the other side of $`e_k`$ from the
$`X`$ endpoint of the replacement.

Both replacements can be made together. They give distinct joins
on the components of $`F-e_k-e_c`$, so the result is a forest.
Adding $`E_a`$ connects it, since even before adding the two new
pairs it connects each of $`X,Y`$ internally. Thus we have a
path between the two cliques through a usable forest. Use
$`y,y+a`$ in the same way to join the repairs at $`l,c`$.

### Passing two consecutive unusable forests

Let adjacent unusable forests be $`F=H+e_j`$, $`F'=H+e'_j`$.
The graph $`H\cup E_a`$ has two or three components, each a union
of residues. Choose two components that stay separate in both
$`F,F'`$. With three components take the unused join, choosing
either if there are two.

Take one residue in each of these two components. As before
there is a length $`c\ne j`$ with the prescribed nonzero
difference modulo $`a`$ such that $`e_c`$ is not a bridge of
$`H\cup E_a`$. We may take $`c\le M`$, so a pair of this length
joins the chosen residues, starting in $`[0,a-1]`$. Replacing
$`e_c`$ by that pair in both forests gives adjacent usable
neighbors.

Now take a path in the [full forest graph](#forests-with-a-missing-length)
between two usable forests. Replace each step between unusable
forests by the corresponding step between usable neighbors. At
each unusable forest connect the chosen neighbors by the preceding
argument. This proves connectivity under the quadratic bound.

## How many lengths must be active?

Fix a length $`a<N`$. Call $`d`$ a *partner* of $`a`$ if some lock
missing $`a,d`$ has completions in different global components.
For $`a=1`$ the partners are precisely the active lengths. Write
$`D`$ for the partner set and $`t=|D|`$.

**Density theorem.** *If $`\mathcal S_N`$ is disconnected, then*

```math
 t\ge\frac{N-8a}{40}-\frac{3\lceil\sqrt N\rceil+8}{5}.
```

*For the shortest lengths we have the additional bounds*

```math
 \begin{aligned}
 t&\ge N/4-O(N^{2/3}) &&(1\le a\le5), \\[3pt]
 t&\ge\frac{N-2a^2}{4a}-O((N/a)^{2/3}) &&(6\le a<N).
 \end{aligned}
```

*The constants are absolute.*

In particular a failure needs at least
$`N^2/1280-O(N^{3/2})`$ distinct **pairs** of missing
lengths in bad locks. Sum the first bound through
$`\lfloor N/8\rfloor`$ and count each pair at most twice.

We first put aside a few more lengths, making sure that enough
choices of the other edges extend to trees. Then we connect
positions of a partner using short paths whose lengths are all
different.

### Putting aside lengths of low rank

We give two versions of the argument. In each suppose for a
contradiction that the indicated inequality holds.

- For the first bound take $`w=\lceil\sqrt N\rceil`$ and assume
  $`N>8(a+5t+3w+8)`$. Set $`R=t+3`$ and $`T=a+2R+2w`$.
- For the additional bounds use $`r=1,B=0`$ for $`a\le5`$,
  and $`r=a,B=2a^2`$ otherwise. Put
  $`s=\lceil(N/r)^{1/3}\rceil`$. Assume
  $`N\ge B+4rt+64rs^2`$, so $`s\ge64`$ and $`t\le s^3/4`$.
  Set $`w=s^2,R=2s,T=12rs^2`$.

Here $`R`$ is the rank surplus needed later, $`T`$ a lower
bound on the number of lengths we leave free, and $`w`$ the
number of lengths used for counting symbols.

Take a bad lock missing $`a,d`$, which exists by the
[projection with one length omitted](#projecting-away-other-lengths).
Keep fixed the edges of lengths in $`(D\setminus\{d\})\cup\{N\}`$
of this lock. These form a forest $`Q`$ with $`t`$ edges. Write

```math
 I=[1,N-1]\setminus D,\qquad M=|I|=N-1-t.
```

Build up a set $`J\subseteq I`$, initially empty, writing
$`j=|J|`$. Add to $`Q`$ the actual edges of the lock at the
lengths in $`J`$, giving $`Q'`$. Rank in the following rule means
graphic rank after contracting $`Q'`$.

As long as possible, add to $`J`$ a nonempty set $`K`$ of lengths
from $`I\setminus J`$ with

```math
 j+|K|\le M-T,\qquad
 \mathrm{rank}\,(E_K)\le |K|+R,
```

where $`E_K`$ consists of **all** positions of these lengths.
Such a set avoids $`a`$. Its rank would otherwise be at least
$`N+1-a-t-j`$ from the residue paths of length $`a`$, too high
since $`T\ge a+R`$. Thus the actual edges we need are present.

After every addition the positions of **each** length in $`J`$
have rank at most $`R`$. For the new lengths this follows by
contracting $`|K|`$ independent edges in $`E_K`$. The old ranks
can only decrease.

**Counting symbols.** Read the components of $`Q'`$ as symbols
on the interval. Mark each label incident to at least $`w`$
different lengths of $`J`$, counting also positions inside one
component. The number $`b`$ of symbols on marked labels satisfies

```math
 b\le 2R+(t+j)/w.
```

Indeed, at any marked label all the $`w`$ smallest lengths
of $`J`$ are available. Choose one such label per marked
symbol, and one edge of each of those lengths there. Each
length has nonloops at at most $`2R`$ symbols by the rank
bound. For each symbol the loops use distinct further labels
with that symbol. These cost at most $`t+j`$ in all, proving
the inequality.

If $`j\ge w`$, the first and last $`j-w+1`$ labels are
marked, by counting the available lengths to one side. These
two intervals cannot cover the whole word, since

```math
 N+1-t-j\ge T+2>2R+N/w\ge b.
```

Thus $`2(j-w)\le t+j+b`$, also true for smaller $`j`$.
In the first version this gives $`j\le3t+6+3w`$ using
$`N/w\le w`$. In the second we get $`j\le t+3s^2`$ and
$`b\le s^2`$ using $`t\le s^3/4`$ and $`s\ge64`$. Indeed
substituting $`j\le t+2s^2+b`$ in the bound for $`b`$ gives
$`b(1-1/s^2)\le 4s+s/2+2`$.

### Assigning a value to each position

When the process stops, for every nonempty
$`K\subseteq I\setminus J`$ we have

```math
 \mathrm{rank}\,(E_K)\ge\min(|K|+R+1,M+1-j).
```

Indeed, the rule gives this up to size $`M-j-T`$.
That threshold is at least $`(N-1)/2`$ by the bounds for $`j`$.
For larger sets, [[10, Corollary 5.4]][ref] gives full rank
already after identifying $`0,N`$.

Fix any position $`u`$ of length $`d`$ joining distinct symbols.
The rank bound gives two consequences.

1. Besides $`Q'`$ and $`u`$, we can prescribe up to $`R`$ edges
   of distinct lengths from $`I\setminus J`$, subject only to
   keeping a forest. They extend to a full tree. Indeed contraction
   loses at most $`R+1`$ in the bound, and the number of remaining
   lengths is the remaining rank. Use Rado's theorem.
2. All completions of $`Q'+u`$ lie in the same global component.
   For this we prove that the usable forests missing $`a`$
   are connected with $`Q'+u`$ fixed.

**First version.** Put $`g=t+j\le4t+6+3w`$, the number of
fixed edges besides the longest one. Take the least
$`h\in I\setminus(J\cup\{a\})`$. We have $`h\le t+2`$.
Indeed none of the first $`t+2`$ lengths can be in $`J`$,
since even after contracting $`Q'`$ its rank is at least
$`N+1-(t+2)-g>R`$. After further contracting $`u`$ we have
rank surplus $`R\ge h`$ up to full rank, and $`N>8(a+g+h)`$.
Apply the [second length argument](#connecting-the-residues-of-a-second-length)
with $`h`$ as the second length.

**Second version.** First ignore usability. Every nonempty
subset of the remaining lengths other than $`a`$ has rank at
least its size plus one, after contracting $`Q'+u`$. By the
[homological argument](homology.md#the-homology-reduction) on the forest
complex, the forests of these lengths are connected by
exchanges. For $`a\le5`$ they are all usable. Otherwise
put $`f=t+j+1`$, the number of fixed edges. We have

```math
 N\ge2a^2+3a-2+2af.
```

The proof [by repairs](#getting-around-one-unusable-forest) still
works with these edges fixed. In the count for a repair in each
tree, exclude the $`f`$ fixed lengths as well. This works since
$`\lfloor N/p\rfloor`$ in that count has increased by at least
$`2f`$ over its lower bound at $`N=2a^2+3a-2`$, as $`p\le a`$.
Both uses of a prescribed residue of auxiliary lengths now
have at least $`a+1+f`$ candidates, again enough to avoid all
the fixed lengths.

**Both versions.** An exchange between usable forests here
cannot change the component of their completions. Otherwise
the two changed lengths, including the omitted one, would be
partners by the [two-join criterion](#locks-involving-the-unit-edge).
This proves the second assertion. Call the resulting component
the value of $`u`$.

### A short path with distinct lengths

Let $`W`$ consist of $`n`$ distinct integers, and let $`F`$ be
a forbidden set of $`f`$ positive lengths. Assume

```math
 f\le s^3/3,\qquad n\ge 2f+40s^2.
```

For any distinct $`p,q`$ outside $`W`$, there is a path from
$`p`$ to $`q`$ through $`W`$ of at most $`s`$ steps, of distinct
lengths outside $`F`$.

Suppose otherwise. Let $`A_i`$ consist of $`p`$ and the labels
$`x\in W`$ reachable from $`p`$ in at most $`i`$ such steps
inside $`W\cup\{p\}`$, with $`|q-x|`$ **unused** on the route.
For $`0\le i\le s-1`$ we have $`|A_i|\le2f`$ since every last
step to $`q`$ must be forbidden.

Fix $`0\le i<s-1`$, put $`A=A_i`$, $`U=W\setminus A_{i+1}`$
and fix one route for each $`x\in A`$. For each such $`x`$,
all but at most $`4i+1`$ of the differences $`y-x`$ with $`y\in U`$
lie in $`F\cup(-F)`$. Indeed a failure to extend the route
can come from $`|y-x|`$ or $`|q-y|`$ being already used, or
from $`y`$ being the midpoint of $`x,q`$. A walk suffices,
since loops can be erased.

Among the first $`s^2`$ members of $`U`$, take one $`y`$ with
at most $`(4i+1)|A|/s^2`$ exceptions as $`x`$ varies. The
differences $`y-x`$ for all $`x\in A`$ and $`z-\min A`$ for all
$`z\in U`$ above $`y`$ are distinct. Hence

```math
 |A|+|U|-s^2
 \le 2f+(4i+1)(1+|A|/s^2)\le 2f+4s^2.
```

This forces $`|A_{i+1}|\ge|A_i|+35s^2`$. Iterating to $`s-1`$
contradicts the bound $`2f`$ and proves the path assertion.

### Closing the cycle

Take two positions $`u,v`$ of length $`d`$ joining distinct
symbols of $`Q'`$. If parallel they have the same value by a
slide. If they share one symbol, join the other two by a path.
If they share none, pair the ends of $`u`$ with those of $`v`$
and make two paths. We specify the paths so that they give a
simple cycle through $`u,v`$ on the symbols.

For each path use the corresponding original labels as endpoints.

In the first version use just two steps per path. For the
intermediate label avoid the symbols of the endpoints of
$`u,v`$ and of any previous intermediate label. This costs
at most $`g+5`$ labels. Avoid the $`g`$ lengths in $`D\cup J`$
and the two lengths of a previous path, costing at most
$`4(g+2)`$ labels. Also avoid the midpoint. This is possible
since $`N>8(a+g+h)`$ and $`h\ge1`$. Length $`N`$ cannot occur
between distinct symbols. The two paths together need at most
$`4\le R`$ edges.

In the second version exclude from $`W`$ all labels with a marked
symbol, a symbol of the two edges, or a symbol on a path already
constructed. Use all remaining labels. Then

```math
 |W|\ge N+1-t-j-b-4-s\ge N-2t-15s^2.
```

Forbid the lengths in $`D`$, the smallest $`s^2`$ lengths
in $`J`$ (all of them if fewer), the direct distance between
the endpoints and any lengths of the first path when making
the second. Thus $`f\le t+s^2+s+1\le s^3/3`$ and
$`|W|\ge2f+40s^2`$.

Use the short path assertion. Any length left over from $`J`$
could only join marked labels. Indeed at either end, its
direction permits all the smaller lengths in $`J`$ as well.
Every step of the path meets $`W`$ since we forbade the direct
distance. So no length in $`J`$ occurs. Erase loops and repeated
portions on passing to symbols.

Thus in both versions the extra edges on the cycle have at
most $`R`$ distinct lengths in $`I\setminus J`$, with none
repeated. Prescribe them all together with $`u`$. They form a forest
on the symbols and extend to a tree. Slide $`u`$ to $`v`$ around the
cycle. This
equates their values, contradicting the two different values
in the original bad lock. This proves the density theorem.

## Computational checks

The [lock checker](../../scripts/graceful-sliding/check_transfers.py) builds
the four-component graphs and joins equal marks, keeping separate counts
with and without changes of the missing length $`d`$. Here *left* means
that no chain to a direct opening was found. The counts are of forests,
so each lock is counted once.

| Vertices | Locks | Direct | Left, fixed $`d`$ | Left, variable $`d`$ |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 34 | 24 | 4 | 0 |
| 8 | 188 | 136 | 8 | 0 |
| 9 | 1,180 | 880 | 16 | 0 |
| 10 | 8,120 | 6,244 | 116 | 0 |
| 11 | 60,108 | 47,460 | 184 | 0 |
| 12 | 488,152 | 390,428 | 124 | 0 |

```sh
uv run scripts/graceful-sliding/check_transfers.py --max-vertices 12
```

### Transfers from the two singleton shapes

The [singleton reduction](unit-edge.md#reduction-to-a-single-leaf) uses
two starting shapes for locks missing $`1,d`$. In **shape 1** the label
$`d`$ is isolated. In **shape 2** the label 1 is isolated, $`p_j=0`$
for every $`j>d`$ and $`d`$ is in the tree of 0. The table also counts the locks
with **two** singleton ends, which are the ones needed for [leaf
swaps](unit-edge.md#swapping-two-leaves).

An isolated label must be an end, since removing it leaves the unit path
connected after identifying the extremes. So the forest alone determines the
shape. The checker asserts that $`N-d\ge3`$ in shape 2, as [proved
there](unit-edge.md#reduction-to-a-single-leaf). Count a lock in each row it
qualifies for. Filter the **starting** locks only, allowing intermediate locks
of any shape.

| Vertices | Kind | Locks | Direct | Left, fixed $`d`$ | Left, variable $`d`$ |
| ---: | --- | ---: | ---: | ---: | ---: |
| 7 | shape 1 | 25 | 17 | 2 | 0 |
| 7 | shape 2 | 0 | 0 | 0 | 0 |
| 7 | two singletons | 34 | 24 | 4 | 0 |
| 8 | shape 1 | 97 | 67 | 2 | 0 |
| 8 | shape 2 | 4 | 4 | 0 | 0 |
| 8 | two singletons | 164 | 112 | 8 | 0 |
| 9 | shape 1 | 571 | 429 | 4 | 0 |
| 9 | shape 2 | 19 | 19 | 0 | 0 |
| 9 | two singletons | 1,006 | 708 | 16 | 0 |
| 10 | shape 1 | 3,066 | 2,374 | 52 | 0 |
| 10 | shape 2 | 89 | 83 | 0 | 0 |
| 10 | two singletons | 6,430 | 4,658 | 116 | 0 |
| 11 | shape 1 | 21,160 | 16,705 | 22 | 0 |
| 11 | shape 2 | 467 | 423 | 0 | 0 |
| 11 | two singletons | 46,118 | 34,272 | 164 | 0 |
| 12 | shape 1 | 146,334 | 115,694 | 34 | 0 |
| 12 | shape 2 | 2,613 | 2,350 | 0 | 0 |
| 12 | two singletons | 362,536 | 271,946 | 124 | 0 |

On 12 vertices, 263 locks of shape 2 need more than a direct opening.
Transfers with $`d`$ fixed suffice for all of them. In shape 1 the same
restriction on transfers leaves 34 locks, all opened by allowing $`d`$ to
change. On 12 vertices **every** lock left by transfers with $`d`$ fixed has two
singleton ends, by comparison with the table above. This fails on 11 vertices,
where 20 of the 184 have a larger end.

```sh
uv run scripts/graceful-sliding/check_transfers.py --max-vertices 12 --by-shape
```

[ref]: references.md
