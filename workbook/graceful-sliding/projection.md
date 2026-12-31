# The projection test

- [Overview](#overview)
- [The longest free edge](#the-longest-free-edge)
- [Skipping one length](#skipping-one-length)
- [Opening the skipped-length examples](#opening-the-skipped-length-examples)
- [A shortest separating run](#a-shortest-separating-run)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

An [extension theorem](#prescribing-many-edges) allows us to prescribe half
the remaining edges once the longest half are fixed, subject only to
acyclicity and distinct lengths. The [projection
theorem](#the-longest-free-edge) shows that a first obstruction must have a
cut vertex after contracting the longest edges.

In a first obstruction, at a [shortest
separation](#paths-after-cutting-the-run), cutting a long edge that splits the
separating run leaves no indirect path between the pieces using that length,
even with certain shorter edges added. A determinant on four vertices gives
the obstruction.

With the second-longest free length [skipped](#skipping-one-length), the block
test first fails at $`N=k(k-2)+7`$ for largest free length $`k\ge15`$. We
[connect all completions](#opening-the-skipped-length-examples) of every such
exceptional pattern by allowing the fixed edges to move.

**Builds on** [locks](locks.md#locks-involving-the-unit-edge), [usable
forests](locks.md#when-every-forest-is-usable) and, for the shortest run, the
[first obstruction theorem](lock-ends.md#moving-a-longer-edge).

## The longest free edge

Fix a prefix $`P`$ of lengths $`m+1,\ldots,N`$, with $`1\le m<N`$.
Write $`a_i`$ for the component containing label $`i`$. We have a word
$`a_0\ldots a_N`$ on $`m+1`$ symbols. On these symbols let $`G`$ contain
all edges of lengths at most $`m`$, and let $`H`$ contain just those of
length $`m`$. Drop loops and retain the original positions of the edges.
Form a graph $`J`$ on the edges of $`H`$. Two positions are adjacent if
some choice of the shorter edges completes **both** to trees. A path
in $`J`$ may use entirely different shorter edges at successive steps.

**Projection theorem.** *The components of $`J`$ are exactly the classes
of length-$`m`$ edges in the same block of $`G`$. If $`H`$ is disconnected
then $`J`$ is connected.*

Here edges are in the same block when they are identical or lie on a
common cycle, counting parallel pairs as cycles and each bridge as its own
block. Every edge of $`H`$ extends by descending lengths. A common
completion gives a cycle through both positions, proving one direction.

In the seven-label lock the word is $`ABAACAA`$, and the two spokes
belong to different blocks. Even when $`J`$ is connected the prefix
fibre can be disconnected. With $`N=7`$ and positions $`(2,0,0,0)`$ for
lengths $`4,\ldots,7`$, the free labels are $`1,3,4`$. Assigning
lengths $`1,2,3`$ to leaves $`1,4,3`$, respectively, gives a component
consisting only of leaf flips. Other assignments occur, although all the
length-three positions are in a single block.

### Extending a few prescribed edges

We will use two extension facts. The first strengthens the familiar
descending-length argument. The second lets us work with paths in $`H`$.

1. Prescribe one length-$`m`$ edge and up to two shorter edges of distinct
   lengths, keeping the union with $`P`$ acyclic. They extend to a tree.
   Up to four shorter edges work if $`N\ge m+3`$.
2. View edges as binary incidence vectors, with a 1 at each endpoint.
   In the first assertion we may replace the length-$`m`$ edge by **any**
   vector of even weight independent of the other prescribed vectors,
   including $`P`$. We then extend to a basis of the even-weight space.
   This works with one shorter edge, and with two if $`m\ge5`$ and
   $`N\ge m+2`$.

For the first assertion, work down to length $`s`$, skipping prescribed
lengths. With $`t`$ shorter edges already chosen, there are $`s+1-t`$
components. If no $`s`$-edge joins two, each residue modulo $`s`$ is in
one component. Grouping $`s`$ residues into $`s+1-t`$ parts can put at
most $`2(t-1)`$ residues in groups of size at least two. But a residue
with $`b\ge2`$ labels cannot form a component on its own. Its tree would
need $`b-1`$ lengths among $`2s,3s,\ldots,(b-1)s`$.

There are $`\min(s,N+1-s)`$ residues with at least two labels. For
$`t=0`$ the component count alone suffices, and for $`t=1,2`$ this last
number exceeds $`2(t-1)`$. For $`t=3`$ it is at least five unless $`s=4`$.
Then all four residues must be grouped in pairs. The chosen lengths 5
and 6 would require both an adjacent and an opposite pair modulo 4,
which is impossible.

The case $`t=4`$ needs a little more care. At $`s=5`$ the
forest misses only length 5, so the
[five-length argument](locks.md#when-every-forest-is-usable) applies
since $`N\ge9`$. Now suppose $`s\ge6`$. We have $`N\ge s+4`$.
At most six residues can be in nonsingleton groups.

- If $`s=6`$ and $`N\ge11`$, all six residues must be paired.
  The lengths 7, 8, 9 require the three cyclic distances 1, 2, 3.
  Their sum is even, but the sum of the six endpoints is odd.
- For $`s\ge7`$ we need $`N-s\le5`$. Put $`z=N-s`$, so the
  remaining cases including $`s=6,N=10`$ have $`z=4,5`$.
  The residues $`0,\ldots,z`$ must belong to nonsingleton groups,
  and lengths $`s+1,\ldots,s+z`$ give every ordinary difference
  $`1,\ldots,z`$ within these groups of residues. Three pairs
  cannot suffice. For $`z=4`$ a triple and a pair are also
  possible by the count. But to give both 4 and 3, the triple
  must contain $`0,4`$ and one of $`1,3`$. The remaining pair
  has difference 1, leaving 2 unrealized.

The gap of three in $`N\ge m+3`$ is necessary for four shorter
edges. Put $`m=s+1`$, $`N=s+3`$ with $`s\ge7`$. Take the edges
from 0 of lengths $`1,2,3,s+1,s+2,s+3`$ and the edge
$`\{3,s\}`$ of length $`s-3`$. Every pair of length $`s`$
already lies in one tree. Nor can one prescribe five shorter
edges in general even for arbitrarily large $`N`$. Take $`m=7`$
and the [unusable forest](locks.md#a-sharp-cutoff-at-five) missing 6.

For the second assertion, use the same argument with the extra vector
set aside. The ordinary forest has $`s+2-t`$ components. We need the
length-$`s`$ edges to have rank at least two after contraction, so that
one is independent even with the vector included. Otherwise adding at
most one such edge leaves at least $`s+1-t`$ components consisting of
whole residues. At most one residue with multiple labels can now form
a component by itself, since it needs the added edge. This gives the
same contradiction for $`t=0,1`$, and for $`t=2`$ when $`s\ge4`$.

The exceptional step $`s=3,t=2`$ has lengths 1 and 2 prescribed. If
rank one occurs, one residue $`R`$ is separate from the other two and
only becomes connected on adding the length-three edge. The prescribed
unit edge determines which residue $`R`$ can be. Prevent this problem
at step 4, available since $`m\ge5`$. If $`R`$ still has no edge to its
complement, choose a length-four edge across this cut whenever possible
while preserving independence. Such positions exist since $`4\equiv1`$
modulo 3. If all are dependent with the extra vector, that vector has
odd sum on $`R`$, since the forest edges all have even sum there.
Choose any independent length-four edge. Either the cut is crossed,
or the extra vector still has odd sum there, so it cannot account for
the one remaining direction of length three. This proves the assertions.

### Prescribing many edges

There is also an extension result in which the number of
prescriptions grows with the interval. In the prefix notation put

```math
 h=\min(m,N+1-m).
```

**Extension theorem.** *Of the $`m`$ free lengths, prescribe
$`t`$ by actual edges and $`u`$ by arbitrary even-weight binary
vectors. Suppose the prescriptions together with the prefix
are independent. If*

```math
 2t+3u\le h+1,
```

*we can complete to a basis using one actual edge of every
remaining length.*

In particular we can prescribe **any** acyclic choice of
$`\lfloor(h+1)/2\rfloor`$ edges of distinct free lengths, where
acyclicity includes the prefix. No length-$`m`$ prescription
is required. For $`N\ge2m-1`$ this allows at least half of all
free lengths.

To prove it use Rado's independent transversal theorem, contracting
the prefix and the prescriptions. For every nonempty set $`I`$
of remaining lengths we need rank at least $`|I|`$ on the union
of their positions. Write $`s=\min I`$ and $`c=N+1-m`$.

**One length.** Keep only the actual edges of the prefix and
prescriptions for now, and let $`r`$ be the rank of the positions
of length $`s`$ after contracting these edges. Add $`r`$ edges
of length $`s`$ to obtain a forest with $`q=m+1-t-r`$ components.
They group whole residue classes modulo $`s`$. At most
$`2(s-q)`$ residues lie in groups of size at least two. Each
residue with at least two labels that forms a group by itself
uses one or more of the added edges, by the length count above.
Hence

```math
 h-(m-s)\le\min(s,N+1-s)\le2(s-q)+r=2t+3r-2-2(m-s).
```

This gives $`r\ge u+1`$, enough even after contracting the
$`u`$ vectors.

**Two or more lengths.** Here contract just the prefix. Write
$`q`$ for the number of components on adding every pair of the
lengths in $`I`$. We show that the rank $`m+1-q`$ is at least

```math
 \min\left(m,\ |I|+c,\ |I|+\lceil m/2\rceil\right).
```

This suffices since $`t+u\le\lceil h/2\rceil`$ and
$`t+u+|I|\le m`$.

We may assume $`q>1`$ and $`s-q<c`$, since otherwise the
bound follows from $`|I|\le m+1-s`$. Group the residues modulo
$`s`$ as before. For $`d\in I`$ put $`b=\gcd(s,d)`$. Translation
by $`d`$ acts in cycles on these residues, one for each residue
modulo $`b`$. The edges of this translation starting at
$`0,\ldots,s-b-1`$ form a forest connecting each cycle. Indeed
we have removed exactly one edge from each cycle, including
one-edge cycles.

There are at least $`c`$ consecutive starts available, beginning
at 0. If $`s-b\ge c`$, the first $`c`$ give $`c`$ mergers,
impossible. So every residue class modulo $`b`$ lies in one
component. Taking all $`d`$ shows that the components group
whole residues modulo $`g=\gcd(I)`$.

Now $`2\le g\le m/2`$ and $`|I|\le\lfloor m/g\rfloor`$.
Also $`q\le g-1`$ if $`c\ge3`$, since at least one prefix
length among $`m+1,m+2`$ is not divisible by $`g`$. Thus

```math
 m+1-q-|I|\ge m+2-g-\lfloor m/g\rfloor\ge\lceil m/2\rceil,
```

where the last bound follows from $`(g-2)(m-2g)\ge0`$. If
$`c=2`$, the weaker $`q\le g`$ costs at most one, still giving
the required 2 for $`m\ge5`$. At $`m=4`$ we have $`g=2`$ and
the prefix length 5 already gives $`q=1`$. This proves the
rank bound and the extension theorem.

### A test using cycles

Suppose the components of $`J`$ are colored red and blue with both colors
present. We use this test.

*There cannot be a simple cycle containing both colors in $`H`$ with
at most one additional shorter edge.* The same holds with two shorter
edges of distinct lengths if $`m\ge5`$ and $`N\ge m+2`$. With two shorter
edges it always holds if one color occurs just once on the cycle.
With up to four shorter edges of distinct lengths it holds if
one color occurs just once and $`N\ge m+3`$. More generally, with
$`t`$ shorter edges of distinct lengths it holds whenever
$`2t+2\le\min(m,N+1-m)`$.

Indeed, prescribe the shorter edges on the cycle. Modulo these and $`P`$,
the sum of the red edges on the cycle equals the sum of the blue ones
and is nonzero, since a proper subset of a cycle is independent. Use
the second extension assertion with this sum, or the first with the
single edge when one color occurs only once. Removing that vector or
edge leaves a forest with two components. The sum crosses its cut with
odd parity in both colors, giving a common completion across colors.

If $`H`$ is connected, take a spanning tree of it. Every other edge of
$`G`$ has a monochromatic path in this tree, by the test, and if the
edge belongs to $`H`$ its color agrees with the path. Give all remaining
edges the color of their paths. Now every cycle is monochromatic. Indeed,
expand its edges in the tree basis. The red and blue sums vanish
separately since they use disjoint basis vectors. A simple cycle has no
proper nonempty dependent subset. Thus the coloring is constant on
each block, as desired.

It remains to rule out a split into red and blue when $`H`$ is
disconnected. For $`m=1`$ the unit path connects everything. If
$`N-m=1`$ or 2, the prefix is a staircase with the length-$`m`$
positions all spokes to the root, joined in $`J`$ by pairing their
other ends at shorter distances. Hence take $`N\ge m+3`$.

Every residue modulo $`m`$ belongs to one component of $`H`$, as all its
consecutive occurrences are joined or equal. We will refer to the
residues of a component in this sense. A component with a single
residue has at least two symbols if that residue occurs more than once,
by the same missing-length count as before. From any label we can reach
a representative of every other residue at distance less than $`m`$,
by looking in an interval of $`m`$ labels containing it.

### A component containing both colors

Suppose a component $`A`$ of $`H`$ contains a red edge $`xv`$ and a blue
edge $`vz`$. Such adjacent edges exist if both colors occur in $`A`$.
Extend them to a spanning tree of $`A`$. Occurrences of $`x,z`$ must be
more than $`m`$ apart by the cycle test.

For any other component $`B`$, all shorter edges from $`x`$ or $`z`$ to
$`B`$ have one common length $`k`$. Otherwise take two of different
lengths, one from each, and join their ends in $`B`$ by a simple path
there. Together with $`xvz`$ they violate the test. Both sets of shorter
edges are nonempty. For $`m\le4`$ the component $`B`$ has at most two
symbols, so the cycle uses one color just once.

Hence $`B`$ has a single residue. Indeed, from the earlier of occurrences
$`i,j`$ of $`x,z`$, look right at distances $`1,\ldots,m-1`$. Each
residue of $`B`$ occurs at a different distance. Looking left from the
later label shows that the sole residue $`r`$ satisfies
$`2r\equiv i+j\pmod m`$. Thus at most two residues lie outside $`A`$.

For $`m\ge5`$ the same length $`k`$ is forced on all shorter edges from
$`A\setminus\{v\}`$ to $`B`$. Each vertex there has a path in the chosen
tree to $`x`$ or $`z`$ using both colors, according to the color of the
first edge on its path **from** $`v`$. Apply the same test to that path.
Consequently every occurrence of a symbol in $`A\setminus\{v\}`$ lies
in residue $`r+k`$ or $`r-k`$.

Now $`A`$ has at least three residues. Pick one other than $`r\pm k`$.
All its labels represent $`v`$, so every symbol of $`B`$ has a shorter
edge to $`v`$ of length different from $`k`$. Fix a length-$`k`$ edge
from $`x`$ to $`b\in B`$. For each $`b'\in B`$ every simple path in $`B`$
from $`b`$ to $`b'`$ must be red, by closing it through $`v,x`$.
Repeating with $`z`$ forces blue paths from another fixed symbol to
all of $`B`$. Thus $`B`$ has only one symbol and its residue occurs only
once. Only the two labels at distance $`k`$ from that occurrence can
represent symbols of $`A\setminus\{v\}`$. This gives at most five
symbols in all, fewer than $`m+1`$.

For $`m\le4`$ a component $`B`$ with two symbols would force $`m=4`$,
$`A=\{x,v,z\}`$, and three residues in $`A`$. The same argument with
the shorter edges to $`v`$ applies, since paths in $`B`$ use at most one
edge. A single-symbol $`B`$ would require a residue occurring only once,
at a label $`j`$ with $`N-m<j<m`$, impossible for $`N\ge m+3`$.

### Components of opposite colors

Suppose each component of $`H`$ with an edge is monochromatic. Call
a residue *active* if some length-$`m`$ edge on it is a nonloop.
Consider a red component $`A`$ with active residue $`a`$ and a blue
component $`B`$ with active residue $`b`$.

Two shorter edges between $`A,B`$ with distinct endpoints on both sides
must have equal lengths. Otherwise join the endpoints in the two
components and use the test. For $`m\le4`$, one component has only two
symbols, so we can use a single edge on that side.

Write $`h\in[1,m-1]`$ for the residue of $`b-a`$. We claim

```math
 R_A\subseteq\{a,2b-a\},\qquad R_B\subseteq\{b,2a-b\}\pmod m,
```

where $`R_A,R_B`$ are the respective sets of residues. Between labels
representing an edge $`xx'`$ at $`a`$, a label of residue $`b`$ represents
some $`y\in B`$. Its distances to the endpoints are $`h,m-h`$. Take
a symbol $`w\ne y`$ in $`B`$ occurring at residue $`b`$, possible by
activity. Each shorter edge from $`w`$ to $`A`$ is disjoint from at least
one of the two displayed joins, so its length is $`h`$ or $`m-h`$.
Every residue of $`A`$ is reached, proving the first inclusion.
Interchange the components for the second.

If $`N<2m`$, write $`t=N-m`$. The fixed edges of lengths $`N,N-1`$
put residues $`0,t`$ and one of $`1,t-1`$ together. This component
is active, since label $`m`$ is untouched by the prefix and pairs with
0. It cannot have an opposite color anywhere by the inclusions.

So $`N\ge2m`$. In increasing order of lower endpoint, take consecutive
nonloops of length $`m`$ of opposite colors, at $`i<j`$. Call their
symbols $`x,x'`$ and $`y,y'`$, and their components $`A,B`$ in that
order. Measure residues from $`i`$, so $`a=0`$ and $`b=h`$. Every
intervening position is a loop. In particular

```math
 a_{i+h}=y,\qquad a_{j+m-h}=x'.
```

Suppose a residue $`r\in[1,m-1]`$ lies outside $`A,B`$. The shorter
edges $`xy`$ and $`x'y'`$ just found both have length $`h`$. Replace
the first by the two edges through label $`i+r`$. The resulting cycle
uses three shorter lengths $`h,r,\lvert r-h\rvert`$, forbidden by the
test unless $`2r=h`$ or $`r=2h`$. In the latter case replace the second
edge instead, through label $`j+h`$ of the same outside residue. The
lengths are now $`h,m-2h,m-h`$, forbidden unless $`m=3h`$.
Hence every residue outside $`A,B`$ is either $`h/2`$ or, when $`m=3h`$,
$`2h`$.

This is impossible for $`m\ge6`$. For $`m\ge7`$ there are at least
three outside residues. For $`m=6`$ the only way to have two exceptions
is $`h=2`$, when $`2h\equiv-h`$ and the inclusions leave at least three
outside. For $`m=5`$ both components must use two residues and the last
residue is active since it occurs at least twice. Its component has
color opposite to one of $`A,B`$. The inclusions then give that pair
of residues two distinct midpoints modulo 5. For $`m=4`$, $`h=2`$
leaves two outside residues and $`h=1,3`$ would require exactly the
even and odd pairs, contradicted by the fixed length 5. For $`m=2`$
the fixed length 3 puts both residues together.

Finally suppose $`m=3`$. The fixed length 4 forces the split into a
pair of residues in one component and a single residue in the other.
Each component has two symbols. Between consecutive occurrences of
the single residue, the two intervening labels must be different
symbols whenever the ends are different. Otherwise each end joins
the same symbol at both distances 1 and 2, and an edge from the
remaining symbol gives disjoint joins of different lengths. These
four joins now use both symbols on each side, with each of lengths
1 and 2 forming a matching. Every shorter join between the components
must respect those matchings. Thus consecutive occurrences of the
single residue always differ, since both join the first intervening
symbol at different lengths. The fixed length 5 has to join labels in
the paired residues. The labels one step inward from its ends are
consecutive occurrences of the single residue. Their length-one joins
to the identical endpoint symbol contradict the matching. This finishes
the proof.

## Skipping one length

What if the longest free length is $`k`$, with $`k-1`$ fixed
and all shorter lengths free? Write $`P`$ for a forest with
one edge of each length in $`\{k-1\}\cup[k+1,N]`$ and no others.
Here $`N\ge k+1`$. On its $`k`$ symbols define $`G,H,J`$ as
in the [projection theorem](#the-longest-free-edge), using
the free lengths $`1,\ldots,k-2,k`$. In particular $`J`$ joins
two length-$`k`$ positions when the **same** shorter choices
complete both.

**One skipped length.** *For every $`k\ge15`$, the least $`N`$
at which the components of $`J`$ can differ from the blocks of
$`G`$ on the length-$`k`$ edges is*

```math
 N=k(k-2)+7.
```

In fact if $`H`$ is disconnected and $`J`$ is disconnected,
the word must have the following form, with residues modulo
$`k`$.

- One symbol $`B`$ occupies two whole residues $`r-1,r+1`$.
- The $`k-2`$ symbols other than $`B,v`$ occur only in residue
  $`r`$. In the list of symbols on this residue, some run of
  $`v`$ separates distinct symbols on either side.
- All remaining labels belong to $`v`$, including $`0,N`$.

This describes a failure of a projection test with an extra edge
held still. It gives no disconnection of the full slide graph.

### A cycle test after the skip

Color the components of $`J`$ red or blue. As before, a simple
cycle cannot contain both colors and up to three additional
shorter edges of distinct lengths. Here we first take $`N\ge k+6`$.
It suffices to extend the shorter edges and one independent
even-weight vector, the sum of the red edges on the cycle.
Indeed the same [cycle argument](#a-test-using-cycles) gives
a common completion. This also shows that every nonloop
length-$`k`$ position has completions, by taking its own vector.

For the extension, contract $`P`$ and consider any nonempty set
$`I`$ of lengths still to be chosen. Put $`s=\min I`$. Its
positions together have rank at least

```math
 \min(k-1,|I|+4).
```

For $`I=\{s\}`$ add $`b`$ edges of length $`s`$ to a maximal
forest over $`P`$. The $`k-b`$ components group whole residues
modulo $`s`$. At most $`b`$ single-residue components can have
multiple labels, since each needs one of the added edges. Thus

```math
 3b\ge 2(k-s)+\min(s,N+1-s)\ge13.
```

For $`|I|\ge2`$, let $`q`$ be the component count after adding
all positions of $`I`$. Assume $`q>1`$ and $`s-q<3`$, since
otherwise $`k-q\ge\min(k-1,|I|+4)`$ by $`|I|\le k-1-s`$.
For each length in $`I`$ we have at least three consecutive
starts from 0. As in the [extension theorem](#prescribing-many-edges),
these either merge at least three residues modulo $`s`$ or
identify each orbit of translation by that length. Hence
$`q\le g=\gcd(I)`$ and $`2\le g\le(k-2)/2`$. Now

```math
 k-q-|I|\ge k-g-(k-2)/g\ge(k-2)/2.
```

This proves the rank bound. Rado's theorem gives the extension
since we prescribe at most four vectors including the extra one.

For $`k+1\le N\le k+5`$, in fact any two nonloop positions
have a common completion. Write their lower endpoints as $`i<j`$.
If their four symbols are distinct, join the lower two directly
and the upper two via a label $`z\in[7,k-2]`$. If they share
just one symbol, join the two others via $`z`$. All such $`z`$
are isolated in $`P`$, and all the new steps have length at
most $`k-2`$. We can avoid the midpoint and any conflict with
$`j-i`$, since the interval has at least seven choices.
Parallel positions need no steps.

Extend the new steps and one of the two positions to a tree.
Then slide around this cycle. For the extension descend from
length $`k-2`$ as in the
[first extension argument](#extending-a-few-prescribed-edges).
The only extra case with three shorter edges prescribed is a
step $`s`$ with $`N=s+3`$, so $`s=k-2`$. If the count fails,
the four repeated residues $`0,1,2,3`$ must form two pairs.
But the three lengths $`s+1,s+2,s+3`$ require all three
differences within these pairs, impossible.

### When the projection splits

Suppose $`J`$ is disconnected, and use both colors. We may
assume $`N\ge k+6`$. If $`H`$ is connected, the spanning tree
argument of the projection theorem applies unchanged. So suppose
that $`H`$ is disconnected. Each component contains whole
residues modulo $`k`$. Write $`R_A`$ for the residues of a
component $`A`$.

Every symbol occurs at an interior label, since $`0,N`$ are
together with 1 or $`N-1`$. From any interior label, the labels
at distance at most $`k-2`$ including itself meet all residues.
In particular every symbol has a shorter edge to each residue
of every other component.

Suppose first that each component of $`H`$ is monochromatic.
Take a red component $`A`$ and a blue one $`B`$, both with edges.
Any two shorter edges between them that are disjoint on symbols
must have the same length. Otherwise join their ends by paths
in $`A,B`$ and apply the cycle test.

We have $`|R_B|\le4`$. Otherwise each symbol in $`A`$ has at
least three lengths of contact to $`B`$, since a fixed occurrence
can see at most two residues at one distance. Take a contact
$`xy`$, with $`x\in A,y\in B`$. For any $`x'\ne x`$ in $`A`$,
contacts of two other lengths must both go to $`y`$. Hence
every contact at $`x`$ goes to $`y`$. Using two lengths there
shows the same for all other symbols of $`A`$, impossible
since $`B`$ has at least two symbols. Likewise $`|R_A|\le4`$.

Fix $`xy`$ again and interior occurrences of $`x'\ne x`$ and
$`y'\ne y`$ in the respective components. Of the at least
seven residues outside $`A,B`$, at most four occur at the
length of $`xy`$ from either occurrence. At most two more
can be reached at equal distances from both, since doubling
such a residue gives the sum of the two starting residues
modulo $`k`$. Use a remaining residue to join $`x',y'`$ by
two shorter edges and a path, possibly empty, in its component.
Together with $`xy`$ and paths in $`A,B`$ this contradicts
the cycle test.

Thus some component $`A`$ has incident edges $`xv,vz`$ of
opposite colors. Extend them to a spanning tree of $`A`$.
For each other component $`B`$, **all** shorter edges to it
from $`A\setminus\{v\}`$ have the same length $`d_B`$. First
compare any two from $`x,z`$ using $`xvz`$ and a path in $`B`$.
Then compare each remaining symbol with $`x`$ or $`z`$, using
a path in the spanning tree with both colors. Such a path
exists by looking at the first edge from $`v`$ toward the symbol.

Take interior occurrences $`i,j`$ of $`x,z`$. There are at
most three residues outside $`A`$. Indeed each such residue
$`b\in R_B`$ is $`i\pm d_B`$ and $`j\pm d_B`$ modulo $`k`$.
If $`i,j`$ have different residues this gives $`2b\equiv i+j`$.
Otherwise assume $`i<j`$. For an offset $`h\in[2,k-2]`$ of
$`b`$ from $`i`$, the two contacts at $`i+h,j-(k-h)`$ give
$`h=k-h`$. This leaves only that possibility and offsets
$`1,k-1`$.

Each $`B`$ has just one symbol. To see this, choose a residue
in $`A`$ avoiding $`0,N`$ modulo $`k`$ and all $`b\pm d_B`$
for $`b\in R_B`$. There are at most eight exclusions among at
least $`k-3`$ residues. This residue consists entirely of $`v`$,
since every interior occurrence in $`A`$ other than $`v`$ must
reach $`B`$ at distance $`d_B`$. Every symbol of $`B`$ can
therefore reach $`v`$ at a length different from $`d_B`$.
Fix a shorter edge from $`x`$ to $`u\in B`$. Every simple
path in $`B`$ from $`u`$ has the color of $`xv`$, by closing
through $`v,x`$. Similarly all paths from a fixed symbol of
$`B`$ have the other color. This proves the assertion.

For $`N<2k-1`$, each residue has at most two labels. Fix any
$`b\in R_B`$. The interior occurrences of $`A\setminus\{v\}`$
all lie in residues $`b\pm d_B`$. Even counting both endpoints,
$`v`$ and three outside symbols, we get at most ten symbols,
impossible.

Thus $`N\ge2k-1`$, and each $`B`$ has at least two residues.
Indeed, one residue alone would need a tree on all its labels
without using length $`k`$. Looking from $`i`$ forces exactly
the two residues $`i\pm d_B`$. If $`d_B\ge2`$, one of the
two steps of size $`k-d_B`$ is also in range and reaches
$`B`$, impossible since the two residues are distinct. Thus
$`d_B=1`$ and there is only one such component $`B`$.
Every interior label of $`A\setminus\{v\}`$ has residue
$`r=i\bmod k`$, as its two adjacent residues must be those
of $`B`$.

The symbol of $`0,N`$ cannot be $`B`$, since it has consecutive
labels. It cannot lie in $`A\setminus\{v\}`$ either, since then
1 or $`N-1`$ would have residue $`r`$ with an extreme in $`B`$.
Hence it is $`v`$. The list on residue $`r`$ contains $`x,z`$, and
no path in $`H-v`$ can connect them by the cycle test. So on
the way between them we pass a run of $`v`$ with different
symbols on either side, proving the description.

### The least possible size

There must be at least $`k-1`$ labels of residue $`r`$. If there
are more, the lower bound follows. Otherwise the two extreme
labels of this residue are singleton symbols and $`v`$ occurs
just once in the list, between them. Put $`D=k(k-2)`$. Write
the first and last labels of this residue as $`a,N-b`$, where
$`a,b\ge2`$ and $`N=D+a+b`$.

If $`a+b\le6`$, consider the fixed length $`D+3`$. Each position
has offsets $`e,e+3`$ from the first and last of the list, where
$`-4\le-a\le e\le b-3\le1`$. In every case one endpoint
represents $`v`$ and the other is a singleton or represents
$`B`$. There is no position for the fixed edge. This proves
the lower bound.

Here is a construction attaining it. Put $`h=k-2`$, $`N=hk+7`$.
Use $`r=2`$, with $`v`$ at $`k+2`$ and singleton symbols at
all other occurrences of 2 modulo $`k`$. The labels of $`B`$
are $`L_j=jk+1,R_j=jk+3`$ for $`0\le j\le h`$.

In $`B`$, join $`L_0`$ to $`R_j`$ for $`1\le j\le h`$ and
to $`L_j`$ for $`3\le j\le h`$. Add the edges
$`L_1L_3,R_0L_2,R_0L_3`$. These form a tree using precisely
the lengths

```math
 jk+2\ (1\le j\le h),\quad jk\ (2\le j\le h),\quad 2k-2,3k-2.
```

For the remaining fixed lengths use the lower endpoints in
the table, with 0 the default.

| Length | Lower endpoint |
| --- | --- |
| $`2k+4`$ | $`k`$ |
| $`jk+3`$, $`1\le j<h`$, $`j\ne3`$ | $`k-3`$ |
| $`3k+3`$ | $`k+2`$ |
| $`hk+3`$ | 4 |
| $`k+1,2k+1`$ | $`2k-2,3k-2`$, respectively |
| $`3k+1`$ | $`k-1`$ |
| $`4k+1`$ | $`2k+4`$ |
| $`jk+1`$, $`5\le j<h`$ | $`j+1`$ |
| $`hk+1`$ | 5 |

To check the tree on $`v`$, the default positions make a star
at 0. The labels still to attach are

```math
 [4,k-2],\quad k,2k,\ldots,hk,\quad k+2,2k-2,3k-2,2k+4.
```

The table attaches $`2k,\ldots,hk`$ to $`k-3`$ except for
$`4k`$, which goes to $`k-1`$. All other labels on the list
go directly to star leaves. In particular $`k-3`$ itself goes
to $`(k-4)k+k-2`$. This verifies the prescription.

The nonloop length-$`k`$ edges form the path on the list
$`2,k+2,\ldots,hk+2`$. Its first and second edges are on a
common cycle through $`B`$, using two unit edges. But no cycle
through the first and any later edge can use distinct shorter
lengths. To leave 2 without revisiting $`v`$ one must go to
$`B`$ by a unit edge. Leaving $`B`$ for another singleton
costs a second unit edge. Thus the first position is isolated
in $`J`$. All the later positions are together. For consecutive
ones, leave their common singleton unattached, use a unit edge
from $`B`$ to $`v`$ and assign lengths $`2,\ldots,k-2`$ as
spokes to $`v`$ from the remaining singletons in any order.
This is a common completion. The same prescription leaving 2
unattached works for the first position.

## Opening the skipped-length examples

The [exceptional pattern](#skipping-one-length) can be resolved
without any induction hypothesis on sliding. The proof permits
slides of the lengths that define the pattern.

**Theorem.** *Let $`k\ge15`$ and $`N\ge2k-1`$. In the notation of
the skipped-length problem, suppose the word of $`P`$ satisfies
the following conditions, with residues modulo $`k`$.*

- *$`B`$ consists of the two residues $`r-1,r+1`$.*
- *There are $`s=k-2`$ other symbols confined to residue $`r`$.
  Call them the slots, and write $`S`$ for the set of all their
  labels.*
- *A final symbol $`v`$ contains all remaining labels, including
  $`0,N`$ and at least one label of residue $`r`$.*

*Then all completions of $`P`$ lie in one component of
$`\mathcal S_N`$.*

In particular the theorem applies to **every** failure of the
block criterion with one skipped length. No restriction on the
order of the slots in residue $`r`$ is needed.

### A puzzle with two centers

Here is a small reconfiguration problem used in the proof. Take
centers $`v,B`$ and $`l\ge5`$ other vertices. Two colors can
join $`B`$ to any other vertex. Each of $`l-1`$ further colors
can join $`v`$ to any other vertex. Use each color once to make
a tree. Ignore parallel versions of the same choice, which are
interchangeable by slides.

There are at most two components. In a state with $`vB`$ present,
record the color there at a special place $`*`$, and the color
at each leaf in its own place. The color at $`*`$ can exchange
places with any color of the other center. First slide it to
the corresponding leaf, then slide the other color to $`vB`$.
A state without $`vB`$ has a single common neighbor of the two
centers. Either color there can slide to $`vB`$.

Return a specified color of $`B`$ to $`*`$. By four exchanges
there, visiting in order a color of $`v`$, the other color of
$`B`$, a different color of $`v`$, then the original color,
we obtain a three-cycle on the other three. Such cycles generate
all even permutations of the colors off $`*`$. This proves the
bound. In particular, two states differing by interchanging
two colors of $`v`$ on leaves meet **every** component. Indeed
we can use the same moves to put the specified color at $`*`$
in both, keeping the two resulting permutations of opposite
parity. One can first make $`vB`$ if necessary, and then bring
a color of $`B`$ to $`*`$, avoiding the two interchanged colors
when an extra color of $`v`$ is needed.

### Trading the fixed edge for a shorter one

Write $`m=k-1`$ and $`D=[2,k-2]`$. The fixed edge $`u`$ of
length $`m`$ belongs to the tree on $`v`$. Indeed none of the
other symbols can contain both ends. Removing it splits $`v`$
into $`V_1,V_2`$. For each $`i`$ choose a length $`j_i\in[1,k-2]`$
joining $`B`$ to the endpoint in $`V_i`$. This is possible since
a neighborhood of radius $`k-2`$ meets at least $`k-1`$ residues.

Choose a length $`t\in D`$ other than $`j_1,j_2`$ that joins
$`V_1,V_2`$. If $`u`$ starts at $`p`$, at least $`k-7`$ of the
labels in $`[p+2,p+k-3]`$ belong to $`v`$, since only three
residues can be missing. Each gives a length across the cut
by using the opposite endpoint of $`u`$. No length is counted
more than twice. Fix one such edge $`a_t`$ and put

```math
 Q=P-u+a_t.
```

The word is unchanged. These choices of $`j_i,t,a_t`$ will still
work if we add branches to $`v`$, keeping its old tree and the set
of labels of $`B`$ intact.

Fix any nonloop position $`e`$ of length $`k`$. It connects two
slots or a slot to $`v`$. After contracting it there are
$`s-1`$ remaining slots, counting a merged pair as one. The
choices over $`Q+e`$ are exactly the puzzle above. The colors
of $`B`$ are $`1,m`$ and those of $`v`$ are $`D\setminus\{t\}`$.
Indeed both neighbors of a slot label at distances 1 and $`m`$,
whenever present, are in $`B`$. All its partners at the other
short distances are in $`v`$. Every distance from 1 to $`m`$
also joins $`B`$ to $`v`$. For such a distance one of the two
steps in residues from $`r-1`$ or $`r+1`$ goes outside the three
special residues, and all starting residues are available.

We claim that **every** completion of $`P+e`$ can reach some
completion of $`Q+e`$, and conversely. Over $`P+e`$ the colors
in $`D`$ are all at $`v`$ and only length 1 is at $`B`$. Put
length 1 between the centers. If it joins a slot to $`B`$,
first move any spoke at $`B`$ to that slot. We now have the
colors of $`D`$ in any given order on the slots.

Suppose the spoke of length $`t`$ goes from slot $`X`$ to
$`V_1`$, interchanging subscripts if necessary. Attach $`B`$
to $`V_2`$ by length $`j_2`$. If $`j_2>1`$, first put length
1 between $`B`$ and the slot currently using $`j_2`$, then
move $`j_2`$. Now slide $`u`$ to $`BX`$ and the length-$`t`$
edge to $`a_t`$. Both slides use the cycle through the two
parts of $`v`$, $`X`$ and $`B`$.

For the converse start this construction twice, interchanging
two untouched spokes. The resulting states meet both possible
classes of the puzzle over $`Q+e`$, so every such state can
reach a completion with $`u`$ back in place.

Finally the length-$`k`$ positions connect all slots and $`v`$,
by reading residue $`r`$. Two positions sharing a slot have
common completions over $`Q`$. Leave the shared slot isolated
and use a puzzle tree on the other vertices. For two positions
$`vX,vY`$ with $`X\ne Y`$, put $`1,m`$ from $`B`$ to $`X,Y`$
and use the other colors as spokes to the remaining slots.
Again there are common completions. In either construction two
untouched spokes can be interchanged, meeting every class on
each side. Thus if **one** of the families over $`Q+e`$ lies in
a single global component, they all do. If the theorem fails,
every one has two global values, distinguished even by swapping
two ordinary leaf spokes.

### Periods of the set of slot labels

Suppose the theorem fails. Minimize $`f=|S|`$ over failing forests
at the same $`k,N`$. Every length $`d`$ used within a slot
$`X`$ is a multiple of $`k`$. We show that it is a period of
$`S`$, meaning that no pair at this distance leaves the set.

Suppose there is such a pair, from a slot $`Y`$ to $`v`$.
Replacing $`e_d`$ by this pair will decrease $`f`$. We will
make the change over $`Q+e`$, choosing $`e`$ incident to a
spare slot different from $`X,Y`$. Thus the contraction of
$`e`$ does not identify any two of $`v,X,Y`$. It may attach
the spare slot to one of them.

- If $`X=Y`$, use the spoke from $`X`$ to $`v`$ on the side of
  $`e_d`$ opposite the new pair. To do so use $`1`$ between
  the centers, $`m`$ from $`B`$ to another slot and ordinary
  spokes on all remaining slots. The new pair closes a cycle
  through $`e_d`$.
- Otherwise put $`1`$ between $`X,B`$ on one side of $`e_d`$,
  and a spoke between $`X,v`$ on the other side. Put $`m`$
  between $`B,Y`$ and attach all other slots by spokes.
  The path from $`Y`$ to $`v`$ goes through $`B`$ and both
  parts of $`X`$.

These prescriptions work at the level of individual labels.
For any chosen label in $`X`$ the unit and ordinary spoke
positions go to the required symbols. Make the slide twice
starting in different global components, by interchanging two
untouched spokes.

In the new word $`v`$ has grown by one part of $`X`$ in the
first case, or by $`Y`$ in the second, with $`X`$ split into
two slots. The spare slot still ensures $`e`$ is a nonloop.
The new forest with $`u`$ fixed instead of $`a_t`$ satisfies
all the hypotheses. The converse part of the trade puts $`u`$
back from each of the two values. This contradicts the choice
of $`f`$, proving the period assertion.

### Switching the two colors at the second center

Fix a slot $`X`$. In the tree on $`B`$ let $`T_X`$ be the
minimal subtree spanning **all** the unit neighbors of labels
of $`X`$. For any length $`d`$ of an edge of $`T_X`$ there
cannot be a pair of that length from a different slot $`Z`$
to $`v`$.

For suppose there is one. Again choose $`e`$ incident to a
spare slot. Write $`U,W`$ for the parts of $`B-e_d`$, naming
them so a length-$`m`$ pair joins $`Z`$ to $`W`$. Both parts
have a unit contact to $`X`$. Choose an ordinary spoke color
$`h\in[3,k-3]\setminus\{t\}`$ for $`B`$. From every label
of $`B`$ this length reaches $`v`$, by the residues.

Begin with $`d`$ at its fixed edge, $`h`$ at $`vU`$, length
1 at $`XU`$ and $`m`$ at $`ZW`$. All remaining slots have
ordinary spokes. In the following moves, use the specified
actual pair whenever length $`d`$ moves.

1. Slide $`d`$ to $`vZ`$. The edges now give a path
   $`X,U,v,Z,W`$.
2. Use a length-$`m`$ contact from $`X`$ to either part of
   $`B`$. Before moving $`m`$ there, put length 1 from $`X`$
   to the opposite part. Now $`X`$ joins the two parts.
3. Use a unit contact from $`Z`$ to either part of $`B`$.
   First put $`h`$ from $`v`$ to the opposite part, then
   put length 1 at the chosen contact.
4. Slide $`d`$ back. Its temporary position lies on the
   path joining $`U,W`$.

This interchanges 1 and $`m`$ on leaves, leaving the spoke
$`h`$ between the centers after contraction. Such a pair of
states meets every class. To see this directly, take two
ordinary leaf colors $`a,b`$. With $`h`$ in the special place,
the exchanges visiting $`1,a,m,h`$ cycle $`1,a,m`$.
Similarly cycle $`1,b,m`$. These generate the even permutations
on the four letters. In particular we can interchange $`1,m`$
and $`a,b`$ together. The switch therefore lets us interchange
$`a,b`$ alone, contradicting the two global values. This proves
the claim about $`T_X`$.

### Counting the available lengths

Take $`z\in S`$ maximizing $`M=\max(z,N-z)`$ and let $`Z`$
be its slot. There are at most $`f-1`$ positive distances
from $`z`$ to other labels of $`S`$. Already $`f-s`$ of them
are used by the trees on the slots, by the period assertion
and the fact that these lengths are at most $`M`$.

Consider the union of $`T_X`$ for $`X\ne Z`$. Every edge there
of length $`d\le M`$ must also use one of those distances
from $`z`$. Indeed $`z`$ has a partner at distance $`d`$.
The partner cannot be in $`B`$ since $`d`$ has residue
$`0`$ or $`\pm2`$, and cannot be in $`v`$ by the switching
argument. Thus the union has at most $`s-1`$ edges of length
at most $`M`$.

But the unit neighbors to be spanned are at least $`2(s-1)`$
distinct labels. Except for at most one, each has **all**
its incident edges of length at most $`M`$. Indeed a longer
one requires the outward neighbor of a label tied with $`z`$
at the maximum, and only $`N-z`$ can tie outside $`Z`$.

At least $`2(s-1)-1`$ vertices therefore need an incidence
among at most $`2(s-1)`$ ends of edges. There must be an edge
with both ends among these vertices and of degree one at both
ends in the union. In fact at most one incidence is spare,
so at most two edges can fail this description. Such an isolated
edge would have to be a whole $`T_X`$, joining the two unit
neighbors of a single label. Their distance is 2, impossible
in $`P`$. This finishes the proof.

## A shortest separating run

There is a further restriction on the smallest active length. We
first give a local test which does not require $`N`$ close to
$`3m`$. We then use it to improve the leading constant in the
[first obstruction theorem](lock-ends.md#moving-a-longer-edge).

**Shortest run bound.** *If $`m`$ is the smallest active length, then*

```math
 46m\le15N+250.
```

The improvement is asymptotic. The earlier bounds are stronger at
small orders. Throughout this section take $`m\ge 10`$, since
$`N\ge 3m-7`$ already implies the result for smaller $`m`$.

### Preserving two values

Use the prefix notation of the first obstruction theorem. In any
witnessing prefix, assign to **every** edge of $`G`$ the value of
the length-$`m`$ edges in its block. This is well defined since
$`H`$ spans and is connected. In particular the path between the
ends of an edge in any spanning tree of $`H`$ has this value.

Choose a witnessing prefix and labels $`x<y`$ with

```math
 a_x,a_y\ne v,\qquad a_i=v\quad(x<i<y),
```

such that $`a_xv`$ and $`va_y`$ have different values, called
red and blue. Here and below this notation refers to edges of
$`G`$ on the indicated symbols. Such a choice exists. At a cut
symbol with incident edges of different values, each component
after deleting that symbol has a single value on its edges to the
symbol. Read the remaining labels in order until this value changes.
In particular $`y-x\ge m+1`$.

Minimize $`y-x`$ over all choices. Next minimize the number of
labels in $`v`$, then maximize the number of runs of labels
outside $`v`$. Write $`I=[x+1,y-1]`$.

Suppose a change of prefix preserves the two values at the
positions $`x(x+m)`$ and $`y(y-m)`$. Then **all labels in**
$`I`$ **still have one symbol**. Indeed read the new word from
$`x`$ to $`y`$, suppressing consecutive repetitions. The first
transition is red. It lies in a block with the red position since
it occurs by $`x+m`$, and its other end is within distance $`m`$
of $`x+m`$. Likewise the last transition is blue. A change of
value at any intermediate run gives another witness. By minimality
it must occupy the whole of $`I`$.

Here are two applications. Cut an edge of length $`k`$ in
$`T_v`$, the prefix tree on $`v`$.

- We cannot slide it to a pair between two symbols other than
  $`v`$ while preserving both positions and values. The symbol
  on $`I`$ would shrink.
- Suppose $`z`$ is a label whose symbol occurs only once and
  $`p`$ is a label in $`v`$. If the edge slides to $`zp`$
  preserving both positions and values, the part cut off from
  $`p`$ must be a single label $`r`$ outside $`I`$. Indeed
  the part containing $`p`$ gains just $`z`$. Even this is
  impossible if $`r-1,r+1`$ were in $`v`$ and $`z`$ had a
  neighbor outside $`v`$ in the original word. Removing $`z`$
  from the labels outside $`v`$ loses no run, and adding $`r`$
  starts a new one.

All these tests allow a different completion for each value. It
suffices to prescribe, for each, a path between the proposed new
endpoints using the edge to be moved. The
[extension lemma](#extending-a-few-prescribed-edges) then gives
the actual slides.

### Paths after cutting the run

There is a restriction for **any** $`m\ge2`$ with the same
minimal choice of $`y-x`$. Cut an edge $`e_h`$ of $`T_v`$ splitting
$`I`$ between two parts $`X,Y`$, named so that $`x+m\in X`$.
On the symbols of $`Q=P-e_h`$ draw all length-$`h`$ positions,
omitting loops and all direct $`XY`$ joins. Put $`a=a_x,b=a_y`$.

**Path test.** *There is no path from $`X`$ to $`Y`$ in this graph.
We can even add a set $`S`$ of edges of distinct lengths below $`m`$
subject to two conditions.*

1. *$`S`$ is a forest after identifying $`X,Y,a,b`$ to one vertex
   in the graph of symbols of $`Q`$.*
2. *Some length $`j<m`$ omitted from $`S`$ satisfies $`j\le5`$ or
   $`Q`$ together with all length-$`j`$ pairs is connected.*

In particular one may use **all** the lengths $`2,\ldots,m-1`$
once each, and arbitrarily many edges of length $`h`$ except
the direct joins. A path with only one shorter step even allows
length 1 when that step satisfies the forest condition.

**Proof.** Extend $`S`$ to use all lengths below $`m`$ except
$`j`$, keeping the forest condition. Each of these lengths
individually connects the graph after identification, since
$`I`$ contains a representative of every residue and they
are all identified. Thus we may add the missing edges in any
order. Contract the resulting forest along with $`Q`$, keeping
$`X,Y,a,b`$ distinct. There are exactly these four vertices.

Write $`p=x(x+m)`$ and $`q=y(y-m)`$. On the four vertices
$`e_h,p,q`$ form a tree. For any position $`g`$ of length $`h`$
let $`D(g)`$ be 1 if $`g,p,q`$ form a tree here, and 0 otherwise.
Use binary incidence vectors, dropping one vertex coordinate.
Then $`D(g)=\det(g,p,q)`$ over $`\mathbb F_2`$.

For $`u=p,q`$ let $`c_u(g)`$ be 1 if $`Q+g+u`$ is a forest
whose completions have the original red value, and 0 otherwise.
The value is well defined by minimality of $`m`$. We claim
that on **every** cycle $`L`$ of length-$`h`$ positions on the
four vertices,

```math
 \sum_{g\in L} c_u(g)D(g)=0\qquad\text{in }\mathbb F_2.
```

Contract $`u`$ as well and decompose the image of $`L`$ into
cycles on three vertices. Loops contribute zero. On parallel
pairs and triangles $`c_u`$ is constant. Indeed, for parallel
joins the two choices produce the same components. For a triangle
the length-$`h`$ positions offer all three joins, so the
[two-length test](locks.md#locks-involving-the-unit-edge) with lengths
$`h,j`$ gives connectivity. In either case we have completions
using the prescribed shorter edges. If the length-$`j`$ pairs
connect the graph this is immediate. For $`j\le5`$ it follows
from [usability](locks.md#when-every-forest-is-usable), since we have
a forest missing only $`j`$ and $`N\ge 2m+2`$. Finally $`D`$
sums to zero on each cycle by linearity, since it kills $`u`$.
This proves the claim.

Now add the two identities. The function

```math
 Z(g)=(c_p(g)+c_q(g))D(g)
```

also sums to zero on every cycle. But $`Z(e_h)=1`$, and every
$`g`$ with $`Z(g)=1`$ has to join $`X,Y`$ **before** contracting
the additional shorter edges. Indeed the prefix $`Q+g`$ has
distinct values at $`p,q`$, so the entire run $`I`$ has one
symbol by minimality of $`y-x`$. A path as in the statement
would survive contraction as a walk of zeros from $`X`$ to $`Y`$.
Closing it with $`e_h`$ contradicts the two identities.

In particular every outside symbol has length-$`h`$ contacts
to at most one part. For an outside symbol other than $`a,b`$,
a contact to one part even excludes all contacts shorter than
$`m`$ to the other.

### Labels just beyond the run

Write $`W`$ for the labels outside $`v`$ at or to the right of $`y`$.
Put

```math
 C=W\cap[y,y+m-1],\qquad
 D=\{w-m:w\in C,\ w>y\},\qquad
 \lambda=\max(0,x-m+4).
```

**Local test.** *If $`|C|\ge4`$ and $`\beta=\max C`$,
every edge of the minimal subtree of $`T_v`$ spanning $`D`$
has length $`k>\beta-\lambda`$.*

Fix such an edge. Suppose $`z=\beta`$ and $`p=z-k\ge\lambda`$,
so $`p<y`$. Either $`p`$ is in $`v`$ or it is on the red
side, within $`m-4`$ of $`x`$. Each part of the cut contains
some $`r=w-m\in D`$. We use two routes.

- Join $`z`$ to a specified $`r\in D`$ by shorter lengths via
  $`y`$. If $`z-y=y-r`$, split the first step at another label
  of $`C`$, avoiding the midpoint. There are at least two
  possible intermediate labels before this exclusion.
- Join $`z`$ to a specified $`r\in D`$ by going to $`w`$
  and using the blue length-$`m`$ edge $`wr`$. The first step
  may be empty.

Take simple paths on prefix symbols, erasing loops and repeated
portions. In the second route the last edge remains.

If $`p`$ is in $`v`$, take both routes to the part opposite
$`p`$. In the first use $`x(x+m)`$ as an extra red edge.
This permits both slides to $`zp`$. In the new word the two
parts of $`v`$ are adjacent since both occur in $`I`$. Their
join is blue, being on a cycle with $`wr`$ via $`w,z`$, or
parallel to it. At the part containing $`x+m`$ we see the
red edge from $`x`$ and this blue join. The first occurrence
of the other part in $`I`$ now gives a shorter witness from
$`x`$.

Otherwise, for red take $`p(p+m)`$ and the first route to the
part opposite $`p+m`$. For blue, at least three labels of $`I`$
are within distance $`m-1`$ of $`p`$. Take two on the same
side of the cut. Use the second route to the other side, attaching
$`p`$ to one of the two labels to avoid a repeated length.
Again both slides are possible. The new word identifies $`p,z`$.
The two length-$`m`$ edges are on a common cycle, via $`z,w`$
and a join between the two parts of $`v`$ if necessary. This
contradicts the projection theorem and proves the local test.

Taking a subtree edge at $`\beta-m`$ gives

```math
 \beta-\lambda<k\le\max(\beta-m,N-\beta+m).
```

Thus if $`\lambda\le m`$, then $`2\beta<N+m+\lambda`$.
The reflected test applies on the left.

### Concentration in two intervals

Write $`N=3m+h`$ and $`Q=h+10`$, so $`Q\ge3`$. Suppose
for a contradiction that

```math
 m>15Q+100.
```

Reflect so that $`x\le N-y`$. Put $`u=y-m`$ and let $`L`$
count labels outside $`v`$ in $`[0,x]`$. Then

```math
 x<m-10,\qquad L\le Q,\qquad L\le x+1\le u.
```

Indeed $`x\le m+(h-1)/2`$. If $`x\ge m-10`$, both $`y`$
and its counterpart $`N-x`$ are at least $`2m-9`$, and
both values of $`\lambda`$ are at most $`Q+3`$. On either
side the local test bounds the last label in the first $`m`$
positions, in the corresponding orientation, by $`2m+Q+2`$
unless there are at most three labels there. There are at most
$`Q`$ further positions per side. This leaves fewer than $`m`$
labels for the $`m`$ symbols besides $`v`$.

Now if $`L\ge4`$, the reflected test covers the entire left
side. Its parameter $`\lambda'=\max(0,N-y-m+4)`$ must exceed
$`m`$. Otherwise the least label $`j`$ on this side outside
$`v`$ satisfies $`2j>N-m-\lambda'`$. This is impossible since
$`j\le x<m-10`$ and the right side is either $`N-m`$ or
$`y-4`$. Thus $`u<h+4`$, proving the bounds.

We will cover all but at most nine labels of $`W`$ by two
intervals

```math
 M=[y,y+a-1],\qquad B=[t,t+b-1].
```

Use one of the following rules, allowing empty intervals.

1. If any $`m`$ consecutive positions in $`[y,N]`$ contain
   fewer than ten labels of $`W`$, omit these positions and
   use the two remaining intervals. Here $`t=y+a+m`$ and
   $`a+b=m+h-u+1`$.
2. Otherwise take $`M=[y,\beta]`$, $`t=y+m`$ and let $`B`$
   end at $`Z=\max W`$. Here we will prove $`Z+\beta<N+m`$,
   so $`a+b\le m+h-2u+1`$.

To justify the second rule, first note that $`y\le N-m`$.
Otherwise $`Z=\beta`$ and $`|W|\ge m-L`$ gives $`Z\ge N-Q`$,
contrary to the local test. Thus every window of $`m`$ positions
in $`[y,N]`$ contains at least ten members of $`W`$.

Any two labels in
$`W`$ can be joined in $`W`$ by at most four steps of distinct
lengths less than $`m`$, avoiding any one specified length
$`\ell`$. In particular $`W`$ lies on the blue side. For
$`p<q`$ at distance less than $`m`$ use a single step, or
an intermediate label in a window of $`m`$ positions containing
both, avoiding the midpoint and distances $`\ell`$.

For $`q-p\ge m`$, consider the lists of labels of $`W`$ in

```math
 [p+1,p+m-1],\qquad [q-m+1,q-1].
```

Each list has size at least nine. If no two-step route works,
at most three labels lie in their overlap, among
$`p+\ell,q-\ell,(p+q)/2`$. Take the last $`s`$ in the first
list outside the overlap avoiding $`p+\ell`$. Take the first five
in the second list outside the overlap avoiding $`q-\ell`$.
If all five are within distance $`m-1`$ of $`s`$, one works as
$`j`$ in $`p,s,j,q`$. At most four choices are excluded by
$`j-s=\ell`$ or an equality of two step lengths.

Otherwise $`[s,s+m-1]`$ contains, besides $`s`$, at most four
of those choices and at most three exceptions from the lists.
So the lists have a gap, and $`q-p\ge2m`$. There are at most
$`m+h+1`$ positions missing from $`W`$ on $`[y,N]`$, since
$`|W|\ge m-L`$ and $`L\le u`$. Therefore one list has size
at least $`(m-h-3)/2`$. Orient the route so this is the second
list and redo the preceding choices if necessary.

Now $`[s,s+m-1]`$ contains at least three members of $`W`$
between the lists. Indeed besides $`s`$ there are at most
one and five from the two lists respectively. Choose such a member
$`i`$ with
$`i-s\notin\{\ell,s-p\}`$. The first eight members of the second list
are within distance $`m-1`$ of $`i`$. At most $`h+1`$ positions
of that list can be too far, since $`i\ge p+m`$ and
$`q-p\le2m+h`$. Use one of the eight as $`j`$ in
$`p,s,i,j,q`$. At most seven choices are excluded by equality
of the last two lengths or by one of them equaling $`\ell`$
or either of the first two lengths. This proves the route claim.

Every length $`k`$ in the subtree spanning $`D`$ now exceeds
$`Z`$. Otherwise $`k>\beta`$ by the local test. Use the first
$`z\in W`$ with $`z\ge k`$, so that $`0\le z-k<y`$, as gaps in
$`W`$ are at most $`m`$. Repeat the proof of the test, reaching
$`y`$ by the route just proved avoiding $`y-r`$, or reaching
$`w`$ by such a route. In the blue construction with $`p=z-k`$
outside $`v`$, at least ten choices in $`I`$ are within distance
$`m-1`$ of $`p`$, so at least five are on one side of the cut.

The prescriptions still extend. With four shorter lengths one
is at least 6, and with five one is at least 8 and another at
least 6. Indeed a route of three steps in $`W`$ covers at least
$`m`$, and one of four steps covers at least $`2m`$. In the
latter case at least two steps have length at least 8, so that
even erasing one leaves a long step. The same
residue count for four and five shorter lengths as before applies.
The cycles in the local test now use the path in $`W`$ between
$`z,w`$. Applying $`k>Z`$ at $`\beta-m`$ gives
$`Z+\beta\le N+m-1`$ as claimed.

For either rule, count by $`f`$ the positions of $`M\cup B`$
belonging to $`v`$. Let $`\rho`$ be the number of repetitions
of symbols other than $`v`$ in the whole word. Then

```math
 f+\rho\le Q,\qquad u\le Q+3 .
```

Indeed the $`m+\rho`$ labels not in $`v`$ number at most
$`L+a+b-f+9`$. This gives $`f+\rho+u-L\le Q`$ using either
bound for $`a+b`$. If $`L\ge4`$ we already have $`u<h+4`$,
and otherwise $`L\le3`$ gives the second inequality.

### Moving into a sparsely occupied interval

First we show that $`b\le 2Q+11`$. Otherwise set $`d=2Q+12`$.
The bounds on $`a+b`$ give $`a\le m-Q-20`$. Select two
positions $`r_1,r_2`$ in the interval between $`M`$ and $`B`$,
each in $`v`$ together with both neighbors, with

```math
 \max(y+a+1,t-m+d,N-t+x+1)\le r_i
 \le t-\max(x+1,2).
```

For the first rule $`t=y+a+m\ge2m+1`$. This leaves at least
$`m-d-Q-3`$ choices since $`x\le Q+2`$. At most 27 are
excluded by the nine possible exceptions in the interval.
For the second rule $`t=y+m`$ and $`a\le m-Q-20`$ leave
at least two choices, with no exceptions at all.

Take the first edge of length $`k`$ on the path from $`r_1`$
toward $`r_2`$ in $`T_v`$. Then $`k\le t-x-1`$. We seek a pair
$`p=z-k,z`$ with $`z`$ among the first $`d`$ labels of $`B`$.
Require the following.

- The symbol of $`z`$ occurs only once and $`z-1`$ is outside
  $`v`$.
- Either $`p`$ is in $`v`$ or its symbol occurs just once.
  In the latter case require $`p\in M`$ and $`p\ne y`$.

Such a pair exists. There are at most $`2f+1`$ exclusions from
membership of $`z,z-1`$ in $`v`$, and at most $`2\rho`$
from repeated symbols other than $`v`$, since the ranges of
$`p,z`$ are disjoint. Also $`x<p<t`$.
At most nine exceptions in the interval between $`M,B`$ and
the position $`y`$ exclude at most ten more choices of $`z`$.
In all at most $`2Q+11`$ choices fail.

Now $`z`$ is within distance $`m-1`$ of both $`r_i`$.
If $`p`$ is in $`v`$, use the shorter edge to the $`r_i`$
opposite $`p`$. With either of the two original length-$`m`$
positions we can slide to $`zp`$, contradicting the second test
in [preserving two values](#preserving-two-values). Indeed, if the
part cut off is a single label it must be this $`r_i`$.

If $`p`$ is in $`M`$, two of $`y-1,y-2,y-3`$ are on the same
side of the cut. Attach $`z`$ at the $`r_i`$ on the other side
and attach $`p`$ to one of these two positions. Both choices
are within distance $`m-1`$, and one avoids a repeated length.
Again the slides preserve both original values. This time we have
the first contradiction of the same test. This proves the bound
on $`b`$.

### The remaining interval

Put $`A=[y,y+m-1]`$ and $`F=|A\setminus W|`$. At most $`b+9`$
labels of $`W`$ are beyond $`A`$, unless $`a>m`$, when the number
there is at most $`a-m+b+9\le Q`$. In particular

```math
 F\le L+\max(b+9,Q)\le3Q+20 .
```

Choose the last $`z`$ in the first $`\min(a,m)`$ positions of
$`A`$ with a singleton symbol other than $`v`$ and with $`z-1`$
outside $`v`$. Put $`J=y+m-1-z`$. Then

```math
 J\le4Q+21 .
```

Indeed if $`a\le m`$, the counts give
$`m-a\le L+b+9-f-\rho`$. In the $`a`$ positions at most
$`2f+2\rho+1`$ fail the two requirements. If $`a>m`$ the same
exclusion count applies to all $`m`$ positions. This proves
existence and the stated bound.

Root $`T_v`$ at any label of $`D`$. There are at least
$`m-J-2-f`$ lengths $`k>m`$ with $`z-k\in D`$. Indeed
$`z-k+m`$ can be any member of $`W`$ from $`y+1`$ to $`z-1`$.
All these lengths are at most $`\beta`$, so none occurs on the
subtree spanning $`D`$. In particular they are disjoint from
the lengths of the parent edges at the $`m-F-2`$ nonroot
members of $`D`$.

Now consider labels $`r`$ from $`y+m+1`$ to $`z+m-1`$
that lie in $`v`$ with both their neighbors. There are at least

```math
 m-J-2-(2Q+11)-31
```

such labels. Beyond $`A`$, the two intervals $`M,B`$ have
total length at most $`2Q+11`$, using $`a-m+b\le Q`$ if
$`a>m`$. Allow four neighboring positions as well. The nine
exceptions cost at most 27 further positions.

No parent edge at such an $`r`$ can have one of the lengths
$`k`$ with $`p=z-k\in D`$. Otherwise it is off the subtree
spanning $`D`$, so $`r,p`$ lie on opposite sides of its cut.
Using the shorter edge $`zr`$ permits slides to $`zp`$ with
both original values, again impossible by the second test.

We have counted three disjoint sets of lengths above $`m`$.
Consequently

```math
 2m+h\ge(m-J-2-f)+(m-F-2)+(m-J-2-2Q-42),
```

so $`m\le h+2J+f+F+2Q+48\le15Q+100`$.
This contradicts $`m>15Q+100`$ and proves the shortest run bound.

## Computational checks

The [projection checker](../../scripts/graceful-sliding/check_projection.py)
enumerates the possible two-component cuts after choosing all shorter
lengths. Independently, it tests whether deleting any symbol separates
each pair of length-$`m`$ joins. The two partitions agree for all prefix
partitions through 15 vertices, with $`1\le m<N`$. At 15 vertices there
are 255,735 such words up to renaming symbols, 5,291 with a disconnected
projection. The largest $`m`$ giving a split is 6. The smaller bound in
the first obstruction theorem uses moves between different prefixes.

The same checker verifies the
[skipped-length construction](#skipping-one-length) at
$`10\le k\le150`$. It also includes an example with the same
pattern at $`k=7,N=42`$. At $`k=7,10,11`$ it enumerates the
cuts as well, giving one block and two projection components.

The [switch checker](../../scripts/graceful-sliding/check_switch.py)
verifies the local slides that
[open these patterns](#opening-the-skipped-length-examples)
and enumerates the two-center puzzle. With seven slots it gives
100,800 trees, split into two components of 50,400 each.

```sh
uv run scripts/graceful-sliding/check_projection.py --max-vertices 15
uv run scripts/graceful-sliding/check_projection.py --skip 150
uv run scripts/graceful-sliding/check_switch.py --max-slots 7
```

The [four-vertex checker](../../scripts/graceful-sliding/check_run.py)
checks the [path test](#paths-after-cutting-the-run). Give each
component of the local two-length slide graph its own value.
For each component, the joins where its indicator times the
determinant is 1 must form a cut of the length-$`h`$ graph.
Checking all cuts works in all 6,744 components across 5,952
pairs of sets of joins that meet the usability condition.

```sh
uv run scripts/graceful-sliding/check_run.py
```
