# Bounding the first obstruction

- [Overview](#overview)
- [A sublinear bound on the first
  obstruction](#a-sublinear-bound-on-the-first-obstruction)
- [Separating labels in a short
  interval](#separating-labels-in-a-short-interval)
- [Packing the symbols into consecutive
  labels](#packing-the-symbols-into-consecutive-labels)
- [Trees meeting both ends](#trees-meeting-both-ends)
- [Finding an interval meeting every
  tree](#finding-an-interval-meeting-every-tree)
- [Concentration in the middle](#concentration-in-the-middle)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

We improve the bound $`\lfloor(N+7)/3\rfloor`$ on the [first
obstruction](lock-ends.md#moving-a-longer-edge) to a [sublinear
bound](#a-sublinear-bound-on-the-first-obstruction) of order $`\sqrt N`$, even
for each component missing the star. We move small trees toward the middle and
use two translations of long edges to separate repeated labels in a short
interval. Let $`m`$ be least such that a prefix fixing all lengths above
$`m`$ has completions both inside and outside this component. Now fix length
$`m`$ as well, staying in the component, and give each remaining tree its own
symbol. A [search with two
marks](#packing-the-symbols-into-consecutive-labels) shows that if $`s\ge30`$
symbols occur in an interval of $`m`$ labels, we can get $`s`$ **consecutive**
labels in that interval in different trees, and hence a star on those labels.
Only a [bounded number of trees](#trees-meeting-both-ends) can meet both the
first and last $`m`$ labels. In at least one of the end intervals of
$`\lfloor m/2\rfloor`$ labels even the total number of trees represented is
bounded by an absolute constant.

If the trees are spread out, a [second covering
bound](#finding-an-interval-meeting-every-tree) finds an interval of length
$`O(N/m)`$ meeting all $`m`$ trees of some prefix fixing lengths $`m`$ and
above. Counting [edges in the translates](#how-many-edges-does-each-copy-need)
improves this to $`O(N/m^2)`$ if no single tree occupies almost the whole of
the first window. In fact, a [middle interval](#concentration-in-the-middle)
of $`m`$ labels can represent $`m-O(1+N/m^2)`$ trees. For $`N=o(m^3)`$ this
gives a star on $`(1-o(1))m`$ consecutive labels within that interval. For
$`m\ge C_0 N^{1/3}`$ with $`C_0`$ sufficiently large, this forces [a large
tree](#a-large-tree-on-the-longest-edges) of size $`\Omega(m^2)`$ using only
lengths above $`N/2+\Omega(m^2)`$.

**Builds on** the [first obstruction
theorem](lock-ends.md#moving-a-longer-edge), the [extension
theorem](projection.md#prescribing-many-edges) and [growth near an
end](spokes.md#growing-from-near-an-end).

## A sublinear bound on the first obstruction

**Sublinear bound.** *At any order, every component missing the
star at 0 has a tree in a bad lock missing $`1,d`$ for some
$`d=O(\sqrt N)`$. In particular this bounds the smallest active
length whenever sliding fails.*

Fix a component $`C`$ missing the star. Let $`m`$ be least such
that some prefix with $`m`$ free lengths has a completion in
$`C`$ and one outside it. Such a prefix exists by taking only
the longest edge. As in the
[first obstruction argument](lock-ends.md#the-smallest-active-length),
there is a bad lock missing $`1,m`$ with one assignment in $`C`$.
It will suffice to bound $`m`$.

Now fix **one more** length. Write $`F`$ for a prefix of lengths
$`m,\ldots,N`$ with a completion in $`C`$. Its word has $`m`$
symbols. All its completions belong to $`C`$ by minimality.
Thus to stay in $`C`$ when changing a prefix edge we need just
one completion permitting the slide. After the slide we can
choose the shorter edges afresh.

### Translating one edge

Suppose $`m\ge10`$ and $`N\ge2m`$. Use an interval $`J`$ of at
most $`m`$ labels containing at least eight distinct symbols of
$`F`$. Take $`u\in J`$ and any other label $`v`$ in the same tree.
Use the first edge $`uy`$ on their tree path and translate
both endpoints by $`t`$ to get

```math
 r=u+t,\qquad s=y+t .
```

Suppose $`r\in J`$ has a different symbol from $`u`$, and
$`s\in[0,N]`$ has a different symbol from $`r`$. Require also that
some label in the tree of $`r`$ is within distance $`m-1`$ of
$`v`$. This is automatic when $`v\in J`$.

**Translation lemma.** *We can slide $`uy`$ to $`rs`$ in some
completion of $`F`$.*

Cutting $`uy`$ separates $`u`$ from $`y,v`$. If $`s`$ is in
one of these two parts, prescribe a short edge from the tree
of $`r`$ to $`u`$ or $`v`$ in the other. Otherwise prescribe
$`sy`$, and join $`r`$ to $`u`$ through one more label
$`z\in J`$. Use a symbol different from those of $`r,u,s`$,
and choose the two lengths distinct and different from $`|t|`$. At most three
labels with fresh symbols fail, the midpoint and the two
exterior continuations of $`ru`$. All lengths are below $`m`$.
In each case the prescriptions form a forest over $`F`$ and
put $`uy`$ on the path from $`r`$ to $`s`$. They extend to a
tree by the [extension theorem](projection.md#prescribing-many-edges)
with $`m-1`$ free lengths. This proves the lemma.

### Making the labels distinct

**Interval lemma for a component.** *Under the same hypotheses
on $`m,N,F`$, suppose $`w^2\ge N+1`$ and an interval $`J`$ of
at most $`m`$ labels contains $`13w`$ distinct symbols. Then
we can reach in $`C`$ a tree on $`w`$ consecutive labels using
the shortest $`w-1`$ lengths.*

Choose a subinterval $`W`$ of $`w`$ labels in $`J`$ with at least
$`6w`$ distinct symbols strictly to each side of it in $`J`$.
For instance mark one occurrence of each of $`13w`$ symbols
and start at mark number $`6w+1`$ from the left.

We increase the number of symbols on $`W`$ one at a time.
A prefix slide can lose at most one distinct symbol on any
fixed set of labels, since it splits a tree and merges two.
We use at most two slides of prefix edges per increase. Thus
whenever $`W`$ still has a repetition, on **each** side
we can choose $`3w`$ representatives in $`J`$ with pairwise
different symbols absent from $`W`$. Indeed the preceding
increases in at most $`w-2`$ steps could cost $`2(w-2)`$ symbols
and we exclude at most $`w-1`$ more.

Let $`u,v`$ give a repetition in $`W`$, and use the translation
lemma with the first edge $`uy`$ toward $`v`$. Write $`d=y-u`$
with its sign. Choose the $`3w`$ representatives on the left
if $`d>0`$ and those on the right otherwise. For each such $`r`$
we have $`r+d\in[0,N]`$, since $`|d|\ge m`$. If any of these
pairs has different symbols, slide to it. This gains one symbol
on $`W`$ since $`u,v`$ separate and the tree of $`r`$ misses
$`W`$.

So suppose each $`r`$ has the same symbol as $`r+d`$. List the
representatives in increasing order. For each of the middle
$`w`$ representatives $`r`$, take the first edge from $`r`$
toward $`r+d`$. Write its signed step as $`k_r`$. These steps
have distinct absolute values because the representatives
belong to different trees.

For $`k_r>0`$ take as $`z`$ any of the first $`w`$
representatives, and for $`k_r<0`$ take any of the last $`w`$.
Again $`z+k_r`$ is in range. If $`z,z+k_r`$ have different
symbols we can slide the edge of step $`k_r`$ to this pair.
Indeed the extra hypothesis in the translation lemma holds
since $`z+d`$ is in the tree of $`z`$ and is near $`r+d`$.

This slide leaves $`W`$ unchanged in its partition, and puts
$`r,r+d`$ in different trees, both missing $`W`$. The tree
of $`z`$ missed $`W`$, so even if it joined one part of the
split tree, that part still misses $`W`$. The first edge from
$`u`$ toward $`v`$ is unchanged. Now translate it to the pair
$`r,r+d`$ to gain the desired symbol.

If no second translation is possible, each of the $`w^2`$
labels $`z+k_r`$ has the symbol of its corresponding $`z`$.
They are distinct. Equal labels would force equal symbols,
hence equal $`z`$ and then equal steps. They also lie outside
$`J`$, since $`|k_r|\ge m`$. This exceeds the available
number of labels, finishing the construction.

Once $`W`$ has distinct symbols, prescribe a star on it.
This uses the shortest $`w-1`$ lengths and extends by the
extension theorem since $`13w\le m`$. The completion belongs
to $`C`$, proving the lemma.

### Bringing small trees toward the middle

We will show that some interval of at most $`m`$ labels can
be made to contain a positive fraction of all the symbols.
Using a partition into intervals and averaging would give only
order $`m^2/N`$. We use slides to obtain order $`m`$.

**Concentration lemma.** *Suppose $`N\ge2m`$ and
$`m\ge100\sqrt{N+1}`$. Put $`b=\lfloor m/4\rfloor`$. We can
reach a prefix, still with all completions in $`C`$, in which
some $`b`$ consecutive labels represent at least $`b/2`$ symbols.*

Call a prefix tree small if it has fewer than $`m/16`$ labels.
We first describe one step on the left half $`[0,\lfloor N/2\rfloor]`$.
Let $`L,J`$ be consecutive intervals here, in this order, with
$`1\le |L|\le b`$ and $`|J|=b`$. Suppose $`J`$ represents
fewer than $`b/2`$ symbols. Let $`r\in L`$ have a small tree
absent from $`J`$.

For every $`u\in J`$ with a repeated symbol in $`J`$, take a
second occurrence $`v\in J`$ and use the first edge $`uy`$
on the tree path from $`u`$ toward $`v`$. The lengths
$`h=|y-u|`$ are all different, since no prefix edge has both
ends in $`J`$. There are more than $`b/2`$ choices. For each
we have

```math
 r+h\le r+N-u<N .
```

Thus we can choose one with $`s=r+h`$ outside the tree of
$`r`$. We claim we can slide $`uy`$ to $`rs`$. This time
$`y`$ might lie to the left of $`u`$ and $`s`$ need not
be near $`y`$.

**A path avoiding one tree.** Join $`s`$ to $`u`$ by steps of
distinct lengths below $`m`$, avoiding the labels of the tree of
$`r`$ and both lengths $`u-r,v-r`$. Indeed $`s-u>m/2`$.
While the remaining distance is at least $`m`$, step left by
an integer in $`[m/2,3m/4]`$, avoiding all forbidden labels and
lengths including those already used. This takes at most
$`2N/m`$ such steps. At every choice there are fewer than
$`m/16`$ forbidden labels and at most $`2+2N/m`$ forbidden
lengths.

Now the remaining distance is at least $`m/4`$ and less than
$`m`$. Finish in two steps through a strictly intermediate
label. Avoid the forbidden labels, the midpoint and at most two
positions per forbidden length. There is room since
$`m\ge100\sqrt{N+1}`$.

Stop on first reaching the tree of $`u`$ and erase repetitions
on passing to symbols. This path may be empty. It reaches one
of the two parts of that tree cut by $`uy`$. Attach $`r`$
directly to whichever of $`u,v`$ lies in the other part.
The prescriptions form a forest over the prefix and put
$`uy`$ on the path between $`r,s`$. At most $`2N/m+3`$ short
edges were prescribed, so they extend by the
[extension theorem](projection.md#prescribing-many-edges). This proves
the claim.

**Discarding intervals.** Retain a single interval, initially
the whole word. Maintain the condition that every small tree
has a representative in the retained interval. To discard a
leftmost block $`L`$, let $`J`$ be the next block as above.
Write $`I`$ for the interval that will remain, including $`J`$.

As long as a small tree misses $`I`$, it has a label $`r`$
in $`L`$. Unless $`J`$ already proves the lemma, perform the
slide just constructed. This **increases** the number of symbols
in $`I`$. Splitting the tree of $`u`$ gives two trees represented
in $`J`$. Merging at $`rs`$ costs nothing on $`I`$ since the
tree of $`r`$ missed it. No tree absent from the retained
interval $`L\cup I`$ was split. Such trees can only grow.
Thus the condition still holds before discarding $`L`$.
After finitely many increases it holds on $`I`$ itself,
unless we have already finished.

Discard blocks of at most $`b`$ labels from the left until
only $`b`$ labels of the left half remain. Repeat by reflection
on the disjoint right half. We would finish with at most
$`2b`$ labels representing all small trees. Yet there are
at least

```math
 m-16(N+1)/m>2b
```

small trees. This contradiction proves the concentration lemma.

### The square root bound

Take $`w=\lceil A\sqrt{N+1}\rceil+1`$, where $`A\ge1`$ is at least the
constant in [growth from a
star](growing-intervals.md#starting-with-a-star-on-the-interval). We have
$`N\ge2m`$ from the [run argument](lock-ends.md#moving-a-longer-edge) applied
to the two values, membership and nonmembership in $`C`$.

If $`m\ge120w`$, the concentration lemma gives an interval with
at least $`13w`$ distinct symbols. The two translations and
the final prescription give a star on $`w`$ consecutive labels
using the shortest $`w-1`$ lengths. Growth from this star
puts the full star in $`C`$. Hence $`m<120w`$, as claimed.

## Separating labels in a short interval

The two translations in the
[interval lemma for a component](#making-the-labels-distinct)
suffice when many symbols are available. We can replace the
size condition involving $`N`$ by an **absolute constant**.
The number of prefix changes in one separation is now unbounded.
Only the net change of the partition matters.

Use the same $`C,m,F`$ as in the
[sublinear bound](#a-sublinear-bound-on-the-first-obstruction).
We work with $`N\ge2m`$. In particular any forest over a current
prefix using at most $`\lfloor m/2\rfloor`$ short edges of
different lengths extends. Here short means $`1,\ldots,m-1`$.
Each time we slide a prefix edge in one completion, all
completions of the resulting prefix still belong to $`C`$.

**Local separation.** *Let $`J`$ have at most $`m`$ consecutive
labels. Suppose $`u,v\in J`$ have the same symbol, and cutting
a prefix edge of length $`d`$ separates them. Write $`R`$ for
the prefix with this edge removed. Let $`I_0\subset J`$ be an
interval such that*

- *at least 60 symbols of $`F`$ from a specified set occur there,
  excluding the symbol of $`u,v`$, and*
- *either $`I_0+d`$ or $`I_0-d`$ lies in $`[0,N]`$.*

*We can reach another prefix for $`C`$ whose partition is the
partition of $`R`$ with just two trees merged. At least one of
these two has a specified symbol.*

For a set $`W\subset J`$ containing $`u,v`$, specify the symbols
absent from $`W`$. The number of symbols on $`W`$ then increases
by one, and on any other set it falls by at most one. The count on
$`J`$ itself cannot fall because the split is witnessed there.

### Short paths between copies

Take a shortest subinterval $`I`$ of $`I_0`$ containing 60
specified symbols. It contains exactly 60. Give these 60 trees
of $`R`$ distinct names, writing a blank for all other trees.
A copy means a full occurrence of the resulting word on $`I`$
in the word on $`[0,N]`$. The first and last names each occur
only once on $`I`$, by minimality. They are distinct, and
different copies are disjoint.

We will often join two trees by a short path. Each tree to be
joined will have a representative somewhere in a copy or in
$`J`$, possibly in different intervals for the two trees.
Besides the endpoints and a bounded number of exceptional trees
we can use the named trees as intermediates. Fix one representative
of each name on $`I`$ and use the corresponding occurrences in
copies. Both endpoint intervals then have the same 60 potential
intermediates.

More precisely, with at most ten names excluded and at most
four short lengths already used, we can use three new short
lengths. Join the first endpoint to a fresh name $`i`$ in its
interval, join $`i`$ to another fresh name $`j`$ in $`I`$, and
join $`j`$ to the second endpoint in its interval. Use $`J`$ as
the first or last interval when needed, still taking the fresh
representative in $`I`$. Write $`p,q`$ for the endpoints in
coordinates translated back to $`J`$. Choose the representative
$`x`$ of $`i`$ avoiding $`p,q`$ and the used distances from
$`p`$. For the representative of $`j`$ avoid $`x,q`$, their
midpoint and the five or fewer forbidden distances from either.
The counts exclude at most $`10+2+8`$ and $`11+3+20`$ choices,
respectively. This proves the assertion.

### When a translate fails to match

Start a search at length $`d`$. At any reached length $`f`$,
use all pairs at distance $`f`$ of corresponding positions
in two copies, using only names other than the first and last.
For each such pair reach all lengths on its path in $`R`$.
All these paths are inside named trees.

Consider cutting the original edge of a reached length $`f`$
in $`F`$. If $`f=d`$ its two sides have representatives
$`u,v`$ in $`J`$. Otherwise they have representatives in copies
from the pair used to reach $`f`$. We claim the following
alternative.

- We can slide this edge in a completion of $`F`$ to a pair
  joining a named tree of $`R`$ to a different tree of $`R`$.
- For every copy translated by $`f`$ in either direction, if
  the portion in range includes the images of two different
  names, the **entire** portion matches, including the blanks.

To prove this, consider such a portion. Suppose first that
some name changes to another name. The pair joins different
trees of $`F`$. Make them reach opposite sides of the cut by
the short paths above. If one already lies on a side, just
join the other to the opposite side. This puts the cut edge
on the path of the pair. The same argument works if a blank
changes to a name, since the blank has a representative in
the original copy. We can also use it if a name changes to
a blank in the tree of $`u,v`$, using $`J`$.

It remains to consider a name changing to a blank in some
other unnamed tree. Choose another position in the portion
with a different source name. If this second name stays the
same, join its image to the blank image by their short edge.
Put the two source positions on opposite sides as before.
This allows a slide to the first pair. If the second name
also changes to a blank in another unnamed tree, join the
two blank images by their short edge unless they already
belong to the same tree. Put the two source positions on
opposite sides. In a completion the blank images are on
the same side, so **at least one** of the two pairs crosses.

These prescriptions form a forest over $`F`$. They use at
most seven short edges, with distinct lengths by the path
construction. Exclude the named tree cut, the two source
names, any named target and the earlier intermediate names.
There are more than enough names. Extension therefore proves
the alternative.

### Lifting the search

If the first alternative holds, take a shortest search path
$`d=d_0,\ldots,d_l=f`$ and let $`b_i`$ be the pair used to
discover $`d_{i+1}`$, for $`i<l`$. Write $`b_l`$ for the pair
given by the slide. Change the original positions to $`b_i`$
in decreasing order of $`i`$. The first change is already
justified. We explain why each later change also works in
some completion.

In $`R`$ any subset of the replacements
$`e_{d_{i+1}}\to b_i`$ for $`i<l`$ preserves the forest
and its partition. Indeed perform them in decreasing order,
ignoring lengths. The path for $`b_i`$ is still present by
shortestness. Thus at a change with $`0<i<l`$, the common
part before restoring $`e_d,b_l`$ is such a forest with
$`b_{i-1},b_i`$ missing. Use the replacements from $`i-1`$
onward. At $`i=0<l`$ it lacks just $`b_0`$ and we restore
only $`b_l`$. The two joins $`e_d,b_l`$ are independent even
on the unsplit trees of $`R`$, since just the latter meets a
named tree. This also shows that all states are forests.

Every part of a split tree has an endpoint of one of the
missing pairs, hence a representative in a copy. Consequently
both ends of both positions in each remaining change have
representatives in copies or in $`J`$, after contracting the
common part. Indeed the internal positions are in named trees,
and $`e_d`$ has the two representatives $`u,v`$. Match shared
end trees to themselves and pair the remaining ends arbitrarily.
Join the nontrivial matches by the short paths above, excluding
the at most two split names, the names on $`b_l`$, the names at
the positions and previously used intermediates. In fact every
named tree at these positions is split or on $`b_l`$.

The two positions are now parallel nonloops. With the old
position the prescriptions extend to a tree, so a slide works.
This proves all the changes. At the end the partition of
$`R`$ has just the merge $`b_l`$, as required.

### Counting partial translates

Suppose only the second alternative holds at every reached
length. Let $`v_0,z_0`$ start the leftmost and rightmost
copies and put $`L=|I|`$. Let $`Q`$ be the reached lengths
$`f`$ satisfying $`v_0+L-1+f\le N`$. This includes $`d`$,
since we have a full translate of the original copy and
it matches.

For each $`f\in Q`$ we have a copy at $`v_0+f`$. Draw the
58 pairs from the leftmost copy to this copy, using one
representative per name other than the first and last. These
are disjoint stars of total rank $`58|Q|`$. Their ends are
spanned by original edges of reached lengths in $`R`$, by
the search rule.

Identify all labels except the chosen 58 positions in each
full copy to a single vertex. The stars keep their rank. At
most two reached lengths outside $`Q`$ can have an edge meeting
a retained label.

1. If the retained label is a lower endpoint, translating the
   leftmost copy to the right gives a partial translate including
   the first name and at least one other. It matches. Two such
   partial translates are impossible, since the later first name
   would occur in the earlier translate.
2. If it is an upper endpoint, translating the last copy to the
   left gives at least the last name and one other. This also
   matches. The translate must be partial since its start is
   strictly before $`v_0`$. Again there is at most one, now
   by uniqueness of the last name.

Thus $`58|Q|\le |Q|+2`$, impossible. This proves local separation.

### A constant number of spare symbols

**Corollary.** *If $`w\ge1`$ and some interval $`J`$ of at most
$`m`$ labels has $`5w+120`$ different symbols, there is a tree
in $`C`$ whose shortest $`w-1`$ edges form a star on $`w`$
consecutive labels.*

Mark one occurrence of each of these symbols. Choose $`W`$
of $`w`$ consecutive labels with at least $`2w+60`$ marks
strictly on each side. While a repetition remains at $`u,v`$
in $`W`$, take the first edge from $`u`$ toward $`v`$. For
a positive step choose the portion of $`J`$ to the left of
$`W`$ as $`I_0`$, and otherwise the portion to its right.
Translation in that direction stays in range since the step
has size at least $`m`$. Previous separations cost at most
$`w-2`$ symbols on either side, and at most $`w-1`$ further
symbols are present on $`W`$. Local separation therefore
applies with the symbols absent from $`W`$. Once all labels
on $`W`$ have different symbols, prescribe the star and extend.

This argument also works at a specified $`W`$ when the supply
of symbols is on just one side and all required translations
fit. For example if $`\max W\le N/2`$, the left supply suffices.

## Packing the symbols into consecutive labels

The loss in the [local corollary](#a-constant-number-of-spare-symbols)
can be removed altogether if we can choose where to put the star.

**Packing theorem.** *Use $`C,m,F`$ as in
[local separation](#separating-labels-in-a-short-interval).
If an interval $`J`$ of at most $`m`$ labels represents $`s\ge30`$
trees of $`F`$, we can reach a prefix for $`C`$ with $`s`$
consecutive labels of $`J`$ in different trees.*

In particular we can put a star on those labels using lengths
$`1,\ldots,s-1`$. Add the remaining lengths below $`m`$ in
decreasing order. Before adding $`d`$ we have $`d-s+2`$ trees.
All pairs of length $`d`$ together would leave at most
$`d-s+1`$, since the star joins $`s`$ residues. So one pair
works.

We will mark just two distinct trees $`A,B`$. Call the trees
meeting the union of the two intervals below local, and the
unmarked local trees ordinary. Labels in ordinary trees may
change trees during the argument. The two marks
will give routes for the slides even in an interval where all
but its first and last labels are in a single ordinary tree.

### Two marked trees

Take intervals $`U,W\subseteq J`$ with the following properties.

- There is a repetition in $`U`$, and neither mark occurs there.
  At least 30 trees meet $`U\cup W`$.
- The word on $`W`$ starts with $`A`$, ends with $`B`$ and has
  only ordinary trees in between. Its size $`w`$ is at least 9.

In each ordinary tree meeting $`U`$, take the minimal subtree
spanning its labels in $`U`$. In each other ordinary tree take
a single representative in $`W`$. Write $`H`$ for this forest
and call its edges initial. They separate labels of $`U`$ in
their respective trees.

**Two-mark lemma.** *We can increase the number of trees
represented in $`U`$, without decreasing the number in $`J`$,
if either*

- *some initial length $`d`$ gives a full translate
  $`W+d`$ or $`W-d`$ in $`[0,N]`$, or*
- *$`U\subset W`$.*

The packing theorem follows. Take a shortest subinterval of
$`J`$ representing at least $`s`$ trees in some prefix for $`C`$.
It has exactly $`s`$ symbols and its first and last symbols
are unique there. If there is a repetition, take this interval
for $`W`$ and its interior for $`U`$. Increasing the count in
$`U`$ gives at least $`s-1`$ there. We need one more symbol
when equality holds. In the construction below we also keep
at least $`s`$ symbols **on $`W`$**, by using $`W`$ itself in
place of $`J`$. So either $`U`$ or $`U`$ with one endpoint
restored contradicts minimality.

### A search in a tree

A copy is any interval of
$`w`$ labels with marks $`A,B`$ in order at the two ends and
all other labels in ordinary trees. Two copies with different
starts are disjoint.

Take all ordinary trees, identifying **all** vertices of $`H`$
to a single root and deleting its edges. This gives a tree
$`T`$. Begin a search with all initial lengths. On first
reaching any other length record how it was reached. At a
reached length $`f`$ use every pair of copies whose starts
differ by $`f`$. For the positions in the copies numbered
$`0,\ldots,w-1`$, use offsets

```math
 1\le j\le w-2,\qquad 2j\ne w-1,
```

also excluding the one offset used to reach $`f`$, if any.
For each remaining $`j`$, reach every length on the path in
$`T`$ between the two labels at offset $`j`$. Record the
previous length, pair of labels and offset for each discovery.
Process lengths in order of increasing search distance.

Here is what the two ends of a copy provide. Cut the edge of
a reached length $`f`$ in $`F`$. For an initial length, both
parts are represented in $`J`$. Otherwise one part has the
representatives in $`H`$ and the detached part has a label at
the recorded offset $`j`$ in a copy. From this part we can
reach $`A,B`$ directly by short edges of distinct lengths
$`j,w-1-j`$.

Throughout the proof, two trees represented in $`J`$ can be
joined by two short edges via a fresh tree there. We use at
most two such paths at a time. Exclude the trees at the four
ends, both marks and an earlier intermediate tree. With at most
four distances already used, exclude also the midpoint of the
chosen representatives and at most 16 labels giving one of the
used distances. Fewer than 30 exclusions suffice. We use paths
only for nontrivial joins and prescribe at most six short edges,
so the extension theorem applies.

### Testing a translate

At any reached length $`f`$ we claim the following alternative.

1. We can slide $`e_f`$ in some completion of $`F`$ to a pair
   between different trees of $`F`$, either from a mark to a
   local tree or from a local tree to a nonlocal one.
2. Every translate by $`\pm f`$ of a copy matches the three
   classes (the two marks and the ordinary trees) throughout
   its portion in range, provided this portion has at least
   two labels.

In proving this, we can put any two different local trees on
opposite sides of the cut, using specified labels in the two
trees, with one short length forbidden. More precisely, join the
two labels to opposite parts of the cut by short paths as needed.
Match a part to itself whenever possible. If there is a detached
part needing a connection, take an available mark from it by
one short edge, then continue via $`J`$. If that mark is one of
the two targets, assign this target to the detached part. This
is consistent since the part containing the original representatives
is ordinary. If the detached part itself is already a target, we
need only the other connection in $`J`$. In all cases the
prescriptions form a forest with $`F`$, putting $`e_f`$ on the
path between the labels.

Consider the end of the source copy present in the portion.
If its mark goes to a different local tree, the first alternative
holds immediately. If it goes to a nonlocal tree, take a second
source label in the portion. If this label goes to the original
mark, we again have the first alternative. Otherwise proceed as
follows.

- If the second image is local, put it and the original mark
  on opposite sides. Attach the nonlocal image to the second
  image by their short edge, whose length we reserved. The
  first pair crosses.
- If both images are nonlocal, put the two source labels on
  opposite sides. Connect the images by their short edge if
  in different trees. At least one pair crosses.

Thus the end mark persists. Apply this at both ends when both
are present. If an ordinary label goes to a mark we have the
first alternative. If it goes to a nonlocal tree, use the
matching end mark to attach its image, putting the source label
on the opposite side from the mark. This proves the claim.

### Reversing the search

Suppose the first alternative occurs, with search path
$`d_0,\ldots,d_l=f`$. For $`i<l`$ let $`b_i`$ be the pair of
length $`d_i`$ used to reach $`d_{i+1}`$. Let $`b_l`$ be the
pair giving the slide. We change $`e_{d_i}`$ to $`b_i`$ in
decreasing order of $`i`$. Only the first slide has been
justified so far.

In $`T`$ any subset of the replacements

```math
 e_{d_{i+1}}\to b_i\qquad (i<l)
```

gives a tree. Perform these replacements in decreasing order,
ignoring lengths. The original path for $`b_i`$ contains
$`e_{d_{i+1}}`$ and stays intact up to this step, since a later
edge on the path would have been reached sooner. On undoing
the identification of $`H`$, each resulting branch attaches
at one vertex of $`H`$. It may have changed ordinary trees.

Thus at the end we have these branches on $`H-e_{d_0}`$,
with $`A,B`$ and the nonlocal trees still separate, followed
by the one merge $`b_l`$. This merge is still between different
trees. It costs nothing on $`U`$, since at least one end is
in a mark or a nonlocal tree. The split gains a tree on $`U`$,
and all local trees retain representatives in $`J`$ before
the merge. Nonlocal trees were untouched up to the merge, so
$`J`$ loses nothing either.

For the slide at $`0<i<l`$, consider the common part of the
two states in $`T`$. Take the replacements with indices
$`i-1,\ldots,l-1`$ and then delete $`b_{i-1},b_i`$. This is
exactly that common part. We have two detached pieces. Each
has a label at the offset of a deleted pair in a copy, and we
can use **different** pairs for the two pieces by taking for
each piece its deleted edge toward the root. Their offsets
are different by the search rule. Restoring either of the two
positions for the slide gives a forest in $`T`$, using the
subset assertion above. For $`i=0<l`$ we have just $`b_0`$
deleted, one detached piece and the additional split in $`H`$.
Again restoring either position gives a forest before adding
$`b_l`$. In each case adding $`b_l`$ preserves the forest,
since a mark or a nonlocal tree is still separate.

It remains to match the two positions in this common forest
including $`b_l`$. Apart from the detached pieces, every
endpoint has a representative in $`J`$. Neither position uses
a marked tree before $`b_l`$ is added. Choose a mark that was
not joined to an ordinary tree or detached piece by $`b_l`$.
Such a mark always exists, even when the marks were joined to
each other. Its tree is off both positions.

Match any shared end trees to themselves. At most one remaining
end of each position can lack a representative in $`J`$.
Indeed in the case of two detached pieces both positions meet
at least one of them, since adding either to the common part
in $`T`$ gives a forest. So a position meeting both pieces
has a shared end. If two remaining ends lack representatives,
match them to each other through the chosen mark. Their two
distances to that mark are different. If only one such end
remains, first reach the chosen mark from it and continue
from $`J`$. Finish the matches by disjoint short paths in
$`J`$ as before. The prescriptions put the two positions
parallel after contraction and form a forest with the old one.
Extending and sliding proves the step. This completes the
construction whenever the first alternative occurs.

### Counting the interior positions

Suppose instead that all the translates in the second
alternative match. There is a full translate of $`W`$ by an
initial length. We need only check this for $`U\subset W`$.
Reflect so that $`W=[a,b]`$ has $`a\le N-b`$. The path in
$`H`$ between two equal symbols in $`U`$ has at least two
edges, since all its lengths are at least $`m`$. Its two end
edges touch the interior of $`W`$. Their lengths are thus at
most $`N-a-1`$. Both translations to the right include at least
two labels. If both were partial, the later first mark would
occur inside the earlier partial copy, which is impossible.

Let $`v,z`$ be the first and last starts of copies. Write
$`D`$ for the set of reached lengths and put

```math
 Q=\{f\in D:v+w-1+f\le N\},\qquad q=|Q|.
```

We have $`q\ge1`$ and copies at $`v`$ and at every $`v+f`$ for
$`f\in Q`$. For each of these shifts at least $`w-4`$ pairs
of corresponding interior labels were used by the search.
Their ends are connected by original edges of lengths in
$`D`$ after identifying the labels of $`U`$ and the single
representatives of the other ordinary trees. Indeed all of
$`H`$ is then connected and the paths in $`T`$ were searched.

Keep the interior labels in these $`q+1`$ copies except for
those in $`U`$ and the single representatives. Identify
everything else to one vertex. For each offset the pairs form
a star, and there were no shared vertices between offsets.
Only two copies can have any of their interior labels identified.
One is $`W`$ itself, if present, and the other can contain
$`U`$. Indeed an interval missing both marks cannot meet two
copies. For $`q\ge2`$, if two copies are affected, discard all the
pairs to one affected copy other than the first. Then at most
one vertex per star is identified, preserving the rank of the
remaining pairs. For $`q=1`$ the two ends of each pair cannot
both be in $`J`$ since their distance is at least $`m`$.
The projected pairs therefore have total rank at least
$`\max(1,q-1)(w-4)`$.

At most two lengths in $`D\setminus Q`$ can meet any retained
label. For a lower endpoint, translating the first copy right
gives a partial copy with at least two labels. Only one such
length is possible by uniqueness of the first mark. For an
upper endpoint translate the last copy left. This includes at
least two labels and must be partial, since otherwise it starts
before $`v`$. Again at most one length works, by uniqueness of
the last mark.

All the projected pairs are spanned by at most $`q+2`$ original
edges, yet $`\max(1,q-1)(w-4)>q+2`$ since $`w\ge9`$. This
contradiction proves the two-mark lemma.

## Trees meeting both ends

Use $`C,m,F`$ as in [local separation](#separating-labels-in-a-short-interval).
For $`1\le t\le m`$ write

```math
 L_i=i,\qquad R_i=N-i,\qquad
 W_t=\{L_i,R_i:0\le i<t\}.
```

An interval at one end always includes the extreme label.
A tree is called shared here if it meets both end intervals of
$`m`$ labels.

**End theorem.** *There is an absolute constant $`K`$ such that
every prefix $`F`$ for $`C`$ has at most $`K`$ shared trees.
Moreover, for any $`p,q\ge1`$ with $`p+q\le m+1`$, at least one
of the first $`p`$ and last $`q`$ labels represents at most $`K`$
trees.*

Here $`m`$ is least such that a prefix of lengths $`m+1,\ldots,N`$
has completions inside and outside $`C`$. The theorem applies to
every prefix of lengths $`m,\ldots,N`$ with a completion in $`C`$.
We first prove a finite statement.

**Concentration at the ends.** *If there are at least $`3w+120`$
shared trees, we can get $`w`$ different symbols on $`W_w`$.*

This is best possible for the number obtained. The $`w`$ longest
edges have both ends in $`W_w`$, which has $`2w`$ labels. We use
both positions $`L_0R_j,L_jR_0`$ of length $`N-j`$. This gives
two labels per length in the count that forces the search to
succeed.

### Connecting the two intervals

We may use [local separation](#separating-labels-in-a-short-interval)
with $`J=W_m`$ in place of a single interval, provided there
are 60 shared trees distinct from the tree being cut and the
60 named trees. Use $`I_0`$ in just one interval as before.
Also, between two positions of the same length in $`W_m`$,
whenever both give forests with the other prefix edges, we may
make the change using only the shared trees for intermediate
steps, provided 60 are available away from the end trees.

Here are details for both assertions. In the second, contract
the common part and match up the ends of the two positions as
in [lifting the search](#lifting-the-search). It suffices to
form the short paths, since extension and a slide then work
as before. For the first assertion, only the construction of
short paths needs a change.

For an endpoint in a copy use one of the 60 named trees as
intermediate, with its representative in that copy. For an
endpoint in $`W_m`$ use a shared tree with a representative at
the same end. Join these two intermediates via representatives
in the end interval containing $`I_0`$. The names in each list
have distinct representatives wherever used, even if the order
varies. Excluding at most ten trees from either list leaves
50 candidates each. We can take the three lengths different
and avoid up to four earlier lengths.

Indeed take 50 candidates on each side. Remove at most eight
choices on either side for the first and last distances. From
the remaining lists of 42 each, equal intermediates cost at
most 42 pairs. Each forbidden middle length costs at most
$`2\cdot42`$ pairs, and so does each equality of two lengths,
by fixing one representative first. The exclusions cost at
most $`(1+8+6)42<42^2`$ pairs. This proves the claims.

### A search from the terminal labels

Suppose $`W=W_w`$ represents $`s<w`$ symbols. We will gain one
as long as there are 120 shared trees missing $`W`$.
Reserve 60 of these for short paths, and take the other 60 as
the specified symbols for local separation.

In each tree meeting $`W`$ take its minimal subtree spanning
the labels of $`W`$ in that tree. Call their union $`B`$,
including the isolated representatives. Start a search with
all edge lengths of $`B`$. For every reached length
$`f=N-j`$ use the following rules.

- For $`j\ge m`$ stop. We can translate the whole left interval
  of $`m`$ labels by $`f`$, so can apply local separation to
  this length once we have found representatives of both sides
  of its cut in $`W_m`$.
- For $`j<m`$ examine $`L_0R_j,L_jR_0`$. If some endpoint
  is in a tree missing $`W`$, stop with that pair.
- Otherwise reach the lengths on the paths from $`R_j,L_j`$
  to $`B`$, ending on first hitting $`B`$.

The search must stop. Otherwise write $`D`$ for the set of
reached lengths and $`b`$ for the number of edges of $`B`$.
We have $`b\ge 2w-s`$. Outside $`W`$, the pairs we examine
give at least $`2(|D|-w)`$ distinct labels. Each is in $`B`$
or has its path into $`B`$ among the reached edges. There are
$`b+s-2w`$ labels of $`B`$ outside $`W`$ and each further label
requires its own parent edge. Thus

```math
 2(|D|-w)\le b+s-2w+|D|-b,\qquad |D|\le s.
```

But $`|D|\ge b\ge2w-s>s`$.

### Making the changes

Take a shortest path $`d_0,\ldots,d_l`$ to a stop.
For $`i<l`$, let $`b_i`$ be the pair examined to discover
$`d_{i+1}`$. We will move $`d_i`$ to $`b_i`$ in reverse order
after acting at $`d_l`$. Only $`d_0`$ is from $`B`$.

Orient the branches outside $`B`$ in the trees meeting $`W`$
toward $`B`$. Each replacement $`e_{d_{i+1}}\to b_i`$, ignoring
lengths, reattaches a branch to $`W`$. Every subset of these
replacements works in decreasing order. In fact the original
path from the far endpoint of $`b_i`$ to $`B`$ is intact by
shortestness. Cutting $`e_{d_{i+1}}`$ detaches the endpoint
from $`B`$ and the new edge attaches it to a label of $`W`$,
possibly in another tree. The edges of $`B`$ stay unchanged.

At the stop we can split $`e_{d_l}`$ and merge one tree missing
$`W`$ with another tree.

- In the first stop rule use local separation. For $`l=0`$
  the cut separates labels of $`W`$. Otherwise we have the
  endpoint of $`b_{l-1}`$ in the branch, and a label of $`W`$
  in the other part. All are in $`W_m`$. Internal changes in
  the proof of local separation are confined to the named trees,
  which all miss $`W`$.
- In the second rule slide to the pair at the stop. Both
  positions have endpoints in $`W_m`$. The new one joins a tree
  missing $`W`$ to one containing an extreme.

In either case we now have the original trees meeting $`W`$
with the last edge cut, and one new join with at least one
end in a tree originally missing $`W`$. The other changes are
internal to trees missing $`W`$. At most one of the 60 reserved
trees is affected. In the second rule, if the new join uses a
reserved tree, we may take an unused specified tree instead as
a helper. In the first rule we can likewise use a specified tree
off the new join, since the internal replacements preserve its
label set.

For each $`i<l`$ change $`e_{d_i}`$ to $`b_i`$ in decreasing
order. After the change, ignoring the new join, the trees
originally meeting $`W`$ have the replacements with indices
$`i,\ldots,l-1`$ above, with $`e_{d_i}`$ missing. Thus all
states are forests, including on restoring the new join.
Both positions of each change are in $`W_m`$, so the short
paths give each slide in a suitable completion. Finally
$`B`$ has lost $`e_{d_0}`$ and all branches still attach to
it. Both parts of that cut meet $`W`$. The new join does not
merge any two trees represented on $`W`$.

We lose at most two shared trees **among those missing**
$`W`$, since only the two trees of the new join can be lost
from this supply. Initially there are at least $`2w+120`$
in the supply. We need fewer than $`w`$ steps, proving
concentration at the ends.

### Obtaining the shared trees

Choose an absolute integer $`w`$ sufficiently large. If there
are $`3w+120`$ shared trees, concentration gives $`w`$ distinct
symbols on $`W_w`$, so one end represents at least $`w/2`$.
Use the [local corollary](#a-constant-number-of-spare-symbols)
there to get a star on $`\lfloor w/12\rfloor`$ consecutive
labels, within $`w`$ of an end. This suffices for
[growth near an end](spokes.md#growing-from-near-an-end), since the
required distance bound is quadratic in the size of the star.
This contradicts the choice of $`C`$.

To prove the other assertion, put $`r=3w+120`$. Count trees
containing at least one of the $`m`$ longest edges. Each of
these edges goes between the two end intervals of $`m`$
labels, so each counted tree is shared. Suppose fewer than
$`r`$ are counted, but the first $`p`$ and last $`q`$ labels
each represent at least $`3r`$ trees.

Take a label $`L_i`$ in the first interval and $`R_j`$ in
the last, in distinct uncounted trees. We can require that
the edge of length $`N-i-j`$ is in a tree containing at least
two of the $`m`$ longest edges. Indeed $`i+j\le m-1`$. For
fixed $`i`$, exclude the fewer than $`r`$ trees counted,
the tree of $`L_i`$ and fewer than $`r`$ unsuitable offsets.

Slide this edge to $`L_iR_j`$. Join the old left endpoint
to $`L_i`$ by a path through a fresh label in the left interval,
and do the same on the right. Use different intermediate trees
off the three in question, and four distinct short lengths.
Each choice excludes only the midpoint and at most four labels
per earlier length besides the trees already used. Extension
gives the slide. We gain a counted tree since the old one
retains at least one of the longest edges in one of its parts.

Starting with $`4r`$ symbols in each interval we can iterate,
since a slide costs at most one symbol in either interval.
Reaching $`r`$ counted trees gives the contradiction above.
This proves the end theorem with $`K=4r`$.

## Finding an interval meeting every tree

[Moving small trees](#bringing-small-trees-toward-the-middle)
requires $`m`$ to be large compared with $`\sqrt N`$. Here is
a different argument that works for smaller $`m`$. It gives
a gain by a factor of order $`m`$ over averaging when the
symbols are spread out.

Use the same $`C,m`$ and prefixes $`F`$ with $`m`$ symbols as
in the [sublinear bound](#a-sublinear-bound-on-the-first-obstruction).
Let $`s`$ be the largest number of distinct symbols in $`m`$
consecutive labels, maximizing over these prefixes. Let $`L`$
be the fewest labels in an interval meeting all $`m`$ trees,
also optimizing over the prefixes.

**Covering bound.** *For $`m\ge40`$, if $`s\le m/8`$ then*

```math
 L\le\frac{N}{2(m-s)},\qquad
 s\ge\frac{49m^3}{32N}.
```

In particular, in any family with $`m/N^{1/3}\to\infty`$, the
[packing theorem](#packing-the-symbols-into-consecutive-labels) gives
a tree in $`C`$ with a star on
$`w=\Omega(\min(m,m^3/N))`$ consecutive labels, using the
shortest $`w-1`$ lengths. Indeed $`s`$ tends to infinity and
we can take $`w=s`$. Each such star must
be at distance $`\Omega(w^2)`$ from **both** ends, by
[growth near an end](spokes.md#growing-from-near-an-end).

We prove the covering bound.

Choose a minimizing interval $`[a,b]`$ for $`L`$, reflecting if
needed so $`a\le N-b`$. The symbol $`A`$ at $`a`$ occurs there
just once. Write $`J=[a+1,b]`$ and use the $`m-1`$ symbols
on $`J`$ for short edges. We have $`L>7m`$ by covering with
intervals of $`m`$ labels.

### Holding two lengths in reserve

On the $`m-1`$ symbols in $`J`$, reserve $`r`$ distinct short
lengths, where $`1\le r\le5`$. Prescribe a forest of $`r-1`$
edges. The prescriptions are just identifications. We can add
one position in $`J`$ of each unreserved length in $`[1,m-1]`$
to form a tree.

Indeed for a single length $`d`$ all labels of each residue
modulo $`d`$ are connected. The first $`d`$ labels of $`J`$
then give at most $`s`$ components. Hence any nonempty set
of at most $`(m-1)/2`$ unreserved lengths has rank at least
$`m-1-s-4`$ after contraction, enough for Rado's theorem.
Any larger set contains two consecutive lengths, except possibly
the odd lengths when $`m`$ is even, which include 1. Two
consecutive lengths $`d,d+1`$ connect all residues modulo
$`d`$ since their positions include all starts in the first
$`d`$ labels of $`J`$. Thus the rank for a larger set is full.

### A choice of attachment

Use **all** the short offsets $`D=[1,m-1]`$. Put $`r_i=a+i`$.
Suppose $`r_d,r_e`$ have the same symbol $`S`$, with $`d<e`$
in $`D`$. Cut any edge of length $`h`$ on their path in $`F`$,
splitting $`S`$ into $`X,Y`$ with $`r_d\in X,r_e\in Y`$.

**Claim.** *If a pair of length $`h`$ joins $`A`$ to another
symbol, we can slide to that pair in some completion.*

Let $`z`$ be the end of the proposed pair outside $`A`$.
Complete the tree on the symbols of $`J`$ using just one of
$`d,e`$ and all other short lengths. We want to be able to
switch the choice between $`d,e`$ without changing the side
of the cut reached from $`z`$. We can then attach $`A`$ on
the opposite side by the unused length at $`ar_d`$ or $`ar_e`$.

Call $`k\in D`$ good if

```math
 d,\ e,\ k,\ |k-d|,\ |k-e|
```

are positive and pairwise different. At most nine offsets fail,
among $`d,e,2d,2e,d+e,e-d`$ and $`d/2,e/2,(d+e)/2`$.
Take as candidates the symbols $`U\ne S`$ in $`J`$ missing
its last $`m`$ labels. There are at least four. For each use
its last occurrence $`w`$ in $`J`$, so all $`w+i`$ with $`i\in D`$
are in $`J`$ and outside $`U`$.

**One candidate.** Try the alternatives from $`w`$ to
$`w+d,w+e`$. If the latter two labels are in the same part
after the cut, reserve $`d,e`$ with the common join prescribed.
If their symbols differ before the cut, try to tie them
together through $`w+k`$ at a good offset. This works if
neither is in $`S`$ or if $`w+k`$ is outside $`S`$. Use the
two edges to $`w+k`$, omitting any loop on the symbols.
The tie survives the cut, since we use at most one actual
label of $`S`$. Reserve its lengths along with $`d,e`$,
prescribing the tie and one alternative. In both constructions
we can switch alternatives freely after completing.

**Two candidates.** Suppose none of these constructions applies.
Fix a common good $`k`$. For each candidate, at most one
of $`w+d,w+e,w+k`$ is outside $`S`$. Indeed either both of
the first two are in $`S`$, or just one is and **every**
good offset hits $`S`$. Call the symbol outside $`S`$, if
present, the exception. Take two candidates $`U_1,U_2`$
neither of which is the exception of the other. This is
possible since four candidates exclude at most four of their
six pairs.

Link each distinct exception to $`S`$, using different short
lengths off $`d,e,k`$.

- Handle exceptions at $`k`$ first. Each has both choices
  $`|k-d|,|k-e|`$, by going to one of the other two labels.
- For an exception at $`d`$ or $`e`$ use a link to any good
  offset of the same candidate. Each forbidden length excludes
  at most two offsets, and there are at least $`m-10`$ good ones.

Reserve $`d,e,k`$ and the lengths of these links. Prescribe
the links and the two formal joins $`U_1S,U_2S`$, then
complete. Delete the formal joins and cut $`S`$. This leaves
four parts at $`X,Y,U_1,U_2`$. Every exception is attached to
$`X`$ or $`Y`$. Use length $`k`$ from the candidate whose part
contains $`z`$, or from either if neither does. This fixes
the side of $`z`$. From the remaining candidate we can choose
between $`d,e`$ as required.

Restoring the cut edge and attaching $`A`$ gives the claim.

### Counting the periods

The slide in the claim would leave every tree represented
in $`J`$, since both $`X,Y`$ occur there and $`A`$ merges
with a represented tree. This contradicts minimality of $`L`$.
Thus $`h`$ must be a period of the indicator of $`A`$.

Let $`H`$ consist of the minimal subtrees spanning the labels
$`r_i`$ in each tree meeting them, including singletons.
Every edge of $`H`$ has period length. Write $`t`$ for the
number of symbols among the $`r_i`$, so $`t\le s-1`$. For each
$`r_i`$ whose symbol repeats among these labels take the first
edge toward another occurrence. This gives at least $`m-t`$
distinct lengths $`h`$. Indeed there are at most $`t-1`$
singletons and no prefix edge joins two of the labels.

Each such length has $`a+h\le N`$. Indeed an edge at $`r_i`$
has length at most $`\max(a+i,N-a-i)\le N-a`$. Hence $`a+h`$
is another occurrence of $`A`$, followed by $`L-1`$ labels
without $`A`$ or by the rest of the word without $`A`$ if
shorter. These starts together with $`a`$ are spaced by at
least $`L`$. Already $`N\ge(m-t)L`$.

### How many edges does each copy need?

Among prefixes covering this fixed interval maximize the
size of the tree $`A`$ at $`a`$, then maximize $`t`$. Let $`\mu`$
be the largest multiplicity of a symbol among the $`r_i`$
in this prefix. We will prove

```math
 N\ge (m-1-t)(m-B)L,\qquad B=\max(20,\min(\mu,m-2)).
```

This gives an extra factor of order $`m`$ if no symbol occupies
more than a fixed fraction less than one of the positions.
Even for a constant symbol we have $`m-B\ge2`$.

Use the [period count](longer-shifts.md#counting-periods-on-copies) for $`A`$
with $`l=L-1`$. A counted copy is an occurrence of $`A`$ followed
by $`L-1`$ labels outside $`A`$ with another occurrence later.
At most $`N/L`$ periods are lengths of pairs meeting counted
copies. The original interval is counted, as are its translates
by the selected $`h`$ except possibly the largest.

Root each tree meeting the $`r_i`$ at one such label. Call a
nonroot label **paid** if it is in a rooted tree and the length
of its parent edge is a period of $`A`$. All $`m-1-t`$ nonroots
among the $`r_i`$ are paid, by $`H`$. Fix a counted translate by
one of the selected $`h`$. We show that at least $`m-1-B`$ of

```math
 y_i=r_i+h,\qquad i\in D,
```

are paid as well. Since the copies are disjoint and different
children use different lengths, this gives the displayed bound.

Cut the edge of length $`h`$, giving parts $`X,Y`$ in its
tree. Fix $`r_u\in X,r_v\in Y`$. For slides of $`h`$ we
prescribe at most four short edges and use
[extension](projection.md#prescribing-many-edges).

**Different parts.** Suppose $`r_i,y_i`$ are in different
parts of the cut forest. We can slide length $`h`$ to their
join if it is not there already. We only need short edges
putting them on opposite sides of the cut.

- If both are in $`X\cup Y`$ we are done. If just $`y_i`$ is,
  join $`r_i`$ to the opposite representative $`r_u`$ or $`r_v`$.
  If just $`r_i`$ is, join $`y_i`$ via $`a+h,a`$ in $`A`$ to
  the opposite representative. The two short lengths differ.
- Suppose both are outside $`X\cup Y`$. Choose an auxiliary
  index $`j\in D`$ different from $`i,u,v`$. Normally join
  $`r_i`$ via $`r_j`$ to $`r_u`$, skipping loops on the parts,
  and join $`y_i`$ via $`A`$ to $`r_v`$. If $`r_j\in Y`$, just
  join $`r_i`$ to $`r_j`$ and $`y_i`$ via $`A`$ to $`r_u`$.
  If $`r_j`$ is in the part of $`y_i`$, use $`r_ir_u,r_jr_v`$.
  We can avoid length conflicts in all three plans at once.
  Require $`i,v,|i-j|,|j-u|`$ distinct, $`|i-j|\ne u`$ and
  $`|j-v|\ne|i-u|`$. Apart from the three forbidden indices,
  at most 13 indices are lost, counting at most two per
  comparison and one for the midpoint.

After the slide both split parts still meet $`J`$ and $`A`$
is unchanged. The part of $`y_i`$ must have contained an
$`r_j`$, since otherwise $`t`$ increases. Now $`y_i`$ lies on
the new path from $`r_i`$ to that $`r_j`$. Thus its path in
its old part to $`r_j`$ uses only periods, by applying the
attachment argument again. If $`y_i`$ is in $`H`$ its parent
edge already has period length. Otherwise this path begins
with the parent edge. This proves payment.

**Same part.** Take an unpaid $`y_i`$. It is in the same part
as $`r_i`$, so it has a parent edge, of nonperiod length $`g`$.
On cutting that edge its branch $`Z`$ misses all the $`r_j`$,
since the edge is outside $`H`$. Choose a pair of length $`g`$
joining $`A`$ to a label $`z`$ outside $`A`$.

Reserve just length $`i`$ and complete on the symbols of $`J`$.
Cut $`g`$ in this tree. Whichever side contains $`z`$, attach
$`A`$ on the other side. We have both $`ar_i`$ and the edge
from $`a+h`$ to $`y_i`$, of the same length $`i`$. Thus we
can slide $`g`$ to the chosen pair.

If $`z\in Z`$ this enlarges $`A`$ while keeping the cover,
impossible. So $`z\notin Z`$. The only tree that can now miss
$`J`$ is $`Z`$, so it does miss $`J`$. We will try to restore
it by moving length $`h`$.

Suppose $`y_j`$ is another unpaid label with $`r_j`$ in a
different part from $`r_i`$ after the original cut at $`h`$.
In particular $`y_j`$ is outside $`Z`$. With $`h`$ removed,
the parts of $`r_i,r_j`$ are still different after the slide
at $`g`$. Only $`Z`$ was detached and $`A`$ joined to the
part of $`z`$.

Join $`y_i`$ to $`y_j`$ by a short edge. Assign $`r_i,r_j`$
to opposite sides $`X,Y`$, respecting either that is already
on a side. Realize the assignment by joining them to
$`r_u,r_v`$ in the assigned order where needed. If these
short lengths are distinct we can slide $`h`$ to $`r_iy_i`$.
Indeed $`y_i`$ reaches the side of $`r_j`$. This restores
$`Z`$ to a tree meeting $`J`$ while both sides of the split
still meet $`J`$, a contradiction.

For fixed $`i`$ each order loses at most five choices of
$`j`$. In the order $`u,v`$ the possible lengths are

```math
 |i-j|,\qquad |i-u|,\qquad |j-v|.
```

The first and third agree only at the midpoint since $`i\ne v`$,
and the other comparisons lose at most two indices each.
So for each unpaid label at most ten unpaid labels are in
other parts. If two or more parts occur, each then has at
most ten and there are at most twenty in all. If only one
occurs it has at most $`\mu`$ indices, and at most $`m-2`$
since both $`X,Y`$ occur. This proves the bound with $`B`$.

Finally $`m-1-t\ge m-s`$ gives $`N\ge2(m-s)L`$. We have
$`m\le s\lceil L/m\rceil`$ and $`L>7m`$, so
$`s\ge7m^2/(8L)`$. Since $`m-s\ge7m/8`$ this gives the
second inequality of the covering bound.

The [short-edge check](../../scripts/graceful-sliding/check_covering.py)
tests the switches and the slides on the contracted parts.
With 39 short lengths the largest numbers of exclusions are
nine for the good offset, ten beyond $`i,u,v`$ for different
parts and four per order for the same part. The
[word check](../../scripts/graceful-sliding/check_copy_periods.py)
tests the period count separately.

```sh
uv run scripts/graceful-sliding/check_covering.py
uv run scripts/graceful-sliding/check_copy_periods.py --max-labels 20
```

## Concentration in the middle

Keep the notation $`C,m,F`$ of the
[sublinear bound](#a-sublinear-bound-on-the-first-obstruction).
In particular $`F`$ uses lengths $`m,\ldots,N`$ and has $`m`$
trees. The next result improves the
[covering bound](#finding-an-interval-meeting-every-tree)
when $`N=o(m^3)`$.

**Concentration theorem.** *Fix a middle interval of $`m`$
labels, with the two gaps to the ends differing by at most one.
For some prefix for $`C`$ this interval represents at least*

```math
 m-O(1+N/m^2)
```

*trees.*

In particular if $`N=o(m^3)`$ we get a star on $`(1-o(1))m`$
consecutive labels **in this interval**, using the shortest
lengths. This follows by [packing](#packing-the-symbols-into-consecutive-labels).
If $`m`$ is of order $`\sqrt N`$, the star misses only a bounded
number of these labels.

The main step concerns a window of $`m`$ labels **anywhere**.
We can usually move it one step inward, keeping the count
of symbols in the overlap. The proof counts copies as for
[longer intervals](longer-shifts.md#shifting-a-longer-interval). Here we have
to handle trees missing the window and copies that might
represent very few symbols. To count nearly all the labels
of such a copy we change the symbols on the original window.

### Dropping the first label

Write $`W=[a,a+m-1]`$, $`U=W\setminus\{a\}`$ and assume
$`a\le N-a-m+1`$. Suppose $`W`$ represents $`s\ge200`$ trees.

**One step.** *We can gain a symbol on $`W`$ or discard $`a`$
without loss, unless*

```math
 (m-s-3)(m-61)\le\lceil a/m\rceil+2 .
```

*More precisely, in the first outcome the number of symbols
on every set containing $`W`$ does not decrease. In the second,
for every such set $`J`$, its old count is at most the new
count on $`J\setminus\{a\}`$.*

We may suppose that the tree $`A`$ at $`a`$ misses $`U`$.
Call the trees meeting $`U`$ ordinary and the trees missing
$`W`$ outside trees. The union of the ordinary trees is $`V`$.
Call an edge exposed if it separates two labels of $`U`$
in its tree. Cut any exposed edge $`e_d`$ to form $`R`$.
All $`s`$ ordinary parts in $`R`$ meet $`U`$.

We use operations whose final partition is that of $`R`$
followed by just one merge. If the merge joins $`A`$ to an
ordinary part we can discard $`a`$. If it joins an outside
tree to $`A`$ or to an ordinary part, the count on $`W`$
increases. In either case the split contributes one to the
count on every $`J`$ before merging. In the discard case the
new tree containing $`a`$ meets $`U`$. This proves the
assertions about larger sets for these outcomes. We can
iterate merges of two ordinary parts, which keep $`A,V`$
and the outside trees fixed and preserve the counts on all
such sets.

### Operations with one distinguished tree

A label of $`V`$ is usable if it has neighbors at distances
$`1,\ldots,m-1`$ in at least 50 distinct ordinary parts of
$`R`$. This includes all labels of $`U`$. Start a search at
$`d`$. At every reached length use all pairs of that length
in the same ordinary part with both labels usable. Reach the
lengths on their paths in $`R`$.

We can obtain the following merges.

- At $`d`$ we may insert any pair between two ordinary parts,
  even the two that were joined before.
- At any reached length we may insert any pair between two
  ordinary parts other than the old join, or any pair from
  $`A`$ to an ordinary part. Here the old join means the
  unordered pair of parts joined by $`e_d`$.
- We may also use a pair from an outside tree to $`A`$ or
  an ordinary part if the **first slide**, at the reached
  length in the original prefix, works in some completion.

To check this, take a shortest path of discoveries
$`d=d_0,\ldots,d_l`$ and the pairs $`b_i`$ used to reach
$`d_{i+1}`$, followed by the proposed join $`b_l`$.
Use the [reverse order of changes](#lifting-the-search).
In $`R`$ any subset of the internal replacements
$`e_{d_{i+1}}\to b_i`$ preserves the forest and partition,
since each path avoids all edges removed later in the
search order. The old and new joins are independent on
this partition except for the old join at $`d`$ itself,
which is a direct slide across the cut.

Here are the short connections for the other slides. Before
adding the joins, the common part of each step is one of
these forests with at most two pairs $`b_i`$ deleted, as in
[the lift](#lifting-the-search). This includes the first
step, which for $`l>0`$ has just $`b_{l-1}`$ deleted and the
old join restored. Each piece of an ordinary part has a
label in $`U`$ or a usable endpoint of a deleted pair.

After restoring the joins common to the step, match shared
end trees of the two positions to themselves and pair the
remaining ends arbitrarily. Except for the separately required
first slide at an outside tree, each end tree has a label
in $`W`$ or a usable endpoint. In particular, after the first
slide the two positions are internal to $`V`$ or use the
original exposed edge.

For ends without labels in $`W`$, first take one short edge
each to fresh ordinary parts represented in $`U`$. Finish
each nontrivial match by two short edges via a new part in
$`U`$. Avoid the parts split or on the joins, all end parts
and previously chosen intermediates. At most 20 parts need
be avoided. Each forbidden length excludes at most two
neighbors of a given label. For a two-edge path avoid the
forbidden distances from both labels and their midpoint.
There are at most eight short edges in all, so 50 choices
for the first contacts and $`s`$ choices in $`U`$ suffice.
These paths make the positions parallel nonloops. With
the old position they form a forest, so
[extension](projection.md#prescribing-many-edges) gives each slide.
The resulting partition is as claimed.

### Translates of the window

Assume neither desired outcome is possible by the operations,
including after any number of ordinary merges. Write $`S`$
for the union of all reached lengths over the prefixes so
obtained and all searches in them.

Call any block of $`m`$ labels starting in $`A`$ with all
other labels in $`V`$ a copy. These copies are disjoint.
For $`f\in S`$, translate a copy by $`f`$ or $`-f`$. If the
portion in range includes the first position and at least
one other, it must match throughout, with the first position
in $`A`$ and the others in $`V`$.

Indeed an exchange between $`A`$ and $`V`$ gives an immediate
merge. For outside trees use the
[translate test](#testing-a-translate) with just the first
mark. At the cut of $`e_f`$ in the prefix witnessing $`f`$
we can put two labels in different local trees on opposite
sides, with one short length forbidden. Here local means
ordinary or $`A`$. The two cut parts have representatives
in $`U`$ or usable endpoints by the discovery of $`f`$.
The same short paths as above work, matching any shared
parts to themselves.

If the first image is outside, take another image in range.
If it is in $`A`$ we already have a merge. If in $`V`$,
join the images by their short edge and put the second
image opposite the first source, reserving that short length.
If both are outside, join them if necessary and put the two
sources on opposite sides. At least one pair crosses in
a completion. Finally if the first image is in $`A`$ and
another is outside, attach that image to the first and put
its source opposite $`A`$. In all cases involving an outside
tree we have justified the first slide, so the search gives
the forbidden merge.

### Counting even a sparse copy

Form $`D`$ from the **original** edges of lengths in $`S`$
by identifying $`U`$ to one vertex. Write $`D_0`$ for its
component. All later positions of lengths in $`S`$ are spanned
by $`D`$, that is, their endpoints are connected in $`D`$.
Indeed internal replacements use paths of reached lengths.
For a new join, take the paths from its ends to $`U`$ in
their separate parts. They and the join are exposed in the
resulting prefix, so their lengths belong to $`S`$. The two
paths consist of unchanged or internally replaced edges.
This proves the assertion by induction.

Put $`b=N-a-m+1`$, $`Q=S\cap[1,b]`$. For each $`f\in Q`$ we
have the copy $`W+f`$. At least $`s-52`$ labels of this copy
lie in $`D_0`$. In a search witnessing $`f`$, select one
label $`p`$ in $`U`$ per ordinary part of $`R`$ and consider
$`q=p+f`$.

- In different parts we may insert the join, giving
  $`q\in D_0`$ by the spanning assertion, except possibly for
  the two parts of the old join.
- In the same part the search gives $`q\in D_0`$ if $`q`$
  is usable. Otherwise there are at most 50 ordinary parts
  in the copy, costing at most 50 selected labels with
  matching parts.

**Improvement for an exposed length.** If $`f`$ is exposed
in the original prefix we get at least $`m-60`$ labels in
$`D_0`$. To see this let

```math
 X=\{p\in U:p+f\notin D_0\}.
```

Consider any prefix obtained by our operations in which $`f`$
is still exposed. Cut $`e_f`$ itself to begin the search.
Every $`p\in X`$ lies in the same part as $`p+f`$, since now
even the old join can be used. If $`X`$ is nonempty it meets
at most 50 parts, since otherwise the translated labels are
usable.

Suppose $`|X|\ge55`$. We can increase the count of parts on
$`X`$ while keeping $`f`$ exposed. At each repeated position
of $`X`$ take the first edge toward another in the same part.
There are at least five distinct lengths $`g`$ this way.
They are exposed and at most $`N-a`$, since the labels lie
in $`[a,N-a]`$. At most two fail to give a full translate
$`W+g`$. Apart from $`g=N-a`$, a partial translate matches
by the test above. Two such partial translates would put
the later first mark in the earlier tail of $`V`$.

Choose a $`g`$ with a full translate. Apply
[local separation](#separating-labels-in-a-short-interval)
at this edge, using $`J=I_0=W`$ and specifying 60 ordinary
trees missing $`X`$ and avoiding the tree of $`e_f`$.
There are enough since $`s\ge200`$. This is one of our
operations. Indeed the internal pairs in that search are
in named trees, with at least 59 other names in their copies,
so both ends are usable. Its final join meets a named tree,
and its first slide is justified there. A join to $`A`$
or an outside tree was ruled out, so the operation merges
two ordinary parts.

Cutting $`g`$ separates two labels of $`X`$ even with $`f`$
absent. Both sides of $`f`$ still meet $`U`$. If $`g`$ is in
the tree of $`f`$, the side containing $`g`$ keeps one of
the separated labels attached to $`f`$. The internal changes
are in the specified trees, and the new merge costs nothing
on $`X`$. Thus the count with $`f`$ removed has increased.
Iteration contradicts the bound of 50. Hence $`|X|<55`$,
proving the improvement.

### Paying for the copies

At least $`m-s-2`$ members of $`Q`$ are exposed originally.
Indeed the $`m-1`$ positions in $`U`$ have $`s-1`$ symbols.
Take first edges at repeated positions as before and exclude
at most two lengths for partial translates.

Let $`v,z`$ start the first and last copies. Omit the last
copy if among the translates counted. Charge each counted
label in a retained translate its first edge toward $`U`$
in a spanning tree of $`D_0`$. The charges are distinct, since
the translates are disjoint and miss $`U`$.

At most $`\lceil a/m\rceil+1`$ lengths of $`S`$ above $`b`$ can
receive a charge. Indeed those translating the first copy
in full to the right have at most $`a`$ possible starts,
spaced by at least $`m`$. For any larger length $`h`$, if
the charged label is a lower endpoint, $`v+h\le N-1`$ since
we used only offsets from 1 onward. At most one such partial
translate is possible. If it is an upper endpoint, $`h<z`$
since we omitted the last copy. Now $`z-h<v`$ gives a full
copy before the first.

Subtract one charge per retained translate to allow for
its own length in $`Q`$. The excess is at most
$`\lceil a/m\rceil+2`$, allowing one more for the omitted
translate. There are at least $`m-s-3`$ retained translates
from exposed lengths, each with excess at least $`m-61`$.
This proves the one-step inequality.

### Collecting the symbols

Take $`m\ge2400`$ and put

```math
 M=m-5-\left\lfloor\frac{\lceil N/(2m)\rceil+2}{m-61}\right\rfloor .
```

The step works whenever $`200\le s\le M`$. Thus if **any**
window has at least $`t`$ symbols for $`200\le t\le M`$ we
can get that many in the specified middle window. Move one
step toward it at a time, reflecting as necessary. If we
have more than $`t`$ we can simply shift. At equality apply
the step, since either outcome gives at least $`t`$ on the
overlap. The orientation condition holds even in moving
between two middle windows.

We may suppose $`M\ge200`$ and every window in every prefix
for $`C`$ has fewer than $`M`$ symbols. Otherwise the theorem
already follows since $`m-M=O(1+N/m^2)`$.

Choose a shortest covering interval $`[a,b']`$ as in the
[covering bound](#finding-an-interval-meeting-every-tree),
with $`a\le N-b'`$. Its size $`L`$ satisfies

```math
 L\le\max(7m,N/(2(m-200))).
```

Indeed for $`L>7m`$ the first $`m`$ labels have fewer than
200 symbols. Otherwise repeat the step until we can discard
$`a`$, keeping the whole interval covered at every gain.
Now use the proof of the covering bound with 200 in place
of the maximum symbol count. In
[holding lengths in reserve](#holding-two-lengths-in-reserve)
only the first $`m`$ labels are used to bound the number of
residue components. In the [attachment](#a-choice-of-attachment)
we need four choices of absent symbols besides the repeated
one, available since the last $`m`$ labels have fewer than
$`M`$ symbols. The [copy argument](#how-many-edges-does-each-copy-need)
uses only $`t\le199`$, which holds for every prefix covering
this fixed interval, and the same attachment argument. Thus
$`L\le N/(2(m-200))`$.

Shrink this interval to $`m`$ labels, always working at the
end with less space to the boundary. If its first window
has at least 200 symbols, use the step repeatedly to remove
one label without loss on the retained interval. Otherwise
discard $`m`$ labels at that end, or just enough to leave
$`m`$ if fewer are needed. This costs at most 199 symbols,
and there are at most $`\lceil L/m\rceil`$ such discards.
In the end we have $`m-O(1+N/m^2)`$ symbols on one window.
Moving to the specified middle window as above proves the
theorem, with a trivial bound if fewer than 200 remain.

### A large tree on the longest edges

Consequently there are absolute $`c,C_0>0`$ with the following
property. Suppose $C$ misses the star and its first split
satisfies $`m\ge C_0 N^{1/3}`$. In the prefix obtained by
concentration and packing, **one tree** using only lengths
above $`\lfloor N/2\rfloor+cm^2`$ has more than $`cm^2`$
labels.

Indeed take $`C_0`$ large enough that packing gives at least $`9m/10`$
consecutive labels of the middle window in distinct trees. They contain the
middle $`k+1`$ labels, where $`k=\lfloor m/2\rfloor`$. Choose a star on these
labels using lengths through $k$ and complete as in the packing theorem. We
have $`N\ge2k`$ and can arrange $`N\le\delta k^3`$ by the choice of $`C_0`$.
Apply the [middle growth
theorem](growing-intervals.md#growth-with-small-trees-on-the-longest-edges) at
$k$ with $`cm^2\le\eta k^2`$. The size bound must fail. All the long edges in
question are already in the prefix.

## Computational checks

The [translation
checker](../../scripts/graceful-sliding/check_translations.py) builds full
trees for both [translations](#making-the-labels-distinct) on 321 labels, with
the new endpoint in either part of the cut or in a third tree. It also checks
a [sweep](#bringing-small-trees-toward-the-middle) on 327,681 labels with five
prescribed short edges. The old edge goes left and the new one goes right.
Each slide uses its own completion. These examples test individual moves.

```sh
uv run scripts/graceful-sliding/check_translations.py
```

The [copy checker](../../scripts/graceful-sliding/check_copies.py)
constructs paths of discoveries for
[local separation](#separating-labels-in-a-short-interval)
of depths 0 through 7. At the last step two translated labels
reach the same unnamed tree or two different unnamed trees.
The checker builds a completion for each slide and compares
the resulting partition with the predicted split and merge.
At depth 7 the examples have 236,606 labels.

```sh
uv run scripts/graceful-sliding/check_copies.py --depth 7
```

The [packing checker](../../scripts/graceful-sliding/check_packing.py)
tests the [two-mark construction](#two-marked-trees) on search
paths through depth 18. The later copies use a single ordinary
tree in their interiors. The last slide joins one mark to the
other mark, an ordinary tree, a detached piece or a nonlocal
tree. The program checks both trees of each of 759 slides with
explicit completions, including 595 slides in which two end
trees of the positions miss the original interval after the
moving edge is deleted. The largest examples have 49,921 labels.

```sh
uv run scripts/graceful-sliding/check_packing.py --depth 18
```

The [terminal search](../../scripts/graceful-sliding/check_terminal_search.py)
checks the [two-end argument](#a-search-from-the-terminal-labels)
for every prefix and every $`2\le w\le m`$ needing a gain,
with $`N=2m`$ and $`2\le m\le7`$. In 129,166 cases the reverse
changes preserve the forest and gain one symbol. This tests
the forest argument alone, omitting the last join when local
separation is needed. In a second test a binary tree of
discoveries forces depths 0 through 10, with 75,793 labels
at depth 10. The checker tries both orders of the two positions
and builds a full tree for each slide.

```sh
uv run scripts/graceful-sliding/check_terminal_search.py --small 7 --depth 10
```
