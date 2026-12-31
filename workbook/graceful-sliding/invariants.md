# Invariants and odd counts

- [Overview](#overview)
- [A degree bound for slide invariants](#a-degree-bound-for-slide-invariants)
- [Odd counts with repeated lengths](#odd-counts-with-repeated-lengths)
- [A polynomial for each lock](#a-polynomial-for-each-lock)
  - [Using transfers before elimination](#using-transfers-before-elimination)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

Fix a component missing the star and let $`m`$ be least such that a prefix
fixing all lengths above $`m`$ has completions both inside and outside this
component. At least $`(1/6-o(1))N`$ lengths must be [common
partners](#many-common-partners) of all lengths below $`m`$. We construct a
spanning tree missing the shortest $`m-1`$ lengths and repeating $`m-1`$ other
lengths. Taking one edge of each repeated length, an **odd** number of the
$`2^{m-1}`$ resulting forests complete in the given component. If we only ask
that a forest have **some** completion there, an [odd
count](#omitting-arbitrary-lengths) holds even when we omit any
$`(1/14-o(1))N`$ lengths from the shortest two thirds and double equally many
other lengths. The proof uses a product of two Vandermonde determinants to
connect many specified labels at distinct distances.

A [degree bound](#a-degree-bound-for-slide-invariants) rules out nonconstant
slide invariants expressible as sums of functions of at most $`N/3000`$ edge
positions each, over any field. For large $`N`$ it even suffices that the
function be constant on the star component. The proof uses two successive
applications of the Boolean coefficient formula, first varying short edges and
then changing groups of long edges. For a component missing the star we can
force [odd counts](#odd-counts-with-repeated-lengths) on spanning trees with
repeated lengths. A [path identity](#transporting-the-coefficient-along-paths)
lets us restrict every repeated length to a spanning forest of its positions
after contracting the singles.

There is also a [flow test](#a-polynomial-for-each-lock) with one product of
linear forms per lock. A disconnection gives a nontrivial dependence. Adding
linear conditions for parallel positions gives an exact count of components.
After [combining locks by transfers](#using-transfers-before-elimination)
it suffices, by induction, to certify zero on the classes meeting either
singleton shape.

**Builds on** the [rank
surplus](extensions.md#connectivity-from-the-rank-surplus), [prescribed
patterns](extensions.md#keeping-the-longest-third-and-more), the [extension
theorem](projection.md#prescribing-many-edges) and
[locks](locks.md#locks-involving-the-unit-edge).

## A degree bound for slide invariants

Use one variable $`x_{i,a}`$ for each possible edge $`\{a,a+i\}`$.
On a tree its value is 1 if the edge occurs and 0 otherwise.
Work over **any field**. Degree at most $`d`$ on trees means
that we can write the function as

```math
 P(T)=\sum_{|J|\le d} P_J((p_i)_{i\in J}),
```

where the functions $`P_J`$ are arbitrary. Indeed an indicator of
one assignment on $`J`$ is a product of $`|J|`$ variables, and a
monomial of degree $`d`$ uses at most $`d`$ different lengths.
This includes ordinary polynomials of degree at most $`d`$ in
the lower endpoints.

**Degree theorem.** *If $`N\ge3000d`$, a function of degree at
most $`d`$ unchanged by every slide is constant. The same holds
on the completions of any one prefix of at most $`560d`$ longest
edges, testing only slides that keep the prefix.*

**Interpolation theorem.** *For sufficiently large $`N`$, even
the values on one slide component determine every function of
degree at most $`\lfloor N/3000\rfloor`$ on all trees. We can
use the component of the star. With a prefix of up to
$`560\lfloor N/3000\rfloor`$ longest edges fixed, one component
under slides keeping the prefix still suffices.*

In particular, if the conjecture fails, **every** polynomial
representing the indicator of a component must have degree
greater than $`N/3000`$. The theorem leaves open the existence
of invariants of higher degree.

Here is the plan. For a fixed longer prefix we will lower the
degree one step at a time by testing alternating sums on cubes.
We can do this directly if the prefix has many trees with edges.
For the other prefixes we use a second cube, this time varying
the prefix itself. The point requiring care is that the formulas
obtained after lowering the degree can depend on the prefix.
Consistent arrays of weights will let us evaluate each new test
using the **original** polynomial.

### Arrays on partial choices

Contract any fixed graph on the labels. Take $`k`$ lengths with
lists of allowed positions. A choice on a subset of the lengths
is valid if its edges form a forest after contraction. Call a
label clean for a length if it is a singleton before making the
choices and occurs in a listed edge of that length. In this
paragraph require at least $`5k`$ clean labels for each length.

An array on valid choices is extended by zero on invalid ones.
Its marginal dropping one length is obtained by summing over
the corresponding positions. A cube uses two positions of each
length. We will require the union of **all** $`2k`$ edges to
be a forest after contraction. Give the corners alternating
weights, products of the two weights $`1,-1`$ on each pair.

**Cube lemma.** *Arrays with all one-length deletions zero are
spanned by the alternating arrays of these cubes.*

Use induction, taking the empty cube to have weight 1. Fix a
clean label $`v`$ and one listed edge $`e_0`$ there, of length
$`i_0`$. Eliminate, one at a time, all other edges incident to
$`v`$ from all the lists. For an edge $`e`$ of length $`i`$
being eliminated, take the slice of the array at $`e`$.
After contraction of $`e`$ this has zero marginals on the
remaining $`k-1`$ lengths. Earlier deletions cost at most
three clean labels per length, namely $`v`$ and its two possible
neighbors. Contraction costs at most two more. Thus induction
expresses the slice in cubes.

For each such cube pair $`e`$ with an edge of length $`i`$
avoiding $`v`$ and having a clean endpoint outside the other
edges, including $`e`$. These edges use at most $`4k-2`$
labels including $`v`$, and excluding the neighbors of $`v`$
costs at most two more. This counts from the original lists.
The larger cube still has independent union. Subtract its
weighted array with the appropriate scalar to clear this part
of the slice. After clearing the slice we may delete $`e`$.

Finally clear all positions of length $`i_0`$ except $`e_0`$
in the same way, using $`e_0`$ as the other position. Its
endpoint $`v`$ is now private to it. The zero marginal at
length $`i_0`$ forces the remaining array to be zero.

**Two consequences.** A function on valid choices summing to
zero with the alternating weights on every such cube is a sum
of functions each missing a coordinate. Indeed the kernel of
the combined marginal map is spanned by the cubes, so the
function is in the row space of that map.

Also, for any collection of lengths with at least $`5d`$ clean
labels per length, we can assign weights on valid choices for
each subset of at most $`d`$ lengths, consistently under taking
marginals, with weight 1 for the empty choice. We need no
positivity. Construct the arrays in order of increasing subset
size. For a set of $`k\le d`$ lengths start with zero and
correct the $`k`$ marginals one at a time.

To correct the marginal dropping $`i`$, take its desired value
minus its current value. Summing over any previously corrected
coordinate gives zero by consistency. Fix all coordinates in
this difference except those already corrected. If the fixed
edges are valid, contract them and use the cube lemma on the
corrected coordinates. It applies since each contraction costs
at most two clean labels. For each resulting cube choose a
single position of length $`i`$ having a clean endpoint outside
the fixed edges and the entire cube. At most $`4(k-1)`$ labels
are used. Insert that position throughout the cube and add the
weighted result to the array. This corrects the required
marginal and preserves all earlier ones, proving the assertion.

### Two sizes of prefix

Assume $`d\ge1`$ and put

```math
 t=1000d,\qquad s=560d,\qquad q=N-t.
```

Use $`H`$ for a forest giving all $`t`$ longest positions.
Call lengths at most $`q`$ short. We keep any stipulated
prefix of at most $`s`$ positions within $`H`$.

A long edge of length $`N-j`$ joins labels at depths $`a,b`$
from opposite ends with $`a+b=j`$. A prefix of $`u\le t`$
edges therefore occupies $`w`$ labels with

```math
 w^2/4-w/2\le u(u-1)/2 .
```

Indeed there are only two labels at each depth and the sum
of depths with multiplicities is the right side. Thus $`H`$
uses at most $`1500d`$ labels, and its first $`s`$ edges use
at most $`800d`$. Every short length has an incident edge at
each of the first and last $`t`$ labels. We have at least
$`500d`$ clean labels per short length after contracting $`H`$.

Call $`H`$ rich if at least $`12d`$ of its trees contain edges.
For such $`H`$, any set of at most $`6d`$ of its trees contains
at most $`t`$ labels. At least $`6d`$ edges are in other trees.
Every short length has a matching of size at least $`t+1`$
on the original labels. For lengths above $`N/2`$ all its
positions already give a matching. Otherwise the positions
form paths with at least two vertices each, so we can match
at least $`(N+1)/3`$ pairs.

### Cubes over a rich prefix

For either theorem consider the following test. Prescribe two
positions at each of $`k`$ short lengths, $`1\le k\le d`$, over
$`H`$. Require their union to be a forest over $`H`$. We want
the alternating sum of a summand on these $`k`$ positions to
vanish when the representation uses at most $`k`$ short
positions per summand.

First suppose $`H`$ rich. For every tested length choose a
third edge on two new trees of $`H`$, disjoint also from
those used for earlier third edges. Indeed fewer than $`6d`$
trees have to be avoided at any step, so the matching suffices.
Split the difference of the two choices into their differences
through the third choice. On expanding the product of these
differences we need only cubes with one original edge and
one new edge in each pair.

Now identify the endpoints of each new edge with the two
corresponding endpoints of its original edge. These $`2k`$
identifications preserve independence of the original choices
since each uses a new tree. Realize each identification by a
two-edge path between the indicated labels. Choose a fresh
internal label in $`[t,q]`$, untouched by $`H`$. Both lengths
are short. Avoid all endpoints of the cube, earlier internal
labels, the midpoint and all positions giving a length already
used or tested. There are at most

```math
 4d+2d+1+4(5d)=26d+1
```

exclusions at each step and at least $`t+1`$ candidates.
With the paths and one original choice per pair, the
[extension theorem](projection.md#prescribing-many-edges) applies to at most
$`5d`$ short edges. In any completion each new edge is parallel
to its original edge after contracting the paths and $`H`$.
The same remaining positions thus complete **all** corners,
which are joined by slides keeping $`H`$.

For a slide invariant, its alternating sum on the completed
cube is zero. For interpolation, subtract two polynomials
agreeing on the component in the statement. We will show
below that we can choose one corner in this component, so
again the sum is zero. Every summand missing any one of the
tested lengths cancels, exactly as in the Boolean
[coefficient formula](#the-coefficient), now with signs.
This proves the desired test over rich prefixes.

### Varying the long edges

Suppose $`H`$ is not rich. Fix the union $`A`$ of the $`2k`$
tested edges above, still independent over $`H`$. We can find
$`d`$ disjoint groups of long lengths, each with a replacement
of its positions, with these properties.

- Each group has at most ten lengths, all outside the first
  $`s`$ positions.
- Applying the replacements in **any subset** of the groups
  still gives a forest together with $`A`$.
- Each nonempty subset strictly increases the number of
  single-edge trees of the long forest.

To see this, protect all labels on single-edge trees of $`H`$
and the labels of $`A`$, at most $`28d`$ in total. When choosing a
new isolated pair also avoid all endpoints of the old and new
edges of previous groups, at most $`40d`$ labels.

Choose an unused index $`j`$ for which the edge of length
$`N-j`$ is not a single-edge tree. Use the range

```math
 970d\le j<t .
```

Fewer than $`22d`$ indices were excluded. Of the $`j+1`$
positions at this length, at least

```math
 970d-800d-28d-40d=102d
```

avoid both the specified labels and all labels on the first
$`s`$ edges. These positions form a matching. Among their
endpoints there are at most $`2(t-s)=880d`$ incidences with
the remaining long edges of $`H`$. Choose a position with at
most eight such incidences. Group the length $`N-j`$ with
all lengths of edges of $`H`$ incident to this new pair. The
group is disjoint from the preceding ones and has size at
most nine. We will use the chosen pair as an isolated edge.

For each other grouped length $`N-b`$, $`s\le b<t`$, choose
a replacement having one endpoint outside all labels
occupied by $`H`$. Indeed $`H`$ uses fewer than $`t+12d`$
labels since it has fewer than $`12d`$ nontrivial trees.
Hence more than

```math
 2s-t-12d=108d
```

of the endpoints at index $`b`$ are available for this role.
Avoid at **both** ends the protected labels, all the new
isolated pairs and both ends of the other replacements made
so far. This forbids at most $`28d+2d+18d=48d`$ labels,
costing at most $`96d`$ candidates since the positions
are disjoint. In this step we need not avoid every old and new
endpoint of earlier groups. The extra avoidance in choosing
the isolated pair guarantees that future such pairs will miss
the replacements just made.

Indeed the new isolated pairs are disjoint, with every old
incidence removed when used. Other replacement edges have
private endpoints. This gives independence even with $`A`$.
All old single-edge trees persist, as required.

### Transferring the coefficient

For each $`H`$ regard $`P`$ as a sum of functions on valid
short choices. We start with at most $`d`$ short lengths per
summand. Suppose that for every $`H`$ we are down to at most
$`k`$, where $`k\ge1`$. Combine terms on the same set of
lengths. Our only changes of representation will be replacing
a function by a sum of functions on smaller subsets equal
to it on **all valid choices** for its set of lengths.

Fix $`k`$ short lengths $`I`$ and a test cube with union
$`A`$ over $`H`$. Denote by $`D(H)`$ the alternating sum of
the current function on $`I`$, using zero for an absent term.
We claim $`D(H)=0`$ for all these tests. For rich prefixes this
was proved above. For the others use descending induction on
the number of single-edge trees, which is below $`12d`$.

Form the $`d`$ groups just constructed and write $`H_y`$ for
the prefix obtained with the switches $`y\in\{0,1\}^d`$.
The test with union $`A`$ still applies for every $`y`$.
By induction $`D(H_y)=0`$ except possibly at $`y=0`$.
We show that these values come from a polynomial of degree
at most $`d-k`$ in the switches.

Contract $`A`$ and the union of **all** the long edges of
all $`H_y`$. Cycles in this contraction set cause no problem,
since we only use the partition into connected components.
There are at least $`500d-4d-20d`$ clean labels per remaining
short length. Use the consistent arrays proved above for the
short lengths outside $`I`$, up to size $`d-k`$. The same
arrays work for every $`y`$.

For fixed $`y`$, evaluate a summand on a set $`J`$ of at most
$`d`$ short lengths as follows.

- If $`I\not\subseteq J`$, give it value zero.
- Otherwise take its alternating sum on the cube on $`I`$
  and sum over positions on $`J\setminus I`$ with the weights
  just constructed.

Only valid choices over $`H_y`$ enter, since the weighted
edges are independent even after the larger contraction.
These evaluations respect every change of representation
made so far. Indeed a function ignoring one coordinate has
the evaluation on the smaller set, by cancellation for a
coordinate in $`I`$ and by marginal consistency otherwise.

On the current representation the result is just $`D(H_y)`$.
On the **original** representation a contributing summand
must involve every length in $`I`$. It therefore uses at most
$`d-k`$ long lengths. Each of those depends on at most one
switch. All choices and weights used in evaluating the short
positions are independent of $`y`$. This proves the degree
bound by multilinear interpolation.

Since $`d-k<d`$, the alternating sum over $`y`$ is zero, so
$`D(H)=0`$ too. This finishes the induction on prefixes.
Now the first consequence of the cube lemma replaces **each**
function on $`k`$ short lengths by functions on fewer lengths.
This is exactly the permitted change of representation. At
$`k=0`$ the function is constant on the completions of each
$`H`$ separately.

### Comparing the long forests

The forests $`H`$ are connected by single changes keeping any
stipulated prefix of at most $`s`$ edges. Include the mandatory
longest edge in this fixed prefix, of size say $`u`$. For any
nonempty list of remaining long lengths, take its largest
index $`j`$, so the list has size at most $`j-u+1`$.
The $`j+1`$ positions of length $`N-j`$ form a matching and
stay independent with the longest edge added. After contraction
of the fixed prefix their rank is at least $`j-u+2`$. Thus the
[rank surplus](extensions.md#connectivity-from-the-rank-surplus) suffices.

For adjacent $`H,H'`$ make the changed edges parallel by
identifying their endpoints over the common forest. If they
already share an endpoint tree, match those ends first.
At most two paths as above suffice and we may avoid length
1 as well. With these paths the two forests induce the same
partition, and the extension theorem supplies a common
completion in the short lengths. The slide comparing the two
trees proves the degree theorem.

### One component for interpolation

For this assertion use $`d=\lfloor N/3000\rfloor`$ throughout,
so $`q=2N/3+O(1)`$. For each $`H`$, the proof of the
[projection theorem](extensions.md#keeping-the-longest-third-and-more)
gives a component $`B_H`$ under slides keeping $`H`$, in which
we can prescribe **any** valid set of at most $`5d`$ short
edges. Indeed use cutoff $`q`$ and, for example, a budget of
$`N/12`$ short prescriptions. The estimates for the arms and
for [dropping prescriptions](extensions.md#dropping-the-prescriptions) have
linear slack at this budget, so the bounded change in cutoff
is harmless. All the comparisons up to the identification with
the star keep the long edges. In particular the arm lift
temporarily moves only short edges. We take the component
obtained there with no short prescriptions.

For adjacent $`H,H'`$ prescribe the comparison paths above.
We can use the same arms and auxiliary edges on the two sides.
Indeed the trees of the prescribed forests give identical
sets of labels, and the same short lengths are excluded.
Take a completion containing these additions. It belongs to
$`B_H`$, and changing the long edge gives a member of $`B_{H'}`$.
Thus one component under slides respecting the stipulated
prefix contains all the $`B_H`$. Each $`B_H`$ lies in
the global component of the star. Indeed complete $`H`$ with
the arms and auxiliary edges for the empty prescription. Apply
the projection theorem at its exact cutoff $`\lfloor2N/3\rfloor`$
to keep the long prefix of this completion and all those
additions. There are only $`O(N^{2/3})`$ additions. The
resulting tree is still in $`B_H`$ and reaches the star.

This supplies the promised corner for every test over a rich
prefix. After the degree reductions, a polynomial vanishing
on this component is constant over each $`H`$ and zero on
$`B_H`$, hence zero everywhere. This proves interpolation.

### Matching integer counts

Let $`d=\lfloor N/3000\rfloor`$ and use large
$`N`$. Let $`M(T)`$ record the indicators of **all** assignments
of at most $`d`$ positions in $`T`$, including the empty one.
For every tree $`T`$ there are **integers** $`a_U`$ such that

```math
 M(T)=\sum_{U\in B}a_U M(U),
```

where $`B`$ is the component of the star. With the allowed
prefix fixed use the one component in the interpolation
theorem instead. In particular the coefficients sum to 1.
This expresses equality of polynomial moments with signed
weights, as in the theory of null designs [[22]][ref].

To justify the integral assertion, the interpolation proof
works for sums of functions with values in any abelian group.
Use integer arrays throughout the cube lemma. Its elimination
uses only addition and subtraction. For the row space step,
an abelian-group-valued function extends by linearity to the
free abelian group on choices. If it kills all alternating
cubes it factors through the image of the marginal map.
This image is a direct summand of the group of marginal
arrays. Indeed it consists of **all** families of marginals
consistent on their pairwise overlaps, by the correction
argument above starting with these prescribed marginals.
Consistency is the kernel of an integer matrix, so the
quotient is free abelian. We can therefore extend the map
on the image to the entire group of marginal arrays, giving
the required sum of functions on smaller sets. The degree
argument for switches just sums functions each ignoring at
least one switch, with alternating signs.

Now take values in the free abelian group on the recorded
assignments modulo the subgroup generated by $`M(U)`$ for
$`U\in B`$. The function $`M`$ in this group has degree at
most $`d`$ and vanishes on $`B`$, proving the assertion.

If $`T\notin B`$, at least $`2^{d+1}-1`$ coefficients must
be odd. Reduce modulo 2 and include $`T`$ with the odd terms.
Every assignment on at most $`d`$ lengths occurs an even
number of times. A nonempty such family has at least
$`2^{d+1}`$ members. For $`d=0`$ use the empty assignment.
Otherwise split by any length taking more than one position.
At least two nonempty slices satisfy the condition for
$`d-1`$, proving the bound.

## Odd counts with repeated lengths

Here is a consequence for a component missing the star. It uses
the Combinatorial Nullstellensatz on a Boolean cube. The variables
choose between **two actual edges of the same length** in a
spanning tree. This time all corners give forests, and we count
the corners belonging to the component.

Fix such a component $`C`$. Let $`m`$ be least such that some
prefix of lengths above $`m`$ has completions in $`C`$ and outside
$`C`$. Put

```math
 r=m-1,\qquad q=\lfloor 2N/3\rfloor.
```

Thus $`1\le r=O(\sqrt N)`$ by the [sublinear
bound](first-obstruction.md#a-sublinear-bound-on-the-first-obstruction).
Assign mark 1 to a forest using each length above $`r`$ once and no others if
it completes in $`C`$, and mark 0 otherwise. It always completes, and the mark
is independent of the completion by minimality.

Use one position per length above $`r`$ except for $`j`$ lengths
in $`[r+1,q]`$, for which we take two positions each. Require the
**union** to be a forest. This leaves $`r+1-j`$ trees. Order the
two positions at each repeated length. Each binary vector selects
one edge of each pair and so gets a mark.

**Odd count theorem.** *Fix $`0<\epsilon<1/6`$ and take $`N`$
sufficiently large. Suppose an odd number of the $`2^j`$ marks
are 1. If $`j<r`$, we can reach an odd count with one more repeated
length. We keep*

- *all positions above $`q`$,*
- *both positions of every repeated length, and*
- *the positions of any $`f\le (1/6-\epsilon)N`$ other lengths.*

*Other single positions may change. In particular we can start
with any tree of $`C`$ by forgetting lengths $`1,\ldots,r`$.
At $`j=r`$ the union is a spanning tree. We can also start at
$`j=1`$ with the two positions of length $`m`$ in a witnessing
prefix and keep them to the end.*

Indeed, positions giving different marks on that prefix cannot
give parallel joins, since then a slide would equate the marks.
Hence we can take both. For either start we can carry the same
list of protected single positions throughout.

### The coefficient

Use the unique multilinear interpolation $`B(X)`$ of the marks
on $`\{0,1\}^j`$ over $`\mathbb F_2`$. The coefficient formula
[[17, Theorem 3.3]][ref] gives

```math
 [X_1\cdots X_j]B(X)=\sum_{v\in\{0,1\}^j} B(v).
```

This also follows by summing each monomial. Every proper
subproduct occurs an even number of times. Thus the test is for
full degree. At $`j=0`$ we use the mark itself. When the coefficient
is 1, **each** variable changes the mark on an odd number of
parallel edges of the cube.

Suppose two such arrays agree on all positions except one
single length. If their union is a forest, taking both positions
at that length realizes a new cube. The coefficient in one more
variable is the difference of the old coefficients. We will find
an exchange with such a union and different coefficients.

### A path to the zero coefficient

Keep the indicated positions. Count in $`f`$ only the protected
single lengths at most $`q`$. Contract the fixed forest. We need
one position of each of $`q-r-f-j`$ remaining lengths in
$`[r+1,q]`$. The available rank is

```math
 q-f-2j=(q-r-f-j)+(r-j).
```

Every nonempty list of remaining lengths has rank strictly
greater than its size. To see this, first contract the lengths
above $`q`$, the $`f`$ protected edges and one edge per pair.
The [one-length estimate](projection.md#prescribing-many-edges) gives
rank at least $`(N+3-q-2(f+j))/3`$ for a single remaining
length. Even subtracting $`j`$ more leaves at least two.
For a set $`I`$ of two or more lengths, the estimate there
gives final rank at least

```math
 \min(q,\, |I|+N+1-q,\, |I|+\lceil q/2\rceil)-f-2j,
```

which suffices since $`j<r`$. The same bounds work with
$`O_\epsilon(N^{2/3})`$ more single lengths fixed in the
independent union, counting them in $`f`$.

The [rank surplus](extensions.md#connectivity-from-the-rank-surplus)
therefore connects all choices keeping the union a forest,
even requiring independence of the union **across each
exchange**. We need a destination of coefficient zero.

Use the [arm construction](extensions.md#serving-the-trees) with cutoff
$`q`$ on the fixed forest **without** the pairs. Avoid the
first $`r`$ lengths. Take the $`2j`$ paired edges together as
a previous set. This is independent over the fixed singles
and its size is $`O(\sqrt N)`$. Hence we can add the arms
and auxiliary edges even over all the pairs together. Fill
out the remaining single lengths by the rank bounds just
proved and Rado's theorem.

Now every corner has mark 0. Indeed, dropping one edge per
pair gives an ordinary prefix through length $`r+1`$.
Each completion contains the fixed singles and the added
arms and auxiliary edges. These alone give the component
of the star by the [comparison](extensions.md#dropping-the-prescriptions).
Thus the new coefficient vanishes. On the path to these
choices the first change in coefficient supplies the extra
pair. This proves the theorem.

### Counting the choices of lengths

At **every** stage before the spanning tree we have at least
$`L=\lfloor (1/6-\epsilon)N\rfloor+1`$ different choices of
the next repeated length if we have not reserved any single
positions. Otherwise protect every possible next length in
the theorem. Consequently starting at $`j=0`$ with the longest
third fixed we obtain at least

```math
 L^r/r!
```

different sets of $`r`$ repeated lengths. The denominator allows
all orders of making the choices. For each set, on a single
spanning tree, the indicator of membership in $`C`$ has full
degree in these $`r`$ binary choices.

In particular the lengths whose position can change a mark
with all other single positions fixed include at least $`L`$
members of $`[r+1,q]`$. We next relate these changes to locks.

### Transporting the coefficient along paths

At the final stage $`j=r`$ the union has no rank to spare.
Nevertheless we can change **all** the lists of positions
at once, including those of the repeated lengths.

**Path theorem.** *Start with an odd cube on a spanning tree.
Fix any subset $H$ of its single positions. For each other
length above $r$, list enough of its positions to connect,
after contracting $H$, the ends of every original edge of
that length. Use just the list for that length in making each
connection. There is still an odd cube on a spanning tree,
using these lists, keeping $H$ and repeating the same lengths.*

In particular, when we keep all singles, the graph after
contraction has $`2r+1`$ vertices. For each repeated length
we may choose **any** spanning forest of the graph of its
positions on these vertices, with at most $`2r`$ positions.
The choices for different lengths are independent. They need
not use any of the original paired positions.

The conclusion is about a coefficient. Individual marks may
change. Here is a stronger identity giving the number of ways
modulo two and also working with signs.

#### A signed sum

Orient the edges. Use incidence columns $`v(e)`$ with coordinate
0 deleted, and with $-1$ at the tail and 1 at the head before
deletion. Order the $N$ slots with one of each long length
first, followed by the second positions in order of the pairs.
Let $D$ be their determinant. For the marks $`c_\epsilon`$ of
the corners put

```math
 A=D\sum_{\epsilon\in\{0,1\}^r}(-1)^{|\epsilon|}c_\epsilon .
```

Use zero for $A$ whenever the union is not a tree, including
when two slots coincide. Otherwise $`D=\pm1`$ by leaf removal.
Thus modulo two $A$ is the Boolean top coefficient on trees,
extended by zero. Interchanging two positions of one pair
preserves $A$, since both factors change sign.

**Identity.** *Replace each slot outside $H$ by a path between
its ends in the prescribed list after contracting $H$. Orient
the path from the old tail to the old head. Then $A$ is the
sum of $A$ over all arrays made by taking one step per path,
oriented along the path.* The identity includes starting
arrays with cycles. It immediately gives the path theorem.

#### Replacing the short columns

First take an ordinary choice $P$ with one edge per length
above $r$, including $H$. Write $c(P)$ for its mark, using
zero for cyclic $P$. For arbitrary vectors $`z_1,\ldots,z_r`$
of dimension $N$ consider

```math
 c(P)\det(P,z_1,\ldots,z_r)
```

with the edges of $P$ in length order. We claim the path
identity for any one position of $P$ outside $H$ in this
expression, keeping all the $z$ fixed.

First let each $`z_i`$ be the column of an actual length-$i$
edge. If no choice at the changing length gives a tree, all
terms are zero. Otherwise every choice giving a tree has the
same mark, by a single slide with all the short edges fixed.
Indeed the mark of each long forest agrees with the value on
**every** one of its completions. Factor out this common mark.
The path columns sum to the original column modulo the span
of $H$, so the identity follows from determinant linearity.

Let $`V_i`$ be the span of all length-$i$ columns. We may now
take any $`z_i\in V_i`$ by multilinearity in the short slots.
Here is why this suffices even for arbitrary $z$. Work over
the rationals. If the $z$ are dependent both sides vanish.
Otherwise let $Z$ be their $r$-dimensional span. The graph
of length $i$ has $i$ residue paths, so $`V_i`$ has codimension
$`i-1`$. In particular

```math
 \dim(Z\cap V_i)\ge r-i+1.
```

In decreasing order of $i$ we can choose an independent
vector from each intersection. Changing this basis of $Z$
back to the original $z$ multiplies both sides by the same
factor. This proves the claim. It gives an integer identity
for integer columns and marks.

In each summand of $A$, swap the columns of the selected
pairs so the chosen corner appears first, in the long slots.
This absorbs the sign $`(-1)^{|\epsilon|}`$. The summand now
has the displayed form with the **unchosen** edges playing
the role of the short columns. If the changing position is
chosen, apply the claim. If unchosen, the mark is unchanged
and determinant linearity alone suffices. Summing gives the
identity in one slot. Iterating proves it in all slots since
the fixed columns of $H$ remain throughout.

#### Odd positions form a cut

Hold all but one slot fixed, even the other occurrence of
its length if present. The positions giving odd $A$ are
exactly the edges of a cut in the graph of that length after
contracting $H$. Indeed the sum around every cycle is zero
modulo two by the identity in one slot. Label the vertices
in each component by path sums from one vertex. The odd
positions are exactly those with different labels at the ends.

For another consequence, at each long length $i$ outside $H$
take $`k_i\ge1`$ edge-disjoint spanning forests of its position
graph. Each forest must span every component. Writing $`t_i`$
for the multiplicity, there are at least

```math
 \prod_i\binom{k_i+t_i-1}{t_i}
```

different odd trees with these repeated lengths and fixed $H$.
Indeed choose an unordered list of $`t_i`$ forests with
repetition, and use one per slot in the identity. No two
choices of the lists can give the same tree.

The [path checker](../../scripts/graceful-sliding/check_cube_paths.py)
tests the signed identity with some positions held fixed in
the slide graph itself. For these tests we identify all short
completions of a long choice and give each resulting slide
component a different basis vector. This ensures the hypothesis
on the marks even in a disconnected fibre. At $`N=70`$ take
$`r=3`$ and leave lengths $`5,8,10`$ free above $r$. Fix all
other long positions to spokes at 0 except

```math
 p_{15}=1,\qquad p_{36}=2,\qquad p_{44}=3,\qquad p_{52}=8 .
```

There are 46 classes after the identifications. Of 6,615
arrays on the contracted vertices, 288 give an odd count for
at least one class, and 142 still do so using only the chosen
spanning forests. In 88 path expansions nonzero terms cancel
to zero. These are local marks under the fixed positions.

```sh
uv run scripts/graceful-sliding/check_cube_paths.py
```

### Many common partners

**Common partners theorem.** *At least $`(1/6-o(1))N`$ lengths
are partners of **every** length below $`m`$, with a completion
in $`C`$ and one outside in each case. For $`m\ge3`$ these
partners can all be taken in $`[m,q]`$, keeping the entire prefix
above $`q`$ from any one witness to the split at $`m`$.*

For $`m=2`$ use the [density proof](locks.md#how-many-lengths-must-be-active)
for length 1, distinguishing $`C`$ from its complement. This even
gives $`N/4-O(N^{2/3})`$. For $`m\ge3`$ start with the two
positions of length $`m`$ giving different marks. We have at
least $`L`$ choices of the next repeated length $`k`$. The
resulting square has an odd number of 1s. One row has different
marks at the two positions of length $`m`$. The other row has
equal marks. Hence a column has different marks at the two
positions of length $`k`$.

The same is true for **each** further repeated length in any
larger odd cube retaining this pair of length $`m`$. Indeed
partition the cube into squares in the variables $`m,k`$ and
take one with odd count.

In the split row let $`P`$ be the prefix above $`m`$. In the
split column the two forests differ in just the length-$`k`$
position. Write them as $`F+p,F+q'`$, so $`F`$ contains all
edges of $`P`$ except the one of length $`k`$, and
$`F+p+q'`$ is a forest. For any $`h<m`$ the union of $`P`$
and all length-$`h`$ pairs is connected. Indeed the split row
gives a [separating run](lock-ends.md#moving-a-longer-edge) of at least
$`m`$ labels in a single tree of $`P`$, meeting every residue
modulo $`h`$.

These are exactly the hypotheses used in the last step of the
[distance theorem](lock-ends.md#every-distance-across-a-separation).
Choose the positions below $`m`$ other than $`h`$ in common,
maintaining a forest with both length-$`k`$ positions and
usability on deleting either one. This gives a bad lock for
$`h,k`$ with the required marks. Nothing above $`q`$ has
changed. If we protect $`f`$ further positions from the starting
witness, we still get at least $`L-f`$ choices of $`k`$ and
all these positions stay fixed in the locks.

### Omitting arbitrary lengths

We can make the number of variables **linear**, even when the
first split is very early. We must change the interpretation
of a mark, since different completions need not agree.

**Projection degree theorem.** *Fix $`\epsilon>0`$. For all
sufficiently large $`N`$ take integers $`r\ge1,f\ge0`$ with*

```math
 6f+14r\le (1-\epsilon)N,\qquad
 q=\lfloor 2(N+r)/3\rfloor.
```

*Omit any $`r`$ lengths in $`[1,q]`$. Mark a forest using each
remaining length once if it has **some** completion in $`C`$.
Starting at any marked forest, we can keep every position above
$`q`$ and any $`f`$ further positions, and find a spanning tree
repeating $`r`$ of the other lengths once each, still omitting
the specified lengths. An odd number of its $`2^r`$ corners
are marked.*

In particular the indicator on forests requires degree at least
$`r`$ over **any** field, even with these positions fixed. Indeed
the alternating sum is an odd integer. For a field of odd
characteristic, run the argument below with its own coefficients
to obtain a nonzero sum in that field. More generally the degree
bound holds for **any** function on these forests nonzero at the
start and zero wherever there is no completion outside the star
component. A forest without a completion also gets zero here.

The proof will preserve each pair already made and increase
the number of pairs one at a time. We need a destination where
**every** completion of **every** corner lies in the star
component. A second use of the Combinatorial Nullstellensatz
supplies the edges to handle the parts that might separate when
we drop one edge of each pair.

### Choosing distinct endpoints and lengths

Suppose each of $`t`$ requests gives a label $`z_i`$ and a list
of at least $`t+1`$ possible other ends, all on one side of
$`z_i`$. Different requests can use different sides. We can
choose distinct other ends $`x_i`$ giving distinct lengths.

This is the linear case of the permanent test in
[[23, Theorem 1.2(ii)]][ref], with a parity adjustment.
If $`t`$ is even, add a dummy request with its own list of
$`t+1`$ choices. Thus we have an odd number $`n=2a+1`$ of requests
with at least $`n`$ choices each. Write
$`L_i=\sigma_i(X_i-z_i)`$ with $`\sigma_i=\pm1`$ giving the
positive length on the list. Over the rationals use

```math
 \prod_{i<j}(X_j-X_i)(L_j-L_i).
```

In the coefficient of $`\prod_i X_i^{n-1}`$ the two Vandermonde
determinants must use complementary permutations of the
exponents $`0,\ldots,2a`$. Their permutation signs therefore have
constant product. If $`b`$ slopes are negative the coefficient,
up to sign, is

```math
 b!(n-b)!\,[u^b](1+u)^{a+1}(1-u)^a
 =b!(n-b)!\,[u^b](1+u)(1-u^2)^a\ne0 .
```

Indeed the negative slopes contribute a minus sign for each odd
exponent assigned to them. The total degree is $`n(n-1)`$.
The coefficient formula gives a nonzero evaluation on the
lists. Ignore the dummy request if present. For even $`t`$
the extra choice can be necessary. With requests at 0 and 3
and the common list $`1,2`$, both bijections repeat a length.

### Rank with a linear number of pairs

Suppose we have a nonzero alternating sum with $`j<r`$
repetitions and with independent union. Keep the lengths above
$`q`$, the $`f`$ protected singles and the $`2j`$ edges of the
pairs. Write $`F`$ for this fixed forest and put

```math
 c=f+2j,\qquad b=f+j+r.
```

Thus $`c`$ counts edges of $`F`$ of length at most $`q`$,
and $`b`$ counts lengths unavailable for new single positions
in $`[1,q]`$. The inequalities we need are

```math
 N-q-2c,\quad 2q-N-c-b-2j,\quad (q-c)/2-b-2j
 \ \ge\ \epsilon N/3-O(1).
```

They follow by substituting $`j\le r`$.

After contracting $`F`$, each available length $`h`$ has rank
$`w=\Omega_\epsilon(N)`$. Indeed add $`w`$ edges of length $`h`$
to get $`q+1-c-w`$ groups of whole residues modulo $`h`$.
As in the [one-length estimate](projection.md#prescribing-many-edges),
at most $`2(h-q-1+c+w)`$ residues are in nonsingleton groups.
A residue with more than one label forming its own group needs
an added edge or a repeated length within it. For $`h>N/2`$
only an added edge works, since there are just two labels.
Therefore

```math
 3w\ge \min(h,N+1-h)+2(q-h)+2-2c-j\,{\bf1}_{h\le N/2}.
```

For $`h>N/2`$ this is at least $`N-q-2c`$. For $`h\le N/2`$
use $`3q-3N/2\ge j`$ to get the same bound.

For $`|I|\ge2`$ available lengths the rank bound is

```math
 \min(q,\,|I|+N+1-q,\,|I|+\lceil q/2\rceil)-c .
```

Since $`q-c=(q-b)+(r-j)`$, these estimates give the strict
surplus needed for exchanges with independent union. We will
also need to **complete** some additional prescriptions,
up to $`2j+o(N)`$ edges of available lengths over $`F`$. For
sets of at least two remaining lengths the same bound still
works, subtracting the number of additional edges. Indeed
$`c+2j\le2c`$ and $`q/2\ge N-q-O(1)`$. For one length we
will preserve a crossing edge explicitly.

### Serving all corners at once

Remove the $`2j`$ edges of the pairs from $`F`$ and also
the protected unit edge if present. Call the resulting
forest $`F_0`$. We will give **every** tree of $`F_0`$ a
served target or a direct edge to one. These additions
must stay independent even over $`F`$.

Choose one representative per tree of $`F`$, giving
a set $`A`$ of size $`q+1-c`$. Let $`\ell`$ trees of
$`F`$ split in passing to $`F_0`$. In each, choose a second
representative in a different part. This gives another set
$`A'`$, keeping the original choices in all other trees.

For **either** set, every label has at least
$`b+2j+\Omega_\epsilon(N)`$ representatives **on one side**
at distances in $`[1,q]`$. Inside $`[N-q,q]`$ use the larger
side. Outside, take the $`q`$ labels immediately toward the
middle. At most $`c+N-q`$ of these are missing.

Build the [arms](extensions.md#serving-the-trees) serving all but $`o(N)`$
representatives of **both** sets. Here are details of the
simultaneous choice.

- Reserve the center and consecutive tips in $`A`$.
  We have $`|A|-N/2=\Omega_\epsilon(N)`$. For internal paths
  take $`W`$ to be the larger of the parts of $`A`$ in
  $`[0,q]`$ and $`[N-q,N]`$. Then
  $`|W|\ge(3q-N-2c)/2\ge2b+\Omega_\epsilon(N)`$. Every label
  has linearly many allowed neighbors in $`W`$, using the
  central representatives outside the central interval and
  all of $`W`$ inside. Exclude $`1,q`$ in addition to the
  $`b`$ unavailable lengths.
- In each set separately call an allowed length plentiful
  when it has at least $`N^{2/3}`$ pairs in that set. By
  counting the other pairs as in the arm construction, all
  but $`O_\epsilon(N^{2/3})`$ of its representatives have
  linearly many partners at plentiful lengths in the set.
  For each arm, sample labels and plentiful lengths first
  for $`A`$, then for $`A'`$, choosing the matching of edges
  at the sampled lengths after each sample. Avoid every tree
  of $`F`$ already used or reserved in earlier choices, losing
  at most one label per tree in either set. As before, the
  total cost in labels and lengths is
  $`O_\epsilon(\sqrt{N\log N})=o(N^{2/3})`$.
- Connect the pieces by [paths](extensions.md#a-path-with-prescribed-ends)
  through $`W`$ with the same exclusions. Put the sampled
  edges from both sets before the sampled labels on each arm.
  Thus all arm vertices are in different trees of $`F`$, and
  the arms furnish the promised service.

For each tree of $`F_0`$ without a served representative, take
one of its labels as a request. We have

```math
 t\le 2j-\ell+o(N)
```

requests, since all but $`o(N)`$ of the original trees have a
served representative and each split supplies a second one
apart from $`o(N)`$ exceptions. After contracting $`F`$ and the
arms, call vertices containing requests sources. As possible
receivers take the served representatives in $`A`$ of trees
untouched by the arms and containing no request. We lose at
most $`\ell+o(N)`$ representatives, since only split trees
and $`o(N)`$ others can contain requests.

We can reserve a further $`o(N)`$ receivers so that **any**
assignment to distinct unreserved receivers leaves at least
one crossing pair of each remaining length. Indeed after
contracting the arms each available length still has linear
rank. Consider its graph on these vertices. If two sources
lie in the same graph component, there will still be a
crossing edge, since no two sources are identified. Otherwise
the number of nonsource vertices of positive degree is at
least the rank, by summing component sizes minus one. Reserve one such vertex
for each length, using a common set of $`O_\epsilon(\log N)`$
vertices. This is possible by independent uniform draws and
the union bound. A vertex already ineligible to receive needs
no reservation. The chosen vertex stays separate and an edge
there still crosses.

After also excluding the $`b`$ forbidden lengths, $`1,q`$
and the arm lengths, each request has at least
$`2j-\ell+\Omega_\epsilon(N)>t`$ choices on one side.
The distinct endpoint and length lemma gives the assignment.
The new edges form disjoint stars on the contracted vertices,
so independence holds over $`F`$ with the arms. Now the rank
bounds and Rado's theorem give all remaining single positions,
keeping the entire union a forest.

### Returning to the coefficient

Keep just $`F_0`$, the arms and the new edges to receivers.
These use at most $`p=f+2j+o(N)`$ lengths at most $`q`$,
and leave the unit length free. There is a served target in
every tree and $`N-q-2p=\Omega_\epsilon(N)`$. Thus all
completions lie in a single component by the
[arm lift and rank bounds](extensions.md#dropping-the-prescriptions).
To identify it, take any completion and prescribe all its
positions above $`\lfloor2N/3\rfloor`$, along with all these
kept edges. Since $`p\le N/6-\Omega_\epsilon(N)`$, the
[projection theorem](extensions.md#keeping-the-longest-third-and-more)
gives a completion in the star component.

Consequently all corners at the destination have value zero.
The path of exchanges with independent union from our starting
array to this one has a first change of the alternating sum.
As in the [Boolean calculation](#the-coefficient), keeping
both positions there adds a pair with nonzero alternating sum.
Iteration ends at $`j=r`$. This proves the projection degree
theorem.

For example we may omit $`r=\lfloor(1-\epsilon)N/14\rfloor`$
arbitrary lengths up to $`\lfloor2N/3\rfloor`$ and keep all
positions above $`q`$. This forces high degree for the mark
on forests. The result by itself does not compare different
completions of one marked forest.

## A polynomial for each lock

We can put a necessary condition for disconnection entirely
on the [locks](locks.md#locks-involving-the-unit-edge). It is one
linear dependence of explicit products of linear forms over
$`\mathbb F_2`$. Each variable has degree at most two. We also
give a converse with extra linear tests for parallel choices.
These tests can matter even for five labels.

Take $`N\ge3`$. Identify 0 and $`N`$ and omit lengths 1 and $`N`$.
Let $G$ be the resulting multigraph on $N$ vertices. Keep
parallel edges distinct, with their original lengths. Put
$`r=N-1`$. The rank is $r$ and the number of colors is $`r-1`$.

Give the edges variables $`X_e`$ subject to the flow equations

```math
 \sum_{e\ni v} X_e=0\qquad(v\in V(G)).
```

These are **formal** polynomials. Use any spanning tree to
solve for its variables in terms of all other variables.
For the interval take a star at the identified vertex, which
sees every other vertex in $G$. The variable of each chord
occurs precisely on the two or three edges of its fundamental
cycle.

For a lock $`\Phi`$ missing $`1,d`$ let $`U,V`$ be the two
classes of length-$d$ positions giving the two joins. Remove
the longest edge from $`\Phi`$ on identification. Use the product

```math
 P_\Phi=\left(\prod_{e\in\Phi}X_e\right)
         \left(\sum_{u\in U}X_u\right)
         \left(\sum_{v\in V}X_v\right).
```

**Flow test.** *For any binary marking of slide components,
take $`b_\Phi=1`$ if the two assignments in the lock have
different marks, 0 otherwise. Then*

```math
 \sum_\Phi b_\Phi P_\Phi=0 .
```

*The span of the resulting vectors $b$ has dimension the number
of slide components minus one. In particular, independence of
the products suffices for connectivity.*

To prove the identity, assign to each rainbow forest $F$ with
one edge per color the mark $`c(F)`$ of any completion by a
unit edge. In the forest before identification this includes
the longest edge. Write $`X_F=\prod_{e\in F}X_e`$ and sum

```math
 c(F)X_F \sum_{e\text{ crossing the cut of } F} X_e .
```

Each summand vanishes by adding the flow equations on one
side. Each tree $T$ occurring in the expansion has a single
color repeated, at edges $`p,q`$. Its coefficient before imposing
the flow equations is $`c(T-p)+c(T-q)`$. By the two-length test
this is zero unless $`T-p-q`$ is locked. In that case it is
$`b_{T-p-q}`$. Collecting the terms gives the identity.

The graph on the rainbow forests with single exchanges whose
**union is a tree** is connected by the
[rank surplus](extensions.md#connectivity-from-the-rank-surplus). Thus if
all $`b_\Phi`$ vanish, the marking is constant. This proves
the dimension assertion.

### Three values per variable

Each product in the expansion is on a tree. This tree omits
at least one edge of every fundamental cycle, so the exponent
of each chord variable is at most two. To test an identity it
suffices to substitute independently $`0,1,\omega`$, with
$`\omega^2+\omega+1=0`$. In fact for a monomial of degree $r$
use the coefficient formula [[17, Theorem 3.3]][ref] with one
more value per variable than its exponent. At most $`2^r`$
evaluations suffice, since $`j+1\le2^j`$ for every exponent.
Taking the singleton grid to be $`\{0\}`$, only variables of the
monomial need be nonzero somewhere on the grid.

For every **odd** $`N\ge5`$ just the values 0 and 1 can lose a
whole column. Use $`d=N-2`$. In the lock take the star from
$`N-1`$ to 0 and to $`2,\ldots,N-3`$, besides the longest edge.
Its two isolated labels are 1 and $`N-2`$. Their joins of
length $d$ are unique. The product contains every edge at
$`N-1`$ in $G$, an odd number $`N-2`$. A binary flow cannot use
all of them. The formal product is nonzero since every factor
is an edge variable on a cycle. Indeed every interior edge
closes a cycle via the root, and every spoke has an alternative
route via an interior edge or a parallel spoke.

### Recovering the marks

Here is an exact statement of what the polynomial alone tests.
In the connected graph of rainbow forests above, put weight 0
on an exchange unless it goes between the two assignments of
a lock $`\Phi`$, in which case put weight $`b_\Phi`$. The
exchanged positions necessarily give different joins before
either one is used, by the union condition.

**Integration lemma.** *The flow identity is equivalent to
existence of a binary function $c$ on the rainbow forests
whose changes on these exchanges are exactly the weights.*

The forward construction of the identity from such a function
is the cut sum above. We give the converse. Two observations
explain why the cut sum accounts for **all** relations.

**Relations on tree products.** For a connected graph, every
relation on the $`X_T`$ for spanning trees is a sum of the cut
sums for spanning forests with two trees, now allowing arbitrary
colors. These products are the version over $`\mathbb F_2`$ of
the top degree construction for the central polynomial space
of the dual matroid [[26, Definition 1.8]][ref]. Here is a
direct proof.

Ignore loops. For a bridge every tree product is itself a cut
sum, by removing the bridge. Otherwise take an edge $e$ and set
$`X_e=0`$. This gives a relation on the deletion. Subtract the
cut sums given there by induction, lifting each to the same
forest in the original graph. The remaining terms all contain
$e$. Its variable is a nonzero linear form since it is on a
cycle. Divide by it. Flows on the contraction lift uniquely
by solving for $`X_e`$, so we have a relation on the contraction.
Its cut sums lift by adjoining $e$ to the forests. At one
vertex the only tree product is 1. This proves the observation.

**Removing the incomplete forests.** Call a set incomplete if
it misses a color. The complex $K$ of incomplete forests has

```math
 \widetilde H^{r-2}(K;\mathbb F_2)=0.
```

Cover $K$ by the forest complexes omitting one specified
color. For an intersection omitting $t$ colors put $`k=r-1-t`$.
It suffices that its reduced cohomology vanish in degree $k$,
by repeated Mayer–Vietoris. Indeed on adjoining the last set
of a cover the intersection with the earlier union has the
same test one degree lower.

For $`k=0`$ this is immediate. For $`k=1`$ the one-color graph
has a bridge. Before identification its edges form paths,
and at most one of the paths joins the extremes. Since the
length is at least two, even in that case there is an edge
outside that path. For $`k\ge2`$ the rank is at least
$`\min(2k,r)\ge k+2`$ by [[10, Corollary 5.4]][ref], so the
vanishing follows from matroid shellability.

Now regard the coefficient of each $`X_T`$ before imposing the
flow equations as a cochain on the forest complex. By the first
observation it is the coboundary of some cochain $a$ on forests
of size $`r-1`$. It vanishes on incomplete trees. Thus $a$ is a
cocycle on $K$, so there it is a coboundary by the second
observation. Extend a primitive by zero to the whole forest
complex and subtract its coboundary from $a$. Now $a$ vanishes
on incomplete forests. On a tree with repeated positions $`p,q`$
the coefficient is therefore $`a(T-p)+a(T-q)`$. Taking $c$ to
be the restriction of $a$ to rainbow forests proves the lemma.

### The extra tests for parallel positions

For a rainbow forest missing one more color $d$, inspect all
positions of $d$ on its three parts. If there is **only one**
nonloop join and several positions realizing it, we need one
further test per position after the first. Compare each to
the first by a path of exchanges with union a tree. Require
that the sum of the weights on the path be 0.

**Exact test.** *The dimension of the solutions to the flow
identity and these extra tests equals the number of slide
components minus one.*

Indeed take the function $c$ of the integration lemma.
Changing a position to a parallel one should preserve $c$,
since we can keep the unit completion. If there is any
different join, reach the parallel position in two exchanges
via this join. Both weights are zero or both are the same
$`b_\Phi`$. Otherwise we have imposed just the required test.
A change to a nonparallel position with a common unit completion
already has weight zero. Thus $c$ defines a slide invariant.
The converse and the dimension now follow from the flow test.

Here is a bound on the paths, independent of the choice of
any marks. Take the union $T$ of the two forests to be compared,
with parallel choices $`p,q`$ of color $d$. It has rank $`r-1`$ and a
single cycle containing $`p,q`$.
Start a search from all colors on that cycle. Use $`T-q`$ to
read paths. At a reached color take every pair of that color.
If it joins the two components, stop. Otherwise reach the
colors on its path. For the colors $`I`$ reached through
any round before stopping, the edges of the next cumulative
set span all positions of $I$. By [[10, Corollary 5.4]][ref]
each such round at least doubles the count, since even the
whole forest has rank only $`r-1`$. Thus we find an exit.

Use a shortest discovery path $`d_0,\ldots,d_l`$ to an exit.
For each step take the pair of color $`d_i`$ witnessing it,
using the exit for $`d_l`$. In reverse order change positions
$`d_l,\ldots,d_1`$ in both forests. Each new pair joins the
two current components. Indeed before changing $`d_{i+1}`$ the
path for the pair of color $`d_i`$ is still present since it
uses no later color by shortestness. Its ends separate on
changing $`d_{i+1}`$. The changes avoid the cycle, so the two
forests still have the same partition. Their union still
has just the original cycle.

If $`d_0=d`$, use its pair as an intermediate between $`p,q`$.
Otherwise change $`d_0`$ on both sides by the same rule. Now
$`p,q`$ can be exchanged directly since the added pair joins
the components and the removed edge breaks the cycle. Undo
the preliminary changes on the second side. This uses at most
$`2l+3\le2\lfloor\log_2(N-2)\rfloor+3`$ exchanges.

**Why the extra tests matter.** For $`N=4`$ the two locks miss
$`1,3`$. They use $`02`$ and $`24`$ respectively at length 2.
The common factors in their products are $`X_{03},X_{14}`$.
At vertex 2 the flow equations give $`X_{02}=X_{24}`$.
Thus there is one relation. With length 2 at $`13`$ the
length-three positions are parallel, with no third choice.
The test between them kills this relation. For example, the
path of positions in lengths $`2,3`$ can be taken as

```math
 (1,0),\quad (0,0),\quad (0,1),\quad (1,1).
```

Only the middle step has a lock weight.

### Using transfers before elimination

First use [transfers](locks.md#transferring-a-lock) to group locks into
classes $`A`$. A direct opening forces $`b_\Phi=0`$. A transfer identifies
the two pairs of component marks, possibly in opposite orders, so it gives
$`b_\Phi=b_{\Phi'}`$. Delete each class with a direct opening. Give each
remaining class one variable $`t_A`$ and replace its products by the
single column

```math
 Q_A=\sum_{\Phi\in A}P_\Phi .
```

Make the same substitutions in **every** parallel-position test.
This preserves the exact solution space. Indeed the
[integration lemma](#recovering-the-marks) and the
[extra tests](#the-extra-tests-for-parallel-positions) turn every solution
into a marking, so all the imposed equalities already hold. Conversely
each reduced solution expands by copying the class values.

Now suppose sliding holds at all smaller orders. Form a binary matrix $`M`$
with the monomial coefficients of the $`Q_A`$ as rows, followed by the
parallel-position tests. Call a class a target if it contains a lock of
either [singleton shape](unit-edge.md#reduction-to-a-single-leaf).

**Row test.** *Connectivity is equivalent to the row span of $`M`$
containing the coordinate vector of each target.*

If connected, the kernel is zero. Otherwise the singleton reduction
gives a bad lock in a target. Mark just the component containing one of
its assignments. This gives a kernel vector with a 1 in that coordinate,
so the coordinate vector is outside the row span.

Thus a proof can focus on isolating target coordinates by sums of rows.
Keep all the other columns in these identities. Dropping them would
forbid cancellations that a genuine marking might need. For a
counterexample at any order, a nonzero solution of the full reduced
system suffices, without an induction hypothesis.

### Checking the coefficients

The [flow checker][flowcheck] constructs the products directly.
It keeps the leading monomial of each column, eliminating
in decreasing order. When two leading terms agree, remove
common factors before expanding the sum to find its new leading
term. Over the polynomial ring this works even for a factor
appearing several times.

For comparison the checker also counts components in two
graphs on the projected forests. In the first require that a
move have a common unit completion, excluding parallel moves
where the whole color gives a single join. In the second
allow these too. By integration, the first count should be
one plus the nullity of the products. Indeed the two classes
inside a lock each have a single value even in this first
graph, since parallel choices there have a second join.
The checker solves along a spanning tree of the independent
exchanges to measure the extra conditions for the second count.

| $N$ | Locks | Nullity | Extra rank | Slide components |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 2 | 1 | 1 | 1 |
| 5 | 6 | 0 | 0 | 1 |
| 6 | 34 | 0 | 0 | 1 |
| 7 | 188 | 0 | 0 | 1 |
| 8 | 1,180 | 0 | 0 | 1 |
| 9 | 8,120 | 0 | 0 | 1 |
| 10 | 60,108 | 0 | 0 | 1 |

The checker also constructs every short path used for a
parallel pair and checks independence at every step. At
$`N=10`$ it uses 21,485 paths of length three, 16 of length
four, 9,963 of length five and 208 of length seven. With
only Boolean substitutions at $`N=9`$ the nullity rises
from zero to six.

Changing to the [other coloring of the complete graph on five
vertices](homology.md#a-limitation-of-the-test) gives four locks and
nullity two. There is one extra condition, leaving exactly
one independent marking modulo constants. Here too the
distinguished color spans, every other color is a forest
of two edges and every two of the other colors span, as
needed in the proof. Use a general cycle basis from a
spanning tree for that test.

```sh
uv run scripts/graceful-sliding/check_flows.py --max-n 10
uv run scripts/graceful-sliding/check_flows.py --binary
```

[flowcheck]: ../../scripts/graceful-sliding/check_flows.py

## Computational checks

A [check of the two cubes](../../scripts/graceful-sliding/check_moments.py)
starts with three long forests, each having just one tree with
edges. One example has two tested lengths alternating on a path
of four edges. For each round of the
[long-edge replacements](#varying-the-long-edges), it checks
every subset of the switches, then takes the corner using them
all. Once the prefix is rich, it expands the
[short-edge differences](#cubes-over-a-rich-prefix) through third
positions. It completes one corner of each expanded cube greedily
and tests every corner with the same remaining positions. For
$`d=4`$ and $`N=12000`$ the three examples gave a total of
576 switch tests and 768 completed corners.

```sh
uv run scripts/graceful-sliding/check_moments.py 4
```

[ref]: references.md
