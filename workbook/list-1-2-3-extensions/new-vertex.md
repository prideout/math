# Adding a vertex by moving offsets

- [Overview](#overview)
- [Moving a missing total](#moving-a-missing-total)
- [Two offset vectors](#two-offset-vectors)
- [Two forbidden differences on a tree](#two-forbidden-differences-on-a-tree)
- [Decreasing the old contributions](#decreasing-the-old-contributions)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation.

There is a [local extension rule][missing] for arbitrary real gaps. It lets us
add a vertex while keeping every old label fixed when the pairs of possible
totals at its neighbors form suitable forests. The new vertex gets at least
two possible totals.

Another way to get two totals is to solve the old problem with [two offset
vectors][two-offsets] simultaneously. This lets us add a universal vertex with
a common gap on its edges to **any** graph already satisfying List 1-2 for
arbitrary offsets. A more flexible [sequence of old solutions][decreasing]
suffices when the new vertex gap is smaller than the sum of any two new edge
gaps. There is no gap restriction if we can [choose the order of the new
edges][ordered-sequence] by the current totals.

On forests we can even forbid [two arbitrary differences][two-differences] on
every edge.

**Builds on** the [bipartite margin][margin], the
[pairing](cut-criterion.md#pairing-a-polynomial-with-itself) for squarefree
coefficients and the [injectivity
argument](three-core.md#connected-sets-of-negative-weight) modulo cubes.

## Moving a missing total

Here is an extension argument that uses the order of the reals.
Fix all labels except the label of a vertex $`v`$ and the labels of
the edges incident to it. Suppose the edges outside the closed
neighborhood of $`v`$ are already proper.

Each neighbor $`u`$ of $`v`$ now has two possible totals
$`l_u<h_u`$. First suppose that neither choice can tie an adjacent
vertex outside the closed neighborhood. Form a multigraph $`M`$
on the real line with one edge $`l_u h_u`$ for each neighbor.
Parallel edges count as a cycle of length two.

**Theorem 48.** Join two neighbors of $`v`$ if they are adjacent
in $`G`$ and their pairs of possible totals intersect. For each
connected component of this graph, take the corresponding edges
of $`M`$. If each such set of edges is a forest, we can complete
the labeling. In fact we can obtain at least two distinct totals
at $`v`$ in proper completions.

For example, suppose $`v`$ is universal and, with its incident
edges low, the old totals are all distinct. Then $`M`$ itself is a
forest. The smallest value on any cycle would be the lower total
of two neighbors. Thus **any** such assignment extends, even with
one forbidden total at $`v`$. We can also have repeated totals if
the lower totals are distinct within each component of the graph
in the theorem.

### Choices on the trees

Choosing the total at $`u`$ amounts to directing its edge of $`M`$
toward one end. The total $`t`$ at $`v`$ is a constant plus its
vertex label plus the sum of the chosen ends. Indeed the change
from low to high is the same at both ends of $`vu`$.

Consider a component of $`M`$ with set of values $`S`$. If it
is a tree we may leave any one value $`x`$ missing. Direct its
edges away from $`x`$. This uses each value of $`S`$ except $`x`$
once, with contribution

```math
\sum_{s\in S}s-x
```

to the sum of the chosen ends.

If the component has a cycle, split its edges into the forests in
the hypothesis and then into trees. Different trees in this split
cannot give a tie on an edge of $`G`$. Indeed the two neighbors
would be joined in the graph of the hypothesis, and their edges
would share the value at the tie. In each tree move its missing
value down the ordered set of values of that tree, one step at a
time. Do this for one tree after another. Each step strictly
increases $`t`$, and the number of steps is the number of edges in
the component, at least $`|S|`$. No more than $`|S|`$ distinct
totals at $`v`$ can be blocked by this component.

### Ordering the changes

For the components that are trees we get only $`|S|-1`$ steps.
We show that each such component blocks at most $`|S|-1`$ of the
totals along a suitable sequence of changes.

Start each missing value at the largest possible and the vertex
label at $`v`$ low. Make all the changes for the cyclic components
first. On a tree component avoid moving the missing value from
$`q`$ down to its immediate predecessor $`p`$ when $`t=p`$.
As long as two or more tree components have moves left, we can
always make a move. At most one is excluded since their sets
of values are disjoint. With only one tree left, if its next
move is excluded, raise the vertex label at $`v`$. Now $`t>p`$
and all remaining moves are safe. If the vertex label has not
yet been raised, raise it at the end.

Suppose a tree blocks $`t`$ at every value of $`S`$. At the
smallest such value its missing value must be larger, and at
the largest it must be smaller. So at two consecutive blocked
values $`p<q`$ the missing value changes from above $`p`$ to
below $`q`$. In between, including the two endpoints, it must
move from $`q`$ to $`p`$. This increases $`t`$ by $`q-p`$, so
it must do so starting at $`t=p`$, just what we avoided.

All totals at $`v`$ in the sequence are strictly increasing.
Each component blocks at most as many totals as it supplied steps.
We also have the starting total and one step for the vertex label.
At least two totals therefore work. $`\square`$

We may even fix some of the edges at $`v`$ in advance if their
other ends all get the same total $`c`$ and are pairwise
nonadjacent. Apply the theorem to the remaining neighbors, treating
the fixed vertices as outside vertices for the no-tie hypothesis.
Use one of the two completions avoiding $`c`$ at $`v`$.

### An obstruction to freezing the old labels

The assumption on repeated totals matters. Give a universal
vertex $`v`$ initial total zero and vertex gap one. On its five
neighbors take all edges except the edge between the two with
initial total two. With all old labels fixed, use these pairs
of possible totals in order.

```math
(0,1),\quad(1,2),\quad(2,3),\quad(2,4),\quad(3,4).
```

The lower totals give a proper assignment on the old graph.
To clear the value two we would have to use both three and four
on the middle pair, leaving no choice at the last vertex. Hence
the first two totals stay at zero and one. The only possible sets
of raised edges, indexed from one, are
$`\varnothing,\{4\},\{5\},\{3,5\}`$. The two choices at $`v`$
then give respectively $`(0,1),(2,3),(1,2),(2,3)`$. In each case
both are blocked. The example concerns extension with old labels
fixed. It leaves open how to choose those labels in an induction.

### Even the old vertex labels can be free

Freeing all the vertex labels still need not suffice. Take seven
pairs of vertices, indexed by $`i=0,\ldots,6`$, with all edges
between different pairs and none within a pair. Add a universal
vertex $`v`$. Fix all old **edge** labels at zero. At the first
and second vertices of pair $`i`$ give vertex lists $`\{i,a_i\}`$
and $`\{i,b_i\}`$, respectively, where

| $`i`$ | $`a_i`$ | $`b_i`$ |
| --- | --- | --- |
| $`0,1`$ | $`4`$ | $`6`$ |
| $`2,3,4`$ | $`0`$ | $`6`$ |
| $`5,6`$ | $`0`$ | $`2`$ |

Use $`\{0,1\}`$ at $`v`$ and on its edges to the first vertices,
and $`\{0,2\}`$ on its edges to the second vertices. With all new
edges low there is a proper old assignment using $`i`$ on pair
$`i`$.

In a proper completion the seven pairs must occupy disjoint sets
of totals in $`\{0,\ldots,8\}`$. The two vertices of a pair can
agree only at $`i`$, with both new edges low, as is seen from the
table. At most two pairs can have different totals, so the total
at $`v`$ is at most $`1+2(1+2)=7`$.

Thus one of the nine values must be missing on the pairs. At most
one pair can now have different totals. This brings the bound at
$`v`$ down to four. If $`v`$ has total $`i\le4`$, pair $`i`$
must be the exception. Its two vertices must use seven and eight,
since the other six pairs occupy all the other values except
$`i`$. But the first vertex in that pair gets at most five.

This graph itself satisfies the [cut criterion][cuts]. The issue
is which labels an extension is allowed to change.

## Two offset vectors

**Theorem 54.** Write $`G=H+v`$. Suppose one choice of labels on
$`H`$ distinguishes the old edges both when all new edges are low
and when they are all high. We can complete the labeling with at
least two distinct possible totals at $`v`$. If $`\deg v`$ is even
we may instead fix its vertex label arbitrarily and still complete.

For example, suppose the old problem is solvable for all vertex
offsets. We may join $`v`$ to any number of whole components of
$`H`$, using a common gap on the edges to each component. Indeed
we can absorb the low contributions into the old offsets. Raising
all the new edges translates each component by a constant. There
are no restrictions on the old gaps or on the gap at $`v`$.

We can allow a little more freedom. At each neighbor $`i`$ we
may use different vertex labels in the two solutions, keeping
the old edge labels fixed. If $`a_i>0`$ is the gap on $`vi`$ and
$`p_i,q_i`$ are the initial and final totals at $`i`$, require

```math
0\le q_i-p_i\le a_i.
```

The labels at nonneighbors must stay fixed.

### Choosing the time to raise the vertex label

Order the $`d`$ neighbors by $`p_1\ge\cdots\ge p_d`$. Raise the
new edges in that order, changing the old vertex label at $`i`$,
if necessary, at the step for $`vi`$. Every intermediate state is
proper on $`H`$. Indeed on an old edge from a changed neighbor
$`i`$ to an unchanged neighbor $`j`$ we have $`q_i\ge p_i>p_j`$.
Edges to nonneighbors are proper by the two given solutions.

Let $`t`$ be the initial total at $`v`$ with its own label low,
and $`b`$ its vertex gap. Put

```math
S_j=\sum_{i=1}^j a_i,\qquad
\lambda_i=p_i-S_{i-1}.
```

The $`\lambda_i`$ strictly decrease. Raise the vertex label
after the first $`h`$ edges, where $`h`$ counts the entries
$`\lambda_i\ge t+b`$. This gives $`d+2`$ strictly increasing
totals at $`v`$, including the initial one.

The difference between the totals at $`v`$ and $`i`$ increases
strictly at every step except possibly the step for $`vi`$, when
it does not decrease. It cannot be zero just before that step.
For $`i\le h`$ we have $`t<\lambda_i`$, and for $`i>h`$ we have
$`t+b>\lambda_i`$. Thus each neighbor blocks at most one of the
$`d+2`$ totals. This proves the first assertion.

With a fixed label at $`v`$, suppose all $`d+1`$ states are
blocked. Some neighbor $`i`$ blocks two consecutive states at its
own step. This forces $`\lambda_i`$ to equal the fixed starting
total, so there is only one such neighbor. Every other neighbor
must block one state, with no overlaps. The $`i-1`$ states before
the repeated tie have totals below $`p_i`$ and hence can be blocked
only by later neighbors. The $`d-i`$ states after it can be blocked
only by earlier ones, since the difference at each later neighbor
is already positive just after the repeated tie. So
$`i-1=d-i`$ and $`d`$ is odd. $`\square`$

### A case using the bipartite margin

Let $`H`$ be bipartite with parts $`C,N`$, and set $`a_i=0`$ at
nonneighbors of $`v`$. For $`i\in C`$ let $`d_i`$ be the minimum
of the gaps at $`i`$ and on the old edges incident to $`i`$.
The theorem applies if

```math
0\le a_i-a_j<d_i\qquad(ij\in E(H),\ i\in C).
```

Indeed solve with the new edges low by [Theorem 40][margin].
When we raise them all, a win at $`i`$ stays a win, and a loss
had margin at least $`d_i`$. Here the labels on $`N`$ may be
fixed. The new vertex may have neighbors in both parts.

### An obstruction to simultaneous choices

Given two arbitrary vectors of offsets $`p,q`$ on a graph, can
we choose the same labels so that the totals are proper both
after adding $`p`$ and after adding $`q`$? Adding a constant to
one whole vector does not matter. Thus we can take $`q-p`$ to
be nonnegative and interpret it as the gaps on a new star, with
zeros at nonneighbors.

The answer is **no**. Take $`K_5`$ on $`a,b,c,d,e`$ minus $`ab`$,
give every slot the list $`\{0,1\}`$, and use

```math
p=(0,1,0,0,0),\qquad q=(3,1,1,1,1).
```

Here is a finite check. Start with just the zero vector of
length five. For each vertex and then each edge, keep the current
set of vectors and take its union with its translate by the
indicator of the vertex or edge. This gives $`2508`$ possible
vectors $`s`$ before adding offsets. Keep only those with
$`s_c,s_d,s_e`$ distinct. For the first offset these three entries
must avoid $`s_a,s_b+1`$, leaving $`180`$ vectors. For the second
they must avoid $`s_a+2,s_b`$, leaving $`240`$. The two sets are
disjoint.

The relaxation in Theorem 54 works here. Raise the old edges
$`bc,ad,bd`$ and the vertices $`b,c,d`$ only. With the first
offset the totals are $`(1,4,2,3,0)`$. With the second, lower
the labels at $`c,d`$, giving $`(4,4,2,3,1)`$. The four neighbors
of the new vertex are $`a,c,d,e`$, with gaps $`3,1,1,1`$.

## Two forbidden differences on a tree

**Theorem 55.** The [simultaneous
question](#an-obstruction-to-simultaneous-choices) has a positive answer
on forests. More generally, orient the edges of a forest and
for each $`ij`$ forbid any two real values of $`s_i-s_j`$.
There are choices from arbitrary two-element lists at the
vertices and edges avoiding all the forbidden values.

*Proof.* Work on one tree $`T`$ with at least one edge. The
product of the two affine factors per edge has top part
$`D_T(s)^2`$, where $`D_T(z)=\prod_{ij\in E(T)}(z_i-z_j)`$.
We prove that a squarefree coefficient is nonzero modulo three.
The Nullstellensatz then applies over the reals.

As in the [pairing argument][cuts], use the inner product
$`\langle f,g\rangle=g(\partial)f(0)`$. A squarefree coefficient
is a pairing of $`D_T^2`$ with a product of distinct slots,
using $`z_i`$ for a vertex and $`z_i+z_j`$ for an edge.

Take a leaf $`l`$ with neighbor $`r`$ and let $`U=T-l`$. Write

```math
Q_U=\prod_{i\in V(U)}z_i\prod_{ij\in E(U)}(z_i+z_j).
```

Subtract the two tests omitting, respectively, the leaf vertex
and the leaf edge. The difference of the test products is
$`(z_l+z_r)Q_U-z_lQ_U=z_rQ_U`$. Thus the difference of the
coefficients is

```math
\langle D_T^2,z_rQ_U\rangle
=\langle z_r^2 D_U^2,z_rQ_U\rangle,
```

since only the terms free of $`z_l`$ can contribute.

Modulo three we can discard cubes in this pairing, since monomials
pair with their factorials. Modulo the cubes,

```math
z_r^2D_U^2=\prod_{i\in V(U)}z_i^2.
```

Indeed start at $`r`$ and take the edges in order away from it.
Once the parent is squared, the corresponding factor can supply
only the square of the child. On the other side the same monomial
has coefficient one, by directing all edges away from $`r`$.
Hence the difference is $`2^{|V(U)|}`$ modulo three, as required.
$`\square`$

### Contracting the edges with two constraints

More generally let $`F`$ be the edges with two forbidden values
and put one forbidden value on every other edge of a graph $`H`$.
Suppose $`F`$ is a forest. Contract its edges, retaining all
other edges with multiplicity. If the graph polynomial of the
result is nonzero modulo three and the cubes of the variables,
all the constraints can be met. A loop makes this test fail.
For instance a loopless 2-degenerate contraction works, counting
multiplicity in the degrees.

For a component of $`H`$ containing a cycle, consider
$`D_H D_F`$ modulo three and the cubes. Change coordinates to
the differences along $`F`$ and one root coordinate per tree.
This is invertible, and cubes map to sums of cubes. All the
difference coordinates are already squared. In the remaining
factors we must therefore identify vertices in the same tree,
leaving exactly the graph polynomial of the contraction. The
[injectivity argument](three-core.md#connected-sets-of-negative-weight) now
gives a nonzero squarefree coefficient. For a tree component
we can use Theorem 55 directly. For the 2-degenerate case take
the leading monomial in a deletion order.

## Decreasing the old contributions

Even the relaxation in [Theorem 54][two-offsets] has an
obstruction. On $`K_4`$ with vertices $`a,b,c,d`$ and lists
$`\{0,1\}`$, change the offset at $`a`$ from $`-1`$ to $`1`$.
Keep the other offsets zero. A proper solution at both steps
can require changing labels away from $`a`$.

Indeed suppose we can only lower the label at $`a`$ or leave
everything unchanged. Let $`r`$ count high edges at $`a`$.
By complementing all labels and reversing the two steps we can
assume $`r\le1`$. The three other totals must be distinct.

- If $`r=0`$ they are in $`\{0,1,2,3\}`$. Depending on the two
  choices at $`a`$, they must avoid $`\{-1,1\}`$, $`\{0,2\}`$ or
  $`\{0,1\}`$. Only $`\{0,2,3\}`$ could remain, but totals zero
  and three would require opposite labels on their common edge.
- If $`r=1`$ they are in $`\{0,1,2,3,4\}`$ and must avoid
  $`\{0,2\}`$, $`\{1,3\}`$ or $`\{1,2\}`$. Each remaining triple
  contains four. This rules out zero and leaves only
  $`\{1,3,4\}`$. The four uses the unique high edge at $`a`$, so
  the three must have both its triangle edges high too. That
  leaves at least two at the last vertex.

Instead take high edges $`ab,bc`$ and high vertices $`a,b,c`$.
Lower the labels at $`b,c`$ when the offset changes. The two
vectors of totals are $`(1,3,2,0)`$ and $`(3,2,1,0)`$.

### A sequence of proper solutions

**Theorem 56.** In $`G=H+v`$ order the $`d`$ new edges arbitrarily
and write $`a_i`$ for the gap on edge $`i`$. Suppose the vertex
gap $`b`$ at $`v`$ satisfies

```math
b<a_i+a_j\qquad(i\ne j).
```

At step $`k`$, for $`0\le k\le d`$, set the first $`k`$ new edges
high and the others low. Suppose there is a sequence of solutions
proper on $`H`$ at these steps in which, at each neighbor of $`v`$,
the contribution from its vertex and its **old** edges is
nonincreasing. Then some step and some label at $`v`$ solve
List 1-2 on $`G`$.

*Proof.* Consider the $`2(d+1)`$ states $`(k,y)`$, where $`y`$
is zero or one according as the label at $`v`$ is low or high.
Group them by $`k+y`$. There are $`d+2`$ groups.

Index the neighbors by their new edges. Say neighbor $`i`$ blocks
a state if its total equals the total at $`v`$. With $`y`$ fixed,
the difference of the totals at $`v`$ and $`i`$ increases by at
least $`a_j`$ at step $`j\ne i`$, and does not decrease at
step $`i`$. Thus two blocked states with the same $`y`$ must
be at steps $`i-1,i`$.

If $`i`$ blocks $`(k,1)`$ and $`(l,0)`$, we must have $`l>k`$.
Between them the difference for the low label increases by
exactly $`b`$. At most one step other than $`i`$ can intervene.
Hence $`l=k+1`$ or $`l=k+2`$, with step $`i`$ among the two
steps in the latter case.

It follows that among all groups other than group $`i`$, neighbor
$`i`$ can block states in at most one. Indeed any two blocked
states in different groups must have one in group $`i`$. Also,
if it blocks both states of group $`i`$ it blocks nothing else.
In that case the difference for the low label increases strictly
even at step $`i`$.

Have each neighbor name the one other group it blocks in, if
there is one, and otherwise its own group. At least two groups
are unnamed. In an unnamed group $`i`$ only neighbor $`i`$ could
block anything, and it cannot block both states. In the two end
groups there is no corresponding neighbor. Thus every unnamed
group supplies a solution. $`\square`$

### Choosing the order during the sequence

**Theorem 65.** In the setting of Theorem 56, suppose that just
before each step the neighbor whose edge we are about to raise
has a largest current total among those whose edges are still low.
Then we can allow **any** vertex gap at $`v`$, and get at least
two possible totals there.

Indeed it suffices that the numbers $`\lambda_i`$ below occur in
nonincreasing order. Write $`p_i(k)`$ for neighbor $`i`$'s total
at step $`k`$ less the increment on its new edge, so that
$`p_i(k)`$ is nonincreasing in $`k`$. Set

```math
S_k=\sum_{j=1}^k a_j,\qquad
\lambda_i=p_i(i-1)-S_{i-1}.
```

The rule in the theorem gives
$`p_i(i-1)\ge p_{i+1}(i-1)\ge p_{i+1}(i)`$, so it even makes
the $`\lambda_i`$ strictly decreasing.

*Proof.* As in [Theorem 54][two-offsets], write $`t`$ for the
initial total at $`v`$ with the low vertex label. Raise that
label after the first $`h`$ edges, where $`h`$ counts the
$`\lambda_i\ge t+b`$. This gives $`d+2`$ strictly increasing
totals at $`v`$.

The difference from neighbor $`i`$ increases strictly except
possibly at step $`i`$, when it cannot decrease. Just before
that step the difference is

- $`t-\lambda_i<0`$ for $`i\le h`$,
- $`t+b-\lambda_i>0`$ for $`i>h`$.

Thus each neighbor blocks at most one total. $`\square`$

**Question.** Can we always choose the old solutions and the
edge order together to get such a sequence? This would prove
the full conjecture. To get the two totals it is enough to keep
the $`\lambda_i`$ equal to $`t+b`$ before those equal to $`t`$.
Indeed we can raise the vertex label anywhere separating the
two groups. No other value of $`\lambda_i`$ can give a tie just
before step $`i`$.

An arbitrary order really can fail to give a solution *along the
chosen sequence*. Take four independent neighbors with constant
old contributions, including the low edge labels, of $`0,3,2,5`$
in that order. Use $`t=0`$, $`b=2`$ and all $`a_i=1`$. At the
five steps the blocking neighbors are as follows.

| Label at $`v`$ | 0 | 1 | 2 | 3 | 4 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Low | 1 | 1 | 3 | 3 | 2 |
| High | 3 | 2 | 2 | 4 | 4 |

Reordering the same contributions from largest to smallest
satisfies the theorem.

### An equivalent obstruction

Fix the order. Consider the finite set of all old labelings,
preordered by the vectors of their old contributions on the
neighbors of $`v`$, coordinate by coordinate. Write $`x\le x'`$
for this comparison. There is no decreasing sequence as in
Theorem 56 if and only if we can assign to every old labeling
$`x`$ a failing step $`f(x)\in\{0,\ldots,d\}`$ such that

```math
x\le x'\ \Longrightarrow\ f(x)\ge f(x').
```

Failure at a step means that some **old** edge is tied there.

Indeed on a decreasing sequence $`x_0,\ldots,x_d`$ the map
$`k\mapsto f(x_k)`$ would be nondecreasing and have a fixed point,
by iteration from zero. Conversely, if there is no such sequence,
let $`f(x)`$ be the first step through which no proper decreasing
sequence can end at a labeling at least $`x`$. This function has
the required monotonicity. If $`x`$ itself worked at that step
we could append it to a sequence through the preceding step,
or start with it at step zero. This proves the equivalence.

[margin]: greedy.md#a-margin-on-the-fixed-side
[cuts]: cut-criterion.md#a-cut-criterion-for-arbitrary-lists
[missing]: #moving-a-missing-total
[two-offsets]: #two-offset-vectors
[ordered-sequence]: #choosing-the-order-during-the-sequence
[decreasing]: #decreasing-the-old-contributions
[two-differences]: #two-forbidden-differences-on-a-tree
