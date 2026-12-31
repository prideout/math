# Tests on the gaps for any graph

- [Overview](#overview)
- [Short relations between gaps](#short-relations-between-gaps)
- [Possible ties at an edge](#possible-ties-at-an-edge)
- [Two possible pairs per edge](#two-possible-pairs-per-edge)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation. Numbers in brackets refer to the [references](references.md).

These tests apply to any graph. If a list assignment fails, its gaps satisfy a
[short integer relation][gap-relations] with nonzero coefficient sum.

There is also a [local test][possible] using just the lists at the two ends of
each edge and the adjoining edges. It suffices that [at most two of the four
pairs][two-pairs] of vertex labels at each edge can give equal totals. For
example, it works if the edge gaps are integers and every vertex gap is
nonintegral.

**Builds on** the [affine forms lemma](hypergraphs.md#the-affine-forms-lemma).

## Short relations between gaps

Write $`g_s`$ for the positive gap at slot $`s`$, a vertex or an
edge, and $`p_i`$ for the all-low total at $`i`$. The totals
for a choice of bits $`x`$ are $`p_i+\sum_{s\ni i}x_s g_s`$,
counting the vertex slot at its own vertex.

**Proposition.** If a list assignment fails, its gaps satisfy
an integer relation $`\sum_s c_s g_s=0`$ with $`\sum_s c_s\ne0`$.
The relation is supported on slots meeting a simple cycle $`C`$
of $`G`$, allowing the two traversals of one edge as a two-cycle.
Its coefficients have absolute value at most two, at most one
at vertex slots, and satisfy

```math
\sum_s |c_s|\le \sum_{i\in V(C)} \deg_G(i).
```

### Preserving all ties

For each binary choice $`x`$ and each edge $`ij`$ tied under
that choice, put a copy of $`ij`$ in a multigraph, labeled with
$`x`$. It imposes the equation

```math
p_j-p_i=\sum_{s\ni i}x_s g_s-\sum_{s\ni j}x_s g_s.
```

For a second gap vector $`g'`$, keep these equations with the
same bits and ask for offsets $`p'_i`$. Such offsets exist
exactly when the right-hand sides sum to zero around every
cycle of the multigraph. Indeed, determine the offsets along
a spanning forest and use the cycle formed by each remaining
edge and its forest path to check its equation. These cycles
are simple, including cycles of two parallel edges.

Around such a cycle the contribution of a vertex to the
coefficient of any of its slots is the difference of two bits.
An ordinary edge slot can contribute at two vertices. If the
slot is a cycle edge, its own comparison cancels its two
contributions there, leaving a difference of just two bits
from the other comparisons. In a two-cycle the repeated
edge slot cancels from both equations. Counting one unit per
slot occurrence at cycle vertices gives
$`\sum_{i\in V(C)}(\deg_G(i)+1)`$. The cancellation saves at
least one unit for each cycle edge, or two units for the
repeated edge in a two-cycle. This gives the stated bound.

Each cycle relation vanishes at $`g`$. If all of them also
vanished at $`g'=\mathbf1`$, the offsets $`p'`$ would preserve
all the original ties, including at least one for each binary
choice in a failing instance. This would contradict the
common-gap theorem [7]. Hence at least one of these
relations has nonzero coefficient sum. More generally, we can
use any positive template $`g'`$ that works for arbitrary
offsets. It suffices that every cycle relation vanishing at
$`g`$ also vanish at $`g'`$. The possible relations can be
generated from simple cycles and arbitrary bits on their
individual edge occurrences, independently of the offsets.

### An explicit interval of gaps

Let $`\Lambda`$ be the largest sum of degrees on a cycle of
the indicated kind. Suppose $`\Lambda\ge3`$ and the ratio
of the largest gap to the smallest is less than

```math
1+\frac{1}{\lfloor(\Lambda-1)/2\rfloor}.
```

Then List 1-2 holds for arbitrary offsets. Indeed write $`P,N`$
for the sums of positive and absolute negative coefficients
in a relation with nonzero coefficient sum. Reverse its sign
if necessary so that $`P>N`$. With positive gaps a vanishing
relation requires $`N>0`$ and a ratio at least $`P/N`$.
Since $`P+N\le\Lambda`$, this is at least the displayed
bound. If $`\Lambda\le2`$, no relation of the required kind
can vanish. In particular, since $`\Lambda\le2m`$, it suffices
on any graph with $`m\ge2`$ edges that the ratio be less than
$`m/(m-1)`$.

There is also a separated-gap version. Suppose the distinct
gap sizes in increasing order are $`a_1,\ldots,a_\ell`$ and
$`a_{i+1}>(2m-1)a_i`$ for each $`i`$, where $`m>0`$. In any
cycle relation collect the coefficients by gap size. If the
largest size with a nonzero collected coefficient is $`a_j`$,
its contribution has magnitude at least $`a_j`$. The smaller
sizes can supply at most $`(2m-1)a_{j-1}`$ in total, or zero
if $`j=1`$. Thus every vanishing relation has all collected
coefficients zero and the proposition applies.

### A finite range for integer counterexamples

For a graph with $`n`$ vertices, $`m>0`$ edges and maximum
degree $`\Delta`$, put $`N=n+m`$ and $`B=2\sqrt m`$. If
some assignment fails, one fails with all gaps positive
integers at most

```math
M=\left\lceil B^N+2mN B^{N-1}\right\rceil
```

and all-low totals integers of absolute value at most
$`(n-1)\Delta M`$.

Take a basis $`C`$ of the cycle equations for a failing
assignment, keeping the original integer rows. Scaling its gaps
to be at least one shows that $`Cy=-C\mathbf1`$ has a nonnegative
solution. Choose one with minimum support. Its columns are
independent, since a dependence would allow a move preserving
the equations until one more positive entry reached zero.
If the support has size $`r>0`$, use $`r`$ independent rows
to solve for its entries. Each row of the square matrix has
Euclidean norm at most $`B`$, since its coefficients have
absolute value at most two and sum of absolute values at most
$`2m`$. The determinant has absolute value at most $`B^r`$.
Each Cramer numerator is bounded by $`2mrB^{r-1}`$, by
expanding in the replacement column, whose entries have
absolute value at most $`2m`$. Multiplying $`\mathbf1+y`$ by
the absolute determinant gives positive integer gaps at most
$`M`$. Empty support already gives unit gaps.

These gaps satisfy all cycle equations. Integrating the tie
equations from offset zero in each component gives integer
offsets. Each tree edge changes the offset by at most
$`\Delta M`$, since the common edge cancels from its comparison.
The new parameters still preserve every selected tie and hence
still fail. This reduces the continuous conjecture on any fixed
graph to a finite search.

### A certificate for the unrestricted problem

Choose one proposed tied edge for every binary labeling, whether
or not the equations can be realized by lists. Form the matrix
$`C`$ of the resulting cycle relations as above. These proposed
ties can all occur for a single assignment of lists exactly when
$`\ker C`$ contains a strictly positive vector. A positive vector
gives offsets by integration along the forest, and any lists
realizing the ties give such a vector.

Equivalently, proving List 1-2 amounts to showing that for
every such selection the row space of $`C`$ contains a nonzero
vector with all entries nonnegative. A vector of this form
rules out positive gaps by taking its dot product with them.
Conversely, if the kernel misses the open positive orthant,
separate them by a hyperplane. Since the kernel is a subspace,
the separating normal annihilates it, and since the orthant
is unbounded in each positive coordinate, the normal can be
taken nonnegative. The common-gap theorem provides a row
combination with nonzero coefficient sum. The additional
requirement here is to control the signs separately.

## Possible ties at an edge

For an edge $`uv`$ mark the pairs in $`L(u)\times L(v)`$ for which
**some** choices of the edge labels would give $`s_u=s_v`$. This only
uses the edges meeting exactly one of $`u,v`$. The choices witnessing
different marks can be unrelated.

**Theorem 19.** On any graph, suppose that at each edge the marked
pairs form a matching. Then List 1-2 holds for these lists.

Write $`a_f`$ for the gap at an edge and $`b_v`$ for the gap at a
vertex. One sufficient condition, for both ends $`v`$ of every
edge $`uv`$, is

```math
b_v\notin
\left\{\sum_{f:\,|f\cap\{u,v\}|=1}\epsilon_f a_f:
                     \epsilon_f\in\{-1,0,1\}\right\}.
```

Indeed, subtract the equations of two ties with the same choice at
$`u`$ and different choices at $`v`$. For example, the condition holds
if in a common unit all edge gaps are integers and all vertex gaps
are nonintegral. It also works when each vertex gap exceeds all the
corresponding sums of edge gaps. No condition is imposed on offsets.

### Choosing the vertex labels

Choose all the vertex labels and let $`H`$ consist of the edges where
the chosen pair is marked. Minimize $`|E(H)|`$ and, subject to this,
maximize $`\sum_v d_H(v)^2`$. Switching one vertex label removes
every incident edge of $`H`$, so

```math
2d_H(v)\le d_G(v).
```

Suppose $`uv\in E(H)`$, both ends have degree one in $`H`$, and
$`d_G(u)=2`$. Let $`w`$ be the other neighbor of $`u`$. Switching
at $`u`$ replaces $`uv`$ by $`uw`$, since otherwise the minimum
decreases. This changes the sum of squares by $`2d_H(w)`$. Hence
$`w`$ has degree zero in $`H`$.

### Counting the edge variables

Apply the [affine forms lemma](hypergraphs.md#the-affine-forms-lemma) with
$`c=1`$ to the comparisons in $`H`$. Given $`F\subseteq E(H)`$, let $`S`$ be
its endpoint set and $`\mu`$ the number of isolated edges of $`F`$. Every edge
of $`G`$ meeting $`S`$ occurs in some comparison of $`F`$ except those $`\mu`$
edges themselves. Thus

```math
2|D(F)|-4|F|=
\sum_{v\in S}\bigl(d_G(v)-2d_F(v)\bigr)+|\delta_G(S)|-2\mu,
```

where $`\delta_G(S)`$ is the set of edges leaving $`S`$. Every
summand in the sum is nonnegative. Each isolated edge $`uv`$ with
$`d_G(u)+d_G(v)\ge6`$ contributes at least two from its ends.
Otherwise both ends have degree one in $`H`$. Each end of degree
three in $`G`$ contributes one in the sum, and each end of degree
two has an edge leaving $`S`$ by the switching argument. These
cut edges are distinct since they have distinct ends in $`S`$.

This proves $`2|F|\le |D(F)|`$. We can therefore satisfy all the
comparisons in $`H`$ with the edge labels. The other comparisons
hold for every choice of those labels. $`\square`$

### Restricting just one part

On a bipartite graph with parts $`C,N`$ suppose that on every edge
$`vw`$, $`v\in C`$, at most one label at $`v`$ occurs in a marked
pair. Both choices at $`w`$ can occur with that label. This too
suffices. For example, the edge gaps and the vertex gaps in $`N`$
may be integers with the vertex gaps in $`C`$ nonintegral.

Choose at each $`v\in C`$ the label leaving fewer comparisons possible,
breaking ties arbitrarily. Again $`2d_H(v)\le d_G(v)`$ on $`C`$.
Keep the vertex variables in $`N`$ free. For each $`v\in C`$ with
$`k=d_F(v)>0`$, count its incident edge variables. If $`k\ge2`$
all of them occur, giving at least $`2k`$. For $`k=1`$ the only
possible loss is on an isolated edge of $`F`$, in which case we
can also count the vertex variable at its other end. The groups
so counted are disjoint, proving the support bound.

If the vertex labels in $`N`$ are fixed, the same hypothesis still
suffices **without** the extra requirement of [Theorem 11][split].
Break ties in the choices on $`C`$ by maximizing
$`\sum_{w\in N} d_H(w)^2`$. The counting proof just given loses
one only at an isolated edge $`vw`$ with $`d_G(v)=2`$.

Take an inclusion-minimal unsatisfiable family $`F`$ of comparisons.
For each such isolated $`vw`$, some other comparison of $`F`$ must
use the variable on the second edge $`vw'`$, by the
[minimality observation](hypergraphs.md#the-affine-forms-lemma). Thus
$`d_F(w')>0`$. Switching at $`v`$ exchanges $`vw`$ for $`vw'`$,
so maximality of the sum of squares gives $`d_H(w)>d_H(w')`$.

Hence $`w`$ has an edge $`uw`$ in $`H`$ missing from $`F`$.
The variable on $`uw`$ occurs at $`vw`$. If $`u`$ is outside the
endpoint set of $`F`$, this is a new variable. Otherwise the
group at $`u`$ has at least $`2(d_H(u)-d_F(u))-1`$ variables
to spare, enough for all its missing edges. This pays each loss
once and proves $`|D(F)|\ge2|F|`$, a contradiction.

For the extra requirement there is a useful special case. Suppose
we can give totals a bit that every edge change preserves and every
vertex change in $`C`$ toggles. At each $`v\in C`$ choose the bit
shared by fewer of its neighbors, choosing the higher label in
case of equality. Write $`k_v`$ for the number of neighbors with
the chosen bit. Select $`k_v`$ edge variables at $`v`$ going to
neighbors of the opposite bit and set all unselected variables
high. This ensures the extra requirement even at $`k_v=0`$.

Keep just the comparisons between vertices of the same bit,
oriented from $`C`$ to $`N`$. Their product has a positive coefficient
on the product of all selected variables. Indeed each selected
variable at $`v`$ occurs positively in every retained comparison
at $`v`$. If used in another group it occurs negatively and the
two groups have opposite bits. The number of such moves from bit
zero to bit one equals the number in the reverse direction, since
each group supplies as many variables as comparisons. All terms
therefore have positive sign and we can use every variable within
its own group. The Nullstellensatz finishes the argument.

## Two possible pairs per edge

**Theorem 33.** Mark the pairs of vertex labels at each edge as
in [Theorem 19][possible]. On any graph, if at most two pairs are
marked at every edge, the List 1-2 conclusion holds.

In particular the two pairs may share an entry. The end where
they share it can vary from edge to edge. For example, take
integer edge gaps and arbitrary vertex gaps, with the vertices
having integer gaps forming an independent set. At each edge
there is an end with nonintegral gap, so fixing the label at
the other end leaves at most one marked pair.

### Choosing the vertex labels

Enlarge the marked sets arbitrarily to size two. There are two
types of edges.

- On a matching of two pairs, give weight $`1/2`$ to each endpoint.
- If the pairs agree at one end, give weight one to that end and
  zero to the other.

Write $`w(e,v)`$ for these weights, summing to one on each edge.
Changing the label at $`v`$ switches between marked and unmarked
on exactly the incident edges with $`w(e,v)>0`$.

Choose the vertex labels and let $`H`$ consist of the edges whose
chosen pair is marked. Minimize

```math
\sum_{e\in H}\sum_{v\in e} w(e,v)^2.
```

Subject to this, maximize $`|E(H)|`$, then maximize
$`\sum_v d_H(v)^2`$. For an edge set $`J`$ put
$`a_J(v)=\sum_{e\in J:\,v\in e} w(e,v)`$. Switching one vertex
label gives

```math
p(v)=a_G(v)-2a_H(v)\ge0,
```

since the cost of a switched edge is its weight at that vertex.
Leave the vertex labels with $`a_G(v)=0`$ free, together with all
edge labels. We need only satisfy the comparisons in $`H`$.

### Paying for the isolated edges

Suppose there is an inclusion-minimal failing family $`F`$ of these
comparisons, with endpoint set $`S`$ and $`\mu`$ isolated edges.
Every variable occurring in it occurs at least twice, and the
number of such variables is less than $`2|F|`$, by the
[affine forms lemma](hypergraphs.md#the-affine-forms-lemma).

Every edge meeting $`S`$ supplies a variable except the $`\mu`$
isolated edges themselves. Counting these variables by the weights
at their ends in $`S`$ gives at least

```math
\sum_{v\in S}a_G(v)-\mu
=2|F|+\sum_{v\in S}p(v)+2\sum_{v\in S}a_{H\setminus F}(v)-\mu.
```

If an edge of $`H\setminus F`$ meets $`S`$ in just one endpoint,
we can also count the weight at its outside end. Thus each such
edge contributes at least one extra unit if it has one end in $`S`$,
and two extra units if it has both. This pays one unit for every
isolated edge of $`F`$ adjacent to another edge of $`H`$.

It remains to prove $`p(u)+p(v)\ge1`$ when $`uv`$ is isolated
even in $`H`$. Neither endpoint has $`a_G=0`$, since its free
vertex label would occur just once.

If $`w(uv,u)=1/2`$, then $`a_G(u)\ge1`$. Equality would mean just
one more edge $`uw`$ of positive weight at $`u`$, also of weight
$`1/2`$. Switching at $`u`$ replaces $`uv`$ by $`uw`$ at the same
cost and edge count. The change in the sum of squares is
$`2d_H(w)`$, so $`w`$ lies outside $`S`$. Now the edge variable
on $`uw`$ occurs just once, a contradiction. Thus $`p(u)\ge1/2`$,
and likewise at $`v`$.

In the remaining case say $`w(uv,u)=1`$. Then $`a_G(u)\ge2`$.
In case of equality the other positive weights there are either
one weight of one or two weights of $`1/2`$. The first case gives
the same exchange contradiction as above. In the second case
switching at $`u`$ replaces one edge by two at the same cost,
contrary to the choice of $`H`$. Thus $`p(u)\ge1/2`$. We also have
$`p(v)=a_G(v)\ge1/2`$.

This pays for all $`\mu`$ losses, contradicting minimal failure.
$`\square`$

[gap-relations]: #short-relations-between-gaps
[split]: bipartite-gaps.md#separating-two-kinds-of-edge-gaps
[possible]: #possible-ties-at-an-edge
[two-pairs]: #two-possible-pairs-per-edge
