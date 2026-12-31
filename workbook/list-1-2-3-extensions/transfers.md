# Multipartite graphs and transfer sets

- [Overview](#overview)
- [Complete multipartite graphs](#complete-multipartite-graphs)
- [Choosing all remaining labels at a vertex](#choosing-all-remaining-labels-at-a-vertex)
- [Computational checks](#computational-checks)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation. Numbers in brackets refer to the [references](references.md).

There is a direct [maximization argument][multipartite] for all complete
multipartite graphs. Its [transfer version][transfers] gives a certificate
that does not depend on the lists. Every connected graph on at most six
vertices has one.

A [stronger question][signed-orders] asks for a solution found by processing
the vertices in some order, where each vertex chooses all its remaining labels
high or all of them low. This works on complete multipartite graphs and on
pseudoforests.

## Complete multipartite graphs

**Theorem 8.** The List 1-2 Conjecture holds for every complete
multipartite graph, with no restriction on the number or sizes of
its parts. Wong, Yang and Zhu [13, Theorem 3.1] treat the case where
at most two parts have more than one vertex.

*Proof.* Write $`s_v`$ for the total at $`v`$. On an $`n`$-vertex
graph choose the labels and a numbering $`v_1,\ldots,v_n`$ jointly
to maximize

```math
\sum_{i=1}^n c_i s_{v_i},
\qquad c_i=i-\frac{n+1}{2}-\frac14.
```

For fixed labels, a maximizing numbering puts the totals in
nondecreasing order, with complete freedom within ties. For fixed
numbering, the coefficient of a vertex label is $`c_i`$ and that of
an edge label is $`c_i+c_j`$. Each positive coefficient forces the
larger label and each negative one forces the smaller.

Suppose adjacent vertices have equal totals. Put them in consecutive
positions $`i,i+1`$. Swapping them keeps the same labels optimal.
Consequently no label coefficient can change sign.

The shift by a quarter ensures that for $`k=n+1-i`$,

```math
c_i<-c_k=c_i+\tfrac12<c_{i+1}.
```

If $`k=i`$ or $`k=i+1`$, then $`c_i<0<c_{i+1}`$, so a vertex
coefficient changes sign. Otherwise $`v_k`$ is adjacent to at least
one of the two vertices, since they belong to different parts. On
that edge the coefficient switches between $`-1/2`$ and $`1/2`$.
Both cases are impossible. $`\square`$

On an arbitrary graph the same argument rules out a tie on any edge
whose endpoints together see every other vertex. For a general tied
edge the vertex at position $`k`$ could be adjacent to neither endpoint.

### A sufficient condition using transfers

Here is a version with no prescribed ordering. Seek a finite nonempty
set $`R\subset\mathbb R^V`$ with the following property. For every
$`r\in R`$ and every edge $`uv`$ there is another $`r'\in R`$ with

```math
r'-r=t(\mathbf e_u-\mathbf e_v)
```

such that some form $`\ell\in X_G`$ takes strictly opposite signs at
$`r,r'`$. Here $`\mathbf e_u`$ is a coordinate vector, and the forms
are the coordinates and the sums of adjacent coordinates.

This suffices for List 1-2. Maximize $`\sum r_v s_v`$ over the choices
of labels and $`r\in R`$. If $`s_u=s_v`$ the transfer leaves this value
unchanged, but switching the label for $`\ell`$ then strictly increases
it. In fact we can take a separate threshold $`b_\ell`$ for each form,
requiring $`\ell(r)-b_\ell`$ to switch sign. Just subtract
$`\sum_\ell b_\ell w_\ell`$ from the objective, where $`w_\ell`$ is
the corresponding label. This still leaves the objective unchanged
under the transfer with labels fixed.

The permutations in Theorem 8 work with thresholds zero. To swap
nonconsecutive positions $`i<j`$, the same $`-c_k`$ lies strictly
between $`c_i`$ and $`c_j`$. The property also survives attaching a
leaf $`w`$ at $`u`$. Start with each old vector extended by a zero at
$`w`$ and add either sign of $`\varepsilon(\mathbf e_w-\mathbf e_u)`$.
For the old edges transfer with the perturbation fixed. All the old
strict sign changes survive for small enough $`\varepsilon>0`$, by
finiteness. For $`uw`$ just flip the perturbation, using threshold
zero at $`w`$.

For given thresholds and a finite set of candidates there is an exact
test. For each edge $`uv`$, group vectors that agree off $`u,v`$ and
have the same $`r_u+r_v`$. With no form at its threshold, delete a
whole group if the signs are constant on it. Keep repeating for all
edges. No possible family can lose a vector this way, and at termination
any nonempty remainder works.

Call a set with this property a *transfer set*. It does not mention
the lists, so one transfer set settles all lists on its graph at once.
Along a line in the direction $`\mathbf e_u-\mathbf e_v`$ the forms
through $`u`$ increase, those through $`v`$ decrease, and the rest are
constant. So the test keeps a line exactly when its remaining vectors
do not all lie between the same two consecutive thresholds.

**Experimental check.** Take the integer vectors in $`[-K,K]^V`$ with
coordinate sum $`-2`$, threshold $`-1/2`$ on each coordinate and
$`1/2`$ on each edge sum. Transfers keep the coordinate sum, so one
sum suffices. The exact test leaves a transfer set on every connected
graph with 3, 4, 5 or 6 vertices for $`K=3,3,4,12`$ respectively. On
six vertices $`K=8`$ already covers 104 of the 112 graphs. With these
parameters the next smaller box fails on some graph of each of the
first three orders, and $`K=7`$ fails on six vertices. With $`K=3`$
no coordinate sum and no pair of thresholds from
$`\{\pm1/2,\pm3/2,\pm5/2\}`$ give a transfer set on all 5-vertex
graphs. So the boxes grow with the order, at least while one threshold
serves all coordinates and one serves all edge sums.

**Question.** Does every graph have a transfer set? A positive answer
would prove the List 1-2 Conjecture. Attaching a leaf preserves the
property, as shown above, and so a smallest graph without one has
minimum degree at least two.

## Choosing all remaining labels at a vertex

Choose an order of the vertices and a sign for each vertex. When
a vertex is processed, choose the high label on both its own slot
and every edge to a later vertex if its sign is positive. Choose
all low labels there if its sign is negative. Does every instance
of List 1-2 admit a proper solution of this form?

This asks for a proper total vector at a vertex of a zonotope.
Write $`p_i`$ for the all-low totals and $`b_i,a_{ij}`$ for the
positive vertex and edge gaps. The convex hull of the attainable
vectors is the Minkowski sum

```math
p+\sum_i[0,b_i]\mathbf e_i+
\sum_{ij\in E(G)}[0,a_{ij}](\mathbf e_i+\mathbf e_j).
```

A linear objective exposing a vertex has a nonzero coefficient
on every slot. We may perturb its vertex coefficients $`r_i`$
so their magnitudes are distinct while keeping the same vertex
exposed. On an edge the larger magnitude determines the sign of
$`r_i+r_j`$. Thus ordering by decreasing magnitude and using
the signs of $`r_i`$ gives precisely the rule above. Conversely,
any order and signs can be realized by choosing distinct
magnitudes in that order.

The rule suffices on all complete multipartite graphs, since the
maximizer in [Theorem 8](#complete-multipartite-graphs) uses
nonzero coefficients for all slots. The property also survives
adding a leaf $`w`$ at $`u`$. Absorb the two respective labels of
$`uw`$ into the two choices at $`u`$ in the old graph, adding the
low labels and the high labels. Use a signed order on the old
graph with this new list at $`u`$. Put $`w`$ last. The sign at
$`u`$ gives the correct label for $`uw`$ and either sign at $`w`$
leaves the total at $`u`$ unchanged. At least one sign avoids
equality. In particular the rule works on all forests.

### Cycles with arbitrary gaps

The rule also works on every cycle. We first prove that on a path
it can distinguish neighbors while avoiding the all-high total
at each endpoint. On a two-vertex path keep the edge low by
processing the first vertex with negative sign. The other
vertex can use either sign and both endpoints stay below their
all-high totals.

For a longer path, try an interior vertex as the first vertex.
Process each arm in order away from this root. At any vertex on
an arm, regard its own total and sign as given while considering
the rest of the arm. The arm excludes at most one pair of this
sign and total. For a single remaining edge, a negative
sign leaves two choices at the end. A positive sign forces the
end's vertex label low to avoid its all-high total, excluding
one total at the current vertex.

For the induction, the next vertex has two totals, one for each
sign, after computing the edge label to it. Its shorter arm
excludes at most one sign and total. For that sign, the two
possible labels on the edge from the current vertex give
distinct totals. Thus at most one sign at the current vertex
can place the next vertex at the excluded pair. Only in this
case does just one choice remain at the next vertex and forbid
one total at the current vertex.

Suppose every interior root fails with both signs. At each such
root the two arms then exclude opposite signs, at the actual
totals of the root for those signs. Consider consecutive interior
vertices $`i,j`$, with $`j`$ to the right of $`i`$. When
processing $`j`$ after $`i`$, the total at $`j`$ for a fixed
sign equals what it would achieve as root exactly when $`i`$
has the same sign. The only possible difference is the label
on $`ij`$. Thus the right arm at $`i`$ can exclude a sign only
if it is the sign excluded by the right arm at $`j`$. At the
rightmost interior vertex this sign is positive by the
single-edge case. The same argument gives a positive excluded
sign on the left throughout, contradicting opposite signs.
This proves the path claim.

On a cycle, start with a vertex at the largest all-high total
and give it positive sign. The remaining path has this vertex
as a neighbor of each endpoint. Use the path claim, with the
two chosen edge labels absorbed into the endpoint offsets.
The endpoint totals are strictly below their all-high totals,
which are at most the total of the first vertex. Together with
leaf addition this proves the rule on all pseudoforests.

**Finite check.** The rule succeeds on every connected graph
through six vertices with all-low totals independently in
$`\{0,1\}`$ and all gaps independently in $`\{1,2\}`$.
The all-low totals are arbitrary inputs, since the lower vertex
labels can absorb the lower edge labels. The counts by order
were as follows.

| Vertices | Instances |
| ---: | ---: |
| 2 | 32 |
| 3 | 768 |
| 4 | 36,864 |
| 5 | 3,162,112 |
| 6 | 565,706,752 |

To reproduce the check, generate connected graphs with `geng -qc n`.
Enumerate the two choices for each all-low total and each gap.
For each instance, branch on the next vertex $`i`$ and its sign.
Its current total is final with the negative sign. With the
positive sign add $`b_i`$ and the gaps to all its unprocessed
neighbors, adding each such edge gap at that neighbor too.
Prune a branch if the final total at $`i`$ equals that of a
processed neighbor. Stop as soon as one full order succeeds.

### Two forbidden totals can obstruct an extension

Imposing separate target restrictions on the last two vertices
of a signed order can make their completion impossible even when
their targets are distinct. Take an edge $`xy`$ of gap one, with
all-low totals $`0,-3`$ and vertex gaps $`1,3`$. Forbid $`2`$
at $`x`$ and $`-3`$ at $`y`$. If the sign at $`y`$ is negative,
the edge must be high to avoid $`-3`$. The rule then forces a
positive sign at $`x`$, giving it forbidden total $`2`$. If
the sign at $`y`$ is positive and that at $`x`$ is negative,
the endpoints tie at either edge label. If both are positive,
the edge is high and $`x`$ again has total $`2`$. The ordinary
choices can use the high edge and both low vertex labels, giving
$`1,-2`$. Thus this extension argument would need to control
the old endpoints that supply the targets.

## Computational checks

The experimental checks for [transfer sets][transfers] use
[`check_transfers.cpp`][check-transfers]. It runs the exact test on graphs
from [`geng`][nauty]. From the repo root run

```sh
mkdir -p build
clang++ -std=c++20 -O2 scripts/0003/check_transfers.cpp \
    -o build/check_transfers
geng -qc 3 | build/check_transfers 3 -2 -1 1
geng -qc 4 | build/check_transfers 3 -2 -1 1
geng -qc 5 | build/check_transfers 4 -2 -1 1
geng -qc 6 | build/check_transfers 8 -2 -1 1 | grep none | cut -d' ' -f1 |
    build/check_transfers 12 -2 -1 1
```

The arguments of `check_transfers` are $`K`$, the coordinate sum, and
twice the two thresholds. Each run prints the size of the remaining
set for each graph. The last command takes about ten minutes.

[transfers]: #a-sufficient-condition-using-transfers
[multipartite]: #complete-multipartite-graphs
[signed-orders]: #choosing-all-remaining-labels-at-a-vertex
[check-transfers]: ../../scripts/0003/check_transfers.cpp
[nauty]: https://pallini.di.uniroma1.it/
