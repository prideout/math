# Density and the 3-core

- [Overview](#overview)
- [A density bound for List 1-2](#a-density-bound-for-list-1-2)
- [Reducing to the 3-core](#reducing-to-the-3-core)
- [Five independent cycles](#five-independent-cycles)
- [Ten independent cycles](#ten-independent-cycles)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation. Numbers in brackets refer to the [references](references.md).

The [density argument](#a-density-bound-for-list-1-2) covers maximum average
degree below $`28/9`$. The [3-core argument][core] covers cliques and cubic
components with arbitrary additions of vertices having at most two earlier
neighbors. It also lets us verify the conjecture for [up to ten independent
cycles][ten].

## A density bound for List 1-2

**Theorem 3.** If every nonempty subgraph of $`G`$ has average degree
less than $`28/9`$, then $`P_G=P`$ has a nonzero squarefree coefficient.
In particular, the List 1-2 Conjecture holds for these graphs. This
includes all graphs of maximum average degree at most three.

Call a graph *good* if its polynomial has such a coefficient. This
property holds component by component. We work modulo three to certify
that certain integer coefficients or minors are nonzero. The final
application of the Nullstellensatz is over the reals.

### Proof sketch

Take a counterexample with the fewest vertices. Every proper induced
subgraph is good. The graph is connected with minimum degree at least two,
since a leaf can be removed by the deletion rule [8, Theorem 1]. Write

```math
w(U)=\sum_{i\in U}(\deg_G(i)-3).
```

1. We prove that $`w(U)\ge-1`$ on every connected set. If $`G[U]`$
   contains a cycle then $`w(U)\ge0`$. The difficult case is a tree
   with one edge leaving it at each vertex. We use a rank calculation on
   paths in the tree.
2. We exclude cycles of cubic vertices. The odd case needs a separate
   coefficient computation.
3. It follows that the vertices of degree two or three induce a forest.
   We count the ways its components can meet vertices of higher degree.
   This gives $`|V(G)|\le9w(V(G))`$, contradicting the density hypothesis.

### Connected sets of negative weight

We first rule out connected sets of weight at most $`-2`$, then connected
sets of weight $`-1`$ containing a cycle. In either step choose a minimal
such set $`U`$. All proper connected subsets have weight at least $`-1`$.

Delete vertices in $`U`$ of current degree at most two, always leaving
vertices outside $`U`$ in place. This process removes all of $`U`$. If
it got stuck with a nonempty set $`R`$ remaining, then $`w(R)`$ would be
at least the number of edges from $`R`$ to $`U\setminus R`$. Each
component of $`G[U\setminus R]`$ has weight at least $`-1`$ and meets
such an edge. This would give $`w(U)\ge0`$.

Suppose first that $`H=G[U]`$ contains a cycle. Use as *internal variables*
the vertex and edge variables of $`H`$. Put

```math
z_i=y_i+\sum_{e\in E(H):\,i\in e} x_e,\qquad i\in U.
```

Let $`b_i`$ count edges from $`i`$ to the outside. The top internal part
of the product of factors for edges touching $`U`$ is, up to sign,

```math
F(z)=\prod_{i\in U}z_i^{b_i}\prod_{ij\in E(H)}(z_i-z_j).
```

First regard the $`z_i`$ as indeterminates. In lexicographic order with
the earliest deleted vertices first, the exponent of $`z_i`$ in the
leading monomial is its degree at deletion, at most two. Its coefficient
is $`\pm1`$. So $`F`$ is nonzero in
$`\mathbb F_3[z_i:i\in U]/(z_i^3:i\in U)`$.

The substitution above maps this ring into the ring of internal variables
over $`\mathbb F_3`$ modulo their squares, since cubes of sums vanish.
It is injective. Any nonzero homogeneous element of the source can be
multiplied by a monomial to get a nonzero multiple of $`\prod_i z_i^2`$.
Just take the complement of any term. And the image of $`\prod_i z_i^2`$
is nonzero. Use every vertex variable and the edges of a connected spanning
subgraph with exactly one cycle. The coefficient is $`2^{|U|}`$ times
the number of orientations of this subgraph with indegree one everywhere.
There are two, one for each direction around the cycle, with all other
edges directed away from it.

Thus $`F`$ supplies a nonzero squarefree coefficient using only internal
variables. Combine it with one for $`G-U`$, setting the external edge
labels to zero. No term of lower internal degree can interfere.

The remaining case is a tree $`T=G[U]`$ with $`w(U)\le-2`$. It has at
least two vertices. Removing a leaf shows $`w(U)=-2`$ by minimality.
Each side of each edge then has weight $`-1`$. At $`i`$, summing over
the branches gives $`\deg_G(i)-3-\deg_T(i)=-2`$. Thus each vertex has
exactly one neighbor outside $`T`$. We next prove that this tree can
also be removed, completing both steps.

### A tree with one external edge per vertex

We prove that adding such an induced tree $`T`$ to a good graph preserves
goodness. Write $`n=|V(T)|`$, and let $`z_i`$ be the internal sums as
above. Denote the label of the external edge at $`i`$ by $`a_i`$, and the
sum at its outside endpoint by $`s_i`$. Several of those endpoints may
coincide. The factors for edges touching $`T`$ give

```math
\prod_i(z_i+a_i-s_i)
  \prod_{ij\in E(T)}(z_i-z_j+a_i-a_j).
```

There are $`2n-1`$ factors and just as many internal variables. Let
$`F=\prod_i z_i\prod_{ij}(z_i-z_j)`$ be their top internal part. If the
coefficient of the product of all internal variables is nonzero, we are
done as before.

Otherwise form a square matrix $`C`$. Its rows are indexed by the factors
of $`F`$, its columns by internal variables. Entry $`C_{fg}`$ is the
coefficient in $`F/f`$ of the product of all internal variables except
$`g`$, after substitution. We will show that $`C`$ has rank greater than
$`n`$.

It follows that a real linear combination of the columns kills the
$`n`$ vertex rows while leaving some edge row nonzero. Apply this
combination of coefficient extractions to the displayed product. Taking
internal degree $`2n-2`$ means exactly one factor supplies its external
part. Thus we get a nonzero linear form

```math
\sum_{ij\in E(T)} c_{ij}(a_i-a_j).
```

It is nonzero since edge differences on a tree are independent. The
remaining factors of $`P_G`$ contain no internal variables. Take just
one $`a_i`$ with nonzero coefficient and use no other external edge
labels. This extracts a nonzero multiple of $`P_{G-V(T)}`$. Since the
extraction was a linear combination of squarefree coefficient extractions,
at least one gives the desired coefficient.

### The rank calculation

Work over $`\mathbb F_3`$ and give the two parts of the tree signs
$`\chi_i=\pm1`$. Put $`s=\sum_i\chi_i`$. For a polynomial in the $`z_i`$,
extraction of a squarefree monomial after substitution is differentiation
along one direction per selected variable, followed by evaluation at zero.
A vertex variable gives $`\partial_i`$ and an edge variable gives
$`\partial_i+\partial_j`$. Thus the pairing of the original polynomial
with the product of the corresponding *plus* factors matches equal
exponent vectors $`\alpha`$ with multiplier $`\prod_i\alpha_i!`$.
Only exponents at most two survive.

In $`F`$ each surviving term has exponent one at a root and two elsewhere.
Direct each edge to the endpoint chosen from its factor. Then all edges
point away from the root. Moving the root across one edge reverses one
sign, so the coefficients are $`\chi_i`$ up to a common sign. In the plus
product all are one. The vanishing top coefficient forces $`s=0`$.

For $`C`$, the surviving terms have degree $`2n-2`$. Index them by
unordered pairs $`a,b`$, allowing $`a=b`$, subtracting one from exponent
two at each of $`a,b`$. Write $`p_f(a,b)`$ for the indicator that the
path from $`a`$ to $`b`$ contains the vertex or edge indexing $`f`$. A
one-vertex path has no edges.

- Omitting an edge factor splits the tree in two. We need one root in
  each part, precisely when the path crosses that edge.
- Omitting a vertex factor at $`i`$ allows two roots whose paths meet
  at $`i`$, including the cases $`i=a`$ or $`i=b`$. The path edges point
  toward $`i`$ and all off-path edges point away from the path.

These orientations are unique. The signed coefficients are
$`\chi_a\chi_b p_f(a,b)`$ up to a sign depending only on $`f`$. For
a missing edge use the root sign on each side. For a missing vertex
$`i`$, start with root $`a`$ and reverse the path from $`i`$ to $`b`$.
The plus coefficients are
$`p_g(a,b)`$. The factorial multipliers for distinct and coincident roots
have opposite signs modulo three. Thus up to row signs, $`C`$ is the
matrix on these path indicators of the bilinear form

```math
\langle p,q\rangle
 =\sum_{a<b}\chi_a\chi_b p(a,b)q(a,b)
  -\sum_a p(a,a)q(a,a).
```

The indicators span every function $`p_u(a,b)=u_a+u_b`$. Indeed, twice
the indicator of a vertex minus those of its incident edges counts its
occurrences as an endpoint. Write $`w_A(u)=\sum_{i\in A}\chi_i u_i`$
and $`w=w_{V(T)}`$. Using $`s=0`$ and $`3=0`$ gives

```math
\langle p_u,p_v\rangle=w(u)w(v).
```

Root the tree arbitrarily. For each edge $`e`$ let $`A`$ be the side
away from the root and $`s_A=\sum_{i\in A}\chi_i`$. Then

```math
\langle p_u,p_e\rangle
 =s_A\bigl(w(u)-2w_A(u)\bigr).
```

Call an edge active if $`s_A\ne0`$, and let $`k`$ count the active edges.
Every vertex touches at least one, since the sums on the branches at
$`i`$ add to $`-\chi_i\ne0`$. Thus $`2k\ge n`$.

The forms $`w`$ and $`w_A`$ for all rooted branches are independent.
Subtracting the child sums from a branch sum recovers the signed value at
its top vertex. Hence $`w`$ together with the $`k`$ active edge pairings
are independent as well. Choose $`k+1`$ endpoint functions dual to these
forms and adjoin the $`k`$ active path indicators. Their matrix is

```math
\begin{pmatrix}1&0&0\\ 0&0&I_k\\ 0&I_k&*\end{pmatrix}.
```

This gives rank at least $`2k+1>n`$ modulo three, hence also over the
reals, as required. $`\square`$

### Cycles of cubic vertices

Take a shortest cycle of cubic vertices. It has no chord, so each vertex
has one external edge. Use the same internal sums $`z_i`$ and the same
matrix $`C`$ as for the tree. Write $`n`$ for the cycle length and index
vertices cyclically. The top polynomial is now

```math
F=\prod_i z_i\prod_i(z_i-z_{i+1}).
```

Modulo three only the monomial with all exponents two contributes to the
top coefficient. It has coefficient $`1+(-1)^n`$ in $`F`$ and two in the
plus product, from the two directed cycles. Thus even cycles are done.

For odd $`n`$ let $`V_i`$ be the row for $`F/z_i`$. Let $`D_i`$ be the row
of the same coefficient extractions applied to $`\partial_i F`$. It
suffices that some $`D_i`$ is outside the real span of the $`V_j`$. As
in the tree proof, take a column combination annihilating the vertex
rows. The external part left over now has nonzero coefficient at $`a_i`$,
since that coefficient comes from differentiating in $`z_i`$.

The $`V_i`$ sum to zero over the integers. For each column, reflect the
cycle fixing its vertex or edge. This permutes the rows and changes the
sign of all $`n`$ differences. We show that adjoining the $`D_i`$ gives
rank at least $`n`$.

**Vertex rows.** The surviving exponents in $`F/z_i`$ modulo three are
all two except a one at $`a`$. The coefficient is zero if $`a=i`$, by
cancellation of the two directed cycles. Otherwise both arcs point from
$`a`$ to $`i`$, giving sign $`(-1)^{d(a,i)}`$ where $`d`$ is clockwise
distance. In the plus product, omitting an edge factor gives one for all
$`a`$, and omitting vertex factor $`j`$ gives $`1+\mathbf1_{a=j}`$.
The common factorial multiplier is $`2^{n-1}=1`$ modulo three. The signs
sum to zero, so $`V_i`$ vanishes on edge columns and its vertex entries
are the signs just computed, with a zero at $`i`$. Consecutive rows add
to differences of consecutive unit vectors. Their rank is $`n-1`$.

**Derivative rows.** These are divisible by three. In the pairing for
$`\partial_i F`$ a term of $`F`$ with exponents $`\alpha`$ carries the
factorial multiplier $`\prod_j\alpha_j!`$, including the factor from
differentiation. The term with all exponents two cancels. After division
by three, only terms with just one exponent three survive modulo three.
They have a source $`a`$ of exponent one, a sink $`b`$ of exponent three,
and sign $`(-1)^{d(a,b)}`$. The new multiplier is $`2^{n-1}=1`$.

Omit one edge column, leaving a path ordered $`0,\ldots,n-1`$ clockwise.
If $`i=a`$ the exponents after differentiation cannot match the plus
product, which has every vertex factor. If $`i=b`$ we get one path
orientation per source and the signs cancel. Otherwise there is one
orientation precisely when $`b`$ is strictly between $`a`$ and $`i`$.
For $`a<i`$ the sum of signs over intermediate sinks is $`-1`$ if the
distance is even, zero otherwise. For $`a>i`$ the sign reverses. Hence
the edge entry of $`D_i/3`$ modulo three is

```math
\left\lfloor\frac{n-1-i}{2}\right\rfloor
-\left\lfloor\frac i2\right\rfloor
=\frac{n-1}{2}-i.
```

Some entry is nonzero. This proves the required rank bound and excludes
the odd cycle too.

### Moving an exponent bound across a tree

For the count and for the next theorem we use the following rule.
Allow nonnegative integer bounds on the exponents of vertex variables.
All edge bounds stay at one. A *certificate* is a monomial with nonzero
coefficient within the bounds.

Let $`T`$ be an induced tree on $`k`$ vertices with vertex bounds one
and exactly $`k+1`$ edges to the outside. Suppose we can delete its
vertices successively at current degree at most two, keeping all outside
vertices in place. Choose distinct external edges $`f=ui`$, $`g=vj`$
with $`i,j\in T`$. If $`u`$ has positive bound, delete $`T`$, lowering
the bound at $`u`$ by one and raising that at $`v`$ by one. The two
changes cancel if $`u=v`$. Any certificate after this operation gives
one before it.

Indeed, take one derivative in each internal variable and also take

```math
\partial_{x_f}-\partial_{y_u}.
```

This last direction increments just the sum at $`i`$, since the changes
at $`u`$ cancel. These $`2k`$ directions act only on the $`2k`$ factors
touching $`T`$. The resulting scalar from these factors is nonzero
modulo three. In the pairing for the top internal part only exponents
all two survive.

- In $`F`$ the leading term in the given deletion order already has
  these exponents by total degree, with coefficient $`\pm1`$.
- The plus product uses every vertex and edge of $`T`$ with one extra
  vertex factor $`z_i`$. There is exactly one orientation giving the
  required exponents, away from $`i`$.

Set all external edge variables except $`x_g`$ to zero. The remaining
graph polynomial has $`y_v+x_g`$ in place of $`y_v`$. If necessary use
$`x_g`$ for one copy of $`y_v`$ in the certificate. The two summands
of our last derivative use at most one extra copy of $`y_u`$ and no
copy of $`x_g`$. This gives a nonzero linear combination of coefficient
extractions within the original bounds, proving the rule.

### Counting the remaining components

Call vertices of degree at least four *high*. The other vertices induce
a forest. Indeed, a cycle through a vertex of degree two among them
would have negative weight, and a cycle of cubic vertices was just
excluded. Each tree contains at most one vertex of degree two. Call it
*negative* if there is one, *neutral* otherwise.

A negative tree on $`k`$ vertices has $`k+1`$ external edges. It can
be deleted starting at its vertex of degree two and proceeding outward.
The bipartite multigraph of contacts between high vertices and negative
trees is a forest. A cycle, including two parallel edges, would let us
move a unit of exponent bound successively around it. This removes the
trees on the cycle and restores all other bounds, contradicting minimality.

For a high vertex $`u`$ let $`t_u`$ count the negative trees meeting it.
The connected set consisting of $`u`$ and those trees has weight at least
$`-1`$. Thus $`s_u=\deg(u)-2-t_u\ge0`$. Call $`u`$ *tight* if $`s_u=0`$.
Such a vertex has two remaining edges, each to another high vertex or
to a neutral tree.

No direct edge or neutral tree can account for two such incidences.
Otherwise join the high vertices involved, together with their negative
trees, by that edge or neutral tree. For distinct vertices with no
common negative tree, this gives a connected set of weight $`-2`$.
With one common tree it gives a cycle in a set of weight $`-1`$.
Two common trees were just ruled out. If the same tight vertex meets
a neutral tree twice, we again get a cycle at weight $`-1`$.

Let $`h`$ count high vertices, $`u`$ the number of them that are not
tight, $`a`$ the number of negative trees, and $`b`$ the number of
neutral trees plus the number of direct edges between high vertices.
Write $`D=\sum_{\rm high}(\deg(v)-3)`$ and $`W=w(V(G))=D-a`$. Counting
incidences, using $`D\ge h`$ and at least two contacts per negative tree,
gives

```math
u\le \sum_{\rm high}s_v
 \le D+h-2a\le 2W,\qquad b\ge2(h-u).
```

Each tree has two more external edges than its number of cubic vertices.
Thus $`3h+D`$, the sum of the high degrees, equals the number of cubic
vertices plus $`2a+2b`$. Counting all vertices gives

```math
|V(G)|=4h+W-2b\le4u+W\le9W.
```

This proves Theorem 3. $`\square`$

## Reducing to the 3-core

The *3-core* $`K`$ is what remains after repeatedly removing vertices of
degree at most two. It is the largest induced subgraph of minimum degree
at least three, possibly empty.

**Theorem 4.** A graph is good if each component of its 3-core is either
cubic or complete. This allows arbitrarily large cliques joined by trees
and also arbitrarily high degrees outside the core.

For example, start with disjoint copies of $`K_5`$ and the cube graph.
Join them by any number of internally disjoint paths of length at least
two with new internal vertices. We may then add vertices one at a time,
each with at most two neighbors already present. All these graphs have
the same 3-core. Earlier results cover subcubic graphs [8, Corollary 2]
and graphs with empty 3-core [11, Corollary 6].

### Two sufficient conditions

We prove the theorem with a more general hypothesis. Each component
$`C`$ on $`n`$ vertices of $`K`$ should satisfy at least one condition.

1. The ordinary graph polynomial $`\prod_{ij\in E(C)}(z_i-z_j)`$ has
   a monomial with all exponents at most two and coefficient nonzero
   modulo three.
2. There is a rooted spanning forest $`F`$ in $`C`$ for which the
   following monomial has nonzero coefficient in $`P_C`$. Isolated
   vertices count as one-vertex rooted trees.

```math
\prod_{e\in E(C)\setminus E(F)}x_e
 \prod_{v\text{ not a root of }F} y_v.
```

For example, if the forest edges form a matching, replace each matched
edge variable by the variable at one endpoint. The other endpoint is
its root. This is the case needed for cliques and for the finite check
below. The empty matching is allowed.

Suppose we have a smallest counterexample. Removing any set of vertices
outside $`K`$ leaves the same core. Removing some whole components of
$`K`$ as well leaves just the other components as core, since the original
deletion order still works on the remaining vertices outside $`K`$.
In particular we may assume minimum degree at least two.

**Components satisfying condition 1.** Set aside the core components
that fail condition 1. If any other core component remains, take the
vertex set $`U`$ of its connected component in the graph left over,
including the vertices outside the core that it can reach.

Use the top internal polynomial $`F`$ from the density proof. In the
deletion order on $`U\setminus K`$, first take the leading powers of
these variables. Their exponents are at most two and their coefficient
is, up to sign, the product of the ordinary graph polynomials of the
core components in $`U`$. Indeed, none of these core components has an
edge to a core component set aside. Apply condition 1 to each. Since
$`G[U]`$ is connected and contains a cycle, the injectivity argument
from the density proof supplies a squarefree certificate, and we can
remove $`U`$. This contradicts minimality.

**Vertices outside the core.** The same argument removes any cyclic
component outside $`K`$, keeping $`K`$ fixed. A remaining tree $`T`$ on
$`k`$ vertices with $`b`$ external edges has
$`k-1+b\le2k`$, by summing degrees at deletion. If $`b\le k`$ then
$`w(T)=b-k-2\le-2`$. Take a minimal connected subset of $`T`$ of
weight at most $`-2`$. As in the density proof it has one external
edge per vertex, so we can remove it. Hence $`b=k+1`$ for every tree.

### Keeping enough vertex variables

For each tree choose any two distinct external edges. Form a multigraph
on the core vertices by joining their outside endpoints with one edge
per tree. Loops are allowed. We want to direct each edge and use the
tree rule to transfer one unit of exponent bound along it.

Fix forests as in condition 2. In each rooted tree of these forests,
pair the odd-degree vertices of the multigraph by edge-disjoint paths
in the tree. If the number is odd, leave one vertex unpaired with
an edge-disjoint path to the root, possibly of length zero. To do
this work up from the leaves. Pair the unpaired ends arriving from
the children together with the current vertex if odd, passing at most
one end to the parent. At the root, pair the child ends first. Thus
if the root is odd and the total number is odd, the leftover is the
root itself.

Pair the leftover vertices globally. Add an artificial edge for each
pair, including the pairs within trees. Direct an Euler circuit in
each nontrivial connected component of this augmented multigraph.
Cut at the artificial edges, discarding them. This gives directed
trails and circuits on the original edges.

Process each trail or circuit in order. A trail starts at a vertex with
one more outgoing than incoming edge. It has its initial unit available
since no other trail starts there. Each later step passes on the unit
just received. A circuit in a component without artificial edges can
start anywhere. Thus the transfers are legal. Even-degree vertices
finish with bound one. Each pair of odd-degree vertices finishes with
bounds zero and two, in some order.

We can recover the coefficient from condition 2 with these new bounds.
Regard its extraction as differentiation followed by evaluation at zero.
When a nonroot $`u`$ now has bound zero, follow its path to its partner
$`v`$ of bound two, or to the root $`v`$ if $`u`$ was left unpaired
in its tree. In the latter case the root had even degree, so it has
bound one and its variable was unused.

On a path $`u=u_0,\ldots,u_l=v`$ we can replace the missing direction by

```math
\partial_{y_u}
=\sum_{j=1}^l(-1)^{j-1}\partial_{x_{u_{j-1}u_j}}
  +(-1)^l\partial_{y_v}.
```

Indeed $`P_C`$ depends only on the vertex sums, so differentiation in
an edge variable is the sum of the two endpoint directions. The paths
use disjoint sets of previously unused edge variables, and each final
vertex has a spare copy of its vertex variable. Expanding the
substitutions gives a nonzero linear combination of derivatives within
the new bounds. Hence some coefficient works. Undoing the transfers
proves the general assertion.

### Cliques

Let $`k=\lfloor n/2\rfloor`$. Take a matching $`M`$ of size $`k`$
and choose one endpoint of each edge. Use precisely the chosen vertex
variables and all edge variables outside $`M`$.
By the differentiation formula the coefficient pairs the Vandermonde
polynomial $`\prod_{i<j}(z_i-z_j)`$ with

```math
Q=\prod_{i\text{ chosen}}z_i
  \prod_{ij\notin M,\ i<j}(z_i+z_j).
```

The exponents in each Vandermonde term are a permutation of
$`0,\ldots,n-1`$, with coefficient the sign of the permutation up to a
fixed sign. In $`Q`$ regard each matched edge as forced toward its
chosen endpoint. An orientation with these indegrees is unique if it
exists. The vertex with indegree $`n-1`$ must receive every incident
edge, and we continue in descending order. Thus we sum the signs of
orders in which each chosen vertex precedes its partner.

Inspect consecutive pairs of positions $`(1,2),(3,4),\ldots`$. Swap the
first pair of occupants that are not partners. This preserves the order
conditions and reverses sign. Only the $`k!`$ orders of intact pairs
survive, with the unpaired vertex last if present. They all have the
same sign. Including the factorials gives the nonzero coefficient

```math
\pm k!\prod_{j=0}^{n-1}j!.
```

This proves condition 2.

### Cubic components

Suppose $`C`$ is connected and cubic and differs from $`K_4`$. It has
an even cycle. An endpoint of a longest path has three neighbors on
the path, two in positions of the same parity. Take a shortest even
cycle. Each chord joins positions of the same parity, since otherwise
there would be a shorter even cycle.

There is at most one chord. Two chords have disjoint endpoints by
cubicity. If they do not cross, replacing the two disjoint even arcs
by the chords gives a shorter even cycle. If they cross, the two ways
of using both chords and opposite arcs give even cycles. Their lengths
sum to the original length plus four, so one is shorter unless the
original length is four. Then the two chords give a whole $`K_4`$
component.

In the ordinary graph polynomial take the **lowest** available powers
at vertices off the cycle, in decreasing order of distance to it. This
directs each edge at such a vertex toward the later endpoint. Each
vertex off the cycle has a later neighbor, hence indegree at most two.
For the remaining factors on the cycle ask for exponent one everywhere.
If there is a chord, increase the exponent at one of its endpoints
$`p`$ to two. These exponents still give at most two in total, since
only vertices without a chord receive an edge from off the cycle.
The two cyclic orientations, with the chord
pointing to $`p`$ if present, have equal signs. Reversing the chord
allows one more orientation, with both arcs pointing to $`p`$. Its sign
is opposite since one even arc and the chord were reversed. The
coefficient is thus $`\pm2`$ or $`\pm1`$, proving condition 1 and
finishing the theorem. $`\square`$

## Five independent cycles

**Claim.** If $`G`$ is connected and $`m\le n+4`$, then $`P`$ has a
squarefree monomial with nonzero coefficient. Thus the two-element lists
can have arbitrary gaps. For comparison, Wu, Luo and Gao [10] treat
$`m=n`$ and $`m=n+1`$.

*Proof.* Give each variable an exponent bound, initially one. By the
deletion rule of Wong and Zhu [8, Theorem 1], we may remove a vertex of
bound $`j`$ by raising the bounds of $`j`$ of its remaining neighbors by
one and lowering the others by one. No bound may become negative. Edge
bounds stay at one. A nonzero coefficient within the new bounds then
gives one within the old bounds. We may always lower a bound voluntarily.

**Preliminary deletions.** A leaf can be removed by raising its neighbor.
On a cycle attached only at $`z`$, delete a neighbor of $`z`$ on the
cycle, lowering $`z`$ and raising the next vertex. Delete successive
leaves around the cycle, passing the increase forward until $`z`$ is
restored. This also works on a cycle alone. These operations preserve
connectivity and the bound on $`m-n`$, and a single vertex is trivial.

**Choosing two vertices.** We may therefore assume minimum degree at least
two and no such cycle. We need adjacent vertices $`v,w`$ with
$`\deg v\le3`$, $`\deg w\ge3`$ and $`H=G-\{v,w\}`$ connected.

- If $`G`$ is 2-connected with a vertex of degree two, take a degree-two
  vertex $`v`$ adjacent to a vertex $`w`$ of higher degree. Removing $`w`$
  leaves $`v`$ a leaf in a connected graph.
- If $`G`$ has a cut vertex, consider its end blocks, the maximal
  2-connected subgraphs attached at just one vertex. There are at least
  two, since minimum degree two rules out an end block consisting of a
  bridge. The cycle ranks $`|E|-|V|+1`$ of the blocks sum to
  $`m-n+1\le5`$. Some end block has rank at most two, hence exactly two
  by the preliminary deletions. In that block the degree excess over
  two sums to two. There are two vertices of degree three, since deleting
  a vertex of degree four would disconnect the block. At least two
  vertices have degree two since the graph is simple. After removing the
  attachment vertex both types remain in a connected graph. Choose an
  adjacent pair of different types there. Again $`G-w`$ is connected
  and $`v`$ is a leaf in it.
- In the remaining case $`G`$ is 2-connected with minimum degree at least
  three. The edge bound forces a vertex $`v`$ of degree three. Some
  neighbor $`w`$ is not a cut vertex of $`G-v`$. Indeed, if $`G-v`$ has
  a cut vertex, each end block contains a neighbor of $`v`$ away from its
  attachment, by 2-connectivity of $`G`$.

Delete $`v`$, raising $`w`$. Now delete $`w`$, raising two of its remaining
neighbors, a set $`A`$. Include all common neighbors of $`v,w`$ in $`A`$.
There are at most two. At each $`u\in H`$ the resulting bound is

```math
1-|N_G(u)\cap\{v,w\}|+2\mathbf1_{u\in A}.
```

Here $`N_G(u)`$ denotes the neighbors of $`u`$. We will choose $`A`$ so
that the support criterion of [2, Theorem 5.1] applies on $`H`$, changing
$`v`$ once if necessary.

**The count.** Take a nonempty set $`S`$ of $`s`$ edges of $`H`$, with
endpoint set $`U`$. Let $`i`$ count the single-edge components of $`(U,S)`$
and $`t`$ the other components. For $`X\subseteq V(H)`$ let $`p_X`$ count
the edges from $`X`$ to $`\{v,w\}`$. Put $`p=p_U`$, $`a=|A\cap U|`$ and
let $`b`$ count the edges of $`H`$ outside $`S`$ touching $`U`$.

The vertex variables in these factors have total bound $`|U|-p+2a`$.
An edge in $`S`$ occurs in the support exactly when it meets another
edge in $`S`$. So edge variables contribute $`s-i+b`$. The total must
be at least $`2s-1`$, or equivalently

```math
s-|U|+p+i\le 1+2a+b. \tag{1}
```

Put $`X=V(H)\setminus U`$, with $`j`$ components in $`H[X]`$. Contracting
these and the components of $`(U,S)`$ gives $`b\ge i+t+j-1`$. Counting
all edges of $`G`$ gives

```math
s-|U|+p+i
 = m-n+1-p_X+|X|-|E(H[X])|-b+i
 \le 6-p_X-t\le4+a-t,
```

since $`|X|-|E(H[X])|\le j`$ and $`p_X\ge 2-a`$.

- If $`t\ge1`$, (1) holds whenever $`a+b\ge2`$. If $`a<2`$ then
  $`X\ne\varnothing`$ and $`b\ge1`$. So failure requires $`a=0`$,
  $`b=1`$, $`i=0`$, $`j=t=1`$, and equality throughout the count.
  In particular **$`H[X]`$ is a tree** attached to the rest of $`H`$
  by one edge. Its only contacts with $`v,w`$ are the two edges from
  $`w`$ to $`A`$.
- If $`t=0`$, (1) asks for $`p\le1+2a+b`$. There are at most six edges
  from $`v,w`$ to $`H`$, since $`H`$ is connected. Hence $`p\le4+a`$.
  Also $`p\le2i+a`$ since only members of $`A`$ can be counted twice.
  If $`a=2`$, use $`b\ge i-1`$. Otherwise $`b\ge i`$. The only possible
  failure has $`i=b=2`$, $`a=0`$, $`p=4`$. Then **$`H`$ is a tree**
  with all six contacts present. Four distinct vertices outside $`A`$
  account for four contacts and form two disjoint edges.

**Avoiding the first failure.** If $`v,w`$ share a neighbor, neither
failure is possible. The mandatory increase there accounts for two
contacts instead of one. Otherwise root $`H`$ at any neighbor of $`v`$.
The trees $`H[X]`$ in the first failure lie on the far sides of bridges
from the root. Such vertex sets are nested or disjoint. Each contains
exactly two neighbors of $`w`$, so the forbidden pairs $`A`$ are identical
or disjoint. With three or more choices of neighbors we can avoid them.

If $`\deg w=3`$ there is just one pair $`A`$. A tree $`H[X]`$ as above
has three edges to its exterior in $`G`$, so the sum of $`\deg_G(u)-2`$
over $`u\in X`$ is one. There is a unique vertex $`z`$ of degree three
there. All others have degree two. Thus the two paths from $`w`$ into
$`X`$, followed through vertices of degree two, both end at $`z`$.
At least one starts at a degree-two neighbor $`v'`$. Use $`v'`$ in
place of $`v`$. Removing $`w`$ still leaves a connected graph with
$`v'`$ a leaf. A second failure would force the third path from $`w`$,
through the original $`v`$, to end at $`z`$ too. Then $`G`$ consists of
three paths between $`w,z`$, whereas failure required $`m=n+4`$.

**Avoiding the matching failure.** If minimum degree is at least three,
the four matching vertices would need total degree at least twelve.
Their two edges and four contacts contribute eight. The two other edges
touching them contribute at most three since one goes to $`X`$. Thus we
need only consider $`\deg v=2`$, $`\deg w=6`$. There are ten pairs $`A`$
among the five remaining neighbors of $`w`$, of which at most two are
forbidden by the first failure.

The six contacts in $`H`$ induce a forest. If the sole remaining neighbor
of $`v`$ has degree $`d`$ in this forest, at most $`d(5-d)\le6`$ matchings
of size two cover it. Each such matching rules out just one pair $`A`$,
the two unused vertices. Thus some choice avoids both failures. This
proves (1) for every $`S`$ and finishes the proof. $`\square`$

For $`m=n+5`$ the two deletions leave total vertex bound
$`|E(H)|-2`$, one short even on the full product. In $`K_5`$ every
adjacent pair has three common neighbors. The 3-core argument offers
a way past both problems.

## Ten independent cycles

**Theorem 5** (computer-assisted). Every graph in which each component
of the 3-core has cycle rank at most ten is good. In particular the
List 1-2 Conjecture holds for every connected graph with $`m\le n+9`$.

The cycle rank of a connected graph is $`m-n+1`$, the number of edges
outside a spanning tree. It cannot increase on taking a connected
subgraph, since a spanning tree of that subgraph extends to one of the
whole graph.

Let $`C`$ be a connected 3-core component with $`n`$ vertices and
$`m\le n+9`$ edges. Since $`3n\le2m`$, we have $`4\le n\le18`$. The
maximum degree is at most $`2m-3(n-1)\le21-n`$. These bounds make the
check finite, even though the original graph can be arbitrarily large.

For every such $`C`$ the [checker][check12] found a matching satisfying
[condition 2](#two-sufficient-conditions). It tries a greedy matching
first, then searches matchings recursively as needed. It takes the
smaller numbered endpoint of each matched edge as the nonroot.

For the coefficient, index rows by differences $`s_u-s_v`$ with
$`u<v`$, and columns by the variables in the proposed monomial.
An entry is the coefficient of that variable in that difference.
The permanent of this square matrix is exactly the desired coefficient.
It is computed modulo $`2^{64}`$ by expansion along a column, caching
results for the remaining row sets. Only a nonzero residue is accepted.
The check used 8,639,271 coefficients on 8,323,927 graphs. This proves
the claim by the reduction to the 3-core. $`\square`$

### Reproducing the check

Use `geng` from [nauty][nauty] to generate the connected simple graphs
once each up to isomorphism. From the repo root run

```sh
mkdir -p build
clang++ -std=c++20 -O3 scripts/0003/check_list12.cpp -o build/check_list12
set -o pipefail
for n in {4..18}; do
    geng -qcd3D$((21-n)) "$n" "0:$((n+9))" | build/check_list12 || break
done
```

All fifteen runs should report zero failures. The graph counts are

| $`n`$ | Graphs | $`n`$ | Graphs | $`n`$ | Graphs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | 9 | 13,626 | 14 | 2,142,214 |
| 5 | 3 | 10 | 87,518 | 15 | 1,752,357 |
| 6 | 19 | 11 | 358,595 | 16 | 926,407 |
| 7 | 132 | 12 | 967,918 | 17 | 284,331 |
| 8 | 1,455 | 13 | 1,748,050 | 18 | 41,301 |

Add `--show` to the checker to print each graph, its matching bitmask
in graph6 edge order and the coefficient residue. For example, the
complete graph on five vertices gives 576, in agreement with the
[clique formula](#cliques).

**Next question.** Does every connected graph of minimum degree at
least three have a certificate of the rooted forest form? A positive
answer would imply List 1-2 without a cycle bound. A negative answer
would only rule out this particular route.

[core]: #reducing-to-the-3-core
[ten]: #ten-independent-cycles
[check12]: ../../scripts/0003/check_list12.cpp
[nauty]: https://pallini.di.uniroma1.it/
