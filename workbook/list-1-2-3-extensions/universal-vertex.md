# Cones and universal vertices

- [Overview](#overview)
- [Adding a universal vertex](#adding-a-universal-vertex)
- [An exact parity criterion for a universal vertex](#an-exact-parity-criterion-for-a-universal-vertex)
- [A universal vertex over a 4-regular graph](#a-universal-vertex-over-a-4-regular-graph)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation.

We can [add a universal vertex][cone] to **any 2-degenerate graph**, even one
with several components. This uses a [parity
test](#a-ring-for-the-parity-test). An [exact criterion for that
test][cone-test] lets us do the same when the 3-core has cubic components
other than $`K_4`$. These graphs can also be joined at single vertices.

For a [4-regular base][cone-four] we have a different test. It works if the
number of Eulerian orientations is two modulo four, or if there are two
specified vertices such that an odd number of orientations have these as
source and sink and balance the rest. With enough independent choices on
cycles, we also have a test using [two odd indegrees](#two-odd-indegrees).

**Builds on** the test with [any set of odd
positions](coefficient-tests.md#an-arbitrary-set-of-odd-positions) and the
[parity question][parity].

## Adding a universal vertex

**Theorem 24.** Let $`H`$ be 2-degenerate. Add a new vertex $`h`$
adjacent to every vertex of $`H`$. The resulting graph $`G`$ has a
nonzero squarefree coefficient in $`P_G`$, so List 1-2 holds for
arbitrary real lists.

Thus we allow an ordering with **at most** three earlier neighbors
provided the first vertex sees all the others. A graph is 2-degenerate
if it admits an ordering with at most two earlier neighbors at each
vertex. For example, one can start with any simple graph, subdivide
every edge once and then add the universal vertex.

### A ring for the parity test

For any graph use the ring over $`\mathbb F_2`$ with the edge
variables $`x_e`$ and vertex variables $`w_i`$ subject to

```math
x_e^2=0,\qquad w_i^2=e_2(X_i),
```

where $`X_i`$ lists the incident edge variables. In particular
$`w_i^4=0`$. The squarefree products of the $`w_i`$ form a basis
over the edge ring, by successive division by monic polynomials.
It suffices that $`D_G(w)`$ be nonzero in this ring. Indeed its
coefficients in that basis are precisely the expressions in the
[test with an arbitrary set of odd positions][shift].

Use $`t_i`$ for the edge variable on $`hi`$. Put

```math
\ell_i=\sum_{e\in E(H):\,e\ni i}x_e,\qquad
q_i=e_2(X_i\setminus\{t_i\}),\qquad
r_i=q_i+t_i\ell_i,\qquad q=e_2(t).
```

Change variables to $`u_i=w_i+w_h`$ for $`i\in V(H)`$, keeping
$`w_h`$. This is invertible, with $`u_i^2=r_i+q`$ and $`w_h^2=q`$.
In these variables

```math
D_G(w)=\left(\prod_{i\in V(H)}u_i\right)D_H(u).
```

The point is to use each $`t_i`$ to recognize the term $`t_i\ell_i`$.
The extra $`q`$ is the same at all vertices and its square vanishes.

### A connected base

Suppose first that $`H`$ is connected, with vertex set $`V`$ of
size $`n`$. Order its vertices with at most two earlier neighbors
at each. Let $`d_i`$ be the numbers of earlier neighbors. In the
last display $`u^{\mathbf1+d}`$ occurs with coefficient one, by
taking leading powers in reverse order. Let $`U`$ be the set of
odd positions in $`\mathbf1+d`$, and $`k`$ the number of vertices
with $`d_i\ge1`$. In particular $`k\le n-1`$.

Write $`c_S`$ for the coefficient at $`\mathbf1_U+2\mathbf1_S`$
before imposing the square relations. The coefficient of
$`\prod_{i\in U}u_i`$ after reduction is $`F+qJ`$, where

```math
F=\sum_{|S|=k}c_S r_S,\qquad
J=\sum_{|R|=k-1} b_R r_R,\qquad
b_R=\sum_{i\notin R}c_{R\cup\{i\}}.
```

Subscripts on products such as $`r_S`$ or $`\ell_S`$ mean to
multiply the indicated entries. We have $`F\ne0`$. Indeed the
only relation among the $`\ell_i`$ is their total sum, since
coefficients in a relation must agree along each edge. Independent
linear forms have nonzero product in the edge ring, since in
characteristic two any change of linear coordinates preserves
the square-zero relations. Thus $`[t_S]F=c_S\ell_S`$ is nonzero
for the leading term above.

Suppose $`F+qJ=0`$. At degree $`k+1`$ in $`t`$ we have, for every
$`T`$ of that size,

```math
\sum_{R\subseteq T,\,|R|=k-1} b_R\ell_R=0.
```

If $`k\le n-2`$, the forms at $`T`$ are independent, so their
distinct squarefree products are independent too. This gives
$`J=0`$, a contradiction. In particular the proof is finished if
we can start the order with two nonadjacent vertices.

### Detecting a cancellation on three paths

It remains to consider $`k=n-1`$. Put $`a_i=c_{V\setminus\{i\}}`$.
Then $`b_{V\setminus\{j,l\}}=a_j+a_l`$, so the $`a_i`$ cannot all
be equal. In fact at the first two vertices of the order they are
one and zero respectively. The first is the leading term. The
second would have exponent zero there, whereas the polynomial
contains every $`u_i`$ as a factor.

Let $`L`$ be the span of the $`\ell_i`$ in the space of internal
edge variables. Write $`\bar q_i`$ for $`q_i`$ modulo the ideal
generated by $`L`$. For every triple of distinct vertices we claim

```math
(a_j+a_l)\bar q_i+(a_i+a_l)\bar q_j+(a_i+a_j)\bar q_l=0.
```

Indeed take the coefficient of $`t_{V\setminus\{i\}}`$ in
$`F+qJ`$. Use the $`\ell_v`$ with $`v\ne i`$ as the first
coordinates of a linear basis, completing it arbitrarily.
Keep just the terms using $`n-3`$ of these first coordinates
and two of the others. The contribution of $`F`$ disappears.
In $`qJ`$ we used two $`t`$'s from $`q`$, so exactly one factor
of $`r_R`$ supplied an internal quadratic. To obtain the product
$`\ell_{V\setminus\{i,j,l\}}`$ this quadratic must be at $`i,j`$
or $`l`$. The coefficient on the remaining two coordinates is
precisely the claimed identity.

Suppose there are three internally disjoint paths between $`s,t`$.
Form two cycles, each using the first path and one other. Substitute
for every internal edge variable the sum of a square-zero variable
$`X`$ if it lies on the first cycle and a square-zero variable $`Y`$
if it lies on the second. Each $`\ell_i`$ goes to zero. The
coefficient of $`XY`$ in $`q_i`$ is the parity of the number of
incident edges common to the two cycles. Indeed the total number
of ordered choices of one incident edge from each cycle is even,
and we exclude equal choices. Thus just $`s,t`$ give coefficient
one.

Using a triple containing both $`s,t`$ gives $`a_s=a_t`$.
Using a triple containing just one shows that all other vertices
have the same value as each other. Consequently $`\{s,t\}`$ must
be an entire class of the two values of $`a`$. Two different
endpoint pairs are impossible. They would be complementary pairs
on four vertices, all of degree at least three, contrary to
2-degeneracy.

### Choosing the order

If there is a unique such pair $`s,t`$, we can start the order with
$`s,t`$. Take a maximal collection of internally disjoint paths
between them. Their union has no extra chord, and each remaining
component attaches at just one vertex. Indeed a chord or a path
through a remaining component between two distinct vertices of the
union would give a third path between those vertices, since any
two vertices of the union lie on a common cycle. This either gives
a new endpoint pair or enlarges our collection.

After $`s,t`$, order the path interiors successively along each
path. The remaining pieces, each including its attachment vertex,
have no such triple of paths. They can be ordered starting at that
vertex as described below. Now if $`s,t`$ are nonadjacent we have
two initial zeros. Otherwise $`a_s=1`$ and $`a_t=0`$, contradicting
the three-path calculation.

In a connected graph with no such triple of paths the blocks are
bridges or cycles. Indeed any chord or path outside a cycle between
two of its vertices would give three paths. Starting at any vertex,
we can visit the blocks outwards, walking around each cycle from
its attachment vertex. This also lets us prescribe a first edge.
If there are two blocks meeting at a vertex, start instead with
one neighbor from each block, then their common vertex. Continue
around those blocks and then outwards as before. The two initial
vertices are nonadjacent. A single cycle of length at least four
also allows two nonadjacent vertices first.

A single vertex has $`k=0`$. For a single edge the equation at
degree $`k+1`$ gives $`a_1+a_2=0`$. For a triangle it gives
$`\sum_i a_i\ell_i=0`$, so again all entries must be equal.
Both contradict the first two entries computed above. Thus in
every connected case we have found $`U`$ with both $`F\ne0`$ and
$`F+qJ\ne0`$.

### Components sharing the universal vertex

Choose such a coefficient separately for each component $`C`$ of
$`H`$, with notation $`F_C,J_C,k_C`$. Use the union of the chosen
odd positions. In the whole graph the coefficient becomes

```math
\prod_C F_C+q\sum_C J_C\prod_{B\ne C}F_B,
```

since $`q^2=0`$. Keep just degree $`2k_C`$ in the labels of each
component, counting its edges to $`h`$ as its own. In the summand
indexed by $`C`$, this replaces $`q`$ by $`q_C=e_2(t_i:i\in C)`$.
On each component choose a binary linear functional taking value
one on $`F_C`$ and zero on $`q_C J_C`$. This is possible since
$`F_C`$ is nonzero and differs from $`q_C J_C`$. Their tensor
product takes value one on the retained part. This proves the
theorem. $`\square`$

## An exact parity criterion for a universal vertex

By a *cone* over $`H`$ we mean the graph $`G`$ obtained by adding
one vertex $`h`$ adjacent to every vertex of $`H`$.

**Theorem 29.** For a cone the following are equivalent.

1. $`D_G(w)`$ is nonzero in the [ring of Theorem 24][cone].
2. $`D_H`$ has a monomial with odd coefficient and all exponents
   at most two.

These conditions imply List 1-2 for arbitrary real lists. In
particular we can take **any graph whose 3-core has only cubic
components other than $`K_4`$** as the base $`H`$. We may also start
with any graph passing test 1 and attach any number of cones
satisfying 2, identifying the new apex each time with any one
existing vertex.

The proof uses two kinds of independence. A subdivision of $`K_4`$
with one additional path will give four independent edge variables
after all the incident sums are set to zero. This will give
independence of the products of the squares of the differences
$`w_i+w_h`$.

### Joining graphs at one vertex

In the ring test we may also specify a vertex $`v`$ and try a
second calculation, setting $`w_v=0`$ and **omitting** its square
relation. All edges at $`v`$ still enter the square relations at
their other ends. Call this the test at $`v`$.

Suppose $`A,B`$ meet just at $`v`$ and both pass the ordinary ring
test. If $`B`$ passes the test at $`v`$ as well, then $`A\cup B`$
passes the ordinary test. If both pass the test at $`v`$, their
union does too, by taking a product in disjoint variables.

To see the first assertion, use $`u_i=w_i+w_v`$ for $`i\ne v`$,
keeping $`w_v`$. Write $`q_A,q_B`$ for the sums of pairs of incident
edges at $`v`$ taken in $`A,B`$ separately. In either graph write
$`q_i`$ for the pair sum at $`i\ne v`$. The graph polynomials in
the new coordinates involve only the $`u_i`$. Reduce them with
$`u_i^2=q_i+t`$ for a common parameter $`t`$ with $`t^2=0`$. Write
the resulting expressions as

```math
A_0+tA_1,\qquad B_0+tB_1.
```

The tests at $`v`$ use $`t=0`$. The separate ordinary tests use
$`q_A,q_B`$ respectively. In the union use the product with
$`t=q_A+q_B+\ell_A\ell_B`$, where $`\ell_A,\ell_B`$ are the sums
of the incident edges at $`v`$ on the two sides.

Count both edge variables and $`u_i`$ with degree one. Keep the
part of degrees $`|E(A)|,|E(B)|`$ in the two groups of variables.
Since $`A_1,B_1`$ are each two degrees short in their own group,
this part is

```math
(A_0+q_A A_1)B_0+A_0(q_B B_1).
```

On the $`B`$ variables take a binary linear functional giving one
on $`B_0`$ and zero on $`q_B B_1`$. It exists because $`B_0`$ and
$`B_0+q_B B_1`$ are both nonzero. We obtain the ordinary test on
$`A`$, proving the assertion.

### What needs to survive on the base

For the cone, use $`v=h`$ in this change of coordinates. The
polynomial becomes

```math
\left(\prod_{i\in V(H)}u_i\right)D_H(u).
```

Every $`u_i^4`$ vanishes, so condition 2 is necessary. We show
that under condition 2 the cone passes both the ordinary test and
the test at $`h`$. By the joining argument we can work with one
connected component of $`H`$ at a time. For a 2-degenerate
component [Theorem 24][cone] already proves both assertions, by
showing that $`F+qJ`$ and $`F`$ there are nonzero.

Suppose then that $`H`$ is connected and contains a subgraph of
minimum degree at least three. It cannot contain $`K_4`$, since the
Vandermonde determinant on four vertices vanishes modulo the cubes
of the variables. Write $`V=V(H)`$ and $`n=|V|`$. Use the notation
of Theorem 24. Thus $`t_i`$ is the edge from $`h`$ to $`i`$,
$`\ell_i,q_i`$ use the edges of $`H`$ alone, and

```math
r_i=q_i+t_i\ell_i,\qquad q=e_2(t).
```

We will prove

```math
\prod_{i\in V} r_i\ne 0,\qquad
\prod_{i\in V}(r_i+q)\ne 0. \tag{14}
```

In either test these are the products of all the $`u_i^2`$.
Since the squares themselves square to zero, all their subproducts
are independent, by multiplying a homogeneous relation by the
product for the complement of a chosen term. The squarefree
$`u`$-monomials already form a basis over the edge ring. Thus all
monomials in the $`u_i`$ of exponents at most three are independent
over $`\mathbb F_2`$. This will prove sufficiency.

### Four variables on cycles

Set all $`\ell_i`$ to zero, writing $`\bar q_i`$ for the resulting
quadratics. We claim that there are three distinct vertices
$`i,j,k`$ with

```math
\bar q_i\bar q_j+\bar q_i\bar q_k+\bar q_j\bar q_k\ne0. \tag{15}
```

We can prove this by giving the edges linear forms in four
square-zero variables $`X,Y,Z,W`$, with sum zero at every vertex.
Unused edges get zero. In particular a variable can be added on
all edges of any cycle. At a vertex with three edge values
$`a,b,a+b`$ and all other values zero, the quadratic is $`ab`$.

Take a connected subgraph $`L`$ of minimum degree at least three.
If it has a cut vertex, take two end blocks. Each contains a
subdivision of $`K_4`$. If it has no cut vertex, $`L`$ itself
contains such a subdivision.

Here is the elementary fact used in both cases. A 2-connected
graph with an edge $`ab`$ and all vertices outside $`a,b`$ of
degree at least three contains a subdivision of $`K_4`$. If it
has a separating pair, take a component of the deletion avoiding
both $`a,b`$, possible since they are adjacent. Restore the pair
and join it by an edge. This smaller graph is still 2-connected,
since excursions outside it can be replaced by that edge. Induct,
using the pair as the new $`a,b`$. An added edge can be replaced
by a path through another component. Otherwise the graph is
3-connected, since a triangle cannot meet the degree requirement.
Take a cycle avoiding one vertex and use three paths from that
vertex to the cycle, disjoint except at their start, by Menger's
theorem. This gives the subdivision. An end block of $`L`$ cannot
be a bridge and we take its specified edge through its attachment.

In the case of two end blocks, take three internally disjoint
paths between two branch vertices in each subdivision, avoiding
the attachment as an endpoint. On the first three paths use
$`X,Y,X+Y`$, and on the other three use $`Z,W,Z+W`$. Only the
two endpoint pairs have nonzero quadratics, respectively $`XY`$
and $`ZW`$. Even at a shared attachment there is no cross term
since each sum there is zero. Take one endpoint from each pair
and any vertex outside both pairs. This gives (15).

Now suppose $`L`$ is 2-connected. In the subdivision some branch
path $`ab`$ has an internal vertex $`i`$ since $`K_4`$ is absent.
There is an extra path from $`i`$ to another vertex $`y`$ of the
subdivision with no internal vertex on it. Indeed take a third
edge at $`i`$ and use connectivity after deleting $`i`$. Choose
$`j`$ from $`a,b`$ and $`k`$ from the other two branch vertices
so that the branch path $`jk`$, including its ends, misses $`y`$.
At least one of these four paths works.

On the triangle of branch paths avoiding $`k`$ put $`X,Y,Z`$ in
order, with $`X`$ on $`ab`$. On each branch path going to $`k`$
put the sum of the two values at its other end. Add $`W`$ along
the extra path and along a simple return path in the subdivision.
Now $`\bar q_i=XW`$, and $`\bar q_k`$ modulo $`W`$ is
$`XY+XZ+YZ`$. So their product is $`XYZW`$. The product
$`\bar q_i\bar q_j`$ vanishes since one edge at $`j`$ carries $`X`$
or $`X+W`$. Also $`\bar q_j\bar q_k=0`$, since both quadratics
have the common factor carried along $`jk`$. This proves (15).

### Recovering the two products

Use $`i,j,k`$ from (15), with $`\bar q_i\ne0`$ after renaming.
Complete the independent $`\ell_s`$ for $`s\ne i`$ to a linear
basis of the internal edge variables. As in Theorem 24 this
change of variables preserves the square-zero ring. Write
$`t_S,\ell_S`$ for products indexed by $`S`$.

In the first product of (14) the coefficient of
$`t_{V\setminus\{i\}}`$ is $`\ell_{V\setminus\{i\}}q_i`$, nonzero
by the choice of $`i`$. For the second product expand as

```math
\prod_s r_s + q\sum_l\prod_{s\ne l} r_s.
```

Again take the coefficient of $`t_{V\setminus\{i\}}`$. In it take
the coefficient of exactly $`\ell_{V\setminus\{i,j,k\}}`$ in the
first $`n-1`$ basis variables. The first product has too many such
variables. In the second term we must take $`t_j t_k`$ from $`q`$.
The omitted index $`l`$ can be any of $`i,j,k`$, leaving the other
two to supply their quadratics modulo the incident sums. This
gives exactly (15), proving (14) and the equivalence.

### Cubic components of the core

In a connected cubic graph other than $`K_4`$ take a theta with
as few vertices as possible. One exists by the subdivision
argument above. It is induced. A chord of one path shortens it,
and an edge between interiors of different paths gives a
subdivision of $`K_4`$. Deleting the interior of any subdivided
branch path would give a smaller theta, and there must be such
a path.

Direct two paths of the theta one way and the third back. Order
the remaining vertices by increasing distance from the theta,
putting the theta first, and direct every remaining edge toward
the earlier end. Every vertex has an outgoing edge, so every
indegree is at most two. Another orientation with these indegrees
is obtained by reversing a balanced set of directed edges. Such
a set splits into directed cycles, so it lies in the theta. The
only choices are the empty set and either of its two directed
cycles. Thus the coefficient is odd.

Use these monomials on the core and take leading powers at the
vertices deleted on the way to the core, in deletion order.
Each leading power is at most two and preserves oddness. This
proves the stated special case. $`\square`$

## A universal vertex over a 4-regular graph

Let $`H`$ be connected and 4-regular on $`n`$ vertices. Write
$`\epsilon`$ for the parity of **half** the number of Eulerian
orientations. These have indegree two everywhere and occur in
reversal pairs. For distinct $`i,j`$ let $`B_{ij}`$ be the parity
of the number of orientations having indegree zero at $`i`$,
four at $`j`$ and two elsewhere. Put $`B_{ii}=0`$. Reversal
makes $`B`$ symmetric.

**Theorem 63.** If $`\epsilon=1`$ or $`B\ne0`$, the cone over
$`H`$ has a nonzero squarefree coefficient. The minimum valuation
at two among such coefficients is exactly $`n+1`$.

The test of Theorem 29 always fails here. The only chance for
exponents at most two on $`H`$ is the Eulerian count, which is
even. We will divide by one more factor of two and use quadratic
forms on the cycle space to distinguish the surviving terms.

For instance $`K_{4,4}`$ has 90 Eulerian orientations. In a
four-by-four matrix of zeros and ones with all row and column
sums two, choose the first row in six ways. According as the
second row is complementary, meets it once or agrees, the last
two rows have six, two or one completions. This gives
$`6(6+4\cdot2+1)`$. There are arbitrarily large examples. Take
two disjoint bases with $`\epsilon=1`$, delete one edge of each
and match the two pairs of ends across. In an Eulerian orientation
the two new edges point opposite ways across the cut. For either
choice each side has half its former count, since restoring its
deleted edge forces the direction. Thus $`\epsilon`$ stays one.

### The first possible valuation

Let $`s_i`$ be the sum of the slots at $`i`$, including its vertex
variable, and $`h`$ the analogous sum at the apex. Put
$`w_i=s_i-h`$. Up to sign the polynomial to be tested is

```math
\left(\prod_i w_i\right)D_H(w).
```

Work first over the integers with the square of every slot zero.
The power $`w_i^a`$ gives $`a!`$ times the elementary symmetric
polynomial on its signed slots. The exponents are one plus the
indegrees on $`H`$, hence between one and five with sum $`3n`$.
For exponents one through five the valuations of the factorials
are $`0,1,1,3,3`$. Thus the least possible total is $`n`$, only
for all threes. The only way to get $`n+1`$ is to replace two
threes by one and five. Indeed the excess is twice the number
of fours and fives minus the number of ones, and the number
of ones is at most the number of fours and fives.

The coefficient at all threes is even. Its half has parity
$`\epsilon`$, since reversal preserves the sign on $`2n`$ edges.
Divide the full polynomial in the slots by $`2^{n+1}`$ and work
modulo two. Every surviving exponent is odd. For a list $`X`$ of
variables with square zero,
$`e_{2k+1}(X)=e_1(X)e_{2k}(X)`$ in characteristic two. Hence
we can factor out $`\prod_i w_i`$. The remaining factor can be
evaluated with $`w_i=0`$ for every $`i`$. Indeed these forms
together with $`h`$ may replace the vertex variables in a linear
basis, and in characteristic two this preserves the square
relations. Multiplication by $`\prod_i w_i`$ is injective on the
ring in the remaining variables.

There is a caution about the [set][parity] $`W`$. Can we always
attain the minimum valuation with an **odd** ordinary graph
polynomial coefficient? On the cone over $`K_{4,4}`$ we have
$`B=0`$. With both exceptions in one part there are six
completions, choosing two of the four opposite vertices for
one of the remaining rows. With exceptions in different parts
the remaining three-by-three matrix is a permutation matrix
or its complement. Again there are six. Thus in the difference
coordinates only the all-threes term attains the minimum.
In the original vertex coordinates the minimum remains nine.
Use the divided monomials $`z^\alpha/\alpha!`$ as in the
[binary calculation][parity]. Expanding each divided cube of
a difference transfers zero, one, two or three units to the
apex. Their multinomial coefficient is odd just when there is
no binary carry. There are nine choices of location for each
of the two bits, giving 81 vectors. Each has total binary digit
sum 16, so its factorial has valuation $`24-16=8`$. Every
ordinary coefficient at this minimum is therefore even.

### The quadratic forms

For a quadratic $`q`$ in this ring let $`\Gamma(q)`$ be the
sum of products of unordered pairs of its distinct monomials.
Then $`\Gamma(q+q')=\Gamma(q)+qq'+\Gamma(q')`$ and
$`\Gamma(uv)=0`$ for linear forms $`u,v`$. For the latter,
on four distinct variables each assignment of two to $`u`$
and two to $`v`$ occurs twice. Thus $`\Gamma`$ commutes with
linear substitutions. We have $`\Gamma(e_2(X))=e_4(X)`$
since four objects have three pairings.

Use $`X_i`$ for the internal edge variables incident to $`i`$
and $`a_i`$ for its edge to the apex. Write

```math
\ell_i=e_1(X_i),\quad q_i=e_2(X_i),\quad
b_i=a_i+h,\quad c_i=\ell_i+h,\quad
p_i=q_i+b_i c_i,\quad A=e_2(b)+n h\sum_i b_i.
```

The pair sum on the slots of $`w_i`$, after setting all
$`w_i=0`$, is $`p_i+A`$. Indeed the pair sum on the slots of
$`s_i`$ becomes $`q_i+a_i\ell_i+h(a_i+\ell_i)`$. At the apex
it becomes $`e_2(a)+h\sum a_i=A`$. Their cross term is
$`s_i h=h^2=0`$ and the common slot cancels.

Write $`p_S=\prod_{i\in S}p_i`$, likewise for other families,
and use a bar for complement in $`V=V(H)`$. Put

```math
P(p)=\epsilon p_V+\sum_{i\ne j} B_{ij}
             \Gamma(p_j)p_{\overline{\{i,j\}}}.
```

By the valuation calculation we must prove $`P(p+A)\ne0`$,
adding the same quadratic to every entry. Put
$`d_i=\epsilon+\sum_j B_{ij}`$. Expansion gives

```math
\begin{aligned}
P(p+A)&=P(p)+A J(p),\\ {}
J(p)&=\sum_i d_i p_{\overline{\{i\}}}
 +\sum_{i,j,k\ \mathrm{distinct}} B_{ij}
       \Gamma(p_j)p_{\overline{\{i,j,k\}}}.
\end{aligned}
```

Indeed $`A^2=0`$ and all terms involving $`\Gamma(A)`$ cancel
on interchanging $`i,j`$.

### Relations on the cycle space

Write $`Q_i`$ for $`q_i`$ with all the $`\ell_j`$ set to zero.
These are alternating forms on the binary cycle space, the edge
vectors with even degree everywhere. The four incident entries
have sum zero, so $`\Gamma(Q_i)=0`$ by the formula for $`e_4`$.
Also $`\sum_i Q_i=0`$. Indeed, on two cycle vectors the value
of $`Q_i`$ is the parity of the number of common edges incident
to $`i`$, by expanding the pair sum and using even degrees.
Thus $`\sum_{i\in S}Q_i`$ counts common edges across the cut
of $`S`$. Two facts follow.

1. This sum vanishes on a cut of size two, since a cycle uses
   both edges or neither.
2. If the sum vanishes, $`S`$ cannot separate two vertices
   joined by three edge-disjoint paths. Use the cycles formed
   by the first and second paths and the first and third.
   Their common path would cross the cut oddly.

Every cut has even size. If some cut has size two, take two
disjoint inclusion-minimal nonempty shores $`L,R`$ of such
cuts, one inside each side. Each has at least five vertices
by simplicity and degree four. Within either shore every two
vertices have four edge-disjoint paths in $`H`$. Indeed a
separating two-edge cut would split the shore. If it crosses
the shore, cut submodularity gives a smaller two-edge shore
by intersection. For nested cuts take the smaller side inside
the shore. Now apply Menger's theorem. If there is no such
cut the same path conclusion holds throughout $`V`$.

Consequently in any relation among at most three distinct
$`Q_i`$ the coefficient of a vertex in $`L\cup R`$ is zero.
In the absence of a two-edge cut this holds for every vertex.
Also $`B_{ij}=1`$ requires four edge-disjoint paths, by
counting the net flow across any separating cut.

### Comparing coefficients

Suppose $`P(p+A)=0`$. The only relation among the $`\ell_i`$
is their sum. Hence the $`c_i`$ are independent for odd $`n`$,
and have just the sum relation for even $`n`$. Extend a basis
of their span to a basis in the internal edges and $`h`$. We
can read coefficients of products of the $`b_i`$ in this basis.
If every term contains at least $`k`$ factors from the span of
the $`c_i`$, its part with exactly $`k`$ of them uses the other
factors modulo that span. We may then also set $`h=0`$ in
these other factors, leaving the cycle space.

Take the coefficient of $`b_V`$ and keep just $`n-2`$ factors
from that span. Only $`e_2(b)J(p)`$ contributes. Indeed each
$`b_i`$ in $`p_i`$ or $`\Gamma(p_i)`$ brings $`c_i`$. We obtain

```math
\sum_{s<t} c_{\overline{\{s,t\}}}K_{st}=0,\qquad
K_{st}=d_s Q_t+d_t Q_s+
        \sum_{j\ne s,t}(B_{sj}+B_{tj})Q_j.
```

Here $`s,t`$ supply the pair from $`e_2(b)`$. In the last
sum we used $`\Gamma(p_j)=\Gamma(q_j)+b_j c_j q_j`$.
For odd $`n`$ every $`K_{st}`$ vanishes. For even $`n`$
eliminate any one $`c_u`$ by the sum relation. The coefficient
omitting $`s,t`$ in the remaining basis gives
$`K_{st}+K_{tu}+K_{us}=0`$. This holds in both cases.

Put $`D_{ij}=B_{ij}+d_i+d_j`$ for $`i\ne j`$. The triangle
relation reduces to

```math
(D_{st}+D_{su})Q_s+(D_{ts}+D_{tu})Q_t+
(D_{us}+D_{ut})Q_u=0.
```

We claim $`B`$ is constant off the diagonal. Without a two-edge
cut the three coefficients vanish, so all $`D_{ij}`$ equal a
constant $`a`$. Summing $`B_{ij}=a+d_i+d_j`$ over $`j\ne i`$
shows that all $`d_i`$ agree for even $`n`$. For odd $`n`$
use $`K_{st}=0`$. Substituting and using $`\sum Q_i=0`$ gives
$`d_s Q_s+d_t Q_t=0`$, so all $`d_i=0`$.

With a two-edge cut we still have $`D_{ij}=a`$ whenever
either end is in $`L\cup R`$, by the same triangle relation
and symmetry. Since $`B`$ is zero across each of the two cuts,
$`d`$ is constant outside $`L`$ and constant outside $`R`$.
If there is a vertex outside both, these constants coincide.
Then $`a=0`$, the rows indexed by either shore vanish and every
$`d_i=\epsilon`$. A remaining $`B_{tu}=1`$ would force
$`Q_t=Q_u`$ by a triangle through $`L`$. There can be no
second such entry $`B_{tv}=1`$ in the row, since the relation
$`Q_t+Q_u=0`$ would separate $`t,v`$. This contradicts the
even row sum.

If $`L,R`$ partition $`V`$, write $`d_L,d_R`$ for the two values.
Then $`a=d_L+d_R`$ and $`B`$ equals $`a`$ within each shore
off the diagonal. Taking row sums gives $`a=na`$, settling
even $`n`$. For odd $`n`$ use $`K_{st}=0`$ across the two
shores. Since the $`Q_i`$ sum to zero on each shore, we get
$`(d_R+a)Q_s+(d_L+a)Q_t=0`$, again forcing $`a=0`$.

### The constant case

Let $`B_{ij}=\beta`$ off the diagonal and
$`d=\epsilon+(n-1)\beta`$. In $`J`$ the triple sum cancels
by interchanging $`i,k`$. For odd $`n`$ we already have $`d=0`$
by $`K_{st}=0`$ and the existence of independent pairs of
$`Q_i`$. For even $`n`$ suppose $`d=1`$. Take the coefficient of
$`b_{\overline{\{s\}}}`$ and keep $`n-3`$ factors from the
span of the $`c_i`$, using the basis omitting $`s`$ there.
For the product missing $`t,u`$ in this basis we get

```math
Q_s Q_t+Q_s Q_u+Q_t Q_u=0.
```

Indeed $`A`$ must supply $`b_t b_u`$ and the missing index in
the first sum of $`J`$ is any of $`s,t,u`$.

Some triple violates this equation. Choose three vertices
whose deletion leaves a connected graph, by successively
removing leaves of a spanning tree. If they induce at most
two edges, prescribe arbitrary even incident vectors there,
up to complementing all four entries independently at each
vertex. The complements allow agreement on the shared edges
since these form a forest. Any consistent prescription extends
to a cycle vector, since the remaining graph is connected
and has an even number of parities to correct. Each local
form is unchanged by complementation in either argument.
On the even vectors modulo complements it is a nonzero
alternating form on two dimensions. Thus the three products
are distinct basis monomials in six variables. If the triple
is a triangle, make the same prescriptions with the parity
of disagreements around the triangle zero. This costs just
one linear equation. The sum of the three products cannot
vanish on a hyperplane. Indeed multiplying it by any nonzero
linear form gives a nonzero result, as its six possible
degree-five monomials are distinct.

We are left with $`J=0`$ and $`P(p)=0`$. For odd $`n`$
we have $`\epsilon=0`$, so $`\beta=1`$ by hypothesis. Take
$`b_{\overline{\{s\}}}`$ and keep exactly $`n-1`$ factors
from the span of the $`c_i`$. The remaining coefficient is
$`\sum_{j\ne s}Q_j=Q_s`$, nonzero for some $`s`$.
For even $`n`$ we have $`\epsilon=\beta=1`$. Take
$`b_{\overline{\{s,t\}}}`$ and keep $`n-2`$ such factors.
The remaining coefficient multiplying
$`c_{\overline{\{s,t\}}}`$ is

```math
Q_s Q_t+\Gamma(Q_s)+\Gamma(Q_t)
+(Q_s+Q_t)\sum_{j\ne s,t}Q_j=Q_s Q_t.
```

Some pair has nonzero product by the triple argument. Its
$`c`$-product is nonzero by independence. Both contradictions
prove the theorem. $`\square`$

### Two odd indegrees

The method also reaches the next valuation. Keep $`H`$ connected
and 4-regular. Suppose some seven of the $`Q_i`$ have nonzero
product. For instance this holds if deleting seven vertices
that induce a forest leaves a connected graph, by the same
prescription argument as for three vertices.

**Theorem 64.** Under the seven-vertex hypothesis, suppose an
odd number of orientations of $`H`$ realize some specified
indegrees with no zero and just two odd entries. Then the cone
has a nonzero squarefree coefficient of valuation at most
$`n+2`$.

If Theorem 63 does not apply, every squarefree coefficient
is divisible by $`2^{n+2}`$. For any indegree vector $`a`$ on
$`H`$ we have the exact formula

```math
v_2\left(\prod_i(a_i+1)!\right)
=n+\#\{i:a_i=0\}+\#\{i:a_i\text{ odd}\}.
```

Indeed for each $`a_i`$ between zero and four the valuation is
$`a_i-1`$ plus the two indicators. This time divide by
$`2^{n+2}`$ and take the coefficient of
$`\prod_{i\notin U}w_i`$ modulo two, where $`U`$ is the given
pair of odd positions. Every odd exponent of $`w_i`$ forces
a factor $`w_i`$, as before. Thus only vectors with the two
specified odd indegrees and no zero can contribute. Removing
the forced linear factors leaves indices two everywhere except
for a single four. More explicitly, let $`r_i=p_i+A`$.
The coefficient is

```math
\sum_j \rho_j\Gamma(r_j)r_{\overline{\{j\}}},
```

where $`\rho_j`$ is the parity for the indegrees
$`2\mathbf1-\mathbf1_U+2\mathbf e_j`$. These are all possible
vectors since they sum to $`2n`$. By hypothesis $`\rho\ne0`$.

Suppose the displayed expression vanishes. Set $`h=0`$, so
$`A=e_2(b)`$, $`\Gamma(A)=e_4(b)`$ and
$`A\Gamma(A)=e_6(b)`$. First suppose $`\rho`$ is nonconstant.
The terms using the most $`b`$ variables from $`A`$ and
$`\Gamma(A)`$ are

```math
e_6(b)\sum_{i<j}(\rho_i+\rho_j)p_{\overline{\{i,j\}}}.
```

For a set $`S`$ of seven vertices, fix $`s\in S`$. Take the
coefficient of $`b_{\overline{\{s\}}}`$, keeping just the
product $`\ell_{\bar S}`$ in the basis omitting $`\ell_s`$.
Every other term uses too many $`\ell`$ factors. As the six
indices from $`e_6`$ must be $`S\setminus\{s\}`$, we get

```math
\sum_{\{i,j\}\subset S}(\rho_i+\rho_j) Q_{S\setminus\{i,j\}}=0.
```

Choose $`u,v`$ with $`\rho_u\ne\rho_v`$ and use
$`S=\{u,v\}\cup T`$. The left side factors as

```math
\prod_{j\in T}(Q_j+Q_{f(j)}),
\qquad
f(j)\in\{u,v\},\qquad \rho_{f(j)}=\rho_j.
```

Indeed each nonzero summand omits one index of each type,
since the quadratics square to zero. Thus any five elements
of the span of these differences have zero product. All the
$`Q_i`$ lie in this span plus the span of $`Q_u,Q_v`$, so any
seven have zero product, a contradiction.

If $`\rho`$ is constant it is all ones. The terms in $`e_6(b)`$
cancel, leaving as highest terms in the common shift

```math
e_4(b)\sum_j p_{\overline{\{j\}}}.
```

The same extraction with a set $`S`$ of five vertices gives
$`\sum_{j\in S}Q_{S\setminus\{j\}}=0`$. Fix $`u\in S`$. This is
the product of $`Q_j+Q_u`$ over the other four vertices. Now
even a product of five $`Q_i`$ must vanish. This finishes the
proof. $`\square`$

For an example beyond Theorem 63, start with a triangle
$`a_1,a_2,a_3`$, an independent triple $`b_1,b_2,b_3`$ and an
edge $`xy`$. Join $`b_i`$ to $`x,y`$ and both triangle vertices
other than $`a_i`$. The Eulerian count is 96 and the counts
defining $`B`$ are all in $`\{4,6,8,10\}`$. But there are 13
orientations with indegrees one at $`a_1,x`$, four at $`a_2`$
and two elsewhere. These small counts can be checked by starting
with one copy of the zero vector and replacing each vector by
two copies, incrementing a different endpoint on each copy,
for each of the 16 edges.

To get the seven vertices, take this graph and four copies of
$`K_{4,4}`$. Delete one edge in each, call its ends left and
right, and join each right end to the next left end cyclically.
In any orientation balanced in total on each piece the links
must follow one of the two cyclic directions. The counts for
prescriptions in the first piece with balance elsewhere are
therefore multiplied by $`45^4`$. The same argument shows
$`B=0`$ for exceptions within any piece. Exceptions in different
pieces are impossible by the two-edge cut. Finally in each
bipartite piece we may delete two vertices on the same side
away from the ends of the link edges, leaving it connected.
Any seven of these eight vertices work.

[parity]: coefficient-tests.md#a-parity-question-about-orientations
[shift]: coefficient-tests.md#multiplying-before-taking-coefficients
[cone]: #adding-a-universal-vertex
[cone-test]: #an-exact-parity-criterion-for-a-universal-vertex
[cone-four]: #a-universal-vertex-over-a-4-regular-graph
