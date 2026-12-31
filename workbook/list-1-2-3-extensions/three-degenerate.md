# Building 3-degenerate graphs

- [Overview](#overview)
- [Three earlier neighbors](#three-earlier-neighbors)
- [Mixing two and three earlier neighbors](#mixing-two-and-three-earlier-neighbors)
- [Choosing pairs in a forest](#choosing-pairs-in-a-forest)
- [A linear test for mixed additions](#a-linear-test-for-mixed-additions)
- [Two edges short of the maximum](#two-edges-short-of-the-maximum)
- [Routing pairs along paths](#routing-pairs-along-paths)
- [Arbitrary mixtures starting at five vertices](#arbitrary-mixtures-starting-at-five-vertices)
- [Starting from an odd orientation count](#starting-from-an-odd-orientation-count)
- [Several vertices of indegree zero](#several-vertices-of-indegree-zero)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation.

List 1-2 holds if we start with a triangle and add vertices with [exactly
three earlier neighbors][three]. This result uses parity and allows
arbitrarily large degrees.

We can mix [two and three earlier neighbors][mix] arbitrarily once we have [a
triangle and two additions with three earlier neighbors][five-start]. We can
also start with [an odd orientation count][odd-start]. For [several vertices
of indegree zero][several] we have a test involving their common neighbors.

The [linear test][linear-test] works with a number of other starts. We cover
every 3-degenerate graph with [at least $`3n-8`$ edges][two-short].

For another class of 3-degenerate graphs it suffices that the vertices with
two or three earlier neighbors [expand in the whole graph][pair-forest]. There
is also a [path criterion][paths] using an odd number of orientations on a
smaller graph.

**Builds on** the test with [any set of odd
positions](coefficient-tests.md#an-arbitrary-set-of-odd-positions), the [ring
test](universal-vertex.md#a-ring-for-the-parity-test) and, for small starts,
[Theorem 5][ten].

## Three earlier neighbors

**Theorem 18.** Start with a triangle. Add vertices one at a time,
joining each to exactly three earlier vertices. There is no
restriction on the three chosen vertices. Then $`P_G`$ has a nonzero
squarefree coefficient, so List 1-2 holds for arbitrary real lists.

These are the 3-degenerate graphs with $`n\ge3`$ vertices and
$`3n-6`$ edges. Here 3-degenerate means there is an ordering with
at most three earlier neighbors at each vertex. The equality case
still allows arbitrarily large degrees. The argument below uses
the [test with an arbitrary set of odd positions][shift].

### Products of pairs of incident edges

Over $`\mathbb F_2`$ modulo squares of the edge variables write

```math
\ell_i=\sum_{e\ni i}x_e,\qquad
q_i=\sum_{\{e,f\}:\,e\ne f,\ i\in e\cap f}x_e x_f,\qquad
Q_S=\prod_{i\in S}q_i.
```

A sufficient condition for **any** 3-degenerate graph on $`n\ge2`$
vertices is that the products $`Q_S`$ for $`|S|=n-2`$ are linearly
independent. Indeed they are then independent at each smaller size
as well. In a relation at size $`k<n-2`$, multiply by a $`q_i`$
outside one of its terms. That term survives with its own coefficient
in the new relation, since $`q_i^2=0`$. Repeat up to size $`n-2`$.

In $`D_G`$ take the leading powers in reverse order of addition.
The exponents $`\alpha_i`$ count earlier neighbors and the coefficient
is $`\pm1`$. Write $`\alpha=\mathbf1_U+2\mathbf1_S`$, so that
$`S`$ omits at least the first two vertices. Then

```math
\sum_{|T|=|S|} c_{\mathbf1_U+2\mathbf1_T}Q_T\ne0
```

by independence, giving the test.

To prove this independence it suffices that the $`n`$ products

```math
P_i=Q_{V\setminus\{i\}}
```

have rank at least $`n-1`$. Indeed suppose a relation at size
$`n-2`$ has coefficient $`a_{ij}=a_{ji}`$ on the term omitting
$`i,j`$. Put $`a_{ii}=0`$. Multiplying by $`q_i`$ gives the relation
$`\sum_j a_{ij}P_j=0`$ for every row. If $`a_{ij}=1`$, rows
$`i,j`$ are independent, which is impossible.

### Preserving the rank

We will maintain two conditions as we add vertices.

1. The products $`P_i`$ have rank at least $`n-1`$.
2. Either $`Q_V\ne0`$ or at most two of $`R_i=\ell_i P_i`$ vanish.

Add a vertex $`v`$ with three earlier neighbors $`a,b,c`$, writing
$`x_a,x_b,x_c`$ for the new edge variables. Use primes for the new
products. Directly from the definitions,

```math
q'_i=q_i+x_i\ell_i\quad(i=a,b,c),\qquad
q'_v=x_ax_b+x_bx_c+x_cx_a.
```

In a relation among the new $`P'_i`$, the coefficient of $`P'_v`$
must be zero. Indeed, all the other products have degree at least
two in the new variables. The constant term of $`P'_v`$ is $`Q_V`$
and its three linear coefficients are $`R_a,R_b,R_c`$, at least
one of these four being nonzero. Taking the coefficient of
$`x_ax_b`$ in what remains gives the same relation among the old
$`P_i`$. Thus the dimension of the space of relations cannot grow.

The coefficient of $`x_ax_b`$ in $`Q'_{V\cup\{v\}}`$ is $`Q_V`$.
In $`R'_i`$ for each old vertex it is $`R_i`$. Thus if the second
condition could fail, the old $`Q_V`$ and the new full product would
both be zero and $`R'_v`$ would be zero. But

```math
[x_ax_bx_c]Q'_{V\cup\{v\}}=R_a+R_b+R_c,\qquad
[x_ax_b]R'_v=R_a+R_b.
```

The two other pairs give the corresponding sums. Vanishing of
these coefficients forces $`R_a=R_b=R_c=0`$, a contradiction.
This proves preservation of both conditions.

### Starting the induction

The graph on five vertices is $`K_5`$ minus an edge. Write $`J_k`$
for a triangle joined to every vertex of an independent set of
size $`k`$, so this is $`J_2`$. When adding a new vertex to $`J_k`$
the only parameter up to symmetry is the number $`j`$ of earlier
neighbors in the independent set. The case $`J_2,j=0`$ gives
$`J_3`$. In every other case on six vertices and every extension
of $`J_3`$ the two conditions hold.

| Start | $`j`$ | Rank of new $`P_i`$ | Term counts of new $`R_i`$ |
| :--- | ---: | ---: | :--- |
| $`J_2`$ | 1 | 6 | 0, 0, 1, 1, 1, 1 |
| $`J_2`$ | 2 | 6 | 2, 3, 3, 1, 1, 3 |
| $`J_3`$ | 0 | 6 | 24, 24, 24, 33, 33, 33, 33 |
| $`J_3`$ | 1 | 7 | 9, 9, 14, 22, 20, 20, 15 |
| $`J_3`$ | 2 | 7 | 28, 33, 33, 23, 23, 21, 25 |
| $`J_3`$ | 3 | 7 | 14, 14, 14, 30, 30, 30, 27 |

Here the triangle comes first, the independent set next and the
new vertex last. Choose the first $`3-j`$ triangle vertices and
the first $`j`$ independent vertices as neighbors.

To reproduce the table for $`P_i`$, start with one copy of the
empty edge set. At every vertex except $`i`$, extend each current
set in all ways by two unused incident edges, cancelling equal
results in pairs. Take the binary rank of the resulting lists as
indicator vectors on edge sets. To get $`R_i`$ extend by one
unused edge at $`i`$, again cancelling in pairs, and count the
survivors.

For the remaining graphs themselves, through five vertices we
can use [Theorem 17][four]. The graph $`J_3`$ is a clique with the three
edges of a triangle removed. It satisfies [Theorem 6][cuts].
Indeed on any chosen set of $`s`$ vertices the clique contribution
to (2) is at most $`\lfloor s/2\rfloor`$. Removing the triangle
adds at most three, and for $`s\le4`$ we already have
$`e(A,B)\le s^2/4\le s`$. This completes the proof. $`\square`$

The condition of exactly three earlier neighbors matters in the
induction. For two neighbors $`a,b`$, the linear coefficients
$`R_a,R_b`$ could both vanish, and even if both are nonzero,
$`R_a+R_b`$ can be zero without a third equation. The general
3-degenerate case remains open in this argument.

## Mixing two and three earlier neighbors

**Theorem 25.** Start with a triangle and add at least six vertices
with exactly three earlier neighbors each. Suppose the resulting
graph is not a triangle joined to an independent set. Now add
vertices with **two or three** earlier neighbors each, in any order.
The final graph has a nonzero squarefree coefficient in $`P_G`$.

We may even add a last group of vertices in which each has at most
three earlier neighbors and at least one neighbor **before the
group**. Thus the conclusion is still for arbitrary real lists.

### An absorbing condition

Use the notation of [Theorem 18][three]. On a graph with vertex
set $`A`$ consider the condition

```math
Q_A=\prod_{i\in A}q_i\ne0.
```

Equivalently, some set of $`2|A|`$ edges has an odd number of
orientations giving every vertex indegree two. All the products
$`Q_S`$ for $`S\subseteq A`$ are then independent. In a homogeneous
relation multiply by the product for the complement of a chosen
term. Only that term survives.

This condition persists when we add a vertex with at least two
earlier neighbors. In the new full product the coefficient of
any pair of new edge variables is the old full product. Thus
for additions with two or three earlier neighbors the argument
using leading powers in Theorem 18 applies at once.

### Getting a nonzero full product

Suppose the old full product is zero and we add a vertex with
three earlier neighbors $`a,b,c`$. By Theorem 18 the full product
stays zero exactly when $`R_a+R_b+R_c=0`$. Along such a step any
vanishing sum on three old vertices was already zero before the
step, by taking a pair of new edges. And if the three vectors
$`R_a,R_b,R_c`$ are not all zero, no new vanishing triple can
include the new vertex. Indeed the three pair coefficients of
any old $`R'_i`$ are identical, whereas those of the new $`R'_v`$
are $`R_a+R_b,R_a+R_c,R_b+R_c`$, which cannot all agree.

As before there are three cases for adding a sixth vertex to
$`J_2`$, indexed by the number $`j`$ of its neighbors in the
independent set. All three full products are zero. Here are the
counts of continuations on which the full product stays zero.
Each entry counts sequences of neighbor triples, with no symmetry
reduction after the sixth vertex.

| $`j`$ | Through 7 vertices | Through 8 | Through 9 |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 |
| 1 | 12 | 10 | 0 |
| 2 | 6 | 4 | 0 |

To check the small table, form all $`R_i`$ by the edge-set
recurrence in Theorem 18. For the full product extend by a
pair at every vertex. For each triple of vertices take the
symmetric difference of their three $`R_i`$ lists. For each
empty result count one extension and repeat on the extended
graph, stopping after testing triples on eight vertices.

In row zero the only vanishing triple at six vertices is the
original triangle. Its three $`R_i`$ have two terms each.
As long as the full product stays zero, the preceding observation
shows that this is the only possible triple at each step, and
its three entries stay nonzero. Thus if the product is still
zero at any size at least nine, we have a triangle joined to an
independent set. This proves the required initial condition.

### One last group

Suppose $`A`$ is the vertex set before the last group $`B`$.
Write $`q'_i`$ for the pair sum at $`i`$ in the full graph.
The products of the $`q'_i`$ for subsets of $`A`$ are independent
even over the square-zero ring on edges outside $`G[A]`$. Indeed
in a relation take the largest size with a nonzero coefficient
and then the highest possible degree in the old edges. This
leaves the corresponding products of the old $`q_i`$, independent
even after adjoining the new variables.

For each vertex let $`d_i`$ count earlier neighbors. As in
Theorem 18 take the leading powers $`d_i`$ in reverse order
and use the parity test at their odd positions. The term we want
is the product for $`S=\{i:d_i\ge2\}`$. By independence on $`A`$
we need only distinguish it from terms with the same $`S\cap A`$.
These all use the same number of vertices in $`B`$.

At each $`i\in S\cap B`$ select two edges to $`A`$ if possible,
otherwise its only edge there. In the coefficient of the product
of exactly these crossing variables, every selected vertex must
occur, since each crossing edge has only one end in $`B`$. This
isolates our term. The coefficient left over is the product of
the sums of the incident edges in $`G[B]`$ at those vertices
where we selected just one crossing edge.

In each component of $`G[B]`$ these vertices form a proper subset.
Indeed the first vertex of the component has either one earlier
neighbor and is outside $`S`$, or has two or more neighbors in
$`A`$. So the linear forms in the product are independent, and
their product is nonzero as in [Theorem 24][cone]. This finishes
the proof. $`\square`$

## Choosing pairs in a forest

**Theorem 27.** Order the vertices of a graph with at most three
earlier neighbors each. Let $`S`$ consist of the vertices with
two or three earlier neighbors. Suppose that for every nonempty
$`T\subseteq S`$,

```math
|N(T)\setminus T|\ge |T|+1. \tag{12}
```

Then $`P_G`$ has a nonzero squarefree coefficient. For example, start
with any forest and add an independent set of vertices, each joined
to two or three vertices of the forest. It suffices that any $`k>0`$
of the new vertices together see at least $`k+1`$ old vertices.

### Selecting the edges

Condition (12) is equivalent to being able to choose two incident
edges at each member of $`S`$, all the edges distinct and together
forming a forest. Necessity follows by counting the edges chosen
at $`T`$ on the vertex set $`T\cup N(T)`$.

For sufficiency make two requests per member of $`S`$, each offering
the binary incidence vectors of all edges at that vertex. We use the
[independent representatives argument][digits]. For a set of
requests coming from vertices $`T`$, consider the graph of all edges
offered. In each nontrivial component let $`T'`$ be the members of
$`T`$ it contains. There are at least $`2|T'|+1`$ vertices there by
(12). The incidence vectors of a spanning tree are independent by
leaf deletion, so the rank is at least $`2|T'|`$. Summing gives
at least the number of requests. Independent representatives give
the desired forest, since a cycle has dependent vectors.

Orient the chosen edges toward the vertices that requested them.
This is the unique orientation of these edges with even indegrees.
Indeed the set of edges on which two such orientations differ has
even degrees, hence is empty in a forest.

### Using the orientation

Take $`\alpha_i`$ to be the number of earlier neighbors of $`i`$.
The monomial $`z^\alpha`$ has coefficient $`\pm1`$ in $`D_G`$ by
taking leading powers in reverse order. Set $`U`$ equal to its odd
positions. In the [parity test][shift] use just the chosen edges.
Their unique even orientation has indegree vector
$`2\mathbf1_S=\alpha-\mathbf1_U`$, so the test gives one. This
proves the theorem. $`\square`$

In particular, the pairs we choose need not point to earlier
neighbors. More generally any monomial of odd coefficient in $`D_G`$
with exponents at most three will do, taking $`S`$ to be the positions
with exponents two or three.

### Starting with a graph already treated

There is a version with no bound on the density of an initial graph
$`H`$. Suppose $`D_H(w)\ne0`$ in the [ring of Theorem 24][cone].
Add a set $`B`$ of vertices in order with at most three earlier
neighbors each, counting all vertices of $`H`$ as earlier. Let
$`S\subseteq B`$ be the new vertices having at least two earlier
neighbors. Require (12) for $`S`$ after contracting $`H`$ to one
vertex, ignoring loops and parallel copies. Then $`D_G(w)\ne0`$
in the same test for the whole graph.

Choose the pairs after contraction and lift their edges back to
$`G`$, choosing one original per edge. Let $`F`$ be the resulting
forest. Keep only the old edge variables and those of $`F`$. Take
the coefficient of the product of all the latter variables and
of the $`w_i`$ at the odd positions of the earlier-neighbor counts
on $`B`$. Use the squarefree basis in the $`w_i`$.

In a contributing term each edge variable of $`F`$ comes from
exactly one endpoint, which we call its head. At a vertex in $`B`$
the variables always come in pairs, from the square relation.
After contraction the indegree of the contracted vertex is even
too, since there are $`2|S|`$ edges. So the orientation must be the
one chosen above. No edge of $`F`$ supplies a variable at an old
vertex.

Consequently on $`B`$ the original exponents have to be exactly
the earlier-neighbor counts. Indeed they have the prescribed parity
and acquire two units precisely on $`S`$. In reverse order these
are the leading powers, so the coefficient left on the old vertices
is exactly $`D_H(w)`$ with its old square relations. This proves
the extension.

### Adding just one vertex

For a single new vertex $`v`$ with two or three neighbors in $`H`$,
contraction cannot work. Here is a different sufficient condition.
Write $`P=D_H(w)`$ in the old ring. It suffices that

```math
\ell_i P\ne0\quad\text{for some }i\in N(v),\qquad
\ell_i=\sum_{e\in E(H):\,e\ni i}x_e.
```

Write $`x_i`$ for the new edge to $`i`$ and
$`q_v=\sum_{\{i,j\}\subseteq N(v)}x_ix_j`$. Let a prime mean
reducing a polynomial on the old vertices by the new square
relations $`w_i^2=q_i+x_i\ell_i`$ at the neighbors, with the old
$`q_i`$ as in Theorem 18. Take the coefficient of $`w_v`$ for
degree three, or its constant coefficient for degree two. It is

```math
\left(D_H(w)\sum_{\{i,j\}\subseteq N(v)} w_iw_j\right)'
       +q_v D_H(w)'.
```

Now take the coefficient of $`x_ix_j`$ for any other neighbor
$`j`$. The second summand gives $`P`$. The first gives a multiple
of $`\ell_i\ell_j`$, since those variables enter only through the
new square relations. Multiplying by $`\ell_i`$ kills this multiple
and leaves $`\ell_i P`$, as required.

This suggests a smaller obstruction to study. In a vertex-minimal
3-degenerate graph failing this ring test, deleting **any** vertex
of degree two or three must leave a nonzero $`P`$ killed by every
$`\ell_i`$ at its neighbors.

## A linear test for mixed additions

**Theorem 34.** Start with any 3-degenerate graph having seven
vertices and 15 edges, or eight vertices and at least 17 edges.
Add vertices with two or three earlier neighbors in any order.
The resulting graph has a nonzero squarefree coefficient in $`P_G`$,
so List 1-2 holds for arbitrary real lists.

In particular the start may be a triangle with four successive
additions at triples, including four additions at the same triple.
We use a variant of the [ring test][cone] which keeps one more
term in the reduction modulo two.

### An integral change of variables

Put $`t=\sqrt2`$. Work over $`\mathbb Z[t]`$ with the edge variables
satisfying $`x_e^2=0`$. Write

```math
\ell_i=\sum_{e\ni i}x_e,\qquad q_i=e_2(x_e:e\ni i),\qquad
Q=\prod_i q_i,\quad P_i=\prod_{j\ne i}q_j,\quad R_i=\ell_iP_i.
```

Adjoin a variable $`w_i`$ for each vertex with the single relation

```math
w_i^2=t\ell_i w_i-q_i.
```

Then $`P_G`$ has a nonzero squarefree coefficient exactly when
$`D_G(w)\ne0`$ in this ring. Indeed $`\ell_i^2=2q_i`$, so that
$`(t w_i-\ell_i)^2=0`$. Over $`\mathbb Q(t)`$ the substitutions
$`y_i=t w_i-\ell_i`$ and $`w_i=(y_i+\ell_i)/t`$ are inverse
isomorphisms. They identify $`P_G`$ modulo squares with
$`t^m D_G(w)`$. The integral ring embeds in its extension to the
field since the relations are monic in the separate variables
and the squarefree monomials form a free basis.

Reducing modulo $`t`$ gives the old test $`w_i^2=q_i`$. Instead
reduce modulo $`2`$, keeping $`t`$ with $`t^2=0`$. Adjoin independent
variables $`z_i`$ satisfying $`z_i^4=0`$. In this ring the test for
$`D_G(w)\ne0`$ modulo two becomes

```math
D_G(z)\prod_i(z_i^2+q_i+t z_i\ell_i)\ne0. \tag{16}
```

Indeed each factor in the product squares to zero. Thus we may
first reduce $`D_G`$ by the relations for $`w_i`$ with $`z_i`$
in place of $`w_i`$. On the resulting polynomials of individual
degrees at most one, multiplication by the product is injective.
Modulo $`t`$ this follows by reading the terms with exponents two
or three at every vertex. If the input is divisible by $`t`$, the
same argument applies to its coefficient of $`t`$.

### Three edge degrees

Write $`[f]=D_G(z)f`$ in the ring with fourth powers zero, now
over $`\mathbb F_2`$. For 3-degenerate graphs $`[1]\ne0`$ by taking
leading powers in reverse order of addition. Reading (16) in edge
degrees $`2n,2n-1,2n-2`$ gives three sufficient conditions,
respectively,

```math
Q\ne0,\qquad L=\sum_i R_i [z_i]\ne0,\qquad
C=\sum_i P_i [z_i^2]\ne0.
```

In the middle degree we read the coefficient of $`t`$. The second
and third conditions follow in particular from $`\sum_i R_i\ne0`$
and $`\sum_i P_i\ne0`$, respectively. To see this, translate every
$`z_i`$ by the same $`h`$ with $`h^4=0`$. This fixes $`D_G`$. Take
the coefficient of $`h`$ or $`h^2`$.

### Preserving the first two tests

Add $`v`$ with neighbor set $`N`$ of size two or three. Write
$`x_i`$ for the new edge variable at $`i\in N`$, and use primes for
the enlarged graph. On old polynomials $`[f]\mapsto[f]'`$ is
well defined and injective. Multiply by
$`\prod_{i\in N}(z_v+z_i)`$ and read the leading power of $`z_v`$.

For any pair $`a,b\in N`$, the coefficient of $`x_a x_b`$ in $`Q'`$
is $`Q`$. In $`R'_i`$ for any old vertex it is $`R_i`$. Indeed
$`q'_v=e_2(x_i:i\in N)`$ already takes both variables. In
$`R'_v`$ that coefficient is $`R_a+R_b`$ by $`q'_i=q_i+x_i\ell_i`$
at the neighbors. Thus the coefficient in $`L'`$ is

```math
\sum_i R_i [z_i]' + (R_a+R_b)[z_v]'.
```

With two neighbors, $`[z_v]'`$ is independent of the old linear
forms by the coefficient of $`z_v^3`$. With three neighbors, if all
three displayed coefficients vanish, comparison gives equal
$`R_i`$ on the three neighbors, since $`[z_v]'\ne0`$ by translation.
In either case $`L'=0`$ implies $`L=0`$.

### Checking the starts

Here and below use `geng -qc n m` and discard a graph if repeated
deletion of vertices of degree at most three gets stuck. Count each
graph in the first applicable column.

| $`n`$ | $`m`$ | $`Q\ne0`$ | $`\sum R_i\ne0`$ | $`L\ne0`$ | Remaining |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 15 | 12 | 6 | 0 | 0 |
| 8 | 17 | 468 | 202 | 3 | 0 |
| 9 | 19 | 18,716 | 7,387 | 105 | 19 |

The first two rows suffice here. On eight vertices with 18 edges,
the first seven in a degeneracy order have 15 edges.

To reproduce the table, use sets of edge subsets with symmetric
difference as addition. Multiply a set by $`q_i`$ by adjoining each
possible pair of unused edges at $`i`$, cancelling equal results
in pairs. For $`\ell_i`$ adjoin just one edge. To test $`L`$, for
each edge subset $`F`$ form $`I_F=\{i:F\in R_i\}`$. Multiply
$`\sum_{i\in I_F}z_i`$ by the edge factors of $`D_G`$ one at a time,
discarding terms with an exponent above three and cancelling in
pairs. One nonempty result suffices. $`\square`$

## Two edges short of the maximum

**Theorem 35.** Every 3-degenerate graph with at least $`3n-8`$
edges has a nonzero squarefree coefficient in $`P_G`$.

*Proof.* For $`n\le8`$ each nonempty 3-core component has at most
$`3|V|-6`$ edges and hence cycle rank at most ten. Use [Theorem 5][ten].
Otherwise order the vertices with at most three earlier neighbors.
There are at most two units of slack in the bounds $`0,1,2,3,3,\ldots`$.

We may arrange that each vertex after the fourth has at least two
earlier neighbors. If some $`v`$ there has just one, it uses all
the slack. If it stays a leaf, delete it, use Theorem 18 and put it
back by [Theorem 4][core]. Otherwise move it just after its first later
neighbor. That neighbor and $`v`$ now each have two earlier neighbors.

If the first eight vertices have at least 17 edges, apply Theorem 34.
Otherwise the first nine have 19 edges and every remaining step uses
a triple. The first four give a connected graph since they have at
least four edges, so the third row of the table applies.

In all 19 remaining graphs $`\sum_i P_i\ne0`$, enough if we stop
here. On these graphs add a vertex at each of the 84 triples, counting
with multiplicity. The same calculation gives

| Starts | $`Q\ne0`$ | $`\sum R_i\ne0`$ | $`L\ne0`$ | Remaining |
| ---: | ---: | ---: | ---: | ---: |
| $`19\cdot84`$ | 192 | 1,401 | 0 | 3 |

The three remaining choices all add at a triple $`T`$. Here are
their nine-vertex starts, which also specify how to check the last
column. Join $`T`$ to an independent set $`A`$ by all possible edges.

- Take a triangle on $`T`$, five vertices in $`A`$ and one leaf.
  Attach the leaf either to a vertex of $`T`$ or to a vertex of $`A`$.
- Take just one edge on $`T`$ and six vertices in $`A`$.

If a later step first uses a different triple, retain nine vertices
of the same starting form containing that triple. This is possible
since we can keep the leaf and its neighbor when present, and at
most three other vertices of $`A`$ are specified. Add at the different
triple first. The table now gives $`Q\ne0`$ or $`L\ne0`$. Put the
omitted copies back at $`T`$ and continue by preservation.

If all steps use $`T`$, the two cases with a leaf follow by deleting
it and applying Theorems 18 and 4. In the other case pair up all
but at most one vertex of $`A`$. What remains after removing the
pairs satisfies the [cut criterion][cuts] since every induced subgraph has
at most as many edges as vertices. Apply [Theorem 10][paired]. $`\square`$

## Routing pairs along paths

**Theorem 36.** Suppose $`D_G`$ has a monomial of odd coefficient
with all exponents at most three. Let $`S`$ consist of the vertices
of exponent two or three. Choose $`T\supseteq S`$ and a collection
of $`2|T|`$ edge-disjoint paths as follows.

1. Every path has at least one endpoint in $`T`$ and all internal
   vertices outside $`T`$. No two paths have the same endpoint
   outside $`T`$.
2. Direct each path toward one of its endpoints in $`T`$. The
   number of ways to give each vertex of $`T`$ exactly two incoming
   paths is odd.

Then $`P_G`$ has a nonzero squarefree coefficient. In particular,
for any order with at most three earlier neighbors, we can use
the set $`S`$ of vertices with at least two earlier neighbors.

*Proof.* In the characteristic-two ring of edge variables with
squares zero, give all edges on one path the same variable. Use a
separate variable for each path and set unused variables to zero.
This is a ring homomorphism. Recall $`q_i=e_2(x_e:e\ni i)`$.

At each internal vertex the two occurrences of the path variable
cancel from $`q_i`$. Their product is zero, and each product with
a further variable occurs twice. Thus $`q_i`$ vanishes outside
$`T`$ since at most one unpaired variable remains there. On $`T`$
it is the sum of all pairs of paths ending there, counting both
ends before orienting. By condition 2 the product of $`q_i`$ over
$`T`$ is the monomial using all the path variables.

Write the exponent vector as $`\mathbf1_U+2\mathbf1_S`$.
Multiply the sum from the [parity test][shift]

```math
\sum_{|J|=|S|} c_{\mathbf1_U+2\mathbf1_J}\prod_{j\in J} q_j
```

by $`\prod_{i\in T\setminus S}q_i`$ and apply the homomorphism.
Only $`J=S`$ can contribute, since $`q_i^2=0`$ and every other
$`J`$ contains a vertex outside $`S`$. Its contribution is
nonzero. For the last assertion take the leading monomial.
$`\square`$

In particular we can certify $`S`$ separately from the calculation
of $`D_G`$. Its product $`\prod_{i\in S}q_i`$ is outside the span
of all the other products with $`|S|`$ factors. The same argument
proves this even if only the path conditions are known.

### Building examples

In a directed solution with no directed cycles, no nonempty
collection of paths can be reversed while preserving all the
head counts. Indeed such a collection would have equal in- and
outdegrees at each vertex, so would contain a directed cycle.
Thus one can use an acyclic solution to verify oddness.

Here is a start that uses three solutions. Take a triangle
$`r,s,c`$ joined to two independent vertices $`a,b`$, in the order
$`r,s,c,a,b`$. Set $`T=S=\{c,a,b\}`$. Use the six paths

```math
ra,\quad sa,\quad ac,\quad bc,\quad brc,\quad bsc.
```

The first two must point into $`a`$, so the third points into
$`c`$. Exactly one of the last three must point into $`c`$.
This set $`S`$ cannot use the [forest condition][pair-forest],
since six edges on five vertices cannot form a forest.

Take any number of disjoint copies of this start. We can now
add vertices with zero or one earlier neighbor without changing
the paths. We can also add a vertex with two or three earlier
neighbors whenever at least two of them belong to the current
$`S`$. Use just two such edges and enlarge both $`S`$ and $`T`$ by
the new vertex. Both new paths must point into it. These steps
can be interleaved arbitrarily.

### How far does the criterion go?

**Question.** Does every 2-connected 3-degenerate graph of minimum
degree at least three other than $`K_4`$ admit such paths with
$`T=S`$ for some degeneracy order minimizing $`|S|`$?

The exception is necessary. On $`K_4`$ the six products $`q_i q_j`$
for unordered pairs sum to zero. In fact each four-edge subset
is connected with one cycle, and has exactly two orientations
with even indegrees, related by reversing that cycle. Both have
all indegrees at most two.

Here is a finite check for the question. For each vertex count
$`n`$ from five through nine, use `geng -qCd3 n 0:m` with
$`m=3n-6`$. Keep the graphs where the following recursion gives
a finite minimum.

1. To compute the minimum for an induced graph, try each possible
   last vertex of degree at most three. Add one to the minimum on
   deleting it if the degree was two or three, and zero otherwise.
   Start with zero on the empty graph and keep all minimizing sets
   $`S`$.
2. For each such $`S`$ delete vertices outside $`S`$ one at a time.
   At a deletion, pair some incident edges to continue paths through
   the vertex and leave at most one more edge ending there. Discard
   unused edges. Keep parallel paths distinct. If a resulting walk
   repeats a vertex, erase the portion between repetitions. This
   preserves its endpoints and edge-disjointness.
3. On the resulting paths multiply the pair sums on $`S`$ modulo
   squares, cancelling in pairs as in Theorem 34. A surviving
   monomial identifies a suitable set of paths.

The numbers of retained graphs are given below. Each had at least
one successful choice.

| Vertices | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Graphs | 2 | 14 | 101 | 1,620 | 42,437 |

## Arbitrary mixtures starting at five vertices

**Theorem 37.** Start with $`K_5`$ minus an edge. Add vertices
one at a time, each with two or three earlier neighbors. Then
$`P_G`$ has a nonzero squarefree coefficient. In particular
List 1-2 holds for arbitrary real lists on every such graph.

This is the five-vertex start obtained by adding twice at triples
from a triangle. We use the tests $`L,C`$ of [Theorem 34][linear-test].
If $`L`$ is ever nonzero, we are done by preservation. Assuming
$`L=0`$ throughout, we will show $`C\ne0`$. The idea is to track
three different coefficients of $`C`$ simultaneously. At each
triple we could lose some linear combinations of them. We show
that all such losses together still leave a nonzero combination.

### Coefficients of a symmetric matrix

Use the notation of Theorem 34. Form a matrix of edge polynomials

```math
M_{ii}=P_i,\qquad M_{ij}=\ell_i\ell_j\prod_{k\ne i,j}q_k
\quad(i\ne j).
```

Write $`s,s'`$ for the nonadjacent vertices and $`1,2,3`$ for
the triangle. Take three coefficients of each entry, using all
the initial edges except the triangle edge opposite $`i`$ for
coordinate $`i`$. With $`e_i`$ the coordinate vectors and
$`o=e_1+e_2+e_3`$, the initial table is

```math
\begin{aligned}
M_{ss}=M_{s's'}=M_{ss'}&=o,& M_{si}=M_{s'i}&=e_i,\\[2pt]
M_{ii}&=o+e_i,& M_{ij}&=o\quad(i\ne j\text{ on the triangle}).
\end{aligned}
```

For example, to check coordinate 1, take the four-cycle on
$`s,2,s',3`$ with hub 1. For each of the 16 orientations of the
cycle, the directions of the spokes are forced if possible.
Count modulo two, asking for indegree two everywhere except
zero at a diagonal index or one at each of two distinct indices.

When adding $`v`$ take the coefficient of the two new edge variables
at a pair $`a,b`$ of its neighbors. For the new matrix this keeps
the old block and gives

```math
M_{iv}=M_{ia}+M_{ib},\qquad M_{vv}=M_{ab}. \tag{17}
```

Indeed $`q_v`$ takes both variables in the old block. In a new
off-diagonal entry $`\ell_v`$ takes one of them. The other comes
from a change $`q_j\mapsto q_j+x_j\ell_j`$ or, for $`j=i`$,
$`\ell_i\mapsto\ell_i+x_i`$. For the new diagonal both come from
the changes in the pair sums.

At a triple $`N`$ our usual choice will be to **sum** these three
coefficient operations. This also keeps the old block, with

```math
M_{iv}=0\quad(i\ne v),\qquad
M_{vv}=h_v=\sum_{\{a,b\}\subset N}M_{ab}. \tag{18}
```

There is one more equation at a triple. Before taking the pair
coefficients there, take the coefficient of all three new edges
in $`L`$ for the enlarged graph. We get

```math
\sum_{i<v}\left(\sum_{j\in N}M_{ij}\right)[z_i]'
       +h_v[z_v]'=0. \tag{19}
```

Indeed the three variables in $`R_i'`$ come from $`q_v`$ and one
old factor for $`i<v`$, or from $`\ell_v`$ and two old factors
for $`i=v`$. Equation (19) holds for **any** choices of the
earlier coefficient operations, including single pairs at triples.

### Reading linear relations

Use a coordinate space over $`\mathbb F_2`$ with one coordinate
for each triangle vertex and one for each vertex added at a pair.
Assign vectors $`g_i`$ as follows.

- Give triangle vertices and additions at pairs their own unit
  vectors. Give both $`s,s'`$ the vector $`o`$ on the triangle.
- At a triple set $`g_v=\sum_{j\in N}g_j`$.

All these vectors have odd weight. Every linear relation among the
$`[z_i]`$ holds among the $`g_i`$. In the initial graph the only
relations are generated by identifying each of $`[z_s],[z_{s'}]`$
with $`[z_1+z_2+z_3]`$. The same holds for the squares. Indeed
on a $`K_4`$ the product is the sum over permutations of exponents
$`0,1,2,3`$. Multiplication by $`z_i`$ or $`z_i^2`$ gives terms
with a repeated exponent, each shared by just the two possible
indices. Every pair of indices occurs. Use both copies of $`K_4`$
and the injection on old brackets from Theorem 34.

At a pair $`a,b`$ the new $`[z_v]'`$ is independent of old linear
forms by reading $`z_v^3`$. Also $`[z_v^2]'`$ can be in the span
of old squares only if $`[z_a+z_b]=0`$, by the same reading.
At a triple, reading $`z_v^3`$ in a linear relation replaces $`z_v`$
by $`\sum_{j\in N}z_j`$. This proves the assertion about the $`g_i`$.
Moreover if $`[z_v]'`$ is in the span of old linear forms, reading
also $`z_v^2`$ gives

```math
\left[\sum_{i\in N} z_i^2+
      \sum_{\{i,j\}\subset N} z_i z_j\right]=0. \tag{20}
```

### The first nonzero diagonal at a triple

Choose a nonzero linear functional $`\theta`$ on the three initial
coefficients with $`\theta(o)=0`$. Apply it to the matrix and
write $`B`$ for the resulting scalar matrix, always using (18) at
triples. We will prove the following restriction.

**Claim.** If $`v`$ is the first triple addition with
$`\theta(h_v)=1`$, its neighbors include $`s`$ or $`s'`$.
No earlier triple addition has either of them as a neighbor.

Here and below the neighbors at an addition are its earlier
neighbors. Up to but excluding $`v`$, we have

```math
B_{ij}=g_i^t A g_j
```

for a symmetric matrix $`A`$ on the coordinate space so far,
with $`A g_p=0`$ for all additions $`p`$ at triples. Initially
$`A`$ is diagonal with the entries $`\theta(e_i)`$. At a pair
extend it by (17) on the coordinate vertices. This preserves all
the assertions since the new column on old indices is a sum of
two old columns. At a triple $`p`$ before $`v`$, apply the map
$`[z_i]\mapsto g_i`$ to (19). The two equal rows at $`s,s'`$
cancel, and earlier triple rows vanish. This gives $`A g_p=0`$,
as required by (18).

Now put $`x=g_v`$ and $`\eta_i=x^t g_i`$. The same reading at
$`v`$ gives

```math
Ax=x,\qquad \eta_i=\sum_{j\in N(v)} B_{ij}. \tag{21}
```

In particular $`\eta_p=0`$ at every earlier triple addition.
We need a stronger fact.

### Changing one coefficient

For **every neighbor** $`c`$ at **every** earlier triple addition
$`p`$, we have $`\eta_c=0`$.

To see this, restrict coordinate vectors to the coordinates before
$`p`$, denoting restriction by a bar. Use $`A_0`$ for the matrix
on those coordinates at that time. For each $`c\in N(p)`$ put
$`u_c=A_0 g_c`$ and $`d_c=B_{cc}`$, suppressing trailing zeros.
Then

```math
\sum_{c\in N(p)}u_c=0,\qquad g_p^t u_c=0,\qquad g_p^t g_p=1.
```

Change (18) at $`p`$ to (17) for the pair omitting $`c`$. Write
$`\Delta`$ for the difference in the scalar calculation. In column
$`p`$ this adds $`B_{ic}`$ at each $`i<p`$ and $`d_c`$ at $`p`$.
Indeed the old columns at the triple sum to zero, and
$`B_{ab}=B_{ac}+B_{bc}=B_{cc}`$ for the other two neighbors.

Set $`t_p=1`$, with $`t_i=0`$ at earlier vertices and at all
later triple additions. At subsequent pairs set $`t_i=t_a+t_b`$.
For $`i<p`$ and all $`j<v`$ we have

```math
\Delta B_{ij}=t_j B_{ic},\qquad
\Delta B_{pj}=B_{cj}+t_j d_c.
```

Both formulas follow by (17) and the zero off-diagonal in (18).
Later triples can have changed diagonals. Write $`b_r`$ for the
change of $`\theta(h_r)`$ at any triple $`p<r\le v`$. Subtract
the two equations (19), map to the coordinate vectors and restrict.
With $`t=\sum_{j\in N(r)}t_j`$ the result is

```math
t(u_c+d_c g_p)+\mathbf1_{r=v}\eta_c g_p+
\sum_{\substack{p<k<r\\ k\text{ added at a triple}}}
 b_k\left(\sum_{j\in N(r)} t^{(k)}_j\right)\bar g_k
=b_r\bar g_r. \tag{22}
```

Here $`t^{(k)}`$ is the same recursion starting at $`k`$. Indeed
the row at $`k`$ starts with only its changed diagonal and extends
by pair sums and zeros. Rows at later pair additions have zero
restricted coordinate vector. The term at $`p`$ uses
$`\sum_{j\in N(r)}B_{cj}=0`$ for $`r<v`$, and (21) for $`r=v`$.

If two of the three $`u_c`$ coincide, the third is zero and
all $`d_c`$ vanish. In fact the two equal columns give a common
diagonal equal to their mutual entry, which is zero since
$`\theta(h_p)=0`$. Dot (22) with $`g_p`$. Inductively
$`b_r g_p^t\bar g_r=0`$ for $`r<v`$. At $`v`$ the right side
still vanishes since $`g_p^t x=0`$, leaving $`\eta_c=0`$.

Otherwise the three $`u_c`$ are distinct and nonzero. Work with
all three changes, one for each $`c`$. Project (22) modulo the
line through $`g_p`$. At the first $`r`$ with $`t=1`$ the three
left sides would be the three distinct nonzero classes of $`u_c`$,
while the right sides have at most two values. Indeed at each
preceding step with $`t=0`$ we get inductively
$`b_r\bar g_r=0`$ modulo this line. So $`t=0`$ throughout.
Using (22) itself now gives $`b_r\bar g_r=0`$ for $`r<v`$.
Dotting at $`v`$ with $`g_p`$ again gives $`\eta_c=0`$.

### Locating the neighbors of the first triple

Write $`N=N(v)`$. At most one member of $`N`$ was added at a
triple, since those rows of $`B`$ are zero and
$`\sum_{\{i,j\}\subset N}B_{ij}=1`$.

Suppose first that none was. If $`N`$ contains a vertex added
at a pair, let $`w`$ be the latest such vertex, with parents
$`a,b`$. Write $`N=\{w,r,s_0\}`$. By (19) the new linear form
is in the old span, so (20) holds. Remove steps after $`w`$ by
injectivity and read $`z_w^3`$ there. This gives

```math
g_a+g_b+g_r+g_{s_0}=0.
```

By (17) and (21) all coordinates of $`x`$ before $`w`$ are zero.
Hence $`g_r=g_{s_0}`$ and $`g_a=g_b`$. Distinct vertices with
equal vectors are either the original twins or include a vertex
added at a triple, so $`B_{ab}=0`$. But then
$`1=\eta_w=B_{ww}=B_{ab}`$, impossible. If all three neighbors
are initial, the table gives just one twin and two triangle
vertices, since the sum of the three mutual entries is one.

It remains that $`N=\{w,r,p\}`$ where $`p`$ was added at a triple.
Then $`B_{wr}=1`$. Since $`x^t x=1`$ and $`\eta_p=0`$, arrange
$`\eta_w=1,\eta_r=0`$. We have $`B_{ww}=0`$ by (21).
In the vector $`g_p`$ every coordinate belonging to an addition at
a pair with $`\eta_i=1`$ vanishes. Indeed recursively expanding
earlier triples uses only neighbors with $`\eta_i=0`$ by the
preceding argument.

If $`w`$ was added at a pair, $`y=x+g_w`$ is therefore supported
on the triangle. The triangle coordinate killed by $`\theta`$ has
a zero row throughout, so it is absent from $`x`$ by (21) and
from $`y`$ as well. Thus $`y^tAy=y^ty`$. But $`A g_p=0`$ gives

```math
1=B_{wr}=g_w^tAy=(x+y)^tAy=x^ty+y^ty=0,
```

a contradiction. Hence $`w`$ is initial. It must be a twin, since
the only triangle vertex of zero diagonal has a zero row.

In both cases $`x`$ is supported on the triangle and has odd weight.
Thus $`\eta_s=\eta_{s'}=1`$, which excludes both twins from all
earlier triples. This proves the claim.

### Keeping a coefficient of the squares

There are three choices of $`\theta`$. If any gives a nonzero
diagonal at a triple, its first occurrence must be at the **first**
triple using either twin. Choose a nonzero $`\theta`$ killing both
$`o`$ and the vector $`h_v`$ there, or just $`o`$ if there is
no such triple. By the claim all triple diagonals now vanish.

With these coefficient operations $`C`$ gives
$`\sum_i B_{ii}[z_i^2]`$. Initially this is nonzero by independence
of the three triangle squares. It stays nonzero by injectivity at
each step with new diagonal zero. At a pair with nonzero new
diagonal, cancellation would require $`[z_a+z_b]=0`$, hence
$`g_a=g_b`$. As above this forces $`B_{ab}=0`$, contrary to (17).
Thus $`C\ne0`$ at the end. $`\square`$

## Starting from an odd orientation count

**Theorem 38.** Suppose $`H`$ is 3-degenerate and there is a
specified vertex $`i`$ such that an odd number of orientations
of $`H`$ have indegree zero at $`i`$ and two at every other vertex.
Starting with $`H`$, add vertices arbitrarily at pairs and triples.
Then $`P_G`$ has a nonzero squarefree coefficient.

For example, take $`K_{3,3}`$ with an edge added within one part,
and take $`i`$ at one end of the added edge. All edges there
point out. The other end must receive one more edge from the
opposite part. There are three choices and each forces the rest.
This start has no $`K_5`$ minus an edge.

### Relations at a triple

Use the fourth-power quotient and brackets of Theorem 34. Write
$`D`$ for the ordinary graph polynomial just before adding $`w`$
at $`a,b,c`$. Put $`u=z_a+z_b`$, $`v=z_a+z_c`$, $`W=z_a+z_w`$,
and $`\Delta=uv(u+v)`$. In these coordinates the new polynomial is

```math
D\big(W^3+(u+v)W^2+uvW\big).
```

The change of coordinates preserves the fourth-power relations.
If $`[z_w]'`$ depends linearly on old linear forms, then $`D`$ is
divisible by $`\Delta`$ in the fourth-power quotient. Indeed the
multiplier giving the dependence can be taken to be $`W+u+v`$
by reading $`W^3`$. Hence
$`D(u^2+uv+v^2)=D\Delta=0`$. If instead $`[z_w^2]'`$ depends
linearly on old squares, the multiplier can be taken to be
$`W^2+uv`$, again by reading $`W^3`$. Hence
$`D\Delta=Du^2v^2=0`$. This gives

```math
D\in (u^3,v^3,\Delta).
```

Here are the two annihilator calculations. In each case expand
in $`u,v`$ with all other variables as coefficients. Killing
$`\Delta`$ leaves only multiples of $`u^2+uv+v^2`$ in degree
two, and in degree three it leaves the span of $`u^3,v^3,\Delta`$.
Degrees zero and one vanish. Both extra equations kill the
degree-two term. Killing $`u^2+uv+v^2`$ also kills the coefficients
of $`u^3,v^3`$, and in degree four leaves just the span of
$`u\Delta,v\Delta`$. All higher degrees are multiples of
$`\Delta`$. For the second calculation the ideal
$`(u^3,v^3,\Delta)`$ already contains all terms of degree four
or higher since $`u^2v^2=u\Delta+u^3v`$.

### What survives modulo cubes

Return to the original coordinates and reduce further modulo the
individual cubes. In the linear case the enlarged polynomial is
zero there. Indeed $`\Delta`$ times the three new edge factors
is the Vandermonde on four vertices. In the square case every
surviving term has exponent two at $`w`$. For instance

```math
(z_a+z_b)^3(z_w+z_a)(z_w+z_b)
=(z_a+z_b)^3z_w^2
```

modulo cubes, and likewise for $`v^3`$.

Consequently on any 3-degenerate graph with $`D_H`$ nonzero
modulo cubes the $`[z_i]`$ are independent. Otherwise take the
last vertex of a relation in a degeneracy order. Remove the later
vertices by injectivity. The last vertex needs three earlier
neighbors, and the linear case contradicts survival modulo cubes
even after restoring the later vertices. The same reasoning shows
that in any nonempty relation among $`[z_i^2]`$ the last member
has exponent two in **every** term surviving modulo cubes. Here
zero or one earlier neighbor gives independence by the leading
power, and two would give a linear dependence at its two neighbors.

### Applying the matrix argument

In Theorem 38 we have $`m(H)=2|V(H)|-2`$. Start the matrix of
Theorem 37 by taking the coefficient of all the edges of $`H`$,
so the entries are scalars from the beginning. Explicitly

```math
B_{ij}=\left[\prod_{k\in H}z_k^2\right] D_H z_i z_j,
```

where the brackets here indicate coefficient extraction. At
least one diagonal is nonzero by hypothesis. Thus $`D_H`$
survives modulo cubes, and $`\sum B_{ii}[z_i^2]\ne0`$. Indeed
each included vertex has exponent **zero** in some surviving
term, ruling out the relation just described.

Assume again that $`L`$ stays zero. Use one coordinate per starting
vertex and one per addition at a pair. The starting $`g_i`$ are now
all unit vectors by linear independence, and $`A`$ starts at $`B`$.
If there is a first triple addition with nonzero diagonal, (19)
through (22) apply unchanged, with no twin rows to cancel. In
particular $`\eta_c=0`$ for every neighbor at an earlier triple.

As in Theorem 37, at most one neighbor at this first triple was
added at a triple. If there is one, write the neighbors as
$`w,r,p`$ with $`p`$ added at a triple and $`\eta_w=1`$,
$`\eta_r=0`$. Now $`g_p`$ vanishes at **all** coordinates with
$`\eta_i=1`$, by expanding recursively to unit vectors. Thus
$`x=g_w+g_r+g_p=g_w`$ since the support of $`x`$ is precisely
those coordinates. This gives $`g_r=g_p`$ and $`B_{wr}=0`$,
contrary to $`B_{wr}=1`$.

With no such neighbor, the latest addition at a pair is excluded
by (20) exactly as in Theorem 37. The three neighbors must then
all be in $`H`$. By (19) the new linear form depends on old ones.
The relation uses just the three neighbors and the new vertex.
We can therefore remove all intervening steps by injectivity,
adding this triple directly to $`H`$ first. By the linear case
$`D_H`$ is divisible by their $`\Delta`$. But the product of
$`\Delta`$ with $`z_a z_b+z_a z_c+z_b z_c`$ has just the six terms
permuting exponents $`0,2,3`$. Thus the sum of the three mutual
entries of $`B`$ vanishes, again a contradiction.

So every new triple diagonal is zero. The last argument of
Theorem 37 now preserves the nonzero coefficient of $`C`$.
$`\square`$

## Several vertices of indegree zero

**Theorem 39.** Let $`I`$ be an independent set, $`S=V\setminus I`$
and $`d_i=|N(i)\cap I|`$ for $`i\in S`$. Suppose $`d_i\le2`$.
For each $`i`$ with $`d_i=2`$, join its two neighbors in $`I`$ by
an edge, keeping parallel edges. Suppose this multigraph admits
an order with at most two earlier edges at each vertex.
The following two conditions suffice for a nonzero squarefree
coefficient of $`P_G`$.

1. In some spanning subgraph, an odd number of orientations have
   indegree zero on $`I`$ and two on $`S`$.
2. In $`G`$ itself some indegree vector occurs an odd number of
   times, with entries zero on $`I`$, at most two on its neighbors
   and at most three elsewhere.

One orientation count in the whole graph can give both conditions.
Once they hold, we may add vertices at any pairs or triples in
$`S`$, including newly added vertices in $`S`$ as we go. Use just
two new edges in the first test and all new edges in the second,
always prescribing the full new degree as indegree.

For instance take $`I=\{v_1,\ldots,v_k\}`$ with cyclic indices,
$`k\ge3`$. For each $`j`$ add a triangle $`v_j x_j y_j`$ and the
edge $`x_j v_{j+1}`$. The auxiliary multigraph is a cycle. With
all edges pointing out of $`I`$, we must direct $`x_j y_j`$ toward
$`y_j`$ to get indegree two throughout $`S`$. This gives exactly
one orientation before any additions.

### Removing one vertex

Work over $`\mathbb F_2`$, with separate variables of fourth power
zero. Some can already have square zero. Write $`v`$ also for
the variable at the vertex being removed, with $`v^4=0`$. Let
$`A`$ be its neighbors' variables of fourth power zero and $`B`$
those of square zero. We claim that for $`|B|\le2`$,

```math
\prod_{b\in B}(v+b)\prod_{a\in A}(v+a)(P+v^2 Q)=0
\quad\Longrightarrow\quad
Q\in (b:b\in B)+(a^2:a\in A), \tag{23}
```

where $`P,Q`$ are independent of $`v`$. Other variables play no
role and may even be set to zero.

Write $`Y_j`$ for the coefficient of $`v^j`$ after omitting the
product over $`B`$. Put $`e=\prod_{a\in A}a`$, and write $`e_r`$
for the sum of products omitting $`r`$ elements of $`A`$. Then

```math
Y_0=eP,\qquad Y_1=e_1P,\qquad Y_2=eQ+e_2P.
```

Take constant terms in $`B`$, denoted by a bar. Always
$`\bar Y_0=0`$ by the coefficient of $`v^{|B|}`$. Thus
$`\bar P\in J=(a^3:a\in A)`$. It suffices to show
$`\bar Y_2\in J`$, since then $`e\bar Q\in J`$.

For $`|B|\le1`$ we have $`\bar Y_2=0`$ by the same calculation
two degrees higher. For $`B=\{b,c\}`$ put $`s=b+c`$ and $`p=bc`$.
The coefficients of $`v^2,v^3`$ give

```math
Y_0=sY_1+pY_2,\qquad Y_1=sY_2+pY_3.
```

Since $`s^2=sp=0`$ we get $`Y_0=pY_2`$. Take the coefficient
of $`b`$ with $`c`$ absent. In $`P`$ this coefficient lies in
$`J`$ since $`eP=pY_2`$. In $`Y_1=e_1P`$ it therefore also lies
in $`J`$, and the second equation identifies it with $`\bar Y_2`$.
This proves (23).

The limit of two in (23) is sharp. For $`A`$ empty and
$`B=\{b,c,d\}`$, take $`P=bc+bd+cd`$ and $`Q=1`$. Multiplication
by $`(v+b)(v+c)(v+d)`$ gives zero.

### Isolating a product of squares

Suppose $`F`$ is a linear combination of products of distinct
$`z_i^2`$ in the fourth-power quotient, and $`D_G F=0`$. Under
condition 2 the coefficient of $`\prod_{i\in I}z_i^2`$ in $`F`$
must vanish.

Indeed, go through $`I`$ in the specified order. At each step
factor out the edges incident to the current vertex $`v`$ from
the remaining graph polynomial. Apply (23), taking the coefficient
of $`z_v^2`$ in the remaining multiplier. We still have a zero
product after deleting $`v`$ and changing the bounds on its
neighbors. At the first visit to a neighbor we kill its square.
At a second visit we set it to zero. No third visit occurs,
and $`|B|\le2`$ counts the earlier edges at $`v`$.

At the end $`D_{G-I}`$ survives under these bounds by condition 2.
Indeed setting the variables of $`I`$ to zero in $`D_G`$ gives
$`D_{G-I}\prod_{i\in S}z_i^{d_i}`$. In the remaining multiplier
the constant term is the desired coefficient, so it is zero by
homogeneity of $`D_{G-I}`$.

Now take in (16) the coefficient of the product of the edges of
the subgraph in condition 1, with $`t=0`$. This is $`D_G F`$
where the coefficient of $`\prod_{i\in I}z_i^2`$ in $`F`$ is
the parity in condition 1. Indeed $`\prod_{i\in S}q_i`$ assigns
two edges to each such vertex. The coefficient is one, so the
product is nonzero. $`\square`$

[core]: three-core.md#reducing-to-the-3-core
[ten]: three-core.md#ten-independent-cycles
[cuts]: cut-criterion.md#a-cut-criterion-for-arbitrary-lists
[paired]: gaussian-integrals.md#adding-pairs-of-vertices
[digits]: binary-digits.md#assigning-comparisons-to-binary-digits
[shift]: coefficient-tests.md#multiplying-before-taking-coefficients
[four]: degree-four.md#maximum-degree-four
[three]: #three-earlier-neighbors
[cone]: universal-vertex.md#adding-a-universal-vertex
[mix]: #mixing-two-and-three-earlier-neighbors
[pair-forest]: #choosing-pairs-in-a-forest
[linear-test]: #a-linear-test-for-mixed-additions
[two-short]: #two-edges-short-of-the-maximum
[paths]: #routing-pairs-along-paths
[five-start]: #arbitrary-mixtures-starting-at-five-vertices
[odd-start]: #starting-from-an-odd-orientation-count
[several]: #several-vertices-of-indegree-zero
