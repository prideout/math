# Binary digits and internal edges of a cut

- [Overview](#overview)
- [Assigning comparisons to binary digits](#assigning-comparisons-to-binary-digits)
- [Keeping the first bit fixed](#keeping-the-first-bit-fixed)
- [Averaging with prescribed bits](#averaging-with-prescribed-bits)
- [Matching certificates at a maximum cut](#matching-certificates-at-a-maximum-cut)
- [A connected set of unused edges](#a-connected-set-of-unused-edges)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation.

For graphs of arbitrary chromatic number we can [assign the comparisons to
binary digits][digits]. This works, for example, when the gaps of each 2-adic
valuation occur on a forest after representing the vertex lists by edges to
one extra vertex. A [second parity test][fixed-bit] uses pairs of cycle
switches.

There is also a [Fourier argument][average]. For instance, if all gaps are odd
in a common unit, it suffices to route each edge inside the two sides of a cut
along a path of crossing edges, with no shared edges between paths.

We can also use [matching certificates at a maximum cut][match-cut]. When the
two vertex gaps on a matched edge differ, we can separate terms that could
otherwise cancel in the average.

For odd edge gaps and even vertex gaps a [connected set of unused
edges][connected-unused] allows a cut one short of maximum. This gives a
stronger coefficient question for arbitrary lists.

**Builds on** the [cut criterion][cuts], [Theorem 7][maxcut] on maximum cuts,
the [parity question][parity] and the certificates on [at most eleven
vertices][eleven].

## Assigning comparisons to binary digits

Let $`G^+`$ be obtained by adding one new vertex $`*`$ adjacent to
every original vertex. Regard the vertex label at $`v`$ as the label
of $`v*`$. We still only compare totals on the original edges.

**Theorem 13.** Suppose all gaps in some common unit are positive
integers, with arbitrary real offsets. Give a label with gap $`a`$
the level $`v_2(a)`$. If every level induces a forest of edges in
$`G^+`$, then List 1-2 holds for this assignment.

There is no restriction on $`G`$. For example, each level can be
a matching, or we can take any ordering of $`V(G^+)`$ and give
all edges with the same earlier endpoint their own level. In the
latter construction each level is a star.

### A rank test

Work over $`\mathbb F_2`$. For a level $`k`$, form a matrix $`M_k`$
whose rows are the comparisons and whose columns are the labels at
that level. Its entry at $`uv,f`$ is one if $`f`$ meets exactly
one of $`u,v`$, and zero otherwise. In particular $`uv`$ cannot
control its own comparison.

It suffices that every $`F\subseteq E(G)`$ satisfies

```math
\sum_k\,\mathrm{rank}\,M_k[F,:]\ge |F|. \tag{5}
```

Indeed, for each edge we can choose one of its rows, in one of the
matrices, so that within each matrix the chosen rows are independent.
Here is a proof. View the row spaces as separate summands of a direct
sum. Each edge offers a set of vectors, one per level. Condition (5)
says that the vectors offered by any set of edges span at least as
many dimensions as there are edges in the set.

Induct on the number of edges, the cases of zero and one being clear.
If a nonempty proper subset attains equality, first choose independent
representatives there. They span the entire space offered by the
subset. Pass to the quotient by that space. The same condition holds
for any set of remaining edges, by applying it before the quotient to
their union with the tight subset. Apply induction again and lift.
If there is no such subset, pick any nonzero representative for one
edge and quotient by its span. All nonempty subsets of the remaining
edges had at least one dimension to spare, so induction applies.

Start all labels low. Process the levels in increasing order. At
level $`k`$ we want bit $`k`$ of the floors of the two totals to
differ on every edge assigned to this level. Changing a label here
adds an odd multiple of $`2^k`$ to each affected total. This toggles
bit $`k`$ and leaves lower bits alone, even at negative totals. The
desired changes of the comparisons therefore give a linear system
in the choices at level $`k`$, with the chosen rows as its matrix.
Row independence gives a solution for any right hand side. No later
level changes these bits. This proves the test.

### Counting the possible rank losses

Fix a set $`F`$ of comparisons. Keep only the columns for edges of
$`F`$ and for the vertex labels at their endpoints. These columns
split over the connected components of $`F`$, since the new vertex
has no total to compare. Consider one component with vertex set $`U`$,
$`r`$ vertices and $`q`$ edges.

Before taking differences, a column is the incidence vector on $`U`$
of an edge of $`G^+`$ with the new coordinate omitted. Within each
level these columns are independent. A nonempty subset summing to
zero would be a forest in which only the new vertex could have odd
degree, impossible since a nonempty forest of edges has at least
two leaves.

Taking differences along the $`q`$ edges has kernel the constant
vectors on $`U`$. Thus at most one dimension is lost at a level,
and only when the all-ones vector belongs to the span. Fix any
$`v\in U`$. Such a level must contain a retained column meeting
$`v`$. There are only $`1+\deg_F(v)\le r`$ such columns in total,
using simplicity of the graph. Starting from $`q+r`$ columns we
therefore retain at least $`q`$ dimensions summed over the levels.
Adding the components proves (5) and Theorem 13. $`\square`$

### Real gaps

We can first apply a rational-linear map on the rational span of all
labels. A separation of the images implies a separation of the original
totals by additivity. For example, suppose the distinct positive gap
sizes are linearly independent over the rationals, and for each size
the corresponding edges of $`G^+`$ form a forest. Map the sizes to
distinct powers of two, extending them to a basis and mapping the
other basis elements to zero. The theorem applies.

The rank test alone cannot treat general lists. With just one level
all the rows come from differences on the original vertices, so their
rank is at most $`|V(G)|-1`$ for a nonempty graph. Even one cycle
already makes (5) fail.

## Keeping the first bit fixed

The rank test can lose a lot when many gaps are odd. There is still
freedom after prescribing the first bit. We can switch all the labels
on a cycle of odd gaps. To use this freedom, we look at the next
digit and keep track of products of **pairs** of such switches.

Here is the simplest form of the test. We allow arbitrary offsets.

**Theorem 14.** Suppose all vertex and edge gaps are odd integers in
some common unit. Choose a cut, let $`H`$ be the spanning graph of the
edges within its two sides and put $`d=|E(H)|`$. Compute the set
$`W_H`$ from the [parity question][parity], using $`H`$ in place of
$`G`$. It suffices to find a set $`S`$ of $`2d`$ edges of $`G`$ such
that an odd number of orientations of $`S`$ have indegree vector
$`2\alpha`$ for some $`\alpha\in W_H`$.

Here the edge set being oriented need not even contain $`E(H)`$.
For example, a triangle has $`d=1`$ at a maximum cut. If $`uv`$ is
the internal edge and $`w`$ the third vertex, take $`S=\{uv,uw\}`$.
The only qualifying orientation points both edges to $`u`$.

### The coefficient after a parity choice

We prove a test that also allows even gaps. Scale all gaps to positive
integers. Work with the floors of the totals throughout. Each label
change adds an integer, so the floor just changes the initial offset.
An inequality between floors suffices for the original problem.

Start with any assignment. The first bits of its totals give the two
sides of a cut. We will preserve these bits, so we need only compare
the endpoints of the $`d`$ edges of $`H`$ inside the sides. Put
$`q_v=(s_v-p_v)/2`$, where $`s_v`$ now denotes the integer total and
$`p_v`$ its first bit. We want $`D_H(q)\ne0`$.

Use the graph $`G^+`$ from Theorem 13. Write $`z_*=0`$ and
$`L_{ij}=z_i+z_j`$, so $`L_{v*}=z_v`$. Choose

- a set $`T`$ of labels of even gap, and
- $`2k`$ cycles $`C_1,\ldots,C_{2k}`$ in the odd-gap edges of
  $`G^+`$, where $`|T|+k=d`$.

The cycles may overlap. Form the following polynomial over
$`\mathbb F_2`$, summing over all partitions of the cycle indices
into pairs.

```math
Q(z)=\prod_{f\in T} L_f
 \sum_{\pi}\ \prod_{\{i,j\}\in\pi}
      \left(\sum_{f\in C_i\cap C_j}L_f\right).
```

**Test.** It suffices that

```math
\sum_{\alpha\in W_H}[z^\alpha]Q(z)=1
\quad\text{in }\mathbb F_2. \tag{6}
```

*Proof.* Introduce a Boolean variable for switching each cycle, and
one for switching each label in $`T`$. A label switched twice returns
to its original value. At every vertex each cycle meets an even
number of incident labels, as required to preserve parity.

Regard every function of the switches as its unique multilinear
polynomial over the rationals, reducing squares of variables to the
variables themselves. Uniqueness follows by evaluating on subsets
of the switches in increasing order of size. Write $`q_v`$ in this
form.

1. A switch in $`T`$ occurs only as a linear term, with coefficient
   the signed half-gap at each endpoint.
2. A monomial on $`j\ge2`$ cycle switches has coefficient divisible
   by $`2^{j-2}`$. Indeed, the parity of the sum of Boolean variables
   $`t_i`$ is $`(1-\prod_i(1-2t_i))/2`$. Multiply by the signed
   gap and divide by two once more for $`q_v`$. In particular, the
   coefficient of $`t_it_j`$ modulo two counts the common labels
   of $`C_i,C_j`$ incident to $`v`$.
3. The constant and linear coefficients are integers since $`q_v`$
   is integer-valued.

Let $`h`$ be the minimum valuation defining $`W_H`$. Extract the
coefficient of the product of **all** switches in $`D_H(q)`$. Divide
by $`2^h`$ and by the product of the signed half-gaps in $`T`$. We
claim that the result is an integer whose parity is (6).

Consider a term $`c_\alpha\prod_v q_v^{\alpha_v}`$. It uses $`d`$
factors. For each vertex and each monomial chosen from $`q_v`$, let
$`r`$ count its occurrences. Grouping equal choices gives the
multinomial multiplier $`\alpha!/\prod r!`$. Write $`R`$ for the
sum of $`r-1`$ over the distinct choices used, keeping different
vertices separate. The factorials in the denominator cost at most
$`R`$ factors of two.

Among the $`d-R`$ distinct choices we must see every switch in
$`T`$. Factor out the signed half-gaps as claimed. At most $`k-R`$
distinct choices remain to cover all $`2k`$ cycle indices. By item 2
their coefficients supply at least $`2R`$ factors of two, since a
choice of degree $`j`$ supplies at least $`j-2`$. After division by
$`2^h`$ the result is an integer, and it is even whenever $`R>0`$.

For an odd contribution we must therefore have $`R=0`$ and
$`\alpha\in W_H`$. Each cycle choice must have degree exactly two.
A higher degree would give another factor of two, and a lower degree
would not leave room to cover all indices. The pairs are disjoint.
Assigning the members of $`T`$ and the pairs to vertices with these
multiplicities gives precisely $`[z^\alpha]Q`$, by items 1 and 2.
This proves the claim. A nonzero multilinear coefficient ensures a
nonzero value at some Boolean assignment. $`\square`$

### Recovering the orientation test

When all gaps are odd, first set the bits for the desired cut using
the vertex labels. Use $`T=\varnothing`$ and take the triangle
$`*ij*`$ for each $`ij\in S`$. The only label two distinct triangles
can share is a vertex label at a common endpoint of their edges.
So a contributing partition in (6) pairs the edges at their heads.
Conversely an orientation with indegree $`2\alpha_v`$ at $`v`$ has
an odd number of such pairings there. Pair the first edge with any
of the other $`2\alpha_v-1`$ edges and continue. This proves
Theorem 14. $`\square`$

### A related test with no assumption on the gaps

The even indegrees in Theorem 14 also arise in the original
squarefree coefficient problem. This time compute $`W`$ for **all**
of $`G`$. Let $`p`$ be the minimum number of odd entries of a vector
in $`W`$.

**Proposition.** Choose a vertex set $`U`$ of size $`p`$ and an edge
set $`S`$ of size $`m-p`$. Count the orientations of $`S`$ with
all indegrees even such that adding one at each vertex of $`U`$
gives a vector in $`W`$. An odd count implies a nonzero squarefree
coefficient of $`P_G`$, and hence List 1-2 for arbitrary real lists.

*Proof.* Work over $`\mathbb F_2`$ with the squares of all vertex
and edge variables set to zero. For a list $`L`$ of variables write
$`e_j(L)`$ for the sum of all products of $`j`$ different entries.
Let $`X_v`$ be the list of edge variables at $`v`$. Form

```math
R=\sum_{\alpha\in W}\prod_v e_{\alpha_v}(y_v,X_v).
```

This is the reduction of the squarefree part of $`P_G`$ **after**
dividing its coefficients by $`2^h`$. Indeed each squarefree term
in a power of a sum of variables has coefficient the factorial of
the exponent.

Use new vertex variables $`w_v=y_v+\sum_{x\in X_v}x`$. This is an
invertible change in this ring, since in characteristic two every
linear form squares to zero. The identity
$`e_1(X_v)e_j(X_v)=(j+1)e_{j+1}(X_v)`$ follows by counting which
variable came first. Consequently

```math
\begin{aligned}
e_{2r+1}(y_v,X_v)&=w_v e_{2r}(X_v),\\ {}
e_{2r}(y_v,X_v)&=e_{2r}(X_v)+w_v e_{2r-1}(X_v),
\end{aligned}
```

where $`e_{-1}=0`$. Every odd entry thus forces a vertex variable.
To use just $`p`$ of them we must take precisely those forced, and
take the first term at every even entry. The coefficient of
$`\prod_{v\in U}w_v\prod_{e\in S}x_e`$ is now exactly the parity in
the proposition. If it is one then $`R\ne0`$ in the original
variables as well. $`\square`$

More generally, we can take $`U`$ of any size and $`|S|=m-|U|`$.
Require even indegrees just **outside** $`U`$, and still add one
at each vertex of $`U`$ before testing membership in $`W`$. These
parities are exactly all the coefficients of $`R`$ in the new
variables. The minimum size $`p`$ is useful because then every
indegree must be even.

### Cuts leaving a matching

**Corollary.** Suppose some cut leaves a matching $`H`$ inside the
two sides. Then List 1-2 holds for arbitrary odd integer gaps in a
common unit.

*Proof.* Work in one connected component at a time. Every orientation
of $`H`$ gives a different squarefree monomial of $`D_H`$ with
coefficient $`\pm1`$. Thus the test asks for an odd number of
orientations of $`S`$ giving each matched pair indegrees zero and
two, and every unmatched vertex indegree zero.

Contract the matched pairs to nodes, retaining parallel edges. If
there are unmatched vertices, choose a spanning forest rooted at those
vertices, one per tree. Take the edges of this forest together with
all matching edges for $`S`$. Each pair needs one incoming forest
edge, forcing the forest to point away from the roots. Direct the
matching edge toward the endpoint receiving that edge. This is the
unique qualifying orientation.

Now suppose the matching is perfect. If the 3-core is empty, use
[Theorem 4][core]. Otherwise the nodes meeting the 3-core induce a
multigraph of minimum degree at least three. A pair meeting the core
in just one vertex has at least three edges from that vertex into
other such nodes. A pair contained in the core has at least four.
At an endpoint $`v`$ of a longest path in this multigraph, at least
three edges go to vertices of the path. In particular they lead into
one component of the contracted graph minus $`v`$.

Choose three such edges and one edge from $`v`$ into each other
component. Take these edges, a spanning tree in each component, and
all matching edges except the one at $`v`$. This gives $`2d`$ edges.
Each node other than $`v`$ needs one incoming edge from outside its
pair. Hence each tree must receive exactly one edge from $`v`$, after
which its orientations are forced as before. Of the three edges into
the distinguished component, two must point back to $`v`$ and land
at the same original vertex. There are three ways to choose them if
all three meet the same vertex and one way otherwise. Both counts
are odd. $`\square`$

### A finite check

At least one maximum cut passes Theorem 14 for every connected
noncomplete simple graph through ten vertices. This is experimental
evidence about the test. The corresponding count for ten vertices
alone is 11,716,570 graphs up to isomorphism. The restriction to
noncomplete graphs matters. For instance no maximum cut of $`K_6`$
passes this test, though [Theorem 8][multipartite] applies.

Here is a way to repeat the check. Enumerate connected graphs with
[`geng`][nauty] and cuts up to complementation. For each maximum cut
expand $`D_H`$ by multiplying one factor at a time over the integers,
then compute $`W_H`$. Start with $`A=\{2\alpha:\alpha\in W_H\}`$.
Branch on the edges $`ij`$ of $`G`$ in any fixed order.

- Skipping the edge leaves $`A`$ unchanged.
- Including it replaces $`A`$ by the symmetric difference of
  $`A-\mathbf e_i`$ and $`A-\mathbf e_j`$, discarding vectors with
  negative entries.

Discard vectors exceeding any remaining degree. An empty set is a
failure, and reaching the zero vector is a success. Indeed, $`A`$
records exactly the residual indegree demands obtainable in an odd
number of ways from the included edges. Reaching zero automatically
uses exactly $`2d`$ edges.

The proposition for unrestricted lists also passes on all connected
noncomplete graphs through nine vertices, including 261,079 on nine
vertices. For this second check, group the vectors in $`W`$ with
$`p`$ odd entries by the set $`U`$ of their odd coordinates. Try
each group as the starting set $`A`$ after subtracting one on
$`U`$. The rest of the search is unchanged.

### A symmetry obstruction

Neither Theorem 14 nor the proposition with $`|U|=p`$ can work on
all connected noncomplete graphs. Take $`K_{23}`$ minus one edge.
[Theorem 8][multipartite] already settles this graph.

Let $`T`$ be the 21 vertices adjacent to everyone else. Color the
vertices with two colors according to the cut in Theorem 14, or
membership in $`U`$ in the proposition. Put $`F=E(G)\setminus S`$.
In both tests $`|F|\le12`$.

- In Theorem 14 a cut has size at most $`11\cdot12=132`$. Thus
  $`|F|`$ is at most $`2\cdot132-252=12`$.
- In the proposition the entries on $`T`$ of every vector in $`W`$
  are distinct. Swapping two of the corresponding variables negates
  $`D_G`$, so equal exponents would force the coefficient to vanish.
  Only 11 of the integers from zero to 22 are odd. Including the
  two other vertices gives at most 13 odd entries, and their number
  must be even since all the entries sum to 252.

There must be a nonidentity color-preserving involution of $`F`$
fixing every vertex outside $`T`$. Otherwise among components of
$`F[T]`$ having no edge of $`F`$ to the outside there are

- at most two isolated vertices, one per color, and
- at most one component of size two. Its ends must have opposite
  colors and two such components could be exchanged.

In counting edges of $`F`$, a component of $`r`$ vertices meeting
an edge to the outside contributes at least $`r`$ edges, including
that edge. A component of size $`r\ge3`$ contributes at least
$`r-1\ge2r/3`$. Allowing both isolated vertices and one component of
size two still requires at least

```math
1+\tfrac23(21-2-2)>12
```

edges, a contradiction.

The involution preserves $`G`$ and hence $`S`$. It pairs the
qualifying orientations without fixed points. Indeed the required
indegrees on vertices of $`T`$ of the same color are distinct. For
Theorem 14 use the same sign change argument on $`D_H`$ within
each side of the cut. For the proposition the addition of one is
the same within each color. Thus both counts are even. This does
not obstruct the [rooted forest question][parity], where we can
omit more edges.

## Averaging with prescribed bits

We give a different way to use the freedom left after choosing a cut.
The coefficient we look for will have the degree of the **internal**
graph polynomial, even if we use switches on long cycles.

Represent the vertex labels by edges to a new vertex $`*`$. As in
[Theorem 13][digits], call this graph $`G^+`$. Give the totals a bit
such that each label change either always toggles the bits at its
endpoints or always preserves them. Call the labels of the first
kind odd, and write $`O`$ for their graph on $`V\cup\{*\}`$. We
need no bit at $`*`$. For example, for integer gaps take the first
bit of the floor. More generally we can use a homomorphism to
$`\mathbb Z/2`$ on the group of all gaps, as in [Theorem 9][orders].

Take any **attainable** assignment of bits to the vertices. Let $`H`$
consist of the edges of $`G`$ with equal endpoint bits. Write
$`d=|E(H)|`$ and set $`z_*=0`$.

**Theorem 23.** Suppose there is a set $`T`$ of $`d`$ labels in
$`G^+`$ with

```math
\left\langle D_H,\prod_{ij\in T}(z_i+z_j)\right\rangle\ne0.
```

If every nonempty cut of $`O`$ has strictly fewer than half its
edges in $`T`$, the List 1-2 conclusion holds.

*Proof.* Start from a choice giving the desired bits. Write the label
on $`e`$ as $`c_e+h_e t_e`$, with $`t_e\in\{-1,1\}`$ and $`h_e\ne0`$,
choosing signs so the starting point has all $`t_e=1`$. The allowed
sets of sign changes are arbitrary on the even labels. On the odd
labels they must give even degree at every vertex, including $`*`$
by the handshaking lemma.

Take the uniform average of

```math
D_H(s)\prod_{e\in T}t_e
```

over these choices, where $`s`$ denotes the vector of totals.
After reducing $`t_e^2=1`$, a monomial of $`D_H(s)`$ indexed by
$`R`$ contributes its coefficient if $`R\triangle T`$ is a cut of
$`O`$, possibly empty, and zero otherwise. Indeed, a sign change
negating the product pairs the terms of the average. To avoid this,
$`R\triangle T`$ must contain no even label and meet every cycle of
$`O`$ evenly. These are exactly the cuts. In each component mark a
root zero and mark other vertices by the parity of the number of
edges of $`R\triangle T`$ on a path from the root. The cycle condition
makes this independent of the path.

For any nonempty cut $`K`$ of $`O`$,

```math
|T\triangle K|=d+|K|-2|T\cap K|>d.
```

Since $`D_H(s)`$ has degree at most $`d`$, only $`R=T`$ contributes.
Its coefficient is the displayed pairing times $`\prod_{e\in T}h_e`$,
by the calculation in [Theorem 6][cuts]. The average is nonzero,
so at some allowed choice $`D_H(s)\ne0`$. All comparisons outside
$`H`$ are settled by the bits. $`\square`$

### Routing the internal edges

Suppose all vertex labels are odd, so every assignment of bits is
attainable. Route each edge $`uv`$ of $`H`$ along a path from $`u`$
to $`v`$ of crossing edges. The paths must be edge-disjoint, and
each path must satisfy one of the following.

- All labels on the path are even.
- All labels on the path and the label on $`uv`$ are odd.

Then List 1-2 holds. In particular, for **all odd gaps** we need
only the edge-disjoint paths.

Indeed the path has even length, so $`z_u-z_v`$ is the alternating
sum of the forms $`z_i+z_j`$ along it. Expanding gives $`D_H`$ as
a combination of products using one edge of each path. At least one
has nonzero pairing with $`D_H`$. Each chosen odd edge lies on its
own cycle of odd edges obtained by closing the path with $`uv`$.
Each cut containing that edge also contains a second edge of the
cycle. These cycles are edge-disjoint. Moreover, every nonempty cut
of $`O`$ contains a vertex label, outside all those cycles. Thus the
inequality of Theorem 23 is strict.

There is a version using just cut sizes. Write $`B`$ for the crossing
edges. It suffices to have $`B_0\subseteq B`$ such that

```math
|\delta_H(S)|\le|\delta_{B_0}(S)|,\qquad
2|\delta_{B_0\cap O}(S)|<|\delta_O(S)|
\quad(\varnothing\ne S\subseteq V).
```

Here we identify graphs with their edge sets in intersections.
The first condition gives the same span argument as [Theorem 7][maxcut]
using only $`B_0`$. The second handles every product in that span.

### Using the internal edges themselves

Again let all vertex labels be odd. Take a maximum cut of the
odd edges of $`G`$, ignoring $`*`$. We can use $`T=E(H)`$ if
the pairing in Theorem 23 is nonzero. Indeed switching any
$`S\subseteq V`$ cannot increase the number of crossing odd edges,
so at most half the original odd edges leaving $`S`$ are in $`H`$.
The extra $`|S|`$ vertex labels give strictness for nonempty $`S`$.

For example, this works whenever $`H`$ is a forest with an even
number of edges in every component. Modulo two the pairing is the
determinant of $`M^\mathsf{T}M`$, with $`M`$ the vertex by edge
incidence matrix of $`H`$. Indeed the coefficient matrix on these
edge variables reduces to this matrix, and permanent and determinant
agree modulo two. On a tree the columns of $`M`$ are independent by
leaf deletion and span the vectors with even coordinate sum. Their
orthogonal complement consists of constant vectors. On an odd number
of vertices these spaces meet only at zero, as needed. $`\square`$

## Matching certificates at a maximum cut

Suppose all gaps are odd integers in a common unit. Take a maximum
cut and let $`H`$ consist of the internal edges. A *matching
certificate* on $`H`$ is a matching $`M`$ in $`H`$ and one endpoint
$`y_e`$ per matched edge such that

```math
\left\langle D_H,\,
 \prod_{ij\in E(H)\setminus M}(z_i+z_j)
 \prod_{e\in M}z_{y_e}\right\rangle\ne0.
```

**Theorem 70.** Given such a certificate, List 1-2 holds unless
some nonempty collection of matched edges satisfies both conditions.

1. On each of these edges the two vertex gaps are equal.
2. Moving all their endpoints across the cut gives a maximum cut
   again.

Moving every vertex counts. In particular it suffices that all
matched edges with equal vertex gaps are on one side of the cut.
Indeed moving a set $`S`$ from just one side decreases the cut
size by the sum over $`S`$ of crossing degree minus internal degree,
plus twice the number of internal edges in $`S`$. Each summand
is nonnegative and a whole matched edge makes the decrease positive.

For example, let the internal graph of a maximum cut have only cliques and
components of order at most nine other than $`C_5`$. These have matching
certificates by the [clique argument](three-core.md#cliques) and the [finite
check][eleven]. Thus we can take arbitrary odd edge gaps if the vertex gaps
are odd and differ along every internal edge on one specified side. The
offsets are arbitrary.

### Allowing some even edges

Use the bits of [Theorem 23][average], with all vertex labels
odd. Write $`B`$ for the odd edges of the original graph. Choose
any bits for the totals, with internal graph $`H`$. In the
certificate we may replace $`E(H)`$ in the test product by any
edge set $`F`$ of the same size, keeping $`D_H`$. Require
$`M\subseteq F\cap B`$ and

```math
f(S)=|\delta_B(S)|-2|F\cap\delta_B(S)|\ge0
\qquad(S\subseteq V).
```

Replace condition 2 by $`f(S)=0`$ on the set of endpoints.
The original case takes $`F=E(H)`$, when $`f`$ is the loss in
cut size. We can also take $`F=E(H)`$ for a maximum cut of the
odd edges, provided the matched edges are odd.

### Which terms can cancel

*Proof.* Use signs $`t_e`$ and signed half-gaps $`h_e`$ as in
Theorem 23, starting at any assignment giving the chosen bits.
Denote the signed half-gap at a vertex $`i`$ by $`h_i`$.
For $`A\subseteq M`$ let $`V(A)`$ be its endpoint set. Put

```math
\mathcal A=\{A\subseteq M:f(V(A))=0\},\qquad
F_A=F\triangle\delta_B(V(A)).
```

Each $`F_A`$ for $`A\in\mathcal A`$ still contains $`M`$, has size
$`|F|`$ and satisfies the cut inequality. Indeed its loss at
$`S`$ is $`f(V(A)\triangle S)`$.

Suppose there is no solution. For $`R\subseteq M`$ and
$`A\in\mathcal A`$, define an array indexed by choices of one
endpoint $`x_e`$ per edge in $`R`$. Write $`x^A`$ for these choices
reversed on $`A\cap R`$. The entry is

```math
P_A^R(x)=\left\langle D_H,\,
 \prod_{ij\in F_A\setminus R}h_{ij}(z_i+z_j)
 \prod_{e\in R}h_{x_e^A}z_{x_e^A}\right\rangle.
```

We claim that **fixing membership in $`A`$ outside $`R`$**, the
sum of these arrays over the remaining $`A\in\mathcal A`$ is zero.

Choose one such $`A`$ if there is one. Use the labels of its
displayed product as $`T`$ in the average of Theorem 23. Write
$`Y`$ for the selected vertices. The average vanishes by assumption.
Taking the symmetric difference of $`T`$ with the odd cut at $`S`$,
including the vertex labels there, increases its size by

```math
f(V(A)\triangle S)+|S|+2|\delta_R(S)|-2|Y\cap S|.
```

This is nonnegative. Outside the first term, an unmatched vertex
in $`S`$ contributes one, a pair in $`R`$ meeting $`S`$ once contributes
one or three, and a full pair contributes zero. Thus a term can
contribute only when $`S=V(J)`$ for some $`J\subseteq R`$ and
$`A\triangle J\in\mathcal A`$. Each such term has full degree and
contributes exactly $`P_{A\triangle J}^R(x)`$. This proves the claim.

### Separating the two endpoints

We may additionally fix membership on **any** edges of $`R`$ with
unequal vertex gaps and still get zero. Induct on the number of
these extra restrictions, simultaneously for every $`R`$. For the
next edge $`e=ij`$, split the previous sum into $`U_0+U_1=0`$
according to absence or presence of $`e`$ in $`A`$. Hold the other
endpoint choices fixed and view each sum as a vector of length two.

In the first group divide the entries by $`h_i,h_j`$, respectively,
and add. This restores the factor $`z_i+z_j`$, so multiplying by
$`h_{ij}`$ gives the sum for $`R\setminus\{e\}`$, with absence of
$`e`$ now fixed outside that set. It vanishes by induction. In the
second group the two divisors are interchanged. Hence

```math
(1/h_i,1/h_j)\cdot U_0=0,\qquad
(1/h_j,1/h_i)\cdot U_1=0.
```

The two rows are independent since $`h_i^2\ne h_j^2`$. As
$`U_0=-U_1`$, both sums vanish.

Finally take $`R=M`$ and require absence on all edges with unequal
vertex gaps. By the hypothesis only $`A=\varnothing`$ remains.
Its array has a nonzero entry by the certificate, a contradiction.
$`\square`$

## A connected set of unused edges

There is a different certificate for odd edge gaps and **even**
vertex gaps. It also gives a question about arbitrary gaps, since
the certificate itself is a squarefree coefficient.

For a connected graph $`J`$ seek $`U\subseteq E(J)`$ and
$`Y\subseteq V(J)`$ of either of the following forms.

- $`U`$ is a spanning tree and $`Y`$ omits just one vertex.
- $`U`$ is a connected spanning graph with one cycle and $`Y`$
  contains every vertex.

Require

```math
\left\langle D_J,\,
   \prod_{i\in Y}z_i\prod_{ij\in E(J)\setminus U}(z_i+z_j)
 \right\rangle\ne0. \tag{28}
```

**Question.** Does every connected simple graph admit (28)?
Either form gives List 1-2 on $`J`$ for arbitrary lists, by
the [squarefree coefficient argument][cuts]. Connectedness will
help when using $`J`$ inside another graph.

**Theorem 71.** Let $`G`$ be connected, with odd edge gaps and even
vertex gaps in a common unit. Suppose we can attain a partition
into even and odd floors of the totals whose cut has at most one
edge fewer than a maximum cut. It suffices that every component
of the internal graph $`H`$ admits (28).

In particular this works when each component has at most nine
vertices. We may also start each component with a single vertex,
a cycle, or a connected graph on at most nine vertices and attach
arbitrarily many cliques and odd cycles, one at a time, each meeting
what is already present at just one vertex.

### Which cuts are available

The parity of the number of odd floors is fixed. Every edge switch
toggles two floors and a vertex switch toggles none. This is the
only constraint. To reach a specified pattern of the right parity,
pair the vertices needing changes and switch along paths connecting
the pairs. Interior vertices are toggled twice on a path.

Thus on odd order we can take any maximum cut, interchanging its
two bits if necessary. On even order, if a maximum cut has the
wrong parity, we may move a single vertex whose crossing degree
exceeds its internal degree by at most one, when such a vertex
exists. Check (28) **after** this move.

### Why connectedness helps

*Proof.* Use the given bits in [Theorem 23][average]. Take the
union of the tests (28) over the components of $`H`$, writing $`U`$
for the union of the unused edge sets. The pairing factors, hence
is nonzero. Only original edges are odd. Moving $`S`$ across the
cut costs at least $`-1`$ edge by hypothesis. Thus

```math
|\delta_G(S)|-2|\delta_{H\setminus U}(S)|
\ge -1+2|\delta_U(S)|.
```

This is positive if $`S`$ cuts any edge of $`U`$. Otherwise it cuts
no edge of $`H`$, by connectedness in each component. The left
side then equals $`|\delta_G(S)|`$, positive on every nonempty
edge cut. This proves the theorem. $`\square`$

### Attaching blocks

On an even cycle use all vertices and omit all edges. The coefficient
in $`D_J`$ with all exponents one is $`\pm2`$, from the two cyclic
orientations. A single vertex uses the empty product.

Suppose we have (28) and attach a clique or odd cycle at $`r`$.
Extend $`U`$ by a Hamiltonian path in the new block starting at $`r`$,
and extend $`Y`$ by all new vertices. The resulting sets still have
the required form.

In the pairing, the exponents on the new vertices must agree.
The two factors for the block are homogeneous of the same degree,
so the exponents contributed at $`r`$ by that block must agree too.
In fact they must both be zero in every nonzero contribution.

- On a clique the matching exponents must be a permutation of
  $`0,\ldots,s-1`$, where $`s`$ is the size of the clique. In the
  test product this counts orientations with the path forced
  away from $`r`$. Only the transitive orientation in path order
  works, and $`r`$ has indegree zero.
- On an odd cycle the only edge factor in the test is $`z_r+z_j`$
  for the other end $`j`$ of the path. Choosing $`z_r`$ would give
  all exponents one, with coefficient zero in the cycle polynomial
  since the cyclic orientations cancel. Choosing $`z_j`$ gives zero
  at $`r`$ and two at $`j`$, with a unique orientation.

Hence there is no extra factorial at $`r`$. The old pairing is
multiplied by the nonzero block pairing. This proves the attachment
claim, including odd cycles started at a single vertex.

### A finite check

Here are counts for connected graphs, trying the second form of
(28) first. In every graph in the last column, the first form
worked for **every** choice of omitted vertex.

| Order | One cycle | Tree needed |
| ---: | ---: | ---: |
| 2 | 0 | 1 |
| 3 | 0 | 2 |
| 4 | 2 | 4 |
| 5 | 11 | 10 |
| 6 | 89 | 23 |
| 7 | 788 | 65 |
| 8 | 10,935 | 182 |
| 9 | 260,510 | 570 |

To reproduce, generate with `geng -qc n` and expand $`D_J`$ as in
[Theorem 53][eleven]. If every nonzero monomial has some exponent
zero, skip the one-cycle test. Otherwise try sets of $`n`$ edges
giving a connected spanning subgraph, stopping at the first success.
For the tree test use sets of $`n-1`$ edges instead. It helps to try
Hamiltonian paths first, with one extra edge in the one-cycle case.
Evaluate (28) by the same exponent decrements as in Theorem 53,
modulo $`1\,000\,000\,007`$. Before multiplying by factorials the
absolute coefficients are at most $`2^{m-n+1}`$, where $`m`$ is the
edge count. Indeed after fixing orientations outside a spanning tree,
an indegree vector forces all remaining orientations by leaf deletion.
Since $`m-n+1\le28`$ here, the initial zero test is exact.

[core]: three-core.md#reducing-to-the-3-core
[cuts]: cut-criterion.md#a-cut-criterion-for-arbitrary-lists
[parity]: coefficient-tests.md#a-parity-question-about-orientations
[maxcut]: cut-criterion.md#using-the-edges-of-a-maximum-cut
[eleven]: forest-certificates.md#eleven-vertices
[multipartite]: transfers.md#complete-multipartite-graphs
[orders]: bipartite-gaps.md#orders-on-the-totals-of-a-bipartite-graph
[digits]: #assigning-comparisons-to-binary-digits
[fixed-bit]: #keeping-the-first-bit-fixed
[average]: #averaging-with-prescribed-bits
[match-cut]: #matching-certificates-at-a-maximum-cut
[connected-unused]: #a-connected-set-of-unused-edges
[nauty]: https://pallini.di.uniroma1.it/
