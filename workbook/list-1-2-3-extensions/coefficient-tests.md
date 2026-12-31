# Orientation counts and coefficient tests

- [Overview](#overview)
- [A parity question about orientations](#a-parity-question-about-orientations)
- [An interpolation test](#an-interpolation-test)
- [Multiplying before taking coefficients](#multiplying-before-taking-coefficients)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation.

One possible route to the full conjecture is a [parity question about
orientations][parity]. There is a [stronger spanning question][integral-image]
in every degree.

An [interpolation test](#an-interpolation-test) uses the same orientation
counts. A [coefficient test][shift] for any prime starts by multiplying by a
monomial in the vertex sums. Modulo two it gives a test with [any set of odd
positions](#an-arbitrary-set-of-odd-positions), which is used for 3-degenerate
graphs and universal vertices, and leads to a [question about
squares](#a-question-about-squares).

**Builds on** the [pairing](cut-criterion.md#pairing-a-polynomial-with-itself)
for squarefree coefficients and [Theorem 4][core].

## A parity question about orientations

Let $`c_\alpha=[z^\alpha]D_G`$, $`\alpha!=\prod_i\alpha_i!`$ and let
$`v_2`$ count factors of two, with $`v_2(0)=\infty`$. Put

```math
h=\min_\alpha v_2(\alpha!c_\alpha),\qquad
W=\{\alpha:v_2(\alpha!c_\alpha)=h\}.
```

Every member of $`W`$ is an indegree vector of an orientation. Indeed,
in expanding $`D_G`$ we choose a head for each edge. The coefficient
$`c_\alpha`$ is a signed count of these orientations.

**Question.** Can we always choose a rooted spanning forest $`F`$ so
that an odd number of orientations of $`G`$ have indegree vector in
$`W`$ and point away from the roots on $`F`$?

This would imply the full List 1-2 Conjecture. To see why, define the
integer linear functional

```math
\lambda(Q)=2^{-h}\langle D_G,Q\rangle
=\sum_\alpha \frac{\alpha!c_\alpha}{2^h}[z^\alpha]Q.
```

It is integer-valued on polynomials with integer coefficients. Take

```math
Q_F=\prod_{i\text{ not a root}} z_i
    \prod_{ij\in E\setminus E(F)}(z_i+z_j).
```

The coefficient of $`z^\alpha`$ in $`Q_F`$ counts the orientations with the
prescribed heads on $`F`$. Modulo two, $`\lambda(Q_F)`$ therefore gives
precisely the parity in the question. If it is odd, the [rooted forest
coefficient](three-core.md#two-sufficient-conditions) is nonzero and has
valuation exactly $`h`$. This is the smallest valuation possible for any
nonzero squarefree coefficient.

Two cautions about the division by $`2^h`$ are useful. First, all the
original coefficients can be even. Second, $`W`$ can include vectors
with even $`c_\alpha`$. On the four-cycle, $`h=1`$ and the two cyclic
orientations contribute with the same sign to $`c_{(1,1,1,1)}`$.
For computation one can use

```math
v_2(\alpha!c_\alpha)
=m-\sum_i s_2(\alpha_i)+v_2(c_\alpha),
```

where $`s_2(k)`$ counts ones in the binary expansion of $`k`$. This
follows by summing $`\lfloor k/2^j\rfloor`$ over $`j\ge1`$.

**Example.** For $`K_n`$ the Vandermonde determinant gives all
permutations of $`0,\ldots,n-1`$ as $`W`$. Every corresponding
orientation is transitive. Delete the vertex of indegree zero and
repeat to recover its unique linear order. Prescribing a directed
Hamiltonian path fixes this order, so the count is one.

**Experimental check.** The parity question has a positive answer on
all connected simple graphs through eight vertices, including the
11,117 on eight vertices. This was a separate exploratory calculation.
Here is a way to reproduce the test. Expand $`D_G`$ one edge at a time
over the integers to get $`W`$. For each candidate $`F`$, start with
one copy of every vector in $`W`$. Subtract one from each nonroot
coordinate, discarding any vector with a negative entry. For each edge
$`ij`$ outside $`F`$, replace each vector by two copies, decrementing
coordinate $`i`$ on one and $`j`$ on the other. Discard negative vectors
and cancel identical vectors in pairs after every step. Success means
one copy of the zero vector remains. One can try forests in any order
and stop at the first success.

### Acyclic orientations can miss the minimum

It does not suffice to compute $`h`$ from degeneracy orders, or
even from all acyclic orientations. On the octahedral graph
$`K_{2,2,2}`$ with parts $`\{0,1\},\{2,3\},\{4,5\}`$, the
vector $`(3,3,2,1,0,3)`$ has coefficient one with the signs
$`z_i-z_j`$ for $`i<j`$. To see this, set $`z_4=0`$ and strip
its four incident factors. The remaining target has exponent
zero at $`3`$, so set $`z_3=0`$ as well. Up to the minus sign
from the factor $`z_3-z_5`$, we now need the coefficient of
$`z_0z_1z_2z_5^2`$ on the graph on $`\{0,1,2,5\}`$. Reading
the coefficients of $`z_0`$ and $`z_1`$ there gives
$`(z_2+z_5)^2(z_2-z_5)`$, whose coefficient of $`z_2z_5^2`$
is $`-1`$. The factorial valuation of the original vector is
four.

For any acyclic orientation the last three vertices in its
order have indegrees at least two, three and four, respectively.
They contribute at least five to the factorial valuation. The
bound is attained by taking vertices from the parts in order
$`A,B,B,C,C,A`$, with indegrees $`0,1,1,3,3,4`$.

The gap can be arbitrarily large on connected graphs. Join
$`k`$ copies by identifying all their vertices labeled $`4`$.
The coefficient from the displayed vector multiplies across the
copies, because the exponent of the shared vertex is zero. Its
factorial valuation is $`4k`$. An acyclic orientation restricts
to one on each copy, giving total valuation at least $`5k`$.
Combining the indegrees at the shared vertex can only increase
that sum, by integrality of the corresponding multinomial
coefficient.

### Why two linear conditions are insufficient

Reduce $`\lambda`$ modulo two. For every $`\beta`$ of degree $`m-1`$
we have

```math
\sum_{i\in V}\lambda(z^{\beta+\mathbf e_i})=0,
```

since $`D_G`$ is unchanged on adding the same number to all variables.
Also $`\lambda(z^\alpha)=0`$ unless $`\alpha`$ is an indegree vector.
In particular $`\sum_{i\in S}\alpha_i\ge e(S)`$ for every $`S`$.

These two properties alone do not suffice. Here is a small
computational obstruction on $`K_8`$. Define a functional $`\mu`$
over $`\mathbb F_2`$ on monomials of degree 28. Give $`z^\alpha`$
value one exactly when sorting $`\alpha`$ gives one of the following
strings of eight digits.

```text
12444445  03444445  22234555  12344446  01444456  12234556  12225556
02235556  01245556  01344466  01244566  01234666  02344447  01444447
```

This gives 48,608 vectors. In every string the first $`j`$ digits sum
to at least $`\binom j2`$. By Hall's theorem we can assign each edge to
one endpoint, giving each vertex exactly its specified indegree. For
the translation equation, decrement each positive coordinate of each
vector in turn and cancel equal outputs in pairs. Nothing remains.

Yet $`\mu`$ vanishes on all products of 28 distinct members of $`X_G`$.
Here are details for checking the finite calculation.

1. Generate the 436 graphs $`F`$ on eight vertices with at most eight
   edges up to isomorphism (`geng -q 8 0:8`). For each choose all
   sets $`S`$ of $`|E(F)|`$ vertices. There are 5,168 pairs. These
   cover every product up to renaming vertices, since $`F`$ records
   the omitted edge factors and $`S`$ the included vertex factors.
2. Start with the indicator vector of $`S`$. For each edge $`ij`$ of
   $`K_8-F`$, replace each vector by the two vectors obtained by
   incrementing coordinate $`i`$ or $`j`$. Cancel duplicates in pairs.
   Count the remaining vectors whose sorted form is in the table.
   The count is always even.

One can skip pairs in which two vertices with the same open neighborhood
in $`F`$ have the same membership in $`S`$. Swapping the vertices pairs
the orientations of $`K_8-F`$ without fixed points, since it reverses
the edge between them. This leaves 1,571 pairs to check.

In contrast the actual $`W`$ for $`K_8`$ consists of the permutations
of `01234567`. A general proof by parity needs to use more than these
two conditions.

### Identities from a common change of variable

There is a further constraint on $`W`$ which rules out this
obstruction. Write $`O`$ for the vertices of odd degree, and $`A`$
for the adjacency matrix of $`G`$ over $`\mathbb F_2`$. Let $`B`$
be the adjacency matrix of the clique on $`O`$, with zeros in all
other positions.

**Proposition.** Every $`\alpha\in W`$ has at least

```math
\tfrac12\max\big(\mathrm{rank}\,A,\ |O|,\
                       \mathrm{rank}(A+B)\big)
```

odd entries. For instance on $`K_8`$ it needs at least four. The
first string for $`\mu`$ has only two.

*Proof.* Work in the commutative ring over $`\mathbb F_2`$ with
variables $`u_v`$ whose squares vanish. For each vector $`\beta`$ of
nonnegative integers put

```math
L_\beta=\sum_{S:\,2\beta+\mathbf1_S\in W}\ \prod_{i\in S}u_i.
```

Thus we fix all but the lowest binary digit of every entry. We
claim the following polynomial identity in two parameters.

```math
L_\beta\prod_{i\in O}(1+a u_i)
        \prod_{ij\in E}(1+b u_i u_j)=L_\beta. \tag{3}
```

For any integer polynomial $`f`$ for which all
$`\alpha![z^\alpha]f`$ are divisible by $`2^h`$, read off

```math
\frac{\alpha!}{2^h}[z^\alpha]f\pmod2,
\qquad \alpha=2\beta+\mathbf1_S,
```

as the coefficient of $`\prod_{i\in S}u_i`$. Here $`h`$ stays fixed
at its value for $`D_G`$. This operation takes multiplication by
$`z_i`$ to multiplication by $`u_i`$. Indeed increasing an exponent
from $`k`$ to $`k+1`$ contributes the extra factor $`k+1`$, which
vanishes modulo two whenever it would change $`\beta`$.

Apply this operation to $`D_G(g(z_1),\ldots,g(z_n))`$, where
$`g(t)=t+at^2+ct^3`$. Substitution does not change the result
$`L_\beta`$. In $`g(t)^k`$ the term of degree $`k+1`$ has coefficient
$`ka`$ and gets the extra factor $`k+1`$. All higher terms gain at
least two consecutive factors and so vanish too.

On the other hand the substitution multiplies $`D_G`$ by the product
over edges of

```math
1+a(z_i+z_j)+c(z_i^2+z_i z_j+z_j^2).
```

In the new ring each factor becomes
$`(1+a u_i)(1+a u_j)(1+(c+a^2)u_i u_j)`$. Since
$`(1+a u_i)^2=1`$, putting $`c=b+a^2`$ proves (3).

For any symmetric zero-diagonal matrix $`M`$ over $`\mathbb F_2`$
write

```math
E_M(t)=\prod_{i<j}(1+t M_{ij}u_i u_j).
```

Equation (3) gives $`L_\beta E_A(t)=L_\beta`$. The even powers of
$`a`$ in the first product also give $`L_\beta E_B(t)=L_\beta`$,
since each set of $`2k`$ vertices of $`O`$ has an odd number of
pairings. Multiplying gives the same identity for $`A+B`$.

Suppose $`M`$ has rank $`2r`$. By an invertible linear change of
variables its quadratic form $`\sum_{i<j}M_{ij}u_i u_j`$ in this
ring becomes $`\sum_{j=1}^r x_j y_j`$. Indeed choose a nonzero
off-diagonal entry, split off its pair by row and corresponding
column operations, and repeat. The same change gives

```math
E_M(t)=\prod_{j=1}^r(1+t x_j y_j).
```

To check this for all coefficients, it suffices to check swaps and
adding one variable to another. Each factor affected by the latter
operation splits into two factors with a common variable, so their
cross term is zero. Repeated factors cancel in pairs.

Take any nonzero homogeneous $`L`$ satisfying $`L E_M(t)=L`$. Group
its terms by their variables outside the pairs and by the pairs
where exactly one variable is used, specifying which one. Suppose
there are $`s`$ such singletons. On the remaining $`r-s`$ pairs the
terms of this group use both variables on some $`d`$-set $`D`$ of
pairs, and neither elsewhere. Write $`c_D`$ for their coefficients.
Comparing positive powers of $`t`$ shows that

```math
\sum_{D\subseteq H,\,|D|=d} c_D=0\qquad (|H|>d).
```

If $`2d<r-s`$, fix $`D_0`$ and sum these equations over all $`H`$
containing the complement of $`D_0`$ among the remaining pairs.
Only $`c_{D_0}`$ occurs an odd number of times. Thus this whole
group is zero. Every nonzero group therefore has degree at least
$`s+2d\ge r`$.

Apply this to each nonzero $`L_\beta`$, homogeneous of degree
$`m-2\sum_i\beta_i`$. Finally $`B`$ has rank $`|O|`$, since
$`|O|`$ is even and on those coordinates the square of the clique
adjacency matrix is the identity. $`\square`$

### The next digit

The same calculation gives a constraint involving two digits. Write
$`L`$ for the graph Laplacian over $`\mathbb F_2`$. For every
$`\alpha\in W`$,

```math
\#\{i:\alpha_i\text{ odd}\}
+\#\{i:\lfloor\alpha_i/2\rfloor\text{ odd}\}
\ \ge\ \mathrm{rank}\,L.
```

To see this, use a ring with one square-zero variable $`u_{ij}`$ per
vertex $`i`$ and binary position $`j\ge0`$. Encode the divided
monomial $`z^\alpha/\alpha!`$ by the product of variables for the
one bits of $`\alpha`$. This respects multiplication modulo two, since
the product of two divided monomials picks up one binomial coefficient
at each vertex. This coefficient is odd exactly for addition with no
carries, by the formula for $`v_2(k!)`$. We may use any polynomials
with integer coefficients in the divided monomial basis.

Let $`R`$ encode $`2^{-h}D_G`$, so its terms encode precisely $`W`$.
In fact for every integer $`r\ge1`$,

```math
R\prod_{ik\in E}
  \left(1+b\prod_{j=0}^{r-1}(u_{ij}+u_{kj})\right)=R.
```

Use $`g(t)=t+b t^q/(q-1)!`$ for $`q=2^r`$. Substitution leaves the
encoding unchanged. Indeed the coefficient of $`b^s`$ in the
expansion of $`g(t)^k/k!`$ is

```math
\frac{t^{k-s}}{(k-s)!}\,
q^s\frac{(t^q/q!)^s}{s!}.
```

The last quotient is integral in the divided basis, since
$`(qs)!/((q!)^s s!)`$ counts partitions into $`s`$ blocks of
size $`q`$. Thus all terms with $`s>0`$ disappear. For an edge the
extra factor after substitution is

```math
1+b\sum_{a=0}^{q-1}
  \frac{z_i^a}{a!}\frac{z_k^{q-1-a}}{(q-1-a)!}
  \binom{q-1}{a}^{-1}.
```

These inverses have odd denominators, which are harmless modulo two.
The digits of $`a`$ and $`q-1-a`$ are complementary in the first
$`r`$ positions. This proves the identity.

For $`r=2`$ each edge factor splits into four elementary factors,
one per choice of an endpoint for each of the two digits. Indeed
terms sharing a variable vanish and the two disjoint pairings cancel.
The resulting product is $`E_M(b)`$ for

```math
M=\begin{pmatrix}0&L\\ {}L&0\end{pmatrix}
```

on the two sets of variables. Its rank is twice the rank of $`L`$.
Fix the higher digits and take any homogeneous part in these two
sets. The rank argument above gives the claimed inequality.

## An interpolation test

The same signed counts $`c_\alpha`$ have another use. We may test all
degrees up to $`m+n`$, even though the graph polynomial has degree
$`m`$.

**Lemma.** $`P_G`$ has a nonzero squarefree coefficient if and only if
some $`Q\in\mathcal P(X_G)`$ satisfies

```math
\sum_\alpha c_\alpha Q(\alpha)\ne0. \tag{4}
```

*Proof.* Work over the rationals modulo the squares of all the label
variables. If $`s_i`$ is the sum of the variables incident to $`i`$,
including $`y_i`$, then

```math
D_G(e^{s_1},\ldots,e^{s_n})=
\sum_\alpha c_\alpha \prod_i(1+\alpha_i y_i)
   \prod_{ij\in E}(1+(\alpha_i+\alpha_j)x_{ij}).
```

The series terminate by nilpotence. The left side is $`P_G`$ times a
unit, since $`e^u-e^v`$ is $`u-v`$ times a series with constant term
one. A coefficient on the right is exactly (4) for a sublist product.
This proves the equivalence by linearity. $`\square`$

For instance it would suffice to isolate one vector $`\alpha`$ with
$`c_\alpha\ne0`$. For each vertex we may forbid one value of $`z_i`$
and for each edge one value of $`z_i+z_j`$. If the chosen vector avoids
all forbidden values and every other vector with nonzero coefficient
hits at least one, take the product of the corresponding affine factors.
It belongs to $`\mathcal P(X_G)`$ by expansion.

The use of orientation counts can also be varied. Choose nonzero real
numbers $`r_e`$ and replace each factor in the exponential product by
$`e^{r_e s_i}-e^{r_e s_j}`$, working over the reals. The multiplier of
$`P_G`$ is still a unit, with constant term $`\prod_e r_e`$. Thus the
same test works on **weighted** indegree vectors, where each edge
contributes $`r_e`$ to its head and the signs of the orientations are
unchanged.

**Open step.** Is it always possible to isolate one vector, possibly
using weights? Even if isolation fails, the equivalence only needs a
nonzero signed sum.

## Multiplying before taking coefficients

The [unrestricted parity test][fixed-bit] uses a minimum valuation.
We can choose which exponents to examine more freely by first
multiplying by a monomial in the vertex sums. This works with any
prime and imposes no conditions on the lists.

Fix a prime $`p`$ and $`q=p^r`$ with $`r\ge1`$. Use the notation
$`c_\alpha=[z^\alpha]D_G`$, taking it to be zero if any entry is
negative. Put $`Y_i=(y_i,X_i)`$, the vertex variable and incident
edge variables. Work over $`\mathbb F_p`$ modulo the squares of all
these variables.

**Lemma.** Choose $`\delta\ge0`$ integral with
$`m+|\delta|=n(q-1)+qt`$. Put
$`\gamma(k)=(q-1)\mathbf1+qk`$. It suffices for List 1-2 that

```math
\sum_{\substack{|k|=t\\0\le k_i<p}}
 c_{\gamma(k)-\delta} \prod_i k_i!\,e_{\gamma_i(k)}(Y_i)
\ne0.
```

Here and below the conclusion is a nonzero squarefree coefficient of
$`P_G`$ over the integers.

*Proof.* Start over the integers. Substitute the sums $`s_i`$ of
the variables in $`Y_i`$ in $`z^\delta D_G`$. The term with
exponent vector $`d`$ contributes to the squarefree part

```math
c_{d-\delta}\,d!\prod_i e_{d_i}(Y_i),
```

still working modulo squares. We have

```math
v_p(d!)=\sum_{j\ge1}\sum_i\lfloor d_i/p^j\rfloor
\ \ge\ \sum_{j=1}^r
\frac{m+|\delta|-n(p^j-1)}{p^j}=:h'.
```

The right side is integral by the degree assumption. Equality
requires all remainders modulo $`q`$ to equal $`q-1`$ and all
entries to be less than $`pq`$. These conditions also suffice.
Thus precisely the $`d=\gamma(k)`$ in the lemma attain equality.

After dividing by $`p^{h'}`$ and reducing modulo $`p`$, the
factorials for such $`d`$ give a common nonzero constant times
$`\prod_i k_i!`$. Indeed in each factorial the nonmultiples of
$`p`$ contribute $`(p-1)!`$ per full block and the factorial of
the remainder. Divide the multiples by $`p`$ and repeat. The number
of full blocks in all steps is $`h'`$, and the bottom $`r`$ digits
are all $`p-1`$.

Hence the test implies that $`P_G\prod_i s_i^{\delta_i}`$ has a
nonzero squarefree coefficient. If $`P_G`$ vanished modulo squares,
so would this multiple. $`\square`$

### An arbitrary set of odd positions

Take $`p=q=2`$. For **any** vertex set $`U`$ with
$`m-|U|=2t`$, use $`\delta=\mathbf1_{V\setminus U}`$. Write
$`q_i=e_2(X_i)`$. The test reduces to

```math
\sum_{|T|=t} c_{\mathbf1_U+2\mathbf1_T}\prod_{i\in T}q_i\ne0
\qquad\text{in }\mathbb F_2[x_e:e\in E]/(x_e^2:e\in E).
```

Indeed $`e_3(Y_i)=s_i q_i`$, by counting the three choices of
the first edge in a triple. Thus every term has a common factor
$`\prod_i s_i`$. Multiplying an edge polynomial by this product
is injective, as seen from the coefficient of $`\prod_i y_i`$.

Equivalently, choose $`m-|U|`$ edges and count their orientations
with indegrees zero or two. Weight each count by the number of
orientations of **all** edges with the same indegrees increased
by one on $`U`$. An odd total suffices. This uses ordinary
orientation counts modulo two throughout, even when the exponent
vectors being tested do not belong to $`W`$.

### Forcing the exponents modulo three

**Proposition.** Let $`G`$ be connected. Write $`A`$ for the
vertices of degree at least four and $`B=V\setminus A`$.
Suppose the following hold.

1. Each vertex of $`A`$ has degree $`4,5,7`$ or $`8`$ in $`G`$.
2. Each component of $`G[B]`$ contains a cycle.
3. In each component of $`G[A]`$, the cycle rank plus the number
   of vertices of degree four or seven in $`G`$ is at most one.

Then $`P_G`$ has a nonzero squarefree coefficient. For example,
in maximum degree four, the third hypothesis just asks that the
vertices of degree four form an independent set.

*Proof.* If $`A`$ is empty use [Theorem 4][core]. Otherwise every
component of $`G[B]`$ has maximum degree at most three and has a
vertex of degree at most two. No induced subgraph can be cubic,
since it could have no edges leaving it. Order $`A`$ arbitrarily
first, then delete vertices of current degree at most two until
none remain. In the corresponding leading term of $`D_G`$, the
exponents $`\alpha_i`$ are the degrees at deletion and
$`c_\alpha=\pm1`$.

Take $`p=q=3`$ in the lemma and set

```math
\gamma_i=\begin{cases}
2 & i\in B,\\ {}
5 & \deg_G(i)\in\{4,5\},\\ {}
8 & \deg_G(i)\in\{7,8\}.
\end{cases}
```

Use $`\delta=\gamma-\alpha\ge0`$. Each $`\gamma_i`$ is the largest
of $`2,5,8`$ at most $`|Y_i|`$. Thus no other exponent vector
in the lemma can contribute. Increasing any entry would demand
more variables than are available there.

It remains to show $`\prod_i e_{\gamma_i}(Y_i)\ne0`$ modulo
three. Take all the vertex variables. We need to select edges with
a number of orientations of indegrees $`\gamma_i-1`$ nonzero
modulo three.

In each component on $`B`$ take a spanning tree and one extra
edge. Each vertex needs one incoming edge, so there are two
orientations per component, one for each direction on the cycle.
All selected crossing edges must point into $`A`$.

Take all edges inside $`A`$, and initially all crossing edges.
Vertices of degree four or seven need every edge incoming. The
others can spare exactly one. In a tree component on $`A`$, if
there is a vertex needing every edge, direct the tree toward it.
Otherwise choose a vertex with a crossing edge, omit one such
edge there, and direct the tree toward that vertex. These directions
are forced. In a unicyclic component every vertex must send out
one edge, giving two choices. Thus the total count is a power
of two. $`\square`$

### Deleting a single vertex of a 4-regular graph

**Proposition.** Let $`G`$ be connected and 4-regular. Suppose
$`H=G-v`$ has a monomial in $`D_H`$ with all exponents at most
two and coefficient nonzero modulo three. Then $`P_G`$ has a
nonzero squarefree coefficient.

*Proof.* Write $`N=|V(H)|`$. The degree of $`D_H`$ is $`2N-2`$.
For any $`w\in V(H)`$ we may take the exponent at $`w`$ to be
zero and every other exponent two. Indeed use the invertible change
to $`z_w`$ and $`z_i-z_w`$ for $`i\ne w`$ in the ring modulo cubes
over $`\mathbb F_3`$. Translation invariance removes $`z_w`$, so
the only possible surviving monomial is the product of the squares
of the differences. Setting $`z_w=0`$ proves the assertion.

In each component of $`H`$ choose a spanning tree and one extra
edge, possible since its minimum degree is at least three. Some
edge of $`H`$ is omitted since $`2N-2>N`$. Take $`w`$ at an end
of an omitted edge. In $`D_G`$ use exponent four at $`v`$ and the
exponents just chosen on $`H`$. This gives a nonzero coefficient
modulo three by taking the leading power at $`v`$.

Apply the lemma with $`p=q=3`$, $`\delta_v=1`$, $`\delta_w=2`$
and zero elsewhere. Extract all vertex variables, the chosen edges
of $`H`$ and all four edges at $`v`$. Exactly one vertex must use
exponent five. Only $`v,w`$ could reach five, and $`w`$ lacks a
selected edge. So $`v`$ uses its entire star, leaving two
orientations per component on $`H`$ as before. $`\square`$

For example the hypothesis holds if $`H`$ has a unique proper
three-coloring up to permutations of the colors. Fix the color
zero at $`w`$ and sum $`D_H`$ over the remaining colors in
$`\mathbb F_3`$. The two proper colorings with that fixed color
give equal nonzero values, since their colors differ by negation
and $`2N-2`$ is even. In the sum only the monomial with every
other exponent two can contribute, by summing powers in the field
and using the total degree.

### A question about squares

Here is a way to use several coefficients together. Work over
$`\mathbb F_2`$ modulo $`z_i^4`$ at every vertex. Let $`W_k(G)`$
consist of the homogeneous multilinear polynomials $`p`$ of degree
$`k`$ such that

```math
p(z_1^2,\ldots,z_n^2)\in
\mathrm{span}\,\left\{
  \prod_{ij\in F}(z_i+z_j): F\subseteq E(G),\ |F|=2k
\right\}.
```

**Question.** Is $`p\mapsto p(q)`$ injective on $`W_k(G)`$ for
every 3-degenerate graph? Here $`q_i`$ is the sum of all pairs of
distinct incident edge variables, modulo their squares as above.

An affirmative answer suffices for every such graph. Its graph
polynomial survives modulo fourth powers, since a degeneracy order
gives a leading monomial with all exponents at most three and
coefficient one modulo two. Choose a surviving monomial with as
many odd exponents as possible and let $`U`$ be their positions.
Differentiate $`D_G`$ once at each position in $`U`$. This operation
is well defined since fourth powers have derivative zero.

Only monomials odd throughout $`U`$ survive, and none can be odd
elsewhere. Thus the result is a nonzero $`p(z_1^2,\ldots,z_n^2)`$.
The product rule puts $`p`$ in $`W_k(G)`$ for $`2k=m-|U|`$.
The [test at those odd positions](#an-arbitrary-set-of-odd-positions)
is exactly $`p(q)\ne0`$.

There is a restriction on a possible kernel. For $`k\ge1`$ write
$`p=p_0+z_v p_1`$ at a vertex of degree two or three, and let
$`H=G-v`$. Then $`p_1\in W_{k-1}(H)`$. Indeed, collect all terms
of the spanning expression using three edges at $`v`$. They have
the same three incident factors, and the coefficient of $`z_v^3`$
vanishes. Thus this whole group drops out. Extracting $`z_v^2`$
now just removes two incident factors.

Use $`q_i`$ and $`\ell_i=\sum_{e\ni i}x_e`$ on $`H`$. If $`p`$
evaluates to zero on $`G`$, then for every pair of distinct
neighbors $`a,b`$ of $`v`$,

```math
p_1(q)=\ell_a\ell_b\,(\partial_a\partial_b p_0)(q).
```

Indeed the new variable $`x_{vi}`$ adds $`x_{vi}\ell_i`$ to
$`q_i`$. Compare the coefficient of $`x_{va}x_{vb}`$, using
no other new variables. In particular every $`\ell_a`$ at a
neighbor annihilates $`p_1(q)`$. The difficulty is to rule out a
nonzero value satisfying all these identities.

The [two-square argument][two-squares] proves the question for
$`k\le2`$ without a degeneracy restriction. It also gives
reductions at bridges and at vertices where blocks meet.

[core]: three-core.md#reducing-to-the-3-core
[parity]: #a-parity-question-about-orientations
[fixed-bit]: binary-digits.md#keeping-the-first-bit-fixed
[shift]: #multiplying-before-taking-coefficients
[integral-image]: squares.md#an-integral-image-and-its-reduction-modulo-two
[two-squares]: squares.md#two-square-factors
