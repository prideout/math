# Unknot detection from interlacing twist sites

- [The result](#the-result)
- [An example](#an-example)
- [The bracket on a circle](#the-bracket-on-a-circle)
- [What a bridge contributes](#what-a-bridge-contributes)
- [The first two coefficients](#the-first-two-coefficients)
- [A stronger forest test](#a-stronger-forest-test)
- [When maxima tie](#when-maxima-tie)
- [How many twists are necessary](#how-many-twists-are-necessary)
- [What a cycle contributes](#what-a-cycle-contributes)
- [Cycles and single crossings](#cycles-and-single-crossings)
- [Proof of the coefficient test](#proof-of-the-coefficient-test)
- [Attaching stars and squares](#attaching-stars-and-squares)
- [References](#references)

## The result

Start with a knot diagram made of $`s\ge1`$ two-strand twist boxes
joined by arcs without crossings. Mark the two ends of each box
and join the two strands at each end. Suppose this gives **one
circle**. Draw a chord between the two marks of each box. The
*interlacement graph* $`G`$ has a vertex for each box and an edge
when the two corresponding pairs of marks alternate around the
circle.

Write $`a_i`$ for the signed number of half twists at site $`i`$ in local
braid coordinates. The strands can be oriented either way. Put
$`x_i=|a_i|`$. Start with $`x_i\ge2`$. We allow single crossings in
the [last test](#cycles-and-single-crossings).

**Theorem.** If $`G`$ is a forest and at least one sign class has
induced degree at most $`x_i`$ at each of its vertices $`i`$, then
$`V_K(t)\ne1`$.

In particular, if $`G`$ is a tree with at most one vertex of degree
greater than two, this works for **every** choice of signs. Choose
the class avoiding that vertex. There is no bound on the number of
sites or the number of crossings.

**Cycle theorem.** If $G$ is a cycle, then $`V_K(t)\ne1`$ for every
choice of signs. Here too $`x_i\ge2`$ suffices. The proof below
also allows several cycles to meet at vertices. Every cycle here
has even length. Chords on the same side of the cap circle cannot
interlace, so the two sides give a bipartition.

For a test on a general graph, mirror the knot if needed
and let $`N`$ be the negative sites and $`P`$ the positive sites. Write
$`d_N(i)`$ for the number of neighbors of $`i`$ in $`N`$. For $`i\in P`$
let $`r_i`$ count the edges of $`G[N]`$ lying on some simple cycle of
$`G`$ through $`i`$. Count each edge only once for a given $`i`$.

**Bridge test.** The same conclusion holds if $`G[N]`$ is a forest
and

```math
x_i\ge d_N(i)\quad(i\in N),\qquad
x_i\ge 2+r_i\quad(i\in P).
```

For example, if all edges between negative sites are bridges of
$`G`$, only the first set of inequalities needs checking. The proof
computes the first two coefficients of a normalized bracket.
The [stronger forest test](#a-stronger-forest-test) also works
when the degree is too high at some negative sites. Some
[ties](#when-maxima-tie) can be handled even if arbitrarily many
leading terms cancel. The
[star and square construction](#attaching-stars-and-squares) gives
examples beyond semiadequacy even among trees.

For an approach using the actual extreme states of any diagram,
see [coefficients after cancellations](jones-state-coefficients.md).

## An example

Take the cyclic sequence of box labels

```math
1,2,1,3,2,4,3,5,4,6,5,7,6,8,7,8.
```

The interlacement graph is the path from one to eight. To realize
the diagram, draw the odd chords inside the circle and the even
ones outside. Within each class the chords do not cross. Thicken
each chord into its twist box. One choice of powers is

```math
(-2,-2,2,2,-2,-2,2,2).
```

All powers are even, so the actual strands use the straight pairing
at every box. This gives a knot by the nullity formula below, since
the adjacency matrix of a path of even order is nonsingular over
$`\mathbb F_2`$ (expand the determinant at an endpoint). This construction
works for paths of any even order.

This path example lies in a familiar class. Start with one vertical
twist box and close the tangle along its left and right sides. At
each step rotate the open tangle a quarter turn, add a box across
the top and close again. In the cap state the new marks replace the
old closing arcs, so they flank just the previous top cap on one
side of the circle. This inserts $`j+1,j,j+1`$ in place of $j$ at
that cap, giving the path construction. These are rational tangle
closures and admit alternating diagrams [[2, Proposition 2]][ref].
The [star examples](#attaching-stars-and-squares) below show why
the more general tree calculations are of interest.

## The bracket on a circle

Use $`q=-t`$ and $`y=2-q-q^{-1}`$. For $`J\subseteq V(G)`$ let $`c_J`$
be the circle count after changing the caps at $`J`$ to straight
strands. Let $`M_J`$ be the adjacency matrix over $`\mathbb F_2`$ of
the induced graph on $`J`$. The circuit-nullity formula [[1]][ref]
gives

```math
c_J=1+\dim\ker M_J,\qquad
g(J)=\frac{|J|+c_J-1}{2}=|J|-\frac12\mathrm{rank}\, M_J.
```

For a quick proof, orient the initial circle. Switching a single
box splits it into two, so the switch exchanges the outgoing arcs
at its two marks. Color each resulting circle by one bit. Along
the initial circle the color changes by the same bit $`b_i`$ at both
marks of a switched site. The changes strictly between those two
marks sum to zero, as the switch identifies the outgoing color at
one with the incoming color at the other. Only interlaced pairs
contribute to this sum. Conversely a choice of initial color and
$`b\in\ker M_J`$ propagates consistently. This proves the formula.

To count the **link components**, use all the sites and replace
the zero diagonal by $`a_i\bmod2`$. Indeed an odd site pairs the two
incoming arcs and the two outgoing arcs. Its equation now says
the changes strictly between the marks sum to $`b_i`$. In particular
the diagram is a knot exactly when this modified matrix is nonsingular.

Define for every induced subgraph on $`A`$

```math
F_A(y)=\sum_{J\subseteq A}(-1)^{|A|-|J|}y^{g(J)}.
```

The constant term is $`(-1)^{|A|}`$ since $`g(J)>0`$ for nonempty $`J`$.
The [twist bracket][formula] with one end circle is

```math
T=\sum_{A\subseteq V(G)} F_A(y)\,q^{\sum_{i\notin A}a_i}.
```

For $`V_K=1`$ it must be $`\pm q^b(1-q)^s`$ for some integer $`b`$.
In particular the coefficient one step below the highest must be
$`-s`$ times the highest coefficient.

## What a bridge contributes

Write $`F(H)`$ for $`F_A`$ on a graph $`H=G[A]`$. Disjoint unions give
products by additivity of rank. A single vertex contributes $`y-1`$,
and two vertices joined by an edge contribute $`1-y`$.

If two graphs $`H_1,H_2`$ meet only at a vertex $`v`$,

```math
F(H_1\cup H_2)=F(H_1) F(H_2)/(y-1).
```

To see this, pair each $`J`$ omitting $`v`$ with $`J\cup\{v\}`$. If the
column of adjacencies from $`v`$ to $`J`$ belongs to the column space of
$`M_J`$, adding $`v`$ leaves the rank unchanged. Indeed we can subtract
the appropriate combination of columns and then of rows, and the
diagonal entry stays zero since the form is alternating. Otherwise
the rank increases by two, since alternating matrices have even rank.
In the latter case the two terms cancel. In the former they give
$`(y-1)(-1)^{|V(H)|-1-|J|}y^{g(J)}`$ for $`H=H_1\cup H_2`$.
The column condition separates over the two blocks. The sum after
dividing by $`y-1`$ therefore factors as claimed.

Applying this twice, a bridge between graphs $`H_1,H_2`$ gives
$`-F(H_1)F(H_2)/(y-1)`$. Hence, for a forest of $`c`$ components,

```math
F_A(y)=(-1)^{|A|}(1-y)^c.
```

For any graph on $`A`$ with $`b`$ bridges, we have

```math
\deg_y F_A\le |A|-b,
```

with strict inequality if the graph contains a cycle. Indeed split
off all bridges. For a remaining component with an edge, the rank on
the full vertex set is at least two and every proper subset is smaller.
Thus the degree on that component is strictly below its vertex count.

## The first two coefficients

Divide $`T`$ by $`q^{\sum_{i\in P}x_i}`$. The result is

```math
\sum_{D\subseteq V(G)} F_{N\triangle D}(y)\,
                    q^{-\sum_{i\in D} x_i}.
```

Write $`c`$ for the number of components of $`G[N]`$. The term with
$`D=\varnothing`$ is $`(-1)^{|N|}(q-1+q^{-1})^c`$. It has degree $`c`$
and next coefficient $`-c`$ times its leading coefficient.

Write $`R=D\cap N`$ and $`U=D\cap P`$. Removing $`R`$ from the negative
forest leaves at most

```math
c+\sum_{i\in R}(d_N(i)-1)
```

components, by counting vertices minus edges. After adjoining $`U`$,
every remaining negative edge is a bridge unless it belongs to a
cycle through at least one vertex of $`U`$. At most
$`\sum_{i\in U} r_i`$ negative edges can be such exceptions. Hence

```math
\deg_y F_{N\triangle D}\le
c+\sum_{i\in R}(d_N(i)-1)+|U|+\sum_{i\in U}r_i.
```

The degree in $`q`$ after substituting $`y`$ equals the degree in $`y`$.
After the shift by $`-\sum_{i\in D}x_i`$ the degree is at most
$`c-|D|`$. Only singletons can affect the second coefficient.

- Removing $`i\in N`$ contributes there exactly when $`x_i=d_N(i)`$.
- Adding $`i\in P`$ contributes there exactly when $`x_i=2`$ and
  $`d_N(i)=0`$. Indeed a cycle makes the degree bound strict. In the
  forest case the new component count is $`c+1-d_N(i)`$.

Both contributions have opposite sign to the leading term by the
forest formula. Therefore the negative of the ratio of the second
coefficient to the first is

```math
c+\#\{i\in N:x_i=d_N(i)\}
 +\#\{i\in P:x_i=2,\ d_N(i)=0\}.
```

Every nonsingleton tree in $`G[N]`$ has at least two leaves, which
are not counted since $`x_i\ge2`$. Thus the ratio test rules out
$`V_K=1`$ unless every negative vertex is isolated in $`G`$ and every
positive power is two.

An isolated vertex gives the factor $`q^{a_i}+1-q-q^{-1}`$ in $`T`$.
It has a simple zero at one and span $`|a_i|+1>1`$, so cannot divide
a monomial times $`(1-q)^s`$. This leaves just the case of all powers
two. Then the straight pairing at every box gives one circle because
we have a knot. Changing any one pairing to caps splits it in two,
so the two strands in each box run in opposite directions. In the
[normalization][formula] we have $`H=-4s`$ and $`h=s`$. The required
highest degree of $`T`$ is $`(h-H)/2=5s/2`$, whereas we obtained $`2s`$.
This final contradiction proves the theorem. $`\square`$

## A stronger forest test

Here is a way to drop the degree restriction at some branching
vertices. Assume $G$ is a forest and $`x_i\ge2`$. Use either mirror.

**Theorem.** If the function

```math
A\longmapsto \sum_{i\in A}(x_i+1)-e(A),\qquad A\subseteq N,
```

has a **unique** maximum, then $`V_K\ne1`$. Here $`e(A)`$ counts
edges of $`G[A]`$. Equivalently, it suffices to exhibit $`A\subseteq N`$
with

```math
d_A(i)\le x_i\quad(i\in A),\qquad
d_A(i)\ge x_i+2\quad(i\in N\setminus A).
```

The original forest test takes $`A=N`$. For instance, a negative
center with four negative leaves and power $-2$ can now be left out
of $A$. The maximum is easy to find by rooting each tree. For each
vertex keep the best scores with it in and out, subtracting one on
an edge exactly when both endpoints are in.

**Proof.** The forest formula gives the $q$-degree of the summand
indexed by $A$ as

```math
\sum_{i\in P}x_i-x(N\setminus A)+|A|-e(A),
\qquad x(S)=\sum_{i\in S}x_i.
```

A positive site can only lower the maximum. For a fixed $`A\subseteq N`$
the cost in degree of changing just $i$ is

```math
k_i=\begin{cases}
x_i+1-d_A(i) & i\in A,\\[2pt]
d_A(i)-1-x_i & i\in N\setminus A,\\[2pt]
x_i-1+d_A(i) & i\in P.
\end{cases}
```

A unique maximum requires every $`k_i\ge1`$, giving the displayed
inequalities. Conversely remove $`R\subseteq A`$ and add
$`U\subseteq O=V(G)\setminus A`$. The total drop is

```math
\Delta=\sum_{i\in R\cup U} k_i+e(R)+e(U)-e(R,U),
```

where $`e(R,U)`$ counts edges across the two sets. Since $G$ is a
forest, a nonempty change costs at least one. This proves uniqueness.

Make a forest $H$ on the vertices with $`k_i=1`$, keeping just the
edges across $A,O$. A change costs one exactly when it is a nonempty
connected vertex set of $H$. It cannot then contain a further edge
within either part, since that would give a cycle. Its relative
sign at the leading degree is $`(-1)^{|R|+|U|}`$.

For a forest $H$ the sum of $`(-1)^{|D|-1}`$ over nonempty connected
sets $D$ equals its maximum independent set size $`\alpha(H)`$.
Indeed take a leaf and its neighbor. Sets containing the neighbor
cancel in pairs by toggling the leaf. Its singleton contributes one
and the rest is the sum on deleting both vertices. The maximum
independent set size has the same recursion, since a maximum set can
be chosen to contain the leaf. Isolated vertices contribute one.

Consequently the negative of the ratio of the next coefficient of
$T$ to its first is

```math
|A|-e(A)+\alpha(H).                                       \tag{1}
```

Vertices in $`A\cap V(H)`$ have induced degree at least two. If
$`e(A)>0`$ there are fewer than $`e(A)`$ such vertices, so (1) is
less than $s$. Equality with $s$ requires $A$ independent and all
of $O$ in $H$.

In this last case a removal costs at least three, even combined
with other changes, by the formula for $\Delta$. Each single
addition costs one. Two additions cost two exactly for a nonedge.
Put $`z=q^{-1}`$ and $`L=1-z+z^2`$. After dividing $T$ by its
leading term we have, through degree two in $z$,

```math
L^{|A|}\left(
1-z\sum_{i\in O}L^{1-d_A(i)}
+z^2\left(\binom{|O|}{2}-e(O)\right)
\right)+O(z^3).
```

The coefficient of $`z^2`$ is
$`\binom{s}{2}+s-e(G)`$, since $`\sum_{i\in O}d_A(i)=e(A,O)`$.
It exceeds the required $`\binom{s}{2}`$ by exactly the number of
components of $G$. This proves the theorem. $`\square`$

For clarity, (1) also computes the ratio with single crossings if
all $`k_i\ge1`$. The deduction using the third coefficient above
assumes $`x_i\ge2`$.

## When maxima tie

Write $`m(N)`$ for the maximum in the preceding test and let
$`\epsilon(N)`$ be the sum of $`(-1)^{|A|}`$ over its maximizers.
Keep $`x_i\ge2`$. At the other end use $`m(P),\epsilon(P)`$ by
mirroring. If neither signed sum vanishes, then

```math
\mathrm{span}\,V_K=m(N)+m(P)-s>0.
```

Indeed the two extreme degrees of $T$ are $`\sum_i a_i+m(N)`$
and $`\sum_i a_i-m(P)`$. Trying all of $N$ and all of $P$ in the
two maxima gives a span of at least $`\sum_i x_i-e(G)>0`$ for the
Jones polynomial.

Both signed sums are easy to compute. Root each tree of $`G[N]`$.
Record the best subtree score and its signed count for each of two
boundary conditions, the parent absent or present. At a vertex $i$
with parent bit $b$, compare

- the sum of the child scores for boundary bit zero, with signed
  count the product of their signed counts,
- $`x_i+1-b`$ plus the sum of the child scores for boundary bit one,
  with signed count the negative product of those signed counts.

On a tie add the two counts. Use bit zero at a root. The counts
are always zero or $\pm1$. In fact if both boundary counts at a
vertex are nonzero, they agree. Inductively the two products before
negation agree whenever both are nonzero. Changing $b$ shifts the
second score by just one, so it cannot change a strict win to a
strict loss. A tie either cancels the two nonzero contributions or
keeps the only one available. This proves the claim.

### Separated branching vertices

Here is a case with unbounded cancellation. Suppose $G$ has maximum
degree three. In $`G[N]`$ mark the vertices $i$ with $`x_i=2`$ and
$`d_N(i)=3`$. Call this set $C$ and assume any two of its vertices
are at distance at least four in $`G[N]`$. For $`i\in C`$ put

```math
t_i=\#\{j\sim i:j\in N,\ d_N(j)=x_j\}.
```

Then the first $`|C|`$ terms from the predicted top
$`\sum_i a_i+m(N)`$ vanish. The coefficient at distance $`|C|`$ is

```math
(-1)^{|N|}\prod_{i\in C}(2-t_i).
```

To prove this, start at $`A=N`$. Removing a negative vertex costs
$`x_i+1-d_N(i)\ge0`$, with equality exactly on $C$. Removing both
ends of an edge costs an extra one. Each positive addition costs
at least one even after removals. This proves that $N$ attains the
maximum.

Fix the removals $R$ outside $C$ and all the positive additions.
A marked vertex has no positive neighbors. Summing over whether
to remove it contributes a factor, with $`z=q^{-1}`$ and
$`L=1-z+z^2`$,

```math
1-z^u L^{2-u},\qquad u=\#\{j\in R:j\sim i\}.
```

Indeed its removal gains $`2-u`$ components and costs two twists.
The factor starts with $`2z`$ when $`u=0`$ and with one otherwise.
These choices factor over $C$. A removal outside $C$ pays at least
one and can affect at most one marked vertex. Thus a drop of
$`|C|`$ requires no positive additions. At each marked vertex either
leave all neighbors alone for a factor two or remove one of its
$`t_i`$ neighbors of cost one for a factor $-1$. Choices at different
marked vertices do not interact by the distance hypothesis. This
gives the formula.

Apply this at both ends. If the separation holds for each sign and
no factor vanishes, the Jones span is

```math
\sum_i x_i-e(N)-e(P)-|C_N|-|C_P|>0,
```

where $`C_N,C_P`$ are the two marked sets. The inequality follows
from $`e(G)<s`$ and $`|C_N|+|C_P|\le s`$.

The qualification matters. Take two three-armed trees with arm
lengths $`1,2,2`$ and connect their short leaves by an edge. Use
all $-2$ on one half and all $2$ on the other. This is a knot.
Each half has a perfect matching and a forest has at most one, so
the binary adjacency determinant is one. Each center has $`t_i=2`$.
Both displayed products vanish. In the [direct calculation][check]
the bounds on $T$ are $`-13,13`$ and the first surviving terms occur
at $`-11,11`$, giving Jones span ten.

## How many twists are necessary

Extend the path example to $`s=4m`$ sites, repeating
$`(-2,-2,2,2)`$ along the path. The negative subgraph consists of
$m$ edges. No negative vertex is tight in the degree inequality,
and only the last positive vertex has no negative neighbor. The
first two coefficients of $T$ are $1$ and $`-m-1`$. Dividing by
$`(1-q)^{4m}`$ shows that the second coefficient of $`V_K(-q)`$
from this end has magnitude $`3m-1`$.

In particular the minimum number of twist regions is unbounded
even if we allow **all** diagrams of these knots. For a diagram with
$r$ boxes the [absolute coefficient bound][norm] gives a sum of at
most $`6^r`$ for its twist bracket. To recover the Jones polynomial
we divide, up to a signed monomial, by $`(1-q)^h`$ with $`h\le r`$.
Since the first Jones coefficient here has magnitude one, this gives
$`3m-1\le6^r+r`$. An increasing number of boxes in one presentation
alone would not imply this.

## What a cycle contributes

A *cactus* is a graph in which no edge belongs to two simple cycles.
Write $`e(A)`$ and $`b(A)`$ for the numbers of edges and bridges of
$`G[A]`$. For a cycle $C$ put $`2k_C=|C|`$. Use

```math
\lambda=1-y=q-1+q^{-1},\qquad H_k(y)=y^{k+1}-2y^k+1.
```

**Lemma.** For a cactus,

```math
F_A(y)=(-1)^{|A|}\lambda^{|A|-e(A)}
                   \prod_{C\subseteq A} H_{k_C}(y).
```

The product is over whole cycles. The formula can be read in the
rational function field if the exponent of $\lambda$ is negative.

**Proof.** On a cycle of length $2k$ the binary adjacency matrix
has nullity two, since a kernel vector repeats with period two.
Thus $`\sum_{A\subseteq C}F_A=y^{k+1}`$ by inversion. Proper subsets
are forests, contributing $`(-1)^{|A|}\lambda^{|A|-e(A)}`$. Summing
this last expression over **all** subsets, including the full
cycle, gives

```math
\mathrm{tr}\, M^{2k}=2y^k,\qquad
M=\begin{pmatrix}1&-\lambda\\ 1&-1\end{pmatrix},\qquad M^2=yI.
```

The row and column record consecutive membership bits. A selected
vertex contributes $`-\lambda`$ after a zero and $-1$ after a one.
The full subset in this sum contributes one. Subtracting the proper
subsets therefore gives $`F(C)=H_k(y)`$. The product formula follows
by splitting a cactus into edges and cycles at cut vertices, using
the [one-vertex product](#what-a-bridge-contributes). $`\square`$

Write $`f(A)=\deg_q F_A`$ after substitution, and let $`-w(A)`$
be the ratio of its next coefficient to its first. The lemma gives

```math
\begin{aligned}
f(A)&=|A|-e(A)+\sum_{C\subseteq A}(k_C+1),\\[2pt]
w(A)&=|A|-e(A)+\sum_{C\subseteq A}2k_C=|A|-b(A).
\end{aligned}
```

Indeed the first two terms of $`H_k`$ after substitution are
$`(-1)^{k+1}(q^{k+1}-2kq^k)`$. The leading sign of $`F_A`$ is
$`(-1)^{|A|+\sum_{C\subseteq A}(k_C+1)}`$.

## Cycles and single crossings

Let $G$ be a cactus, now with $`x_i\ge1`$. Write $`d_b(i)`$ for the
number of bridges of $`G[N]`$ incident with a negative vertex $i$.
Use either choice of mirror. The hypotheses are as follows.

1. At a negative vertex require $`x_i\ge d_b(i)`$, with strict
   inequality if $i$ lies on a cycle of $`G[N]`$.
2. Every positive single crossing must have a negative neighbor
   joined to it by a bridge of $G$.
3. A positive vertex $i$ has $`\max(0,x_i-2)`$ units to distribute
   among the cycles through it. For each cycle $C$ meeting $P$, let
   $l$ count its positive vertices and let $\rho$ count their runs
   around the cycle, with $`\rho=0`$ for an all-positive cycle.
   The cycle must receive at least
   $`\max(0,k_C+1-l-\rho+\mathbf1_{l=1})`$ units.

For a forest the last condition disappears. For vertex-disjoint cycles
one just checks each sum of available units separately. Even with
shared vertices, no units are needed if at least half the vertices
on each cycle meeting $P$ are positive.

Call a positive single crossing *private to* $i$ if its only negative
neighbor is $i$. Define

```math
\begin{aligned}
u&=\#\{i\in N:x_i=d_b(i),\
          \text{no positive single crossing is private to }i\},\\[2pt]
v&=\#\{i\in P:x_i+d_N(i)=2\}.
\end{aligned}
```

**Coefficient test.** The negative of the ratio of the second
coefficient of $T$ to its first is

```math
|N|-b(N)+u+v.                                             \tag{2}
```

If this differs from $s$, then $`V_K\ne1`$. If $G$ is connected,
both signs occur and all $`x_i\ge2`$, it is automatically less
than $s$. Indeed, if there are bridges in $`G[N]`$, the forest of
these bridges has fewer vertices of degree at least two than edges,
so $`u<b(N)`$. Otherwise $`u=0`$ and a positive vertex next to a
negative one is missed by $v$.

This proves the **cycle theorem** once we establish (2). For mixed
signs choose the mirror with at least half the cycle positive.
Negative degrees are at most two. For uniform signs use the bridge
test with $`N=\varnothing`$. To see actual knot examples on every
cycle of length $`s=2k\ge4`$, start the chord word with $`1,s,2,1`$
and append $`j,j-1`$ for $`j=3,\ldots,s`$. Put alternating chord
colors on opposite sides. Choose odd magnitudes at vertices one
and two and even magnitudes elsewhere, all at least two. In the
binary component determinant the term with both diagonal entries
is the determinant of the remaining even path, hence one. The
constant term and both single-entry terms vanish by singularity of
the cycle and the odd paths.

For an example with single crossings, repeat $`(-2,-2,-2,1)`$ on a
path $m$ times and append $`(-2,-2)`$. The binary path determinant
satisfies $`D_j=(a_j\bmod2)D_{j-1}+D_{j-2}`$ with $`D_0=1,D_{-1}=0`$.
A four-site block takes $`(D_j,D_{j-1})`$ to
$`(D_j+D_{j-1},D_{j-1})`$, so this is a knot. Formula (2) gives
$`(m+1)+m+0=2m+1`$ instead of $`4m+2`$. The private-crossing
correction also matters. For the path $`(1,-1,-1,1)`$ it removes
both tight vertices from $u$, giving $`1+0+2=3`$.

## Proof of the coefficient test

As before let $`R\subseteq N`$ be the vertices removed and
$`U\subseteq P`$ the vertices added. Write $`x(D)=\sum_{i\in D}x_i`$.
Relative to the unchanged term the degree drops by

```math
\Delta=x(R)+x(U)+f(N)-f((N\setminus R)\cup U).
```

**Removal.** For each cycle of $`G[N]`$ hit by $R$, write $t$ for
the number removed on it and $a$ for their number of runs, taken
as zero if the whole cycle is removed. Exactly $`t+a`$ of its edges
disappear. Let $`e_b(R)`$ count bridges of $`G[N]`$ with both ends
removed. From the formula for $f$, the removal part of $\Delta$ is

```math
\sum_{i\in R}(x_i+1-d_b(i))+e_b(R)
+\sum_{C\ \mathrm{hit}}(k_C+1-t-a).
```

Since $`a\le k_C`$, a hit cycle costs at worst $`t-1`$ units of the
surplus in the first sum. Make the incidence graph of the hit cycles
and the removed vertices on them. This is a forest, since cycles
of a cactus meet only at cut vertices in a tree of blocks. Thus
$`\sum_C(t-1)`$ is strictly less than the number of these removed
vertices if any cycle is hit. Condition 1 gives a drop at least
$`|R|`$, strictly greater if a cycle is hit. For a single removal,
equality requires and suffices that $`x_i=d_b(i)`$.

**Addition.** If $E$ edges and some new cycles appear, the
additional drop is

```math
\sum_{i\in U}(x_i-1)+E-\sum_{C\ \mathrm{new}}(k_C+1).
```

A new cycle uses $`l+\rho`$ new edges. No two use the same edge.
After paying for these cycles from their edges and the allocations
in condition 3, there remains at least one unit per nonsingle
positive site added, one per new edge off the new cycles, and one
extra per new cycle with $`l=1`$.

When $R$ is empty, each positive single crossing added supplies a
distinct new bridge by condition 2. The only way to drop just one
degree is to add a single vertex with $`x_i+d_N(i)=2`$. Indeed a
cycle created by a single addition forces a larger drop.

When $R$ is nonempty, a drop of one requires one tight removal $i$
and zero additional drop. Every added site must be a single crossing
whose bridge to $N$ ended at $i$. No two such sites can be connected
in $`G-i`$, since their edges to $i$ are bridges. In particular any
new cycle would have $`l=1`$, which costs an extra unit. There can
therefore be no new edges at all. The choices for $U$ are exactly
the subsets of the positive single crossings private to $i$.

Thus the top term is unique. None of the changes at distance one
affects a whole cycle, so their relative signs are
$`(-1)^{|R|+|U|}`$. Summing over the subsets private to $i$ cancels
the contribution of its removal unless there are no such crossings.
Together with $`w(N)=|N|-b(N)`$ this proves (2). $`\square`$

The [check](../scripts/0005/check_interlacement.py) traces the circles
in every smoothing of several small paths, cycles and cacti. It
compares both coefficients with (2) for the sign and magnitude choices
in the script that satisfy the hypotheses.

## Attaching stars and squares

A tie at the maximum can carry useful information. The following
construction works on an **arbitrary** interlacement graph $H$ from
one cap circle. Choose a bipartition of $H$ and give the vertices
in its two parts opposite signs. At each vertex $v$, keep it alone
or attach one of the following graphs by identifying its indicated
root with $v$. All magnitudes are at least two.

- **Star.** Use $d$ leaves, $`d\ge3`$, with the root one of them.
  All sites have the sign of $v$. Give the center magnitude $`d-1`$.
- **Square.** Label the four vertices $`0,1,2,3`$ in cyclic order
  with root zero. Use the sign of $v$ except at vertex one, which
  has the opposite sign and magnitude two.

Keep a lone vertex at its assigned sign. Write $a$ for the number
of lone vertices, $b$ for the number of squares and $s$ for the
final number of sites. For a vertex of $H$ let $`m_v`$ be one for
a lone vertex, $`d-1`$ for a star and two for a square.

**Theorem.** Provided the resulting diagram is a knot, its Jones
polynomial has extreme coefficient magnitudes

```math
\prod_{v\ \mathrm{negative}}m_v,\qquad
\prod_{v\ \mathrm{positive}}m_v,
```

and span $`\sum_i x_i+a+2b-s`$. In particular this is positive.
Just two stars at opposite signs can prescribe both magnitudes
arbitrarily above one. Such knots have no semiadequate diagram,
since on an adequate side the [extreme coefficient][state] has
magnitude one. The attachment changes the knot in general.

### Realization and parity

To attach a graph with rooted chord word $`vXvY`$, replace one
occurrence of $v$ in the old word by $`XvY`$. The new chords cannot
interlace any old chord except $v$. A star is obtained by adding
leaves one by one, using $`u\mapsto vuv`$ for a fresh leaf $v$ at
$u$. Start with an edge from the root to the new center. A square
has word $`0,3,1,0,2,1,3,2`$. Use opposite sides of the cap circle
for the two chord colors of the resulting bipartite graph.

If the original diagram was a knot, the following choices preserve
the one-component condition. Keep the original parity at a lone
vertex. For a star, keep it at the root and give exactly one new
leaf even magnitude, the others odd. For a square, reverse it at the
root and give vertices two and three odd magnitudes.

Indeed, in the binary kernel equations for the [component test][bits],
the even new leaf forces the star center bit to zero. The odd new
leaves then have bit zero and the center equation determines the
remaining leaf bit. There is no change to the root equation. For a
square, the three nonroot equations give
$`b_2=b_0`$, $`b_3=0`$ and $`b_1=b_0`$. The additional $`b_0`$ at
the root is canceled by the parity reversal. Thus the final kernel
is isomorphic to the original one.

### Proof of the coefficient formula

As before divide $T$ by $`q^{\sum_{i\in P}x_i}`$. First sum within
each attached graph with the membership of its root fixed. On
multiplying these local sums for a given set $S$ of present roots,
the only further factor is

```math
\frac{F(H[S])}{(y-1)^{|S|}},
```

by the one-vertex product. This has degree at most zero and equals
one for independent $S$. Hence if each local sum favors the root
present exactly for the negative roots, their highest terms multiply
unchanged. Indeed those roots form an independent set in $H$.

A lone negative vertex favors presence with degree one, and a lone
positive vertex favors absence with degree zero. For a positive
star the empty set wins with degree zero, since each addition
costs at least two and raises the component count by at most one.

For a negative star fix the $j$ present leaves and let $R$ be the
missing leaves. Sum over the two choices at the center to obtain

```math
(-1)^j q^{-x(R)}\big(q^{-(d-1)}\lambda^j-\lambda\big).
```

If a leaf is missing the degree is at most $-1$. If all leaves are
present the two degree-one terms cancel, leaving constant term
$`(-1)^{d+1}(d-1)`$ at the top. Thus the root is present and the
degree is zero.

For a negative-root square the three negative vertices form a path.
Among proper subsets the unchanged negative set wins with degree
one, since every change costs at least two and can gain at most one
component per changed vertex. Its leading coefficient is $-1$. The
full set contributes $`q^{-2}H_2(y)`$ with the **same** degree and
leading coefficient. Both contain the root. For a positive-root
square there is only one negative vertex. It wins alone with degree
one, since the full set now pays at least six for its three positive
sites. This proves the asserted rule at the top. Mirroring gives
the bottom. The span of $T$ is $`\sum_i x_i+a+2b`$ and division by
$`(1-q)^s`$ gives the result. $`\square`$

For example, take an even path of $`2r`$ roots, originally all even.
Put a three-leaf star at each root using magnitudes two at the root
and center, two and three at the other leaves. This gives **trees**
on $`8r`$ sites with both coefficient magnitudes $`2^r`$ and span
$`10r`$. Their minimum twist number is unbounded by the
[absolute coefficient bound][norm]. These trees have branching
vertices of both signs, and every center violates the original
degree test by one.

The [same script](../scripts/0005/check_interlacement.py) checks
the three-coefficient forest calculation on $1950$ unique maxima,
including $18$ cases requiring the third coefficient. It tests
the cancellation formula on $17$ pairs of branching vertices and
checks the component count and both ends in $17$ attachment examples,
one with $`K_{2,3}`$ as the initial graph. From the repository root
run `uv run scripts/0005/check_interlacement.py`.

## References

1. Lorenzo Traldi, “Binary nullity, Euler circuits and interlace
   polynomials,” [arXiv:0903.4405](https://arxiv.org/abs/0903.4405).
2. Louis H. Kauffman and Sofia Lambropoulou, “On the classification
   of rational tangles,”
   [arXiv:math/0311499](https://arxiv.org/abs/math/0311499).

[ref]: #references
[formula]: jones-planar-templates.md#the-jones-equation
[bits]: #the-bracket-on-a-circle
[state]: jones-state-coefficients.md#the-matching-bound
[norm]: jones-state-coefficients.md#minimum-twist-number
[check]: ../scripts/0005/check_interlacement.py
