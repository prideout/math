# Jones coefficients after cancellations on state circles

- [The matching bound](#the-matching-bound)
- [The coefficient at the bound](#the-coefficient-at-the-bound)
- [Proof by grouping states](#proof-by-grouping-states)
- [Local computations](#local-computations)
- [When matchings cannot cancel](#when-matchings-cannot-cancel)
- [Cancellations at both ends](#cancellations-at-both-ends)
- [Determinant one](#determinant-one)
- [Checks](#checks)
- [References](#references)

## The matching bound

Start with either extreme state of **any** knot diagram. For definiteness
smooth every crossing the $A$ way in the Kauffman bracket. Mark each
crossing by an arc between the two pieces of the smoothing. Call the arc
a *loop* if both ends lie on the same state circle, and a *join* otherwise.

For each circle $v$, form the interlacement graph $`L_v`$ of its loops.
Two loops are adjacent when their endpoints alternate. Write

```math
\alpha_v=\sum_{I\ \mathrm{independent\ in}\ L_v}(-1)^{|I|}.
```

The empty set counts, so a circle without loops has factor one. A
circle with just one loop has factor zero. The product of these factors
is the coefficient, up to sign, at the usual extreme degree bound
[[1, Theorem 3]][ref].

Let $Z$ be the circles with zero factor. Make a simple graph on $Z$ by
putting an edge wherever there is at least one join. Let $`m=|Z|`$ and
let $`\nu`$ be the maximum number of disjoint edges of this graph.

**Theorem.** At least the first $`m-\nu`$ potential coefficients vanish
at this end of the Jones polynomial. If $`m=2r`$, the coefficient
$r$ steps in from the bound is, up to one overall sign,

```math
\left(\prod_{v\notin Z}\alpha_v\right)
\sum_{M\ \mathrm{perfect\ matching\ on}\ Z}
          \prod_{uv\in M} w_{uv}.                         \tag{1}
```

Here $`w_{uv}`$ is computed on just two circles, as described below.
The sum uses ordinary products, with no permutation signs. For $`m=0`$
the empty matching has weight one. An empty sum gives zero, so the
formula allows further cancellation. If the loops are noninterlacing
on each circle in $Z$, [all nonzero matching terms have the same
sign](#when-matchings-cannot-cancel).

To locate these coefficients, write $n$ for the crossing count and
$`c_A,c_B`$ for the extreme circle counts. The distance between the
two degree bounds, in Jones powers, is

```math
S=\frac{n+c_A+c_B-2}{2}.
```

In particular, a value of magnitude greater than one in (1) proves
$`V_K\ne1`$. Two nonzero values at distances $`r_A,r_B`$ with
$`r_A+r_B<S`$ give the exact positive span $`S-r_A-r_B`$. The
theorem uses single crossings and requires no choice of twist boxes.

The [coefficient algorithm](jones-coefficient-algorithm.md) computes
any fixed number of terms starting at step $`\lceil m/2\rceil`$ in
polynomial time. The [determinant-one examples](#determinant-one)
have $`m=6h`$ at each end and magnitude $`2^h`$ at step $3h$.

## The coefficient at the bound

The following gives the coefficient at step $`m-\nu`$ even when no
perfect matching exists. Partition **all** the state circles into
blocks $W$ connected by joins, allowing singletons. Assign cost

```math
k(W)=
\begin{cases}
1 & W=\{v\},\ v\in Z,\\[2pt]
|W|-1 & \text{otherwise}.
\end{cases}
```

For a set $D$ of marks internal to $W$, switch the smoothings there
and let $`b_W(D)`$ count the resulting circles from $W$. Set

```math
d_W(D)=\frac{|D|+|W|-b_W(D)}{2}.
```

Define the polynomial

```math
P_W(z)=\sum_D (-1)^{|D|+d_W(D)}z^{d_W(D)}(1-z)^{b_W(D)-1},
```

summing over sets whose selected joins connect $W$. A singleton allows
every subset of its loops. The weight of a block is
$`w_W=[z^{k(W)}]P_W(z)`$. Write $`w_{uv}`$ for the weight of a pair.

**General formula.** Sum $`\prod_{W\in\pi}w_W`$ over partitions
$\pi$ of total cost $`m-\nu`$. This gives the coefficient at that step,
up to the same overall sign. Only partitions of minimum cost enter.
There is no assertion that the sum always survives.

## Proof by grouping states

Let $`c=c_A`$ and $`z=-t=-A^{-4}`$ in the usual bracket convention.
Remove the factor $`(-1)^{c-1}A^{n+2c-2}`$ from the bracket. This
removes the all-$A$ degree bound. The normalized polynomial, which
differs from $`V_K(-z)`$ by a signed monomial, is

```math
B(z)=\sum_D(-1)^{|D|+d(D)}z^{d(D)}(1-z)^{b(D)-1}.           \tag{2}
```

Here $b,d$ use all the circles, with no connectivity requirement.
Indeed the term before normalization is
$`A^{n-2|D|}(-A^2-A^{-2})^{b(D)-1}`$. At the other end the bound is
$`-n-2c_B+2`$ in $A$-degrees, giving the stated $S$.

The writhe $w$ gives a test even for a single coefficient of
magnitude one. The Jones normalization multiplies the bracket by
$`(-A)^{-3w}`$. Thus a knot with $`V_K=1`$ must satisfy

```math
B(z)=(-1)^{w+c-1+u}z^u,\qquad
u=\frac{n+2c-2-3w}{4}.                                  \tag{3}
```

In particular $`u\ge m-\nu`$ is necessary. At the other end use
$`c=c_B`$ and negate the writhe. Either a misplaced nonzero
coefficient or a wrong value at the prescribed step rules out
$`V_K=1`$.

Adding a switch splits a circle or merges two. Thus $d$ counts the
merges in any order. In a connected block we may switch a spanning
tree of the chosen joins first, giving $`d_W(D)\ge |W|-1`$. On a
singleton, a set of switches has no merges exactly when its loops
are pairwise noninterlacing. Interlacing loops force a merge if taken
first, and a noninterlacing set can be split successively at an
innermost pair of ends. Hence $`P_{\{v\}}(0)=\alpha_v`$. We have proved
$`z^{k(W)}\mid P_W(z)`$ for every block.

Group the terms of (2) by the components of their chosen joins,
including isolated circles. The circle counts and the numbers of
merges add over the blocks. Consequently

```math
B(z)=\sum_{\pi}(1-z)^{|\pi|-1}\prod_{W\in\pi}P_W(z).
```

Start with singleton blocks of total cost $m$. A block of size at
least two saves one unit if all its members are in $Z$. It saves
nothing or increases the cost if it includes another circle. Each
saving block contains an edge in the graph on $Z$, and these edges
are disjoint. A maximum matching realizes all $\nu$ possible savings.
This proves the bound and the general formula.

If $`m=2r`$, attaining cost $r$ needs $r$ disjoint saving blocks.
They use all of $Z$ in pairs, and all other blocks must be singletons.
This proves (1). $`\square`$

## Local computations

For a pair $u,v$, order the joins between them. For each such join $e$,
switch it to merge the circles. On this circle keep the original
loops at $u,v$ and the joins between them **later** than $e$. Form
the interlacement graph $`L_e`$ of these marks. Then

```math
w_{uv}=\sum_e\alpha(L_e).                                 \tag{4}
```

Indeed classify the states with one merge by their first selected
join. After switching it first, the other switches must only split.
Their sign in (2) is exactly their independent-set sign.

More generally, for a nonsingleton $W$, order its internal joins.
For each spanning tree switch its edges to obtain one circle.
Keep the original loops and each non-tree join later than every
edge on its tree path. Sum the independence factors of these circles
over trees. This gives $`w_W`$ by the same proof, using the unique
tree obtained by greedily taking selected joins in order when they
connect different components.

For a singleton in $Z$, use its term of degree one. The independent
sets contribute $`-\sum_I|I|(-1)^{|I|}`$. Add $`(-1)^{|D|+1}`$ for
each loop set with one merge. These are exactly the sets whose
interlacement matrices have rank two over $`\mathbb F_2`$, by
[circuit nullity](jones-interlacement.md#the-bracket-on-a-circle).

One useful pair has one loop per circle. Suppose the joins form two
nonempty parallel bundles and the two ends of each loop separate
the bundles on its circle. Here parallel copies are consecutive in
opposite orders on the two oriented circles, so they split after the
first merge. Selecting from just one bundle leaves a free loop whose
two choices cancel. Selecting from both forces both loops to be
absent at cost one. The sum is
$`-(-1)(-1)=-1`$, since the nonempty subsets of either bundle have
alternating sum $-1$. This applies when the two bundles together
run in opposite cyclic orders on the two circles.

## When matchings cannot cancel

Assume that on **each circle of $Z$** the loops are pairwise
noninterlacing. Other circles are unrestricted. Form the graph $H$
on $Z$ keeping just pairs with $`w_{uv}\ne0`$.

**Theorem.** Every edge of $H$ on a cycle has weight $-1$.
Consequently all perfect matchings have the same nonzero weight.
The graph $H$ is outerplanar, meaning it admits a plane drawing with
all vertices incident to the outer face.

In particular two perfect matchings of $H$ prove $`V_K\ne1`$.
Even a unique perfect matching suffices if the test succeeds at
both ends of a diagram with $`n>2`$ crossings. Indeed
$`m_A+m_B\le c_A+c_B`$ and hence
$`S-(m_A+m_B)/2\ge(n-2)/2>0`$.

### Pair weights

A loop cuts its circle into two intervals. Say that a set of joins
*meets the cut* if it has endpoints in both intervals. For a pair
$u,v$ in $Z$ let $E$ be all their joins. We have

```math
w_{uv}=
\sum_{\substack{\varnothing\ne D\subseteq E\\[1pt]
                 D\ \mathrm{meets\ all\ loop\ cuts\ at}\ u,v}}
                 (-1)^{|D|-1}.                            \tag{5}
```

Indeed the joins run disjointly across the annulus between the two
circles on the sphere. After merging along one of them all other
joins are mutually noninterlacing. The original loops are likewise
mutually noninterlacing on the merged circle. A loop can be selected
at no further merge cost precisely if the selected joins miss its
cut. In that case its two choices cancel. This proves (5).

For just one loop on each circle, sort the joins into the four
possible types according to their sides of the two cuts. Multiple
joins of one type count as one by the alternating sum over nonempty
subsets. If a cut is missed the weight is zero. Otherwise two,
three and four occupied types give respectively $-1,0,1$.

### Proof of the sign assertion

Take an edge $uv$ on a cycle of $H$. The other path from $u$ to $v$
on this cycle passes through one of the strips between consecutive
joins of $E$. More explicitly, take all the intermediate circles
of that path and all the joins along it. Away from $u,v$ their
union is connected and disjoint from the joins of $E$. It therefore
lies in a single strip. There are at least two joins in $E$ by (5).

On each of $u,v$ the joins along the other path meet every loop
cut, again by (5). Thus the gap bounding this strip contains at
least one endpoint of every loop. It cannot contain both endpoints
of any loop, since $E$ also meets every cut.

Cut the annulus through this strip and list the joins of $E$ in
order. They occur in the same linear order on both boundaries
when read from the same side of the strip. Each loop now imposes
a single division of this list. To meet every cut a subset must
hit the prefix before the earliest division and the suffix after
the latest. These conditions suffice. If there is a join between
the two divisions, it is free to be selected or omitted, giving
weight zero. Hence all divisions agree, and the two nonempty
parts give weight $-1$ by (5).

A bridge occurs in every perfect matching or in none, according
to the parity of the number of vertices on one side in its component.
Thus the bridge factors are fixed, and the same number of factors
$-1$ remain in every matching. This proves the sign assertion.

### Proof of outerplanarity

On each circle of $Z$ choose one loop. Cut the circle just after
each of its two endpoints, using either orientation. Contract the
resulting arcs to two vertices and retain the chosen loop as an
edge between them. This preserves planarity. For each edge $uv$ of
$H$ keep two joins with endpoints on opposite sides at both $u$ and
$v$. Both sides at each end are used. In a two-by-two table meeting
every row and column some two occupied cells are in different rows
and different columns.

The two joins of each edge identify its endpoint pairs by a bijection.
Going round a cycle these bijections cannot exchange the two sides.
Such an exchange would give a cycle of twice the length with edges
joining opposite vertices. Keeping just three of these additional
edges gives a subdivision of $`K_{3,3}`$ in the plane.

Thus the sides can be labeled consistently by zero and one on
each component. We have obtained two copies of the component and
an edge joining each vertex to its copy. Contract the connected
one-labeled copy to a single vertex. This gives a plane graph with
a vertex adjacent to all the others. Deleting it exposes a common
face for the whole zero-labeled copy. $`\square`$

Conversely, start with a simple graph drawn in a disk with all
vertices on its boundary. Draw a second copy on the other side of
an annulus and join corresponding vertices by disjoint radial edges.
Use this as a [checkerboard graph](#the-diagram) with $A$ on the
radial edges and $B$ on the two copies. Each radial band gives one
circle with one loop. Each original edge gives two joins of opposite
types, so $H$ recovers the given graph. This realization allows links.

### A cancellation with interlaced loops

The hypothesis on loops matters, even for knots of determinant one.
Here is a plane checkerboard graph specified by the cyclic orders at
its $14$ vertices. Edge $i$ has ends $`2i,2i+1`$ for
$`0\le i\le26`$. Select edges six through fourteen and edge $25$ as
the $A$ bands.

```text
(30 2 22 18 0 42)   (12 46 4 32 6 48 20 23)   (3 5 47 13)
(14 16 21)          (49 7 8 15)               (9 44 10 17)
(11 1 19)           (34 52 24 31)             (36 33 25)
(38 26 53 35)       (40 37 27)                (43 28 39)
(50 29)             (45 41 51)
```

For reproducibility, a boundary walk crosses to the other end of a
selected band if present, then advances one position in the cyclic
order. With all bands present there are $15$ boundary walks. The
connected graph therefore has Euler characteristic
$`14-27+15=2`$ after filling the boundary, as required for planarity.

With the $A$ bands there are four circles, all with zero factor.
Number them from zero by their least edge labels $`0,12,13,14`$.
Only circle zero has interlacing loops. For each pair the following
table gives the terms in (4), one per possible first join.

| Pair | Joins in order | Independence factors | Weight |
| --- | --- | --- | --- |
| $`0,1`$ | $`15,16`$ | $`-1,0`$ | $-1$ |
| $`1,2`$ | $`17,18,26`$ | $`0,-1,0`$ | $-1$ |
| $`2,3`$ | $`19,20`$ | $`-1,0`$ | $-1$ |
| $`3,0`$ | $`21,22`$ | $`1,0`$ | $1$ |

The perfect matchings cancel at step two. The
[calculation](../scripts/0005/check_state_coefficients.py) traces a
single component, finds $`w=3`$ and checks that $`B(1)=1`$.
The [next coefficient][algorithm] is one at step three. The writhe
test would require $`B(z)=z^6`$, so this is already enough to
exclude $`V_K=1`$. The full bracket has span $13$.

## Cancellations at both ends

For each even $`\ell\ge4`$ and $`h\ge1`$ there are knots with the
following data in one diagram.

| Quantity | Value |
| --- | --- |
| Crossings | $`(8\ell+12)h-5`$ |
| Initial zero coefficients at each end | $`\ell h/2`$ |
| Magnitude of each first surviving coefficient | $`2^h`$ |
| Jones span | $`(5\ell+12)h-4`$ |

In particular these knots admit **no semiadequate diagram**. Such a
diagram would have no loops on at least one side, giving a surviving
coefficient of magnitude one on that side. Thus this application lies
outside the detection theorem for semiadequate links [[2]][ref].
The magnitudes also exclude almost alternating knots and knots of
Turaev genus one, which have at least one extreme coefficient of
magnitude one [[4]][ref]. Arbitrary extreme coefficients, including
examples with a vanishing extreme-state coefficient, were already
realized in [[3, §4]][ref].
The point here is how to compute them when both extreme-state products
vanish and the gap to the first surviving term is unbounded.

### The diagram

Use a plane checkerboard graph. Take one black disk per vertex and
one crossing per edge. Color an edge $A$ or $B$ according to which
smoothing attaches its band between the black disks. Thus the all-$A$
circles are the boundary of the disks and just the $A$ bands. All
other edges give marks on that boundary. Exchanging colors gives the
all-$B$ picture.

Draw $2h$ concentric annuli, each with two rims of $\ell$ vertices.
Number the positions on every rim in cyclic order from zero. Join
corresponding vertices of each annulus by single radial edges called
rungs. Use the following multiplicities and colors.

- The outer rim has single edges except for a doubled edge from zero
  to one. Double every edge on the inner rim.
- Successive annuli have rung colors $A,B,A,B,\ldots$ from outside
  in. Give both rims the color opposite to their rungs.
- In each gap between annuli add three parallel $A$ edges at position
  zero and two parallel $B$ edges at position two, joining the two
  facing rims.

Every parallel bundle occupies a narrow strip. There are $`4\ell+1`$
edges per annulus and five per gap.

**Why this is a knot.** The edges of odd multiplicity form a tree
when each such bundle counts once. On each annulus they give the outer
path with a leaf at each vertex, and successive trees are joined by
one edge.

Here is a direct parity argument. Give the link components arbitrary
bits. Starting at a fixed face, label every face by the sum modulo two
of the bits of the arcs crossed to reach it. This is well defined
since closed plane curves intersect evenly. At a crossing the sum
of the two black labels equals the sum of the two white labels.
Around any black face the white sums telescope. Hence at each vertex
of the checkerboard graph the sum of the differences of black labels
along incident edges is zero. Even bundles drop out. Pruning leaves
of the tree shows all black labels agree. All white labels agree by
dual connectivity, so every arc has the same bit. This proves there
is only one component.

### The state circles

Work first with the $A$ bands and omit the gap edges temporarily.

- Each $A$-rung annulus gives $\ell$ disks with a single loop mark
  on each boundary, the two sides of the rung. Consecutive boundaries
  have two bundles of joins, one from each rim. The two ends of the
  rung mark separate these bundles.
- On a $B$-rung annulus the two rims give $3$ and $`\ell+2`$ boundary
  circles, by Euler's formula. Every rim edge lies on a cycle and its
  two sides lie on distinct boundary circles. The omitted rungs
  connect different rims. There are no loops here.

Inserting a bundle of $a$ selected gap edges merges a rung boundary
with a rim boundary and adds $`a-1`$ small circles between the edges.
Each such rim meets only one gap, so distinct rung boundaries stay
distinct. The selected gap edges give no loops. The other gap bundle
has its ends at a different position, so it too gives no loops. It
can only add joins between the extended rung boundaries at positions
zero and two on the same annulus. In particular it cannot participate
in a perfect matching. There are equally many even and odd positions,
and no joins between odd positions.

This proves $`c_A=(2\ell+5)h+2h-1`$. With colors exchanged, the
selected gap bundles have size two, giving $`c_B=(2\ell+5)h`$.
At either end $`\ell h`$ circles have factor zero, one loop each.
On each of the $h$ relevant annuli the cycle has two perfect matchings,
and every matched pair has weight $-1$ by the two-bundle computation.
All other factors are one. Formula (1) gives
$`(-1)^{\ell h/2}2^h`$ in the corresponding normalization. The span
follows by subtracting $`\ell h`$ from $S$.

### Minimum twist number

The number of twist regions needed in **any diagram** tends to infinity
with $h$. For a diagram with $s$ twist boxes, the two extreme Jones
coefficients have magnitude at most $`6^s`$.
To see this, expand the [twist bracket][twist] in the form

```math
T=\sum_{J\subseteq [s]}(2-q-q^{-1})^{g(J)}
                 \prod_{i\notin J}(q^{a_i}-1),\qquad
g(J)=\frac{|J|+c_J-c_\varnothing}{2}.
```

Here $`q=-t`$, the boxes have powers $`a_i`$, and $`c_J`$ counts
circles after using straight strands on $J$ and caps elsewhere. Each
switch changes the circle count by one, so $`0\le g(J)\le |J|`$.
The sum of the absolute coefficients of $T$ is at most
$`\sum_J4^{|J|}2^{s-|J|}=6^s`$. The factor between $T$ and the Jones
polynomial is a signed monomial times a power of $`1-q`$, which
preserves the magnitudes at both ends. Thus $`s\ge h\log_6 2`$.

## Determinant one

There is a variant where the simplest Jones value for detecting
nontriviality, $`|V_K(-1)|`$, is **one**. For $`h=1,2,4,8,\ldots`$
the construction gives

```math
\begin{array}{c|c}
\text{crossings} & 58h-5\\[2pt]
\text{initial zeros at each end} & 3h\\[2pt]
\text{magnitude at both ends} & 2^h\\[2pt]
\text{Jones span} & 40h-4.
\end{array}
```

In particular the preceding minimum twist bound and exclusion of
semiadequacy apply even at determinant one.

### Construction and coefficients

Start with one six-position annulus. The following lists give the
multiplicities of the outer and inner $B$ edges from $i$ to $`i+1`$
modulo six, and the **lengths** of the radial $A$ paths at $i$.
Entries start at $`i=0`$.

```math
a=(2,2,1,2,1,1),\qquad b=(1,1,1,1,1,1),\qquad
d=(1,1,2,1,1,3).
```

Double the entire annular graph by adding a copy inside, reversing
the radial order and interchanging $A$ and $B$ everywhere in the copy.
Join the facing rims by three $A$ edges at position zero and two $B$
edges at position two. Repeat until there are $2h$ annuli. In later
doublings the color interchange includes **all the previous gaps**.

![One annulus and the reflected copy with swapped colors][doubling]

Both annular constructions give prime diagrams. The checkerboard
graph has no loops or cut vertices. Each annulus stays connected
after deleting a vertex, and at least one of the two connections
across each gap remains. A curve meeting the projection twice and
separating crossings would run through just one black region and
one white region. Deleting the vertex for that black region would
disconnect the checkerboard graph. This proves primeness of the
displayed projections only. Primeness of the knots is a separate
question.

Each annulus has $24$ edges. With just its rung bands selected, it
has six circles. Each contains a nonempty set of noninterlacing
loop marks along a single path, so its independence factor is zero.
Every one of these loops separates the two rims. Thus the same
two-bundle calculation gives weight $-1$ for consecutive circles.
With the rim bands selected there are $5+2$ rim circles and three
isolated vertex disks from the interiors of the longer rungs. All
ten factors are one.

The gap argument is unchanged. At either end there are $6h$ zero
factors on $h$ six-cycles, giving $`(-1)^{3h}2^h`$ at step $3h$.
The circle counts sum to $`32h+(2h-1)`$ since across both states
each gap adds one circle in total. This gives the stated span.

### Why the determinant stays one

Give $A$ edges weight $-1$ and $B$ edges weight $1$. Write $\tau$
for the sum over spanning trees of the products of their weights.
It is a cofactor of the weighted Laplacian by the matrix-tree theorem.
If $\tau$ is odd the diagram is a knot. Indeed the black labels in
the parity argument above are a vector in the kernel of this
Laplacian modulo two. An odd cofactor forces them to be constant.

For a knot, $`|V_K(-1)|=|\tau|`$ follows directly from (2) at $`z=1`$.
Only states with one circle survive. These correspond to spanning
trees, since a plane spanning subgraph with $v$ vertices, $e$ edges
and $k$ components has $`2k-v+e`$ boundary circles. For a tree $T$,
the number of switches is $`|A|+v-1-2|T\cap A|`$, writing $A$ also
for the set of $A$ edges. Thus the sign in (2) is a common sign
times $`(-1)^{|T\cap A|}`$.

For the starting annulus we check the kernel over **every field**.
Let $x,y$ be labels on its outer and inner vertices, and write
$`L_a,L_b`$ for the two cycle Laplacians with the indicated weights.
Let $`D=\mathrm{diag}(d)`$. Along a negative path the label increments
from outside in are constant, say $`j_i`$ on path $i$. At the two
ends the kernel equations give

```math
j=-L_a x,\qquad y=x+Dj,\qquad L_b y=j.
```

Thus $`(L_a+L_b-L_b D L_a)x=0`$. Deleting the last row and column
of this matrix gives

```math
\begin{pmatrix}
-6&5&-2&0&-3\\[2pt]
4&-8&7&-2&0\\[2pt]
-2&9&-10&5&-2\\[2pt]
0&-4&6&-5&4\\[2pt]
-3&0&-1&4&-6
\end{pmatrix}
```

with successive leading principal determinants
$`-6,28,-12,-20,-1`$. Hence $x$ is constant, $`j=0`$ and all labels
are equal. The original Laplacian cofactor is nonzero modulo every
prime, so $`|\tau|=1`$.

For a doubling, let $F$ denote the analogous signed sum for spanning
forests with two components separating the two gap terminals. On
the reflected copy $`\tau'=(-1)^{v-1}\tau`$ and
$`F'=(-1)^{v-2}F`$, by the numbers of edges and the color interchange.
Trees using just one gap edge contribute $`(-3+2)\tau\tau'`$.
A tree using two has one edge from each bundle and contributes to

```math
-6(F\tau'+\tau F')=0.
```

There are no other cases, so the absolute tree sum squares at every
doubling. This proves both the knot assertion and determinant one.
$`\square`$

## Checks

Run the check from the repository root.

```sh
uv run scripts/0005/check_state_coefficients.py
```

The [script](../scripts/0005/check_state_coefficients.py) computes
(1) from cyclic orders. Independently it sums the entire bracket on
the checkerboard graph, grouping states by connectivity. It compares
the results on all $256$ colorings of a four-spoke wheel and on the
$39$-, $55$- and $83$-crossing diagrams above. It also checks the
[algorithm](jones-coefficient-algorithm.md) for further coefficients.
For the $53$-, $111$- and $227$-crossing examples the full bracket
gives determinant one and spans $36$, $76$ and $156$, respectively.
For the $223$- and $855$-crossing diagrams of the first family it
checks the circle counts, bound and matching sum by both recursion
and a Pfaffian, without expanding the whole bracket.

## References

1. Yongju Bae and H. R. Morton, “The spread and extreme terms of Jones
   polynomials,” [arXiv:math/0012089](https://arxiv.org/abs/math/0012089).
2. A. Stoimenow, “Non-triviality of the Jones polynomial and the crossing
   numbers of amphicheiral knots,” Theorem 4.1,
   [arXiv:math/0606255](https://arxiv.org/abs/math/0606255).
3. P. M. G. Manchón, “Extreme coefficients of Jones polynomials and graph
   theory,” [arXiv:math/0201160](https://arxiv.org/abs/math/0201160).
4. Oliver T. Dasbach and Adam M. Lowrance,
   [“Invariants for Turaev genus one links”][genus],
   *Communications in Analysis and Geometry* 26 (2018), 1103–1126.

[ref]: #references
[genus]: https://doi.org/10.4310/CAG.2018.v26.n5.a4
[twist]: jones-planar-templates.md#the-jones-equation
[algorithm]: jones-coefficient-algorithm.md
[doubling]: jones-doubling.svg
