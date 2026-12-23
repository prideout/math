# Computing Jones coefficients after a growing number of zeros

- [The algorithmic result](#the-algorithmic-result)
- [An example with zero matching sums](#an-example-with-zero-matching-sums)
- [Exceptional blocks](#exceptional-blocks)
- [Computing a block](#computing-a-block)
- [One circle](#one-circle)
- [Implementation and checks](#implementation-and-checks)
- [References](#references)

## The algorithmic result

Let a diagram have $n$ crossings. At the all-$A$ state mark the
crossings as arcs between the two pieces of each smoothing. On each
circle consider the chords coming from marks with both ends there.
Compute the sum of $`(-1)^{|I|}`$ over the noninterlacing subsets $I$
of its chords. Let $m$ count the circles with sum zero. Write
$`r=\lceil m/2\rceil`$.

**Theorem.** For each fixed integer $`j\ge0`$, we can compute the
Jones coefficients at steps $`r,r+1,\ldots,r+j`$ from the usual
all-$A$ degree bound in polynomial time in $n$. All earlier
coefficients vanish. The same holds at the all-$B$ end.

The [matching bound][bound] can force still more zeros. For example,
if none of the $m$ circles are joined to one another, the first $m$
coefficients vanish. The running time claim concerns a fixed distance
from $r$, which can itself grow linearly with $n$. It gives no
polynomial bound for finding the first **nonzero** coefficient in
general. The proof below gives $`n^{O(j+1)}`$ time.

The starting point is the bracket state sum. Formulas organized by
the genus of spanning subgraphs appear in [[1, Theorem 6.1]][ref].
Here we use the zero factors to group many terms into a planar
perfect matching sum. This lets the number of necessary merges
grow with the input.

## An example with zero matching sums

Take the plane wheel on a pentagon with a central vertex. Number the
rim edges in cyclic order from zero. In the [checkerboard construction][ring]
let only rim edges two and four have color $A$. All five spokes and
the other rim edges have color $B$.

Following the strands gives a knot with writhe zero and four state
circles on each side. At each end two circles have one loop each
and three joins between them. Each loop cuts off a different single
join from the other two. Both of these distinguished joins must be
selected to avoid cancellation by a free loop. The third join can
then be taken or left, so both matching sums vanish. The first two coefficients
returned from the all-$A$ side are zero and $-1$ at steps one and two.
The [writhe test][normalization] requires the only term of an unknot
polynomial to be at step four. Thus the coefficient at step two
already proves $`V_K\ne1`$. The full normalized sum is
$`-z^2-z^3-z^4-z^5-z^6`$.

## Exceptional blocks

Use $`z=-t=-A^{-4}`$ and the [normalization and block polynomials][blocks].
Specifically,

```math
B(z)=\sum_\pi(1-z)^{|\pi|-1}\prod_{W\in\pi} P_W(z).
```

The partition $\pi$ is into connected blocks of state circles. A
mark with ends on different circles is a *join*. A block polynomial
sums over subsets $D$ of internal marks whose selected joins connect
$W$. With $b$ circles left by switching $D$, its term is

```math
(-1)^{|D|+d} z^d (1-z)^{b-1},
\qquad d=\frac{|D|+|W|-b}{2}.
```

Write $Z$ for the set of $m$ zero-factor circles. A block has cost
$`k(W)=|W|-1`$, raised to one for a singleton in $Z$. We have
$`P_W=z^{k(W)}Q_W`$ for a polynomial $`Q_W`$. Define

```math
e(W)=2k(W)-|W\cap Z|.
```

This nonnegative integer is zero in exactly two cases, a singleton
outside $Z$ or a pair in $Z$. Call every other block exceptional.
Only choices with

```math
\sum_{W\in\pi} e(W)\le 2(r+j)-m\le 2j+1
```

can contribute. Indeed the left side is twice the total cost minus
$m$. Each exceptional block has at most $`e(W)+2`$ vertices.
Consequently at most $`3(2j+1)`$ vertices in all need to be specified
for the exceptional blocks. Enumerate these collections of disjoint
connected blocks, including the empty collection.

For a fixed collection, every unused circle outside $Z$ stands
alone. The remaining circles of $Z$ must form a perfect matching
using joins. Both the number of blocks and their total cost are
now fixed. Multiply the following and shift by the total cost.

- The factor $`(1-z)^{|\pi|-1}`$.
- The $`Q_W`$ of the specified blocks and the remaining singletons.
- The sum over perfect matchings, with polynomial weight
  $`Q_{\{u,v\}}`$ for the pair $u,v$.

Use coefficients through degree $j$ in these factors. Sum over
collections to obtain the required part of $B$.

The matching graph is planar. In the plane drawing of the circles
and marks, contract each circle to a point by contracting a spanning
path on it, delete the remaining loops and keep one edge per adjacent
pair. Passing to an induced subgraph preserves planarity. Hence the
weighted sum is given by a Pfaffian using a Kasteleyn orientation
[[2, Theorem 1]][ref]. All matchings have the same Pfaffian sign
before inserting weights. Evaluate once with all weights one to
recover this sign, or to find there is no matching. The weights
themselves may be negative. Recompute the orientation after deleting
vertices, since an old orientation need not work on the smaller graph.

For example, when $`m=2r`$ and we want one further coefficient, the
available excess is two. Besides the perfect matchings with their
linear corrections, use one block of excess two or two of excess one.

| Excess | Possible blocks, listed by numbers inside and outside $Z$ |
| --- | --- |
| One | $`(1,0)`$, $`(1,1)`$, $`(3,0)`$ |
| Two | $`(0,2)`$, $`(2,1)`$, $`(4,0)`$ |

Thus even a unique perfect matching of weight one can have a
nontrivial next coefficient.

## Computing a block

It remains to compute $`Q_W`$ without enumerating every subset of
marks. A block can have arbitrarily many marks, even on one circle.

Fix an order of the internal joins of $W$. For each selected
connected set, its greedy spanning tree $T$ is obtained by taking
selected joins in order whenever they connect different components.
For a fixed $T$, all tree edges are mandatory. The optional marks are
the loops and the non-tree joins later than every edge on their tree
path. All other joins are forbidden. For a singleton the tree is
empty.

Switch the tree first. This makes $`|W|-1`$ merges and leaves one
circle with a chord diagram $`C_T`$ on the optional marks. For a
subset $S$ of these chords, let $`2g(S)`$ be the binary rank of its
interlacement matrix. By [circuit nullity][nullity], switching $S$
leaves $`1+|S|-2g(S)`$ circles. Substitution gives

```math
P_W(z)=z^{|W|-1}\sum_T\sum_{S\subseteq C_T}
            (-z)^{g(S)}(z-1)^{|S|-2g(S)}.                 \tag{1}
```

The number of candidate trees is at most $`n^{|W|-1}`$.
We need $`g(S)\le j`$ for nonsingletons and ordinary singletons,
and $`g(S)\le j+1`$ for a singleton in $Z$ because of its extra
power of $z$.

## One circle

Fix a chord diagram $C$ with ordered labels and a value $g$.
We show how to evaluate the part of the inner sum in (1) of rank
$2g$. The difficulty is to count each chord subset exactly once.

Enumerate the $2g$-element sets $U$ for which switching $U$ gives
one circle. These are exactly the nonsingular principal submatrices.
On the new circle retain the marks of $U$ temporarily. Discard a
chord $`x\notin U`$ if it now interlaces any $`u\in U`$ with $`u>x`$.
Erase the marks of $U$ as well. Call the remaining diagram $`C_U'`$.
The contribution for this $U$ is

```math
(-z)^g \sum_{I\ \mathrm{noninterlacing\ in}\ C_U'} (z-1)^{|I|}.
                                                               \tag{2}
```

**Proof.** For a rank-$2g$ subset $S$ choose the greedy row basis
$U$ of its binary interlacement matrix, scanning in label order.
The principal submatrix on $U$ is nonsingular. Indeed the chosen
rows are independent, and by symmetry every column is a combination
of the chosen columns, so restricting those rows to $U$ preserves
their rank.

Conversely, given such a nonsingular $U$, the set $`S=U\cup I`$
has rank $2g$ exactly when the additional switches on $I$ only
split the new circle. This is the noninterlacing condition. For
such an $S$, exchanging $`u\in U`$ with $`x\in I`$ preserves a row
basis exactly when the exchanged principal submatrix is nonsingular.
Starting with the new circle, this says that switching back $u$ and
switching $x$ leaves one circle. This happens exactly when the two
marks interlace there.

The greedy basis is characterized by the absence of a possible
exchange with $`x<u`$. Indeed each unchosen row must be a combination
of earlier basis rows, and its nonzero coordinates in the basis
are precisely the possible exchanges. This proves the discard rule
and the uniqueness in (2). $`\square`$

The polynomial counting noninterlacing subsets is elementary to
compute. Cut the circle into an interval. At its first endpoint
either skip the chord or use it, in which case the intervals
strictly inside and after it contribute independently. A chord
with only one endpoint in the interval must be skipped. Tabulating
all intervals takes $`O(n^2)`$ polynomial operations. This also
computes the original zero factors by setting the activity to $-1$.

There are at most $`n^{2g}`$ choices of $U$. Together with the block
and matching computations this proves the time claim. For bit
complexity, a term in the original state sum has absolute coefficient
sum at most $`2^{c+n}`$ for $c$ initial circles, and there are $`2^n`$
states. Local sums have the same type of bound. A Pfaffian of a
polynomial matrix can, for example, be evaluated by interpolation at
polynomially many integer points. Its degree and the bit lengths of
the evaluation results are polynomially bounded.

## Implementation and checks

The [implementation](../scripts/0005/jones_prefix.py) takes cyclic
words of edge labels oriented as boundaries of a plane checkerboard
subgraph, plus the set of edges in that subgraph. Each label appears
twice overall. The set distinguishes the two sides of a boundary
when recovering a planar embedding. The function `prefix` returns
$r$ and the requested coefficients of $B$ in order.
The function `excludes_one` also traces the actual strands and compares
with the monomial prescribed by the writhe. A negative test result
is inconclusive.

It uses exact integer arithmetic. A power of two larger than twice
$`2^{c+2n}`$ serves as the base for packing coefficients. After
extracting the initial powers of $z$, computations can be reduced
modulo the base to the power $`j+1`$. The Pfaffian uses integer
elimination before reduction. The coefficient bound makes the
final signed digits unambiguous.

Run the [comparison](../scripts/0005/check_state_coefficients.py) with
`uv run scripts/0005/check_state_coefficients.py`. The reference
calculation uses a transfer over the vertices of the checkerboard
graph to sum the entire bracket independently of all matching and
chord calculations.

## References

1. Oliver T. Dasbach, David Futer, Efstratia Kalfagianni, Xiao-Song Lin
   and Neal W. Stoltzfus, “Alternating sum formulae for the determinant
   and other link invariants,”
   [arXiv:math/0611025](https://arxiv.org/abs/math/0611025).
2. Greg Kuperberg, “Kasteleyn cokernels,”
   [arXiv:math/0108150](https://arxiv.org/abs/math/0108150).

[ref]: #references
[bound]: jones-state-coefficients.md#the-matching-bound
[blocks]: jones-state-coefficients.md#proof-by-grouping-states
[nullity]: jones-interlacement.md#the-bracket-on-a-circle
[ring]: jones-state-coefficients.md#the-diagram
[normalization]: jones-state-coefficients.md#proof-by-grouping-states
