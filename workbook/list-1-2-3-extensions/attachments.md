# Attaching graphs at one vertex

- [Overview](#overview)
- [Unavoidable totals on a clique](#unavoidable-totals-on-a-clique)
- [Choosing the new edges first](#choosing-the-new-edges-first)
- [Attaching cliques with arbitrary gaps](#attaching-cliques-with-arbitrary-gaps)
- [Attaching small graphs](#attaching-small-graphs)
- [Separate targets on trees and cycles](#separate-targets-on-trees-and-cycles)
- [One cycle with trees attached](#one-cycle-with-trees-attached)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation.

We can [attach a clique][attach-cliques] to one vertex of any graph already
satisfying List 1-2, with arbitrary gaps throughout. This uses finite
differences and the signs of permutations. The method extends to [all graphs
of order at most eight][attach-small], so in particular it handles graphs with
arbitrarily many blocks of order at most nine.

On [trees and cycles][attach-trees] the new edges can even go to different old
vertices. All but one of the new edges can be fixed arbitrarily, and we can
name the one to keep free. At a single old vertex we can attach [any graph
with just one cycle][attach-one-cycle] by arbitrary edges.

With a common gap inside a clique we also have a second argument using the
[exact set of unavoidable totals][unavoidable].

**Builds on** the [pairing](cut-criterion.md#pairing-a-polynomial-with-itself)
for squarefree coefficients and the calculations modulo three for
[cliques](three-core.md#cliques), [trees](three-core.md#the-rank-calculation)
and [cycles](three-core.md#cycles-of-cubic-vertices).

## Unavoidable totals on a clique

Call a number *unavoidable* if every proper solution uses it at
some vertex. Take a clique on $`n\ge1`$ vertices with the same gap
at the vertices and edges. Scale the gap to one. Write $`p_i`$ for
the total at vertex $`i`$ with all choices low, including any fixed
offsets. Raising a label now adds one at each incident vertex.

**Theorem 57.** If the $`p_i`$ are not all congruent modulo one,
there is no unavoidable total. Otherwise take a median $`c`$ among
the $`p_i`$ and put $`L=\sum_i|p_i-c|`$. The unavoidable totals are
exactly

```math
\{c+j:j\in\mathbb Z,\ L<j<n-L\}.
```

For example, on ten vertices with eight initial zeros, one $`-1`$
and one $`2`$, precisely $`4,5,6`$ are unavoidable. The choice of
labels avoiding a given number can depend on that number.

### Two starting assignments

Number the vertices from one in nondecreasing order of $`p_i`$.
Think of a vertex label as the diagonal entry of a symmetric
zero-one matrix and of an edge label as the two corresponding
off-diagonal entries. The row sums are the increments over $`p`$.
The two rules

```math
i+j\ge n+2,\qquad i+j\ge n+1
```

for placing ones give row sums $`i-1`$ and $`i`$, respectively.
Either gives a proper assignment.

Suppose there is more than one residue class. To avoid a target
$`t`$, first use the first rule within its class, leaving all
edges to the other classes low. Pick one vertex outside the class.
Raise its edges to every vertex of the class now at or above $`t`$.
This skips $`t`$ and preserves distinctness. On the remaining
vertices sort again with the new offsets and use the first rule.
Different classes can never tie.

Henceforth subtract the median and take all $`p_i`$ integral.
We only have to consider an integer target $`t`$.

### A lower bound on the spread of the offsets

Let $`s_i`$ be the final totals. For disjoint sets $`A,B`$ of
sizes $`a,b`$ we have

```math
\sum_{i\in A}s_i-\sum_{i\in B}s_i\le a(n-b)+L.
```

Indeed the edges between the sets cancel. Each row in $`A`$ has
only $`n-b`$ remaining entries, and the offsets contribute at
most $`L`$.

Suppose the totals are distinct and avoid $`t`$. Let $`k`$ be
the number below $`t`$. If $`2k<n`$, take the largest $`k+1`$
and the smallest $`k`$ totals for $`A,B`$. The largest ones are
at least $`t+n-k,t+n-k-1,\ldots,t+n-2k`$ in descending order.
The smallest ones are at most $`t-1,\ldots,t-k`$ in descending
order. Thus the difference is at least
$`(k+1)(n-k)+t`$, giving $`L\ge t`$.

If $`2k>n`$, complement the matrix and negate the offsets, taking
$`s_i`$ to $`n-s_i`$. The same argument gives $`L\ge n-t`$.
If $`2k=n`$, take both sets of size $`k`$. Skipping $`t`$ gives
a difference of at least $`k(k+1)`$, so $`L\ge k`$.
In all cases $`L\ge\min(t,n-t)`$.

### Skipping a target

Conversely suppose $`L\ge\min(t,n-t)`$. By the same complementation
we can assume $`t\le n/2`$, so $`L\ge t`$. Let $`q,r`$ count
the negative and positive offsets, respectively. Neither exceeds
$`n/2`$.

If $`t<q`$, start with row sums $`i-1`$. Only a negative-offset
vertex could have total $`t`$. If one does, raise its diagonal
entry and those of all later vertices with the same offset.
These entries were zero, and the next larger offset leaves room
for the increase.

Now suppose $`q\le t`$. Split $`t=a+b`$ by taking

```math
a=\min\left(t,\sum_{p_i<0}|p_i|\right),\qquad b=t-a.
```

Thus $`q\le a`$ and the positive offsets sum to at least $`b`$.
We first use reduced offsets and aim for totals

```math
1,\ldots,n\quad\text{with one subtracted at positions }1,\ldots,t.
```

Reduce the negative magnitudes to positive integers summing to
$`a`$ and the positive ones to positive integers summing to
$`\max(b,r)`$. In each group retain one per vertex, then retain
as many further units as needed, starting at the smallest original
magnitudes, working outwards from the median. The discarded
**signed** offsets are nondecreasing in vertex order. On restoring
them, the negative ones are confined to the first $`t`$ positions
and the positive ones to the last $`n-t`$. Hence the desired totals
will remain strictly increasing and still skip $`t`$.

Here is how to get the desired totals with the reduced offsets.
First imagine the $`a`$ negative units spread one each over the
first $`a`$ vertices and the $`\max(b,r)`$ positive units spread one
each over the last $`\max(b,r)`$ vertices. Start with row sums
$`i`$. Lower the edges

```math
(a+j,n+1-j)\qquad(1\le j\le b)
```

and the diagonal entries at $`n+1-j`$ for $`b<j\le r`$.
All were high. The first $`t`$ totals have dropped by one, and
all other totals equal their indices.

### Concentrating the units

To put the negative units at their intended vertices, move the
units at $`q+1,\ldots,a`$ in this order to the first $`q`$ vertices,
as required. When moving a negative unit from $`i`$ to $`j`$ we
must transfer one unit of row sum from $`i`$ to $`j`$ to preserve
both totals. Row $`i`$ still has sum $`i`$, and row $`j`$ has sum
at most $`q+(i-q-1)=i-1`$.

Such a transfer is always possible between rows of strictly
decreasing sums. Their common edge cancels. Either the two
diagonal entries allow the transfer, or some third vertex has
a high edge to the first and a low edge to the second. Swap
the two labels in question. No other row sum changes.

If $`b>r`$, concentrate the positive units in the same way on the
last $`r`$ vertices. In reverse order the last $`b`$ row sums are
$`n-1,\ldots,n-b`$, so after complementing the matrix the very
same transfers apply. Complement back. This proves the construction
and the theorem. $`\square`$

## Choosing the new edges first

Here is another possible induction on $`G=H+v`$. Mark the
neighbors of $`v`$ in $`H`$. Can we fix the labels of the new
edges so that for **each** real number $`t`$ there is a proper
solution on $`H`$ avoiding $`t`$ on the marked vertices?
The old labels may depend on $`t`$. A positive answer would even
allow the vertex label at $`v`$ to be fixed.

**Theorem 58.** The answer is yes if $`H`$ is a disjoint union
of cliques with a common gap internally in each clique. The gaps
on the new edges are arbitrary.

*Proof.* Work separately on each clique and scale its gap to one.
Among the choices on the new edges minimize the largest multiplicity
of any initial total $`p_i`$, including the new edge contributions.
If the target is avoidable on the entire clique, use Theorem 57.

Otherwise $`L<\lfloor n/2\rfloor`$ and the offsets are congruent.
At least $`n-L`$ vertices have offset $`c`$. None of those vertices
is marked. Indeed changing its new edge would lower the largest
multiplicity, since $`n-L>\lceil n/2\rceil`$. Now use row sums
$`i-1`$ in order of increasing offset. At most $`L`$ vertices
are below the median and at most $`L`$ above. Accordingly each
marked vertex has total below $`c+L`$ or at least $`c+n-L`$.
This avoids every unavoidable target on the marked
vertices. $`\square`$

In particular we can attach these cliques to **any** vertex $`v`$
of a graph satisfying List 1-2 for arbitrary offsets, joining any
subset of each clique to $`v`$. First fix the joining edges, then
solve on the original graph with their contributions included.
Finally use its total at $`v`$ as the target on each clique.

### Why the choice matters

Even with all gaps one, we cannot always start a prescribed
vertex and **all** its incident edges low, or all high. For any
$`k\ge1`$ take two disjoint cliques of size $`2k`$, join them by
a matching of size $`k-1`$, and add a vertex $`v`$ adjacent to
everyone. The graph is $`k`$-connected. If we delete $`v`$ and
fewer than $`k-1`$ other vertices, a matching edge remains.

Give $`v`$ initial total zero and give the two cliques initial
totals $`-k`$ and $`3k`$, respectively. With all choices at $`v`$
low, the first clique must use zero. Indeed the matching adds
one at at most $`k-1`$ vertices, so the median stays $`-k`$ and
$`L\le k-1`$. With all choices at $`v`$ high, the same argument
forces $`4k+1`$ in the second clique, again the total at $`v`$.

Instead raise just the edges from $`v`$ to the second clique,
leaving the matching low. This gives $`2k`$ at $`v`$, strictly
between the ranges of the two cliques. Either starting assignment
from Theorem 57 works inside each clique.

## Attaching cliques with arbitrary gaps

**Theorem 59.** We can drop the common gap hypothesis in
[Theorem 58][edges-first]. In fact, pair the marked vertices of
each clique in any way, with at most one left over per clique.
In each pair fix one of the two joining edges arbitrarily.
Fix the joining edge at a leftover vertex arbitrarily as well.
We can choose the remaining joining edges so that the following
holds.

Give each pair its own forbidden total and each leftover vertex
its own forbidden total, **after** all joining edges are fixed.
There is a proper solution on the cliques avoiding the assigned
totals at all marked vertices.

For attachment at one vertex, use its final total for all these
targets. Thus a graph satisfying List 1-2 for arbitrary offsets
still does so after attaching a clique by any set of edges from
one old vertex. We can repeat the operation with a different
old vertex each time.

### A finite difference test

In a graph $`H`$ with marked set $`S`$, form

```math
F(z)=D_H(z)\prod_{i\in S}z_i,\qquad
D_H(z)=\prod_{ij\in E(H)}(z_i-z_j).
```

Write $`X_H`$ for the list of forms $`z_i`$ and $`z_i+z_j`$
corresponding to old vertices and edges. For a sublist product
$`Q`$ put $`R=Q(\partial)F`$. Suppose there are disjoint pairs
$`M`$ in $`S`$ such that

```math
R(z)=C\prod_{ij\in M}(z_i-z_j),\qquad C\ne0.
```

Then we can choose the joining edges in advance for **one common
target** on $`S`$. To allow a separate target per pair and per
leftover, with any number of leftovers, use the extra condition
below.

Indeed, with targets $`t_i`$ equal within each pair, we need a
nonzero value of

```math
F_t(z)=D_H(z)\prod_{i\in S}(z_i-t_i)
```

at the vector of totals. Require $`Q(\partial)F_t=R`$ for all
allowed targets. For a common target this follows by translating
every variable by the same amount. We verify it for separate
targets on a clique below.

Fix every old slot outside $`Q`$ arbitrarily. For each slot of
$`Q`$ take the difference between high and low evaluations of
$`F_t`$ divided by the gap. By the fundamental theorem of calculus
the iterated difference is the average of $`R`$ with those old
slots varying independently over the intervals between their
labels. It is independent of the targets.

Keep one joining edge per pair free. In this average the coefficient
of the product of their labels is $`\pm C`$. Indeed each label
appears in just the corresponding difference. Thus we can make the
average nonzero by choosing those labels from their lists, by
multilinear interpolation. For every choice of targets some term
in the iterated difference is then nonzero, as needed.

### Getting the pairs on a clique

Take $`H=K_n`$. Write $`s=|S|`$, $`T=V(H)\setminus S`$,
$`k=\lfloor s/2\rfloor`$ and $`l=\lfloor |T|/2\rfloor`$.
In addition to the $`k`$ prescribed pairs $`M`$, take a matching
$`N`$ of size $`l`$ on $`T`$ and choose one end of each edge of
$`N`$. Use

```math
Q=\prod_{i\in S}z_i
  \prod_{i\text{ chosen}}z_i
  \prod_{ij\notin M\cup N,\ i<j}(z_i+z_j).
```

The degree of $`Q(\partial)F_t`$ is at most $`k`$. It changes
sign on exchanging the ends of any pair of $`M`$. Indeed $`Q`$
is invariant under the exchange, and the Vandermonde factor in
$`F_t`$ changes sign. Thus the derivative is divisible by the
product of the $`k`$ differences. Its part of degree $`k`$ comes
only from $`F`$, so the scalar $`C`$ is independent of all targets.

It remains to show that

```math
\left\langle F,Q\prod_{ij\in M}(z_i-z_j)\right\rangle
=2^k C\ne0
```

using the [differentiation pairing][cuts]. As in the
[clique calculation](three-core.md#cliques), the exponents from the Vandermonde
are a permutation of $`0,\ldots,n-1`$. Each such indegree vector
comes from a unique order. Write the ranks as $`1,\ldots,n`$ in
order of increasing indegree. The two copies of $`\prod_{i\in S}z_i`$
in the pairing turn the factorial weight into

```math
\left(\prod_{j=0}^{n-1}j!\right)\prod_{i\in S}\,\mathrm{rank}(i).
```

An order contributes its permutation sign, with an additional
sign for each pair of $`M`$ according to which end comes later.
On $`N`$ the chosen end must come later.

Fix the set of ranks occupied by $`S`$. Within the subsequence
on $`S`$ inspect consecutive positions in pairs, swapping the
first two occupants who are not partners. This reverses the sign
and preserves every pair order. Do the same within $`T`$. The
surviving orders have intact pairs on each side with any leftover
last on its side. Permuting blocks of size two preserves sign.
Exchanging partners in $`M`$ changes two signs. Thus all
$`2^k k! l!`$ survivors contribute with the same sign.

Up to a fixed sign the shuffle of the two subsequences contributes
$`(-1)^{\sum_{i\in S}\,\mathrm{rank}(i)}`$. After summing over
the rank sets, the only factor still in question is therefore

```math
c_{n,s}=[x^s]\prod_{j=1}^n (1+(-1)^j jx).
```

### The alternating ranks

In fact $`c_{n,2a}`$ has sign $`(-1)^a`$ and $`c_{n,2a+1}`$ has
sign $`(-1)^{n+a}`$ whenever the index is in range. Induct on $`n`$
using

```math
c_{n,s}=c_{n-1,s}+(-1)^n n c_{n-1,s-1},
```

with out-of-range coefficients zero and $`c_{0,0}=1`$.
At even indices the two terms agree in sign when both are present,
so the absolute values are nondecreasing in $`n`$. At an odd index
$`2a+1`$ the terms oppose each other. The first term has magnitude
at most $`(n-1)|c_{n-2,2a}|`$ when present, by the preceding
recursion and the signs already proved. This is strictly less
than $`n|c_{n-1,2a}|`$. Thus the second term wins. This proves
nonvanishing and finishes Theorem 59. $`\square`$

## Attaching small graphs

**Theorem 60.** Let $`H`$ be connected on at most eight vertices
and let $`S`$ be any nonempty set of its vertices. Join the vertices
of $`S`$ to a new vertex $`v`$. With arbitrary two-element lists,
we can fix the joining edges so that **for every real $`t`$** we
can solve on $`H`$ avoiding $`t`$ on $`S`$.

Thus we can attach $`H`$ at any vertex of a graph already satisfying
List 1-2 for arbitrary offsets. We even preserve the existence of a
nonzero squarefree coefficient. This gives List 1-2 on all graphs
whose blocks have order at most nine, with the label of one vertex
per component fixed arbitrarily. Indeed build outwards from that
vertex one block at a time. Removing the attachment vertex of the
block leaves a connected graph, including a singleton for a bridge.
By [Theorem 59][attach-cliques] we can also allow clique blocks of
arbitrary order.

### A criterion for arbitrary order

Use $`F=D_H\prod_{i\in S}z_i`$ as before and put
$`d=|E(H)|+|S|`$. For a product $`Q`$ of distinct old slots write
$`R_Q=Q(\partial)F`$. Suppose some linear combination

```math
R=\sum_Q c_Q R_Q,\qquad \deg Q=d-r,
```

is invariant under common translations and has a nonzero
squarefree term supported on $`S`$. This includes a nonzero
constant when $`r=0`$.

This already suffices for a **squarefree coefficient**, even
when attaching $`H`$ to an old graph at $`v`$. To see this,
first consider only the factors for the edges of $`H`$ and
the joining edges. They form $`F`$ at the totals in $`H`$ with
the total at $`v`$ subtracted from every entry. Apply the
combination of derivatives in the internal labels specified
by the products $`Q`$. This gives $`R`$ at those arguments, so
the subtraction drops out. Set the internal labels to zero.
We are left with $`R`$ evaluated at the joining labels on $`S`$
and zeros elsewhere. Extract the given squarefree term. In the
full graph take also the old squarefree monomial at the other
side of the attachment. Its degree accounts for every old
factor, so none of them can contribute a joining label.

For the stronger statement about choosing the joining edges
**first**, one product $`Q`$ suffices if $`R_Q`$ itself passes
the criterion. Indeed use the iterated difference from Theorem 59
with a common target. The average is independent of the target
and has the same top-degree terms in the joining labels as $`R_Q`$
restricted to $`S`$. Apply the Nullstellensatz. With a linear
combination we must check that the lower terms in the averages
do not reintroduce the target.

### One extra degree

Pair vertices of $`S`$ with identical closed neighborhoods in $`H`$,
forming a matching $`M`$ of size $`k`$. Write
$`B=\prod_{ij\in M}(z_i-z_j)`$. Use products $`Q`$ which are
invariant under exchanging partners and which all use the same
slots incident to vertices covered by $`M`$. As in Theorem 59,
the derivatives are divisible by $`B`$.

1. In degree $`d-k`$ for $`Q`$, one nonzero derivative suffices.
2. In degree $`d-k-1`$ write $`R_Q=B\ell_Q`$ for linear forms
   $`\ell_Q`$. It suffices that their span contain a form $`\ell`$
   with $`\ell(\mathbf1)=0`$ and a nonzero coefficient at some
   unpaired vertex of $`S`$. The product $`B\ell`$ then has the
   required squarefree term.

For the second test take the same combination of normalized
iterated differences, fixing each slot outside its product at
its low label. The average for $`Q`$ uses

```math
B(z)\big(\ell_Q(z)-t\ell_Q(\mathbf1)\big).
```

The average of $`B`$ is the same for every product since the
slots affecting it are the same. The terms in $`t`$ therefore
cancel. The top-degree argument again fixes the joining labels
independently of $`t`$.

### Finite verification

Here are counts with all nonempty marked sets on one representative
of each connected graph. The first test column counts failures
with the initial product below. The last column counts those still
left after varying the product and allowing one extra degree.

| Order | Marked graphs | First test failures | Remaining |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 0 |
| 2 | 3 | 0 | 0 |
| 3 | 14 | 0 | 0 |
| 4 | 90 | 13 | 0 |
| 5 | 651 | 74 | 0 |
| 6 | 7,056 | 876 | 0 |
| 7 | 108,331 | 8,763 | 0 |
| 8 | 2,834,835 | 125,088 | 1 |

To reproduce the calculation use `geng -qc n`. In each class of
identical closed neighborhoods pair as many marked vertices as
possible and separately as many unmarked vertices as possible.
These give $`M,N`$ respectively. The initial product is the one
from Theorem 59, using just the edges of $`H`$. Choose either end
of each edge of $`N`$. Permutations within a class are automorphisms,
so one can also group the marked sets by their sizes in the classes.

Try products obtained from this initial product by adding at most
one unused vertex slot, deleting at most one original vertex slot
and deleting at most one edge slot. Keep the slots incident to
$`M`$ unchanged, and use only the two indicated degrees.
For the linear test form rows consisting of $`\ell_Q(\mathbf1)`$
and the coefficients at unpaired marked vertices. Check whether
the rank exceeds the rank of the first column.

All these checks can use integers. Expand $`F`$ and apply the
derivatives one slot at a time, using the sum of the two endpoint
derivatives for an edge slot. To extract the scalar or the linear
form apply also $`B(\partial)`$, giving a factor $`2^k`$.
Indeed $`\ell_Q`$ is symmetric in each pair. Equivalently pair
$`F`$ with $`QB`$ or, for the linear coefficients, with $`QBz_i`$.

The last graph is a clique on $`a,b,c,d`$ with a private leaf
$`a',b',c',d'`$ at each vertex. All eight vertices are marked.
Take every slot except the edge slots $`aa',bb'`$. The quadratic
$`R_Q`$ changes sign on exchanging $`a,b`$ together with their
leaves, and likewise for $`c,d`$. Hence it is a sum of products of
one difference from each of the two groups, so is translation
invariant. The coefficient of $`z_a z_{c'}`$ has absolute value
$`3456`$, by the same differentiation rule. The single-product
test applies. $`\square`$

**Open step.** Does the translation-invariant combination in the
criterion exist on every connected marked graph? This would
suffice for the full conjecture. Delete any vertex and apply
the criterion to each remaining component, marking the neighbors
of the deleted vertex.

## Separate targets on trees and cycles

**Theorem 61.** Let $`H`$ be a tree or a cycle, with two distinct
real choices per vertex and edge. At **any one** specified vertex
$`r`$ give two choices of an extra offset. We can fix that offset
so that, for **every** subsequent assignment of one forbidden
total per vertex, there is a proper solution avoiding them all.

If one vertex has no forbidden total, we need no extra choice of
offset anywhere.

In particular we can add $`H`$ to any graph satisfying List 1-2
for arbitrary offsets, with at most one edge from each vertex of
$`H`$ to the old graph. The old endpoints can be arbitrary. If
everyone has such an edge, choose any one to supply the extra
offset. Fix all other joining edges arbitrarily. After choosing
the offset, solve on the old graph, then use the old endpoint
totals as the forbidden totals.

Even for a single edge with lists $`\{0,1\}`$ throughout, we
cannot just drop the extra offset if both vertices have targets.
Every proper solution has a total of one at one of its ends.

### Using the next coefficients

Write $`F=D_H\prod_i z_i`$ and let $`d`$ be the number of
vertex and edge slots of $`H`$. For each slot $`g`$ take the
product $`Q_g`$ of all the other slots in $`X_H`$. Form rows
indexed by the vertices, with entries

```math
V_{ig}=\langle F/z_i,Q_g\rangle,\qquad
D_{ig}=\langle\partial_i F,Q_g\rangle.
```

If the coefficient using all $`d`$ slots is nonzero, no extra
offset is needed, even with all vertices marked. Otherwise we
claim that every $`V_i`$ is nonzero and, for every $`r`$,
$`D_r`$ lies outside the span of the $`V_i`$ over the reals.

The first claim gives the assertion with no target at $`i`$ by
the Nullstellensatz. For the second take a column combination
annihilating all $`V_i`$ but not $`D_r`$. Apply that combination
of [normalized differences](#a-finite-difference-test) to
$`D_H\prod_i(z_i-t_i)`$, fixing each omitted slot at its low
label. The derivatives have order $`d-1`$, so the only dependence
on the targets is through the constants $`-\sum_i t_i V_{ig}`$.
These cancel. The result is affine in the extra offset at $`r`$
with nonzero slope given by the combination on $`D_r`$. We can
therefore choose the offset in advance.

On an even cycle the top coefficient works. On an odd cycle
the [cycle calculation](three-core.md#cycles-of-cubic-vertices) gives
both claims, using rotation to take any $`r`$.

### Selecting the vertex on a tree

Use the [path pairing](three-core.md#the-rank-calculation), working
modulo three. Write $`p_i,p_e`$ for the vertex and edge indicators
on paths, $`q_i`$ for the multiplicity of $`i`$ among the two
ends, and $`q_u=\sum_i u_i q_i`$ for a vector $`u`$.
Thus $`2p_i=q_i+\sum_{e\ni i}p_e`$. The signs $`\chi_i`$ of the
two parts sum to zero since the top coefficient vanished.

In this pairing $`V_i`$ is represented up to a nonzero factor
by $`p_i`$, and $`D_r`$ by $`q_r`$. Indeed the surviving terms
of $`F`$ are indexed by a root $`a`$ of exponent one, with all
other exponents two. Differentiating at $`r`$ and pairing leaves
the same factorial weight $`2^{n-1}`$ for every root, where
$`n=|V(H)|`$. Thus the entry is proportional to

```math
\sum_a\chi_a p_g(a,r)=\chi_r\langle q_r,p_g\rangle.
```

For $`a=r`$ this uses $`-2=1`$ in the field.

Call an edge active when the signs on either side sum to a
nonzero element. Every vertex touches an active edge. We show
that the $`n`$ rows represented by the $`p_i`$, together with
the row represented by $`q_r`$, are independent.

Suppose $`\sum_i 2u_i p_i-cq_r`$ pairs to zero with every column.
By the endpoint identities in the path pairing, testing against
all $`q_v`$ gives

```math
u_i+u_j=0\quad(ij\text{ active}),\qquad
\sum_i\chi_i(u_i-c\mathbf1_{i=r})=0.
```

Indeed the active edge pairings and the signed sum are independent
functionals of $`v`$. An inactive edge pairs to zero with every
column. For two distinct edges the pairing is the product of the
signed sums on their two outer sides, and for one edge paired
with itself it is the product on the two sides. Testing against
each active edge now gives

```math
\sum_{i\in A}\chi_i(u_i-c\mathbf1_{i=r})=0
```

on either side $`A`$ of that edge. By subtraction this holds
on every component of the inactive edges, including singletons.

Form a bipartite graph on the components of the active edges
and the components of the inactive edges, including isolated
vertices on both sides. Each original vertex gives an edge
between its two components. This graph is connected with $`n`$
edges and $`n+1`$ vertices, so it is a tree.

On an active component $`\chi_i u_i`$ is constant. Thus each
active component carries a value, and at every inactive component
the neighboring values sum to zero except possibly at the one
containing $`r`$. Root the tree there. Every active component
has degree at least two. A deepest active component of nonzero
value would therefore violate the equation at one of its children.
Hence $`u=0`$ and then $`c=0`$. This proves independence modulo
three and hence over the reals, as required. $`\square`$

## One cycle with trees attached

**Theorem 62.** The conclusion of [Theorem 60][attach-small] holds
for a connected graph $`H`$ with just one cycle, of arbitrary order.
Thus given a marked set $`S`$ we can fix the edges from $`S`$ to
one old vertex before we know its total. At most one of those
edges needs a special choice. We also preserve the existence of
a nonzero squarefree coefficient.

In particular this gives List 1-2 on any graph that becomes a
pseudoforest on deleting a vertex, even prescribing the label at
that vertex. Here a pseudoforest is a graph with at most one cycle
per component. Use [Theorem 61][attach-trees] on tree components.

### Reduction to a rank of two

If the cycle is even, we may forbid one arbitrary total per vertex
with no extra offsets. Modulo cubes over $`\mathbb F_3`$ the
polynomial $`F=D_H\prod_i z_i`$ has just the term with all powers
two, with coefficient $`\pm2`$. Indeed directing each edge toward
the variable chosen gives indegree one everywhere, with two
choices on the cycle and all other edges pointing away from it.
Use the [injectivity argument](three-core.md#connected-sets-of-negative-weight).

If some cycle vertex $`j`$ is unmarked, use $`F/z_j`$ instead.
Choose any other cycle vertex as a source and direct both arcs
toward $`j`$, keeping the other edges outward. This orientation
is unique with its indegrees and every exponent is at most two.
Again the same argument applies.

So suppose the cycle is odd and entirely marked. Prune unmarked
leaves until all leaves are marked. We may fix the pruned edge
labels arbitrarily and put the leaves back in reverse order by
choosing their vertex labels. For coefficients use the vertex
variable of each pruned leaf in its edge factor in deletion order.

Use $`F`$ on the remaining graph, imposing the same target at
**every** vertex, even unmarked ones. In the notation of Theorem 61
we show that the rows $`D_i`$ for cycle vertices and leaves have
rank at least two. A column combination can then kill
$`\sum_i V_i=\sum_i D_i`$ without killing all these rows. The
equality follows by differentiating in the common translation
direction. The normalized differences from Theorem 61 now allow
one joining edge to be chosen independently of the target, with
all others fixed arbitrarily.

For squarefree coefficients use the same combination as in
[Theorem 60](#a-criterion-for-arbitrary-order), including the
extra factors at unmarked vertices. If a product has a nonzero
squarefree coefficient, each factor has one, by working modulo
the squares of all slots.

### Three numbers at a root

Index the cycle clockwise, and root the attached trees at the
cycle vertices. Use $`z_u-z_v`$ on an edge from a child $`u`$ to
its parent $`v`$, and $`z_j-z_{j+1}`$ on cycle edges. Recall
that

```math
D_{ig}=\langle F,z_iQ_g\rangle.
```

In ordinary branches the orientations on the two sides of this
pairing agree, by peeling leaves. For a rooted tree let
$`A,B,C`$ be its signed sums of factorial weights with $`0,1,2`$
extra incoming edges at the root, respectively. More precisely
the weights include the vertex factors of $`F`$, so with child
trees indexed by $`h`$ the three numbers are

```math
M(q)=\sum_k (1+q+k)!\,[x^k]\prod_h(B_h-A_hx),
\qquad (A,B,C)=(M(0),M(1),M(2)).
```

An edge pointing into the root contributes $`-A_hx`$. An edge
pointing away contributes $`B_h`$. Thus $`B`$ is prime to three
by induction, and $`C`$ is a multiple of three.

Write $`a=A/B`$ and $`c=C/(3B)`$ modulo three. If $`s_1,s_2`$
are the first two elementary symmetric functions of the child
values $`a_h`$, the formula gives

```math
a=(1+s_1)/2,\qquad c=1-s_1-s_2.
```

Call a root flexible if deleting one child tree changes $`c`$.
At a root that is not flexible **both $`a,c`$ are nonzero**.
Indeed the change on deleting $`h`$ is
$`a_h(1+s_1-a_h)`$. If all changes vanish, all nonzero child
values equal $`1+s_1`$. If there are $`k`$ of them,
$`(1-k)(1+s_1)=1`$, so $`k`$ is zero or two modulo three.
Substitution gives $`c=1`$ or $`-1`$, respectively.

### Two columns at each cycle vertex

Let $`Y_j`$ denote the column omitting the vertex slot at $`j`$,
and $`E_j`$ the column omitting the cycle edge from $`j`$ to
$`j+1`$. Use the columns

```math
L_j=Y_j-E_j,\qquad R_j=Y_j-E_{j-1}.
```

Divide all entries by $`3\prod_k B_k`$, the product taken over
the cycle. In the following calculations we need only entries
with row and column at different cycle vertices. These entries
are integral at three, so we can reduce them modulo three.

Start the numbering at $`j=0`$ and write $`l`$ for the cycle
length. For the ordinary row at $`1\le i<l`$ the two entries are

```math
a_0\sum_{k=1}^{i}(-1)^k c_k,\qquad
a_0\sum_{k=i}^{l-1}(-1)^k c_k. \tag{26}
```

Here is a derivation. On the signed side let $`x_k=1`$ mean
that edge $`k`$ points clockwise. The two cyclic orientations
cancel since they have the same indegrees and opposite signs.
For $`Y_0`$ the plus side must move one unit of indegree from
$`i`$ to zero. Thus it reverses a directed path from zero to
$`i`$. There is one contribution per such path, including both
if both arcs work.

For $`E_0`$ instead, fill the omitted edge back in. Its head must
send one unit along the remaining path to $`i`$, possibly a path
of length zero. If its head is 1 this counts the clockwise paths
in $`Y_0`$. If its head is zero this counts just the counterclockwise
paths with $`x_0=0`$. Hence $`L_0`$ counts counterclockwise paths
with $`x_0=1`$, so zero is a source. Likewise $`R_0`$ counts
clockwise paths with zero a source.

Each sink contributes a factor divisible by three, so after
division only one sink $`k`$ remains. The first $`k`$ edges
point clockwise and the rest counterclockwise. The two path
conditions give exactly the ranges in (26).

### Changing a row or a column

At a flexible vertex $`i`$ we can also use a row giving at
$`L_0,R_0`$ the entries

```math
a_0(-1)^i,\qquad a_0(-1)^i. \tag{27}
```

Indeed choose the child whose deletion changes $`c_i`$, and
use the row at a leaf of that child tree. The signed side must
send the unit down the path from $`i`$ to the leaf, and the plus
side reverses it. This follows by counting indegrees in each
subtree along the path. Thus at $`i`$ we use the weights with
that child tree deleted. The path below contributes a common
factor prime to three, a product of $`B`$ values for the trees
left at its vertices after removing its edges. Divide out this
factor and normalize the new $`B_i`$ to the old one. Subtract the
old row. In (26) only $`c_i`$ changes, giving (27) after rescaling.

At **every** cycle vertex $`j`$ we can form a column $`Z_j`$
giving the sum of the two entries in (26) or (27) with $`a_j`$
replaced by one. For $`a_j\ne0`$ use $`(L_j+R_j)/a_j`$.
Otherwise choose a child $`h`$ with $`a_h\ne0`$, which exists
since $`1+s_1=0`$. Use the column omitting its vertex slot.
Now the signed path from $`h`$ to the row starts by going up to
$`j`$. At $`j`$ the weights for zero or one incoming cycle edge
become $`-A_h B'`$ and $`-A_h C'`$, respectively, where the
prime indicates deletion of that child tree. The first is a
unit modulo three, the second vanishes modulo three. The path
requires an outgoing cycle edge at $`j`$. Since a cycle sink
already accounts for the factor three, only a source at $`j`$
survives, with both paths counted when applicable. Rescaling
by the unit $`-A_h B'/B_j`$ gives the claimed column.

### Finding the rank

Suppose the rank were at most one over the rationals.

If no vertex is flexible, each $`L_j`$ is nonzero at row $`j+1`$.
Hence all rows and columns of this submatrix are nonzero modulo
three off the diagonal somewhere. If an off-diagonal entry were
zero modulo three, use the nonzero entries in its row and column
to contradict rank one. For this argument the diagonal entries
of the ordinary rows are also integral at three, since the cyclic
orientations cancel and every other orientation has a sink.
In particular (26) at $`i=j+2`$ forces $`c_{j+1}\ne c_{j+2}`$
at every step, impossible with two nonzero values on an odd cycle.

Suppose there is a flexible vertex and some vertex $`j`$ that
is not flexible. Number from $`j=0`$. At the flexible row (27)
the columns $`L_0,R_0`$ agree and are nonzero. Thus (26) must
also agree in its two entries for every $`i\ne0`$. Comparing
successive equations gives $`c_i=c_{i+1}`$ for $`1\le i<l-1`$.
The first equation then forces all these $`c_i`$ to be zero.

This leaves at most one vertex that is not flexible, including
the case where all are flexible. Use (27) wherever possible.
At the possible exception use (26) divided by its nonzero $`c_i`$.
On the columns $`Z_j`$ the resulting off-diagonal entries are
$`2(-1)^{d(j,i)}`$, where $`d`$ is clockwise distance. These
are nonzero and skew-symmetric since $`l`$ is odd. On any three
indices the two products around the triangle have opposite signs,
whereas rank one makes them equal. This contradiction finishes
the proof. $`\square`$

[cuts]: cut-criterion.md#a-cut-criterion-for-arbitrary-lists
[unavoidable]: #unavoidable-totals-on-a-clique
[edges-first]: #choosing-the-new-edges-first
[attach-cliques]: #attaching-cliques-with-arbitrary-gaps
[attach-small]: #attaching-small-graphs
[attach-trees]: #separate-targets-on-trees-and-cycles
[attach-one-cycle]: #one-cycle-with-trees-attached
