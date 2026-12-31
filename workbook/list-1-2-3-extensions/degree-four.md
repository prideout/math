# Graphs of maximum degree four

- [Overview](#overview)
- [Induced trees in 4-regular graphs](#induced-trees-in-4-regular-graphs)
- [Maximum degree four](#maximum-degree-four)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation. Numbers in brackets refer to the [references](references.md).

For [4-regular graphs][trees4] we prove the conjecture whenever the vertices
split into two induced trees or an induced tree and an induced cycle. Here we
use a [coefficient test][shift] and parities of numbers of Eulerian
orientations. A [deletion argument][four] goes further, covering **all graphs
of maximum degree at most four** with arbitrary lists.

**Builds on** the test with [any set of odd
positions](coefficient-tests.md#an-arbitrary-set-of-odd-positions), the
[pairing](cut-criterion.md#pairing-a-polynomial-with-itself) for squarefree
coefficients and the [cubic case](three-core.md#cubic-components) of
Theorem 4.

## Induced trees in 4-regular graphs

**Theorem 15.** If a 4-regular graph admits a partition into two
induced trees, $`P_G`$ has a nonzero squarefree coefficient. In
particular List 1-2 holds for arbitrary real lists.

There is a version for odd order too. A *theta* consists of three
internally disjoint paths with the same two distinct endpoints.
By pruning we mean deleting leaves repeatedly.

In fact the proof of Theorem 15 needs only an induced tree on
$`k-1`$ vertices of a $`2k`$-vertex graph whose removal leaves
a connected graph pruning to a theta.

**Theorem 16.** Let $`G`$ be 4-regular of order $`2k+1`$. Suppose
there is a set $`S`$ of $`k-1`$ vertices inducing a tree, with
$`H=G-S`$ connected. Suppose the graph $`K`$ left by pruning $`H`$
contains a theta. Exclude two shapes for $`K`$.

- The complete graph on four vertices. Proper subdivisions are allowed.
- Four internally disjoint paths with the same two endpoints.

Then $`P_G`$ has a nonzero squarefree coefficient.

For example, Theorem 16 applies if the vertex set splits into an
induced tree and an induced cycle, with $`k\ge3`$. We verify this
after the proof.

### The two decompositions

In Theorem 15 write $`A,B`$ for the parts. Counting crossing edges
gives $`2|A|+2=2|B|+2`$. Write $`|A|=|B|=k`$. Take a leaf $`u`$
of $`G[B]`$ and put $`S=B\setminus\{u\}`$, $`H=G-S`$. Pruning
$`H`$ leaves a theta $`K`$. Indeed $`u`$ has three neighbors in
the tree on $`A`$. Their minimal subtree together with the three
edges to $`u`$ forms the theta.

In both theorems put $`T=V\setminus S`$, $`s=|S|=k-1`$,
$`t=|T|`$, $`n=s+t`$. Counting edges from the two sides gives

```math
e(T)=e(S)+2(t-s)=2t-s-1.
```

Thus $`K`$ has cycle rank $`t-s`$, two in Theorem 15 and three in
Theorem 16. All branches pruned off are trees attached at one vertex.

In the odd case fix a theta in $`K`$. There is just one extra
independent cycle. Hence we have either an additional path between
two distinct vertices of the theta, or an additional cycle joined
to the theta by a path of length zero or more. Indeed, contracting
the theta gives a connected graph with just one cycle, in which
only the contracted vertex can be a leaf.

Suppress the vertices of degree two in $`K`$, writing $`ab`$ for
a path between branch vertices and $`aa`$ for a cycle at $`a`$.
These are the six possibilities under the hypotheses of Theorem 16.
Repeated entries stand for different paths.

| Case | Paths of $`K`$ |
| :--- | :--- |
| 1 | $`ab,ac,ad,bc,bd,cd`$ |
| 2 | $`ab,ab,cd,cd,ac,bd`$ |
| 3 | $`ab,ab,ac,ac,bc`$ |
| 4 | $`ab,ab,ac,bc,cd,dd`$ |
| 5 | $`aa,ab,ac,bc,bc`$ |
| 6 | $`ab,ac,ac,ac,bb`$ |

For an extra path, its endpoints can be internal to different
theta paths, internal to the same path, or one internal and one
a branch vertex. These give cases 1–3. Two branch endpoints would
give four parallel paths. An extra cycle can have a positive length
connection to an internal vertex, meet it directly, or have a
positive length connection to a branch vertex. These give cases
4–6. A cycle meeting a branch vertex directly would give degree five.

In all six cases we can choose a degree-two vertex $`x`$ of $`K`$
whose deletion leaves a connected graph pruning to a theta.

- In case 1 choose an internal vertex of any subdivided edge.
- In cases 2 and 3 use an internal vertex of one of the two $`ab`$
  paths. At least one of them has such a vertex by simplicity.
- In cases 4–6 use an internal vertex of the extra cycle.

### An indegree vector with three orientations

Choose $`w\in S`$. In the even case choose a branch vertex $`v`$
of the theta. In the odd case choose a branch vertex $`v`$ of the
theta remaining after deleting $`x`$ and pruning. Put

```math
U=\begin{cases}
V\setminus\{w,v\}&(n\text{ even}),\\ {}
V\setminus\{w,v,x\}&(n\text{ odd}),
\end{cases}
\qquad \alpha=\mathbf1_U+2\mathbf1_T.
```

There are exactly three orientations with indegree vector $`\alpha`$.
The desired indegrees on $`S`$ sum to $`s-1`$, so the tree points
away from $`w`$ and every crossing edge points into $`T`$. We
therefore need outdegree one in $`H`$, except for outdegree two at
$`v`$ and, in the odd case, at $`x`$.

Pruned branches must point toward $`K`$, working in from the leaves.
In the odd case $`x`$ must now send both its edges outward, so delete
it and again direct pruned branches inward. In the remaining theta
we choose two of the three paths to run from $`v`$ to the other
branch vertex. The last path runs back to $`v`$. This proves the
count, so $`c_\alpha`$ is odd.

### Isolating a single term

In the ring over $`\mathbb F_2`$ with $`x_e^2=0`$, write
$`q_i=e_2(X_i)`$ for the sum of the six pair products on the four
edges at $`i`$. Since $`m-|U|=2t`$, the [coefficient test][shift]
asks us to show that

```math
\sum_{|T'|=t} c_{\mathbf1_U+2\mathbf1_{T'}}\prod_{i\in T'} q_i
\ne0.
```

The term for $`T`$ occurs. We isolate it by multiplying by a quadratic
$`R_i`$ at every $`i\in S`$. Each $`R_i`$ will be a sum of two
distinct pair products at $`i`$. We have $`R_i q_i=0`$, since each
pair has just one complementary pair. This kills every term except
the one for $`T`$. It remains to get

```math
\prod_{i\in S}R_i\prod_{i\in T}q_i=\prod_{e\in E}x_e. \tag{7}
```

### A path reversal in the tree

Orient the edges meeting $`S`$ so that every vertex of $`S`$ has
indegree two. Call this a partial orientation. Let $`f`$ be the
parity of the number of completions to an Eulerian orientation,
one with indegree two everywhere.

It suffices to show $`f`$ is nonconstant. Indeed two partial
orientations are connected by reversals of directed paths starting
and ending in $`T`$ and running through $`S`$. The edges on which
they differ balance at every vertex of $`S`$, so pair arrivals
with departures there. There is no cycle inside $`S`$, since it
induces a tree. The two ends in $`T`$ may coincide.

Take one such reversal changing $`f`$. At each vertex of $`S`$ on
the path use the two incoming pairs before and after reversal as
the two terms of $`R_i`$. At each other vertex of $`S`$ use its
original incoming pair and any second pair reversing the status of
the edge toward the path in the tree.

The coefficient in (7) counts Eulerian orientations using one of
the two specified pairs at each vertex of $`S`$. Choices along
the path must agree, giving exactly the two path directions.
Off the path the original incoming pairs are forced, working
outward. Thus the coefficient is the sum of the two values of
$`f`$, which is one.

### Extending directions on the core

We now produce two partial orientations with different values of
$`f`$. For a fixed Eulerian orientation, other completions can
differ only on $`K`$. Indeed the edges reversed between completions
form a balanced directed graph in $`H`$, a union of directed cycles.
Thus we can count completions by orienting $`K`$ with prescribed
imbalances, meaning outdegree minus indegree.

Write $`F`$ for the graph left after removing the edges of $`K`$
and discarding isolated vertices. It is connected. It contains
the tree on $`S`$, and every pruned branch has a leaf adjacent to
$`S`$. Each vertex of $`K`$ still having a free edge thus reaches
$`S`$ directly or through a pruned branch.

Let $`b_i`$ denote the imbalances on $`K`$, zero off $`K`$. They
sum to zero and agree in parity with the degrees in $`F`$. We will
use $`b_i=0`$ at every vertex of degree four in $`K`$. To get an
Eulerian orientation we need imbalances $`-b_i`$ on $`F`$. This is
possible exactly when

```math
\left|\sum_{i\in X} b_i\right|\le|\delta_F(X)|
\qquad(X\subseteq V(F)). \tag{8}
```

Necessity follows by counting across the cut. For sufficiency,
assign each edge to a head by matching it to a slot at one of its
endpoints. Give $`i`$ exactly $`(\deg_F(i)+b_i)/2`$ slots. By (8)
the slots in each set $`X`$ suffice for its internal edges, giving
Hall's condition, and the total number of slots is correct.

If the positive imbalances sum to at most two, (8) is automatic.
The two sides have the same parity and every nontrivial cut has
size at least one. For positive sum three the only obstruction
is a bridge of $`F`$ separating all positive vertices from all
negative ones.

### Two counts for a theta

In Theorem 15 let $`a,b`$ be the branch vertices. Use imbalance
one at $`a`$ and minus one at $`b`$, zero elsewhere. This gives
three orientations, choosing which path runs back to $`a`$.

Next choose an internal vertex $`z`$ of a path. Give $`z`$
imbalance two and $`a,b`$ each minus one. The two segments from
$`z`$ point outward, and the other two paths must run in opposite
directions. This gives two orientations.

Both specifications extend by (8). Restrict the extensions to the
edges meeting $`S`$. Their completion counts have different parity,
as required for (7). This proves Theorem 15. $`\square`$

### Counts for three independent cycles

Use the path names in the table for Theorem 16. We write $`abc-dzz`$
for imbalances one at $`a,b,c`$, minus one at $`d`$, minus two
at $`z`$ and zero elsewhere. In case 1 take $`z`$ internal to
$`ab`$, relabeling the subdivided edge as needed. In cases 4 and 6
take $`z`$ internal to the extra cycle. In case 5 take two distinct
internal vertices $`y,z`$ on that cycle.

| Case | Odd choice | Count | Even choice | Count |
| :--- | :--- | ---: | :--- | ---: |
| 1 | $`abc-dzz`$ or $`abd-czz`$ | 3 | $`ab-cd`$ | 4 |
| 2 | $`ad-bc`$ | 5 | $`ab-cd`$ | 4 |
| 3 | $`b-c`$ | 5 | See below | |
| 4 | $`acd-bzz`$ or $`bcd-azz`$ | 3 | $`ab-cd`$ | 4 |
| 5 | $`byy-czz`$ or $`cyy-bzz`$ | 3 | $`b-c`$ | 6 |
| 6 | $`bc-zz`$ | 3 | $`b-c`$ | 6 |

Here are details for computing the table. Split each listed path
at the marked internal vertices. Every segment must run in one
direction. Starting with the constant 1, for each segment from
$`i`$ to $`j`$ multiply by

```math
X_i/X_j+X_j/X_i.
```

Read off the coefficient with exponents the prescribed imbalances.
For example in case 2 with $`ad-bc`$, the two paths between $`a,b`$
either both run toward $`b`$, forcing both paths between $`c,d`$ to
run toward $`c`$, or they split, forcing the other pair to split.
The two single paths are then determined, giving $`1+2\cdot2=5`$.
An unsplit loop contributes a factor of two.

In each entry offering two choices at least one extends. Indeed
the positive sets share a vertex, the negative sets share $`z`$,
and the two choices interchange two other vertices. Two bridges
separating the respective signs would lie on the path from the
common positive vertex to $`z`$ in a spanning tree of $`F`$.
Their positive sides would be nested, which the interchange forbids.
All entries with just one choice in the table extend automatically.

It remains to find an even count for case 3.

- If $`H`$ has a leaf, direct its three edges to $`S`$ into the
  leaf. There is no Eulerian completion. To orient the remaining
  edges meeting $`S`$, root its tree anywhere and work outward.
  Each vertex has at most two directions fixed when visited, its
  parent edge and possibly one edge to the leaf. Thus we can give
  each vertex of $`S`$ two edges in each direction.
- If $`bc`$ has an internal vertex $`z`$, use $`bc-zz`$. There
  are four orientations. Both doubled pairs must split.
- Otherwise $`H=K`$ and $`bc`$ is a single edge. Only $`b,c`$
  have degree three in $`K`$, and only $`a`$ has degree four.
  Each remaining vertex of $`K`$ has two distinct neighbors in
  $`S`$. Some leaf of the tree on $`S`$ has at least two such
  neighbors $`y,z`$ in $`K`$, since the two leaves together
  have six edges into $`K`$ and only two meet $`b,c`$. Here
  $`s\ge2`$ since the doubled paths need internal vertices.
  Neither edge from this leaf to $`y,z`$ is a bridge of $`F`$,
  as each lies on a cycle through the tree on $`S`$. Hence no
  bridge separates $`y`$ from $`z`$.

  Interchanging $`b,c`$ or $`y,z`$ if necessary, the positions
  can be listed as follows. The two vertices are on different
  $`ab`$ paths, or in order $`a,z,y,b`$ on one path, or $`z`$
  is on an $`ab`$ path and $`y`$ on an $`ac`$ path. In all
  three positions $`byy-czz`$ gives two orientations by the
  segment rule. This extends since a blocking bridge would have
  to separate $`y,z`$.

This finishes Theorem 16. $`\square`$

### A tree and a cycle

Suppose $`A`$ induces a tree and $`B`$ a cycle. Counting crossing
edges gives $`|B|=|A|+1=k+1`$. Each vertex of $`B`$ has two
neighbors in $`A`$. Choose consecutive vertices $`u,v`$ of $`B`$
with different pairs of neighbors. Such a choice exists since a
leaf of $`A`$ sees three cycle vertices and $`k+1\ge4`$.

Use $`S=B\setminus\{u,v\}`$. In the tree on $`A`$ let $`P,Q`$ be
the paths between the two neighbors of $`u,v`$ respectively.
Adjoin $`u,v`$ with their edges into $`A`$ and the edge $`uv`$.

- If $`P,Q`$ are disjoint, the unique path joining them and the
  edge $`uv`$ connect two cycles, giving case 2 after pruning.
- If they meet at a single vertex, this gives case 3.
- If they share a path of positive length, its endpoints and
  $`u,v`$ are the four branch vertices of case 1. At least one
  edge is subdivided, since the pairs of neighbors differ.

This proves the example claimed above.

### How often the tree hypotheses hold

Here is an exploratory count for connected simple 4-regular graphs
up to isomorphism. For even orders we test the partition in Theorem
15. For odd orders we test Theorem 16, including the two exclusions.

| Order | Graphs | Passing |
| ---: | ---: | ---: |
| 6 | 1 | 1 |
| 7 | 2 | 2 |
| 8 | 6 | 6 |
| 9 | 16 | 16 |
| 10 | 59 | 58 |
| 11 | 265 | 264 |
| 12 | 1,544 | 1,525 |
| 13 | 10,778 | 10,768 |
| 14 | 88,168 | 87,774 |

To repeat the count, enumerate with [`geng -qcd4D4 n`][nauty].
Try sets $`S`$ of size $`\lfloor n/2\rfloor-1`$ inducing trees
with connected complement $`H`$. For even orders look for a
degree-three vertex of $`H`$ whose removal leaves a tree. Moving
it to $`S`$ gives the desired partition. For odd orders prune
$`H`$ to get $`K`$. Try removing each degree-two vertex of $`K`$,
requiring connectivity and a theta after pruning again. To recognize
a theta in a connected graph of minimum degree two and cycle rank
two, look for a degree-three vertex whose removal leaves a tree.
Exclude the case of two degree-four vertices of $`K`$. In a graph
of cycle rank three containing a theta these can only occur for
the four parallel paths. The six cases above show that the test
finds all shapes covered by Theorem 16.

The first miss at even order consists of two copies of $`K_5`$
minus an edge, with the two missing pairs joined by a matching
across the copies. Each part of a partition into induced trees
must meet each copy. Within a copy one tree has at least three
vertices, hence must contain both ends of the missing edge to
avoid a triangle. The other tree cannot reach the other copy.

## Maximum degree four

**Theorem 17.** For every graph of maximum degree at most four,
$`P_G`$ has a nonzero squarefree coefficient. In particular the List
1-2 Conjecture holds for all these graphs, with arbitrary real lists.

We strengthen the statement on a bridgeless graph by allowing one
marked vertex of degree at most three. We want to handle one extra
factor at that vertex. This lets us put the pieces back together
at bridges.

The main point of the proof is a cut inequality for the intermediate
problems. Deleting vertices can leave a neighbor with no vertex
variable at all. The inequality keeps track of these losses. A tight
cut lets us split the problem. Without one, either a single vertex
can be deleted, a small calculation modulo three applies, or we are
still looking at the original graph. We start that graph by deleting
a set built from a shortest even cycle.

### A rule for splitting the graph

Write $`D_H=\prod_{ij\in E(H)}(z_i-z_j)`$ with signs chosen
arbitrarily. On an induced subgraph $`H`$ allow two vectors of
nonnegative integers, shifts $`b`$ and bounds $`\eta`$. A
certificate is a product $`Q`$ from a sublist of

```math
X(H,\eta)=(z_i\text{ with multiplicity }\eta_i:i\in V(H))
       \ \cup\ (z_i+z_j:ij\in E(H))
```

with $`\langle z^b D_H,Q\rangle\ne0`$, using the
[inner product of Theorem 6][cuts]. For zero shifts and bounds one
this is exactly the desired squarefree coefficient.

Here is a version of the deletion rule [8, Theorem 1]. Partition
$`V(H)`$ into $`U,R`$, and call each crossing edge a raise or a
decrease at its end in $`R`$. Require that the number of decreases
there be at most the current bound, **before** any raises. Adjust
the bounds on $`R`$ by these changes, leaving its shifts alone.

At $`i\in U`$ let $`c_i`$ be its number of crossing edges and $`a_i`$
the number marked as decreases. On $`U`$ take

```math
b'_i=b_i+c_i,\qquad \eta'_i=\eta_i+a_i. \tag{9}
```

Certificates on both induced subgraphs with these parameters give
one on $`H`$.

Indeed, for each decrease on $`ij`$, $`i\in U`$, realize the extra
copy of $`z_i`$ by $`(z_i+z_j)-z_j`$. This reserves the crossing edge
and one original vertex slot at $`j`$. For each raise realize the
extra $`z_j`$ on $`R`$ by $`z_i+z_j`$. The expansions use distinct
slots. The part of highest total degree in the $`U`$ variables in
$`z^b D_H`$ is, up to sign,

```math
\left(D_{H[U]}\prod_{i\in U}z_i^{b'_i}\right)
\left(D_{H[R]}\prod_{j\in R}z_j^{b_j}\right).
```

The first factor already has the degree of the certificate on
$`U`$. So only the $`z_j`$ part of each used raise can contribute.
The pairing factors up to sign, proving the rule by linearity.

For a single vertex $`i`$ of current degree $`d_i`$, the requirement
on $`U=\{i\}`$ is just $`b_i+d_i\le\eta_i+a_i`$.

### The cut inequality

Fix a connected bridgeless graph $`G`$ of maximum degree at most
four. We may mark one vertex of degree at most three. Initially take
bounds one and shifts $`b^0`$ equal to one at the mark, if present,
and zero elsewhere. Write $`D_i=\deg_G(i)+b^0_i\le4`$.

We prove a stronger claim on all induced subgraphs $`H`$ with
current degrees $`d_i`$. Require $`b_i\ge b^0_i`$ and

```math
d_i+b_i+p_i+q_i=D_i,\qquad
\eta_i=1+p_i-q_i\ge0 \tag{10}
```

for some nonnegative integers $`p_i,q_i`$. These count earlier
raises and decreases. An edge already counted in a shift counts
in neither. In particular $`d_i+b_i+\eta_i\le5`$.

Put $`h_i=\eta_i-b_i`$. Let $`\delta_H(S)`$ be the set of edges of
$`H`$ with exactly one end in $`S`$. Our other requirement is

```math
K_H(S)=|\delta_H(S)|+\sum_{i\in S}(h_i-1)\ge-1
\qquad(S\subseteq V(H)). \tag{11}
```

**Claim.** Every such problem has a certificate. This includes
the initial problem on $`G`$.

Take a counterexample with the fewest vertices, necessarily
connected. If a nonempty proper set $`S`$ has $`K_H(S)\le0`$, take
$`R=S`$ in the splitting rule and make every crossing edge a raise.
Both new problems satisfy (10). On subsets of $`S`$, the new cut
function agrees with the old one, since lost cut edges become
raises. On $`T\subseteq U`$ it equals

```math
K_H(T\cup S)-K_H(S)\ge-1.
```

Here edges to $`S`$ now count in the shifts on $`U`$. Both problems
are smaller, a contradiction. Thus every nonempty proper set has
$`K_H(S)\ge1`$.

We can delete a single vertex with all raises whenever
$`h_i\ge d_i`$. This includes the one-vertex case by (11). We are
left with

```math
h_i\le d_i-1,\qquad d_i+h_i\ge2,
```

the latter by the singleton cut. In particular $`d_i\ge2`$. Also
$`h_i\ge0`$, since otherwise we need $`d_i\ge3`$ and $`b_i\ge1`$,
forcing $`d_i+b_i=4`$ and $`\eta_i=1`$ by (10).

If $`h_i=d_i-1`$, all its neighbors must have bound zero. Otherwise
delete it with just one decrease, at a neighbor of positive bound.
On the remainder (10) still holds and each cut value drops by at
most two from a value at least one, so (11) holds too.

### When all neighbors have bound zero

The only way $`h_i`$ can exceed one is $`d_i=3`$, $`b_i=0`$,
$`\eta_i=2`$, by the inequalities above and $`d_i+b_i+\eta_i\le5`$.
Let $`B`$ consist of these vertices and $`Z`$ of all vertices with
$`h_i=0`$. By (11) on the whole graph,

```math
|Z|\le |B|+1.
```

Suppose $`B`$ is nonempty. All three neighbors of each of its
vertices have bound zero, hence shift zero, and belong to $`Z`$.
Vertices in $`Z`$ have degree at most three by (10). Counting the
$`3|B|`$ edges gives

```math
\sum_{j\in Z}(3-|N_H(j)\cap B|)\le3.
```

At most one member of $`Z`$ has fewer than two neighbors in $`B`$.
Let $`Y`$ be the others. Take $`U=B\cup Y`$ with all crossing edges
marked as raises. On $`R`$ conditions (10) and (11) persist. In
$`H[U]`$ every vertex has at least two neighbors across $`B,Y`$.
All shifts before the split were zero on $`U`$, all bounds on $`B`$
are two and all on $`Y`$ are zero.

We check (9) modulo three. Each component of $`H[U]`$ contains an
even cycle, since the bipartite edges alone have minimum degree
two. No component is $`K_4`$, since $`B`$ is independent and each
vertex has at least two neighbors on the opposite side. As in the
[cubic proof][core], take lowest powers off a shortest even cycle
in decreasing order of distance to it, then use the cycle with
at most one chord. The resulting term of $`z^c D_{H[U]}`$ has
exponents at most two, counting even the $`c_i`$ edges to $`R`$,
since the degrees in $`H`$ are at most three. Its coefficient is a
product of numbers $`\pm1,\pm2`$.

The substitution into label variables is injective modulo cubes on the source
and squares on the target, as in [Theorem
3](three-core.md#a-density-bound-for-list-1-2). To see that the product of the
squares survives, use both vertex slots at each member of $`B`$ and any two
edges to $`B`$ at each member of $`Y`$. Every choice is forced, giving a power
of two. This proves the required certificate on $`U`$, a contradiction.

### Recognizing the original graph

Thus $`B`$ is empty and $`|Z|\le1`$. No degree-two vertex can have
$`h_i=1`$, since it would need two distinct neighbors of bound zero.
For every vertex with $`h_i=1`$ we now have $`d_i\ge3`$. Hence
$`b_i=0`$ and $`\eta_i=1`$ by the bound of five. By (10) we have
$`p_i=q_i=0`$, so it has all its original neighbors.

At the possible vertex with $`h_i=0`$, we have $`d_i=2`$ or $`3`$,
and $`b_i=\eta_i`$ is zero or one. If it is zero, $`q_i=p_i+1`$.
If it is one, $`p_i=q_i`$. In either case (10) forces
$`D_i=d_i+1`$, so at most one original incident edge is missing.

Thus at most one edge of $`G`$ leaves $`V(H)`$. Connectivity and
absence of bridges imply $`H=G`$, and (10) then gives exactly the
initial shifts and bounds. Every vertex has degree at least three,
except that the mark, if present, may have degree two.

### Choosing the first set

We will find $`U`$ inducing either an even cycle with at most one
chord, or one of four small graphs, such that every vertex on
either side of the cut meets at most two crossing edges.

Start with a shortest even cycle. One exists by the longest path
argument in the [cubic case][core], using the endpoint of degree
at least three. If the cycle has length at least six,
take its vertex set as $`U`$. No outside vertex has three neighbors
on the cycle. Two would be at even distance at most half the length,
giving a shorter even cycle. The cycle has at most one chord.
As before, two disjoint chords give a shorter even cycle. For two
chords at the same vertex, the arc between their other ends avoiding
that vertex is even and misses at least four cycle edges. Adding
the chords shortens the cycle.

If the graph has a four-cycle we have the following choices.

1. If there is a $`K_4`$, take it. A vertex outside seeing three
   of its vertices gives a $`K_5`$ minus one edge, which we take
   instead. If it sees all four, the graph is $`K_5`$, handled by
   [Theorem 6][cuts].
2. Otherwise if there is a diamond, a four-cycle with one chord,
   take it. An outside vertex seeing three or more of its vertices
   must see both degree-two vertices and one end of the chord,
   since there is no $`K_4`$. Include it. The result is a four-cycle
   with a universal hub, a wheel. Only the rim vertices can still
   have outside neighbors. If an outside vertex sees three of the
   four rim vertices, include it as well. If it sees all four we
   have the whole octahedral graph, a clique minus a matching,
   again covered by [Theorem 6][cuts].
3. In the absence of both, take any four-cycle. An outside vertex
   seeing three of its vertices would give a diamond on that vertex
   and three consecutive cycle vertices.

Each enlargement ends either with the required cut property or
with at most two crossing edges in total. In the two cases giving
a whole 4-regular graph there can be no mark.

### Assigning raises and decreases

For $`i\in U`$ write $`t_i=b^0_i+c_i`$ for the new shift in (9).
At a vertex of internal degree two, $`t_i`$ is one or two. We
want exactly $`t_i-1`$ decreases among its crossing edges. At
internal degree three, $`t_i`$ is zero or one. Let $`T`$ be the set
of vertices of internal degree three with $`t_i=1`$. We want one
decrease at each of $`\lfloor |T|/2\rfloor`$ members of $`T`$, with
the others giving none. At internal degree four we have $`t_i=0`$
and there are no crossing edges.

These requirements can be met while preserving (10) and (11)
**on each component** of $`G[R]`$ separately. Here is the pairing
argument.

- At each vertex of internal degree two, pair its two crossing
  edges if it has two. If it has one, give a raise, except that a
  mark there with $`t_i=2`$ requires a decrease.
- Pair the crossing edges at members of $`T`$ arbitrarily, leaving
  one over if their number is odd. In that case give the leftover
  edge a raise unless the mark belongs to $`T`$, in which case
  give it a decrease. Indeed, only a mark in $`T`$ lacks its
  crossing edge.

Each pair is to receive opposite signs, with $`+`$ for a raise and
$`-`$ for a decrease. Ignore the fixed raises. There is at most
one fixed decrease, possible only when the mark lies in $`U`$.
Call the paired edges and that possible fixed decrease the
remaining edges.

On the $`R`$ side, pair the remaining edges at each vertex if
there are two. In each component of $`G[R]`$ pair the single ends
by edge-disjoint paths, leaving at most one single end over.
This can be done on a spanning tree by working up from the leaves.
Require opposite signs also in these pairs.

The two systems of pairs form alternating paths and even cycles
on the remaining edges. Thus the signs exist, even with the one
fixed decrease. If the mark lies in $`R`$, specify instead a raise
at the unpaired end in its component if there is one. At most
one decrease occurs at each vertex of $`R`$, as required.

Condition (10) is automatic. To see (11), each path pairing a
decrease in a set $`S`$ to a raise outside it can be charged to a
distinct cut edge. Pairs at the same vertex cancel. There is at
most one further unit of loss per component, either the mark or
an unpaired decrease. This proves (11) within each component.
Minimality gives certificates on all of them and hence on $`R`$.

### The cycle calculation

Suppose $`G[U]`$ is the even cycle with at most one chord. Let
$`D,L`$ be the products of differences and sums on the cycle
alone. Take the differences consistently around it. Without a
chord use $`g=t`$. With a chord $`uv`$ put $`g=t+\mathbf e_u`$,
naming the ends as follows.

- If both endpoint shifts are one, take $`u`$ to be the endpoint
  giving a decrease.
- Otherwise take $`u`$ of shift zero.

Thus $`g_i\le1+a_i`$ everywhere, and $`Q=z^gL`$ is available.
We must check its pairing with $`z^gD`$ without a chord, or with

```math
(z^g-z^{g-\mathbf e_u+\mathbf e_v})D
```

with a chord. We divide throughout by $`\prod_i(g_i+1)!`$.

First pair $`z^gD`$ with $`z^gL`$. Write $`s_i=g_i+1`$. The result
after division is

```math
2+\mathrm{tr}\,\prod_i M_{s_i},\qquad
M_s=\begin{pmatrix}1&-1/s\\ {}s+1&-1\end{pmatrix}. \tag{12}
```

Indeed match each orientation with itself. At a vertex, the row and
column record the preceding and following edges, each having two
states, choosing the earlier or later end in cyclic order. The later
choice on the following edge contributes a minus sign. The entry
includes the factorial of $`g_i`$ plus the number of times the vertex
is chosen, divided by $`s_i!`$. These matches give the trace. The
two directed cycles can also match each other, giving the extra
two. There are no other matches since the edges on which two
orientations disagree must be balanced at each vertex.

In the chord case let $`x=t_u+2`$, $`y=t_v+2`$. Both arcs from
$`u`$ to $`v`$ have even length. Write $`P,Q'`$ for the two matrix
products on their internal vertices, in order from $`u`$ to $`v`$.
The second pairing to subtract from (12), after division, is

```math
(1,-1/x)(P+Q')\binom{1}{y}. \tag{13}
```

Indeed the orientation from $`D`$ needs one more arrival at $`u`$
and one fewer at $`v`$ than the orientation from $`L`$. They differ
on just one arc, directed toward $`u`$ in the first orientation.
That arc contributes positive sign and its internal factorials
cancel. On the other arc they agree. Its first vertex has shift
$`g_u`$ after the arrival just counted and its last has shift
$`g_v+1`$. Thus the first edge gives the row $`(1,-1/x)`$ and
the last the column $`(1,y)^{\mathsf T}`$. Traversing this arc
backwards if necessary preserves the sign by even length.

Here is a short finite check valid for arcs of any length. Every
odd product in $`M_2,M_3`$ agrees with its reversal and belongs
to the convex hull of twelve matrices. Indeed $`M_j^2=-I/j`$, so
remove equal consecutive letters until an odd alternating word
remains. It is a palindrome. The removed scalar lies in
$`[-1/2,1]`$. For $`j=2,3`$ put

```math
W_k=(M_jM_{5-j})^k M_j .
```

The matrix in parentheses has trace $`-1`$ and determinant $`1/6`$,
so $`W_{k+3}=(5W_{k+1}+W_k)/6`$. Thus it suffices to take
$`W_0,W_1,W_2`$ for each $`j`$, and their multiples by $`-1/2`$.

Without a chord all $`s_i`$ are two or three. The minimum of
$`\mathrm{tr}(M_j P)`$ over the twelve choices of $`P`$ is
$`-1`$ for either $`j=2,3`$. With a chord, the expression to check is

```math
2+\mathrm{tr}(M_x P M_{y-1}Q')
 -(1,-1/x)(P+Q')\binom{1}{y}.
```

Reversal of $`Q'`$ was harmless by the preceding observation.
The expression is affine separately in each odd product, so the
following minima over the twelve choices for each give lower bounds.

| $`(x,y)`$ | Minimum | Words attaining it |
| :--- | ---: | :--- |
| $`(2,2)`$ | $`11/18`$ | 3 and 323 |
| $`(2,3)`$ | $`3/2`$ | 232 and 323 |
| $`(3,3)`$ | $`14/9`$ | 232 and 323 |

Here 323 means $`M_3M_2M_3`$, for example. This proves positivity
in every cycle case.

### The four small configurations

It remains to check $`K_4`$, $`K_5`$ minus one edge, the wheel
and the wheel with a sixth vertex. Now $`t=\mathbf1_T`$. Let
$`A\subseteq T`$ be the vertices giving decreases. In each row
we pair $`z^t D_{G[U]}`$ with

```math
Q=z^{\mathbf1+\mathbf1_A}\prod_{ij\in J}(z_i+z_j).
```

Number from zero. In the wheel $`W`$ the rim is $`01230`$ and
the hub is $`4`$. Write $`W'`$ for the wheel with vertex $`5`$
joined to $`1,2,3`$. In $`W'`$ we may interchange $`0,5`$ by
also interchanging $`2,4`$.

| Graph | $`T`$ | $`A`$ | Edges $`J`$ | Absolute pairing |
| :--- | :--- | :--- | :--- | ---: |
| $`K_4`$ | 0123 | 01 | 01 02 13 23 | 576 |
| $`K_4`$ | 012 | 0 | 01 02 03 13 | 48 |
| $`K_4`$ | 0 | – | 01 02 13 | 12 |
| $`K_5-01`$ | 01 | 0 | 02 03 12 13 24 | 384 |
| $`K_5-01`$ | 0 | – | 02 03 12 13 24 | 144 |
| $`W`$ | 0123 | 01 | 01 03 04 14 34 | 144 |
| $`W`$ | 0123 | 02 | 01 03 04 14 34 | 240 |
| $`W`$ | 012 | 0 | 01 03 04 14 34 | 24 |
| $`W`$ | 013 | 0 | 01 03 04 14 34 | 120 |
| $`W`$ | 0 | – | 01 03 04 14 | 20 |
| $`W'`$ | 05 | 0 | 01 03 04 12 14 23 | 96 |
| $`W'`$ | 0 | – | 01 03 04 12 14 23 | 144 |

These rows suffice up to symmetry. Indeed if $`|T|`$ is even
and some internal degree-three vertex is outside $`T`$, we may
add it to $`T`$ with no change to $`A`$. A certificate for this
larger shift implies one before increasing the shift. Move the
extra factor $`z_i`$ across the pairing as $`\partial_i`$. A
derivative of a sublist product is a sum of sublist products.

For a direct check, start two coefficient tables at $`t`$ and at
$`\mathbf1+\mathbf1_A`$, each with value one at its starting vector.
On the first table process every edge $`ij`$ of the indicated graph
with $`i<j`$. Replace each entry by two, increasing coordinate $`i`$
with the same sign or $`j`$ with opposite sign, adding at equal
vectors. On the second table process only $`J`$, keeping both signs
positive. Multiply corresponding entries and weight each product
at $`d`$ by $`d!`$ before summing. This gives the displayed values
up to sign.

This proves the certificate on the first set in every case.
It contradicts minimality and proves the claim for bridgeless
graphs.

### Putting back the bridges

It remains to prove the unmarked result for connected graphs with
bridges. Remove all bridges and contract the remaining components
to obtain a tree. At a leaf component take its vertex set as $`U`$
and give a raise on the unique crossing edge. Its endpoint in $`U`$
has degree at most three there and becomes the mark by (9). This
bridgeless problem has just been solved, including the possibility
of a single vertex. On the remainder ignore the extra bound and
induct on the number of bridges. The splitting rule now proves
Theorem 17. $`\square`$

[core]: three-core.md#reducing-to-the-3-core
[cuts]: cut-criterion.md#a-cut-criterion-for-arbitrary-lists
[shift]: coefficient-tests.md#multiplying-before-taking-coefficients
[trees4]: #induced-trees-in-4-regular-graphs
[four]: #maximum-degree-four
[nauty]: https://pallini.di.uniroma1.it/
