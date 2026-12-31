# Rooted forest certificates

- [Overview](#overview)
- [Extending a rooted forest certificate](#extending-a-rooted-forest-certificate)
- [Adding four or five neighbors](#adding-four-or-five-neighbors)
- [Two unmatched vertex labels](#two-unmatched-vertex-labels)
- [Four arbitrary neighbors](#four-arbitrary-neighbors)
- [Five neighbors on a subdivided star](#five-neighbors-on-a-subdivided-star)
- [Adding two adjacent vertices](#adding-two-adjacent-vertices)
- [Eleven vertices](#eleven-vertices)
- [Low-degree functions on orientations](#low-degree-functions-on-orientations)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation.

With a [rooted forest certificate][extend-forest] we can add a vertex with
**[any four neighbors][four-any]**. For five neighbors in one tree it suffices
to have one odd path between neighbors in the tree. The [subdivided-star
case][five-arms] also permits five neighbors in the same color class. These
results improve the [first test][four-five] by orienting paths and using
translation invariance.

If the forest is a matching, we can add a vertex with **any** neighborhood and
still have a rooted forest certificate. For a squarefree coefficient we can
even leave [two vertex labels unmatched][unmatched]. This uses translation
invariance to restrict the directions in the span lemma. With a matching we
can also [add two adjacent vertices][adjacent] under conditions on their
common neighbors and the matching size.

Together these tests give a finite verification for **[all graphs on at most
eleven vertices][eleven]**, and for graphs whose 3-core has components of
order at most ten. We can characterize failure of all the rooted forest
certificates using [functions on orientations][orientation-functions].

**Builds on** the [span lemma](cut-criterion.md#a-span-of-products), the
[pairing](cut-criterion.md#pairing-a-polynomial-with-itself) and the
[sufficient conditions](three-core.md#two-sufficient-conditions) of Theorem 4.

## Extending a rooted forest certificate

For a graph $`H`$ write $`L_{ij}=z_i+z_j`$. A *rooted forest
certificate* consists of a spanning forest $`F`$ in $`H`$ and a set
$`R`$ containing one root of each tree, including each isolated
vertex, such that

```math
Q=\prod_{i\notin R}z_i\prod_{ij\in E(H)\setminus F} L_{ij},
\qquad \langle D_H,Q\rangle\ne0.
```

This is condition 2 of [Theorem 4][core]. A matching is allowed
as the edge set of $`F`$.

**Theorem 30.** Suppose $`H`$ has such a certificate. Add a vertex
$`v`$ with neighborhood $`N`$ to obtain $`G`$.

1. If $`N`$ meets each tree of $`F`$ at most once in each of its
   two color classes, then $`G`$ has a rooted forest certificate.
2. We may allow one exceptional tree meeting $`N`$ in at most
   three vertices, in any positions. Then $`P_G`$ has a nonzero
   squarefree coefficient.

In particular, part 1 allows arbitrary $`N`$ when $`F`$ is a
matching. For instance we can start with a disjoint union of
cliques, by the [clique calculation](three-core.md#cliques), and then join a
new vertex to any subsets of those cliques. By Theorem 4 we may
follow this by arbitrary additions with at most two earlier
neighbors. Part 2 always allows $`|N|\le3`$. These conclusions
hold for arbitrary real lists.

### Prescribing heads on edges

For any graph $`G`$ let $`\mathcal B_G`$ be the real span of the
test products $`Q`$ for all rooted forests, before testing the
pairings. We claim that this space contains

```math
\prod_{ij\in K}z_{h(ij)}
\prod_{ij\in E(G)\setminus K} L_{ij}
```

whenever $`K`$ contains no even cycle and $`h`$ prescribes one
endpoint of each of its edges. The same head may occur many times.

Indeed fix signs on the differences $`M_{ij}=z_i-z_j`$. For a set
$`S`$ of edges put

```math
W_S=\prod_{ij\in S}M_{ij}\prod_{ij\notin S}L_{ij}.
```

First, $`\mathcal B_G`$ is exactly the span of the $`W_S`$ for
forests $`S`$. To see one inclusion, direct a rooted forest away
from its roots. Its product prescribes the heads on those edges.
Expand each prescribed head as $`(L_{ij}\pm M_{ij})/2`$. Conversely
this expansion has a nonzero coefficient on $`W_S`$ for the whole
forest, with all other terms from proper subsets. Induct on size.

Now on an odd cycle orient the differences cyclically. We have

```math
\prod_{\rm cycle}(L_{ij}+M_{ij})
=\prod_{\rm cycle}(L_{ij}-M_{ij}),
```

since each side is a power of two times the product of the vertex
variables of the cycle. Subtract and divide by two. The term with
all differences is present since the cycle is odd. Thus in $`W_S`$
we can replace an odd cycle of differences by terms using fewer
differences. This proves $`W_S\in\mathcal B_G`$ whenever $`S`$ has
no even cycle. Expanding the prescribed heads proves the claim.

More generally, add any ordered set of vertices to $`H`$. Let $`B`$
be all added edges, each having at least one new endpoint. If
$`F\cup B`$ has no even cycle, the enlarged graph has a rooted
forest certificate. Prescribe the old heads on $`F`$ and prescribe
the later endpoint on each new edge, counting $`H`$ first. The
product in the claim is $`Q`$ times the leading powers at the new
vertices, taken in reverse order of addition. Its pairing is the
old nonzero pairing times the factorials of those powers, up to
sign. For part 1 any cycle in $`F\cup B`$ uses $`v`$ and an odd
path between its neighbors in a tree. This proves part 1.

### One exceptional tree

Write $`d=|N|`$. It suffices to realize $`z_v^d Q`$, up to terms
divisible by $`z_v^{d+1}`$, as a linear combination of products
from $`X_G`$ without replacement. The extra terms pair to zero
with $`D_G`$, and the leading power at $`v`$ gives
$`\pm d!\langle D_H,Q\rangle`$.

Keep all old edge forms outside $`F`$. On each ordinary tree $`T`$
with root $`r`$ and $`k`$ neighbors of $`v`$ realize

```math
z_v^k\prod_{i\in T\setminus\{r\}}z_i
```

using the vertex forms of $`T`$, the edge forms of $`T`$ and the
$`k`$ new edge forms there. In particular we have saved the vertex
form at $`v`$.

To verify this by the [span lemma][cuts], take any direction $`a`$.
The vertex forms pay for all powers except that at $`v`$. If
$`a_v\ne0`$, each new edge pays for one unit of that power unless
$`a_i=-a_v`$ at its old end. To pay for the exceptions, count the
root if $`a_r\ne0`$ and the tree edges with $`a_i+a_j\ne0`$. If
there is an exception, that count is at least one by following
the path to the root. If there are two, their connecting path is
odd, so at least one edge on it is counted. If just one edge
in all of $`T`$ is counted, the entries alternate on each side of
it, with a nonzero entry on each side. Thus the root counts too.
This proves the required directional bounds.

On the exceptional tree the only cases left are two or three
neighbors. For two, use $`z_v`$ and $`L_{va}-z_a`$ with one
neighbor $`a`$. If $`a`$ is not the root, replace the old copy of
$`z_a`$ in $`Q`$ along the path to the root by the alternating
sum of the edge forms and the root variable, as in Theorem 4.

For three neighbors, pair them and the root by two edge-disjoint
paths, counting repeated vertices twice and allowing paths of
length zero. Such a pairing is obtained by passing at most one
unpaired end up each edge, pairing the others at each vertex.
Call the pairs $`a,r`$ and $`b,c`$, where $`r`$ is the root. If
the root is a neighbor, pair its two occurrences first. Use

```math
z_v(L_{va}-z_a)(L_{vb}-z_b).
```

Replace the old copy of $`z_a`$, if present, along its path to
$`r`$. Replace the old copy of $`z_b`$ along its path to $`c`$.
The latter replacement needs an extra copy of $`z_c`$. Use
$`L_{vc}`$ for that copy. The error has a factor $`z_v`$ on top
of the three powers just obtained. All slots used are distinct in
each expanded product. This proves part 2. $`\square`$

Part 2 leaves a question for induction. Can we always recover a
**rooted forest** certificate after adding a vertex with three
neighbors? An affirmative answer, including the cases of fewer
neighbors, would suffice for all 3-degenerate graphs.

## Adding four or five neighbors

Return to $`G=H+v`$ with $`N=N_G(v)`$ and $`d=|N|`$. Use an
inclusion-minimal forest $`F`$ giving a rooted forest certificate
on $`H`$, so no proper subforest works with any choice of roots.
Call a tree of $`F`$ ordinary if it meets $`N`$ at most once in
each color class, as in Theorem 30.

**Theorem 46.** Each of the following suffices for a nonzero
squarefree coefficient of $`P_G`$.

1. All trees are ordinary except one meeting $`N`$ in four
   vertices, two of them at odd distance in the tree.
2. All trees are ordinary except one meeting $`N`$ in five
   vertices. Four of them can be paired by two edge-disjoint
   odd paths in the tree.
3. There are two exceptional trees, each meeting $`N`$ in two
   vertices of the same color. Some edge of $`H`$ joins a
   neighbor of $`v`$ in one to a neighbor of $`v`$ in the other.

The cases with one exceptional tree go as far as possible for
the particular form of the test polynomial below. [Theorem 51][four-any]
uses a different polynomial on a hyperplane.

### Keeping the leading power

We may put the root of each tree wherever we like. Moving the
root across an edge gives two products whose **sum** is the
product for the forest with that edge deleted and both ends made
roots. By minimality its pairing is zero. Thus every such move
only changes the sign of the nonzero pairing.

Write $`Q`$ for the rooted product and $`t=z_v`$. As in Theorem 30
look for a polynomial in $`\mathcal P(X_G)`$ of the form

```math
t^d(Q+tR)
```

with $`R`$ independent of $`t`$. Only $`t^dQ`$ contributes to the
pairing with $`D_G`$, so this suffices. We will replace just one
factor $`\ell`$ of $`Q`$ by $`\ell+c t`$ before multiplying by
$`t^d`$.

Apply the [directional degree test][orientation-functions] with
$`b=0`$. Directions zero at $`v`$ work automatically. For the
others normalize to $`a_v=1`$. On each tree $`T`$ with root $`r`$
write

```math
B_T=\#\{ij\in T:a_i+a_j\ne0\},\qquad
D_T=\#\{i\in N\cap T:a_i=-1\}-B_T-\mathbf1_{a_r\ne0}.
```

The degree of $`t^dQ`$ in direction $`a`$ minus the allowed
degree is $`\sum_T D_T-1`$. Indeed the unused old slots are the
tree edges and roots, and a new edge pays for a power of $`t`$
unless its other end has value $`-1`$.

### Three possible values

Put $`p_i=\sigma_i a_i`$ with signs alternating on each tree.
Then $`B_T`$ counts edges with different $`p`$ values. Place a
request for $`p_i=-\sigma_i`$ at each neighbor in the tree, and
one for $`p_r=0`$ at the root. Thus $`D_T`$ is the number of
requests met minus $`B_T+1`$.

In any connected subtree, a group of requests for distinct
values has at most one success plus the number of changes of
$`p`$ in the subtree. Delete the edges with changes to see this.
Groups can use overlapping vertices, provided they use disjoint
edges. In particular $`D_T\le0`$ on ordinary trees since all their
requests are for distinct values.

In cases 1 and 2 choose a nonroot neighbor $`j`$ of the exceptional
tree and replace $`z_j`$ by $`z_j+t`$. The change in degree is
$`\mathbf1_{a_j=0}-\mathbf1_{a_j=-1}`$. So we simply change
the request at $`j`$ to zero. It now suffices to cover the
requests by two groups as above.

- For four neighbors, reserve an odd path between two of them.
  Of the other two take one as root and the other as $`j`$.
  Group the two requests at the root together. The other three
  request three different values.
- For five neighbors, let $`j`$ be the unpaired neighbor. Join
  $`j`$ to the nearer of the two given paths by a shortest route,
  meeting neither path before its end. Group these three requests
  together. Take an endpoint of the other path as root, so its
  extra request completes the other group.

For case 3 let $`ab`$ be the joining edge. Root the trees at
$`a,b`$ and replace $`z_a+z_b`$ by $`z_a+z_b+2t`$. Each of
the two terms $`D_T`$ is at most one. In fact it is at most
$`-a_r`$. If the second neighbor meets its request while the
root misses its nonzero request, the path between them costs
at least one change. This proves the bound for all three root
values. A degree increase is possible only if $`a_a+a_b=0`$,
when the two terms sum to at most zero. If they sum to two,
both root values are $`-1`$ and the replacement saves one degree.
This finishes all cases. $`\square`$

### Limits of the leading power test

Suppose $`t^d(Q+tR)`$ works, now with arbitrary $`R`$. In every
direction with $`a_v=1`$ we must have

```math
\sum_T D_T\le2.
```

Indeed $`Q=(1-t\partial_t)(Q+tR)`$, and this operator raises
directional degree by at most one. Also, for any fixed old
direction, at least one of its two extensions by $`a_v=\pm1`$
must allow the full degree of $`t^dQ`$. Otherwise write
$`z\mapsto z+s a`$ in the old variables. Setting $`t=\pm s`$,
both $`Q(z+s a)\pm sR(z+s a)`$ would have smaller degree in
$`s`$ than $`Q(z+s a)`$, contradicting their sum.

Take $`a`$ zero off a single tree, using alternating signs
throughout the tree. Four neighbors in one color class give
$`D_T\ge3`$ for one choice of signs. Three in each class give
$`D_T\ge2`$ for **both** choices. This rules out six or more
neighbors, and four in just one color class.

For five neighbors we are left with a split of three and two.
Join a source to the three vertices and join the other two to
a sink. Give all edges unit capacity, including the tree edges.
If there are no two edge-disjoint odd paths pairing four of
the neighbors, the maximum flow is at most one. A minimum cut
then gives a choice of $`p_i=\pm1`$ on the tree with at most
one missed neighbor request or change in total. Use the requested
sign of the three vertices on the source side and its opposite
on the sink side. Hence $`D_T\ge5-1-1=3`$, again impossible.

These obstructions apply to this form of lift. They leave open
the use of lower powers of $`t`$ and combinations of old products.

## Two unmatched vertex labels

**Theorem 50.** Suppose $`P_H`$ has a nonzero squarefree coefficient.
Write $`Y`$ for the vertices whose labels occur in that monomial and
$`F`$ for the edges whose labels do **not** occur. Thus
$`|Y|=|F|`$. Suppose the edges of $`F`$ joining $`Y`$ to its complement
contain a matching covering all but at most two vertices of $`Y`$.
Then adding a vertex with **any** neighborhood gives a graph with a
nonzero squarefree coefficient.

In particular the old monomial can use any two vertex labels, with
no restriction on the omitted edges. With three vertex labels it
suffices for one omitted edge to leave $`Y`$. There is no requirement
that $`F`$ be a forest.

### Restricting the directions

Write $`G=H+v`$, $`N=N_G(v)`$, $`d=|N|`$ and $`t=z_v`$. Consider

```math
Q=t^d \prod_{i\in Y}z_i
         \prod_{ij\in E(H)\setminus F}(z_i+z_j).
```

The leading power of $`t`$ in $`D_G`$ shows that
$`\langle D_G,Q\rangle`$ is the old coefficient times $`\pm d!`$.
We only need the restriction of $`Q`$ to

```math
t+\sum_{i\in V(H)}z_i=0
```

to be in the span of the corresponding restrictions of products of
distinct slots. Indeed, the difference then has the left hand side
as a factor. Its pairing with $`D_G`$ is zero by
$`(\partial_t+\sum_i\partial_i)D_G=0`$, since a common translation
does not change any difference. We can keep just the homogeneous
part of degree $`|E(G)|`$ in the span.

Apply the [span lemma][cuts] on this hyperplane. The directions
with zero coordinate at $`v`$ work automatically. Normalize the
others to have coordinate one at $`v`$. Thus the old coordinates
$`a_i`$ sum to $`-1`$. Comparing the degrees of the displayed
product and all the slots gives the sufficient condition

```math
\#\{i\in N:a_i=-1\}
\le 1+\#\{i\notin Y:a_i\ne0\}
       +\#\{ij\in F:a_i+a_j\ne0\}. \tag{25}
```

In fact this is the exact test for membership of the restriction
of $`Q`$ in that span when none of its factors restricts to zero.

### Counting the unmatched vertices

To prove (25) we may enlarge $`N`$ to all old vertices and count
only the matching edges in the last term. Cancelling the entries
$`-1`$ outside $`Y`$ leaves

```math
\#\{i\in Y:a_i=-1\}
-\#\{j\notin Y:a_j\notin\{0,-1\}\}
-\#\{ij\text{ matched}:a_i+a_j\ne0\}\le1.
```

Each matched pair $`i\in Y,j\notin Y`$ contributes at most zero.
If $`a_i=-1`$, either the edge is counted or $`a_j=1`$. Moreover,
at equality the pair has sum at most zero. Indeed it either sums
to zero or has $`a_i=-1`$ and $`a_j\in\{0,-1\}`$.

Failure therefore requires two unmatched vertices of $`Y`$, both
with entry $`-1`$, equality on every matched pair, and entries
$`0,-1`$ at all remaining vertices. The sum would be at most
$`-2`$, a contradiction. $`\square`$

### A test with edge derivatives alone

For $`F\subseteq E(H)`$ form the homogeneous polynomial of degree
$`|F|`$

```math
R_F=\prod_{ij\in E(H)\setminus F}(\partial_i+\partial_j)\,D_H.
```

**Corollary.** If any $`R_F`$ with $`|F|\le2`$ is nonzero, we can
add a vertex with arbitrary neighborhood as in Theorem 50.

Indeed $`R_F`$ is still translation invariant. A nonzero constant
or linear polynomial already has a squarefree term. A quadratic
without one would have the form $`\sum_i c_i z_i^2`$, and applying
$`\sum_i\partial_i`$ would give $`2\sum_i c_i z_i=0`$. Thus a
nonzero $`R_F`$ in these degrees supplies the required assignment
of vertex slots by taking its squarefree term.

For a small check, here are the numbers of connected graphs on two
through seven vertices classified by the least such $`|F|`$. Only
$`K_6,K_7`$ fail the test in this range.

| Least size | 0 | 1 | 2 | No set of size at most two |
| --- | ---: | ---: | ---: | ---: |
| Graphs | 408 | 555 | 30 | 2 |

To reproduce the counts use `geng -qc n` for each order. Expand
$`D_H`$ over the integers. Try the empty set, single edges and
edge pairs in turn. For each edge $`ij`$ outside the trial set,
replace each term $`c z^\alpha`$ by its two derivatives at $`i,j`$,
collecting terms after each step. Stop at the first nonzero result.
Translation invariance alone does not give the next case. For
example $`(z_i-z_j)^3`$ has no squarefree term.

## Four arbitrary neighbors

**Theorem 51.** If $`H`$ has a rooted forest certificate, adding
a vertex $`v`$ with **at most four arbitrary neighbors** gives a
graph $`G`$ with a nonzero squarefree coefficient of $`P_G`$.

Here is a second sufficient condition that allows up to six
neighbors. Take a forest $`F`$ giving a certificate, minimal under
inclusion. Partition the neighbors into at most two groups.

- Each group lies in one tree of $`F`$ and has size at most three.
- A group of three contains two vertices at odd distance.
- The minimal subtrees connecting the groups are edge-disjoint.
  They may share vertices.

For example, five neighbors in one tree suffice if they meet
both color classes. Six neighbors can be handled if they form
two triples as above.

### Orienting the paths

Let $`N=N_G(v)`$, $`d=|N|`$, $`t=z_v`$. Orient the edges of
$`F`$ arbitrarily, writing $`h(e)`$ for the head of $`e`$. Then

```math
Q=\prod_{e\in F}z_{h(e)}
  \prod_{ij\in E(H)\setminus F}(z_i+z_j)
```

has nonzero pairing with $`D_H`$, even if some heads repeat.
Indeed, by [Theorem 30][extend-forest], changing one head gives
two products whose sum belongs to the span for subforests
of $`F`$ missing that edge. Thus by minimality the pairing only
changes sign. Start with the orientation from the certificate.

Suppose we have the partition. In each group of two or three
choose a target, leaving the two nontargets in a triple at
odd distance. Orient its subtree towards the target. Choose one
edge entering each target. Write $`J`$ for the set of targets.
Finish the orientation arbitrarily.

In $`Q`$ replace the head factor $`z_j`$ on the chosen edge at
each $`j\in J`$ by $`z_j+t`$. Multiply by $`t^d`$ and call the
result $`Q'`$. Only the coefficient of $`t^d`$ contributes to

```math
\langle D_G,Q'\rangle=\pm d!\langle D_H,Q\rangle\ne0.
```

With two targets the degree in $`t`$ can be $`d+2`$, one more
than the number of slots containing $`t`$. As in
[Theorem 50][unmatched] we apply the span lemma on the hyperplane
$`t+\sum_{i\in V(H)}z_i=0`$.

### Paying for two groups

Take a direction on this hyperplane with old coordinates $`a_i`$.
Let $`U=\{i:a_i\ne0\}`$. Write $`c`$ for the number of components
of $`F[U]`$, counting isolated vertices, $`o`$ for the number of
edges of $`F`$ directed from $`U`$ to its complement, and $`b`$
for the number of edges $`ij`$ of $`F[U]`$ with $`a_i+a_j\ne0`$.

The old slots have $`c+o+b`$ more nonzero evaluations than the
factors of $`Q`$. Indeed the vertex slots contribute $`|U|`$,
the internal heads contribute $`|U|-c`$, and the internal edge
slots contribute $`b`$. Each edge entering $`U`$ gives both a
head and a slot, while an edge leaving it gives just a slot.
This already proves the degree bound for directions zero at $`v`$.

Otherwise normalize the entry at $`v`$ to one. Now $`U`$ is
nonempty since $`\sum_i a_i=-1`$, so $`c\ge1`$. Make one request
per neighbor. At $`j\in J`$ request $`a_j=0`$, and at all other
neighbors request $`a_i=-1`$. If $`r`$ requests are met, the excess
of the directional degree of $`Q'`$ over the slot bound is

```math
r-1-c-o-b.
```

Indeed a new edge fails to pay for a power of $`t`$ at an entry
$`-1`$. At a target the changed head cancels this loss and costs
one instead at an entry zero. The vertex slot at $`v`$ pays one.

Choose signs $`\sigma_i`$ alternating on the forest and put
$`p_i=\sigma_i a_i`$. In one group all the requested $`p`$ values
are distinct. From each successful nontarget in a pair or triple
follow the directed path to its target. Charge the first edge
where $`p`$ changes. Since the starting value is nonzero, the edge
counts in $`o`$ or $`b`$. Paths from two successes cannot charge
the same edge since they arrive with different values. If a path
has no change it accounts for the only uncharged success in its
group, since its value reaches the target. The target itself, or
a singleton, can also give at most one uncharged success.

The two subtrees share no edges. Hence $`r\le2+o+b`$, as needed.

### Finding the groups

For four neighbors in a single tree, pair them by edge-disjoint
paths, as in Theorem 30. For two in each of two trees use those
two pairs. All other distributions of at most four neighbors have
at most one exceptional tree, containing at most three neighbors,
and Theorem 30 applies directly.

For five neighbors in a tree choose a vertex whose deletion leaves
at most two neighbors in each branch. To find it, walk into any
branch containing at least three. Such a walk never backtracks.
Pair the neighbors in every branch with two. Of the remaining
neighbors, including the chosen vertex if necessary, leave one
single and pair the others through the chosen vertex. The paths
are edge-disjoint. The singleton can join either pair without
using any edge of the other pair's path. If both colors occur,
at least one choice gives a mixed triple. $`\square`$

## Five neighbors on a subdivided star

**Proposition.** Let $`H`$ have a [rooted forest certificate][extend-forest]
whose forest $`F`$ is minimal under inclusion. Suppose a tree $`T`$
of $`F`$ is a subdivided star with center $`r`$. Add one vertex
$`v`$ with five neighbors, one on each of five different arms
of $`T`$. On at least three of these arms both the neighbor
and the tip are at odd distance from $`r`$. Then $`P_{H+v}`$
has a nonzero squarefree coefficient.

This allows the five neighbors to be in one color class of the
tree, for example if they are five tips of a star.

*Proof.* Choose the two targets so the three nontarget arms
have the required odd distances. Orient the target arms outwards
from $`r`$. On each nontarget arm orient the path from the
neighbor towards $`r`$ and its remaining tail towards the tip.
Orient the rest of $`F`$ arbitrarily. The product $`Q`$ of
head variables on $`F`$ and edge sums off $`F`$ still gives a
nonzero pairing with $`D_H`$. Indeed, reversing one head only
changes the sign of the pairing by minimality, as in
[Theorem 51][four-any].

Write $`t=z_v`$. Multiply $`Q`$ by $`t^5`$ and replace the
head factor $`z_j`$ at each target $`j`$ on the edge towards
it from $`r`$ by $`z_j+t`$. Call the result $`Q'`$. Its pairing
with $`D_{H+v}`$ is $`\pm5!\langle D_H,Q\rangle`$ by the
leading power of $`t`$. We check the [span lemma][cuts] on the
hyperplane $`t+\sum_i z_i=0`$, as in Theorem 51. The pairing
is unchanged by reducing modulo that linear form.

Directions with zero at $`v`$ satisfy the bound since the
old head factors use at most as many nonzero evaluations as
the old slots. In any other direction normalize the entry at
$`v`$ to one. For the old entries $`a_i`$, let $`U=\{i:a_i\ne0\}`$
and let $`c`$ count components of $`F[U]`$, including isolated
vertices. Let $`o`$ count forest edges directed out of $`U`$,
and $`b`$ the internal forest edges of $`U`$ with $`a_i+a_j\ne0`$.
As in Theorem 51, the old slots exceed the active factors of
$`Q`$ by $`c+o+b`$. Make a request for $`a_i=-1`$ at each
nontarget and for $`a_i=0`$ at each target. If $`s`$ requests
are met, the excess degree of $`Q'`$ is $`s-1-c-o-b`$.

Multiply the old entries on $`T`$ by alternating signs, with
sign one at $`r`$. Call the results $`p_i`$. A successful
nontarget has $`p_i=1`$. Follow its directed path towards $`r`$
and charge the first change in $`p`$, if any. This edge counts
in $`o`$ or $`b`$. If $`a_r=0`$, every successful nontarget
pays and there are at most two other successes. Since $`c\ge1`$,
the bound holds.

If $`a_r\ne0`$, each successful target pays for the first
change on the outward path from $`r`$ to its zero entry.
No two charges use the same arm. So there are at most three
unpaid successes. A positive excess degree requires $`c=1`$,
three unpaid successes and every edge counted in $`o+b`$
used by a charge. The three inward paths then alternate all
the way to their common center, where $`a_r=1`$.

The support is connected in $`F`$ and contains $`r`$. Thus
it consists of prefixes of the arms of $`T`$. Any charged
outward path ending at a successful target must leave the
support, so that exit counts in $`o`$. An internal change
before the exit would cost a second edge. Other arms have
no charged internal edge either. Therefore every prefix
alternates starting with $`-1`$ at distance one from $`r`$.
The three inward prefixes must continue to their tips. If a
prefix stopped at or beyond the nontarget but before its tip,
it would have an uncharged outward edge leaving the support.
The three tips have odd distance, so each of those prefixes
contributes $`-1`$. All other prefixes contribute at most zero.
The sum of the old entries is at most $`1-3=-2`$, contradicting
the hyperplane condition.
This proves the span bound and the proposition. $`\square`$

## Adding two adjacent vertices

**Theorem 52.** Suppose $`H`$ has a rooted forest certificate with
a matching $`M`$ of size $`k`$ as its forest. Add adjacent vertices
$`v,w`$ with nonempty old neighborhoods $`A,B`$ of sizes $`a,b`$.
Write $`c=|A\cap B|`$ and let $`r`$ count the edges of $`M`$ with
one end in $`A`$ and the other in $`B`$. We can use the upper bound

```math
r\le\min\left(k,a,b,\lfloor |A\cup B|/2\rfloor\right).
```

The new graph $`G`$ has a nonzero squarefree coefficient of $`P_G`$
if some $`p\in\{0,1,2,3\}`$ satisfies

```math
(p\text{ odd or }a\ne b),\qquad
c-\mathbf1_{c>k+2}\le 2+p,\qquad r\le4-p.
```

For example, three common neighbors and three matching edges are
allowed with $`p=1`$. With at most one matching edge we can allow
six common neighbors by using $`p=3`$.

### Separating equal and opposite entries

Write $`t=z_v`$, $`u=z_w`$ and let $`Q`$ be the old test product.
Use

```math
Q'=t^{a-1}u^{b-1}(t-u)^p(t+u)^{3-p}Q.
```

Only the terms of highest total degree in $`t,u`$ in $`D_G`$
contribute to the pairing. They give $`\pm t^a u^b(t-u)D_H`$,
so $`\langle D_G,Q'\rangle`$ is the old pairing times

```math
\pm(3-2p)a!b!\big[(a+1)-(-1)^p(b+1)\big]\ne0.
```

Apply the [span lemma][cuts] on the hyperplane of coordinate
sum zero as in [Theorem 50][unmatched]. In a direction with
entries $`x,y`$ on $`v,w`$ and $`\alpha_i`$ on the old vertices,
the excess of active old slots over the degree of $`Q`$ is

```math
R=\#\{i\notin Y:\alpha_i\ne0\}
  +\#\{ij\in M:\alpha_i+\alpha_j\ne0\},
```

where $`Y`$ contains the chosen endpoint on each matching edge.
This pays for each nonzero entry, except that two nonzero opposite
entries on a matched pair get just one unit between them.

When $`x=y=0`$ there is nothing more to pay. When just $`x`$ is
nonzero the new degree is $`a+2`$. The vertex $`v`$, edge $`vw`$
and edges to $`A`$ pay for this, using $`R`$ for each entry $`-x`$
in $`A`$. The case with just $`y`$ nonzero is symmetric.

Suppose now that both are nonzero. Count a hit for each entry
$`-x`$ in $`A`$ and each entry $`-y`$ in $`B`$. Write $`h`$ for the
total, counting repetitions. The new slots contribute
$`a+b+2-h+\mathbf1_{x+y\ne0}`$. The new degree is $`a+b+1`$,
less $`p`$ if $`x=y`$ or $`3-p`$ if $`x=-y`$. Thus we need

```math
h-R\le 2+p\mathbf1_{x=y}+(2-p)\mathbf1_{x=-y}.
```

For $`x\ne\pm y`$ the hits are distinct and never opposite,
so $`h\le R`$. For $`x=-y`$ the only possible loss is one per
matched pair counted by $`r`$.

For $`x=y`$ normalize to $`x=y=1`$. The distinct hits are covered,
so $`h-R\le c`$. Equality requires a hit at each common neighbor
and exact payment for the distinct hits on every matched pair
and every unmatched vertex. Each matched pair then sums to zero
or has all its nonzero entries equal to $`-1`$. Each unmatched
entry is zero or $`-1`$. At most $`k`$ of the common hits can
occur on pairs of sum zero. Thus $`\sum_i\alpha_i\le -(c-k)`$,
impossible when $`c>k+2`$ since this sum is $`-2`$. This gives
the claimed improvement by one and proves the theorem. $`\square`$

### Nonadjacent vertices

For nonadjacent $`v,w`$ use the same test with $`p\in\{0,2\}`$,
omitting the condition on $`a,b`$. Change $`3-p`$ to $`2-p`$ in
the product. The coefficient of $`t^a u^b`$ in its new factors
is $`2-2p`$. The degree and slot count each drop by one whenever
$`x+y\ne0`$ and both are unchanged when $`x+y=0`$.

## Eleven vertices

**Theorem 53.** Every graph on at most eleven vertices has a
nonzero squarefree coefficient of $`P_G`$. Through ten vertices
there is even a rooted forest certificate. Thus the List 1-2
Conjecture also holds when every component of the 3-core has at
most ten vertices, by [Theorem 4][core].

Here are the details of the finite check. Work on connected
graphs, since we can multiply certificates. A single vertex
uses the empty product. All coefficient tests below are modulo
$`1\,000\,000\,007`$. A nonzero residue proves nonvanishing over
the integers.

### Matching certificates through nine vertices

Generate the graphs by `geng -qc n`. Try matchings in order of
increasing size $`k`$. For each, form $`Q`$ as in Theorem 52,
choosing the smaller endpoint on each edge. At the least successful
size it suffices to try this one choice. Adding the two products
for opposite choices gives the product for a smaller matching,
so changing one choice only changes the sign if all smaller
matchings failed. Here are the counts by least successful size.

| Order | 0 | 1 | 2 | 3 | 4 | None |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| 3 | 1 | 1 | 0 | 0 | 0 | 0 |
| 4 | 2 | 3 | 1 | 0 | 0 | 0 |
| 5 | 8 | 10 | 2 | 0 | 0 | 1 |
| 6 | 37 | 58 | 15 | 2 | 0 | 0 |
| 7 | 360 | 419 | 69 | 5 | 0 | 0 |
| 8 | 6091 | 4382 | 602 | 41 | 1 | 0 |
| 9 | 181985 | 71843 | 6933 | 310 | 9 | 0 |

To reproduce a test, expand $`D_H`$ one factor at a time, collecting
terms. Multiply the coefficient of each $`z^\alpha`$ by $`\alpha!`$.
Decrement the exponent at each chosen vertex by one. For each edge
outside the matching, replace a term by the sum of two terms,
decrementing one endpoint exponent in each. Discard terms with a
negative exponent or with an exponent exceeding the number of
remaining edges at that vertex. Collect after each step. The final
constant is $`\langle D_H,Q\rangle`$. One can skip matchings leaving
two adjacent vertices with identical closed neighborhoods unmatched,
since transposing them reverses the sign of just $`D_H`$.

The exception is $`C_5`$. Remove a vertex, use the matching result
on the remaining path and apply [Theorem 30][extend-forest].
Likewise every connected ten-vertex graph has a vertex whose
deletion leaves a connected nine-vertex graph, for example a leaf
of a spanning tree. This proves the rooted assertion.

### Reductions on eleven vertices

If some vertex has degree at most four, delete it and use
[Theorem 51][four-any]. Generate the remaining graphs by
`geng -qcd5 11`. For each edge $`vw`$ leaving a connected graph
$`H=G-\{v,w\}`$, try the numerical test of Theorem 52, using the
displayed upper bound for $`r`$. Record the largest $`k`$ from
zero through four that passes for at least one such edge. A
smaller $`k`$ always works if a larger one does.

| Largest size | None | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Graphs | 10 | 0 | 173 | 11225 | 149307 | 22688795 |

Of these $`22\,849\,510`$ graphs, the last column is settled by
the nine-vertex row. Of the remaining $`160\,715`$, exactly $`3779`$
pass [Theorem 6][cuts], testing all disjoint vertex sets. In
$`156\,820`$ of the remaining $`156\,936`$, some edge as above
passes Theorem 52 with the **actual** least successful size for
its $`H`$ from the matching calculation. We can reuse sizes for
isomorphic graphs.

For each of the last $`116`$ graphs, try deleting a single vertex
and finding a matching certificate on the ten vertices left.
All succeed, so Theorem 30 finishes the proof. $`\square`$

### Speeding up the last check

It suffices to maximize the number of universal vertices after
deletion, breaking ties by maximizing the number of missing edges
and then taking the largest vertex index in the generated graph.
Write $`U`$ for the universal vertices left, $`s=|U|`$, and $`C`$
for the rest. Pair off $`\lfloor s/2\rfloor`$ disjoint pairs in
$`U`$ and try matchings within $`C`$.

In the test product replace the internal factor $`Q_U`$ by its
alternating projection in the variables of $`U`$. This preserves
the pairing since $`D_H`$ is alternating there and all other
factors of the product together are symmetric there. The projection
is a multiple of the Vandermonde $`\Delta_U`$ by divisibility and
degree. Its multiplier is

```math
\frac{\langle\Delta_U,Q_U\rangle}
     {\langle\Delta_U,\Delta_U\rangle}
=\pm\frac{\lfloor s/2\rfloor!}{s!}
```

by the [clique calculation](three-core.md#cliques). Thus on both sides of the
pairing we can start with just the increasing exponent sequence
$`0,\ldots,s-1`$ on $`U`$. Process all edges from one vertex of
$`C`$ to $`U`$ at a time. Each step increments some subset of
the exponents on $`U`$ by one and gives the remaining powers to
the vertex in $`C`$, with the signs from the respective products.
Discard equal exponents on $`U`$ after each batch by alternation.
A sequence out of order cannot become strictly increasing in one
batch. Finally include the factors within $`C`$, pair equal
monomials with their factorials and multiply by $`s!`$ for the
permutations, in addition to the projection multiplier.

## Low-degree functions on orientations

Let $`\Omega_G`$ be the set of indegree vectors of the orientations of
$`G`$. Define the following function on this set, with one fixed sign
choice for each factor of $`D_G`$.

```math
g_G(\alpha)=\alpha!\,[z^\alpha]D_G.
```

For $`b=0,1`$ let $`K_b`$ be the span of functions of the following
form. Choose disjoint sets $`A,B`$ with $`S=A\cup B\ne\varnothing`$,
put $`r=e(A,B)-|S|+b`$ and use

```math
(-1)^{\sum_{i\in B}\alpha_i}
p(\alpha_S)\,q(\alpha_{V\setminus S}),\qquad \deg p<r.
```

Here $`q`$ is arbitrary and the degree is total degree. Thus only
cuts with $`r>0`$ contribute, and $`K_0\subseteq K_1`$.

**Theorem 31.** There is a rooted forest certificate if and only if
$`g_G\notin K_1`$. If $`g_G\notin K_0`$, then $`P_G`$ has a nonzero
squarefree coefficient.

For a bipartite graph there is a simpler version. Use
$`\alpha!`$ times the **number** of orientations with indegree vector
$`\alpha`$ in place of $`g_G`$. In the definition of the two spaces,
drop the sign and use just $`r=e(S)-|S|+b`$ for each nonempty $`S`$.
Both conclusions hold with these changes.

For example, on an even cycle the bipartite space for $`b=1`$
consists of the constants. Orienting the cycle cyclically gives
value two. Orienting every edge towards the same part gives
$`2^{|V|/2}`$. In particular the graph has a rooted forest
certificate.

### A directional degree test

For a spanning list $`X`$ of linear forms, let $`\mathcal P_1(X)`$
be the span of sublist products whose complementary sublist spans.
Write $`\mathcal P_0(X)=\mathcal P(X)`$ as in [Theorem 6][cuts].
We use the following variant of the span lemma there. Suppose the
forms, up to scaling, are coordinates or sums or differences of two
distinct coordinates. Repetitions are allowed. Then
$`f\in\mathcal P_b(X)`$ if and only if

```math
\deg_a f\le\#\{\ell\in X:\ell(a)\ne0\}-b
```

for every nonzero $`a`$ with entries in $`\{0,1,-1\}`$. If there are
only coordinates and differences, entries in $`\{0,1\}`$ suffice.

Necessity follows by counting factors. For sufficiency use the
deletion and restriction proof in Theorem 6. Restriction to
$`\ell=0`$ sets a coordinate to zero or identifies two coordinates
up to sign. Discard zero forms. The restricted list has the same
allowed types, and each test direction lifts to an allowed direction
annihilating $`\ell`$. For $`b=1`$ a spanning complement on restriction
lifts to a spanning complement by including $`\ell`$. Thus we can
subtract a combination of allowable products, leaving $`\ell h`$.
Division gives the bounds on $`h`$ for the deleted list. If deletion
loses rank and $`b=1`$, a test direction annihilating the deleted
list forces $`h=0`$. Such a direction exists since the equations
just set entries to zero or equate them up to sign. Otherwise use
induction, allowing nonspanning lists throughout for $`b=0`$. The
empty list case follows by testing the coordinate directions.

In degree $`m=|E|`$ we have

```math
\mathcal P_1(X_G)_m=\mathcal B_G.
```

Indeed the complement of a product has $`|V|`$ forms and must be
a basis. Consider the components formed by its edge forms. Each
component has as many forms as vertices, including the coordinate
forms there. Thus it is a tree with one coordinate or a unicyclic
graph with none. In the latter case the cycle must be odd, since
otherwise the alternating signs annihilate all the forms there.
Direct a tree away from its root and a unicyclic component around
its cycle and outwards. The heads are precisely the vertices whose
coordinates occur in the product. By the prescribed heads argument
in [Theorem 30][extend-forest], the product belongs to $`\mathcal B_G`$.
The converse holds since the complement for a rooted forest is a
basis, as one sees by solving along each tree from its root.

### From functions to polynomials

Pair functions with polynomials supported on $`\Omega_G`$ by the
ordinary dot product with the coefficient vector. In particular,
pairing $`g_G`$ with $`Q`$ gives $`\langle D_G,Q\rangle`$.
We claim that

```math
K_1^\perp=\mathcal B_G,\qquad
K_0^\perp\subseteq\mathcal P_0(X_G)_m.
```

Fix $`A,B`$ and take $`a`$ equal to one on $`A`$, minus one on $`B`$
and zero elsewhere. For each fixed exponent vector on $`V\setminus S`$,
extract that coefficient from $`Q`$, leaving a polynomial in $`z_S`$.
Orthogonality to the functions for this cut says precisely that
each such polynomial vanishes to order at least $`r`$ at $`a_S`$.
Indeed we can take $`q`$ to pick out any one coefficient. For $`p`$
use products of falling factorials. The resulting dot products give
the derivatives of orders below $`r`$, up to signs.

Let $`\delta(S)`$ count edges leaving $`S`$. The extracted polynomial
is homogeneous of degree at most $`e(S)+\delta(S)`$, since its
monomials come from orientations. Expand it by Taylor's formula
at $`a_S`$ and use homogeneity. Vanishing to order $`r`$ bounds the
degree in the direction $`a`$ by

```math
e(S)+\delta(S)-r
=|S|+\delta(S)+e(A)+e(B)-b.
```

This bound also holds for $`r\le0`$. It is exactly the directional
bound for $`X_G`$. This proves both inclusions from left to right.

For the reverse inclusion when $`b=1`$, each rooted forest product
is supported on $`\Omega_G`$. At most $`|S|-1`$ edges between $`A`$
and $`B`$ belong to the forest. All other such edges supply factors
$`z_i+z_j`$ vanishing at $`a_S`$, retained after any coefficient
extraction outside $`S`$. This proves the claim and hence the theorem
for general graphs.

Finally, on a bipartite graph negate the variables on one part in
both polynomials in the pairing. This preserves the pairing, turns
$`D_G`$ into $`\prod_{ij\in E}(z_i+z_j)`$ up to sign, and changes
the edge forms of $`X_G`$ into differences up to sign. Now only
indicator directions are needed. Every internal edge of $`S`$
outside the forest supplies a vanishing factor. The same proof
gives the stated bipartite version. $`\square`$

### A question about deleting one vertex

Here is one way to try induction on the number of vertices. Return
to the original signs, even on bipartite graphs. Write $`H=G-v`$ and
let $`\pi_H`$ discard all monomials outside $`\Omega_H`$. Put

```math
T_v Q=\left.
\left(\prod_{i\in N(v)}(\partial_v-\partial_i)\right)Q
\right|_{z_v=0}.
```

**Question.** Does the following inclusion always hold?

```math
\mathcal B_H\subseteq\pi_H T_v(\mathcal B_G).
```

An affirmative answer would give the full conjecture. Indeed
$`\langle D_G,Q\rangle=\pm\langle D_H,\pi_HT_v Q\rangle`$ by
adjointness and the support of $`D_H`$. Thus we could lift any
rooted forest certificate through an arbitrary vertex addition.

For two neighbors $`a,b`$ we can compute the right hand side on
$`H`$ alone. Write $`D=\partial_a+\partial_b`$ and $`E_i=z_i\partial_i`$.
Before projection, take the span of

```math
(1-z_aD)W_F,\qquad (1-z_bD)W_F,\qquad
\big((1+E_a)(1+E_b)-2\big)W_F
```

over all forests $`F`$ of $`H`$. Also include $`W_F`$ itself whenever
$`a,b`$ are in different components of $`F`$.

To see this, write $`t=z_v`$. For each forest the available extra
factors are spanned by

```math
t(t+z_a),\qquad t(t+z_b),\qquad (t+z_a)(t+z_b),
```

and also $`t^2`$ when both new edges can be put in the forest. This
follows from the difference and sum expansion in Theorem 30. Applying
$`T_v`$ with the first two factors gives the first two operators.
Subtracting those from the result for the third factor gives the
third operator. The last factor gives twice the identity.

The projection matters. It is insufficient to discard only monomials
whose individual exponents exceed vertex degrees. For example, take
$`H`$ with parts $`\{0,1,2,3\}`$ and $`\{4,a,b\}`$. Both $`a,b`$ see
all four vertices, and $`4`$ sees just $`0,1`$. Here are ranks over
the rationals.

| Exponents retained | Operator span | After adjoining $`\mathcal B_H`$ |
| --- | ---: | ---: |
| Individual degree bounds | 1,006 | 1,009 |
| Indegree vectors | 678 | 678 |

To reproduce the table, enumerate the subsets of the ten edges,
skipping those containing cycles. Expand $`W_F`$ by multiplication,
then apply the displayed operators to its monomials. Use one row
per resulting polynomial and one column per exponent vector, keeping
only the specified columns. For row two the column set is the support
of $`\prod_{ij\in E(H)}(z_i+z_j)`$. For the last column of the table
append the coefficient vectors of all $`W_F`$ before computing rank.
One can split each calculation into eight smaller ones by taking
the symmetric and antisymmetric parts for each of the swaps
$`(0,1),(2,3),(a,b)`$. These commute and preserve both spaces.

[core]: three-core.md#reducing-to-the-3-core
[cuts]: cut-criterion.md#a-cut-criterion-for-arbitrary-lists
[unmatched]: #two-unmatched-vertex-labels
[four-any]: #four-arbitrary-neighbors
[adjacent]: #adding-two-adjacent-vertices
[eleven]: #eleven-vertices
[extend-forest]: #extending-a-rooted-forest-certificate
[four-five]: #adding-four-or-five-neighbors
[orientation-functions]: #low-degree-functions-on-orientations
[five-arms]: #five-neighbors-on-a-subdivided-star
