# Distinct labels in vertex-relaxed graceful trees

- [Introduction](#introduction)
- [Van Bussel's construction](#van-bussels-construction)
- [Keeping labels along a path](#keeping-labels-along-a-path)
- [Repeated pendant subtrees](#repeated-pendant-subtrees)
- [Consequences](#consequences)
- [References](#references)

## Introduction

A *vertex-relaxed graceful labeling* of an $`n`$-vertex tree assigns labels in
$`[0,n-1]`$ and uses each absolute edge difference in $`[1,n-1]`$ exactly
once. The vertex labels may repeat. Let $`v(T)`$ be the maximum number of
distinct vertex labels in such a labeling. All intervals below are integer
intervals.

Van Bussel proved $`v(T)\ge \lceil n/2\rceil+1`$ for $`n\ge2`$ and asked
whether $`v(T)\ge (1/2+\varepsilon)n`$ for an absolute $`\varepsilon>0`$
[[1, Theorem 2 and §5.1]][ref]. The existence of such a constant would follow
from the recent claims that all sufficiently large trees are graceful
[[2, 3, 4]][ref]. The arguments below use only the recursion from [[1]][ref].

**Diameter bound.** *If the bipartition has sizes $`a,b`$ and the diameter is
$`d`$, then*

```math
v(T)\ge \max(a,b)+\left\lfloor \frac{d+1}{2}\right\rfloor.
```

We also get a linear improvement when a bounded-degree tree has linearly
many copies of a fixed pendant subtree with at least two edges. These results
give explicit bounds for all orders in those regimes. They leave open a direct
proof of a fixed positive $`\varepsilon`$ for arbitrary trees.

## Van Bussel's construction

Root a tree at $`r`$, and let $`A`$ be the side containing $`r`$ and $`B`$ the
other side. The construction gives $`r`$ label zero, gives distinct labels to
$`B`$, and puts the $`B`$ label above the $`A`$ label on every edge. For a
single root the construction uses just zero. The recursion has two steps.

1. Label the branches at $`r`$ independently, including $`r`$ in each branch.
   Order them and shift the $`B`$ labels of each branch up by the total size
   in edges of the earlier branches. This shifts the edge lengths by the same
   amount. The $`B`$ labels occupy disjoint intervals because each is positive
   and at most the size of its branch before the shift.
2. In one branch let $`w\in B`$ be the neighbor of $`r`$. Order the children
   of $`w`$ as $`u_1,\ldots,u_k`$ and recursively label their subtrees, of
   sizes $`s_1,\ldots,s_k`$ in edges. Let $`s=1+k+\sum_i s_i`$ be the size
   of the branch. Give $`w`$ label $`s`$. In the subtree at $`u_i`$, add $`i`$
   to every label and $`\sum_{j<i}s_j`$ more to the $`B`$ labels. The edges in
   those subtrees exhaust $`[1,\sum_i s_i]`$. The edges incident to $`w`$ have
   lengths $`s,s-1,\ldots,s-k`$, since $`u_i`$ now has label $`i`$. Within
   each subtree the new $`B`$ labels lie in the interval
   $`[i+1+\sum_{j<i}s_j,i+\sum_{j\le i}s_j]`$, so these intervals are
   pairwise disjoint and lie below $`s`$.

An $`A`$ label is the sum of the child indices from step 2 along its path from
the root. In a tree of maximum degree $`\Delta`$, the label of an $`A`$ vertex
at distance $`2h`$ from the root is therefore at most $`h(\Delta-1)`$.

## Keeping labels along a path

**Path lemma.** *Given any path $`P`$ of length $`\ell`$ starting at $`r`$,
the construction can give the $`A`$ vertices of $`P`$ the successive labels
$`0,1,\ldots,\lfloor\ell/2\rfloor`$ and every $`B`$ vertex a larger label.*

*Proof.* At a low vertex on $`P`$, put the branch continuing along $`P`$ first.
At a high vertex $`w`$ on $`P`$, put the next low vertex of $`P`$ first among
the children of $`w`$. This gives the successive low labels by step 2.

Put $`h=\lfloor\ell/2\rfloor`$. For $`\ell\le1`$ the high labels are positive.
For $`\ell\ge2`$, the first high vertex $`w`$ has label at least $`\ell`$.
The subtree at its first child contains the remaining path of length
$`\ell-2`$. Inductively its high labels exceed $`h-1`$ before the shift by one.
The other subtrees at $`w`$ have high labels greater than the size of this
first subtree plus one, hence greater than $`h`$. The branches later in step
1 have high labels greater than the size of the first branch, which is at
least $`\ell`$. $`\square`$

Use a diameter path starting on the smaller side of the bipartition. If
both ends are on the larger side, delete one end to obtain a path of length
$`d-1`$ starting on the smaller side. This leaves at least
$`\lfloor(d+1)/2\rfloor`$ low vertices on the chosen path, proving the diameter
bound. When both ends are on the smaller side and $`d`$ is even, the proof
gives one more label than the displayed bound.

## Repeated pendant subtrees

Let $`R`$ be a connected subtree with $`r`$ edges. Form $`T`$ by identifying
the roots of $`k`$ disjoint copies of a rooted $`s`$-edge tree $`H`$ with
vertices of $`R`$, called their anchors. Anchors may coincide. Suppose all
anchors are on side $`A`$ of the bipartition $`(A,B)`$ of $`T`$. Use the
construction on $`R`$, rooted at a vertex in $`A`$, and let $`W`$ be the largest
anchor label. Call the root side of $`H`$ low and the other side high. Give
$`H`$ a vertex-relaxed graceful labeling $`g`$ with zero at its root, all high
labels distinct, and the high label above the low label on every edge. The
construction above supplies such a $`g`$. Let $`b_H`$ be the number of high
vertices of $`H`$, and let $`q`$ count the distinct positive low labels that
occur on no high vertex.

**Extension lemma.** *If $`W\le k`$, then*

```math
v(T)\ge |B|-b_H W+q\left\lceil\frac{k-W}{2}\right\rceil.
```

*Proof.* Add $`ks`$ to the labels on $`B\cap V(R)`$, so the core differences
are $`ks+1,\ldots,ks+r`$. Order the copies by their anchor labels
$`a_0\ge a_1\ge\cdots\ge a_{k-1}`$. In copy $`i`$, give each high vertex $`u`$
label $`a_i+kg(u)-i`$. Give each low vertex $`u`$ label $`a_i+kg(u)`$, with
the following change. For each positive low label absent from the high side
of $`H`$, choose one low vertex having that label and add $`k-1-2i`$ to its
label in copy $`i`$. The root keeps label $`a_i`$.

An edge of length $`d`$ in $`H`$ has length $`kd-i`$ in copy $`i`$ if its low
end keeps its label, and $`kd-(k-1)+i`$ otherwise. Either list uses exactly
$`[k(d-1)+1,kd]`$ over the $`k`$ copies. The low end of any edge has
$`g(u)\le s-1`$ before scaling. For a changed label $`g(u)\ge1`$, so its
smallest possible new value is at least $`1`$ and its largest possible value
is at most $`ks+W`$. The unchanged labels satisfy the same upper bound and are
nonnegative. Since $`W\le r`$, all labels lie in $`[0,ks+r]`$.

For each high vertex of $`H`$ with label $`j`$, the labels in copies with
$`i\ge W`$ lie in $`[k(j-1)+1,kj]`$. They are distinct because $`a_i-i`$
strictly decreases with $`i`$. These intervals are disjoint for distinct
$`j`$, and all lie below the high labels of $`R`$. This counts at least
$`|B|-b_HW`$ labels so far.

For a chosen low vertex with label $`j`$, the labels
$`a_i+kj+k-1-2i`$ strictly decrease with $`i`$. For
$`i\ge\lceil(k-1+W)/2\rceil`$, they lie in $`[k(j-1)+1,kj]`$. There
are $`\lceil(k-W)/2\rceil`$ such indices. This interval has no counted high
label, because $`j`$ is absent from the high side of $`H`$. Each of the $`q`$
choices uses a different interval. $`\square`$

## Consequences

**Bounded degree and repeated branches.** Suppose the root of $`H`$ is a leaf
and $`s\ge2`$. Then $`q\ge1`$ by the path lemma on a length-two path from the
root. If $`T`$ has maximum degree $`\Delta`$, the diameter and extension
bounds together give

```math
v(T)\ge \frac{n}{2}+\frac{k}{4+(2b_H+1)(\Delta-1)}.
```

Indeed, put $`D=\lfloor(d+1)/2\rfloor`$ and
$`C=4+(2b_H+1)(\Delta-1)`$. If $`D\ge k/C`$, use the diameter bound. Otherwise
$`W\le(\Delta-1)D\le k`$ by the bound on low labels in $`R`$. Combine the
extension bound with $`v(T)\ge |A|+1`$ from applying Van Bussel's construction
with $`A`$ as the distinct side. Taking the mean gives at least
$`n/2+k/4-(2b_H+1)W/4`$, which is at least $`n/2+k/C`$.

For example, if a subcubic tree has $`k`$ pendant two-edge paths with anchors
on the same side and disjoint away from their anchors, it has a labeling with
at least $`n/2+k/10`$ distinct labels. If the anchors lie on both sides,
retain the larger family on a single side and include the other paths in
$`R`$, giving at least $`n/2+k/20`$ distinct labels in terms of the original
count. The same choice of side and a pigeonhole argument apply to any fixed
finite collection of rooted pendant trees with at least two edges each.

**Long copies.** The extension lemma can also use $`q`$ growing with $`s`$.
For instance, attach a path of length $`L`$ to each leaf of a complete binary
tree with $`k`$ leaves and attach one leaf to every new path vertex. The
anchors are on one side, and the core has $`W=O(\log k)`$. There are $`2L`$
edges per copy, with $`L`$ new vertices on each side, so $`|B|=n/2+O(k)`$.

To label the template, start its root at zero and visit the path in order.
At a low path vertex, label its leaf, if present, and then its path successor
with the largest remaining labels in descending order. At a high path vertex,
use the smallest remaining labels in ascending order. The current path
vertex is always just below or above the interval of unused labels, so the
next edge has length equal to the size of that interval. The low side uses
the smallest $`L+1`$ labels, and the high side the largest $`L`$. Thus
$`q=b_H=L`$. As $`k,L\to\infty`$, the extension bound gives
$`v(T)\ge (3/4-o(1))n`$. This family has only $`O(k)`$ disjoint pendant
subtrees of any fixed bounded size with at least two edges.

The remaining issue is how to gain a linear number of labels when the tree
has sublinear diameter, nearly equal bipartition sizes, and no suitably
large collection of repeated pendant pieces. The proof of the extension
lemma uses independence of the copies and control of the anchor labels.

## References

1. Frank Van Bussel, "Relaxed graceful labellings of trees," *Electronic Journal
   of Combinatorics* **9** (2002), R4.
   [doi:10.37236/1621](https://doi.org/10.37236/1621).
2. Akram Younso, "Every sufficiently large tree is graceful," preprint (2026).
   [Hexagon:2612.01789v4](https://hexagonmath.org/2612.01789v4).
3. Frederic Folz, "The graceful tree conjecture for large trees," preprint and
   Lean project (2026).
   [GitHub](https://github.com/Altifina-Dev/graceful-tree-lean).
4. Christopher D. Long, "An explicit order bound for graceful trees," preprint
   (2026). [Hexagon:2612.09063v4](https://hexagonmath.org/2612.09063v4).

[ref]: #references
