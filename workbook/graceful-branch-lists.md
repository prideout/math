# Choosing star centers from lists

- [A polynomial for the centers](#a-polynomial-for-the-centers)
- [A positive integral](#a-positive-integral)
- [Varying the sizes of the lists](#varying-the-sizes-of-the-lists)
- [A test from the weighted permanent theorem][period]
- [Sources](#sources)

## A polynomial for the centers

In the [star construction][stars] each pair of children had labels
summing to the center label. What if some of those labels are forced
and we have a separate list for each center?

As in the [attachment criterion][attach], the root has label 0 and
we need both vertex labels and lengths $`[k,N]`$ on the added part.
There are $`s`$ stars, with $`2r_i+e_i`$ children each,
$`e_i\in\{0,1\}`$. Any remaining places are direct leaves at the root.
Prescribe disjoint sets $`L_i\subseteq[k,N]`$ of $`r_i`$ child labels.
For $`D_i=L_i\cup\{0\}`$ and center $`x_i`$, use the additional labels

```math
x_i-D_i,\qquad\text{and also }x_i/2\text{ if }e_i=1.
```

These include the center. Retain in its list $`P_i`$ only choices
making all these labels distinct integers in range and outside every
$`L_j`$. The length of the edge to each prescribed child is its
partner's label, and conversely. Thus the only remaining conflicts
are **between** these displayed sets.

For $`i<j`$ form the forbidden equations

```math
\begin{array}{ll}
x_i-x_j=d_i-d_j & (d_i\in D_i,\ d_j\in D_j), \\[2pt]
x_i-2x_j=-2d_j & (d_j\in D_j,\ e_i=1), \\[2pt]
2x_i-x_j=2d_i & (d_i\in D_i,\ e_j=1).
\end{array}
```

Equal midpoints are covered by $`x_i=x_j`$. Remove duplicates and
equations with no solution on $`P_i\times P_j`$. Let $`a,b,c`$ be
the respective numbers left, depending on $`i,j`$. Write
$`h_{ij}=a+b+c`$ and $`r_{ij}`$ for the number of nonempty rows.
The conflict polynomial $`F`$ is the product of left minus right
sides. Its nonvanishing anywhere on the grid suffices.

Throughout put $`B_i=|P_i|-1`$, assuming nonempty lists. By the
[Combinatorial Nullstellensatz][cn] it suffices to exhibit a nonzero
term in the highest homogeneous part with exponents at most $`B_i`$.
Here are three ways of doing this.

## A positive integral

**Test.** For each pair put

```math
w_{ij}=w_{ji}=\lceil a/2\rceil+\max(b,c).
```

It suffices to have $`B_i\ge\sum_{j\ne i}w_{ij}`$ at every center.

Multiply $`F`$ by additional homogeneous factors to round $`a`$ up to
an even number and raise $`b,c`$ to their maximum. This is allowed
since a nonzero value of the product forces a nonzero value of $`F`$.
In its top part extract the coefficient with exponents
$`\sum_{j\ne i}w_{ij}`$ by dividing by this monomial and integrating
over the independent unit circles with uniform probability. The
two possible contributions per pair are powers of

```math
\frac{(x_i-x_j)^2}{x_ix_j}=-|x_i-x_j|^2,\qquad
\frac{(x_i-2x_j)(2x_i-x_j)}{x_ix_j}=-|x_i-2x_j|^2.
```

The integrand has constant sign and is nonzero almost everywhere.
This proves the test.

For example, give each of $`s`$ stars two children. Prescribe one
child per star. All lists of size at least $`2s-1`$ after filtering
suffice since $`a\le4`$ and $`b=c=0`$. A direct greedy bound using
four forbidden choices per earlier center would require $`4s-3`$.
For $`k=1,N=12`$, prescribe $`1,2,3`$ and use the common list
$`[8,12]`$. One choice of centers is $`12,8,10`$, with partners
$`11,6,7`$ and direct leaves $`4,5,9`$.

## Varying the sizes of the lists

Make a graph on the centers with edge $`ij`$ whenever $`h_{ij}>0`$.
If the graph is bipartite, it suffices that for every set $`I`$
of centers

```math
\sum_{i\in I} B_i\ge
\sum_{\{i,j\}\subseteq I} h_{ij}.
```

Indeed these inequalities are exactly Hall's condition for assigning
each factor to one of its endpoints, with $`B_i`$ places at vertex
$`i`$. For any subset of factors use the set of its endpoints.
Changing the signs of variables in one bipartition class makes the
two coefficients of each leading form have the same sign. Hence the
term of any such assignment survives.

More generally partition the vertices into **ordered** blocks. Give
each factor joining different blocks to its earlier endpoint, paying
one unit of that endpoint's budget. Apply any of the tests within the
blocks to the remaining budgets. The leading terms chosen survive,
since the indicated assignment maximizes the total degree in the
first block, then the second, and so on. This includes greedy choice
from the last block back to the first.

## A test from the weighted permanent theorem

Use the [weighted Saxton–Yu theorem][proof]. The local
[Lean formalization][lean] states it as `Saxton.squarefree`. The
[expansion hypothesis][ex] includes the extra unit on the right
used below. The preceding two tests and the [uniform bound][stars]
have independent proofs.

For every set $`I`$ containing an edge require

```math
\sum_{i\in I} B_i\ge
-1+\sum_{\{i,j\}\subseteq I}(h_{ij}+r_{ij}).
```

To prove sufficiency, replace $`x_i`$ in the top part by the sum
of $`B_i`$ fresh variables. Group proportional leading factors on
each edge, giving one form with positive multiplicity per nonempty
row. For any nonempty selection of forms, let $`I`$ be their
endpoints. The number of variables in their combined support is
$`\sum_{i\in I}B_i`$. It is at least the sum of their multiplicities
plus the number of forms minus one. This is precisely the expansion
required in the cited proof, even if some $`B_i=0`$.

The conclusion is a nonzero squarefree coefficient. If it uses
$`t_i`$ variables at center $`i`$, this coefficient equals the
original coefficient at exponents $`t_i`$ times $`\prod_i t_i!`$.
In particular the desired term exists.

For example take the three prescribed children as before with
$`N=13`$, and give the centers lists $`[8,10],[7,13],[7,13]`$.
All four differences on each edge are possible. The budgets
$`2,6,6`$ add to $`14=3(4+1)-1`$, with room on each pair. The
positive integral test alone asks for four at the first center.
The result here concerns **all** lists meeting the size and conflict
conditions.

The same polynomial argument applies whenever each branch comes with
a list of valid labelings whose vertex labels are affine functions
of one parameter with positive slopes. Group the collision equations
by their leading forms and use the corresponding counts. In the
integral test pair each slope ratio with its reciprocal, and pair
ratio one with itself.

## Sources

1. Noga Alon, [Combinatorial Nullstellensatz][cn], *Combinatorics,
   Probability and Computing* **8** (1999), 7–29, Theorem 1.2.
2. Yang Yu, [The Permanent Rank of a Matrix (Part Two)][source],
   problems L7.2 and L7.3, as identified in the [source audit][audit].
3. [Cinna Davis][davis] and OpenAI Codex,
   [A logarithmic period for the Saxton–Yu permanent conjecture][proof],
   December 14, 2026. The later [Lean proof][verify] is available
   locally with its source revision and license.

[period]: #a-test-from-the-weighted-permanent-theorem
[stars]: graceful-star-groups.md
[attach]: graceful-gaps.md#attaching-a-rooted-tree
[cn]: https://doi.org/10.1017/S0963548398003411
[source]: https://www.preprints.org/manuscript/202603.0035
[proof]: https://github.com/1337isnot1337/solved-conjectures/blob/main/results/saxton-yu/PROOF.md
[audit]: https://github.com/1337isnot1337/solved-conjectures/blob/main/results/saxton-yu/AUDIT.md
[verify]: ../lean/Saxton/README.md
[lean]: ../lean/Saxton/Squarefree.lean
[ex]: ../lean/Saxton/Core.lean
[davis]: https://itsdavis.com/
