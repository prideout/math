# Moving branches to fit a gap

- [The transfer criterion](#the-transfer-criterion)
- [A polynomial proof](#a-polynomial-proof)
- [Choosing the branches](#choosing-the-branches)
- [Two allocations suffice](#two-allocations-suffice)
- [A class of attachments](#a-class-of-attachments)
- [Verification](#verification)

## The transfer criterion

In a graceful tree with $`M`$ edges let $`r`$ have label 0 and
$`v`$ label $`M`$. They are adjacent, since length $`M`$ is
required. Denote by $`Q`$ the positive labels of vertices **not**
adjacent to $`r`$. These are also the lengths on the edges not
incident to $`r`$.

Fix an integer $`t\ge1`$. Move some branches of $`r`$ to $`v`$.
For a set $`B`$ of labels of neighbors other than $`v`$, change
the parent of each of those vertices from $`r`$ to $`v`$,
carrying its entire subtree along. Keep $`r`$ at 0 and increase
every other label by $`t`$.

We want the lengths to be exactly $`[t+1,M+t]`$, the set of
new positive labels. This lets us [put the resulting tree in
one gap][gap] at threshold $`t+1`$ on any other graceful tree.
The old order outside the gap is preserved. It also lets us
identify $`r`$ with a vertex labeled 0 of a graceful tree of $`t`$
edges and keep that labeling.

**Theorem.** This works exactly when

```math
M-Q=Q,\qquad (M-t)-(Q\cup B)=Q\cup B.
```

In particular there is some choice of branches if and only if
$`M-Q=Q`$ and every member of $`Q`$ is greater than $`t`$.
In that event we must move at least the branches at

```math
B_0=(Q-t)\setminus Q.
```

Moving exactly these suffices. All further choices consist of
whole orbits under $`j\mapsto M-t-j`$ in the unused part of
$`[1,M-t-1]`$. An orbit may be a single midpoint.

For example, on a tree with nine edges suppose the neighbors
of 0 have labels $`1,2,3,6,7,8,9`$. Then $`Q=\{4,5\}`$.
For $`t=1`$ we must move the branch at 3. We can also move 1
together with 7, or 2 together with 6, independently. This
criterion depends on the labels of the neighbors alone.

## A polynomial proof

Write $`D=Q\cup B`$ and use $`P_S(z)=\sum_{i\in S}z^i`$ for
a finite set $`S`$. The unchanged root edges still supply their
own positive labels. All other lengths consist of $`Q`$ and
$`M-B`$ with multiplicities. Thus the necessary and sufficient
identity in the Laurent polynomial ring over the integers is

```math
z^tP_D(z)=P_Q(z)+z^M P_B(z^{-1}).
```

Subtract it from $`P_D=P_Q+P_B`$ to get

```math
(1-z^t)P_D(z)=P_B(z)-z^MP_B(z^{-1}).
```

On substituting $`z^{-1}`$ and multiplying by $`z^M`$ the right
side changes sign. Cancel the nonzero factor $`1-z^t`$. This
gives $`P_D(z)=z^{M-t}P_D(z^{-1})`$. Substitution in the first
identity gives $`P_Q(z)=z^MP_Q(z^{-1})`$. Conversely these two
symmetries give the first identity, including multiplicities.

Under the first symmetry of the theorem the reflection of $`Q`$
about $`(M-t)/2`$ is $`Q-t`$. Thus $`Q\cup(Q-t)`$ is the least
possible $`D`$. It must consist of positive labels and then every
optional orbit outside it is available. This proves the criterion.
$`\square`$

At $`t=0`$ the cancellation would be invalid. The first identity
then asks only for $`B=M-B`$, the usual transfer by reflection.

## Choosing the branches

Here is a way to use the theorem without knowing a labeling of the
source tree in advance. Take a vertex $`r`$ joined to $`v`$,
with $`a`$ additional branches at $`r`$ and $`b`$ branches to be
joined at $`v`$. Call these two lists $`X,Y`$. Allow a prescribed
rooted tree at $`v`$ as well. Start with the Y branches at $`r`$
as in the following diagram.

```text
           X branches       Y branches
               |                 |
               +------- r -------+
                        |
                        v
                        |
               prescribed tree
```

Assume $`a=t+2u,b=t+2w`$ for integers $`u,w\ge0`$. Write
$`R=t+u+w`$. The source has $`2R+1`$ branches at $`r`$, including
the prescribed one at $`v`$. Give those neighbors the labels

```math
M,1,M-1,2,\ldots,R,M-R
```

in that order, with $`v`$ first. Assume $`M-(2R+1)\ge t`$.
Thus $`Q=[R+1,M-R-1]`$ has length at least $`t`$. We must move
the labels $`R-t+1,\ldots,R`$, and retain $`M-1,\ldots,M-t`$.
By the theorem the optional pairs of labels are exactly

```math
(i,M-t-i),\qquad 1\le i\le u+w.
```

Choose $`u`$ pairs to keep at $`r`$ and move the remaining $`w`$
to $`v`$. Assign the branches of X and Y to their respective
positions freely within each list.

## Two allocations suffice

Assume all leaves of the source are at one depth $`h\ge2`$,
with positive odd child counts at every depth below $`h-1`$
(that is, depths 0 through $`h-2`$). At depth $`h-1`$ allow
arbitrary positive counts. This implies the lower bound on $`M`$.
Use consecutive blocks above that final level of parents and
the [last level theorem][last] there.

**Proposition.** To decide existence within this construction it
suffices to test the following two allocations, allowing all
orders within X, within Y and inside each branch.

1. Keep the pairs $`1,\ldots,u`$.
2. If $`uw>0`$, replace the kept pair $`u`$ by $`u+1`$.

For either allocation we have the [quadratic test][poly] for
the required orders. The prescribed tree at position 0 is its
own family. If there are marks of both kinds inside any one
branch, the [three-block argument][triple] already works within
that branch. Here a mark on a vertex of depth $`h-1`$ means an
odd child count.

Otherwise a branch contributes a uniform block of odd size.
Give it type $`(a_i,d_i)`$ with $`a_i`$ its mark and
$`2d_i+1`$ its size modulo four. Let $`p`$ be the parity of
the total leaf count. The test is vanishing of

```math
F=\sum_i a_i\big(g_p(i)+(1+p+i)d_i\big)
    +\sum_{j<i}d_j a_i,\qquad
g_p(i)=\left\lfloor\frac{i+p}{2}\right\rfloor\bmod2.
```

All calculations of $`F`$ are over $`\mathbb F_2`$. For $`uw=0`$
there is only one allocation. Hence suppose $`uw>0`$. The first
allocation has the following type of order, with exponents denoting
repetitions of positions.

```math
v,\quad X^{2u},\quad(YX)^t,\quad Y^{2w}.
```

**Different marks within one list.** Two blocks of opposite marks
with size bits $`d,e`$, put into consecutive slots $`i,i+1`$,
change $`F`$ by $`i+p+d+e`$ when exchanged. This follows by
subtracting the two polynomials.

For X we have neighboring slots starting at $`2u-1`$ in the
first allocation, and at $`2u`$ in the second. Indeed the
position of label $`u+1`$ changes to X and the position of
$`M-u`$ stays in X. For Y the first allocation offers a start at
$`2(u+t)+1`$ and the second at $`2(u+t)`$. The position of
$`M-t-u`$ changes to Y and the position of $`u+t+1`$ stays in Y.
Thus one of the two exchanges toggles $`F`$ and we can make it
zero. This gives a sufficient condition by itself.

**One mark per list.** If the two marks agree, no change of
allocation matters. The whole part after $`v`$ has one mark.
Suppose they differ. If a list contains two different size bits,
place them around a single occurrence of the other list.
Both patterns $`XYX`$ and $`YXY`$ occur in the first allocation.
Exchanging the two outer entries changes $`F`$ by one. This
follows from the displayed polynomial since the two outer marks
agree and differ from the middle one.

Only constant types within each list remain. At positions after 0,
write $`a_i,d_i`$ and their product as affine functions of the
indicator $`z_i`$ for Y. In the double sum the term quadratic in
these indicators is a multiple of $`\binom b2`$. Its other terms
are sums with coefficients affine in $`i`$, counting earlier or
later positions. Contributions involving 0 depend only on the
number of each type. So the only possible dependence on allocation
is through

```math
\sum_i i z_i,\qquad \sum_i g_p(i) z_i.
```

But each optional pair has positions $`2i-1,2(t+i)`$. Their
position sum is odd and their color sum is $`t+p+1`$ modulo two,
independently of $`i`$. Both sums are fixed. This proves the
proposition. $`\square`$

The second allocation is sometimes necessary. For
$`t=u=w=1`$ take uniform types
$`v=(1,0)`$, three copies of $`(0,0)`$ in X and two copies
of $`(0,1)`$ and one of $`(1,0)`$ in Y. Direct substitution
gives no success with the first allocation, and success with the
second. Blocks of sizes 1 and 3 realize this at height three.

## A class of attachments

For any $`t\ge1`$ and $`a,b`$ as above, the following conditions
individually suffice for insertion at threshold $`t+1`$ under
the height and branching assumptions of the proposition.

- All the final child counts have the same parity.
- One source branch contains both parities among its final counts.
- $`u,w>0`$ and the final counts in X or in Y contain both parities.

At height two we may drop $`u,w>0`$ in the last case. All branches
are stars with a positive number of leaves. Each list with at least
two members has both colors of slots in the first allocation.
In fact, the first two even positions after $`v`$ belong to X whenever
it has size at least two and the last two odd positions belong to
Y whenever it has size at least two. Each such pair differs by
two. So a sibling exchange gives either parity.

Thus one can insert, for example, a tree of diameter five with
arbitrarily many stars on both sides of its central edge, **without
adding any direct leaves at the attachment vertex**. At greater
heights the same test inserts trees of unbounded diameter.
This complements the [bounds using additional leaves][stars] for
insertion at a prescribed gap. Like those bounds the criterion
depends only on the threshold and the new tree.

## Verification

```sh
uv run scripts/labeling-conjectures/check_branch_transfer.py
```

The [checker][code] compares the reflection condition with the
polynomial identity on short lists of sets. It checks the two
allocations against all choices in small families and constructs
labelings before and after the transfer.

[gap]: graceful-gaps.md#attaching-a-rooted-tree
[last]: graceful-slot-terminal.md
[poly]: graceful-odd-levels.md#a-parity-polynomial
[triple]: graceful-odd-levels.md#three-odd-blocks
[stars]: graceful-star-groups.md
[code]: ../scripts/labeling-conjectures/check_branch_transfer.py
