# One new leaf at each of several parents

- [An exact test in one gap](#an-exact-test-in-one-gap)
- [The four-column theorem](#the-four-column-theorem)
- [Choosing sides](#choosing-sides)
- [The exceptional eight places](#the-exceptional-eight-places)
- [A further insertion](#a-further-insertion)
- [An application to a prescribed leaf](#an-application-to-a-prescribed-leaf)
- [Checks and sources](#checks-and-sources)

## An exact test in one gap

In a graceful order, the labels are $`[0,m]`$ and the absolute edge
differences are $`[1,m]`$, each used once. Suppose the edges crossing
the gap before label $`g`$ have lengths exactly $`[k,m]`$. Open $`n`$
places there by adding $`n`$ to each label at least $`g`$. By the
[gap calculation][gap] we must supply exactly $`[k,k+n-1]`$.

We want to give **one leaf each** to $`p`$ distinct parents on the
left and $`q`$ distinct parents on the right, with $`p+q=n`$. Write
$`A,B`$ for their sets of offsets. At place $`i`$ numbered from 0,
the length minus $`k`$ is

```math
\begin{array}{lll}
i+a     & a=g-k-x\in A     & \text{for parent }x<g, \\[2pt]
n-1-i+b & b=x-(g+k-1)\in B & \text{for parent }x\ge g.
\end{array}
```

Use the old parent labels. Assume all offsets are **nonnegative**.
This is automatic at the cut of an $`\alpha`$-labeling, where all
edges cross and $`k=1`$. The number of parents is unbounded.

**Theorem.** A completion exists exactly when

```math
w=\frac{pq-\sum A-\sum B}{2}
```

is a nonnegative integer, with just one exception,

```math
p=q=4,\qquad A=B=\{0,1,2,4\}.
```

Here $`\sum A`$ means the sum of the members of $`A`$. The theorem
covers an empty side. The same test works for all offsets nonpositive
after changing their signs and exchanging the sides, by reversing the
length numbers.

For instance take an $`\alpha`$-labeling and request a leaf at each of
the $`p,q`$ parents nearest the cut on the two sides. The test reduces
to $`n\ge(p-q)^2`$ and $`n`$ congruent to 0 or 1 modulo 4. Indeed

```math
4w=n-(p-q)^2,
```

and the parity of $`p-q`$ is that of $`n`$. For these consecutive
sets we can also determine [every cut for the next insertion][next].

The assumptions matter. With holes among the missing labels,
[one leaf per parent][hard] already gives an NP-complete problem
for a fixed labeled star. A different result allows [arbitrary
counts at three parents][dimers].

## The four-column theorem

We use [Wu, Theorem 2.1][wu]. Write $`I_s=[0,s-1]`$, including
$`I_0=\varnothing`$. Take four sets of nonnegative integers in two
rows $`(A,X),(B,Y)`$, both sets in each row having size $`p,q`$
respectively. Suppose

```math
\sum A+\sum X+\sum B+\sum Y=\binom{n}{2},\qquad n=p+q.
```

Then we can pair the sets bijectively within each row with all
$`n`$ sums distinct and in $`I_n`$, except exactly when
$`p=q>0`$ and neither row can supply $`n-1`$.

We give the argument here since there is no slack in the application.
Define the excess of a set of $`r`$ integers to be its sum minus
$`\binom r2`$. It is nonnegative and bounds how far any entry in
increasing order has moved above its position starting from 0.
The four excesses sum to

```math
\frac{n-(p-q)^2}{2}\le\min(p,q).
```

In particular all entries lie in $`I_n`$. A longer row can supply
$`n-1`$ by intersecting its first set with the reflection of its
second about $`(n-1)/2`$. We can induct by removing a pair of sum
$`n-1`$ if we leave unequal sizes. This deals with equal sizes by
hypothesis and with a size difference of at least two. An empty row
forces $`n\le1`$.

Suppose the sizes are $`s,s+1`$ with $`s>0`$. The total excess is
$`s`$. If the short row has positive excess it supplies $`2s`$ or
$`2s-1`$. Indeed both sets are in $`I_{2s}`$. If $`2s-1`$ is
absent, the first set and the reflection of the second partition
$`I_{2s}`$. If $`2s`$ is absent too, no member of the reflected
set is immediately followed by one of the first set. This forces
both original sets to be $`I_s`$, a contradiction. Remove the
short pair of sum $`2s`$ if available. Otherwise remove the short
pair of sum $`2s-1`$ and a long pair of sum $`2s`$.

If the short row has zero excess, remove **both** sums from the long
row. Here is why disjoint choices exist. Its columns have size
$`s+1`$ and combined excess $`s`$. If either contains $`2s`$, it
is $`I_s\cup\{2s\}`$ and the other is $`I_{s+1}`$. Pair $`2s`$
with 0 and $`s-1`$ with $`s`$. Otherwise write the long row as
$`P,2s-Q`$. Both $`P,Q`$ lie in $`[0,2s]`$, with $`0\in P`$ and
$`2s\in Q`$ since both original columns contain zero. There is at
least one common position, and at least two steps from $`x\in P`$
to $`x+1\in Q`$, by intersecting the original columns after reflection
for the sums $`2s`$ and $`2s-1`$ respectively.

If no disjoint choices exist, every such step touches every common
position. This gives a unique common position $`z`$, and the sets
cover $`[0,2s]`$. A first member of $`Q`$ before $`z`$ or a last
member of $`P`$ after it would give a disjoint step. Thus
$`z=s`$ and both original columns are $`I_{s+1}`$, again impossible.
All deletions preserve the sum hypothesis on what remains and leave
unequal sizes. This proves the four-column theorem. $`\square`$

## Choosing sides

Let $`X`$ be the places chosen for the left parents. Use the
**reflected** places for the right parents,

```math
Y=\{n-1-i:i\in I_n\setminus X\}.
```

Both sets have the same excess. It is the number of pairs of places
with a right request before a left request. Indeed each left request
in increasing order is displaced from its position in $`I_p`$ by the
number of right requests before it. Read backwards for the other side.

For our edge lengths to fill $`I_n`$ the four-column sum must hold.
This sets the common excess equal to $`w`$, proving necessity.
Conversely suppose $`w`$ is a nonnegative integer. Since each offset
set has nonnegative excess,

```math
4w\le n-(p-q)^2\le 2\min(p,q).
```

For $`w=0`$ use $`X=I_p`$. For $`w>0`$ replace its last member by
$`p-1+w`$. These choices have the required excess, so the four-column
theorem finishes the proof when $`p\ne q`$.

## The exceptional eight places

Suppose $`p=q=s>0`$. All four columns lie in $`I_{2s}`$. For the
left row to miss the top sum, $`A`$ must be the complement of the
reflection of $`X`$, that is, $`A=Y`$. Similarly failure on the
right requires $`B=X`$. Thus **at most one** choice of $`X`$ can
fail. If $`w\ge2`$ there is a second choice. Start from $`I_s`$,
increase the last entry by $`w-1`$ and the penultimate by one.

If $`A=Y`$ and $`B=X`$, the four columns have equal excess $`w`$,
so $`4w=s`$. This excludes $`w=0`$. For $`w=1`$ we must have
$`s=4`$. The only columns of size four with excess one are then
$`\{0,1,2,4\}`$. These really miss the sum 7 in both rows, proving
the theorem. $`\square`$

The exception is possible in a graceful core. Use the path in
traversal order $`0,9,1,8,2,7,3,6,4,5`$ and its gap before 5.
Ask for one leaf at each vertex except those labeled 1 and 8.
The obstruction concerns this order and this gap.

## A further insertion

We may want to insert at an old vertex $`r`$ after these $`n`$ leaves.
The next gap must be somewhere in this block, including either end.
Here is a test without the [large count assumption][large].

Suppose $`p\ge q`$, $`B\subseteq I_{p+1}`$ and $`r`$ is the old
right vertex of offset $`p`$, at label $`g+k-1+p`$ before opening
the block. We allow $`r`$ to have had a request already.

**Continuation test.** There is an assignment permitting this insertion
if and only if $`w`$ is a sum of distinct members of
$`\{p-b:b\in B\}`$. Allow the empty sum. In particular any $`w`$
from 0 through $`p`$ works when $`B=I_p`$.

*Proof.* Let the cut be after $`h`$ places, with $`t`$ right requests
before it and $`s`$ left requests after it. Then

```math
h=p-s+t,\qquad c=n-s-t,
```

where $`c`$ numbers the first crossing length among the new ones.
Indeed the old lengths below $`k`$ miss the cut and those at least
$`k+n`$ cross. There are $`s+t`$ new crossing edges, so they must
have length numbers $`c,\ldots,n-1`$. By the [gap lemma][gap] the
threshold is $`k+c`$. The distance of $`r`$ from the cut is
$`k+n+p-h`$, so $`h+c=n+p`$, forcing $`s=0`$.

Let $`B'`$ be the $`t`$ right offsets used before the cut.
Their positions are $`i=b+j`$, with $`j`$ running through
$`I_t`$, since the corresponding length numbers must be $`n-1-j`$.
Thus the left slots have sum $`\binom{p+t}{2}-\sum B'-\binom t2`$.
Subtracting $`\binom p2`$ gives

```math
w=\sum_{b\in B'}(p-b).
```

Conversely use such a subset. When $`w=0`$, the consecutive slots
in the first theorem work with $`h=p`$. Otherwise give the offsets
of $`B'`$ in increasing order the positions $`b+j`$ in that order.
These are distinct and below $`p+t`$ since $`b\le p`$. All the
left requests use the remaining places before the cut, and the other
right requests come after it. The sum condition holds by construction.
After the top $`t`$ lengths are removed, the two rows have sizes
$`p>q-t`$. The four-column theorem therefore supplies the rest.
Every crossing is as required. $`\square`$

In fact, if $`w`$ is integral and $`w>2(p-q+1)`$ the subset is
automatic. In $`[0,p]`$ there are $`\lceil w/2\rceil`$ disjoint
representations of $`w`$ by a singleton or two distinct positive
integers, since $`w\le q/2`$. The set of allowed summands omits
only $`p-q+1`$ integers.

## An application to a prescribed leaf

Start with any $`\alpha`$-labeling having at least $`p`$ labels below
the cut and $`p+1`$ above it, with $`p`$ positive and even.
Add one leaf at each of the closest $`p`$ vertices on **each**
side. At the next vertex on the right add any number of leaves.
The resulting tree is graceful. Indeed $`A=B=I_p`$ and $`w=p/2`$.
We can take $`B'=\{p/2\}`$. The second gap is after $`p+1`$
places, at threshold $`2p`$.

In particular if the next vertex is a leaf of the original tree,
it stays a leaf during the first insertion. This gives the order
needed in the [leaf reduction][leaf]. For example take the double star
with centers $`0,g`$ on $`[0,2p+2]`$ for $`g=p+1`$. Join 0 to
$`[g,2p+2]`$ and $`g`$ to $`[1,g-1]`$. The two length intervals
are $`[g,2p+2]`$ and $`[1,g-1]`$. The next vertex is the leaf
$`2p+1`$. After the first insertion it has eccentricity four and
the diameter is five. It can now receive any number of children.
In general the [full test][next] allows more choices than the next
vertex on the right.

## Checks and sources

[The script][check] checks the first theorem directly on small sets,
constructs the pairings, checks both types of continuation and compares
the cuts with direct assignments.

```sh
uv run scripts/labeling-conjectures/check_four_columns.py
```

Yusong Wu, [Tight-Budget Permutations and a Four-Column Pairing
Theorem][wu], aiXiv:2612.04430. Section 4 describes the accompanying
[Lean proofs][lean] of the four-column theorem and its corollary.

[gap]: graceful-gaps.md#which-gaps-work
[next]: graceful-consecutive-parents.md
[hard]: graceful-leaf-extensions.md#one-new-leaf-per-parent
[dimers]: graceful-dimers.md#three-or-four-translations
[wu]: https://aixiv.online/html/2612.04430v1
[lean]: https://github.com/constwuys06-web/Tight-Budget-Permutations
[large]: graceful-mixed-gaps.md#leaving-a-gap-for-a-specified-vertex
[leaf]: graceful-gaps.md#a-reduction-to-leaves
[check]: ../scripts/labeling-conjectures/check_four_columns.py
