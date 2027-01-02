# Putting an extreme label at the end of an odd path

- [The attachment](#the-attachment)
- [A path with two prescribed starting ranks][ranks]
- [One hole on each side](#one-hole-on-each-side)
- [The two middle cases](#the-two-middle-cases)
- [Finishing the construction](#finishing-the-construction)
- [Checks](#checks)

## The attachment

Fix a graceful labeling of a tree $`K`$ with $`m`$ edges. The labels
are $`[0,m]`$ and the absolute edge differences are $`[1,m]`$, each
used once. Attach a path of odd length $`p`$ at $`z\in K`$, ending at
$`r`$, and give $`r`$ at least one leaf. Let $`d`$ be the distance of
the label of $`z`$ from the nearer end.

**Theorem.** If $`p\ge3d+2`$ and $`(p,d)\ne(7,1)`$, there is a
graceful labeling with **0 at $`r`$**, keeping the old labeling up to
translation and reflection. For $`d=0`$ this holds for all lengths.

For gracefulness alone there is a [shorter bound][short]. The point of
getting 0 is that we can then [continue along a caterpillar][cat] with
no further conditions on its lengths or leaf counts. There is a similar
[theorem for even lengths][even]. The [exact criterion for an
arbitrary number of leaves](graceful-terminal-zero.md) uses the
lemma below both for one leaf and to insert new path segments.

Write $`p=2q+1`$ and give $`r`$ just one leaf for now. Use the same
[alternating construction][alpha]. Reflect to put $`z`$ at $`d`$
and shift the old labels up by $`q+1`$. Number the remaining labels as

```math
H_i=m+q+2+i,\qquad L_j=q-j,\qquad i,j\in[0,q].
```

We need a list of alternating high and low ranks starting at $`H_d`$,
ending at $`H_q,L_{q-d}`$ and giving sums $`[0,2q]`$. Indeed the
bridge from $`z`$ has length $`m+1`$ and the other new lengths are
$`m+2`$ plus the sums. This puts $`r`$ at the maximum. Complement the
labels and give all other leaves the successive new maxima.

Reverse the list, interchange the two sides and subtract each rank
from $`q`$. This gives the following equivalent problem.

## A path with two prescribed starting ranks

**Lemma.** For $`0<d\le q`$, there is an alternating list using
$`[0,q]`$ on each side, from $`H_d,L_0`$ to $`L_{q-d}`$ with sums
$`[0,2q]`$, precisely when

```math
3d<2q,\qquad (q,d)\ne(3,1).
```

For $`d=0`$ use $`0,0,1,1,\ldots,q,q`$.

Starting at $`L_0`$ the next $`d`$ steps are forced by the sums
$`0,\ldots,d-1`$. As in the [even case][force], each next sum needs
the vertex just reached and the least unused rank on the other side.
Thus the list begins

```math
H_d,\ L_0,H_0,L_1,H_1,\ldots
```

up through the edge of sum $`d-1`$. If $`q=d`$, the required end is
already used. Otherwise $`L_{q-d}`$ would occur too early if
$`2(q-d)-1<d`$. This proves the inequality. For $`(q,d)=(3,1)`$
the ranks start $`1,0,0`$. The next low rank cannot be 1 since that
sum was used, or 2 since that is the end. Using 3 prevents sum 2,
as both high ranks 0 and 1 and low rank 0 are then finished.

For sufficiency we build the part after the forced steps. This time
the two missing ranks in the auxiliary construction are on different
sides.

## One hole on each side

For $`a\ge1`$ and $`b\ge0`$ write $`n=a+b`$. Except for
$`(a,b)=(1,1),(2,2)`$, we construct a list $`J(a,b)`$ from $`H_0`$
to $`L_n`$ with

```math
\begin{array}{ll}
\text{high ranks} &[0,n]\setminus\{a\},\\[2pt]
\text{low ranks}  &[0,n]\setminus\{b\},\\[2pt]
\text{sums}       &[1,2n-1].
\end{array}
```

For $`b=0`$ take $`H_i,L_{i+1}`$ for $`i=0,\ldots,a-1`$. Use
these seven lists directly. Each starts high.

```text
a b   ranks
1 3   0 1 2 0 4 2 3 4
3 1   0 2 1 0 4 3 2 4
2 5   0 1 1 2 3 3 5 4 6 6 7 0 4 7
5 2   0 1 2 0 4 3 3 6 7 5 6 4 1 7
4 4   0 1 2 0 5 2 6 3 1 5 7 6 8 7 3 8
2 1   0 2 3 0 1 3
3 2   0 1 2 0 4 3 5 4 1 5
```

Two [prefixes from the even construction][prefix] give the induction.
Join lists at the common high vertex, using it once.

- If $`a<b`$, set $`u=a+1`$. Use the [prefix starting high][high]
  from $`H_0`$ to $`H_u`$ with high ranks
  $`([0,u]\setminus\{a\})\cup\{a+u\}`$, lows $`[0,u-1]`$ and
  sums $`[1,2u]`$. Follow it by $`J(a,b-u)`$ shifted up by $`u`$.
- If $`b+1<a`$ with $`b>0`$, set $`u=b+1`$. Start with
  $`0,2b+1,1`$ and append the pairs $`i,i+2`$ for
  $`i=0,\ldots,b-1`$. This [other prefix][prefix] also goes from
  $`H_0`$ to $`H_u`$ with sums $`[1,2u]`$, but the high ranks are
  $`[0,u]`$ and the lows $`([0,u-1]\setminus\{b\})\cup\{b+u\}`$.
  Follow it by $`J(a-u,b)`$ shifted up by $`u`$.

In each case the extra rank in the prefix fills a hole in the shifted
part. The table prevents a call to either excluded pair.

## The two middle cases

**Equal parameters.** Let $`a=b\ge3`$, excluding 4, which was in
the table. First take a list $`1,0,T`$ starting low and using
$`[0,a-1]`$ on both sides with sums $`[0,2a-2]`$. For $`a=3`$
use $`T=(0,2,2,1)`$. For $`a\ge5`$ start the same way and append
an ordinary alternating list of length $`2a-6`$ starting low at 1,
with all its ranks increased by 3. The join gives 5 and the list
ends high at $`a-2`$, by the [ordinary endpoint theorem][alpha].

Write $`n-T`$ for termwise subtraction. Use the following order
starting high,

```math
0,\ 1,\ n-T,\ T^{\mathrm{rev}},\ n-1,\ n.
```

The lower list has been cut at its edge of sum 0. Its image under
complementation and exchange of sides has been cut at sum $`2n`$.
This uses precisely the required ranks. The three joins have sums
$`n+1,n,n-1`$ between the ranges $`[1,n-2]`$ and $`[n+2,2n-1]`$.

**Adjacent parameters.** Let $`a=b+1`$, $`b\ge3`$. Start high with

```math
0,\ n-1,\ n,\ 0,\ 1,1,\ 2,2,\ \ldots,\ b-1,b-1,\ b.
```

Take the [even path lemma][force] with parameters $`b,1`$. Delete the
last two ranks of that list. Increase its high ranks by $`b+1`$, its
low ranks by $`b+2`$, and append the result starting low, exchanging
sides. The appended ranks use lows $`[b+1,n]\setminus\{n-1\}`$
and highs $`[b+2,n-1]`$, and end at low $`n`$. Indeed the deleted
ranks were $`b-1,b-1`$ and their predecessor was high $`b`$,
forced by the largest sum.

The initial four ranks supply $`n-1,2n-1,n`$. Continuing through
$`b`$ gives $`[1,n-2]`$, and the join supplies $`n+1`$. The two
deleted sums were the largest two of the even list. Hence the
appended sums run from $`n+2`$ to $`2n-2`$. This proves the
assertion about $`J`$.

## Finishing the construction

Let $`d=2s+\epsilon`$ with $`\epsilon=0`$ or 1. Put

```math
S=s+\epsilon,\qquad A=q-3s-2\epsilon,\qquad
B=q-s=2S+A.
```

The bound $`3d<2q`$ gives $`A\ge1`$ if $`d`$ is even and $`A\ge0`$
otherwise. After $`H_d`$ put just $`d`$ entries from the list
$`L_0,H_0,L_1,H_1,\ldots`$. The next vertex must be $`L_s`$ if
$`d`$ is even, $`H_s`$ otherwise. For the part **starting at** that
vertex work before shifting highs by $`s`$ and lows by $`S`$.
The required ranks are

```math
[0,B]\setminus\{S\}\quad\text{high},\qquad
[0,B-\epsilon]\quad\text{low}.
```

We must go from rank 0 to $`L_A`$ with sums $`[1,2B-\epsilon]`$.
Indeed the shift raises every sum by $`d`$. The join to rank 0
gives sum $`d-1`$ and the earlier sums are $`d,0,\ldots,d-2`$.

Suppose $`A>0`$ and write $`n=A+S`$.

- For even $`d`$ use $`J(A,S)`$ with sides exchanged. This goes from
  $`L_0`$ to $`H_n`$. Append $`L_j,H_j`$ for $`j=n+1,\ldots,B`$,
  then $`L_A`$.
- For odd $`d`$ use $`J(S,A)`$ from $`H_0`$ to $`L_n`$. Append
  $`H_j,L_j`$ for $`j=n+1,\ldots,B-1`$, then $`H_B,L_A`$.

In both cases the extra steps give $`[2n+1,2B-\epsilon]`$, then
$`B+A=2n`$, just as required. If $`J`$ would require an excluded
pair, use the complete answers below. The one other possibility
$`(q,d)=(3,1)`$ was excluded in the lemma.

```text
q d   ranks starting high
4 2   2 0 0 1 3 3 4 4 1 2
8 4   4 0 0 1 1 2 3 3 5 5 2 7 6 6 8 8 7 4
7 3   3 0 0 1 1 3 2 5 5 6 6 7 7 2 4 4
```

Finally if $`A=0`$, then $`d`$ is odd and $`B=2S`$. Construct the
remaining part in reverse, starting low at 0. Append $`H_j,L_j`$
for $`j=1,\ldots,S-1`$, then $`H_j,L_{j-1}`$ for
$`j=S+1,\ldots,2S`$, and finally $`H_0`$. The three groups of sums
are $`[1,2S-2]`$, $`[2S,4S-1]`$ and $`2S-1`$. This completes the
lemma and hence the theorem. $`\square`$

## Checks

[The script][script] constructs the lists and checks both the sums
and the labels on the resulting tree.

```sh
uv run scripts/labeling-conjectures/check_odd_paths.py
```

[ranks]: #a-path-with-two-prescribed-starting-ranks
[short]: graceful-gap-paths.md#the-question-at-a-leaf
[cat]: graceful-caterpillars.md#putting-the-leaves-back
[even]: graceful-even-paths.md#an-even-path-with-leaves
[alpha]: graceful-gap-paths.md#alternating-paths
[force]: graceful-even-paths.md#the-last-low-rank
[prefix]: graceful-even-paths.md#both-ends-low
[high]: graceful-even-paths.md#adding-at-the-start
[script]: ../scripts/labeling-conjectures/check_odd_paths.py
