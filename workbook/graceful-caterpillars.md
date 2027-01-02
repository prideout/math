# A path with leaves on a graceful tree

- [Stripping a caterpillar](#stripping-a-caterpillar)
- [The vertex before the tip](#the-vertex-before-the-tip)
- [Short paths](#short-paths)
- [Lengthening the path](#lengthening-the-path)
- [Putting the leaves back](#putting-the-leaves-back)
- [Checks and sources](#checks-and-sources)

## Stripping a caterpillar

Start with a tree $`K`$ and a vertex $`z`$. Attach a path
$`z=x_0,x_1,\ldots,x_p`$, then any number of leaves at each $`x_i`$,
including its ends. This is the attachment of a caterpillar at an end
of its spine. We allow $`p=0`$. A *graceful labeling* of a tree with
$`m`$ edges uses the vertex labels $`[0,m]`$ and the absolute edge
differences $`[1,m]`$, each exactly once.

**Theorem.** If $`K`$ has diameter at most five, the result is
graceful. It admits [gap insertion][gap] at $`x_p`$. If any of the
extra leaf counts is positive, $`x_p`$ can even receive 0.

Here insertion means that we can choose a graceful order in which any
number of further leaves at $`x_p`$ can be inserted together, keeping
the old vertices in order. Thus the statement also covers the case
where $`x_p`$ is the leaf in the [reduction][reduce] for the Graceful
Tree Conjecture.

The same conclusions hold for **every vertex** of two stars joined
through a common neighbor of their centers with a path of any length
at that neighbor. There are infinitely many such trees where the tip
cannot receive 0. The main step is to show what happens after adding
**one** leaf. A separate [classification][full] deals with the
other vertices.

More generally, if $`z`$ can receive 0 in $`K`$, we can always give
$`x_p`$ label 0, even with no extra leaves.

The construction can change the order as the tree grows. If
[each successive insertion][history] must preserve the order,
the same conclusion already fails for three new vertices in a
path at a tip that cannot receive 0.

## The vertex before the tip

Let $`H(a,b,j)`$ have star centers $`A,B`$ with $`a,b\ge1`$ leaves,
respectively. Join $`A,B`$ to $`c`$ and attach a path
$`c=v_0,\ldots,v_j`$. Write $`v_{j+1}`$ for **one more leaf** at
$`v_j`$. The tree now has $`m=a+b+j+3`$ edges.

**Penultimate vertex theorem.** For all $`a,b\ge1`$ and $`j\ge0`$,
the enlarged tree $`H(a,b,j+1)`$ has a graceful labeling with
$`v_j=0`$.

The distinction between $`v_j`$ and $`v_{j+1}`$ matters. For instance,
with $`a=2`$, $`b=1`$, the end of the path can never receive 0, by
[the center obstruction][obstruction]. Our assertion puts 0 at the
vertex immediately before that end, whatever the length of the path.

We specify labels along the path **backwards**, starting at $`v_j=0`$
and ending at $`c`$. Put $`S=v_{j+1}`$. We give short lists first,
then a rule to move $`S`$ while adding a path of even length. All
intervals are integer intervals.

## Short paths

Here is the assignment for most of the short cases. In the table
$`M_i=m-i`$. The last column gives all labels still to be assigned to
leaves of $`A,B`$. Interchange the two stars when necessary.

```text
j   from 0 to c                    A    B    S   leaf labels
0   0                              1    m   M1   [2,M2]
1   0 m                            1   M1   M2   [2,M3]
3   0 m 2 M2                       1   M3   M1   [3,M4]
4   0 m 1 M1 3                     2   M2   M3   [4,M4]
5   0 m 1 M1 4 M2                  2   M4   M3   {3} and [5,M5]
7   0 m 2 M3 1 M2 4 M4             3   M5   M1   [5,M6]
8   0 m 1 M3 2 M1 5 M4 3           4   M5   M2   [6,M6]
```

### Choosing the leaves

For the first two rows, provisionally put all remaining leaves at
$`B`$. Their lengths are $`[2,m-2]`$ and $`[2,m-3]`$, respectively.
In each other row put them at $`A`$. Their lengths are

```math
\begin{array}{c|ccccc}
j & 3 & 4 & 5 & 7 & 8 \\[2pt]
\hline
 & [2,m-5] & [2,m-6] & [1,m-7]\setminus\{2\}
 & [2,m-9] & [2,m-10].
\end{array}
```

Subtracting successive entries in the table and including $`S`$,
$`|c-A|`$ and $`|c-B|`$ gives exactly the complementary lengths.

We can transfer any subset of the leaf labels closed under
$`x\mapsto A+B-x`$ to the other star. The lengths on this subset
are simply permuted [1, Lemma 2.44]. Put $`t=a+b`$.

- In rows 0 and 1 the available set for the transfer excludes just 2.
- In rows 3, 7 and 8 it excludes just the largest leaf label.
- In row 5 for $`t\ge3`$ it excludes just $`m-6`$, whose reflection
  is 4.
- In row 4 the entire interval is available.

In the first three cases this gives $`t-1`$ available labels in pairs,
with a midpoint if $`t-1`$ is odd. If $`t`$ is odd, give the star
requiring an even count the transferred leaves. If $`t`$ is even,
either count is possible.

In row 4 this works unless both counts are odd. Then use the path
$`0,m,1,M_1,4`$, put $`A=3`$ and keep $`B=M_2`$, $`S=M_3`$.
Put leaf 2 at $`B`$ and initially give $`[5,m-4]`$ to $`A`$. The
leaf lengths are now $`m-4`$ and $`[2,m-7]`$. The interval is closed
under reflection. Transfer $`b-1`$ labels to $`B`$.

In row 5 for $`a=b=1`$ use $`0,10,2,8,1,6`$, put $`S=9`$ and give
$`A=3`$ and $`B=4`$ leaves 7 and 5, respectively.

### Two edges before the last leaf

It remains to handle $`j=2`$. If $`a,b`$ are both even, the center
$`c`$ can receive 0 already in $`H(a,b,0)`$. Put $`n=a+b+2`$ and $`a\ge b`$.
Give the centers $`n,n/2`$, respectively, with all leaves initially
at $`n`$. Their labels and lengths are both $`[1,n-1]\setminus\{n/2\}`$.
Transfer $`b`$ labels in pairs from $`[n/2+1,n-1]`$, which has at
least $`b`$ places and is closed under $`x\mapsto 3n/2-x`$. Append
two vertices in turn, each time increasing the maximum by one and
reflecting the labels so that the new tip receives 0. Finally put
the last leaf at the new maximum.

Otherwise assume $`b`$ odd. Use the path $`0,m,1`$ with

```math
A=m-1,\qquad B=m-2,\qquad S=(b+3)/2.
```

Give all leaves $`[2,m-3]\setminus\{S\}`$ initially to $`B`$.
Their lengths are $`[1,m-4]\setminus\{m-2-S\}`$. Move to $`A`$
the leaves whose lengths lie in $`[S,m-3-S]`$. There are
$`m-2-2S=a`$ of them. Each length increases by one, so the missing
length becomes $`S`$, as required.

## Lengthening the path

Suppose we have a solution with $`S=m-w`$. Delete that last leaf and
translate the remaining labels up by $`k`$. Put $`N=m+2k`$. We want
a new path starting at 0 and ending at the translated old 0, now $`k`$,
and we put one new leaf at $`N-w`$ adjacent to 0.

In the following rows, read the entries in positions $`1,3,5,\ldots`$
as written. Replace each entry $`i`$ in an even position by $`N-i`$.

```text
w  k   new path from 0 to k
1  3   0 0 2 2 1 4 3
1  5   0 0 2 2 1 4 4 3 3 6 5
1  7   0 0 2 2 1 4 4 3 3 6 6 5 5 8 7
2  5   0 0 1 3 3 4 4 1 2 7 5
```

The odd positions use $`[0,k]`$. The even positions before replacement
use $`[0,k-1]\setminus\{w\}`$ and $`k+w`$. Thus the path uses the
available outer places except the new leaf, and also the old hole
$`m-w+k=N-(k+w)`$.

The sums of consecutive entries as printed are

```math
([0,2k-1]\setminus\{w\})\cup\{2k+w\},
```

as one checks in each row. Subtracting from $`N`$ gives the new
lengths above $`m`$ except $`N-w`$, and also the old missing length
$`m-w`$. The leaf supplies $`N-w`$. This increases $`j`$ by $`2k`$
and keeps $`w`$.

Rows 0 and 3 of the short table have $`w=1`$. We can add 6, 10 or
14 to either index as often as we want. Every even integer at least
10 is a sum of these, since $`10,12,14`$ suffice as starts modulo 6.
This covers 6 and all even $`j\ge10`$, also 9 and all odd $`j\ge13`$.
For 11 add 10 to row 1, which has $`w=2`$. This completes the proof of
the penultimate vertex theorem. $`\square`$

## Putting the leaves back

If $`z`$ can receive 0 in $`K`$, use the [alternating path from the
new tip][zero]. The gaps along this path take simultaneous blocks
of any prescribed sizes and keep 0 at $`x_p`$.

For a core of diameter at most five the [exceptional vertices][vb]
through diameter four and [the diameter-five classification][d5]
leave only $`K=H(a,b,h)`$ with $`z=v_h`$, up to symmetry. The latter
uses the penultimate vertex theorem above. The same description
holds for the two-star family with no diameter bound, by the
[classification][full].

If there are no extra leaves, use [insertion on two stars and a
path][obstruction]. Otherwise let $`i`$ be the **first** position with
a positive count, starting at $`x_0`$. Through $`x_i`$ we have
$`H(a,b,h+i)`$. Put back just one leaf there. By the penultimate
vertex theorem we can label $`x_i`$ with 0. Apply the alternating
construction to the rest of the path and put back all outstanding
leaves, including any others at $`x_i`$. Again $`x_p`$ keeps 0, which
gives the exterior gap. $`\square`$

### What remains of a diameter

Take a smallest nongraceful tree. On any oriented diameter start at
one end and continue to the first vertex $`z`$ with a **nonleaf**
neighbor off the diameter. There is such a vertex, since otherwise
the tree is a caterpillar. Remove the part before $`z`$ and all leaves
off that part. We may also remove **any subset** of the off-path
leaves at $`z`$.

Every resulting core has diameter at least six and lies outside
the full family $`H(a,b,h)`$. No core can be a [double broom][db]
either. At [diameter six][d6] the result for complete trees also
excludes a central attachment
under the parity conditions there. None of the cores can
have a graceful labeling with 0 at $`z`$. Indeed the portion to put
back is exactly a path with leaves, starting at $`z`$. This
strengthens the [earlier
restriction][earlier], which stopped even at a branch consisting of a
single leaf.

### Any intervening run without side branches

Here is a quantitative version without a diameter restriction on
the core. With the same $`z`$ let $`r`$ be the **first** vertex on
the removed part going out from $`z`$ that carries a leaf, counting
the original diameter endpoint as a leaf of its parent. Do not
remove leaves at $`z`$ for this test. Let $`p`$ be the distance from
$`z`$ to $`r`$, and $`t\ge1`$ the number to put back at $`r`$,
excluding the continuation towards the original endpoint if that
continuation has length at least two.

For every $`h=1,\ldots,p`$, restore the first $`p-h`$ edges of this
bare path. In **every** graceful labeling of this smaller tree let
$`d`$ be the distance of its new attachment label from the nearer end.
Then $`d>0`$ and the following are necessary for a smallest
counterexample.

- For even $`h`$, either $`h<3d`$ or $`h=4d`$ with $`t=1`$ or
  $`d=1`$ in the equality case.
- For odd $`h`$, either $`h<3d+2`$ or $`(h,d)=(7,1)`$.

Indeed the [even][even] and [odd][odd] path constructions would
otherwise put 0 at $`r`$ after restoring its leaves, and the rest is
a caterpillar. The same argument applies to **any** bare run leading
out to such a vertex along the removed part. If $`r`$ is itself the
parent of the original endpoint, we have the [terminal
bounds][bounds], since we can dispense with the 0 at $`r`$.

For the strongest restriction using alternation, write
$`h=2u+1+e`$, $`e\in\{0,1\}`$. For $`u\ge1`$ the [exact test][rank]
for putting 0 at $`r`$ rules out

```math
2u-1\le 3^t\bigl(2(u+et-d)-1\bigr),
```

subject to the exceptional cases there and, when $`e=1`$, the
additional bound $`d\le2u-2`$. In particular an odd run of 29
edges ending at three available leaves forces $`d\ge14`$ in every
graceful labeling, however much of the caterpillar still follows.

## Checks and sources

[The script][script] reads both tables, tests the reflected pairs and
the exceptional assignments, and checks the longer paths and the
insertion at their tips.

```sh
uv run scripts/labeling-conjectures/check_caterpillars.py
```

1. Matthew C. Superdock, “The graceful tree conjecture: a class of
   graceful diameter-6 trees,” senior thesis, Princeton University
   (2013). [Transfers][transfer] and [the diameter-four theorem][diam]

[history]: graceful-histories.md
[full]: graceful-rotations.md#which-vertices-can-receive-zero
[db]: graceful-double-brooms.md
[d5]: graceful-pure-centers.md
[d6]: graceful-diameter-six.md#the-leaf-reduction
[gap]: graceful-gaps.md#which-gaps-work
[reduce]: graceful-gaps.md#a-reduction-to-leaves
[obstruction]: graceful-gaps.md#two-stars-and-a-path
[zero]: graceful-gaps.md#extending-from-label-zero
[vb]: graceful-gaps.md#the-exceptional-vertices
[earlier]: graceful-gaps.md#consequences
[even]: graceful-even-paths.md#an-even-path-with-leaves
[odd]: graceful-odd-paths.md#the-attachment
[bounds]: graceful-gap-paths.md#a-smallest-counterexample
[rank]: graceful-terminal-zero.md#a-criterion-for-continuing-the-path
[script]: ../scripts/labeling-conjectures/check_caterpillars.py
[transfer]: https://arxiv.org/pdf/1403.1564#page=23
[diam]: https://arxiv.org/pdf/1403.1564#page=28
