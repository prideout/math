# Even numbers of active grandchildren per group

- [The theorem](#the-theorem)
- [When the two passes fail](#when-the-two-passes-fail)
- [Four groups and a larger size](#four-groups-and-a-larger-size)
- [Triples of labels](#triples-of-labels)
- [Pairing the high indices](#pairing-the-high-indices)
- [The last residue classes](#the-last-residue-classes)
- [Checks and sources](#checks-and-sources)

## The theorem

Consider a tree of diameter six rooted at its center. Assume the
root and each of its children have odd numbers of children. Call
the children of a depth-one vertex a group. A group member is
active if it has at least one child. Its children are all leaves.
The other members of the group are called earlier leaves.

**Theorem.** If every group has an even number of active members,
the tree has a graceful labeling with 0 at the center. For a tree
of $`M`$ edges this uses the labels $`[0,M]`$ and the edge lengths
$`[1,M]`$, once each.

Zero is allowed as the number of active members. The numbers of
earlier leaves are arbitrary odd numbers. There is no restriction
on the positive child counts of active members. Together with the
[odd case][odd] this proves [Conjecture 6.1][thesis] whenever
the numbers of active members all have the same parity.

For example, the groups below have active sizes 2, 2, 0, with
the entries giving child counts.

```math
(2,4,0),\qquad (1,3,0),\qquad (0).
```

The [two passes][passes] alone fail. Instead, give the three
parents labels $`M,M-1,2`$. Give the first two pairs of active
members labels $`(3,M-3)`$ and $`(1,M-2)`$, respectively. Within
each pair the labels sum to the parent's label, so the lengths
are the two labels in the other order. The last level now passes
the parity test. The same idea will work for arbitrarily many
pairs, using Skolem and Langford sequences.

## When the two passes fail

Let $`n`$ be the number of groups. Of these, $`b`$ have positive
active sizes $`s_i=2q_i`$, and the rest have size zero. Write
$`m=\sum s_i`$. Mark an active member if its child count is odd,
and set $`p`$ equal to the parity of the number of marks.
We first apply the [two-pass test][test], with just parts B and D.

**Claim.** Failure for every order requires all the following.

1. Each group of positive size is homogeneous, with all its
   active members marked or all unmarked.
2. Every positive size is 2 modulo four.
3. $`b`$ is even and the number of marked groups is odd.

In fact a mixed group can only be a pair. With such a pair,
failure requires every $`q_i`$ odd and

```math
0=D_0=g_p(0)+g_p(m-1)=b+1+p\pmod2,\qquad
g_p(i)=\left\lfloor\frac{i+p}{2}\right\rfloor\bmod2.
```

If all pairs are mixed this contradicts $`p\equiv b`$. Otherwise
the mixed pairs can exchange places with homogeneous groups
and change the sum by one whenever the first $`b`$ positions
meet both colors. This holds for $`b\ge3`$, and also for
$`b=2`$ since then $`p=1`$.

Now assume homogeneity. Both marks must occur, so by the
[adjacent exchange][test] all $`q_i`$ have the same parity.
Here $`p=0`$. For even $`q_i`$ the contribution of each marked
group is zero by the formula there. For odd $`q_i`$ each marked
group contributes $`b+1`$ modulo two. This proves the claim.
In particular at least one group has no active members since
$`n`$ is odd.

## Four groups and a larger size

Suppose $`b\ge4`$ and some size is at least six. Choose four
groups including one such group, with an odd number marked.
Indeed, relative to the large group, choose three of the opposite
mark if possible. Otherwise there is just one of the opposite
mark and we use it with two of the same mark.

Put these four groups last in B. For the preceding groups use
the two passes, going out through them with $`s_i-1`$ active
members apiece, and back with one apiece. **Between** the two
crossings put all the active members of the four chosen groups.
The other slots are unchanged. The four groups start at an even
slot, since $`b-4`$ is even. As their sizes are even, shifting
the start by an even number never changes the color sum of any
whole group.

Number them locally $`0,1,2,3`$, putting the large group first.
In the [row convention][slots] take the high and low lists

```math
H=(0,1,2,0,0,3),\qquad L=(2,1,0,3,0,0).
```

The child positions $`2i-H_i,2j+1+L_j`$ from index zero give
the following parents in slot order.

```text
0 1 2 2 1 0 0 3 0 0 3 0
```

Each group now has even sum of $`g_0`$. The width is zero,
so the return through the preceding groups starts at exactly
the right place. Use the [cuts for inserting pairs][cut]
$`(j,j,0)`$ for $`j=0,1,2,3`$. The first $`j`$ high rows occupy
the first $`j`$ slots, and the two inserted slots are $`j,j+1`$.
Apply later cuts first. Four children at a time preserve each
old color and add two slots of each color. This gives arbitrary
sizes 2 modulo four with the first at least six.

Each marked group previously contributed one. Changing an odd
number of such contributions corrects the parity, so the
[last level theorem][last] finishes the construction.

## Triples of labels

For the other cases we use positions in the list

```math
H_0,Y_1,H_1,Y_2,H_2,\ldots,\qquad
H_i=M-i,\quad Y_i=i.
```

Place **all** group parents and active members in the first
$`n+m`$ positions. Partition the labels into parents and pairs
of active members, each pair summing to its parent's label.
Every used length equals one of the used labels, with no repeats.
Equivalently we start with a star and [transfer pairs][move].

All positions now have positive demands for leaves. Both remaining
intervals are $`[K+1,M-K-1]`$ with $`K=(n+m-1)/2`$. These
positions are exactly the parent order of the last level theorem.
Total demand is odd, since all earlier counts are odd, and the
other counts are homogeneous within groups of even active size.
Thus the color $`g_1`$ of either $`H_i`$ or $`Y_i`$ is $`i\bmod2`$.
All positions together have even color sum. It suffices for the
**unmarked active members** to have even color sum.

For $`b=2`$, use parents $`H_0,H_1`$ for the unmarked and marked
groups respectively. If their sizes are $`2q,2r`$, take

```math
\begin{array}{ccl}
H_0 & (Y_i,H_i) & r+2\le i\le r+q+1, \\[2pt]
H_1 & (Y_i,H_{i+1}) & 1\le i\le r.
\end{array}
```

Use $`Y_{r+1}`$ and all remaining positions for groups with no
active members. Each unmarked pair has even color sum.

It remains to treat sizes all equal to two. Use the first
$`3b+1`$ positions, leaving any further positions for groups
with no active members. We want $`b`$ triples of a parent and
two active members, leaving one further parent alone. We will
use both of the following forms.

| Parent | Active pair | Condition |
|---|---|---|
| $`H_i`$ | $`H_j,Y_{j-i}`$ | $`0\le i<j`$ |
| $`Y_z`$ | $`Y_x,Y_y`$ | $`x+y=z`$ |

In each triple the pair's color sum is the parent's color.
It suffices that the $`b`$ parents meet both colors. Indeed we
have both marked and unmarked groups. We can exchange two of
opposite marks assigned to different colors, changing the sum
by one.

## Pairing the high indices

Write $`b=4l`$ or $`4l+2`$, and put $`k=3b/2`$. Pair indices
from $`[0,k]`$ for the high parents and their high children.
A pair $`(i,j)`$ uses low index $`j-i`$. We must partition
the remaining low indices into triples with one index the sum
of the others, possibly leaving one unused index.

A Skolem sequence of order $`l`$ pairs positions $`1,\ldots,2l`$
with differences $`1,\ldots,l`$, once each. A hooked sequence
replaces the last position by $`2l+1`$. Use an ordinary sequence
for $`l\equiv0,1\pmod4`$ and a hooked one otherwise
[1, Theorem 2.6][sk]. From each pair $`x<y`$ obtain the triple

```math
(y-x,\ l+x,\ l+y).
```

These triples partition $`[1,3l]`$, with $`3l`$ replaced by
$`3l+1`$ in the hooked case.

**Case $`b=4l+2`$.** Pair $`i,k-i`$ for $`0\le i\le3l+1`$.
The differences are all the odd indices. The remaining low
indices divided by two are $`[1,3l+1]`$. Use the triples above
multiplied by two. This leaves one low index. The high parents
include 0 and 1.

**Case $`b=4l`$, ordinary sequence.** Leave $`H_0`$ alone.
Pair $`i,k+1-i`$ for $`1\le i\le3l`$. Again the differences
are all the odd indices. Use the ordinary triples multiplied by
two for all the remaining low indices. The high parents include
1 and 2.

## The last residue classes

Let $`b=4l`$ with $`l\equiv2,3\pmod4`$. We need a different
hook. Use a hooked Langford sequence of defect 2 and length
$`l-1`$ [1, Theorem 2.17][lf]. It pairs the positions

```math
[1,2l-3]\cup\{2l-1\}
```

with differences $`2,\ldots,l`$. Indeed $`l-1`$ is 1 or 2
modulo four and $`(l-1)(l-4)+2\ge0`$. The same triple formula
multiplied by two now covers all the even low indices except
$`2,k-4,k`$. Add the single low triple

```math
(2,k-3,k-1).
```

The high pairs therefore need differences $`k,k-4`$ and all
positive odds through $`k-5`$. Use

```math
\begin{array}{ll}
(0,k),\ (1,k-3),\ (4l,k-1), & \\[2pt]
(2i+1,k-2i),\ (2i,k-3-2i) & 1\le i<l, \\[2pt]
(i,k-3-i) & 2l\le i\le3l-2.
\end{array}
```

The second row gives the odds from $`k-5`$ down to $`2l+1`$,
the third those from $`2l-3`$ down to 1. The pair starting at
$`4l`$ supplies $`2l-1`$. The indices used are precisely
$`[0,k]`$ except $`4l-2`$, whose high label is the remaining
parent. Again the high parents include 0 and 1. This finishes
the proof. $`\square`$

## Checks and sources

```sh
uv run scripts/labeling-conjectures/check_even_active.py
```

The [script][code] implements the pair sequences with four
reversed intervals and a few isolated pairs. It checks the
intervals, the triples and the row insertions, and reconstructs
the rooted tree from each sample labeling.

1. Nevena Francetić and Eric Mendelsohn, [A survey of Skolem-type
   sequences and Rosa's use of them](https://doi.org/10.2478/s12175-008-0110-3),
   *Mathematica Slovaca* 59 (2009), 39–76.

[odd]: graceful-odd-active.md
[thesis]: https://arxiv.org/pdf/1403.1564#page=86
[passes]: graceful-early-leaves.md
[test]: graceful-early-leaves.md#orders-in-the-even-groups
[slots]: graceful-levels.md#labels-across-levels
[cut]: graceful-slot-residues.md#three-insertion-identities
[last]: graceful-slot-terminal.md
[move]: graceful-branch-transfer.md#a-polynomial-proof
[sk]: https://d-nb.info/1373457430/34#page=4
[lf]: https://d-nb.info/1373457430/34#page=6
[code]: ../scripts/labeling-conjectures/check_even_active.py
