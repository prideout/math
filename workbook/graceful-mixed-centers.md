# A mixed center in a tree of diameter five

- [The theorem](#the-theorem)
- [Giving one leaf its label early](#giving-one-leaf-its-label-early)
- [The last interval](#the-last-interval)
- [One even arm on each side](#one-even-arm-on-each-side)
- [How to check the cases](#how-to-check-the-cases)
- [Four more arms](#four-more-arms)
- [The short placements](#the-short-placements)
- [Deleting an arm](#deleting-an-arm)
- [Verification](#verification)

## The theorem

Let $`A,B`$ be the centers of a tree of diameter five. Call a star
attached by its center to $`A`$ or $`B`$ an **arm**. Its size is
its positive number of leaves. The neighbors of either center other
than the opposite center are arm parents and direct leaves. A center
is *mixed* if it has both an odd arm and an even arm.

**Theorem.** If at least one center is mixed, either center can
receive 0 in a graceful labeling. So can any direct leaf. The tree
is **0-rotatable** in either of the following situations.

1. Both centers are mixed.
2. One center has at least two odd arms and two even arms.

Here a graceful labeling of a tree with $`m`$ edges uses vertex
labels $`[0,m]`$ and absolute edge differences $`[1,m]`$, each once.
A tree is 0-rotatable if each vertex can receive 0, with the labeling
allowed to depend on the vertex. The direct leaf counts are arbitrary.

This extends the [two-sided construction][both]. The
[pure cases](graceful-pure-centers.md) complete the classification
through diameter five. We use two facts
about the [last level][last]. It is enough to check a single parity
when the remaining parents occupy consecutive slots, and we can
start these slots **one place earlier** than usual. We give a
finite proof with [checkable rows][script]. Two insertions handle
unbounded parameters, one for leaves of any one star, the other for
the number of stars.

## Giving one leaf its label early

Aim for $`A=0`$. Remove its direct leaves, which can be restored at
successive new maxima. In the remaining tree write

```math
M=m-c,\qquad Y_i=i,\qquad H_i=M-i.
```

Put $`B=H_0`$ and use $`c=0`$ or 1. When $`c=1`$, put an arm of
$`A`$ at $`H_{-1}`$. For $`i=1,\ldots,k`$ use the pair $`H_i,Y_i`$
for two arms at the same center, freely chosen for each pair. This
uses lengths $`i,M-i`$. We permit one of the following changes
when $`k\ge2`$.

- In case `Y`, make $`Y_1`$ a leaf of $`Y_2`$ and put $`H_1`$ at
  $`A`$ as an arm parent.
- In case `H`, make $`H_1`$ a leaf of $`H_2`$ and put $`Y_1`$ at
  $`B`$ as an arm parent.

These also use lengths $`1,M-1`$. Set $`e=1`$ if we made a change,
$`e=0`$ otherwise. Finally allow $`x`$ further arms of $`B`$ at
$`Y_{k+1},\ldots,Y_{k+x}`$ or $`y`$ further arms of $`A`$ at
$`H_{k+1},\ldots,H_{k+y}`$, with $`xy=0`$. All these use large
lengths. The total number of arms is $`n=c+2k+x+y-e`$. The unused
labels and unused lengths are respectively

```math
[a,b]=[k+x+1,M-k-y-1],\qquad [l,h]=[k+1,M-k-x-y-1].
```

The following are all the layouts needed. The last digit $`t`$ of
a layout determines the end at which to start numbering vacant labels.

```text
change       (c,x,y,t)
none         0101   0010   0000   1101   1100   1000   0020   0201
Y            0200   0100   0301
H            0030
```

## The last interval

Number the $`N`$ vacant labels in order $`a,b,a+1,b-1,\ldots`$ for
$`t=0`$ and $`b,a,b-1,a+1,\ldots`$ for $`t=1`$. Number parents by

```math
j(H_i)=2(i-y)-t,\qquad j(Y_i)=2(i-x)+t-1.
```

Include $`H_0`$ if $`B`$ has direct leaves. Let $`d_j`$ be the
required number of leaves there or on the given arm, subtracting
any leaf already used in the first pair. These numbers may include
a zero. Parent slots can be negative.

Use lists $`P,Q`$ of parent slots for high and low lengths.
Subtraction gives these **child slots**, numbering from zero.

```math
z=2i-P_i\quad\text{for length }h-i,\qquad
z=2i+1+Q_i\quad\text{for length }l+i.
```

It suffices that the parent counts are right and the child slots
are exactly $`[0,N)`$. As in the [four-residue proof][moves], we
may first use a short prefix whose own child slots form the initial
interval of the same size. Its width is $`w=|P|-|Q|`$. Subtract
$`w`$ from every remaining parent slot when solving the rest, since
the two child formulas then translate by $`|P|+|Q|`$.

Suppose the remaining positive counts $`b_j`$ occupy consecutive
slots beginning at $`q=w`$ or $`w-1`$. Write $`R=\sum b_j`$.
A sufficient test is

```math
\sum_j b_j\left\lfloor\frac{j-w+(R\bmod2)}2\right\rfloor
   \equiv0\pmod2.
```

For $`q=w`$ this is the [last level theorem][last], used for its
two lists. For $`q=w-1`$ we need local positions starting at
$`-1`$. Shift them up by one and add one request at 0. The test
for the new list is equivalent. For odd $`R`$ the weights are
unchanged, and for even $`R`$ they all increase by one. The new
request has weight zero. The first high row must use parent 0
since its child slot is nonnegative. There is such a row since
low rows alone would miss child 0. Delete this high row and
subtract one from all remaining parents. Each remaining child
slot drops by one. This proves the extension.

## One even arm on each side

Take one even arm at $`A`$, four odd arms and one even arm at
$`B`$, with no direct leaves. Use `Y 0301`, so $`k=2`$.
The only arm at $`A`$ is at $`H_1`$. In increasing slot order we have

```text
position     -2    0    1    2    3    4
parent       Y2   Y3   H1   Y4   H2   Y5
```

If one of the odd arms has size 1, use it at $`Y_2`$. Its sole
leaf is $`Y_1`$. Put the even arm of $`B`$ at $`Y_4`$. The remaining
slots start at 0. Their total count is odd and the positions of
odd weight, 1 and 2, both have even counts. This passes the test.

If all four odd arms have size at least 3, put the even arm of
$`B`$ at $`Y_2`$. Now use

```math
P=(0,1,-2,3,4),\qquad Q=(1,2).
```

Their child slots are $`0,1,6,3,4`$ and $`2,5`$. At positions
$`-2,0,1,2`$ we have used $`1,1,2,1`$ requests, respectively, in
addition to the early leaf. This leaves even numbers there.
Insert those pairs as described below. The two remaining positions
3 and 4 have positive even counts and the width is 3.

## How to check the cases

Record the numbers of odd and even arms at $`A`$, then at $`B`$,
as a four-tuple. Let $`s=0,1,2`$ denote no direct leaves at $`B`$,
an odd number, or a positive even number. Use the following lower
bounds for arm sizes.

- An even arm has size at least 2.
- For $`s>0`$ use 1 for every odd arm.
- For $`s=0`$ record separately for each center with odd arms whether
  there is an arm of size 1. Use 1 if there is and 3 otherwise.
  In the former case we may require **one** of its odd arms to be
  exactly 1.

For the direct leaves use the lower bound $`s`$. Any increase over
a lower bound is by pairs.

The [table `ROWS`][script] has 17 entries $`(q,P,Q,\text{cuts})`$.
For each one check the child interval and $`w-q\in\{0,1\}`$.
A cut $`(j,r,f)`$ permits inserting $`j`$ once after the first
$`r`$ high entries and once after the first $`f`$ low entries. To
verify it let $`U`$ be the multiset of child slots in those two
prefixes. Check the multiset identity

```math
U+[2r-j]+[2f+1+j]=[0]+[1]+(U+2).
```

Here brackets denote singletons. Each suffix child increases by two.
The identity therefore enlarges the interval by two. Apply cuts
in reverse order, with both cut coordinates nonincreasing, so that
their checked prefixes stay unchanged. This also permits any number
of repetitions. For the example the cuts in forward order are

```math
(0,0,0),\quad(1,1,0),\quad(-2,1,1),\quad(2,5,1).
```

For clarity, here is the whole finite test for one choice of $`n`$,
$`s`$ and the size-1 information. Try the 12 layouts above and the
17 rows. Discard an impossible value of $`k`$ or a missing parent
used by the row. Require every position from $`q`$ through the last
to be present. At each position subtract the early leaf and the
occurrences in the row from the lower bound.

- Below $`q`$ require an even nonnegative remainder at a cut.
  Without a cut require an arm of size exactly 1, used up. Use
  this option at most once in the entire layout.
- At or above $`q`$ require a strictly positive remainder.
  No cut is needed here. Apply the parity test above to these
  remainders. The extra pairs do not affect the test.

Only the choices of arm owners and parities remain. Here is a small
recurrence to reproduce the check without listing trees. Start
with the zero four-tuple and the contribution of $`B`$ to the test.
Track the sums modulo two for **both** possible parities of $`R`$.
Process each prescribed single arm and each pair in turn. For a
pair try both centers, and for each arm try both parities. Discard
choices failing the local tests. Add their arm counts to the
four-tuple and add their contributions to the two sums. Retain one
witness per resulting state. At the end $`R`$ has the parity of
the total number of odd arms plus $`s`$ minus $`e+|P|+|Q|`$.
Keep the four-tuple if the corresponding sum is even.

The [checker][script] finds every required four-tuple in the finite
range below, allowing also the 24 [short placements][short]. It
checks the multiset identities separately. The interval argument
makes this a finite verification for arbitrary sizes of all arms.

## Four more arms

We can add four arms, all of one parity and at one center, by
inserting two new pairs just before the final $`x`$ or $`y`$ arms.
Increase $`k`$ by two. Each old final arm moves by four slots.
Both new pairs and all shifted arms must lie in the part handled
by the last interval. For this, when $`n\ge11`$, the finite test
also requires that

```math
\min\{j(H_{k+1}),j(Y_{k+1})\}
```

be at least $`q`$ and strictly above all slots used by the prefix,
cuts or early leaf. The condition only improves on repetition.

The positions for each of the two types $`H,Y`$ continue at spacing
two, so the tail stays consecutive. A shifted arm keeps its weight
modulo two. The two new $`H`$ slots differ by two, as do the two
new $`Y`$ slots, giving exactly two odd weights in all. Thus adding
the four arms keeps the test valid. An arm required to have size
1 stays in the original part.

For $`n\ge15`$ subtract four from any coordinate at least five.
Choose the arms retained so that a size-1 arm on that side, if
present, is retained. This preserves the positive coordinates,
the mixed center and the recorded information. Stop when
$`n\le14`$ or all four coordinates are at most four. The latter
implies $`n\le16`$. If any subtraction was made the final $`n`$
is at least 11, so the growth condition applies. This proves that
the finite range suffices.

## The short placements

For a few small configurations we specify the entire lists. No
growth condition is needed. Here is how to read the [data][short].
The first block gives $`s`$, the four-tuple, $`c`$, the number
$`p`$ of low lengths already used and the starting end $`t`$.
Use $`H_{-c},\ldots,H_{-1}`$ for arms of $`A`$. The next two
blocks give the parents of $`Y_1,\ldots,Y_r`$ and
$`H_1,\ldots,H_f`$, respectively. An `A` or `B` marks an arm.
A rank such as `H2` marks an early leaf of that arm. The entry
`b` marks an early direct leaf of $`B`$.

Check that the used lengths are $`[1,p]`$ and
$`[M-r-f+p,m]`$, including $`AB`$. The unused labels begin at
$`r+1`$ and end at $`M-f-1`$. Hence the same slot formulas work
with $`x=r-p`$ and $`y=f-p`$, allowing signs. These endpoint
relations only involve small ranks. Increasing the total sizes
just increases $`M`$ and every high label and high length equally.
The remaining blocks give $`P,Q`$ and the cuts. Check the parent
counts, the child interval and a cut at every parent, including
any with zero residual count. This proves the result at $`A`$.
Exchange the names of the centers for $`B`$.

## Deleting an arm

Putting back direct leaves at a center labeled 0 uses successive
new maxima. Complementing the labels puts 0 at the last such leaf.

To prescribe 0 in an arm at $`A`$, remove that whole arm. If
there are still arms on each side and at least one mixed center,
put 0 at $`A`$. Restore the arm parent at the new maximum and
complement. Now the arm parent has 0. Restore its leaves and
complement once more if a specified leaf should receive 0.

Under either rotatability hypothesis a mixed center survives the
deletion. If an entire side loses all arms, the other side had
at least two arms of each parity. The smaller tree has diameter
four and its center has at least four nonleaf neighbors. Thus
the [diameter-four classification][zero] allows 0 at any vertex.
This completes the proof. $`\square`$

For the [leaf reduction][red] we can therefore put back a
[caterpillar][cat] at any vertex in the two rotatable cases.
More particularly, at an arm parent or a leaf of an arm it
suffices to have a mixed center **after removing just that arm**
and still have arms on both sides.

## Verification

```sh
uv run scripts/labeling-conjectures/check_mixed_centers.py
```

The script verifies the 24 short rows and the 13,250 remaining
combinations of counts and flags. For each it reconstructs the
labels and lengths at the lower bounds and after adding pairs.
It also checks the four-arm extension on representatives of the
layout and prefix combinations used for growth.

[both]: graceful-diameter-five.md
[last]: graceful-slot-terminal.md
[moves]: graceful-slot-residues.md#three-insertion-identities
[script]: ../scripts/labeling-conjectures/check_mixed_centers.py
[short]: ../scripts/labeling-conjectures/mixed_centers.txt
[zero]: labeling-conjectures.md#zero-at-a-chosen-vertex
[red]: graceful-gaps.md#a-reduction-to-leaves
[cat]: graceful-caterpillars.md#stripping-a-caterpillar
