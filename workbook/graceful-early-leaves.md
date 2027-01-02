# Earlier leaves at diameter six

- [A partial result on Conjecture 6.1](#a-partial-result-on-conjecture-61)
- [The two passes](#the-two-passes)
- [Orders in the odd groups](#orders-in-the-odd-groups)
- [Orders in the even groups](#orders-in-the-even-groups)
- [The example in the conjecture](#the-example-in-the-conjecture)
- [Checks and sources](#checks-and-sources)

## A partial result on Conjecture 6.1

Root a tree of diameter six at its center. Suppose that the
root and **each of its children** have odd numbers of children.
A group consists of the children of one depth-one vertex.
A group member can be a leaf, which we call an earlier leaf,
or have a positive number of leaf children, in which case we
call it active. Mark the active members with odd child counts.

[Conjecture 6.1][thesis] asks for a graceful labeling with 0 at
the root. Thus if there are $`M`$ edges, we want vertex labels
$`[0,M]`$ and edge lengths $`[1,M]`$, both without repetitions.
The [complete case][odd] requires every group member to be active.
Here the number of earlier leaves in a group can be arbitrarily
large. The general case remains open.

**Theorem.** Any of the following suffices.

1. All active members have the same mark.
2. One group has at least three active members and both marks.
3. Among the groups with an odd number of active members, at least
   three have earlier leaves and both marks occur on their active
   members. The same holds with at least three such groups without
   earlier leaves.
4. Two groups have positive even numbers of active members,
   different modulo four. All active members of one are marked,
   all active members of the other unmarked.

Here "both marks" means marked and unmarked. The proof gives an
exact test for a particular construction, including for pairs of
active members with different marks. We also give a construction
for the [example in the conjecture][example] where the test fails.
A [separate argument](graceful-odd-active.md) covers the case
of **odd numbers of active members in every group**, including
[one](graceful-one-group.md) or [two](graceful-two-groups.md)
groups without earlier leaves. There is no condition on the
positive counts of leaf children in that result. We also have
the [even case](graceful-even-active.md), allowing any number
of groups consisting solely of earlier leaves. A [further
argument](graceful-inactive-groups.md) handles such groups
alongside odd active sizes.

For mixtures of both parities of positive active sizes, a
[gap in the first pass](graceful-middle-gap.md) and a
[single-member construction](graceful-single-active.md)
handle [unmarked odd groups](graceful-unmarked.md) when
the even groups have uniform marks. The [mixed-pair
argument](graceful-mixed-pairs.md) removes this last condition.
Thus any remaining counterexample must have both a positive
even active size and a marked member in a group of odd active
size. If a B group has both marks, all B groups must be
mixed pairs and some C group must have a mark.

A [second construction](graceful-penultimate.md) moves a final
singleton past one or two earlier leaves. This works whenever
just one group contains both active members and earlier leaves,
provided it has at least two earlier leaves and one active member
with just one child.

For comparison [2, Theorem 4(b)] permits at most one earlier leaf
in each group and asks for an even positive count in that group.
Part (e) handles odd counts at all internal vertices. For any of
the cases here, once we have 0 at the root, we can also give the
root any number of direct leaves or [attach a caterpillar][add].

## The two passes

Order the groups in the four parts shown, with arbitrary order
within a part. The letters stand for lists of groups. In this
section even and odd refer to the number $`s_i`$ of **active**
members of group $`i`$.

| Part | Active | Earlier leaves |
|---|---|---|
| A | Odd | None |
| C | Odd | Positive even |
| B | Positive even | Odd |
| D | None | Odd |

Use the [ordinary interval rule][rule]. Give the root 0 and its
$`n`$ children in this order the first $`n`$ labels of

```math
M,1,M-1,2,\ldots.
```

The first pass assigns the next $`m=\sum_i s_i`$ labels to
active members. The second assigns the next labels to earlier
leaves. Here is a walk giving both passes.

Number the groups from 0. Start a cursor at 0. A forward step
at cursor $`i`$ uses group $`i`$ and advances to $`i+1`$. A
backward step there uses group $`i-1`$ and retreats to $`i-1`$.
Each step uses the next label. Indeed in the two lists a forward
step appends the current cursor to the high list and a backward
step appends the cursor minus one to the low list. If there have
been $`a,b`$ high and low rows respectively, the cursor is $`a-b`$.
The two child formulas are $`2a-(a-b)`$ and $`2b+1+(a-b-1)`$.
Both give $`a+b`$ as required.

1. For each group of A, then C, use its active count to cross
   forward, alternating steps in that group and ending forward.
   For each group of B do the same with $`s_i-1`$. Go back
   through B in reverse order, one step per group.
2. Go back through C in reverse order, one step per group. For
   each group of C in forward order use all its remaining earlier
   leaves to cross forward. Finally cross B and D in order using
   all their earlier leaves.

The cursor ends at $`n`$. Thus after both passes the level of
grandchildren satisfies the interval rule. The active members
occupy an initial interval $`[0,m)`$ of its positions. In the
last step we can ignore the unused parents after this interval.
The first free length is half the total number of grandchildren
rounded up, which exceeds $`\lfloor m/2\rfloor`$.

Let $`p`$ be the number of **last-level** leaves modulo two.
By the [last level theorem][last] success is equivalent to an
even sum over the marked members of the color

```math
g(i)=\left\lfloor\frac{i+p}{2}\right\rfloor\bmod2.
```

If all are unmarked this is automatic. If all are marked,
$`p=m\bmod2`$, and the sum on the entire prefix is again even.
A mixed group with at least three active members has at least
three consecutive active positions in the first pass. These
meet both colors, so exchange siblings to set the bit either way.
This proves the first two assertions.

## Orders in the odd groups

In A and C each group gives one block of odd length. Assume the
previous tests did not apply. Within either part containing both
marks and at least three groups, choose blocks of opposite marks
and a third block. The [three-block argument][three] changes the
color sum without affecting any other part. This proves the third
assertion. If there are just two groups, try them both ways.

## Orders in the even groups

Let $`r`$ be the length of the A and C portion together. Number
the groups in B locally starting from zero. Put
$`s_i=2q_i`$, $`d_i=(q_i-1)\bmod2`$ and

```math
D_0=g(r)+g(m-1)\quad\text{in }\mathbb F_2.
```

In B each group has $`2q_i-1`$ consecutive positions starting
at $`x_i=r+i+2\sum_{j<i}(q_j-1)`$, and one more position at
$`y_i=m-1-i`$. Since $`r,m`$ have the same parity,
$`g(r+i)+g(m-1-i)=D_0`$ for every $`i`$. Counting the consecutive
block modulo four as in the [parity polynomial][poly], the
contribution if every member is marked is

```math
D_0+\sum_{j<i}d_j+d_i(1+p+r+i).
```

Suppose first that each B group has just one mark. Let $`a_i`$
be 1 for a marked group, 0 for an unmarked one. Multiply the
displayed contributions by $`a_i`$ and add. Exchanging adjacent
groups of types $`(a,d),(b,e)`$ changes the sum by

```math
(a+b)(d+e).
```

This proves assertion 4 by putting the two groups next to each
other. If there is no such pair the adjacent exchanges prove
that the sum is fixed.

It remains to consider mixed pairs in B. They have $`q_i=1`$.
Even in their presence the exchange for assertion 4 leaves the
positions of the other groups unchanged. For a mixed pair, put it
first in B if $`D_0=1`$. Otherwise put it second after a group with
$`d_j=1`$ if there is one. Either way its two positions have different
colors and a sibling exchange works.

In the remaining case $`D_0=0`$ and all $`d_i=0`$. Groups with
one mark contribute zero. A mixed pair in position $`i`$ contributes
$`g(r+i)`$ regardless of sibling order. Thus we can vary the sum
exactly when both kinds of group occur and the B indices meet both
colors in this shifted coloring. It suffices to check the first
three indices or all if fewer.

This exhausts the freedom in the two passes. If the sum cannot
be changed, any single order decides success. It suffices to
try a constant number of orders, each taking linear time before
the final placement. $`\square`$

## The example in the conjecture

The example in [1, p. 80][thesis] has the following three groups,
where 0 denotes an earlier leaf, `o` a positive odd count and
`e` a positive even count.

```text
(o, 0, 0)     (o, 0, 0)     (e)
```

We may replace each pair of zeros by **any positive even number**
of zeros, independently. In the two passes we must put the final
group first. The odd counts are now in positions 1 and 2 with
$`p=0`$, giving sum one. This is an obstruction to the two passes.

**Proposition.** All these trees admit 0 at the center. In fact
let the three active counts be $`b,c,a`$ and give the first two
groups $`t,s`$ earlier leaves respectively. Allow arbitrary positive
values of all five parameters. It suffices for the list

```math
(b,a,s,t,c)
```

to pass the last level test with its own total.

**Proof.** Instead of labeling one level at a time, label all
internal vertices together. Write $`H_i=M-i`$, $`Y_i=i`$.
Here are the paths from 0 to the three active members.

| Path | Lengths |
|---|---|
| $`0,Y_2,H_1`$ | $`Y_2,H_3`$ |
| $`0,H_2,H_3`$ | $`H_2,Y_1`$ |
| $`0,H_0,Y_1`$ | $`H_0,H_1`$ |

Both unused intervals are $`[3,M-4]`$. The five parents of leaves
in the [last level convention][last] are exactly

```math
H_1,\ Y_1,\ H_2,\ Y_2,\ H_3.
```

Their counts are the stated list. When $`b,c`$ are odd and
$`a,s,t`$ even the two odd counts are at 0 and 4, both uncolored.
This proves the assertion. $`\square`$

## Checks and sources

```sh
uv run scripts/labeling-conjectures/check_early_leaves.py
```

The [script][code] builds the two passes and checks the order
criterion against direct permutations of short lists. The
function `three` uses the separate construction.

1. Matthew C. Superdock, [The graceful tree conjecture: a class of
   graceful diameter-6 trees][thesis], senior thesis, Princeton
   University (2013), Conjecture 6.1.
2. Matt Superdock, [New graceful diameter-6 trees by transfers,
   Theorem 4][super], arXiv:1402.6570 (2014).

[thesis]: https://arxiv.org/pdf/1403.1564#page=86
[super]: https://arxiv.org/pdf/1402.6570#page=5
[example]: #the-example-in-the-conjecture
[rule]: graceful-levels.md#labels-across-levels
[odd]: graceful-odd-levels.md
[add]: graceful-caterpillars.md#stripping-a-caterpillar
[last]: graceful-slot-terminal.md
[three]: graceful-odd-levels.md#three-odd-blocks
[poly]: graceful-odd-levels.md#a-parity-polynomial
[code]: ../scripts/labeling-conjectures/check_early_leaves.py
