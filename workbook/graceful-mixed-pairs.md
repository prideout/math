# Mixed pairs and groups of odd active size

- [A case of Conjecture 6.1](#a-case-of-conjecture-61)
- [Why only pairs remain](#why-only-pairs-remain)
- [The parity calculation](#the-parity-calculation)
- [A pair with one earlier leaf](#a-pair-with-one-earlier-leaf)
- [The case of two active blocks](#the-case-of-two-active-blocks)
- [Pairs with more earlier leaves](#pairs-with-more-earlier-leaves)
- [Verification and scope](#verification-and-scope)

## A case of Conjecture 6.1

Root a diameter-six tree at its center. Assume that the root
and its children have odd numbers of children. A group is
the set of children of a depth-one vertex. A member of a
group is either an earlier leaf or active with a positive
number of children, all leaves. Mark it in the latter case
if that number is odd.

**Theorem.** Suppose every group of odd active size has only
unmarked active members. Then the tree has a graceful labeling
with 0 at the center. There is **no restriction** on the marks
in the groups of even active size.

For example the following three groups qualify. The entries
are the numbers of children of the members.

```math
(2,0,0),\qquad (1,4,0),\qquad (6,3,0,0,0).
```

This proves a case of [Conjecture 6.1][thesis] with a mixture
of odd and positive even active sizes. We have already handled
the case in which each group of even active size has [uniform
marks][uniform]. Here we prove a complementary assertion.

**Mixed-pair assertion.** Suppose some group of positive even
active size has both marked and unmarked active members. It
suffices that only unmarked active members occur in each group
of odd active size **with earlier leaves**. Groups without
earlier leaves have no restriction on their marks.

## Why only pairs remain

Use the [two passes][passes], with groups of types A, C, B, D.

| Type | Active size | Earlier leaves |
|---|---|---|
| A | Odd | None |
| C | Odd | Positive even |
| B | Positive even | Odd |
| D | Zero | Odd |

Suppose the two passes fail for every order. Any mixed group
must be a B pair. In fact **every B group must be a mixed
pair**. Write $`b`$ for the number of B groups, $`R`$ for the
total active size in A and C and $`p`$ for the number of marks
modulo two. Put $`g_p(i)=\lfloor(i+p)/2\rfloor\bmod2`$.

By the [order test][exchange] each B size must be 2 modulo
four, and the two positions of a mixed pair have the same
color. Thus $`b+1+R+p`$ is even. If both mixed and uniform
B groups occur, the first $`b`$ positions from $`R`$ must have
just one color. This forces $`b=2`$ and $`R+p`$ even, contrary
to the preceding equality. This argument does not require
any assumption about C.

Put the marked A groups first. Their active counts are odd.
These positions may be removed when checking or constructing
the final placement. At each position with count $`2h+1`$
take $`h+1`$ high and $`h`$ low rows at the cursor, advancing
one. This preserves the parity test on the remaining positions.
For example deleting one odd count changes the color of the
remaining positions by a constant which is zero if the original
total is even, and if it is odd the remaining number of marks
is even.

Under the hypothesis on C the other A and C groups now give
a run of $`x`$ unmarked active members. We have $`x`$ odd, by
$`b+1+R+p\equiv0`$ with all B pairs mixed. Write $`E`$ for a
positive even count and $`O`$ for a positive odd count.

## The parity calculation

In the original order after deleting the marked prefix, each
B pair has its two positions equally colored. Thus the test
sums the colors at $`x,\ldots,x+b-1`$, using $`p=b\bmod2`$
in these coordinates. Summing four consecutive colors gives
zero modulo two. Failure leaves only these possibilities.

| $`x\bmod4`$ | $`b\bmod4`$ |
|---|---|
| 1 | 1 or 2 |
| 3 | 2 or 3 |

Choose a B pair X. Count one of its earlier leaves as active
for the two passes. This puts X in A or C and gives its block
one zero. The other $`b-1`$ pairs are still equally colored
within each pair, since the initial length increased by three
and the number of pairs decreased by one. Their contribution
is therefore

```math
\sum_{i=0}^{b-2}g_p(x+3+i).
```

This sum is 0 for the first row of the table and 1 for the
second. The following orders give exactly that color to the
marked position in X, so the total test passes. We also need
a construction across the zero.

## A pair with one earlier leaf

If possible choose X with just one earlier leaf and put it
immediately after the initial marked A groups. Follow it by
the $`x`$ even counts and the other B pairs. In the remaining
pairs put the even count on the outward traversal.

- For $`x\equiv3\pmod4`$ take X in order $`E,0,O`$. The
  marked position 2 has color 1. The [gap lemma][gap] for
  one even count applies since the second count after the
  gap is even.
- For $`x\equiv1\pmod4`$ take $`O,E,0`$. Position 0 has
  color 0. Remove the first odd count as before. The same
  gap lemma applies if $`x\ge5`$ or if another B pair follows,
  since the second count after the gap is even.

## The case of two active blocks

This leaves $`x=b=1`$ with just one earlier leaf at X. Let
Y contain the single unmarked member in the A and C portion.

If Y is in C, instead count one of **its** earlier leaves as
active. This puts Y in B after X. Use the two pairs in order
X, Y on the way out and Y, X on the way back. The counts are
$`E,0,E,O`$. This passes and the gap lemma applies.

If Y is in A and a marked A group is present, there are just
two A groups by the order test. Put X first as $`O,E,0`$,
then Y and then the marked A group. Its size $`s`$ is 1 modulo
four. Indeed, in the original two passes exchanging the two A
groups leaves the B positions unchanged and moves the one
unmarked A member from 0 to $`s`$. The total number of marks
is even and failure requires the same color at both positions.
Now the marked positions are 0 and $`4,\ldots,3+s`$.
This passes. Remove the first odd count and apply the gap
lemma with an even suffix length $`s+1`$.

Otherwise Y is the only A group and C is empty. There is
a D group since the total number of groups is odd. Count one
of its leaves as active and place that group immediately after
Y, in A or C as appropriate. With X in B the resulting list
is again $`E,0,E,O`$.

## Pairs with more earlier leaves

Now every pair has at least three earlier leaves. If any marked
member has just one child, use the [last singleton move][move].
Thus every odd count in B is at least three. Choose any X and
place it last in C, just after the $`x`$ even counts. Use the
following order within X.

| $`x\bmod4`$ | $`b\bmod4`$ | X |
|---|---|---|
| 1 | 1 | $`E,0,O`$ |
| 3 | 3 | $`0,E,O`$ |
| 1 or 3 | 2 | $`O,0,E`$ |

The marked position in X is $`x+2`$ for odd $`b`$ and $`x`$
for even $`b`$, giving the required colors. In the first row
there are $`x+1\equiv2\pmod4`$ even counts before the gap and
the following count exceeds one. Use the [even prefix rule][more].

For the other rows leave $`r=x\bmod4`$ even counts by serving
the preceding multiple of four with the [four-residue
theorem][rows]. At each of these $`r`$ counts serve all but
one, advancing one place each time. There is now a single
request at each of $`-r,\ldots,-1`$ and X starts at 0.

Here are the finishing prefixes. The slots are $`2i-H_i`$
and $`2t+1+L_t`$ in the two lists with indices from zero.

| $`r`$ | X | High | Low | Cut |
|---|---|---|---|---|
| 3 | $`0,E,O`$ | −1,−2,2 | 2,−3 | |
| 1 | $`O,0,E`$ | −1,0,4 | empty | (0,0,0) |
| 3 | $`O,0,E`$ | −2,−3,3,2 | −1,0 | (0,0,0) |

In the first row the slots are $`1,4,2,3,0`$. Two requests at
2 are used, leaving positive counts from 1. In the other rows
serve the extra pairs at 0 first using the indicated [cut][cuts].
The slots are $`1,2,0`$ and $`2,5,1,4,0,3`$, respectively.
There is at least one more B pair and its counts are both at
least two. Hence even the request at 4 in the second row
leaves a positive count there. Both rows leave positive counts
from 2, equal to the width or one less. The [signed last
level theorem][signed] now finishes. This proves the mixed-pair
assertion and hence the theorem. $`\square`$

## Verification and scope

```sh
uv run scripts/labeling-conjectures/check_mixed_pairs.py
```

The [checker][code] constructs complete labelings and checks
all vertex labels and edge lengths. The proof uses the rows
and parity calculations above.

The mixed-pair assertion still leaves open the case with a
marked C group. In particular one cannot treat an odd count
$`v`$ at the cursor as leaving one request after a single
advance. Serving $`v-1`$ requests has even width. This is why
the last two rows keep the odd count at position 0 until the
prefix uses it.

[thesis]: https://arxiv.org/pdf/1403.1564#page=86
[passes]: graceful-early-leaves.md
[uniform]: graceful-unmarked.md
[exchange]: graceful-early-leaves.md#orders-in-the-even-groups
[gap]: graceful-middle-gap.md
[move]: graceful-penultimate.md#returning-to-diameter-six
[more]: graceful-middle-gap.md#further-suffixes
[rows]: graceful-slot-residues.md
[cuts]: graceful-slot-residues.md#three-insertion-identities
[signed]: graceful-mixed-centers.md#the-last-interval
