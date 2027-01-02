# Passing the four-residue test from one level to the next

- [A class of rooted trees](#a-class-of-rooted-trees)
- [Labels across levels](#labels-across-levels)
- [A choice of two ends](#a-choice-of-two-ends)
- [Choosing the sibling orders](#choosing-the-sibling-orders)
- [Residues at a large family](#residues-at-a-large-family)
- [Proof of the theorem](#proof-of-the-theorem)
- [A more general rule](#a-more-general-rule)
- [Verification](#verification)

## A class of rooted trees

Take a rooted tree whose leaves are all at depth $`h`$. A
family is the set of children of one vertex. Say that a family
is mixed if some of its members have even numbers of children
and some have odd numbers. The size of a family is its number
of members.

**Theorem.** Suppose every level except possibly the last has
odd size. At each depth from 2 through $`h-1`$, suppose that
all child counts have the same parity or there is a mixed family
of size at least seven.

Then the tree has a graceful labeling with 0 at the root.

Members of a family can have arbitrary subtrees subject to the
conditions on subsequent levels. These hypotheses allow both
parities at every intermediate level, at arbitrary height.
For example we can start with five children at the root, with
child counts $`9,1,2,2,1`$. At the next depth give two members
of the family of nine two children each and all other vertices
one child each. Stop there or continue subject to the same rules.

A [second argument](graceful-odd-levels.md) removes the family
size condition when branching is odd above the last two levels.
It gives a quadratic parity test for every consecutive run of
levels with odd branching.

## Labels across levels

Let the tree have $`M`$ edges. Give the root 0. List all other
labels in order $`P_0,P_1,\ldots`$ as

```math
M,1,M-1,2,M-2,3,\ldots.
```

One option is to use consecutive parts of this list on successive
levels. To
give a graceful labeling we must use lengths $`1,\ldots,M`$
once each.

**Interval rule.** Suppose the first $`s`$ positions have been
labeled, and the parents still to be processed occupy
positions $`r,\ldots,s-1`$, with $`s-r`$ odd. Keep the unused
lengths in a single interval starting at $`l=(s-r+1)/2`$.
Giving the root's children the first positions achieves this
with $`r=0`$, since the root edges take their labels as lengths.

Now process the first $`n`$ of those parents. They have positive
counts $`c_0,\ldots,c_{n-1}`$ totaling $`N`$. Suppose the numbers
of even counts in each residue class of positions modulo four
all have the same parity. By the [four-residue theorem][test]
there is a repeatable assignment using $`R=(N-n)/2`$ low and
$`K=n+R`$ high lengths. Give child slot $`z`$ the label $`P_{s+z}`$.
Give it the parent at $`r+j`$ specified by the assignment.

To check the lengths, let the unused label interval be $`[a,b]`$
and the top length $`H=l+M-s-1`$. If $`r`$ is even, $`s`$ is
odd. The successive parents have labels $`a+H-i`$ at local
position $`2i`$, $`a-l+i`$ at $`2i-1`$. The children take labels
from the low end first. This is exactly the [slot rule][slot].
For $`r`$ odd the two sides interchange. In either case the
new unused length interval starts at

```math
l+R=\frac{(s+N)-(r+n)+1}{2}.
```

The invariant persists with $`r+n,s+N`$. In particular we can
use one whole level at a time. At the last step all labels
and lengths are exhausted.

## A choice of two ends

For a whole level we have another option. Suppose $`n`$ parents
have $`N`$ children, with both $`n,N`$ odd, and there will be more
vertices after these children. Keep the same interval convention
as above or its reflection. Call the order of positions used by
the [slot formulas][slot] the raw order. We may fill

```math
0,\ldots,N-1\quad\text{or}\quad 0,\ldots,N-2,N
```

in that order of labels, using $`K,R`$ rows as before. In the
second case index the new parents by $`z\oplus1`$ instead of
$`z`$, with $`\oplus`$ denoting bitwise exclusive or. For $`N`$
odd these indices run from 0 through $`N-1`$.

This [switch of ends][switch] preserves the interval rule in its
local form. If the current parents start on the high side, the
next parents start on the low side in the first case and on
the high side in the second. In both cases the next free lengths
start at $`(N+1)/2`$. Indeed the second choice takes one fewer
low label and one more high label. With $`N=2t+1`$ the remaining
labels are $`[a+t,b-t-1]`$. The first two new parent labels
$`b,a`$ have exactly the required offsets. The argument reflects
when the current parents start on the low side.

**Proposition.** Either choice being allowed, the [terminal parity
test][last] is necessary and sufficient. It suffices to count
the odd entries in positions 1 and 2 modulo four and check
that their total is even.

For necessity, take the [exclusive or][xor] of the residues
of all positions with even counts. It must be 0 in the ordinary
case. In the switched case the child slot sum and number of odd
children each increase by one. The [two counting identities][par]
become

```math
\sum_j j(c_j-1)+1=2\sum_t L_t,\qquad
\sum_{j\ \mathrm{odd}}(c_j-1)-1=2\#\{t:L_t\ \mathrm{odd}\}.
```

Hence both bits of the exclusive or are 1. For example subtract
the second identity from the first modulo four. The possible
exclusive ors 0 and 3 are exactly the [terminal targets][masks].

For sufficiency use the usual assignment if the target is 0.
For 3 the [terminal construction][last] has width $`W=n-2`$.
We may first reduce each of the last two counts to 1 or 2 of
the same parity. The last low row uses parent $`W`$. Indeed
the construction either removes one request at $`W`$ and puts
it back at the end, or takes the two-position tail with
$`c_W=1`$. That tail always uses the even ending with a final
low row at $`W`$.

Delete this row. It had child slot $`N'-1`$ for the reduced total
$`N'`$. The cursor is now at $`W+1`$. Insert all removed pairs at
$`W,W+1`$ in turn using local indices $`-1,0`$. Replace the deleted
row by one **high** row at $`W`$. Its child slot is
$`2(K-1)-W=N`$, and we have the required switch. This proves
the proposition. $`\square`$

There is a useful consequence for missing parents. Replace this
last high parent $`W`$ by $`W+1`$, making an ordinary placement.
Thus the four-residue test also suffices with a zero at the
penultimate position and a final count at least two, all other
counts positive. To see this, move one request from the last
position to the gap before applying the proposition. This
changes the exclusive or from 0 to 3. Reversal gives the reflected
statement with a zero in the second position. Here we still
assume odd $`n,N`$.

## Choosing the sibling orders

After a step we know which positions in the next level belong
to each family. We still have to put the correct vertices there.
Keep each subtree with its own vertex. For the next step we care
only about the parity of its number of children.

Take the exclusive or of the two-bit position residues assigned
to vertices with even child counts. On every level except the
last level of parents our targets are 0 and 3, omitting 3 on
a singleton level. At the last level of parents we use the
[terminal targets][masks] for the actual total of leaf children.

Here is an exact test with these family positions fixed. If a
family needs $`k`$ selections and has $`t_i`$ positions in class
$`i`$, try all 16 possible selection parities $`p_i\in\{0,1\}`$.
The possible choices are exactly

```math
p_i\le t_i,\qquad
0\le k-\sum_i p_i\le 2\sum_i\left\lfloor\frac{t_i-p_i}{2}\right\rfloor,
\qquad k\equiv\sum_i p_i\pmod2.
```

Indeed after taking the indicated singles we can use any number
of the remaining pairs. Each choice gives the exclusive or of
the classes with $`p_i=1`$. Starting with the set $`\{0\}`$,
take all pairwise exclusive ors with each family's set in turn.
There are never more than four values to keep. Reaching any target gives
the required order by tracing choices back. For fixed positions
this takes linear time.

## Residues at a large family

The two constructions give the following
guarantees **simultaneously** for all parents.

| Number of children at least | Different child residues at least |
|---|---|
| 5 | 2 |
| 7 | 3 |
| 9 | 4 |

We give the details because a mere existence test for one level
would give no control over the next.

A pair inserted at one cut has two child positions of opposite
parities. Two pairs at the same cuts give all four residues since
the two high positions and the two low positions each differ by
two. Subsequent insertions at earlier cuts translate the entire
set together. The same holds for consecutive zero-width pairs.

**Where a repeated request goes.** Consider a position $`j`$ with
at least four extra requests. The first move to reach these
extras either groups them into pairs or consumes at most two of
them before finishing its piece. In detail, at the pending
position we take every pair. At a digit completing a longer word
we take every pair after reading one or two entries there. The
digit cannot be followed by a larger digit without exhausting
its copies. In the initial piece `056+` the first such pair has
already been included.

If the move closed on $`j`$, all remaining pairs are served at
the next start. Otherwise, if the position was reached only in
the last one or two entries of the move, it is now 1, 2 or 3
past the pending position. At distance 1 the table row `P 1 0`
uses a zero-width pair and repeats for every pair there. At
distance 2 or 3 we read `022` or `033` and record all pairs
after the two copies used in the word.

Thus at most four extras precede the run of inserted pairs. At
eight extras we always get all four residues. For four or six
extras there are two checks left.

1. In `056+` there are at least two residues at 6 already, and
   at least three after one more pair.
2. For a word beginning `022` or `033`, the copies at the
   repeated digit give at least two residues, and at least
   three with one pair added at that digit. For the long-gap
   rule for `022` they are themselves a zero-width pair.
   For the other cases see `audit_residues` in the [checker][check].

For the second check only zero and one pair at the other digit
are needed. Additional pairs there translate the affected suffixes
by even numbers, periodic modulo four with period two pairs.
In a short case test the $`g`$ insertion zero and one times.
The repeated parent has local index 1 or 2. Every high entry is
at least $`-1`$, so no entry translated by four can supply
that parent. After the first insertion only the same prefix
and the first copy of the inserted row can supply it, together
with unchanged low rows. This proves the bounds for all sizes.

**Switched case.** The first $`n-2`$ counts use the same moves
including, if needed, the last move into a two-position tail.
There are no exceptional endings for that tail. If the first
tail count was reduced to 2, the prefix instead occurs in an
ordinary assignment with just the last two counts altered. In
either case the proof for the earlier positions applies unchanged.
At either of the two final positions a count of at least five
has at least two consecutive pairs put back at the end, hence
all four residues. Exchanging the two ends just permutes the
residue classes.

## Proof of the theorem

At every step the [test][last] colors two of the four residues.
If all counts are even it is automatic. If all counts are odd,
their total is odd, and the colored residues 1 and 2 together
occur evenly often on an odd prefix.

If a family has both count parities and both colors, we can
arrange the other families arbitrarily. Put two members with
different parities on two positions of different colors. Swapping
them if needed sets the total parity. At depth one there is just
one family. If it is mixed then it has odd size at least three.
The first three positions meet both colors in either coloring.
At every later depth a mixed family of size at least seven meets
at least three residues, so meets both colors.

This lets us choose the sibling orders successively. Start by
giving the root 0 and its children the first labels as above.
At each level of parents use the proposition to pass to the
next one. On the last level of parents use the terminal placement
itself. Its hypotheses hold since the free lengths start at
$`(n+1)/2`$ and the parents lie outside the free labels. If
$`h=1`$ the root alone supplies all the edges. This proves the
theorem. $`\square`$

## A more general rule

The sufficient conditions only guarantee that the test on sibling
orders will succeed. We can apply that test directly, including
at levels populated entirely by small families. The proof only
needs one mixed family meeting both colors, or the right parity
if all families have a fixed contribution.

The ordinary interval rule does not require a whole level at once. The
next block can stop part way through a level, or include parents
at different depths, provided they have already received labels.
The four-residue test concerns the counts in **this block**.
A positive count is needed at every position processed. In
particular a leaf at the front can prevent continuing the rule
even when there are many other vertices with children.

Once the construction is finished an arbitrary number of leaves
can be added directly at the root using the next largest labels.
We can also [restore a caterpillar][restore] attached at an end
of its spine there. Both applications use the prescribed zero.

## Verification

[The construction][script] takes a list of child counts for each
nonleaf level in breadth-first order, starting with the single
root count. For a successful order, `label(levels)` returns the
vertex labels in the same order, including the final leaves.
The checker tests the sibling choices independently by subsets on
small families, then verifies the labels and lengths on actual
trees of several heights.

```sh
uv run scripts/labeling-conjectures/check_levels.py
```

[switch]: graceful-balanced-six.md#a-change-of-starting-end
[par]: graceful-slot-polynomials.md#parity-and-the-permanent
[last]: graceful-slot-terminal.md
[masks]: graceful-slot-terminal.md#consequences-for-siblings
[test]: graceful-slot-residues.md
[xor]: graceful-slot-residues.md#one-pending-request
[slot]: graceful-slot-polynomials.md#the-two-sets-of-rows
[check]: ../scripts/labeling-conjectures/check_slot_residues.py
[restore]: graceful-caterpillars.md#what-remains-of-a-diameter
[script]: ../scripts/labeling-conjectures/check_levels.py
