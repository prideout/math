# A single group without earlier leaves

- [A case of Conjecture 6.1](#a-case-of-conjecture-61)
- [Stopping the return early](#stopping-the-return-early)
- [Two parents still to serve](#two-parents-still-to-serve)
- [One parent still to serve](#one-parent-still-to-serve)
- [Choosing the groups](#choosing-the-groups)
- [Two groups of different marks](#two-groups-of-different-marks)
- [Other groups present](#other-groups-present)
- [Verification](#verification)

## A case of Conjecture 6.1

Root a tree of diameter six at its center. A group is the set
of children of one depth-one vertex. Each group member is either
an earlier leaf or an active vertex with a positive number of leaf
children. A graceful labeling with 0 at the root uses $`[0,M]`$
as vertex labels and $`[1,M]`$ as absolute differences on edges,
each once, where $`M`$ is the number of edges.

**Theorem.** Suppose the root and all its children have odd numbers
of children. Suppose exactly one group has no earlier leaf, and
each other group has an odd number of active members. There is a
graceful labeling with 0 at the root.

Thus the other groups have positive even numbers of earlier leaves.
All group sizes and all positive numbers of children of active
members are arbitrary subject to these rules. In the notation of
the [two passes][passes] we have one group of type A and the rest
of type C. This includes [the example][example] in [Conjecture
6.1][thesis]. We give a further result allowing all four types.

## Stopping the return early

Use $`a`$ for the size of group A, $`b`$ for the number of C
groups, $`m`$ for the total number of active members. Here $`b`$
is even, $`a,m`$ odd. Mark an active member if its child count
is odd. Put $`p`$ equal to the parity of the number of marks.

First try the [two passes][passes] with A followed by all the C
groups. If they fail, every group has uniform marks since each
active block has odd size. For $`b\ge4`$ all the C groups have
the same mark as one another by the three-block argument there.

We will move one or two C groups **before** A. In this order give
the root 0, its children the first $`n=b+1`$ entries of

```math
P=(M,1,M-1,2,\ldots),
```

then the active blocks in turn the next $`m`$ entries. Each block
uses its group alternately forwards and backwards as in the first
pass. Return across the $`K`$ groups after A, using one earlier
leaf of each, and **stop at A**. The earlier leaves of the moved
groups are still to be served.

Number the first group after A by 0 and increase along the list
of vertices. By the [interval rule][rule] the remaining problem
uses the following parent positions.

| Positions | Requests |
|---|---|
| $`-3,-2`$ or just $`-2`$ | Positive even counts on the moved groups |
| $`-1`$ | None at A |
| $`0,\ldots,K-1`$ | Positive odd counts on the groups after A |
| $`K,\ldots,K+m-1`$ | The active members' child counts in block order |

Indeed the cursor has advanced through all the groups, then returned
$`K`$ places. The unprocessed positive positions and the already used
$`K`$ earlier leaves occupy an odd number of consecutive entries
in $`P`$. The same parent formula applies to the negative positions
by continuing the alternation backwards.

For the [last level parity][last] it still suffices to have

```math
\sum_{i\ \mathrm{marked}} g_p(i)=0\pmod 2,\qquad
g_p(i)=\left\lfloor\frac{i+p}{2}\right\rfloor\bmod2,
```

where $`i`$ numbers **only the active members** from 0. The negative
positions contribute nothing. With $`p'=(p+K)\bmod2`$, passing from
$`g_p(i)`$ to $`g_{p'}(K+i)`$ adds $`(K+p'-p)/2`$. The first
$`K`$ positions contribute exactly $`p(K+p'-p)/2`$ modulo two,
as seen by summing pairs. These two changes cancel.

This calculation checks the necessary parity. To prove sufficiency
in the cases we use, we must handle the missing position $`-1`$.

## Two parents still to serve

Write $`c_j`$ for the remaining counts. For two moved groups the
negative counts $`c_{-3},c_{-2}`$ are positive even. We give
prefixes which serve them, leaving positive counts from some
$`q`$ onwards. Use the [two row lists][slots] of parents $`H,L`$.
With row numbers starting at zero, they take the child slots

```math
2i-H_i,\qquad 2t+1+L_t.
```

Each prefix takes the first $`|H|+|L|`$ slots and advances by
$`w=|H|-|L|`$. It suffices to leave $`q=w`$ or $`w-1`$. Then
the [positive theorem][last] or its [version starting at
minus one][signed] finishes the assignment. Parity passes to the
remainder. Indeed the assigned rows remove equal numbers of
labels and lengths, and each served request has the same
contribution modulo two regardless of which label it takes.

**A count further along the list.** Suppose $`x\ge6`$,
$`c_x\ge2`$ and $`c_0,\ldots,c_{x-5}`$ are all one.
Use two requests each at $`-3,-2`$, the initial $`x-4`$ ones
and one request at $`x`$. Take $`L=(0,-3)`$.

| $`x`$ | $`H`$ |
|---|---|
| 6 | −3,−2,−2,1,6 |
| 7 | −2,−2,−3,1,2,7 |
| 8 | −2,−3,1,−2,2,3,8 |
| 9 | −2,−2,−3,3,2,1,4,9 |
| 10 | −2,−3,1,2,−2,3,4,5,10 |

To increase $`x`$ by five, append to $`H`$ the following entries.

```math
x-4,\ x-3,\ x-2,\ x-1,\ x+5.
```

The old final request at $`x`$ now belongs to the initial ones
in the new formula. The new slots are $`x+2,x+3,x+4,x+5,x+1`$
since $`|H|=x-1`$ before appending. This proves the identity for
all $`x`$ by checking just the five rows. We have $`q=x-4=w-1`$.

For any further pairs at $`-3,-2`$ use the [pair cuts][cuts]
$`(-3,0,1),(-2,0,2)`$ respectively. A cut lists the parent
and the numbers of preceding high and low rows. Apply later
cuts first. For instance the second cut has initial slots
$`1,0`$ and inserts slots $`2,3`$. The first has initial slot 1
and inserts $`3,0`$. All other slots shift up by two in each
insertion.

**Short prefixes.** In this table require $`c_0,\ldots,c_{q-1}`$
all one. Additional lower bounds are shown in the second column,
in addition to positivity. Cuts refer to as many pairs as remain
at each negative position after the displayed rows. A dash uses
the two cuts above.

| $`q`$ | Require | $`H`$ | $`L`$ | Cuts |
|---|---|---|---|---|
| 0 | $`c_0\ge3`$ | −3,0 | 0,−3 | — |
| 1 | $`c_2\ge3`$ | 0,−3,−2,2 | 2,−2,−3 | $`U`$ |
| 1 | $`c_2,c_3,c_4\ge2`$ | −2,−3,−2,3,4 | 0,−3,2 | — |
| 2 | $`c_3,c_4,c_5\ge2`$ | −2,−2,4,1,5 | 0,3 | $`V`$ |
| 3 | $`c_4\ge3`$ | −2,−3,1,−2,4,4 | 0,−3,2 | — |
| 4 | $`c_5\ge3`$ | −2,−2,1,−3,2,5,5 | 0,−3,3 | — |

Here $`U`$ uses $`(-3,1,2),(-2,1,3)`$ and $`V`$ uses
$`(-3,0,1),(-2,3,2)`$. These identities follow by substitution
in the two slot formulas, including the cuts for pairs.

## One parent still to serve

We need this only for $`c_{-2}=2`$ exactly. For $`c_0,c_1,c_2`$
all one and $`c_3\ge3`$, take

```math
H=(-2,2,-2,3,3),\qquad L=(0,1).
```

This leaves $`q=3=w`$. For $`c_x\ge2`$ with $`x=6`$ or
$`x\ge9`$ and $`c_0,\ldots,c_{x-5}`$ all one, use $`L=(0)`$
with the following rows.

| $`x`$ | $`H`$ |
|---|---|
| 6 | −2,−2,1,6 |
| 9 | −2,2,−2,1,4,3,9 |
| 10 | −2,2,1,−2,3,4,5,10 |
| 11 | −2,2,1,−2,4,3,6,5,11 |
| 12 | −2,2,1,−2,4,5,3,7,6,12 |
| 13 | −2,2,1,−2,4,5,6,3,7,8,13 |

The same five entries as before extend these rows. Here the new
slots are two lower because the old $`|H|`$ is $`x-2`$.
Again $`q=x-4=w-1`$.

## Choosing the groups

Suppose all C groups have the same mark. If A contains the only
marks, the initial passes already work by summing on the marked
prefix. They also work when all active members have the same mark.
We are left with A unmarked and all C groups marked. In particular
the members of A each have at least two children.

The total number of active members of C is even. The marked
positions start at the odd index $`a`$. With $`p=0`$ each successive
pair contributes one. Thus failure requires this total to be
2 modulo four. Choose two C groups whose active sizes agree modulo
four. Such a pair exists by the total when $`b=2`$, and by repetition
when $`b\ge4`$.

Move this pair before A. The unmarked block shifts by 2 modulo
four. Its length is odd so this changes the sum over the marks.
We now have the desired parity.

If one of the $`K=b-2`$ groups left after A has at least four
earlier leaves, put it first among those groups. We have $`c_0\ge3`$.
Otherwise there are $`K`$ initial ones. Let $`x`$ be the first
nonnegative position with count at least two. Such a position
exists by A. If $`x\ge6`$ the long prefix works. For $`b\ge6`$
the only smaller possibilities are 4 and 5. Both occur before A,
so the count is at least three and the short prefixes apply.

**Two C groups.** Now $`K=0`$. If a member of a C group has
at least three children, put it first. Otherwise $`x`$ equals
the sum of their active sizes, hence is 2 or at least 6. For
$`x=2`$ use the short row requiring $`c_2,c_3,c_4\ge2`$ if
$`a\ge3`$. If $`a=1`$ use the [six-edge construction][example].

**Four C groups.** If any has at least four earlier leaves, leave
it after A. We can choose the pair among the other three. So
assume each has two. Prefer a pair whose active sizes sum to at
least six. Put a member with at least three children first in
that pair if possible, giving $`c_2\ge3`$. Otherwise the pair
gives only ones and $`x\ge8`$.

If no such pair exists, three sizes are 1 and the fourth is
$`s\equiv3\pmod4`$. Indeed an odd number of the four are 3
modulo four, and two of those would already be a pair.
Use two groups of size 1. Again we can take $`c_2\ge3`$ if any of
the three active members in the small groups has at least three
children. Otherwise $`x=4`$. If $`a\ge3`$, take the long row
at 6 since $`c_6\ge2`$.

For $`a=1`$, change the choice and put only the group of active
size $`s`$ before A. Shifting the single unmarked position from
0 to 3 modulo four still changes the sum. We have the one-parent
case above with three initial ones. Put a member with at least
three children first in the moved group if possible. Otherwise
use $`x=3+s`$, which is 6 or at least 10.

## Two groups of different marks

Suppose the two C groups have opposite marks. Write $`s,t`$
for their active sizes with the marked one first. Trying them
in either order after A can fail only if A is unmarked and

```math
a\equiv s\equiv t\pmod4.
```

Indeed if A is marked, putting the marked C group immediately
after A gives a marked prefix and succeeds. Otherwise $`p=1`$.
A block of $`s=2h+1`$ marks starting at $`i`$ contributes
$`g_1(i)+hi`$ modulo two. The two sums are therefore
$`(a+1)/2+h`$ and $`(a+t)/2`$. Both are odd precisely under
the displayed congruences.

Put the marked C group first, the unmarked C group second and A
last. The marked prefix passes. A count at least three in the
first group can be put at position 0. Otherwise the first
$`s`$ counts are one and the remaining $`a+t`$ are at least two.
Use the long row at $`s`$ if $`s\ge6`$, or at 6 if $`s=5`$.
For $`s=3`$ use $`c_3,c_4,c_5\ge2`$. For $`s=1`$ and
$`a+t\ge4`$ use $`c_2,c_3,c_4\ge2`$. In the remaining case
all active sizes are 1. The [six-edge construction][example]
applies since the only odd count of its five is first or last.
This finishes the proof. $`\square`$

## Other groups present

**Corollary.** In the setting of [the two passes][passes], allow
arbitrary groups B and D. Suppose there are at least eight groups C
and a member of A and one of C have opposite marks. Then the root
can receive 0.

If the two passes fail the C groups are uniform with the same mark.
End part A with a group having the opposite mark. Move two C groups
of equal active size modulo four just before this last group of A.
The same shift changes the parity. Use the usual active pass
through B, then return through the remaining C groups and stop.
The $`K`$ positive odd counts before the active members now include
those left at B and D. The parity calculation holds for any $`K`$.

We can put any remaining C group with at least four earlier leaves
first after A. Otherwise the initial six counts are one. Some
active member has a positive even count by hypothesis. Thus we
can take the first count at least two, at a position $`x\ge6`$.
The long row applies. $`\square`$

## Verification

```sh
uv run scripts/labeling-conjectures/check_one_group.py
```

The [checker][code] verifies the row identities and pair cuts and
builds labelings with both earlier and last-level leaves. It checks
all the edge lengths and which counts belong to each group.

[passes]: graceful-early-leaves.md
[example]: graceful-early-leaves.md#the-example-in-the-conjecture
[thesis]: https://arxiv.org/pdf/1403.1564#page=86
[rule]: graceful-levels.md#labels-across-levels
[last]: graceful-slot-terminal.md
[slots]: graceful-slot-residues.md
[cuts]: graceful-slot-residues.md#three-insertion-identities
[signed]: graceful-mixed-centers.md
[code]: ../scripts/labeling-conjectures/check_one_group.py
