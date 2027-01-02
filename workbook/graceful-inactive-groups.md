# Groups with zero or an odd number of active members

- [The result](#the-result)
- [Leaving one request](#leaving-one-request)
- [Prefixes with one negative position](#prefixes-with-one-negative-position)
- [Prefixes with two negative positions](#prefixes-with-two-negative-positions)
- [One group of type C](#one-group-of-type-c)
- [Two groups of different marks](#two-groups-of-different-marks)
- [All groups of type C marked](#all-groups-of-type-c-marked)
- [A final short list](#a-final-short-list)
- [Verification](#verification)

## The result

Root a tree of diameter six at its center. Assume that the root
and each of its children have odd numbers of children. The
children of a depth-one vertex form a group. A group member is
active if it has children. All its children are leaves. The other
members are earlier leaves.

**Theorem.** If every group has either zero or an odd number of
active members, there is a graceful labeling with 0 at the center.
For $`M`$ edges it uses the labels $`[0,M]`$ and lengths $`[1,M]`$
exactly once each.

Call these groups A, C, D as in the [two passes][passes].

| Type | Active members | Earlier leaves |
|---|---|---|
| A | Odd | None |
| C | Odd | Positive even |
| D | None | Odd |

We allow arbitrary positive child counts at the active members.
Together with the [even case][even] this reduces [Conjecture
6.1][thesis] to trees having **both a positive even and an odd
active size**. In particular every group consisting entirely
of leaves can be ignored when checking whether the nonzero
active sizes have the same parity.

Write $`a,c,d`$ for the numbers of groups of each type.
Throughout, *size* means active size. By the [odd case][odd]
assume $`d\ge1`$. Try the two passes first. If they fail, each
group of positive size is homogeneous in its marks, where a
mark means an odd child count. A part A or C can have different
marks only with exactly two groups. All marked groups preceding
all unmarked ones would succeed. Thus some A group is unmarked
and some C group marked.

## Leaving one request

Let $`m`$ be the total active size and $`p`$ the number of marks
modulo two. The required parity is that the sum on marked
positions in active order from zero of

```math
g_p(i)=\left\lfloor\frac{i+p}{2}\right\rfloor\bmod2
```

be even. It is useful that a marked block of size $`2h+1`$
starting at $`i`$ contributes $`g_p(i)+h(1+p+i)`$ modulo two,
by summing pairs.

Move some C groups before the last one or two A groups.
Use the [stopping rule][stop]. After the active blocks, go
back through the remaining C groups and stop. The negative
parent positions of the moved C groups still need positive
even counts. The last A group is at $`-1`$ with no requests.
Then come $`K`$ positions for the remaining C groups and all
the D groups, followed by the active members in block order.
The calculation in the stopping rule gives precisely the parity
above, for any $`K`$.

**We can make the first $`K`$ counts all one.** Place the D groups
with at least three leaves first among D. At the end of the
active pass we are at the start of D. Go out through those groups
using all but two of their leaves apiece, an odd number. Go back
through them once using one leaf each. In the return across the
remaining C groups use all but one of each group's earlier leaves,
again odd counts. Each crossing with an odd count alternates
directions and has the same effect on the cursor as a single step.
This proves the assertion.

If a C group has a member with just one child, we can instead
[move that member past one or two leaves][single] in either of
the following cases.

- This is the only C group.
- It has at least four earlier leaves. Put it last among C and
  use two earlier leaves immediately after its active block to
  step back and out again. At least two remain for the usual
  two passes.

## Prefixes with one negative position

Write $`c_j`$ for the final requests, with the positive interval
starting at 0. We use [high and low rows][rows] with child slots
$`2i-H_i,2j+1+L_j`$. A prefix serves an initial interval of
slots of its own size. With width $`w=|H|-|L|`$, leave a positive
interval from $`q=w`$ or $`w-1`$. The [terminal theorem][last]
and [its extension][signed] then apply, since the required parity
passes to the remainder. A [cut][cut] $`(j,u,v)`$ inserts pairs
at position $`j`$ after $`u`$ high and $`v`$ low entries, taking
later cuts first.

We also use the [change of end][flip] when $`K+m`$ is odd. The
new counts are at positions $`j-(-1)^j`$ instead of $`j`$.
The positions after 0 are exchanged in pairs and 0 goes to
$`-1`$. A prefix using this change lists the **new** positions.

**Only $`-3`$ negative.** With $`K+m`$ odd we have the following
sufficient conditions.

- With $`x`$ initial ones, $`c_x\ge3`$ suffices for $`x=4`$ or
  even $`x\ge6`$. With two initial ones we may take
  $`c_2\ge3,c_3,c_4\ge2`$. These are [earlier rows][old].
- For any even $`e\ge6`$ we may take $`c_e\ge2`$ if the entries
  through $`e-4`$ are one, by the [even position rule][old].
- After any $`K\ge1`$ initial ones, four consecutive counts at
  least two suffice. For $`K\ge4`$ take $`e`$ the first even
  number at least $`\max(K,6)`$. For smaller $`K`$ take the
  following table.

| $`K`$ | $`q`$ | High | Low | Cut |
|---|---|---|---|---|
| 1 | 2 or 1 | −3,2,−3,4,3 | 0,1,1 | (−3,0,1) |
| 2 | 3 or 2 | −3,2,−3,4,2,5 | 0,1 or 0,1,3 | (−3,0,1) |
| 3 | 3 | −3,1,0,6,2,3 | 4,5,−3 | (−3,2,1) |

The first choice in rows 1 and 2 is for $`c_K=2`$ and the
second for $`c_K>2`$. In the first row the low list is the
same for both. These statements follow by substitution.

**Only $`-2`$ negative.** With $`x`$ initial ones for any
positive odd $`x`$, it suffices to have $`c_x\ge3`$. Leave
$`q=x`$ and use the cut $`(-2,1,1)`$ except at $`x=3`$, where
it is $`(-2,2,2)`$.

| $`x`$ | High | Low |
|---|---|---|
| 1 | 0,1 | 1 |
| 3 | −2,2,−2,3,3 | 0,1 |
| 5 | 0,−2,3,−2,5,4,5 | 1,2 |
| 7 | 0,−2,−2,3,7,5,2,6,7 | 1,4 |

For $`x\ge5`$ increase $`x`$ by four as follows. Keep the first
four high entries and the first low entry fixed. Increase all
others by four and insert four high entries after the fixed ones.
Use $`5,4,7,2`$ starting from the row for 5 and $`7,2,5,4`$
starting from 7. The old unfixed slots increase by four.
The fixed slots are $`0,4,1,8,2`$ or $`0,4,6,3,2`$ respectively.
Together with the new slots they give those same fixed slots
increased by four and $`0,1,2,3`$. On the parent side the
fixed list apart from the two negative entries is $`0,1,3`$,
and the same identity holds. This proves the rule by induction.

## Prefixes with two negative positions

Now the negative positions are $`-3,-2`$. Use the [two-parent
rows][both], including the [additional row][middle] for
$`c_0=c_1=1,c_3\ge3`$. Here are the consequences we need.

- With $`x`$ initial ones and $`c_x\ge3`$, any $`x\ge2`$ works.
  For $`x=2`$ we need only $`c_0=1`$ preceding it.
- With ones through $`x-5`$, any $`x\ge6`$ with $`c_x\ge2`$ works.
- Four consecutive counts at least two after $`K\ge1`$ ones
  suffice. For $`K=1,2`$ use the row for $`c_2,c_3,c_4\ge2`$,
  for 3 that for $`c_3,c_4,c_5\ge2`$, and for larger $`K`$ use
  $`x=\max(K,6)`$.

With $`K+m`$ odd we add two rows using the change of end.
The conditions refer to the original counts.

| Require | $`q`$ | High | Low | Cuts |
|---|---|---|---|---|
| $`c_0=1,c_1,c_2\ge2`$ | 1 | −1,−3,−2,2 | 1,−3,−2 | (−2,1,2) (−3,1,3) |
| $`c_0=c_2=1,c_3,c_4\ge2`$ | 2 | −2,−3,−3,3,4 | −1,−2,1 | (−2,0,1) (−3,0,2) |

For instance in the second row we consume the ones at $`0,2`$
and one each at $`3,4`$ in the original order. Neither row
needs any other lower bounds besides positivity.

**An isolated even count.** Let $`k=1,3,5`$, $`y=k+4h`$ with
$`h\ge1`$, and $`q=(y+k-2)/2`$. Suppose the entries through
$`q-1`$ are ones except for a two at $`k`$, and $`c_y\ge2`$.
Take $`L=(0,-3,q-1)`$. Here are the initial high lists for
$`h=1`$, each followed by the final entry $`y`$.

| $`k`$ | High before $`y`$ |
|---|---|
| 1 | −2,−2,−3,1 |
| 3 | −2,−2,−3,3,2,1 |
| 5 | −3,−2,−2,4,3,2,1,5 |

To increase $`y`$ by four, increase $`q`$ by two. Insert
$`q,q-1`$ with the old $`q`$ just before the last high entry.
The old final high slot is unchanged. The new high slots are
$`q+4,q+7`$ and the last low slot increases from $`q+4`$ to
$`q+6`$. On the parent side we have added $`q,q+1`$ to the
baseline and updated $`y`$. Use the cuts $`(-3,0,1),(-2,0,2)`$.
For $`k=1`$ also use $`(1,2,2)`$, allowing any positive even
count at 1.

**A large count at 1.** Suppose $`c_0=1`$ and $`c_1\ge3`$ is
odd. Let $`y\ge5`$ be odd, $`c_y\ge2`$, with ones from 2
through $`y-5`$. Take $`q=y-4`$ and $`L=(0,-3,1)`$.
We use the following seeds.

| $`y`$ | High |
|---|---|
| 5 | −2,−2,−3,1,5 |
| 7 | −2,−2,1,−3,1,2,7 |
| 9 | −2,−2,1,−3,3,2,1,4,9 |
| 10 | −2,−3,1,2,1,−2,3,4,5,10 |
| 11 | −2,−3,1,2,−2,3,4,1,5,6,11 |
| 12 | −2,−2,1,1,−3,3,4,5,2,6,7,12 |
| 13 | −2,−3,1,2,−2,3,4,5,1,6,7,8,13 |

Keep the two negative cuts. At 5 there is still a positive count
at 1. For seeds 7, 9 and 12 take cut $`(1,2,2)`$ and for
10, 11 and 13 use $`(1,4,2)`$. For $`y\ge9`$ increase $`y`$
by five by appending $`y-4,y-3,y-2,y-1,y+5`$. Since there
were $`y`$ high entries the five new slots are $`y+4`$ through
$`y+7`$ and $`y+3`$. This increases the baseline through $`y`$.
The two even seeds let this rule cover all larger odd values.

## One group of type C

The C group is marked. Every active member of it has at least
three children, since a singleton was handled by moving it past
earlier leaves. Here $`K=d`$ when we move this group. For $`a=1`$
put C first. The marked prefix passes and $`K`$ is odd, so
the row for $`-2`$ applies with $`x=K`$.

For $`a\ge3`$ the A groups are all unmarked. Put two A groups
of equal size modulo four last and put the C group just before
these two. This shifts the odd marked block by 2 modulo four,
correcting its sum. We have $`-3`$ negative, $`K+m`$ odd and
four counts at least two after the initial ones.

Let $`a=2`$. Put C before both A groups, any marked A group
first among them. This gives a marked prefix and leaves just
$`-3`$ negative. Now $`K`$ is even and $`K+m`$ odd. For $`K\ge4`$
use the count at least three at $`K`$. For $`K=2`$ the row
requiring $`c_2\ge3,c_3,c_4\ge2`$ suffices if C has size at
least three, or if both A groups are unmarked.

If C has size one and one A group V is marked, we have two
more options. If all counts in V are at least three, the same
row works. Otherwise put V **before** C. The marked prefix
still passes. At $`-2`$ we need an odd position with count at
least three following only ones. If V is all ones take the
position of C. Otherwise start V with a one followed by a
count at least three and use position 3.

## Two groups of different marks

Suppose two C groups have different marks. They are the only C
groups. Write $`s,t`$ for the marked and unmarked sizes. We will
put both C groups just before the last A group. Thus $`K=d`$,
$`K+m`$ is odd, and we can use the two-negative-position rows.

If $`a\ge3`$, put a smallest A group last. All A groups are
unmarked. The order of the two C groups can be chosen to pass.
Indeed, compare the sums with the marked C group starting at
$`i`$ and $`i+t`$. Exchanging the two blocks has opposite effects
for even and odd $`i`$ by the block formula with $`p=1`$.
The exchange did not change the sum when the groups were last,
and we have moved them past an odd block.

Let $`R`$ be the number of A members preceding the C pair.
If $`R\ge4`$, use four counts at least two. If $`R=3`$,
there are four singleton A groups. This cannot fail the initial
test with the marked C group directly after them. If $`R=2`$,
there are three singleton A groups. Here failure of both initial
orders requires $`s,t\equiv3\pmod4`$, by the block formula at
3 and $`3+t`$. Put the unmarked C group first in the pair.
This gives at least five initial unmarked members.

**One unmarked A group, with or without a marked one.** Put
the marked A group if present first, then the marked and the
unmarked C groups in that order, then the unmarked A group.
The marked prefix passes. Let $`x`$ be the first unmarked
position in the final list. It is odd and at least three since
$`K+m`$ is odd and the unmarked suffix has even size.

We detail a prefix check which we will also use below. In the
marked part we have ones and counts at least three. If the
first count exceeding one is at $`j\ge2`$ before $`x`$, the
short or long row for $`j`$ applies. If none occurs, use the
changed order for $`x=3`$, since $`c_3,c_4\ge2`$, or use the
long row at $`x+1`$ for $`x\ge5`$.

The remaining possibility is $`K=1`$ with a count at least
three in position 1. If the first marked group has size at
least three, we can put a large count at 2 instead, even if
the count at 1 stays large. If it has size one, the same is
possible when any subsequent marked count exceeds one.
Otherwise use the same changed order for $`x=3`$ and the large
count at 1 rule with $`y=x`$ for $`x\ge5`$.

**Two unmarked A groups.** By the same exchange argument we
can put the C pair before the last A in a passing order. Here
$`K`$ is odd. If either A group has size at least three put it
first. For $`K=1,3`$ use the changed order with the first two
unmarked counts, and for $`K\ge5`$ use the long row at
$`\max(6,K)`$. The same works if the first C group is unmarked.

It remains to handle singleton A groups and the marked C group
first in the pair. Passing with the marked block starting at 1
requires $`s\equiv3\pmod4`$. For $`K\ge7`$ we are done already.
Take $`K=1,3,5`$. If any marked count is at least three, put it
at $`K+1`$ and apply the short or long row for that position.
Otherwise we have an isolated even count at $`K`$ and another at
$`y=K+1+s`$. The isolated count rule applies with $`k=K`$,
using the ordinary short row at $`K=3,5`$ if $`c_K\ge4`$.

## All groups of type C marked

Take $`c\ge2`$ with every C group marked. Let $`\beta`$ be their
total size. With all A groups unmarked and $`c`$ even, failure
requires $`a`$ odd and $`\beta\equiv2\pmod4`$, by summing the
marked block in pairs. With one marked and one unmarked A group
and $`c`$ even, put the marked A group first. Failure again
requires $`\beta\equiv2\pmod4`$.

Thus we can always choose two C groups of equal size modulo four.
For $`c\ge3`$ use repetition. Put this pair before a final
unmarked A group, taking a smallest A group when they are all
unmarked. Its odd unmarked block shifts by 2 modulo four and
all other unmarked positions are unchanged. This corrects the
sum. Now $`K=c-2+d\ge1`$.

**At least three A groups.** The proof for [two C groups moved
together][many] applies. We recall the details affected by $`K`$.
If four unmarked members precede the pair we are done.
Otherwise there are four singleton A groups, which would have
passed, or three singleton A groups. In the latter case $`K`$
is even. For $`K\ge6`$ use the long row at $`K`$. For $`K=2,4`$
put any A count at least four first and use the short row at
$`K`$. We may thus assume all A counts are two.

The moved pair has total size $`S\equiv2\pmod4`$. The last A
is at $`x=K+2+S`$. For $`S=2`$ use the long row at $`x`$.
If any count in the pair exceeds one put it at $`K+2`$ and use
the short or long row there. Otherwise use the [two separated
counts][sep] with parameters $`K,x`$.

**Two unmarked A groups.** Here $`c`$ must be odd. Instead move
just one C group before both A groups, correcting the sum since
the two A sizes sum to 2 modulo four. Indeed the marked block
of odd size originally began at an even position and failed.
Now $`K=c-1+d\ge4`$ is even, $`K+m`$ odd. With only $`-3`$
negative, put any count at least three of the moved group at
$`K`$. Otherwise the two unmarked blocks start at an odd
position $`x\ge5`$. Use the even position $`x+1`$.

**One marked and one unmarked A group.** Use the moved pair
as above. Write $`x`$ for the position of the first unmarked
member. It is even and at least four. For $`x=4`$ we have
$`K=1`$, hence $`c=2`$, and the marked A group has size one.
The unmarked A group has size 3 modulo four. Indeed exchanging
the A groups in the initial passes gave no change, so their
sizes sum to zero modulo four by the block formula with $`p=1`$.

Use the prefix check for a marked run above. If there are only
ones before $`x`$, use the long row at $`\max(6,x)`$. This
works also for $`x=4`$ by the bound on the unmarked size.
If a large count occurs first at 1 and we cannot put one at 2,
the marked A group has size one, $`c=2`$ and all counts in the
moved pair are one. As just seen the unmarked size is at least
three. Use the large count at 1 rule with $`y=x+1`$.

## A final short list

Finally take $`a=1`$, all C groups marked. With the moved pair,
$`K`$ is even and at least two. Any count at least three in the
pair can be put first. Otherwise the unmarked block starts at
$`x=K+S`$, where $`S`$ is the total size of the pair. The long
row works for $`x\ge6`$, or at 6 when $`x=4`$ and the unmarked
size is at least three.

This leaves $`K=S=2`$, one unmarked member with count $`2h`$
at 4, and two moved C groups each with a single active member
having one child. Each moved group has exactly two earlier leaves
by the singleton observation. Either $`c=d=2`$ or $`c=3,d=1`$.
In the latter case the third C group has size $`s\equiv3\pmod4`$
by the initial failure. If any of its active counts exceeds one,
put it at 5 and use the short row there. Thus its counts are also
ones and it too has two earlier leaves. Set $`s=0`$ if absent.

The demands are two at $`-3,-2`$ and ones on $`[0,5+s)`$ except
for $`2h`$ at 4. These complete rows are for $`h=1`$, using the
cut for further pairs at 4.

| $`s`$ | High | Low | Cut |
|---|---|---|---|
| 0 | 0,−2,−3,4,3 | 2,−2,4,1,−3 | (4,5,2) |
| 3 | 0,−2,1,4,7,−2,3 | 6,2,5,4,−3,−3 | (4,5,0) |
| 7 | 0,1,2,3,4,5,−2,8,9 | 7,10,11,4,6,−2,−3,−3 | (4,4,0) |

For $`s\ge11`$ move all three C groups before A. The marked
prefix passes. Now there is one initial one and the unmarked
position is $`s+3`$. The three negative positions still need
two each. These are exactly the [nine rows][nine] with
$`x=s+3\ge14`$. This finishes the proof. $`\square`$

## Verification

```sh
uv run scripts/labeling-conjectures/check_inactive_groups.py
```

The [checker][code] verifies the row identities, constructs
labelings and reconstructs the tree from the parent and child
labels. It includes cases in which the two passes fail.

[passes]: graceful-early-leaves.md
[even]: graceful-even-active.md
[thesis]: https://arxiv.org/pdf/1403.1564#page=86
[odd]: graceful-odd-active.md
[stop]: graceful-one-group.md#stopping-the-return-early
[single]: graceful-penultimate.md
[rows]: graceful-slot-residues.md
[last]: graceful-slot-terminal.md
[signed]: graceful-mixed-centers.md#the-last-interval
[cut]: graceful-slot-residues.md#three-insertion-identities
[flip]: graceful-two-groups.md#using-either-end
[old]: graceful-two-groups.md#one-group-moved
[both]: graceful-one-group.md#two-parents-still-to-serve
[middle]: graceful-two-groups.md#one-marked-group
[many]: graceful-odd-active.md#the-choice-of-order
[sep]: graceful-odd-active.md#two-separated-counts
[nine]: graceful-two-groups.md#five-groups-and-one-even-count
[code]: ../scripts/labeling-conjectures/check_inactive_groups.py
