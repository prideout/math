# Odd numbers of active grandchildren per group

- [The reduction](#the-reduction)
- [Additional prefixes](#additional-prefixes)
- [Two separated counts](#two-separated-counts)
- [The choice of order](#the-choice-of-order)
- [Three singleton groups](#three-singleton-groups)
- [Verification](#verification)

## The reduction

In the setting of [Conjecture 6.1][thesis], root a tree of diameter
six at the center. The root and each of its children have odd
numbers of children. Call the children of a depth-one vertex a
group. Suppose every group has an odd number of active members,
those having children of their own. All other members are leaves.
A group with no such leaves has type A and a group with a positive
even number of them has type C.

**Theorem.** The tree has a graceful labeling with 0 at the
root. Thus with
$`M`$ edges all labels $`[0,M]`$ and all lengths $`[1,M]`$
occur exactly once. There are no restrictions on the positive
child counts of active members.

The case with no groups of one type follows from the [two
passes][passes] and the case of one A from [a single group][one].
For the latter, the two passes also suffice if there are no C
groups. We prove the result for three or more A groups here.
The [case of two A groups](graceful-two-groups.md) uses a
different argument, switching the end at which the last interval
begins. These cases exhaust the theorem. The hypothesis on active
sizes is additional to Conjecture 6.1.

## Additional prefixes

Use the [stopping rule][stop]. Start the blocks of active members
in any order of the groups. Make one return step through each
C group after the last A group, taking one earlier leaf of each.
Let $`K`$ be their number. Stop at the last A group and number
it $`-1`$. These last $`K`$ C groups have positive odd counts,
then come the active members in block order. A C group placed
before the last A still needs a positive even number of leaves
at its negative position. We only use the positions $`-4,-3,-2`$.

As before mark an active member if it has an odd number of children.
Write $`p`$ for the parity of the number of marks. The required
parity is that the marked positions in active order starting
at 0 have even sum of the colors

```math
g_p(i)=\left\lfloor\frac{i+p}{2}\right\rfloor\bmod2.
```

Use the [two-parent prefixes][rows] with the following additions.
These lists serve all requests at the negative positions in column
one and some at the nonnegative positions. The remaining positive
interval starts at $`q`$. As in [the other tables][rows], the
columns of cuts allow arbitrary additional pairs at the indicated
positions and the positive interval then follows by the last level
theorem.

| Negative | $`q`$ | High | Low | Cuts |
|---|---|---|---|---|
| −3 | 1 | 0,−3,1,2 | 0,3,−3 | (0,0,0) (−3,0,1) |
| −4,−3 | 0 | −4,2,−3,1 | 0,3,−3,−4 | (−3,0,1) (−4,2,3) |
| −3,−2 | 1 | 0,−2,2,1 | 0,3,−2 | (0,0,0) (−3,0,1) (−2,3,2) |
| −3,−2 | 1 | −3,−2,−2,4 | 0,−3,0 | (−3,0,1) (−2,0,2) |

The first three rows work when the counts $`c_0,c_1,c_2,c_3`$
are even and positive. The last works when $`c_0=2,c_4\ge2`$.
Also the short row in [the other table][rows] for $`c_2\ge3`$
consumes one at 0. If $`c_0\ge2`$ it leaves $`q=0`$ instead of 1.
Each claim can be checked by the child slot formulas
$`2i-H_i,2t+1+L_t`$ for the lists $`H,L`$, starting at zero.

## Two separated counts

Here the negative positions are $`-3,-2`$. Take $`k=0,2,4`$
and $`x=k+8+4r`$ with $`r\ge0`$. Assume $`c_x\ge2`$ and
that the first $`x-3`$ counts starting at 0 are ones except
for twos at $`k,k+1`$. We serve these first counts, one request
at $`x`$ and the two negative positions. For two requests at
each negative position take $`L=(0,-3,k)`$ and the following
high lists for $`r=0`$.

| $`k`$ | High |
|---|---|
| 0 | −2,−2,1,−3,2,3,1,4,8 |
| 2 | −2,−3,−2,3,4,2,3,1,5,6,10 |
| 4 | −2,−3,1,2,−2,4,5,6,5,3,7,8,12 |

To increase $`x`$ by four append $`x-3,x-2,x-1,x+4`$.
Since there were $`x+1`$ high entries, the new slots are
$`x+5,x+6,x+7,x+4`$ as needed. The former request at $`x`$
becomes part of the served interval. The cuts
$`(-3,0,1),(-2,0,2)`$ allow every further pair at the negative
positions. This leaves $`q=x-3`$, one less than the width.

## The choice of order

Write $`a,b`$ for the numbers of A and C groups and $`\alpha,\beta`$
for the total active sizes of those parts. Assume $`a\ge3,b\ge1`$.
If the two passes fail, each group is uniform. The A groups agree
by the three-block argument. The same holds for the C groups unless
$`b=2`$. We may assume all of A unmarked. Indeed if A is marked we
can put any marked C groups immediately after A and have a marked
prefix, which always passes.

**One C group.** The group is marked. Since $`\alpha`$ is even
and the marked block is odd, failure requires
$`\alpha\equiv2\pmod4`$. Choose two A groups of equal size modulo
four and put the C group immediately before those two at the end.
Its odd block shifts by 2 modulo four, correcting the parity.
The remaining A groups before it have positive total size
divisible by four. So the first four counts are positive even
and the only negative position needed is $`-3`$.

**Two different C marks.** As in the [two different marks
calculation][different], the marked and unmarked active sizes
$`s,t`$ of the two C groups are both congruent to $`\alpha`$
modulo four. Here $`\alpha`$ is odd. Again keep two A groups of
equal size modulo four for the end. Place both C groups just
before them, the unmarked one first. Now the marked block starts
at a positive multiple of four, since this start is congruent
to $`\alpha-2+t`$. The first four counts are positive even
and the negative positions are $`-4,-3`$. The marked block
passes since it has odd size and $`p=1`$.

**All C groups marked and $`b\ge2`$.** Choose two C groups
with equal active size modulo four. This is automatic if $`b\ge3`$.
If $`b=2`$, the marked block has even size and starts at the odd
position $`\alpha`$. Failure requires $`\beta\equiv2\pmod4`$,
so the sizes agree in this case too.

Leave a smallest A group last among the A groups. Put the chosen
pair immediately before it and the remaining $`K=b-2`$ C groups
after it. Moving this last A across the pair shifts its odd block
by 2 modulo four. The sum of colors over all unmarked positions
changes by one, hence so does the sum over marked positions.
The negative requests are at $`-3,-2`$.

If a C group after the last A has at least four earlier leaves,
put it first after that A. Then $`c_0\ge3`$ and we are done by
[the short prefixes][rows]. Otherwise the first $`K`$ counts
are ones. Suppose at least four active members precede the chosen
pair. Thus four positive even counts follow the ones. Use the
following rows.

| $`K`$ | Row |
|---|---|
| 0 | The third additional prefix above |
| 1,2 | The short row with $`c_2,c_3,c_4\ge2`$ |
| 3 | The short row with $`c_3,c_4,c_5\ge2`$ |
| 4 or more | The long row at $`x=\max(6,K)`$ |

This leaves fewer than four active members preceding the pair.
If $`a\ge5`$ this is impossible. If $`a=4`$ all A groups must
have size 1 by the choice of a smallest group. But then the
marked block originally started at 4 and passed. Thus $`a=3`$
and all three A groups have size 1.

## Three singleton groups

Now $`K`$ is even. We finish immediately with the long row at
$`x=K`$ if $`K\ge6`$. So take $`K=0,2,4`$. After the $`K`$
ones come two positive even counts. If any A member has at least
four children we can place it first among those three A groups.
Then $`c_K\ge3`$ and the corresponding short row works. Assume
all three A members have two children.

Let $`s`$ be the active size of the chosen C pair together. The
last A member is at $`x=K+2+s`$. If $`s=2`$ then $`x=K+4`$.
Use the fourth additional prefix when $`K=0`$, and the long row
at $`x`$ otherwise.

Suppose $`s\ge6`$. If any member of the pair has at least three
children place it first in that pair. For $`K=0`$ take the short
row for $`c_2\ge3`$ with $`q=0`$. For $`K=2`$ use the short row
for $`c_2,c_3,c_4\ge2`$ and for $`K=4`$ take the long row at 6.
Otherwise every count of the pair is one. Since $`s\equiv2\pmod4`$
we have exactly [the separated counts](#two-separated-counts)
with $`k=K`$. This completes the proof. $`\square`$

## Verification

```sh
uv run scripts/labeling-conjectures/check_odd_active.py
```

The [checker][code] verifies the additional rows, the cuts for
pairs and the four-entry insertion. It also builds and checks
actual labelings. The proof uses the finite rows and identities.

[thesis]: https://arxiv.org/pdf/1403.1564#page=86
[passes]: graceful-early-leaves.md
[one]: graceful-one-group.md
[stop]: graceful-one-group.md#stopping-the-return-early
[rows]: graceful-one-group.md#two-parents-still-to-serve
[different]: graceful-one-group.md#two-groups-of-different-marks
[code]: ../scripts/labeling-conjectures/check_odd_active.py
