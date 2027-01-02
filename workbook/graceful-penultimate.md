# Moving the last parent past leaves

- [The choice of one or two positions](#the-choice-of-one-or-two-positions)
- [The remaining word](#the-remaining-word)
- [One empty position](#one-empty-position)
- [Two empty positions](#two-empty-positions)
- [A single missing child slot](#a-single-missing-child-slot)
- [A single extra parent](#a-single-extra-parent)
- [Returning to diameter six](#returning-to-diameter-six)
- [Verification](#verification)

## The choice of one or two positions

Consider the [last level problem][last]. Number the parents starting
at 0. With $`N`$ children we need to match each label index
$`x\in[0,N)`$ to a different length index $`y\in[0,N)`$. A parent
at $`j=2i`$ gives $`y=x+i`$, one at $`j=2i-1`$ gives $`y=N-1-x+i`$.
The counts give the required number of matches at each parent.
We can leave out unused parents at the end.

Start with $`n`$ positive counts whose last entry is 1. We may
move that last entry one or two places to the right, inserting
zeros. For example, $`(2,1,1)`$ fails, but $`(2,1,0,0,1)`$ works.

**Theorem.** One of these three lists always works. Use the
original list if it passes the [parity test][last], namely

```math
\sum_j c_j \left\lfloor\frac{j+p}{2}\right\rfloor=0
\pmod 2,\qquad p=N\bmod 2.
```

Otherwise move the 1 by one place if $`p\equiv n\pmod2`$ and by
two places otherwise.

The move changes the test by one, so we need only prove sufficiency
for the resulting lists. We use [the positive case][last] for the
original list. Each construction gives a strictly positive
coefficient in the corresponding permanent.

There are limits on enlarging the final count. For instance
$`(2,1,2,0,3)`$ passes the parity test and has no placement.
Here $`N=8`$ and all increments $`y-x`$ are nonnegative except
possibly at the request at position 1. Its one increment is at
least $`8-2\cdot7=-6`$, whereas the other increments sum to 8.

## The remaining word

We use the [move rule][rule] on an initial interval of positive
counts. The baseline is one request per position. Every other
request is an extra. We retain a cursor at the first unserved
baseline position. The two row lists of each piece are high and
low, relative to that cursor. Their child slots are

```math
z=2i-H_i,\qquad z=2t+1+L_t.
```

A piece uses the slots from 0 through one less than its size,
then advances the cursor by $`|H|-|L|`$. At the very end we may
also substitute slot $`N`$ for $`N-1`$ since they give the same
label, where $`N`$ is the size of the whole assignment.

The move rule preserves even size and zero exclusive or on the
two-bit residues of all remaining extras, including those set
aside. In fact each move removes an even list of exclusive or
zero, so the rule works on prefixes of lists with other residues.
For an odd list its exclusive or translates with its entries
modulo four. This follows by adjoining its exclusive or to make
an even list of exclusive or zero.

If the rule cannot finish the interior extras, translate the
first pending position to 0. The cursor is 1. There is an odd
word $`E`$, with its recorded pairs, and possibly one further
position $`b`$. An [ordinary move][rule] using $`E,b,c`$ takes

```math
[1,d]+E+\text{pairs}+[b]+[c]-[d],
```

where the interval is inclusive and a single bracketed position
denotes one request. Here $`d`$ is the largest integer at most
$`c`$ with residue the exclusive or of $`E,b,c`$. The cursor ends
at $`d+1`$. We will always have $`c-3\le d<c`$, so $`b`$ cannot
already close $`E`$. We check the thirteen exceptional words
separately where needed.

## One empty position

In this case we can even allow a positive odd final count at
$`n`$ for one of the two widths below. Position $`n-1`$ is empty.
As in [choosing the width][width], subtract a formal baseline
on $`[0,W)`$ to obtain even size and zero exclusive or. The same
calculation holds with a zero count, using parities of signed
counts. Since $`N\equiv n\pmod2`$, the width is $`n`$ or $`n-2`$.

**Width $`n`$.** Save the pairs at $`n`$ until the end. Run the
rule on the interior $`[0,n-1)`$. Its extras are even in number
and have nonzero exclusive or, that of $`n-1,n`$. Thus we stop
with $`E`$ and a further $`b`$. In the translated coordinates
let $`u`$ denote the hole. Take $`c=u+1`$. We get $`d=u`$.
No exceptional word has $`c-d=1`$. The move cancels the formal
baseline at the hole, supplies the final singleton and ends at
its position. Each saved pair now takes $`H=L=(0)`$.

**Width $`n-2`$.** Here require the final count to be one.
Reserve the last three positions with counts $`A,0,1`$. They
have odd total or nonzero exclusive or, so the move rule on
the other extras stops during a word. Write $`u`$ for the first of
the reserved positions. For $`A`$ odd we have a further $`b<u`$.
For $`A`$ even take $`b=u`$ from the reserved requests. In both
cases take $`c=u+2`$. The remaining odd number of requests at
$`u`$ shows that $`d=u`$. After the move serve those requests
in pairs and then singly at the position just before the cursor,
using $`H=L=(-1)`$ per pair and one final low row at $`-1`$.

The only exceptional words $`Ebc`$ with $`c-d=2`$ and $`b\le d`$
are below. In each $`b<d`$. The lists cover the whole ending
starting at cursor 1 with $`A=1`$, so the local parent indices
are the translated positions minus one. Insert additional pairs
at the [indicated cuts][cuts], latest first. Each triple gives
the parent and the numbers of preceding high and low rows.

| Word | High | Low | Cuts |
|---|---|---|---|
| 025 | 0,1,1,2 | 4,−1 | (2,2,0) |
| 02225 | 0,1,1,1,2 | 1,4,−1 | (1,1,0) (2,2,0) |
| 06669 | 0,1,2,3,−1,5,8,6,5 | 5,4,5 | (6,7,2) (5,8,2) |

## Two empty positions

Reserve the two zeros and the final singleton. The interior is
the first $`n-1`$ positions. Its extras have odd size, so we stop
at $`E`$ with no further $`b`$. In translated coordinates let the
first hole be $`u`$, and $`c=u+2`$. All digits of $`E`$ are below
$`u`$. The exclusive or $`s`$ of the word is congruent to either
$`c`$ or $`c+1`$ modulo four.

Indeed the formal width before translation is $`n-1`$ or $`n+1`$
by parity. The first requires the residue of $`c`$. The second
requires the exclusive or of three consecutive positions ending
at $`c`$, namely the residue of $`c+1`$.

If $`s\equiv c`$, take the last interior baseline request
$`b=u-1`$. We have $`d=b`$, so the move takes exactly the desired
list. Here $`u\ge2`$ since $`u=1`$ would give $`E=0`$ and $`c=3`$.
The only exception with $`c-b=3`$ and $`d=b`$ is 014. Use high
rows $`(0,-1,3)`$ with slots $`0,3,1`$. Slot 3 substitutes for 2.

For $`s\equiv c+1`$ we give two constructions. Both use exactly
the baseline at $`1,\ldots,u-1`$, the word with its pairs, and
one request at $`c`$.

## A single missing child slot

For all words except 0, 022 and 066 take the initial piece for
[a missing child][cap], with the same rule for 056. If $`m`$
is the last digit, the piece supplies the baseline below $`m`$
and the word with its pairs. It leaves a missing child specified
by $`A\equiv s\pmod4`$ with $`m-A\in\{2,3\}`$.

Write $`u-A=2w+1`$. Since $`u-A\equiv1\pmod4`$ and $`u>m`$,
$`w`$ is even and at least two. Set $`q=w+1`$ and $`M=A+q`$.
Then $`M\ge m`$. Supply the intervening baseline through
$`M-1`$. In [the coordinates of Z][cap] the remaining parents
and children are respectively

```math
[0,w)+[w+2],\qquad [0,w)+[-q-1].
```

Use the high rule $`2i-H_i`$ and low rule $`2t-1+L_t`$ in these
coordinates. Take the high parent $`w+2`$ first, then the pairs
$`(j,j+3)`$ for even $`j`$ from 0 through $`w-4`$. Take low
parents $`1,w-2`$. The first high gives $`-q-1`$, the pairs give
$`j+2,j+1`$, and the lows give $`0,w-1`$. This fills the hole
and supplies the entire interval.

## A single extra parent

For 0, 022 and 066 we have $`s=0`$, hence $`u\equiv1\pmod4`$.
Use these whole endings for small $`u`$, with the same convention
on cuts as before.

| Word | $`u`$ | High | Low | Cut |
|---|---|---|---|---|
| 0 | 1 | −1,2 | — | — |
| 0 | 5 | −1,0,1,6 | 3,2 | — |
| 022 | 5 | 0,1,1,2,3 | 6,−1,1 | (1,1,0) |
| 066 | 9 | 0,1,2,3,4,−1,7,5,10 | 6,5,5 | (5,5,0) |

Otherwise set $`w=(u-1)/2`$ and $`q=w+1`$. Thus $`w`$ is even
and at least four and $`q\ge m`$, where $`m`$ is the last digit
of the word. Supply baseline positions through $`q-1`$ and all
pairs at $`m`$, including the pair in the word if there is one.
In coordinates relative to $`q`$ the remaining parents are

```math
[0,w)+[-w-1]+[w+2].
```

Use low parents $`2,w-3`$. For $`w=4,6`$ respectively take

```math
H=(-5,0,3,6),\qquad H=(-7,1,0,4,8,5).
```

To increase $`w`$ by four decrease the first high parent by four,
insert $`0,3,6,1`$ immediately after it and add four to the rest
of the old high parents. This gives exactly the new parent list
as a multiset, including the two lows. The first child increases
from $`w+1`$ to $`w+5`$. The inserted children are $`2,1,0,7`$.
The first low child is still 3. All other children shift by four.
Thus the child interval grows from $`[0,w+2)`$ to $`[0,w+6)`$,
as claimed. This proves the theorem. $`\square`$

## Returning to diameter six

Use the [two passes][early]. If the last active grandchild has
one child and the next two positions belong to its sibling group,
we can finish regardless of the counts on all earlier active
grandchildren. Exchange it with the required earlier leaf.
The labels and lengths down to the grandchildren are unchanged.

**Corollary.** In the setting of [Conjecture 6.1][early] suppose
exactly one group has both active members and earlier leaves.
If this group contains a member with just one child and at least
two earlier leaves, then we can put 0 at the center.

Indeed the group comes last among the groups with active members
in the first pass and first in the second. In part C the first
two earlier leaves are the backward and the next forward step.
In part B they are the first two steps of the last crossing.
Any number of groups of only leaves or of only active members
are allowed.

**More generally**, a B group with at least three earlier leaves
and a member with just one child suffices, with all other groups
arbitrary. Put this group first in B and reserve two of its
earlier leaves. Its final backward step in the active pass
places the chosen member last. Use the two reserved leaves
immediately to go out and back in the group. Continue with the
usual second pass, including the return across C. The chosen
group still has a positive odd number of earlier leaves there.
The last singleton move now applies.

## Verification

```sh
uv run scripts/labeling-conjectures/check_penultimate.py
```

The [checker][script] verifies both tables and the lists of
exceptions, and constructs assignments with actual label and
length indices. It also checks the corollary on small trees.

[last]: graceful-slot-terminal.md
[width]: graceful-slot-terminal.md#choosing-the-width
[rule]: graceful-slot-residues.md#how-to-choose-a-move
[cuts]: graceful-slot-residues.md#three-insertion-identities
[cap]: graceful-slot-residues.md#passing-to-a-single-missing-child
[early]: graceful-early-leaves.md
[script]: ../scripts/labeling-conjectures/check_penultimate.py
