# A gap with two parents of large multiplicity

- [The two tests](#the-two-tests)
- [Putting away pairs](#putting-away-pairs)
- [A small balanced list](#a-small-balanced-list)
- [Two copies of an interval](#two-copies-of-an-interval)
- [When the number of reflections is odd][odd]
- [How large the bounds are](#how-large-the-bounds-are)
- [Examples and the choice of gap](#examples-and-the-choice-of-gap)
- [Checks](#checks)

## The two tests

We are inserting leaves in [one gap][mixed] in a graceful order
on $`[0,m]`$. Its crossing lengths are $`[k,m]`$. For a gap before
$`g`$ and $`n`$ requests, number the new places and the missing
lengths $`[k,k+n-1]`$ from zero. We must use each place and length
once. The rule for place $`i`$ at old parent $`p`$ gives

```math
\begin{array}{lll}
T_d(i)=i+d, & d=g-k-p,       &p<g, \\[2pt]
R_d(i)=n-1-i+d, & d=p-(g+k-1), &p\ge g.
\end{array}
```

Write $`L,R`$ for the multisets of translation and reflection
offsets. Suppose all offsets are in $`[-D,D]`$ with $`D\ge1`$.
We require many copies of the identity $`T_0`$ and of one
reflection $`R_f`$. The latter can have **any** offset.
The following tests are exact once these two counts are large
in terms of $`D`$. Other counts can be arbitrary, including zero.

Call the data **balanced** if we can sign the individual offsets so
their signed sum is zero and the two signs occur equally often among
the reflections. Copies at a given parent may take different signs.

**Completion.** Require an even sum of the constants, that is,

```math
\sum L+\sum R+(n-1)|R|\equiv0\pmod2.
```

If every reflection constant $`n-1+d`$ is odd and all translation
offsets are even, require balance as well. These are the only
conditions to complete the insertion.

**Further insertion.** Fix an old right parent of offset $`e`$,
possibly outside $`[-D,D]`$. To keep a gap for it between two
leaves at the left parent of offset zero, the exact conditions are
balance and $`n+e`$ even. This gap takes arbitrarily many further
leaves.

### Sufficient multiplicities

For both tests take at least $`16D`$ copies of $`R_f`$. Put

```math
W=16D+1,\qquad
B=\left\lfloor
 \frac{\log(2W)+22D\log(1+(\rho-1)/(8D+1))}{\log \rho}
 \right\rfloor,
```

using any $`\rho>1`$, for example $`\rho=2`$. It suffices to have
the following number of copies of $`T_0`$.

| Test | Copies |
|---|---|
| Completion | $`4D+2WB+8D+1`$ |
| Further insertion | $`4D+2WB+\lvert e\rvert+2`$ |

In particular $`O(D\log(2D)/\log\log(3D))`$ copies suffice, plus
$`|e|`$ for a further insertion. Take $`\rho=\log(2W)`$.
These bounds favor many requests at distant parents. Compare the
[earlier bounds][mixed] in terms of the **sum** of absolute offsets.
For $`D=1`$ there are [much smaller bounds][six].

### Necessity

The parity test follows by summing the outputs modulo two. If every
reflection reverses parity and every translation preserves it then
every permutation cycle has an even number of reflections. The
composition on that cycle is a translation fixing a point, hence
the identity. Its signed sum of offsets is zero, with alternating
signs among reflections. This gives balance.

For the further insertion, [the cut calculation][second] forces
the gap after $`(n+e)/2`$ places. Translations must stay on their
own side and reflections must change sides. Every cycle again
has an even number of reflections, giving balance. Conversely
these side conditions suffice for the cut.

## Putting away pairs

We will single out a short list of requests, leaving even numbers
of every type outside it. Keep all $`T_0`$ requests available for
now. Have at least $`4D`$ copies each of $`T_0,R_f`$ outside the
short list. We can use all the remaining pairs other than $`T_0`$
at a cost of just $`4D`$ copies of $`T_0`$.

Use the [grid walk][walk] on labels and lengths both initially
$`[0,n-1]`$, with reference $`n-1`$. The walk starts at $`(0,0)`$.
A vertical step at abscissa $`-d`$ uses $`T_d`$, a horizontal
step at ordinate $`-d`$ uses $`R_d`$.

Walk vertically from 0 to $`-D`$, then to $`D`$ and back to zero.
At ordinate $`-f`$ interrupt this by the analogous horizontal trip,
returning to the same point. This uses $`4D`$ of each specified
type. We have visited every line of interest, so insert a step
and its reverse as often as needed to use all the remaining pairs.

Because the walk is closed it removes equal numbers of places
from both ends and the same numbers of lengths from both ends.
The remaining intervals coincide. After renumbering, the offsets
are unchanged and the size has decreased by an even number.
All the steps respect the side condition for a cut in what remains.
Indeed a translation uses the same end of both intervals and a
reflection uses opposite ends.

## A small balanced list

First suppose we have balance. Choose signs on identical pairs
oppositely, ignoring $`T_0`$. This leaves at most $`2D`$
translations and $`2D+1`$ reflections to sign. There are evenly
many remaining reflections. Pair them arbitrarily and use opposite
signs in each pair. The difference in a pair is at most $`2D`$
in absolute value. Choose its sign and the signs of single
translations successively to oppose the running total.
The final signed sum $`S`$ has $`|S|\le2D`$.

To reach a valid signing, we can flip some translations and exchange
signs on pairs of oppositely signed reflections. Each occurrence
need be touched at most once. Each change in the sum is twice an
integer of absolute value at most $`2D`$. Choose a shortest sublist
of these changes whose halves sum to $`-S/2`$. If there are $`l`$
flips and $`r`$ exchanges retained, then

```math
l+r\le4D-1.
```

Indeed when $`S\ne0`$, append $`S/2`$ to the selected halves.
This is a minimal nonempty zero-sum list. Order it by opposing
the running sum, starting positive. All partial sums before the
return are distinct and lie in $`[1-2D,2D]`$, including the initial
zero. For $`S=0`$ no changes are needed.

Keep the single occurrences and both members of any original pair
touched by a retained change. We have at most

```math
t=2D+2l\quad\text{translations},\qquad
r'=2D+1+4r\quad\text{reflections}.
```

At most $`1+2r`$ copies of $`R_f`$ are among them since exchanging
identical offsets has no effect. The discarded pairs are balanced
individually.

### Arranging the signs

In coordinates $`X=2i-(n-1)`$ the actions are
$`X\mapsto X+2d`$ and $`X\mapsto-X+2d`$ respectively.
Pair each negative reflection with a positive one. Applying the
two successively contributes their signed sum to the translation
in units of two. A negative translation sign can also be realized,

```math
R_f,\ T_d,\ R_f\quad\text{acts as}\quad T_{-d}.
```

Reverse all signs if necessary so at most half the translation
signs are negative. Take the extra $`R_f`$ requests in pairs from
the supply. Our short list now has at most $`2t+r'\le22D`$ entries,
of which at most $`1+2r+t\le10D`$ are $`R_f`$. This leaves enough
for the grid walk.

Each single action, pair, or triple just described acts as a
translation by twice a number in $`[-2D,2D]`$. Their sum is zero.
Order these units by opposing the running sum as above. Starting
at a formal variable $`X`$, the successive values have the form

```math
\epsilon(X+2j),\qquad \epsilon=\pm1,\quad |j|\le3D.
```

At unit boundaries $`|j|\le2D`$. Within a pair the intermediate
index differs from the starting one by at most $`D`$. Within a
triple use the starting index for the first intermediate point
and the ending index for the second, shifting each by $`-f`$.
We end at $`X`$. We may therefore split at repeated formal values
to obtain simple cycles of pairs $`(\epsilon,j)`$.

## Two copies of an interval

We allow $`-4D\le j\le4D`$, leaving room for the argument below.
Crucially we may add the same integer to all indices $`j`$ on
any one cycle. This replaces the formal starting variable by a
translate and respects every step, including the reflections.
Apply the [packing lemma][pack] with two types $`\epsilon=\pm1`$
and $`h=q=8D+1`$. At most $`B`$ copies are needed, each on
$`W`$ sites of each type. Added loops are requests at $`T_0`$.

To realize these copies choose $`W`$ consecutive **absolute**
values of $`X`$ of the correct parity for each copy, with spacing
two. Use the two signs for the two types. Each copy is then an
actual permutation. Use disjoint sets of absolute values going
in from the two ends. Since we have $`2WB`$ places paid for by
identities alone, all these permutations fit. Fill any remaining
places with identities.

For the further insertion leave the middle $`|e|+2`$ places for
identities. This is possible since $`n+e`$ is even and the closed
walk changes the size by an even number. Translations stay on the
same side of this interval and reflections switch sides. We have
the desired gap in it. This proves the balanced case. $`\square`$

## When the number of reflections is odd

For completion alone assume the parity test holds and some reflection
constant is even or some translation offset odd. We may have no
balanced signing. Leave one of each nonidentity type of odd count
on the short list. Retain a pair of an exceptional type just
mentioned if none was kept. If there are no reflections yet, keep
a pair of $`R_f`$. The remaining counts outside the list are even,
apart from the unused identities.

We can split the short list into at most two lists, each with
**odd** reflection count and even sum of constants.

- For odd reflection count use the entire list.
- Otherwise take one even reflection constant on its own, or
  an odd reflection constant together with an odd translation.
  This leaves the second list with the required parities.

In each list start with the translations. Negate some by inserting
pairs of $`R_f`$ as before, now choosing the signs so each new step
opposes the running sum. Do the reflections of the original list
last in order of increasing offset. We have retained at most
$`2D+2`$ translations, $`2D+5`$ original reflections, and at
most $`2(2D+2)`$ more reflections. The total is at most $`22D`$.
At most three of the original retained reflections can have type
$`R_f`$, so the supply again covers the grid walk.

Each resulting word acts on places as an integral reflection with
even constant, so it has a fixed place on the integer line. In
the $`X`$ coordinates the translation part moves by at most
$`2D`$ at unit boundaries and $`4D`$ midway. The alternating sum
of an odd prefix of the sorted offsets lies between its first and
last entry. For an even prefix its absolute value is at most $`2D`$.
Thus the full composition has the form $`X\mapsto-X+2b`$ with
$`|b|\le2D`$. Starting at its fixed point gives a closed walk
wholly inside $`[-8D,8D]`$.

Split these walks at repeated vertices. Cycles with an even number
of reflections act identically on the entire line. Keep **one**
simple odd cycle from each walk, setting aside even words. To
do this, at each split of an odd word keep the odd part and set
aside the even part, without splitting the latter further.
If the two retained odd cycles meet, join them at a common place
and set aside the resulting even word too. Any odd cycles left
are disjoint and can stay at their original central places.

Every word set aside lifts to a closed walk on two copies of
$`[-4D,4D]`$. Indeed, along it let $`\epsilon`$ start at 1 and
flip after a reflection. Write the actual coordinate as
$`\epsilon(\eta+2j)`$, where $`\eta=0`$ or 1 is its common
parity. Then $`|j|\le4D`$, and replacing $`\eta`$ by a formal
variable gives the same actions. We can split and pack these
cycles exactly as above, reserving the middle $`8D+1`$ places
for the odd cycles and any remaining identities. For even size
the extra place needed for symmetric reservation is available
by parity. This proves the completion test. $`\square`$

## How large the bounds are

There is a genuine asymmetry when only **one** parent has many
leaves. Take $`t`$ copies of $`T_D`$ for even $`t`$, two of
$`R_0`$ and $`w`$ identities. The data are balanced. In any
completion the translations move by $`Dt`$ in total. The two
reflections can compensate by at most $`2(n-2)`$, their combined
decrease at the last two places. Hence

```math
w\ge (D-2)t/2.
```

This grows without bound at fixed $`D>2`$. The example occurs
already at the central cut of an alternating path with sufficiently
many labels on the left. In particular the theorem cannot just
discard the hypothesis on the number of reflections.

### An extreme choice of the second parent

If both heavily used parents have offset zero, take $`f=0`$.
With $`|R|`$ even the balance condition becomes particularly simple.
Ignore all zero offsets, on either side. We need to sign the
remaining integers to make their sum zero. This is necessary.
For sufficiency put opposite signs on equal pairs of each type,
signing the unpaired entries to keep the total in $`[-D,D]`$.
As before at most $`2D-1`$ single flips restore sum zero if a
solution exists. The excess of one sign among nonzero reflections
is at most $`2D+2(2D-1)`$, so the zero reflections can equalize
the sizes. This uses the available multiplicity and the even
reflection count.

## Examples and the choice of gap

In an $`\alpha`$-labeling every edge crosses the same gap. The
offsets start at zero on each side. Suppose that the adjacent
parents have the two large counts. If there is any request at
offset 1, the extra condition in the completion test cannot arise.
Write $`P=|L|`$, $`Q=|R|`$. A graceful extension within the block
then exists exactly when

```math
\sum L+\sum R+PQ\equiv0\pmod2,
```

since $`n=P+Q`$. For a further insertion at the right parent of
offset zero, both $`P,Q`$ must be even. It suffices in addition
to be able to split the nonzero offsets into two equal sums.
For instance, we may use any even counts at all other parents.

One can sometimes change a failed parity **before** using the
test. At the leftmost vertex, of label 0 and offset $`g-1`$, hold
one requested leaf back. This toggles the expression above if
$`g-1+Q`$ is odd. Complete the others and append that leaf at the
new maximum. Similarly with the rightmost vertex of offset $`m-g`$
use $`m-g+P`$ odd, reflecting to append the leaf. The reduced
instance must still meet the multiplicity and offset assumptions.
This keeps the relative order of the core but uses two gaps.

The same parity adjustment works for other working gaps with the
actual offsets at the extremes. The theorem makes no assumption
that the old tree has small order. The offset bound is only for
the parents of the **new** leaves.

## Checks

[The script][script] tests the sign reduction, construction of
the walks and actual assignments of all labels and lengths. The
bounds are sufficient and were chosen for the proof. They are
not intended to be sharp.

```sh
uv run scripts/labeling-conjectures/check_two_anchors.py
```

[odd]: #when-the-number-of-reflections-is-odd
[mixed]: graceful-mixed-gaps.md#two-sides-of-a-cut
[second]: graceful-mixed-gaps.md#leaving-a-gap-for-a-specified-vertex
[six]: graceful-six-parents.md
[walk]: graceful-center-walks.md#the-two-coordinates
[pack]: graceful-padding.md#separating-overlapping-cycles
[script]: ../scripts/labeling-conjectures/check_two_anchors.py
