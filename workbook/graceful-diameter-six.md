# Zero at the center of complete diameter-six trees

- [The theorem](#the-theorem)
- [Two walks](#two-walks)
- [Ordinary groups](#ordinary-groups)
- [Four even groups](#four-even-groups)
- [How to read the certificates](#how-to-read-the-certificates)
- [Inserting at different positions](#inserting-at-different-positions)
- [The remaining cases](#the-remaining-cases)
- [Earlier leaves](#earlier-leaves)
- [The leaf reduction](#the-leaf-reduction)
- [Verification and sources](#verification-and-sources)

## The theorem

Root a tree of diameter six at its center. Call it **complete** when
all leaves are at distance three from the center. The children of
each vertex at distance one form a *group*. An even group has an
even number of vertices. All other groups are called ordinary.

**Theorem.** If the tree is complete, the center has odd degree and
the number of even groups is a multiple of four, the center can
receive 0 in a graceful labeling.

A graceful labeling of a tree with $`m`$ edges uses the vertex
labels $`[0,m]`$ and the absolute edge differences $`[1,m]`$, each
once. For instance the five groups could have the following lists
of numbers of leaf children.

```math
(1,1),\quad (3,5),\quad (4,6),\quad (2,8,4,2),\quad (5).
```

This has four even groups. The statement for four is the **complete
case** of [Superdock's Conjecture 6.2][conj]. The conjecture as
stated also allows earlier leaves. We use positivity twice, both
for the group sizes and for their entries.

The case of no even groups is [2, Theorem 4(a)]. For four groups
of size two see [3, Theorem 5.1]. The latter proof exploits the
different ways a transfer can divide eight positions into four
pairs. Here we allow arbitrary even sizes and repeat the argument
on different sets of four. The main issue is keeping siblings
together at their prescribed parent even when their labels are
interleaved.

Our proof uses two [grid walks][walk], short certificates and a
polynomial identity that extends each certificate to unbounded
sizes. We give the [entire finite table][table] and a
[checker and construction][script]. A [different proof using
simultaneous placements](graceful-balanced-six.md) also covers
two modulo four even groups when the center degree is at least
five. A [rank argument](graceful-even-centers.md) covers even
center degree at least six with an odd number of grandchildren.
For an odd number of grandchildren [short
tables](graceful-small-centers.md) give the conclusion for center
degrees three and four as well.

## Two walks

Write the degree of the root as $`2k+1`$. Give it 0 and place the
parents of the groups in the slots

```math
m,1,m-1,2,\ldots,k,m-k.
```

Unused labels and lengths both form the interval $`[k+1,m-k-1]`$.
For intervals $`[a,b]`$ and $`[l,h]`$ of remaining labels and lengths,
respectively, keep coordinates

```math
(x,y)=(a-l,m-a-h)=(b-h,m-b-l).
```

They start at $`(0,0)`$. Each step gives one child to a parent as
follows.

| Step | Parent | Label | Length | Coordinate change |
|---|---|---|---|---|
| R | $`m-y`$ | $`a`$ | $`h`$ | $`x+1`$ |
| L | $`m-y`$ | $`b`$ | $`l`$ | $`x-1`$ |
| U | $`x`$ | $`b`$ | $`h`$ | $`y+1`$ |
| D | $`x`$ | $`a`$ | $`l`$ | $`y-1`$ |

These identities follow by substitution. Removing the indicated
endpoints preserves the interval condition. No length or label
can repeat.

**Local convention.** A walk on $`n`$ slots starts at $`(0,0)`$.
A horizontal step in row $`y`$ uses slot $`2y`$, a vertical one
in column $`x`$ uses slot $`2x-1`$. Only indices $`0,\ldots,n-1`$
may be used. Call the walk *repeatable* if it ends at

```math
d(n)=(\lceil n/2\rceil,\lfloor n/2\rfloor).
```

We may then concatenate another walk. Translate its start to
$`d(n)`$ and interchange the axes if $`n`$ is odd. Indeed the
second walk now uses exactly the same slot indices increased by
$`n`$. We call a walk *terminal* if we impose no end condition.

**First walk.** Use a repeatable walk on the $`2k+1`$ slots of
level one, once per child in the groups. The children take labels
from the two ends of the interval. Put them in slot order

```math
k+1,m-k-1,k+2,m-k-2,\ldots
```

starting at index 0. R and D take successive even slots, U and L
successive odd ones. After any prefix the difference of the numbers
taken from the two ends is $`x-y`$. Thus after a repeatable part
we have filled a consecutive prefix of slots, since $`x-y`$ is 0
or 1. If the axes were interchanged for a part, its slot order
starts at the high end as required. Hence for a part in isolation
we always use R and D for even slots.

**Second walk.** The first walk ends at $`(k+1,k)`$. An axis
interchange and translation therefore give the local convention
for level two, starting at the low end. Now use a terminal walk
giving each level-two vertex its required number of leaves.
At a visit to a slot one may add any number of steps in opposite
pairs, RL or UD. Thus it suffices to use a slot once or twice
according as its count is odd or even. Write `o` and `e` for
these requirements.

Both walks together use exactly the available labels and lengths.
The order of the groups and the order within each group are free.
It suffices that the entries on the slots **belonging to each
group** have the correct parities, since we can then put in the
actual counts by the opposite pairs.

## Ordinary groups

For an ordinary group of size $`2j+1`$ use $`(\mathrm{RL})^j\mathrm R`$
in local coordinates in the first walk. It takes consecutive slots.
For the second walk we will order the entries of all ordinary
groups as a repeatable part followed by $`r`$ copies of `e`,
$`0\le r<4`$. Here is a short version of the reduction in [1, §3.8]
and [3, Lemma 2.1]. Each line is repeatable, as the slot rule shows.

```text
o          R
eeee       RRULUDRU
eoooe      RRULURR
eeooee     RUDRURULRU
eooeeooe   RRULURURDRUU
eeeooeeoe  RUDRURRULURLURR
eeoeooe    RRULUURDRUR
```

Set aside the pure `e` groups for the end. Among the others a
group with its number of `e`'s divisible by four is repeatable by
itself. For residues 1, 2 and 3 reduce to

```text
X = ooe       Y = oee       Z = ooeee
```

by setting aside extra `o`'s and blocks `eeee` within each group.
Pair off equal types, then pair any remaining X and Z. Use the
following rows. A bar separates groups. The last column gives
the repeatable part and any remainder.

```text
XX   eoo|oeo      eoooe o
YY   eeo|oee      eeooee
ZZ   eeeoo|eeoeo  eeeooeeoe o
XZ   eoo|eeooe    eooeeooe
XY   eoo|oee      eoooe    + e
YZ   eeo|eooee    eeoeooe  + e
```

At most one X or Z and at most one Y remain after the first four
rows. Use one of the last two rows if both remain. Insert the
extras of the first group at the start, and those of the second
after the first repeatable word in the last column. This position
still belongs to the second group or one of its ends.

For a single group left over put all its `o`'s before its `e`'s.
Append the pure `e` groups, take out blocks `eeee` and leave the
last $`r`$ entries. We can finish a run of `e`'s of any length by
taking one step per slot, alternately R and U, then retracing
the steps. This proves the theorem when all groups are ordinary.
The parity of $`r`$ is the parity of the total number of `e`'s,
since all the repeatable words in the table have even totals.

## Four even groups

Describe a group by the pair $`(p,q)`$ of numbers of `o` and `e`
entries. We may reduce it by multiples of $`(2,0)`$ and $`(0,4)`$.
For even groups use the following representatives. Read the
conditions in order.

| Condition | Type | Representative |
|---|---|---|
| $`q\equiv1\pmod4`$ | B | $`(1,1)`$ |
| $`q\equiv3\pmod4`$ | E | $`(1,3)`$ |
| $`q\equiv2\pmod4`$ | C | $`(0,2)`$ |
| $`4\mid q,\ p>0`$ | A | $`(2,0)`$ |
| $`4\mid q,\ p=0`$ | D | $`(0,4)`$ |

Here is what the first two sections of the [table][table] supply
for each multiset of four types. In each case the first walk is
repeatable. The marks in the table allow **all** the removed
entries to be restored in their own groups.

1. For the 38 multisets having an even number of B and E combined,
   there are 33 repeatable solutions for the second walk. The five
   cases left are `AACD`, `ACCC`, `BBCC`, `CCCD`, `CDDD`.
2. For the other 32 multisets we may put the ordinary groups
   first and use a terminal solution taking the $`r`$ remaining
   `e`'s **before** the new slots in the second walk. All four
   values of $`r`$ are covered except $`r=2`$ for `AAAB`, giving
   $`32\cdot4-1=127`$ rows.

**Reducing to four.** Among any eight even groups there are four
admitting one of the 33 repeatable solutions. Indeed if at least
four belong to B or E, use four of those. Otherwise at least five
belong to A, C or D. Take four of these with an even number of C,
possible by pairing within C and within its complement. This
avoids all five exceptions.

Concatenate such solutions until four even groups remain.
The number of ordinary groups is odd, so at least one is available.
For the final four we can put a repeatable solution before the
ordinary groups or a terminal one at the end. We explain how to
check the finite table and then deal with the exceptions.

## How to read the certificates

A row has a sign or digit, the types in **slot order**, and the
two walks. A plus sign requires both walks to be repeatable. A
digit is $`r`$ and permits the second walk to be terminal. For
example the first row reads

```text
+AAAA R.RU.LUDRU R.UR.URURU
```

Ignore dots at first. Using the slot rule on `RRULUDRU` gives the
level-one parents of the eight new slots in order

```text
0 3 0 2 1 1 2 3
```

since R and D take slots $`0,2,4,6`$ in succession and U and L
take $`1,3,5,7`$. Each of these eight slots is used once in
`RURURURU`, giving four groups of type A.

In a digit row add $`r`$ to each of these new slot indices, using
the first $`r`$ slots twice each in the second walk. These are
the pending entries in the ordinary part. Translate and interchange
axes independently for the two walks when concatenating. Their
preceding parts have lengths in **slots** equal to the number of
preceding groups and the number of preceding entries less $`r`$,
respectively.

**Dots.** Pair the dots in order. At a dot after $`a`$ moves in
the first walk, the slots already taken are exactly
$`[r,r+a-1]`$. At the corresponding dot the second walk has
finished precisely the first $`r+a`$ slots and reached $`d(r+a)`$.
If the first walk stands at $`(x,y)`$, we can add RL in group
$`2y`$ or UD in group $`2x-1`$, whenever that group exists.

- For two `o`'s take one such pair. Insert `RU` in the second walk.
- For four `e`'s take two such pairs. Insert `RRULUDRU` there.

Use the axis interchange in the second walk for $`r+a`$ odd.
The first walk returns to the same point. The second advances by
$`(1,1)`$ or $`(2,2)`$, and the old suffix on each level still
fits. Every group is available at some dot. In the displayed row,
the first dot serves groups 0 and 1, the second groups 2 and 3.

These rules give a direct check of all dotted rows. To state the
finite calculation explicitly, use the following procedure on each
row, with $`r=0`$ for a plus sign.

```text
Index R,D of the first walk by r, r+2, ...
Index U,L of the first walk by r+1, r+3, ...
For each such index j store the parent of its step.
Count visits c[j] of the second walk to slot j.
Check the endpoint rules, the ranges and the dot conditions.
Check c[j] = 2 before r and c[j] in {1,2} everywhere else.
For each parent count its j with c[j] = 1 and with c[j] = 2.
Compare that pair with its type.
```

The last five rows have explicit insertion instructions in place
of dots. For these we need a more flexible argument.

## Inserting at different positions

Write $`c_j`$ for the required counts, here 1 or 2, in the second
walk. For the base row the polynomial $`\sum c_j z^j`$ is the sum
of $`z^j`$ over its steps in slot $`j`$.

Choose points after $`a,b`$ steps of the two walks respectively.
Let $`F`$ be the part of the required polynomial on the first
$`r`$ slots and the slots assigned in the first $`a`$ steps.
Let $`G`$ be the actual polynomial of the first $`b`$ steps of the
second walk. Here $`F`$ and $`G`$ may differ.

An instruction `i:a:b:W` calls for $`k`$ opposite pairs in group
$`i`$ at step count $`a`$, with $`k=1`$ for two `o`'s or $`k=2`$
for four `e`'s. Take RL for even $`i`$, UD for odd $`i`$. The new
slots are the next $`k`$ of each parity. Write $`P`$ for the sum
of $`kz^j`$ on these slots. In the second walk insert `W` after
$`b`$ steps. It must advance by $`(k,k)`$. Write $`Q`$ for its
step polynomial at that position.

**Identity.** The insertion works if and only if

```math
Q-P=(1-z^{2k})(F-G).
```

Indeed both suffixes move up by $`2k`$ slots. The new difference
of the required and actual polynomials is
$`(1-z^{2k})(F-G)+P-Q`$. This also proves **arbitrary repetition**.
At this or any later pair of cuts the prefix difference is now
$`z^{2k}`$ times its old value, since the total difference is
zero and both suffixes shifted. The next $`P`$ and $`Q`$ shift by
the same factor. The instructions in each row are nondecreasing in
both $`a`$ and $`b`$, so we can apply each as often as needed.

For instance, in the `2AABA` row use `0:0:3:RU`. The initial two
`e`'s give $`F=2+2z`$. The second walk starts `RUD`, so
$`G=1+2z`$. We have $`P=z^2+z^3`$, while the inserted `RU`
starts at $`(1,0)`$ and gives $`Q=1+z^3`$. The difference is
$`1-z^2`$. The two new `o`'s can therefore be inserted at this
point whatever their positive odd leaf counts.

## The remaining cases

For some groups we keep a few of the extra entries when taking
the representative. The additional types in the table are

```text
F (2,2)   G (2,4)   H (1,5)   I (1,2)
J (1,4)   K (3,0)   L (1,0)
```

For the five rows without dots the groups are more restricted.
A and K have only odd entries, C and D only even ones. B has
just one even entry and L is a single odd entry. The instructions
in those rows therefore need only add `o` pairs to A, B and K,
`e` quadruples to C and D, and nothing to L.

**AAAB at residue two.** If some group has at least four even
entries, change one such A to G or the B to H. Use `2AABG` or
`2AAAH`, writing types in sorted order to find the row. Otherwise
there is just one even entry in total. Use the `2AABA` row with
the polynomial identity.

**BBCC.** All four terminal rows are in the third section of the
table.

**ACCC, AACD, CCCD, CDDD.** If any C has odd entries, change one
such C to F. If any A has even entries, we may instead change
one such A to G. The resulting six possibilities all have
repeatable dotted rows. So assume every group here has a single
parity.

- For `CCCD` and `CDDD` put the ordinary groups first. For the
  four even groups take `RRULUDRU` in the first walk, adding
  opposite pairs as required. Only `e`'s remain for the second
  walk. Finish by retracing.
- For `ACCC` take the repeatable `+CCAC` row.
- For `AACD` with an odd total number of `e`'s in the ordinary
  groups, $`r=1`$ or 3. Both terminal rows are supplied.
- Suppose instead that the total is even. Since there are an odd
  number of ordinary groups, some ordinary group has an odd number
  of `o`'s. Take it together with the four. Its number of `e`'s
  is even. If positive, use I or J according as this number is 2
  or 0 modulo four. With no `e`'s and at least three `o`'s use K.
  The table supplies repeatable rows for all three choices.
  With just one `o` use L. Removing it leaves an even total
  number of `e`'s among the other ordinary groups. Put those
  first, possibly none. The rows `0AACDL` and `2AACDL` cover
  both possible remainders.

This exhausts the cases. Fill in the actual numbers of leaves as
in the [two walks](#two-walks). The tree is graceful with the
prescribed center at 0. $`\square`$

## Earlier leaves

For all groups odd we can also [place all earlier leaves
last](graceful-early-leaves.md) and test a single parity. The
separate construction there treats the example in Conjecture 6.1.
That conjecture holds whenever the positive active sizes are all
[odd](graceful-inactive-groups.md) or all
[even](graceful-even-active.md). With both parities present,
[one sufficient condition](graceful-mixed-pairs.md) is that in
each group of odd active size, all active members have even
child counts.

There is room for some leaves at distance two. Start with any
solution above, **keeping its order of groups**. Count the
level-one parents backwards from the last, starting at 0.
Prescribe $`2h_j`$ extra leaves at parent $`2j`$, $`0\le j\le k`$,
and $`2v_i`$ at parent $`2i-1`$, $`1\le i\le k`$. These numbers
may vanish.

**Excursion lemma.** We can give every parent an arbitrary
positive even number of extra leaves. More generally we can do
this on just a suffix of the groups. The following test admits
other subsets.

Let $`A`$ be the largest $`i`$ with $`v_i>0`$, $`B`$ the largest
$`j`$ with $`h_j>0`$, taking 0 for an empty set. On the grid
$`[0,A]\times[0,B]`$, allow $`h_j`$ horizontal edges on row $`j`$
and $`v_i`$ vertical edges on column $`i`$. Take $`v_0=0`$.
It suffices to have a path from $`(0,0)`$ increasing one coordinate
at a time, ending at some $`(s,t)`$, with two more straight
segments to $`(A,t)`$ and $`(s,B)`$, all together within the
allowances.

Indeed enlarge $`m`$ to count the extra leaves. Between the two
walks go out and back along each edge of this tree of segments,
using coordinates

```math
(i,j)=(k+1-x,k-y).
```

At the end of the first walk these are $`(0,0)`$. A horizontal
move on row $`j`$ uses parent $`m-(k-j)`$, whose reverse index is
$`2j`$. A vertical move in column $`i`$ uses $`k+1-i`$, of index
$`2i-1`$. The trip visits every required row and column. Spend
any remaining allowance by stepping out and immediately back at
a visit, one pair per unit. The second walk starts at its old
coordinates and the slots taken by the first walk are unchanged
relative to their respective ends. This proves the test.

For a suffix just advance alternately along the two axes, in
reverse parent order, then retrace. For a sparse example with
$`A>0`$, the two inequalities $`h_0\ge A`$, $`v_1\ge B`$ suffice.
Take one horizontal step, then split. So the last two parents
can support arbitrary even counts at the others if they have
enough extra leaves themselves.

There is a quadratic test for the paths with a split. Keep the
largest remaining horizontal allowance on arrival by a horizontal
edge at each grid point. The vertical allowance on that column
is then fresh. Also keep the analogous record for vertical arrivals.
Start with the full allowances at the origin. Propagate in order
of increasing coordinate sum, subtracting one from the allowance
used. Keeping just the best record for each arrival direction is
valid since no move can come back to a row or column once it has
left it. At any point test the two required straight lengths
against the two remaining allowances. This decides existence of
these paths, a sufficient condition for the labeling.

## The leaf reduction

The theorem gives a [working exterior gap][gap] at the center.
It applies in particular when a tree in the [stripping
argument][strip] has such a core and the stripped part starts at
that center. We can put back any caterpillar attached there at
an end of its spine. We can also add any number of direct leaves
at the center, keeping its label 0. The positive entries and
the location of 0 matter. We have no conclusion here for a
specified leaf of the core.

## Verification and sources

[The checker][script] reads the [181 certificates][table]. It
checks the first 160 dotted rows, 16 further dotted rows and five
rows using the polynomial identity. It checks the coefficient
equations as equalities of integer vectors and compares the
set of cases with the required multisets. The subsequent
construction `label(branches, rows)` accepts the actual lists of
leaf counts. Separate examples check that its output has the
prescribed groups, vertex labels and lengths.

```sh
uv run scripts/labeling-conjectures/check_diameter_six.py
```

1. Matthew C. Superdock, *The graceful tree conjecture: a class of
   graceful diameter-6 trees*, senior thesis, Princeton University
   (2013). [Conjectures 6.1 and 6.2][conj]
2. Matt Superdock, [New graceful diameter-6 trees by transfers][old],
   arXiv:1402.6570 (2014).
3. Ziyang Li, [Graceful labelings of a class of complete diameter-six
   trees][li], *Ars Combinatoria* **169** (2026), 183–194.
   [Full text][paper]

[walk]: graceful-center-walks.md#the-two-coordinates
[gap]: graceful-gaps.md#which-gaps-work
[strip]: graceful-caterpillars.md#what-remains-of-a-diameter
[table]: ../scripts/labeling-conjectures/diameter_six.txt
[script]: ../scripts/labeling-conjectures/check_diameter_six.py
[conj]: https://arxiv.org/pdf/1403.1564#page=86
[old]: https://arxiv.org/abs/1402.6570
[li]: https://doi.org/10.61091/ars169-09
[paper]: https://combinatorialpress.com/article/ars/volume-169/graceful-labelings-of-a-class-of-complete-diameter-six-trees.pdf
