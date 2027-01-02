# Keeping a gap while inserting at several parents

- [Two sides of a cut](#two-sides-of-a-cut)
- [Leaving a gap for a specified vertex](#leaving-a-gap-for-a-specified-vertex)
- [Placing the cycles](#placing-the-cycles)
- [Using some of the terminal leaves early][nec]
- [When only completion is required](#when-only-completion-is-required)
- [A bound independent of the counts](#a-bound-independent-of-the-counts)
- [Checks and related results](#checks-and-related-results)

## Two sides of a cut

Start with a graceful order of a tree $`K`$ with $`m`$ edges. The
vertex labels are $`[0,m]`$, and the edge lengths are $`[1,m]`$.
Each is used once. Suppose the gap before $`g`$ works for parent
$`x=g-k`$ on its left. Thus the crossing lengths are exactly
$`[k,m]`$, by the [gap lemma][gap]. We use integer intervals.

Open $`n`$ places in that gap. We want $`w`$ leaves at $`x`$ and
$`t=n-w`$ other leaves at specified old parents. Ignore the order
among siblings. Call the $`t`$ parents, with repetitions, the
*requests*. They may be on **either side**. Can we do this and still
have a gap for inserting leaves at a specified old vertex on the right?

Number the new places and the missing lengths from 0. Thus place $`i`$
has label $`g+i`$ and length number $`j`$ stands for $`k+j`$.
Assigning place $`i`$ to parent $`p`$ gives length number

```math
\begin{array}{lll}
i+d             & d=x-p             & (p<g), \\[2pt]
n-1-i+d         & d=p-(g+k-1)       & (p\ge g).
\end{array}
```

Here $`p`$ is always the **old** label. The two rules are translations
and reflections. At $`x`$ the translation is the identity. We must
assign the requests to distinct places so the rules, with the
identity everywhere else, give a permutation $`\pi`$ of $`[0,n-1]`$.

Let $`L,R`$ be the multisets of offsets $`d`$ of left and right
requests, respectively. Put

```math
E=\sum_{d\in L}|d|+\sum_{d\in R}|d|.
```

Use the following **balance condition**.

- If $`R`$ is empty, require $`\sum L=0`$.
- Otherwise split $`R`$ into two parts of equal size. Give the entries
  of one part sign $`+1`$, the others $`-1`$. Give the entries of
  $`L`$ either sign individually. Require that some such choice have
  signed sum zero.

The second test permits any number of copies of a parent in either
part. For example a left offset 2 and right offsets 1 and 3 work,
using $`2+1-3=0`$.

We first give bounds using $`E`$, which can be large even at
fixed offsets. For [translations alone][pad] there are also
bounds depending only on the span. If one reflection type occurs
sufficiently often, the [two-parent construction][anchors] gives
bounds depending only on the maximum absolute offset for **all**
the other counts, on either side.

## Leaving a gap for a specified vertex

Fix an old vertex $`r\ge g`$ of offset $`e=r-(g+k-1)`$. In the
[leaf reduction][leaf] we take $`r`$ to be a leaf and give it no
requests in the first insertion.

**Theorem.** Suppose $`w\ge E+|e|+2`$. We can fulfill the requests
and insert at $`r`$ between two of the new leaves at $`x`$ if and
only if the balance condition holds and $`n+e`$ is even.

The new gap is after exactly $`h=(n+e)/2`$ places of the block.
One order works for **every** number of further leaves at $`r`$.
Necessity needs no bound on $`w`$. The requirement on the two
neighbors of the gap is part of this equivalence.

For instance take the path in traversal order
$`4,5,3,6,2,7,1,8,0,9`$. The middle gap $`g=5`$ has $`k=1`$ and
$`x=4`$. Give one leaf each to 2, 6 and 8. The offsets are 2 on
the left, 1 and 3 on the right. A further $`w`$ leaves at 4 give
room to keep a gap for the leaf $`r=9`$ whenever $`w\ge13`$ is odd.
Here $`e=4`$, and the three requests can form a single cycle since
the translation by 2 followed by the reflections of offsets 3 and 1
returns to the start.

### Necessity

If the new gap is after $`h`$ places, the leaves on either side have
lengths $`k+h-1,k+h`$. Only the second crosses. The threshold must
therefore be $`k+h`$. From $`r`$ the distance to this gap is
$`k+n+e-h`$, forcing $`2h=n+e`$.

Split the places at $`h`$. For a left parent the new edge crosses
exactly when $`i\ge h`$, for a right parent exactly when $`i<h`$.
Its length is at least $`k+h`$ exactly when $`\pi(i)\ge h`$. Thus
every translation must stay on its side and every reflection must
change sides. Conversely these conditions suffice. Old edges that
crossed now have length at least $`k+n`$, and the others have
length below $`k`$.

Follow any cycle of the permutation. It contains an even number
of reflections, so the composition is a translation. Since it
returns to its starting point this translation is zero. The signs
of the reflection offsets in the composition alternate, and each
translation offset has sign determined by the parity of the number
of subsequent reflections. This gives the balance condition.

## Placing the cycles

For sufficiency put the requests in a cyclic order whose composition
is the identity. With translations alone any order works. Otherwise
alternate the two groups of reflections. The terms $`n-1`$ cancel.
Put each translation before an even or an odd number of reflections
to give it the desired sign.

Work in coordinates $`X=2i-(n-1)`$. They must have parity $`n-1`$
and lie in $`[-(n-1),n-1]`$. Each step is now

```math
X\longmapsto X+2d\qquad\text{or}\qquad X\longmapsto -X+2d.
```

### Simple cycles

Follow the steps symbolically from $`X`$. Each intermediate value
is $`\pm X+2c`$. If two such expressions are identical before
returning, split there into two shorter lists, each composing to
the identity. Indeed the intervening composition fixes a variable
point, hence is the identity. Repeat. Every resulting list has
length at least two, since the translations at $`x`$ were excluded
from the requests.

We can put each list in a separate interval of **absolute** values
greater than $`|e|`$. For one list, change the sign of the running
coordinate after each reflection, cumulatively. The resulting
sequence has steps $`\pm2d`$, with sum zero. Its range has width at
most $`E_i`$, the sum of the absolute offsets on that list, since
its total positive rise is $`E_i`$. Translate this sequence to start
its range at a positive value of the required parity. Undo the sign
changes. Equal values cannot occur within the cycle. Opposite
signs are separated by 0, and equal signs would give identical
symbolic expressions.

There are at most $`t/2`$ lists. Start the first range at $`|e|+3`$,
which has the required parity. Begin each later range 2 beyond the
previous maximum. When $`t>0`$ the last maximum is at most

```math
|e|+3+E+2(t/2-1)\le n-1.
```

Fill all unused places by leaves at $`x`$. The two places at
$`X=e-1,e+1`$ are among them. Every translation stays on its side
of the gap and every reflection changes sides. This proves the
theorem, including $`t=0`$ by using just the identity. $`\square`$

The same placement leaves a gap for each right parent whose offset
has the same parity as $`e`$ and absolute value at most $`|e|`$.
These are individual choices of where to insert next.

## Using some of the terminal leaves early

Keep the old parent $`r`$ on the right. Call a further gap *in the
block* if it is after $`h`$ new places, $`0\le h\le n`$, including
the two ends. Drop the requirement that the adjacent leaves be at
$`x`$. We can also use $`u`$ leaves at $`r`$ now and keep a gap for
the others. In this section $`R`$ omits these $`u`$ extra requests,
and $`n=w+|L|+|R|+u`$.

**Necessary conditions.** For any $`u`$, a gap in the block requires

```math
w+|L|+e\equiv0\pmod2,\qquad
\sum_{d\in L}\sigma_d d-\sum_{d\in R}\sigma_d(d-e)=0
```

for some signs on the individual requests. There is no equal-size
requirement in this test.

Indeed the gap after $`h`$ requires threshold $`k+c`$ with
$`c=n+e-h`$. The old edges below $`k`$ miss the cut and those at or
above $`k+n`$ cross it. Hence $`0\le c\le n`$, using the bounds on
the threshold itself at an empty end. A place $`i`$ and its image
$`j=\pi(i)`$ must be on the same side of the cuts at $`h,c`$ for a
translation and on opposite sides for a reflection.

Let $`a,b`$ count translations and reflections before $`h`$. Then
$`h=a+b`$ and $`c=a+|R|+u-b`$. Adding gives
$`2a=w+|L|+e`$. Give each place sign $`\sigma_i=-1`$ before $`h`$
and $`+1`$ otherwise. The signs on the translations sum to $`-e`$.

For the second condition sum the differences

```math
|j-c+1/2|-|i-h+1/2|.
```

By permutation the sum is
$`(c^2+(n-c)^2-h^2-(n-h)^2)/2=(c-h)e`$.
A translation contributes $`\sigma_i(d+h-c)`$ and a reflection
$`-\sigma_i(d-e)`$. The constant terms on the translations already
account for $`(c-h)e`$. A request at $`r`$ contributes zero.
This proves necessity. $`\square`$

### How many leaves to use

For a choice of signs satisfying the equation put
$`u=|\sum_{d\in R}\sigma_d|`$. Use the least such $`u`$. If $`R`$
is empty take $`u=0`$ when $`\sum L=0`$, and $`u=2`$ otherwise.

**Converse.** Given both conditions, this many leaves at $`r`$
suffice if $`w\ge E+(u+1)|e|+2`$. The new gap can have a leaf at
$`x`$ on each side. No smaller number suffices with those neighbors,
regardless of $`w`$.

Give the $`u`$ copies of $`e`$ the signs needed to equalize the two
groups of reflections. If introducing two reflections from scratch
use opposite signs. Now the terms involving $`e`$ cancel in the sign
equation. Reverse the translation signs to get balance. Also $`n+e`$
is even. Apply the [gap theorem](#leaving-a-gap-for-a-specified-vertex).
Conversely, balance with any number of extra copies requires at
least the stated number. With no reflections at all the ordinary
sum of the translations must vanish. $`\square`$

### When the terminal parent is extreme

If $`L`$ is empty and all offsets in $`R`$ are strictly below $`e`$
or all strictly above it, the same minimum holds for **any** gap
in the block.

To see this suppose $`h>c`$. Every input and output in $`[c,h-1]`$
must be used by a reflection, since the identity would violate the
cut condition. A reflection has $`i+j=h+c-1+d-e`$. If $`d\le e`$
for every reflection, each input in this interval must map into the
interval. It must map to at least $`c`$ by the cut condition and at
most $`h-1`$ by the sum. For $`d\ge e`$ use the same argument on
the preimages of outputs in the interval. Thus summing $`i+j`$
over the interval forces $`d=e`$ throughout. For $`h<c`$ interchange
inputs and outputs. The same conclusion holds.

Outside the middle interval the reflections interchange the two
sides, hence occur equally often in both directions. The signs on
those reflections give an equal split, with the same signed equation
since only copies of $`e`$ were left out. This proves the lower bound
even without prescribed neighbors. $`\square`$

For instance, on the path above, give one leaf each to 6, 7 and 8,
and $`w`$ to 4. The offsets $`1,2,3`$ are below $`e=4`$. A gap in
the block for 9 is impossible with no leaves at 9, since the number
of reflections is odd. Use one leaf at 9. Now $`1+4=2+3`$. For even
$`w\ge16`$ this suffices, with any further number of leaves at 9.
At $`w=16`$ the cycle of places is

```math
4\longmapsto16\longmapsto5\longmapsto18\longmapsto4.
```

The gap is after 12 places. The bound on $`w`$ can be lowered
[when the offsets are consecutive](#consecutive-offsets).

## When only completion is required

Even when balance fails, we may be able to fill the block. Use the
constants $`d`$ for the translations and $`n-1+d`$ for the reflections,
in the original coordinates $`i`$.

**Completion theorem.** For $`w\ge E+1`$ these tests are exact.

1. With no reflections, require $`\sum L=0`$.
2. Otherwise require an even total of all the constants.
3. If every reflection constant is odd and every translation constant
   even, require balance as well.

The parity condition follows by summing the permutation equations
modulo two. In the last case a reflection changes parity and a
translation preserves it. Each cycle therefore has an even number
of reflections, giving balance as before.

For sufficiency a balanced list can again be put in one order
composing to the identity. If the number of reflections is odd,
take **any** order. Its composition is a reflection of even constant
and has an integral fixed point. If the number is positive and even
and step 3 does not apply, split into two lists with odd numbers
of reflections and even constant totals. For the first list take a
single even reflection, or one odd reflection and an odd translation.
Use all remaining requests in the second.

This gives closed walks on the integers. We show how to make them
simple and disjoint, with all places in range.

- Split any walk with an odd number of reflections at repeated
  vertices. Each split leaves one such walk and one walk with an
  even number, whose composition is the identity. Set the latter
  aside. If the two remaining odd walks meet, join them there. The
  combined walk also composes to the identity.
- Each vertex of a remaining odd walk satisfies $`|X|\le E_i`$
  in the centered coordinates. Start there and compose once around
  the walk. This gives $`X=-X+2c`$ with $`|c|\le E_i`$.
- Split the identity lists symbolically as before. Start their
  absolute values strictly beyond the sum of $`E_i`$ for the odd
  walks, going up at most 2 to obtain the correct parity. Subsequent
  ranges need 2 more places each, in addition to their widths.
  The last absolute value is at most $`E+t\le n-1`$.

This proves the completion theorem. $`\square`$

In particular one right request can compensate for an arbitrary
translation sum when the parity allows it. With just two different
odd reflection constants and no translations, even unlimited space
cannot help at that parity.

## A bound independent of the counts

Suppose all requests other than the $`w`$ leaves at $`x`$ are on the
right. Let $`D`$ bound the absolute values of their offsets. We can
replace the dependence on $`E`$ by dependence on $`D`$ alone.

### Even counts

If each right count is even, list one offset per pair as
$`d_0\ge\cdots\ge d_{t/2-1}`$. For pair $`j`$ use the two places

```math
D+j,\qquad n-1-D-j+d_j.
```

They interchange under the required reflection. The first places
increase strictly and the second decrease strictly. The first ones
are below $`t/2+D`$, the second at least $`n-t/2-2D`$. Hence
$`w\ge4D`$ suffices for completion. If all offsets are nonnegative,
$`w\ge2D`$ suffices. Adding $`|e|+2`$ to either bound leaves room
for the specified gap whenever $`n+e`$ is even.

### Consecutive offsets

There is a linear bound with **no restrictions on multiplicities**
if the offsets present form an integer interval $`[A,B]`$. Set

```math
M=\lfloor(B-A)/3\rfloor,\qquad
P=\max(B,0)-\min(A,0)+M.
```

If $`t`$ and $`\sum R`$ are even, $`w\ge2P`$ suffices for completion.
As before, $`w\ge2P+|e|+2`$ leaves the specified gap when $`n+e`$
is even. These parity conditions are necessary for the gap with
the two prescribed neighbors.

Sort the offsets in decreasing order and group them in consecutive
pairs. Each pair is equal or of the form $`(a+1,a)`$. The latter
pairs have distinct $`a`$, and an even number of them occur because
the total is even. Pair the first such change with the second, the
third with the fourth, and so on.

Use low places from $`\max(B,0)`$ upwards. Process equal pairs as
before, using high place $`n-1-i+d`$ at low place $`i`$. For two
changes $`(a+1,a),(b+1,b)`$ with $`a>b`$ use this cycle on two
successive low places and two high places,

```math
i\longmapsto n-1-i+a\longmapsto i+1
\longmapsto n-1-i+b\longmapsto i.
```

Process the equal pairs between these changes **immediately after**
the cycle. Their offsets lie in $`[b+1,a]`$. Their high places
decrease strictly, below $`n-1-i+a`$. If one would hit $`n-1-i+b`$,
skip its low place and continue one place later. At most one skip
is needed. All subsequent pairs after this group have offsets at
most $`b`$, so their high places are below the entire group. The
same comparison before the group uses offsets at least $`a+1`$.

A skip needs $`a\ge b+2`$ since the first intervening low place
is $`i+2`$. The intervals of changes $`[b,a]`$ are disjoint in
$`[A,B-1]`$, so there are at most $`M`$ skips. All low places lie
below $`t/2+P`$, all high places at or above $`n-t/2-P`$. This gives
the bounds. $`\square`$

**Application to a terminal parent.** Suppose $`R`$ is nonempty
and its offsets, together with $`e`$, form an integer interval.
Suppose also that $`R`$ itself has no holes. Compute $`P`$ using
the whole interval including $`e`$. For $`w\ge2P+|e|+2`$, a gap in
the block using at most one leaf at $`r`$ early is possible exactly
when

```math
w+e\equiv0\pmod2,\qquad \sum_{d\in R}(d-e)\equiv0\pmod2.
```

These follow from the [necessary conditions][nec]. For sufficiency
include one copy of $`e`$ if $`|R|`$ is odd and none otherwise.
The new list has even size and sum. Apply the construction. If
$`e`$ lies strictly outside the original interval, we have used
the least possible number of leaves at $`r`$, even allowing an
arbitrary gap in the block.

In the [example with offsets 1, 2 and 3][end] the interval including
$`e`$ is $`[1,4]`$. Here we can even take $`w=8`$. The only two
pairs are changes. Use $`i=3`$ for their cycle on 12 places,
giving $`3,11,4,9`$ and leaving a gap after 8 places.

### Arbitrary balanced counts

For a gap at $`r`$, the same balance and parity conditions as before
suffice if

```math
w\ge 4D+|e|+2+(8D+2)(2D+1).
```

There is no dependence on the number of requests. To prove it choose
an equal-size, equal-sum split with as many common entries as possible,
counted with multiplicities. Remove these matched pairs. Divide the
remaining two parts into minimal nonempty equal-size, equal-sum
subproblems by repeatedly splitting off smaller ones.

There are at most $`2D+1`$ such subproblems. For each, record the
parities of the multiplicities of its offsets, combining both sides.
These vectors are linearly independent over $`\mathbb F_2`$. Otherwise
a nonempty collection has all combined multiplicities even. Redistribute
its entries equally between the two sides, preserving sizes and sums
and creating more matched pairs.

Each minimal subproblem needs just **one** interval of absolute
values of width at most $`8D`$. Sort both sides and pair entries
of the same rank. The greatest and least paired differences differ
by at most $`2D`$, since going from one rank to a larger one increases
both entries by amounts in $`[0,2D]`$. Order these differences so
their partial sums stay between the two extrema. Whenever the current
sum is nonzero take a difference of the opposite sign, possible since
the total is zero.

List the two reflections of each pair successively. After undoing the
sign changes as in [the cycle construction](#simple-cycles), every
two steps move by twice the paired difference, up to a common sign.
Thus the even partial sums have width at most $`4D`$, and including
the intermediate steps adds at most $`2D`$ at either end. No proper
segment can compose to the identity, by minimality of the subproblem.
The single interval therefore suffices.

Put the matched pairs at the two ends by the preceding construction.
If there are $`b`$ such pairs, they miss at least the central interval
$`[b+2D,n-1-b-2D]`$. Its centered coordinates reach absolute value
$`n-1-2b-4D`$. This accommodates the stated intervals starting at
$`|e|+3`$ with a separation of 2. Fill the rest at $`x`$.
$`\square`$

### Completion without balance

For right requests alone with even constant total, suppose at least
one reflection constant is even. Then $`w\ge10D+3`$ suffices for
completion. This includes arbitrarily many copies, even when no
equal-size, equal-sum split exists.

Remove identical pairs. If no requests remain, use the paired
construction. If an odd number remain, they form a list of distinct
constants with even sum. For an even number, put one even constant
on its own, leaving an odd list with even sum. If none of the remaining
constants is even, take back one removed pair of even constants,
putting one on its own and the other in the list. Again the list
is distinct.

Order the odd list by increasing offsets
$`d_0<\cdots<d_{2s}`$. In centered coordinates start at

```math
X_0=d_0-d_1+d_2-\cdots+d_{2s}
```

and use $`X_{i+1}=2d_i-X_i`$. The even constant total gives the
correct parity and the walk returns to $`X_0`$. Also
$`d_0\le X_0\le d_{2s}`$. The even positions strictly increase,
as do the odd positions. All odd positions before the return are
less than $`X_0`$ since the last of them is
$`X_0-2(d_{2s}-d_{2s-1})`$ when $`s>0`$. This gives a simple
cycle in $`[-3D,3D]`$.

The separate even constant, if present, gives a fixed point. If this
point is on the cycle, traverse its loop there, forming a closed walk
of even length. Only the two visits separated by the loop coincide.
Add and subtract the same even integer in $`[3D+1,3D+2]`$ alternately.
This preserves the reflection sums, separates the two parity classes
of positions and stays in $`[-6D-2,6D+2]`$.

The removed pairs use the outer places as before. At least $`w-4D`$
central places remain, enough for the cycles just constructed.
$`\square`$

## Checks and related results

The [two-parent argument][two] counts completions by reflected
pairs. Here we assign a specified number to **each** parent.
[Interpolation][lists] gives another approach when few labels have
been excluded. For translations alone, [displacement tests][steps]
can often dispense with the extra leaves at $`x`$ entirely. With
offsets in $`\{-1,0,1\}`$ on both sides the [six-parent test][six]
covers all counts, and even gives an [exact test for the second
gap][next] between two leaves at $`x`$.

[The script][check] compares the criteria with direct assignment on
small blocks. It also checks a mixed cycle and the placements with
large multiplicities by actually inserting leaves.

```sh
uv run scripts/labeling-conjectures/check_mixed_gaps.py
```

[nec]: #using-some-of-the-terminal-leaves-early
[pad]: graceful-padding.md
[anchors]: graceful-two-anchors.md
[end]: #when-the-terminal-parent-is-extreme
[gap]: graceful-gaps.md#which-gaps-work
[leaf]: graceful-gaps.md#a-reduction-to-leaves
[two]: graceful-leaf-extensions.md#two-parents
[lists]: graceful-nullstellensatz.md#the-only-obstruction
[steps]: graceful-nullstellensatz.md#filling-an-interval
[six]: graceful-six-parents.md#both-sides-of-a-gap
[next]: graceful-six-parents.md#an-exact-test-for-the-second-gap
[check]: ../scripts/labeling-conjectures/check_mixed_gaps.py
