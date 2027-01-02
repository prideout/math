# An odd number of grandchildren at the center

- [Two odd levels](#two-odd-levels)
- [A change of starting end](#a-change-of-starting-end)
- [The color to control](#the-color-to-control)
- [Small placements](#small-placements)
- [Mixed groups](#mixed-groups)
- [Zero or at least four even groups](#zero-or-at-least-four-even-groups)
- [Two even groups](#two-even-groups)
- [Verification](#verification)

## Two odd levels

**Theorem.** Suppose a rooted tree has all its leaves at depth
three. Let $`n,m`$ be the numbers of vertices at depths one and
two. If $`n,m`$ are odd and $`n\ge5`$, then the tree has a graceful
labeling with 0 at the root.

There is no restriction on the positive child counts at depth
two. We call the children of one vertex at depth one a *group*.
Let $`e`$ be the number of groups of even size. Thus $`e`$ is
even and there is an odd number of groups of odd size, called
ordinary groups.

This gives another proof for [multiples of four][four] and
also covers $`e\equiv2\pmod4`$. In particular it applies with
exactly two even groups of arbitrary sizes and three or more
ordinary groups. For comparison, see the [four pairs
result][li]. A level-two vertex with no children is outside
the theorem.

The main tool is the [last-level theorem][last]. We only have
to control **one parity** of the assignment of the grandchildren.
We can change that parity by reversing an entire placement,
permuting groups, or changing where a single group of children
goes. The first step of the [level construction][levels] has
enough flexibility for this.

## A change of starting end

Use $`M`$ for the total number of edges and $`n=2k+1`$. Give the
root 0 and use $`M,1,M-1,2,\ldots,M-k`$ on its children. Put
$`a=k+1,b=M-k-1`$. The free labels and lengths are both $`[a,b]`$.
A [repeatable placement][slot] uses $`(m+n)/2`$ high lengths and
$`(m-n)/2`$ low ones. The child slots $`z`$ list labels in order
$`a,b,a+1,b-1,\ldots`$. As usual, the parent of a child is the
group to which it belongs.

Write $`m=2r+1`$. Usually the child slots are $`0,\ldots,m-1`$
and become the parent positions of the final step. We will
also use a **switched** placement with child slots

```math
0,1,\ldots,m-2,m.
```

To obtain one, start with a repeatable placement. Its last high
row must use parent $`n-1`$ and child $`m-1`$. Change this parent
to $`n-2`$. The child increases by one by the rule $`z=2y-H_y`$.
Thus to get prescribed counts we first move a request from
$`n-2`$ to $`n-1`$ and restore it with this change. The vacant
label interval has enough room, since there are leaves still
to come.

After the change the available lengths still start at $`r+1`$,
but the free labels begin at $`a+r`$ and end at $`b-r-1`$.
The parent positions for the final step now list the used labels
in order

```math
b,a,b-1,a+1,\ldots,b-r.
```

This is exactly the convention of the last-level theorem. For
example the first parent is the first free label plus the highest
free length, and the second is the first free label minus $`r`$.
The new index of a child from raw slot $`z`$ is $`z\oplus1`$,
where $`\oplus`$ denotes bitwise exclusive or. In the usual
placement the sides are interchanged and the index is $`z`$
itself.

## The color to control

Let $`p`$ be the number of leaves modulo two. Color slot $`z`$ by

```math
g(z)=\left\lfloor\frac{z+p}{2}\right\rfloor\bmod2.
```

Mark a grandchild if its own child count differs from $`p`$
modulo two. The number of marked grandchildren is even since
$`m`$ is odd. By [the last-level theorem][last] we need

```math
\sum_{\text{marked}}g(z)=0\pmod2.
```

For $`p=0`$ we have marked the odd counts. For $`p=1`$ we have
marked their complement, which works since the sum of the colors
on an odd prefix is even in this case. Switching the indices
$`z\mapsto z\oplus1`$ leaves the color unchanged for $`p=0`$ and
complements it for $`p=1`$. Since there are an even number of
marks, **we may use the raw slots in both cases**.

**Reversal.** In an ordinary, unswitched placement reverse both
lists of high and low rows and replace every parent $`j`$ by
$`n-1-j`$. Substitution in the two row formulas replaces every
child $`z`$ by $`m-1-z`$. Give the groups the reversed order too.
The two colors at $`z,m-1-z`$ differ modulo two by $`z`$ plus a
constant depending only on $`m,p`$. So reversal changes the
desired sum by the number of marks in odd slots, modulo two.

**Swapping two siblings.** A group is mixed if it has marked and
unmarked members. If it occupies slots of both colors we can
set the sum as we wish. If it occupies slots of both parities,
it occupies both colors either now or after reversal, by the
same formula.

## Small placements

Here are the only blocks needed. The strings give the parents in
the high and low lists and then, for convenience, the parents in
child slot order. For J the last child slot is 7 in place of 6.
The four middle rows T through V have ordinary groups at
$`1,2,3`$. Row J puts the ordinary groups first.

```text
      high          low   child order
O     0             -     0
Q     012033        21    01221303
S     0123421566    540   0123405425616
T     003144        2     0302414
T1    003144        2     0302414
U     010434        2     0142034
V     01040434      240   01420044034
J     012343        4     0123443
```

To add pairs in group $`j`$ use the [insertion identity][ins].
The triple $`jrt`$ gives the group and its cuts after $`r`$ high
and $`t`$ low rows. Apply from right to left.

```text
O     000
Q     000 110 220 330
S     000 110 220 330 440 550 683
T     000 330 131 231 461
T1    000 110 330 231 461
U     000 110 220 341 451
V     000 110 220 341 473
J     000 110 220 330 440
```

The tables can be checked by direct substitution. In each row
the width is the number of groups. For each cut, the two
prefixes use precisely the child slots below $`2r-j`$ of the
parity of $`j`$ and those below $`2t+1+j`$ of the other parity.
Thus we may add any number of pairs. In J the omission and
the extra slot both shift by two for each pair. We use J
only at the end, with an even number of preceding groups and
preceding slots.

A pair adds a child of each parity. Its two slots differ by
two from those of the next pair at the same cut. Thus two pairs
there give one slot of each residue modulo four, and shift all
affected suffixes by four. For color sums, two added pairs are
invisible in groups whose members are all marked or all unmarked.

## Mixed groups

Partition the groups as follows.

- For $`e=2`$ use T at the end with three ordinary groups.
- For $`e=6+4s`$ put S first with one ordinary group and six even
  groups, then $`s`$ copies of Q.
- For $`e=4s`$ use $`s`$ copies of Q.

All remaining ordinary groups take single blocks O. Place these
before T or after the Q blocks. There are enough ordinary groups
because $`n`$ is odd and $`n\ge5`$.

If a mixed group is ordinary, it has at least three members,
so at least one added pair. It occupies both parities and we are
done. The same holds for a mixed even group of size at least four.
If a mixed group has size two, put it in group 1 of Q or group
0 of S when using those blocks. Those slots have opposite
parities, preserved by all insertions. In T put it in group 0,
which has slots 0 and 2. These have opposite colors and the
other insertions leave them unchanged. This proves the theorem
whenever any mixed group occurs.

## Zero or at least four even groups

Now each group is entirely marked or entirely unmarked. There are
evenly many marked ordinary groups and at least one unmarked
ordinary group. For $`e=0`$ put all the marked groups consecutively
starting in a slot congruent to $`p`$ modulo two. To start at an
odd slot put an unmarked group first. Each pair of successive
marked slots, starting with the first, has equal colors. Hence
their sum vanishes.

Suppose $`e\ge4`$. If the even groups differ in marking, place
one of each kind in the first two **even groups** of the first
block. In Q as well as S these two positions have different
parities of the number of odd slots. Interchanging the groups
therefore toggles the parity of the number of marks in odd
slots. Indeed added pairs each contribute one odd slot within
their own group, regardless of their placement. Thus we can
make this number odd, and reversal gives the required color
sum in one orientation.

If instead the ordinary groups differ in marking, there are
at least three. At least two take consecutive O blocks. Again
put a group of each marking there. Swapping them changes the
parity of the number of marks in odd slots by one. This gives
the same conclusion.

We may therefore assume precisely the even groups are marked,
the case of no marks being trivial. With Q blocks alone the
marks occupy a prefix of even length. If its length is divisible
by four the sum is zero. Otherwise reversal changes the sum.

With S first, let $`v`$ be the total number of added pairs in
the even groups. Before the insertions S has five marked odd
slots and each Q four. Thus for $`v`$ even, reversal changes
the sum. For $`v`$ odd there are even groups with both parities
of added pairs, since $`e`$ is even. Put two such groups at
0 and 4 of S. Group 3, the sole unmarked group in S, occupies
a consecutive interval of odd length starting at

```math
3+2(x_0+x_1+x_2),
```

where $`x_j`$ counts the pairs added at position $`j`$. This
follows from the cuts for S. Exchanging groups 0 and 4 moves
the interval by two modulo four, changing the color of every
member. Every other slot in the S and Q blocks is marked, and
their combined interval stays fixed. Hence the sum on the marks
changes too. This proves the result for $`e\ge4`$.

## Two even groups

There are at least three ordinary groups. Use O blocks followed
by a final block on three ordinary and two even groups. The final
block starts after an even number of slots. Translating its slots
by two complements all its colors, which preserves any comparison
of two placements with the same marked vertices in this block.

Suppose first that some ordinary groups are marked. Pick two of
these and one unmarked ordinary group for the final block.

- If the two marked sizes agree modulo four, use J. Put the two
  marked groups together, either before or after the unmarked
  one. The three groups occupy consecutive runs, by the indicated
  cuts. The marked run has length two modulo four. Changing its
  start by an odd number toggles its color sum, since
  $`g(i)+g(i+1)\equiv i+p\pmod2`$. All other marks stay fixed.
- If the sizes differ modulo four, use T. Put the two marked
  groups at 1 and 3, the unmarked one at 2. Interchange 1 and
  3. To see the effect, let $`x_i`$ count added pairs at $`i`$.
  For group 2 the single original slot is
  $`3+2(x_0+x_3)`$. Its added pairs occupy an interval starting
  at $`4+2(x_0+x_3+x_1)`$. Thus just the original slot of this
  group changes color. The two even groups retain their slots.
  This toggles the sum on the marks.

Finally suppose no ordinary group is marked. At least one even
group is marked, so put it at position 0 in T.

If any ordinary group has size three modulo four, put it at 1.
Compare T and T1. In T the two original slots for group 0 are
$`2x_0`$ and $`2x_0+2`$. In T1 the second increases by $`2x_1`$,
changing color, while the added pairs at 0 are unchanged.
The slots of group 4 are unchanged. This settles the case.

Otherwise the ordinary groups all have size one modulo four.
Their added pairs can be ignored in color sums. If only one
even group is marked, compare T and U. Its two original slots
are 0 and 2 in T, 0 and 4 in U. Their color sums differ, and
the added pairs at 0 have the same effect in both.

If both even groups are marked, the number of odd slots among
the marks in T has parity $`x_0+x_4`$. When this is odd use
reversal. When both $`x_i`$ are even, omit the added pairs for
the calculation. The two pairs in T each have opposite colors,
so together contribute zero. When both are odd use V, with four
members already in each even group. The exclusive or of the
residues of the four slots is 1 at each of 0 and 4, by the
child order in the table. Their color sums therefore agree
since $`g`$ is linear in the two bits of the residue. All
further pairs come in twos. This proves the last case.
$`\square`$

## Verification

The [script][script] checks every row and cut. It implements the
choices in the proof and constructs labels on actual trees, with
a final check on all edge differences. The number of different
placements tried per tree is bounded independently of its size.

```sh
uv run scripts/labeling-conjectures/check_balanced_six.py
```

For the [leaf reduction][leaf] one can add further leaves at
the root, taking successive new maxima. The argument above uses
positive group sizes and positive counts for their members. It
extends to [even center degrees](graceful-even-centers.md)
of at least six by a rank argument. [Short endpoint
placements](graceful-small-centers.md) handle three and four
groups, including three groups of which two are even.

[four]: graceful-diameter-six.md
[li]: https://doi.org/10.61091/ars169-09
[last]: graceful-slot-terminal.md
[levels]: graceful-levels.md
[slot]: graceful-slot-polynomials.md#the-two-sets-of-rows
[ins]: graceful-slot-residues.md#three-insertion-identities
[leaf]: graceful-gaps.md
[script]: ../scripts/labeling-conjectures/check_balanced_six.py
