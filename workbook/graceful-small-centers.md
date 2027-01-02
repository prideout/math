# Three and four groups at the center

- [The theorem](#the-theorem)
- [Two intervals](#two-intervals)
- [Changing the starting end](#changing-the-starting-end)
- [The ordinary rows](#the-ordinary-rows)
- [Four exceptions to the table](#four-exceptions-to-the-table)
- [Restoring groups of four](#restoring-groups-of-four)
- [Verification](#verification)

## The theorem

Root a tree at its center. Suppose all leaves have depth three.
The children of a depth-one vertex form a *group*. Write $`n`$ for
the number of groups and $`m`$ for their total size, the number of
grandchildren. Write $`d`$ at each grandchild for its positive
number of leaves.

**Theorem.** If $`n\ge3`$ and $`m`$ is odd, there is a graceful
labeling with 0 at the center. For $`M`$ edges the labels are
$`[0,M]`$ and the lengths are $`[1,M]`$, each used once.

The [odd degree][odd] and [even degree][even] arguments cover
$`n\ge5`$, and also $`n=4`$ with three odd groups. When $`n=3`$
and all groups are odd use the [ordinary groups argument][walk].
Only $`n=3,4`$ with **one** odd group remain. We give short tables
for these two cases. Some rows put a leaf in place even before
all the grandchildren are labeled.

For example, take group sizes $`1,2,4`$. An awkward case is an
even count in the first group and odd counts throughout the other
two. We use one of three constructions depending on whether a
count in the last two groups is at least three.

## Two intervals

Write $`Y_i=i`$ and $`H_i=M-i`$. The first four digits of a row
in [the tables][code] give $`r,f,p,t`$. Use labels
$`Y_1,\ldots,Y_r`$ and $`H_0,\ldots,H_f`$ besides the root, and
lengths $`Y_1,\ldots,Y_p`$ and $`H_0,\ldots,H_{r+f-p}`$.
For the remaining intervals of labels $`[a,b]`$ and lengths
$`[l,h]`$ this gives

```math
a=r+1,\quad b=M-f-1,\quad l=p+1,\quad h=M-r-f+p-1.
```

Number the labels alternately from both ends starting low if
$`t=0`$, high if $`t=1`$. Number the occupied positions by

```math
j(Y_i)=2(i-a+l)+t-1,\qquad j(H_i)=2(a+h-H_i)-t.
```

The next three fields list the positions of the group parents,
the early grandchildren with their parents, and the early leaves
with their parents. Read pairs as child first. The letters `a`
through `f` mean $`-1`$ through $`-6`$, `A` means 10 and a dot
means an empty list. Two ranks on the same side have difference
$`Y_{|i-j|}`$ and two on opposite sides have difference $`H_{i+j}`$.
This checks all the initial lengths without knowing $`M`$.

For the remaining $`N`$ grandchildren the next two fields give
parent lists $`P,Q`$. Use the [child positions][slots]

```math
z=2i-P_i\quad\text{at length }h-i,\qquad
z=2i+1+Q_i\quad\text{at length }l+i
```

with indices starting at 0. The next field gives [pair cuts][cuts]
in triples $`(j,u,v)`$. At such a cut we can insert $`j`$ after
$`u`$ high rows and $`v`$ low rows, once in each list per pair.
The last ordinary field is a switch bit $`s`$. Require all positions
$`[0,N)`$ exactly once, replacing $`N-1`$ by $`N`$ if $`s=1`$.
There are still leaves to come so this extra position is available.
In either case both unused sets are intervals.

## Changing the starting end

Let $`w=|P|-|Q|`$. In the new intervals we may start at the end
dictated by alternation, or flip to the other end. Encode this
choice by $`b'=0,1`$ respectively. Define

```math
\pi(u)=u+(2s-b')(-1)^u.
```

The positions of the grandchildren as parents of leaves are

```math
k=\pi(j-w)\quad\text{for an early grandchild},\qquad
k=\pi(2p+1+z-w)\quad\text{for a later one}.
```

Indeed the label at $`z`$ has old parent index $`2l-1+z`$ by
substitution, using the side from which it was taken. If $`D`$
labels were taken at the low end, update $`a,l,h`$ by adding
$`D,|Q|,-|P|`$ respectively. The new bit $`t'`$ is
$`t+N+b'`$ modulo two. The index of a low label changes by

```math
-w+N-2D+t'-t,
```

and for a high label negate the part after $`-w`$. With no switch
or flip this part vanishes. A switch changes $`D`$ by one, and a
flip changes $`t'`$ by one. Substituting the parity of the index
gives the displayed $`\pi`$.

For example, the first ordinary row gives $`r=f=p=1,t=0`$,
$`P=(0,1,2,1), Q=(2)`$, with a switch and a flip. The raw child
positions are $`0,1,2,5,3`$. Here $`w=3`$ and the new positions
in that order are $`1,0,3,4,2`$. Thus the group of size one is
at 1, and the two pairs are at $`0,4`$ and $`3,2`$.

## The ordinary rows

The 22 ordinary rows take $`b'=s`$. If there are $`g`$ early
grandchildren, these have indices $`j-w`$ exactly $`[0,g)`$ and
$`2p+1-w=g`$. Thus the full set of final positions is $`[0,m)`$.
In the switched case $`\pi`$ swaps adjacent pairs starting at 0
and takes $`m`$ to $`m-1`$, since $`m`$ is odd.

At each grandchild with an early leaf insist on an even count and
subtract one. No two early leaves have the same parent. All counts
are still positive. Write $`c_k`$ for the counts now, and let
$`u=\sum_k c_k\bmod2`$. By the [last level theorem][last] it
suffices to have

```math
\sum_k c_k\left\lfloor\frac{k+u}{2}\right\rfloor\equiv0\pmod2.
```

Here and below we only need that theorem's two lists of indices.
Their interpretation as labels and lengths follows by the same
subtraction as for $`P,Q`$.

For the finite check record each group by $`(a,d)`$, its size and
the number of odd counts **before** subtracting early leaves.
For now take $`a\le6`$. The odd group gives 12 choices and each
even group 15. Thus the number of multisets to check is

```math
12\binom{16}{2}=1440,\qquad 12\binom{17}{3}=8160.
```

For each row enlarge its groups to sizes at most six by pair cuts.
A group without a cut must have size at most two. At each group
try all $`d`$ from zero to the number of positions with no early
leaf. Put the odd counts at the first $`d`$ of those positions.
If the sum fails, we may toggle it when both colors occur among
those positions and we have both parities to place there. Exchange
two entries of different colors and parities. The color is the
weight in the sum modulo two.

The check leaves four multisets on three groups and none on four.
Here `E` means every count in the group is even and `O` means
every count is odd.

```text
1E 2O 4O      1E 4O 6O      2E 3O 4O      3O 4E 4E
```

## Four exceptions to the table

Read the six special rows as above, now with five further fields.
They give $`b'`$, a position $`q`$, high and low lists for the
first few leaves of the final interval, and their pair cuts.
The lists have width $`q`$ and use the first $`q`$ child positions.
Every grandchild at a position below $`q`$ must now be finished,
using pairs at the given cuts when necessary. The remaining counts
are positive on an interval starting at $`q`$. Apply the same
parity test starting at index 0 after subtracting $`q`$ from all
remaining indices.

Here are the choices of groups in the order of the row. All
positions in the last column are final parent indices $`k`$, and
the counts refer to the original tree.

| Row | Sizes and parities | Required counts |
|---|---|---|
| 1 | 4O 2O 1E, 6O 4O 1E or 4O 6O 1E | At least three at 4 |
| 2 | 1E 4O 2O | At least three at 0 |
| 3 | 2O 4O 1E | One at $`-2,-1,1`$ |
| 4 | 4O 6O 1E | One at $`-6,-3`$ |
| 5 | 3O 4O 2E | Any |
| 6 | 4E 4E 3O | Any |

For the first multiset use row 1 if a count in the four is at
least three. Otherwise use row 2 if a count in the pair is at
least three. In the remaining case all six odd counts are one
and row 3 applies. For the second multiset use row 1 putting
a group with a count of at least three first, if possible.
Otherwise use row 4. The last two multisets use rows 5 and 6.

For instance in row 1 for sizes $`4,2,1`$ the final positions
are $`0,1,4,5,6,7,8`$. Position 1 has even count, all the others
odd. The high list $`0,1,1,4`$ uses child positions $`0,1,3,2`$.
We finish 0 and 1 by adding pairs. This leaves a positive even
count at 4, followed by four odd counts. The weighted sum starting
again at 0 is even. The other checks use exactly the same rules.

## Restoring groups of four

Whenever a group has at least seven members, remove four with
counts of the same parity. Continue until the group has size at
most six. A group from which we removed anything still has size
at least three, so every such group has a cut. Apply all cuts
in reverse order, including the pairs used to attain the reduced
sizes.

At each cut the multiset of child positions in its prefixes,
together with the next positions $`2u-j,2v+1+j`$, is the old
prefix multiset shifted by two with 0 and 1 adjoined. Thus adding
a pair preserves the full or switched interval. Adding **two**
pairs shifts each affected old position by four. The four new
positions comprise one of each residue modulo four, as the second
pair is displaced by two. This holds also after the map $`\pi`$.
The old colors therefore persist and every added quartet contributes
zero to the parity sum.

In the special rows put $`B=2p+1-w+N`$. This is odd. The final
positions from $`q`$ through $`B-1`$ are all present and none
exceeds $`B-1`$. Growing $`N`$ by four adds exactly the positions
$`B,\ldots,B+3`$ to this set. For no switch, $`\pi`$ either fixes
or permutes these four. With a switch and flip, $`B`$ had mapped
to $`B-1`$, and the changed upper end gives the same assertion.

Check at each cut that the first two added positions after mapping
lie strictly beyond $`q-1`$ and all requests in the final prefix,
including the early leaf requests. All further pairs lie at least
as far along their respective parities. Thus the exceptional counts
at the front are preserved. To see that old positions there cannot
move, the prefix identity fills each parity up to its next added
position, so the old suffix on that parity starts no earlier.
These observations justify the reduction even if the four restored
counts have a different parity from the group in the reduced tree.
This proves the theorem. $`\square`$

## Verification

```sh
uv run scripts/labeling-conjectures/check_small_centers.py
```

The [script][code] checks the endpoint differences as affine
functions of $`M`$, the two interval identities, all cuts, and the
finite coverage. It constructs the labels in each special case
at the minimum required counts and after enlarging the groups.
It also checks an expanded example for every ordinary row.
The cases of center degree two or even $`m`$ require further work.

[odd]: graceful-balanced-six.md
[even]: graceful-even-centers.md
[walk]: graceful-diameter-six.md#ordinary-groups
[code]: ../scripts/labeling-conjectures/check_small_centers.py
[slots]: graceful-slot-polynomials.md#the-two-sets-of-rows
[cuts]: graceful-slot-residues.md#three-insertion-identities
[last]: graceful-slot-terminal.md
