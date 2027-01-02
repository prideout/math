# One unmarked active member in the odd groups

- [Statement](#statement)
- [Moving the single member](#moving-the-single-member)
- [Odd numbers of pairs](#odd-numbers-of-pairs)
- [Even numbers of pairs](#even-numbers-of-pairs)
- [Choosing the sizes and marks](#choosing-the-sizes-and-marks)
- [Three initial edges](#three-initial-edges)
- [Crossing two unused positions](#crossing-two-unused-positions)
- [Verification](#verification)

## Statement

Root a diameter-six tree at its center. Assume that the root
and its children have odd numbers of children. A group is the
set of children of a depth-one vertex. A group member is an
earlier leaf or an active member with children, all leaves.
An active member is marked if its child count is odd.

**Theorem.** Suppose one group C has one active member, unmarked,
and a positive even number of earlier leaves. All remaining groups
have even active sizes, possibly zero, and the active members
of each such group have the same mark. There is a graceful
labeling with 0 at the center.

Different groups need not agree in their marks. This is a case
of [Conjecture 6.1][thesis]. In the [two-pass notation][passes]
write $`n=2k+1`$ for the number of groups, $`b`$ for the number
of B groups of positive even sizes $`2q_i`$, and $`Q=\sum q_i`$.
The rest are D groups of size zero. There are $`2Q+1`$ active
members in all. Every group has earlier leaves.

Try the two passes. We need only consider failure. If all B are
marked, failure requires $`Q`$ odd, since the marked positions are
1 through $`2Q`$ with color $`g(i)=\lfloor i/2\rfloor\bmod2`$.
If both marks occur among B then all $`q_i`$ are odd, $`b`$ is
odd and an odd number of B groups are marked. Indeed, by the
[exchange calculation][exchange] all $`q_i`$ have the same parity,
each marked group contributes zero if even and $`b\bmod2`$ if
odd. Again $`Q`$ is odd. In particular $`b\ge1`$.

## Moving the single member

Label the root 0 and give its children the first $`n`$ labels of
$`M,1,M-1,2,\ldots`$ where $`M`$ is the number of edges. Use the
next $`2Q+1`$ labels for the active members. We give two lists
$`H,L`$ of group indices. Their child slots $`2i-H_i,2t+1+L_t`$
must run through $`[0,2Q]`$. Use width $`|H|-|L|=1`$.

The [interval rule][levels] now gives all the remaining requests
on consecutive parent positions starting at $`-1`$. The groups
occupy $`-1,\ldots,n-2`$ and the active members start at $`n-1`$.
All counts are positive. The [signed version][signed] of the
[last level theorem][last] applies with color $`g`$, since $`n-1`$
earlier counts and an even number of active counts are odd.

We place C at a group index $`J`$ divisible by four. Its
position $`J-1`$ has color 1, equal to the total color of all
group positions. Thus the earlier counts contribute zero.
The shift $`n-1`$ in active positions has no effect on any B
group's sum, since it is even and each size is even. If all
B groups are marked we need the active member of C at a slot
of color **one**, since the sum on $`[0,2Q]`$ is $`Q\bmod2`$.

We start most B groups with just a pair. The formulas below
use an even $`m=2a`$, and start $`H`$ with $`0,\ldots,m-1`$.
To simplify the low list write $`L_t=m-X_t`$. Subtracting $`m`$
from all slots after the first $`m`$ gives

```math
2i+(m-H_{m+i}),\qquad 2t+1-X_t.
```

Write $`S(u,v)`$ for the list from $`u`$ through $`v-1`$ with
each consecutive pair reversed. It may be empty.

## Odd numbers of pairs

Take $`b\ge3`$ odd and $`m=b-1`$. Put B at $`0,\ldots,m-1`$
and $`b`$. Put C at $`J=m`$ for even $`a`$ and $`J=m+2`$
for odd $`a`$. All unspecified groups are D. The extra index
needed in the second case exists since $`n`$ is odd.

In both cases take $`H`$ ending in $`a,m+1`$ if $`a`$ is even,
and $`a,m+2`$ if $`a`$ is odd. Use

```math
X=\begin{cases}
S(0,a),-1,a+1,\ldots,m & a\text{ even}, \\[2pt]
-1,S(1,a),-1,a+1,\ldots,m & a\text{ odd}.
\end{cases}
```

For even $`a`$ the high ending takes relative slots $`a,1`$.
The swapped pairs take $`[0,a+1]`$ except $`1,a`$.
For odd $`a`$ the high ending takes $`a,0`$ and the first
$`a`$ low entries take $`[1,a+1]`$ except $`a`$.
In both cases the remaining slots are $`m+2`$ and
$`a+2,\ldots,m+1`$. Each B index occurs twice. C takes
absolute slot $`m+3`$ or $`m`$, respectively, of color 1.

## Even numbers of pairs

For $`b\ge4`$ even start one group at size four. Put C at
$`J=m`$ and B at every other index in $`[0,b]`$.

**For $`4\mid b`$** take $`m=b`$. Use the same high ending
and low list as for even $`a`$ above, replacing the final
high entry $`m+1`$ and the low entry with $`X_t=-1`$ by
group 0 in both lists. Their slots are interchanged. This
gives four active members to group 0 and preserves the slot of C.

**For $`b\equiv2\pmod4`$, $`b\ge6`$** take $`m=b-2`$. Use
the following high ending and low list.

```math
\begin{aligned}
H_{\mathrm{end}}&=(m-1,m+2,a,m+1), \\[2pt]
X&=(-2,1,1,0,S(2,a),-1,a+1,\ldots,m).
\end{aligned}
```

The high ending uses relative slots $`1,0,a+4,5`$. The first
four lows use $`3,2,4,7`$. The swapped pairs use $`[6,a+5]`$
except $`7,a+4`$. The remaining lows take $`m+6`$ then
$`a+6,\ldots,m+5`$. This includes $`a=2`$ with no swapped
pairs. Group $`m-1`$ occurs four times. C takes slot $`m+7`$,
of color 1.

## Choosing the sizes and marks

We can increase every B size at $`j<m`$ by any even number.
Use the [pair cuts][cuts] $`(j,j,0)`$ in decreasing order of
$`j`$. This inserts slots $`j,j+1`$ and translates all later
slots by two. In particular C shifts by the total increase,
a multiple of four because the sum of the initial half sizes
and $`Q`$ are both odd.

For odd $`b`$ this works with at least one size two. For $`b=3`$
we can also enlarge the last B at 3 using the cut $`(3,4,0)`$
first. Its inserted slots are 5 and 4, after C at 2. Assign
a size $`2\bmod4`$ there, possible since $`Q`$ is odd. For
$`4\mid b`$ there is always a size at least four. For even
$`b\ge6`$ not divisible by four, the construction works with
at least two sizes two, assigned to $`m+1,m+2`$.

If both marks occur among B and $`b\ge5`$ with any size at
least six, instead use the [four-group construction][four]
in the two passes. Choose four B groups including one such
large group, with an odd number marked. This is possible by
taking three opposite to the large group or one opposite and
two of its mark. Put the four last in B. Their first slot is
even since the initial C and the preceding $`b-4`$ odd blocks
have even total. Thus the construction changes every marked
contribution among the four from one to zero, correcting the
sum. The rest of the two passes are unchanged.

In the remaining case with both marks use the odd formula.
We have all sizes two, or $`b=3`$ with all sizes 2 modulo four.
We can permute the B groups at will. Each increase by four
preserves the color sum of every group. If the B contributions
are equal they must all be zero since $`b`$ is odd and their
sum is zero. Otherwise place opposite marks on two different
contributions and exchange if necessary.

## Three initial edges

It remains to consider only marked B groups. We have $`b=1,2`$,
or $`b\ge5`$ odd with all sizes at least four, or
$`b\ge6`$ even with at most one size two.

Put $`r=k+2`$, $`Y_i=i`$, $`F_i=M-i`$. Use as labels

```math
Y_1,\ldots,Y_r,\quad F_0,\ldots,F_{r-1}.
```

Give three of these labels to active members and the others to
the $`n`$ group parents. Here are the three edges to active
members, the first from C and the others from a B group X.
Take a largest B group for X.

| Case | C edge | X edges |
|---|---|---|
| $`n=3`$ | $`F_2F_1`$ | $`F_0Y_1,F_0Y_3`$ |
| $`n\ge5,b\le2`$ | $`F_2Y_k`$ | $`Y_1Y_{k+1},Y_1Y_{k+2}`$ |
| $`b\ge5`$ | $`F_0Y_k`$ | $`Y_2F_k,Y_2Y_{k+2}`$ |

All lengths used so far are the used labels with $`Y_r`$
replaced by $`F_r`$, as seen by taking differences and
including all the edges from 0.

For $`n=3`$ take the next label from the low end first.
Number $`F_i,Y_i`$ by $`2i,2i-3`$ respectively. In the other
two rows take the high end first and number them by
$`2i-1,2i-2`$. These are precisely the parent formulas for
the unused label and length intervals. The parents occupy
$`[-1,n+1]`$. C and its active member have positions
$`(4,2),(3,n-3),(-1,n-3)`$, respectively.

Assign all remaining active members in a piece of width zero.
These will occupy the next $`2Q-2`$ positions, using the same
alternation of ends. The remaining counts are then positive
on a single interval starting at $`-1`$. Their total is even
and only C and its active member are unmarked. The color sum
on $`[-1,n+1]`$ is $`k\bmod2`$, equal to the color sum on
those two positions in each row. The new positions are a
multiple of four in number. Hence the signed last level
theorem finishes.

## Crossing two unused positions

For $`b\le2`$, X is at 0. Place the other B, if present, at 1.
In that case X has size at least four by parity. Thus the
positive remaining active counts are even on an initial
interval starting at 0. Use the outward and backward B steps
of the [two passes][passes], giving width zero.

For $`b\ge5`$ put B groups at the first $`\min(b,n-3)`$
positions from 0, with X at 2. The remaining B groups use
$`n-1`$ and then $`n`$ as needed. There are at most two.
If none remain, the same walk works.

Otherwise set $`j=n-4`$. Place a group of size at least four
there and, if two groups remain, also at $`n-1`$. These are
available by the size conditions and $`j\ge3`$. Use the
ordinary outward steps up to but excluding $`j`$ and return
across these same groups after a local piece of width zero.
Its local positions are $`0,3`$ or $`0,3,4`$.

| Positions | High | Low | Pair cuts |
|---|---|---|---|
| 0,3 | 0,0,3 | 3,0,0 | (0,0,0) (3,2,0) |
| 0,3,4 | 0,0,3,3,4 | 4,3,3,0,0 | (0,0,0) (3,2,0) (4,4,0) |

The slots are the required initial interval in each row and
the cuts allow all further pairs. This proves the theorem.
$`\square`$

## Verification

```sh
uv run scripts/labeling-conjectures/check_single_active.py
```

The [checker][code] constructs complete labelings and verifies the
vertex labels and edge lengths, along with the cuts and slot formulas.

[thesis]: https://arxiv.org/pdf/1403.1564#page=86
[passes]: graceful-early-leaves.md
[exchange]: graceful-early-leaves.md#orders-in-the-even-groups
[levels]: graceful-levels.md#labels-across-levels
[signed]: graceful-mixed-centers.md#the-last-interval
[last]: graceful-slot-terminal.md
[cuts]: graceful-slot-residues.md#three-insertion-identities
[four]: graceful-even-active.md#four-groups-and-a-larger-size
[code]: ../scripts/labeling-conjectures/check_single_active.py
