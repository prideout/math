# Two groups without earlier leaves

- [The remaining case](#the-remaining-case)
- [Using either end](#using-either-end)
- [One group moved](#one-group-moved)
- [Both groups unmarked](#both-groups-unmarked)
- [One marked group](#one-marked-group)
- [Five groups and one even count](#five-groups-and-one-even-count)
- [Verification](#verification)

## The remaining case

Consider a diameter-six tree rooted at its center. A group is
the set of children of a depth-one vertex. An active member has
a positive number of children, all leaves. Every other member
is an earlier leaf.

**Theorem.** Suppose the root, and every child of the root, have
odd numbers of children. Suppose each group has an odd number of
active members. Then there is a graceful labeling with 0 at the
root, using $`[0,M]`$ as vertex labels and $`[1,M]`$ as absolute
edge differences, each once, where $`M`$ is the number of edges.

By [the ordering argument][order] we need only treat exactly two
groups A without earlier leaves. Call these two groups $`U,V`$.
All $`b`$ other groups are of type C, with positive even numbers
of earlier leaves. Here $`b`$ is odd. Throughout, size means
number of active members. Mark an active member if it has an odd
number of children.

Try [the two passes][passes] first. If they fail then each group
is uniform since its size is odd. All C groups agree by the
three-block argument for $`b\ge3`$. They are marked, since
otherwise putting all marked A groups first gives a marked
prefix, which always passes. At least one A group, say $`U`$,
is unmarked.

## Using either end

Use [the stopping rule][stop]. We can put C groups before or between
the A groups. After all active members have labels, return once
through each C group following the last A group. The remaining
requests at the C groups we moved have negative indices. The last
A group is at $`-1`$ and needs nothing. The $`K`$ C groups still
following it have odd counts at $`0,\ldots,K-1`$. Next come the
counts of the active members in block order.

As proved there, to have the correct parity we need

```math
\sum_{i\ \mathrm{marked}}g_p(i)=0\pmod2,\qquad
g_p(i)=\left\lfloor\frac{i+p}{2}\right\rfloor\bmod2,
```

where $`i`$ numbers just the active members from zero and $`p`$
is the parity of the number of marks. Denote the actual final counts
by $`c_j`$. To realize them use the [row lists][slots] $`H,L`$
with child slots $`2i-H_i,2t+1+L_t`$ starting at zero. Each
prefix of size $`|H|+|L|`$ uses precisely that many initial slots
and advances the cursor by $`w=|H|-|L|`$. We finish with the
[positive theorem][last] if the remaining positive interval begins
at $`q=w`$ or by [its extension][signed] if $`q=w-1`$. The parity
is inherited after removing the assigned labels and lengths.

**Change of end.** If we start listing the remaining labels at the
other end, each child slot $`z`$ changes to $`z\oplus 1`$, toggling
its low bit. In an odd length interval the two indices of the middle
label are interchangeable. Thus the two row formulas show that the
parent position changes by the involution

```math
\pi(j)=j-(-1)^j.
```

It sends 0 to $`-1`$ and exchanges $`1,2`$, then $`3,4`$ and so on.
We use this change only with $`K`$ even, so the nonnegative parent
list has odd size. The changed list starts at $`-1`$, skips 0 and
continues from 1 through the original last position. Write $`d`$
for the new counts, thus $`d_{\pi(j)}=c_j`$. The assigned parent
labels and the required parity stay the same. Equivalently
$`g_1`$ is unchanged and $`g_0`$ changes by one everywhere, in
which case the total number of requests is even.

## One group moved

Move one C group before **both** A groups. We have $`K=b-1`$,
one negative count $`c_{-3}`$ positive even, and positive counts
at all positions starting at 0. In the changed order the negative
positions are $`-2,-1`$, with $`d_{-2}=c_{-3}`$ and $`d_{-1}=c_0`$.

Here are sufficient prefixes. All entries not mentioned are
arbitrary positive counts. The first two rows use the original
order, the next two the changed order. Each cut lists the parent
and the numbers of preceding high and low rows, for inserting
as many pairs at that parent as remain.

| Require | $`q`$ | High | Low | Cut |
|---|---|---|---|---|
| $`c_0\ge3`$ | 0 | 0 | 0 | (−3,0,1) |
| $`c_0=c_1=1,c_4\ge3`$ | 2 | −3,1,0,4 | 4,−3 | (−3,2,1) |
| $`c_0=c_1=c_2=1,c_3,c_4\ge2`$ | 3 | −2,1,−2,3,4 | −1,2 | (−2,0,1) |
| $`c_0=1,c_2\ge3,c_3,c_4\ge2`$ | 1 | −1,−2,4,1 | 1,3,−2 | (−2,3,2) |

For example in the last row we take the single request at
$`-1`$ and all at $`-2`$. At positions $`1,3,4`$ the counts in
the changed order are $`c_2,c_4,c_3`$. We use two, one and one,
respectively, leaving a positive interval from 1.

**Even position.** Suppose $`e\ge6`$ is even and $`c_e\ge2`$.
Require ones at 0 through $`e-4`$. Use the changed order. Take
$`L=(-1)`$, cut $`(-2,0,1)`$ and the following high rows.

| $`e`$ | High |
|---|---|
| 6 | −2,−2,1,5 |
| 8 | −2,1,−2,2,3,7 |

To increase $`e`$ by four, append $`e-4,e-3,e-2,e+3`$.
The old request at $`e-1`$ is now part of the initial interval.
There were $`e-2`$ high rows, so the new child slots are
$`e+1,e+2,e+3,e`$. Thus for every such $`e`$ this uses precisely
the negative counts, one each at $`1,\ldots,e-5`$ and one at
$`e-1`$ in the changed order. It leaves $`q=e-4=w-1`$.

## Both groups unmarked

Let $`U,V`$ have sizes $`r,t`$. Suppose first both are unmarked.
Failure of the two passes requires $`r+t\equiv2\pmod4`$, since
the marked block of odd length begins after $`r+t`$ positions.
Moving any one C group across both $`U,V`$ changes its starting
point by 2 modulo four. The sum changes by one.

If $`b=1`$ then a single active member of C with one child
suffices by [moving a singleton][singleton]. Otherwise put a
count at least three first, giving $`c_0\ge3`$. Hence take
$`K=b-1\ge2`$. If a remaining C group has at least four earlier
leaves, put it first among the remaining groups to get $`c_0\ge3`$.
Otherwise we have $`K`$ initial ones.

Let $`s`$ be the size of the moved C group. The two consecutive
unmarked blocks after it begin at $`x=K+s`$ in the final list.
If every count in the moved group is one, then $`x`$ is odd and
at least three. For $`x=3`$ take the third short row. For
$`x\ge5`$ use the even position $`e=x+1`$.

If the moved group has a count at least three and $`K\ge6`$, put
it first in that group and take $`e=K`$. For $`K=4`$, or for
$`K=2,s\ge3`$, put it at 4 and take the second row.
For $`K=2,s=1`$ use the last short row.

## One marked group

Now let $`V`$ be marked. Let $`\beta`$ be the total size of the C
groups. Failure of both orders of $`U,V`$ before the C groups
requires

```math
r\equiv t\equiv\beta\pmod4.
```

Indeed $`p=0`$. Compare the sum over $`U`$ to the sum over all
$`r+t+\beta`$ active positions. A block of odd size $`r`$
starting at $`i`$ has sum $`g_0(i)+(r-1)(1+i)/2`$ modulo two.
Taking $`i=0,t`$ gives the stated condition. Under this condition
the sum passes precisely when the active index starting $`U`$ is
2 or $`-r`$ modulo four.

In particular we can put any one C group first. Follow it by
$`V,U`$ if its size agrees with $`r`$ modulo four and $`U,V`$
otherwise. This deals with $`b=1`$ as before. It also deals with
any C group having at least four earlier leaves if $`b\ge3`$,
by leaving that group first after the A groups and thus getting
$`c_0\ge3`$.

Assume every C group has two earlier leaves. Choose two C groups
of equal size modulo four. Put $`V`$ first, then this pair, then
$`U`$, then the rest. The start of $`U`$ is now congruent to
$`t+2\equiv-r`$ in active order. The negative positions are
$`-3,-2`$, both with count two. Here we use **only the original
order** of the final list. Take the [two-parent prefixes][rows]
and one more short row. For $`c_0=c_1=1,c_3\ge3`$, take

```math
H=(-2,-2,-3,3,3),\qquad L=(0,-3,1).
```

This leaves $`q=2`$.

For $`b\ge5`$ the initial $`K=b-2`$ ones are at least three
in number. The first count exceeding one is either at some
$`x\ge6`$, or is at least three at 3, 4 or 5, since $`U`$
starts no earlier than 6. The long or short prefixes apply.

For $`b=3`$ we have one initial one. If any marked member in
the chosen pair has at least three children we can put it first
of the pair. When $`t=1`$ this gives $`c_2\ge3`$. When
$`t\ge3`$, first check whether $`V`$ contains a count at least
three. If so put it at 2. Otherwise $`V`$ consists of ones,
and the first count exceeding one is at 4 or later. The active
members of $`U`$ begin no earlier than 6 in the final list.
The same short and long rows therefore settle all $`t\ge3`$.

Suppose $`t=1`$. The chosen pair now has only counts one.
If the single count at $`V`$ is one, and the pair has total
size at least six, use the long row at the start of $`U`$.
If the pair has total size two and $`r\ge5`$, position 6 also
works when the count at $`V`$ is one.

For the remaining cases with $`t=1`$ there must be a C group
of size $`s\equiv3\pmod4`$, since $`\beta\equiv1\pmod4`$.
Switch back to moving only that group, followed by $`U,V`$.
Now $`K=2`$. If any member of this group has at least three
children put it at 4 and use the second short row. Otherwise
there are $`2+s`$ initial ones. If $`r\ge5`$ or the single count
at $`V`$ is at least three, position $`e=3+s`$ has count at
least two. The even position rule applies.

## Five groups and one even count

Only the following family remains, writing out the child counts
of all group members. The group order shown is for identification.

```math
U=(2h),\quad V=(1),\quad C_1=C_2=(1,0,0),\quad
C_3=(1,\ldots,1,0,0),\qquad h\ge1.
```

In $`C_3`$ there are $`s\equiv3\pmod4`$ ones. Indeed the chosen
pair has total size two and both groups in it have only one
active member, with one child.

For $`s=3,7`$ use group order $`C_1,V,U,C_2,C_3`$. The final
counts are two at $`-3`$, $`2h`$ at 4, and ones elsewhere on
$`[0,s+6)`$. The following lists supply **all** requests, using
the cut to enlarge the count at 4.

| $`s`$ | High | Low | Cut |
|---|---|---|---|
| 3 | 0,−3,3,4,−3,4,5,6,7,8 | 2,1 | (4,3,1) |
| 7 | 0,1,−3,4,4,5,−3,6,7,8,9,10,11,12 | 2,3 | (4,6,2) |

For $`s\ge11`$ put $`V`$ first, then all C groups, then $`U`$.
The start of $`U`$ is $`x=s+3\equiv2\pmod4`$, as required.
Take $`L=(0,-3,-2)`$. We use two each at $`-4,-3,-2`$, one
each at $`0,\ldots,x-9`$ and one at $`x`$. These are the initial
high lists, allowing all residues modulo nine.

| $`x`$ | High |
|---|---|
| 14 | −2,−4,−3,1,−4,2,3,4,5,14 |
| 15 | −2,−4,−4,2,1,−3,3,4,5,6,15 |
| 16 | −2,−3,−4,2,1,−4,3,4,5,6,7,16 |
| 17 | −2,−4,−4,2,3,1,−3,4,5,6,7,8,17 |
| 18 | −2,−4,−3,2,3,1,−4,4,5,6,7,8,9,18 |
| 19 | −4,−4,2,1,−2,3,4,−3,5,6,7,8,9,10,19 |
| 20 | −2,−4,−3,2,3,1,4,−4,5,6,7,8,9,10,11,20 |
| 21 | −4,−4,2,1,−2,3,4,5,−3,6,7,8,9,10,11,12,21 |
| 22 | −4,−4,2,1,−3,3,4,5,6,−2,7,8,9,10,11,12,13,22 |

To increase $`x`$ by nine append $`x-8,\ldots,x-1,x+9`$
to the high list. At the old high length $`x-4`$, these new
rows take slots $`x,\ldots,x+7,x-1`$. The old request at $`x`$
is part of the new initial interval. This gives all the prefixes
with $`q=x-8=w-1`$. The last level theorem now finishes the proof.
$`\square`$

## Verification

```sh
uv run scripts/labeling-conjectures/check_two_groups.py
```

The [checker][code] verifies the tables, both recurrences and the
cuts for additional pairs. It also constructs labelings and checks
the actual prescribed counts, labels and lengths.

[order]: graceful-odd-active.md
[passes]: graceful-early-leaves.md
[stop]: graceful-one-group.md#stopping-the-return-early
[slots]: graceful-slot-residues.md
[last]: graceful-slot-terminal.md
[signed]: graceful-mixed-centers.md
[rows]: graceful-one-group.md#two-parents-still-to-serve
[singleton]: graceful-penultimate.md#returning-to-diameter-six
[code]: ../scripts/labeling-conjectures/check_two_groups.py
