# A polynomial for simultaneous placements

- [The two even positions](#the-two-even-positions)
- [The two sets of rows](#the-two-sets-of-rows)
- [Parity and the permanent](#parity-and-the-permanent)
- [Cancellation in the determinant](#cancellation-in-the-determinant)
- [Reducing the interval](#reducing-the-interval)
- [Moving one request](#moving-one-request)
- [The long rows](#the-long-rows)
- [The short rows](#the-short-rows)
- [An example and a limitation](#an-example-and-a-limitation)
- [Verification](#verification)

## The two even positions

Take the parent slots of the [diameter-six construction][two]. The
number of children requested at **each** slot is prescribed. We put
the labels and lengths in place simultaneously. This permits some
assignments that are impossible when taking endpoints one at a time.

**Theorem.** Suppose all counts are positive and exactly two are
even. There is a repeatable assignment, in the sense below, if and
only if the two even positions are congruent modulo four.

Positions start at 0. For example, the list

```math
(2,3,1,3,1,1,5,9,1,3,1,7,2)
```

works. The first and last positions differ by 12. We cannot
reorder the counts. There is no bound on the odd counts between
them. In particular we need no run of consecutive ones.
The [four-residue theorem][res] handles arbitrarily many even
positions. Here we give a shorter independent proof for two.

This is a coefficient question with a sparse matrix. We first
derive the necessary conditions and factor its determinant. The
signed coefficient vanishes for an infinite family of positive
examples. To prove existence we work directly with terms of the
permanent. A single unfilled request can move across an arbitrarily
long interval. Four short identities handle its passage.

## The two sets of rows

Let $`n`$ be the number of parents, $`c_j`$ their requested counts
in order, and put

```math
N=\sum_{j=0}^{n-1}c_j,\qquad R=(N-n)/2,\qquad K=n+R.
```

We assume $`R`$ is a nonnegative integer. Start with equally long
vacant intervals $`[a,b]`$ of labels and $`[l,h]`$ of edge lengths,
each with at least $`N`$ elements. The parents in slots $`2i`$ and
$`2i-1`$ have labels $`a+h-i`$ and $`a-l+i`$, respectively, on
opposite sides of the vacancies. This is the local convention in
the [two walks][two]. Interchanging the sides gives the reflected
version.

We take the first $`N`$ child slots $`z=0,\ldots,N-1`$ in the order

```math
a,b,a+1,b-1,\ldots.
```

Use the highest $`K`$ lengths and lowest $`R`$ lengths. Require the
high lengths on parent and child slots of like parity and the low
lengths on slots of unlike parity. Call this a **repeatable
assignment**. If there are at least $`\lfloor n/2\rfloor`$ labels
left over, this parity rule is automatic. Indeed a like-parity
pair always has a high length, and an unlike-parity pair has
length at most $`l+R+\lfloor n/2\rfloor-1`$.

Write $`H_y`$ for the parent index used with length $`h-y`$, and
$`L_t`$ for the one used with length $`l+t`$. Taking differences
gives the entire test.

| Rows | Range | Child slot |
|---|---|---|
| High | $`0\le y<K`$ | $`z=2y-H_y`$ |
| Low | $`0\le t<R`$ | $`z=2t+1+L_t`$ |

The lists $`H,L`$ together must give the required multiset of
parents. The displayed child slots must give $`[0,N-1]`$ exactly
once. The unused intervals are then the same as after a repeatable
grid walk. The walk uses $`K`$ forward and $`R`$ backward steps,
since its net advance is $`n`$. The forward steps use like parities.

**Concatenation.** In any piece let its width be
$`w=\#H-\#L`$. To concatenate, add the first width to **every**
parent in the second piece, then append the two high lists and
the two low lists. Both formulas increase all its child slots by
the total size of the first piece. We can thus work with pieces
that request parents outside their own width. Only the final
parent multiset matters. For example $`H=L=(0)`$ has width zero
and gives a pair of children to the slot at the current position.
Using $`-1`$ instead gives the pair to the preceding slot.

## Parity and the permanent

Use columns $`z`$, high rows followed by low rows, and variables
$`X_j,Y_{t,j}`$. Entries with a parent index outside $`[0,n-1]`$
are zero. The nonzero entries are

```math
A_{y,z}=X_{2y-z},\qquad A_{K+t,z}=Y_{t,z-2t-1}.
```

On setting $`Y_{t,j}=X_j`$, the coefficient of $`\prod_j X_j^{c_j}`$
in $`\mathrm{per}\,A`$ counts the assignments. There are two useful
identities even before we identify the variables.

```math
\sum_j j(c_j-1)=2\sum_t L_t,\qquad
\sum_{j\ \mathrm{odd}}(c_j-1)=2\#\{t:L_t\ \mathrm{odd}\}.
```

For the first, sum the child slots using both row formulas and
subtract $`N(N-1)/2`$. For the second, count odd child slots.
A low row switches parity. Hence the number of odd parents equals
$`\lfloor N/2\rfloor-R`$ plus twice the number of odd low parents.

**Four residues.** The four sums of $`c_j-1`$ in the classes
$`j\bmod4`$ all have the same parity. Indeed the total and the
sum on odd positions are both even. Subtract the second identity
from the first modulo four to see that the sums on classes 2 and
3 have the same parity as well. With just two even counts they
must therefore be in the same class. This proves necessity.

## Cancellation in the determinant

Let $`X(w)=\sum_j X_jw^j`$ and let $`D_n`$ be the determinant with
$`R=0`$. With out-of-range variables still zero we have, up to
a fixed sign,

```math
\det A=\pm D_n\det B,\qquad
B_{t,u}=\sum_j(-1)^j X_jY_{t,j+2(u-t)}
\quad(0\le t,u<R).
```

Interpret columns as coefficients in ascending powers of $`w`$.
The high rows take the even coefficients of $`X(w)F(w)`$.
Therefore they kill the $`R`$ columns

```math
F_u(w)=w^{2u+1}X(-w),\qquad 0\le u<R.
```

The low rows on these columns are exactly $`B`$. Complete the
columns to a basis over the rational function field by putting
first the monomials of degrees $`0,\ldots,n-1`$, then those of
degrees $`n+1,n+3,\ldots,n+2R-1`$. The leading degrees of the
$`F_u`$ are precisely the omitted ones. The change of basis has
determinant $`\pm X_{n-1}^R`$. On the first $`K`$ columns the
high block has determinant $`D_n X_{n-1}^R`$ by triangularity.
Canceling proves the polynomial identity.

Consider even counts 2 at 0 and $`4d`$, all other counts 1, with
$`n=4d+1`$ and $`d\ge1`$. Here $`R=1`$ and the first sum forces
$`L_0=2d`$. The factor $`B_{0,0}`$ requires $`X_{2d}`$ as well
as $`Y_{0,2d}`$. But there is only **one** request at $`2d`$.
The signed coefficient is zero even with the low row fixed. For
$`d=1`$ the permanent coefficient is 2. The two assignments use
$`L=(2)`$ and

```math
H=(0,0,3,1,4,4)\quad\text{or}\quad H=(0,1,0,4,3,4).
```

The construction below shows positivity for every $`d`$.

## Reducing the interval

A single positive odd count $`1+2r`$ takes a piece of width 1 with
$`r+1`$ high and $`r`$ low entries, all zero. We can discard such
prefixes or suffixes. Thus consider positions $`0,\ldots,D`$ with
$`4\mid D`$ and even counts at the ends.

**Overlap.** A solution on $`[0,p]`$ uses the last high row for
parent $`p`$ and the last child slot. Indeed these are forced by
$`2(K-1)=p+N-1`$. Delete just that row. We can now concatenate a
solution on $`[p,D]`$. The new count at $`p`$ is the sum of the two
counts there minus one. Thus if an interior multiple $`p`$ of four
has count at least 3, split there with end counts 2 and $`c_p-1`$.
Both are positive even. Inducting on the length of the interval
reduces to the case

```math
c_j=1\quad(0<j<D,\ 4\mid j).
```

Write $`r_j=\lfloor(c_j-1)/2\rfloor`$ for the number of extra
pairs. We give a construction for all such lists.

## Moving one request

Maintain an index $`a`$ divisible by four and a cursor $`C`$,
the width used so far. We still owe

1. one request at $`a`$ and one at $`D`$,
2. one at every position $`C,\ldots,D`$,
3. $`r_j`$ extra pairs at each position $`j\ge C`$.

Start with $`C=a=0`$. Always $`a\le C\le a+3`$. A move either
finishes or raises $`a`$ to $`b=a+2m`$ for some even $`m\ge2`$.
A finish takes $`b=D`$ and has type $`s=0`$. Every other move
borrows **one pair** from $`b+s`$, where $`s\in\{1,2,3\}`$ and
$`r_{b+s}>0`$. It leaves a single request at $`b`$.

**Choice of move.** Look first at $`b=a+4`$.

- If $`b=D`$, finish.
- If there is a pair at $`b+1`$, take $`s=1`$.
- Otherwise take $`s=3`$ if $`b+4<D`$ and there is a pair at
  $`b+3`$.
- In all other cases try $`b=a+8,a+12,\ldots`$ in order. Finish
  upon reaching $`D`$. Otherwise take the first $`b`$ with an
  extra pair in its following three positions, using the smallest
  available $`s`$ there.

Define $`q=m`$ and $`e=1+[s\ge2]`$. The exception is a move of
distance four with $`s>0`$, where $`q=3`$ and $`e=s`$.

First advance the cursor to $`a+q`$ by taking single odd counts,
leaving the request at $`a`$ untouched. This is possible even for
a finish of distance four. Only a move with $`m=2,s=3`$ could
leave the cursor three past $`a`$, and it was forbidden just
before that finish. Use the zero-width pairs at $`a+q`$ too.

Now use a piece of width $`w=2m+e-q`$ starting there. In **local**
positions its basic requests are

```math
[0,w-1]\quad\text{and one }-q.
```

Here and below intervals in a multiset give one copy of each
entry. For a finish add one more $`2m-q`$. Otherwise delete the
entry $`2m-q`$ and add two copies of $`2m+s-q`$.

This consumes the old request at $`a`$. On a move with $`s>0`$,
decrease $`r_{b+s}`$ by one and take $`a=b,\ C=b+e`$. In
particular the borrowed pair can be at or beyond the new cursor.
On a finish only the extra pairs at $`D`$ remain. Use the
zero-width piece at $`-1`$ for those.

**Extra pairs inside the piece.** The following are the only
additional pairs we may have to include, in the old global
coordinates. The numbers in these positions are arbitrary.

| $`m`$ | $`s`$ | Positions |
|---|---|---|
| 2 | 0 | $`a+3`$ |
| 2 | 3 | $`a+6`$ |
| 4 | any | $`a+6`$ |
| 4 | 0 | also $`a+7`$ |

To check the table, when skipping the block at $`a+4`$ we may
leave pairs at $`a+6`$, and at $`a+7`$ only if $`D=a+8`$. For
$`m\ge6`$ we have already handled $`a+6`$ at or before the new
piece starts. Every later block skipped is empty of extra pairs.
When $`e=2`$, position $`b+1`$ had no extra pair. The case $`e=3`$
accounts for the second line of the table. This proves the
invariant provided we can supply the pieces.

## The long rows

For $`q=m`$, first ignore the extra pairs in the table. Take
$`L=(s)`$. The following high lists are seeds, and the final
column shows how to enlarge them.

```text
s   m    H                        insert
0   2   -2 2 1 2                  2 1
1   2    0 -2 3 3                 3 2
2   4    0 -4 3 1 6 6 5           3 4 1 6
2   6    0 -6 3 1 4 8 5 8 7       3 4 1 6
3   4    0 -4 2 1 7 7 5           1 4 7 2
3   6    0 -6 2 1 7 4 9 5 9       1 4 7 2
```

The two row formulas check each seed. To increase $`m`$ by the
length $`p`$ of the insertion, change $`-m`$ to $`-(m+p)`$,
insert the given list immediately after it, and increase every
entry in the old high suffix by $`p`$. Keep the low row unchanged.

Here is a check for all repetitions. The old high suffix shifts
its child slots by $`p`$ too, as does the child at $`-m`$. For
both parents and children consider the fixed prefix excluding
the negative entry and including the low row. Write $`F`$ for
its multiset and $`I`$ for the multiset supplied by the insertion.
In each case the identity to check is

```math
F\uplus I=[0,p-1]\uplus(F+p),
```

where $`F+p`$ translates every entry. Indeed the desired new
parents are obtained by translating all the old nonnegative
parents by $`p`$ and adding $`[0,p-1]`$. The negative request has
already moved. The child slots must transform in exactly the
same way. The two fixed multisets for $`s=0`$ are $`\{0\}`$ and
$`\{1\}`$. For $`s>0`$ they are $`\{0,s\}`$ and $`\{0,s+1\}`$.
For instance at $`s=3`$ the four inserted high rows starting at
$`y=2`$ give parents $`1,4,7,2`$ and children $`3,2,1,8`$, as
required. This proves the extension rule. The seeds now cover all
the needed even $`m`$.

## The short rows

For $`m=2,s>0`$ the cursor offset is $`q=3`$. The two rows are

```text
s   H              L
1   -3 2 2         0
3    0 -3 3 4 4    2
```

We give a rule for inserting the extra pairs from the table.
Choose a parent $`j`$ in local coordinates and cuts after $`u`$
high and $`v`$ low entries. Put $`j`$ at both cuts. The new
children are

```math
P=2u-j,\qquad Q=2v+1+j.
```

Both old suffixes shift their children by two. If the old size
is $`M`$, it suffices that $`P,Q\in[0,M+1]`$ and the old suffixes
together have precisely the children

```math
\{P,P+2,\ldots\}\cap[0,M-1]\quad\text{and}\quad
\{Q,Q+2,\ldots\}\cap[0,M-1].
```

These progressions have opposite parities. After insertion we
can repeat at the same cuts since the suffixes now include the
inserted entries. Here are the cuts, using the rows already
given unless specified below.

```text
m   s    j    u   v
2   0    1    2   1
2   3    3    5   1
4   0    2    4   1
4   0    3    4   1
4   1    2    5   1
4   2    2    4   0
4   3    2    4   1
```

For $`m=4,s=0`$ the two choices give the same unordered pair
$`\{P,Q\}=\{5,6\}`$. We can use both in any order.

For the last two lines use these rows.

```text
s   H                        L
2   -4 0 3 6 1 5 6           2
3   -4 2 2 3 2 1 7 7         0 5
```

The last row already includes **one** extra pair at 2. If none
is wanted use the long-row seed instead. Direct substitution
checks the cuts. All steps of the construction are now justified,
proving sufficiency. $`\square`$

## An example and a limitation

Return to the example at the start. The first move is from 0
to 4, borrowing a pair at 7. In fact $`s=3`$, since position 5
has count 1. At position 6 the two extra pairs go in the second
short row. The new cursor is 7. Three extra pairs at 7 remain.
The next move is to 8, borrowing at 9. We finish at 12. Here
are the high and low lists for the whole example.

```text
H 0 1 1 2 3 3 0 6 7 7 6 6 7 7 7 4 9 9 9 8 12 11 11 11 11 12
L 1 3 5 6 6 7 7 7 7 10 11 11 11
```

There is a strict difference from the [grid walk][walk]. For
two 2's at 0 and $`4d`$ with all other counts 1 and $`d\ge2`$,
every vertical step of a repeatable walk would have to go up,
since there are $`2d`$ such steps. The walk must take both
horizontal steps at height 0 before leaving it. The first
vertical step must therefore be in column 2. Each intermediate
row has just one horizontal step, so the successive vertical
columns would be a permutation of $`1,\ldots,2d`$ starting at 2
and changing by one at each step. This is impossible.

In a tree the order of the parents may be free. For a first
level with odd size $`n`$, the theorem permits us to keep any
order satisfying the congruence, for example when the positions
matter for a second level. If every new vertex then has an odd
positive number of leaf children, use the ordinary single-slot
rule at the next level. With arbitrary prescribed parities at
that level one must check how the children were distributed
among their parents. The coefficient argument does not remove
that condition.

## Verification

[The script][code] implements the construction in `assign(counts)`.
It checks the seed rows, both multiset identities, the cuts,
the smallest cancellation example and actual tree labelings.
It enumerates no assignments for the construction.

```sh
uv run scripts/labeling-conjectures/check_slots.py
```

[res]: graceful-slot-residues.md
[two]: graceful-diameter-six.md#two-walks
[walk]: graceful-center-walks.md#the-two-coordinates
[code]: ../scripts/labeling-conjectures/check_slots.py
