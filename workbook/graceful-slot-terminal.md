# The last level with prescribed positive counts

- [One parity test](#one-parity-test)
- [Necessity](#necessity)
- [Choosing the width](#choosing-the-width)
- [Stopping a move at the boundary](#stopping-a-move-at-the-boundary)
- [The two endings](#the-two-endings)
- [Seven exceptional moves](#seven-exceptional-moves)
- [Consequences for siblings](#consequences-for-siblings)
- [Verification](#verification)

## One parity test

Let $`c_0,\ldots,c_{n-1}`$ be **positive** integers of sum $`N`$.
We have $`N`$ unused labels $`[a,b]`$ and $`N`$ unused lengths
$`[l,h]`$. The parents at positions $`2i`$ and $`2i-1`$ have
labels $`a+h-i`$ and $`a-l+i`$, respectively. Take
$`l>\lfloor n/2\rfloor`$, so they are outside the label interval.
Position $`j`$ must receive exactly $`c_j`$ children, one per unused
label. Every length must occur once.

**Theorem.** A placement exists if and only if the number of
colored positions with odd counts is even. Color positions by
the following rule.

| Total $`N`$ | Colored residues modulo four |
|---|---|
| Odd | 1 and 2 |
| Even | 2 and 3 |

For instance $`(1,2,2)`$ works. The [four-residue test][test] for
a repeatable placement would fail. Take $`[a,b]=[2,6]`$ and
$`[l,h]=[2,6]`$. The parents are $`8,1,7`$. The respective sets
of child labels $`\{2\},\{4,6\},\{3,5\}`$ give lengths 6, then
3 and 5, then 4 and 2.

Here the new children are the last level. There is no need to
preserve an interval for a later level. We can also allow certain
[zeros before the last position](graceful-penultimate.md).
In particular $`N`$ and
$`n`$ can have different parity. The test also gives the exact
positive support of the permanent below.

## Necessity

Index labels by $`x`$ for $`a+x`$ and lengths by $`y`$ for
$`h-y`$. Both range from 0 to $`N-1`$. Taking differences gives

```math
y =
\begin{cases}
x+i & (j=2i), \\[2pt]
N-1-x+i & (j=2i-1).
\end{cases}
```

Give each matrix entry $`(y,x)`$ the sum of $`X_j`$ over the
parents satisfying these equations. In its permanent the coefficient
of $`\prod_j X_j^{c_j}`$ counts the placements.

Sum $`y-x`$ modulo two. The left side vanishes since the two
indices are permuted. For $`N`$ odd each parent contributes
$`\lceil j/2\rceil`$ per child. For $`N`$ even it contributes
$`\lfloor j/2\rfloor`$ modulo two. This proves necessity.

## Choosing the width

Let $`f_i`$ be the sum of the counts at positions congruent to
$`i`$ modulo four, reduced modulo two. The test says

```math
f_1+f_2=(f_0+f_2)(f_1+f_3)
\qquad\text{in }\mathbb F_2.
```

Indeed the right side is $`(N-1)(f_1+f_3)`$. The solutions in
order $`0,1,2,3`$ are

```text
0000  1000  1100  1110   and their complements.
```

Thus there is a unique $`W\in[n-3,n]`$ such that subtracting
one request at every position in $`[0,W)`$ leaves the four sums
equal modulo two. Take the prefix length modulo four indicated
by the displayed list. For $`n=1,2`$ the unused final bits are
zero, so $`W\ge0`$ in those cases too.

Use this prefix as the **baseline**. The remaining requests,
called extras, have even total $`2R=N-W`$ and exclusive or zero
on their two-bit residues. This is the [extra request
criterion][xor]. We shall supply $`W+R`$ high rows and $`R`$
low rows by the [slot formulas][slot]

```math
z=2y-H_y,\qquad z=2t+1+L_t.
```

The child slots $`z`$ list labels in order $`a,b,a+1,b-1,\ldots`$.
High rows take lengths $`h-y`$ and low rows take $`l+t`$.
Thus obtaining each slot exactly once suffices. The difference
of the two row counts is called the width. We concatenate pieces
by increasing the next piece's parent positions by the current
width, called the cursor.

When $`n=W`$ this problem is exactly the [four-residue theorem][test].
Otherwise call positions $`W,\ldots,n-1`$ the tail. If $`c_W\ge2`$,
remove one request there and increase $`W`$ by one. That removes
two copies from the extras and keeps all counts positive. Solve
the shorter tail and append one low row with local parent $`-1`$.
This uses the removed request and brings the width back to $`W`$.

It remains to treat $`c_W=1`$. For a tail of length one, increase
that count to two and the width to $`W+1`$. The extras do not
change. The last high row must use the largest parent $`W`$ to
keep its child in range. Its child is last. Drop this row.

## Stopping a move at the boundary

The tail now has two or three positions with counts $`1,A`$ or
$`1,A,B`$. In the former case set $`B=0`$. Apply [the move
rule][moves] to the baseline positions and their extras, keeping
the tail in reserve. Each completed move preserves even size
and exclusive or zero on **all** remaining extras. We cannot
exhaust the interior extras. Otherwise those in the tail would
have even counts at each position, since they occupy at most
three residues. The first count is one.

The rule must therefore stop during an unfinished move. Translate
the pending position to 0, so the cursor is 1. Write $`u`$ for the
translated start of the tail. We have an odd word $`E`$, including
the possibility `0`, and its recorded pairs. All its digits are
less than $`u`$. There may be one further interior request $`b<u`$
that does not close the word. The baseline remains at positions
1 through $`u-1`$.

Use the last tail position as $`c`$, so $`c=u+1`$ or $`u+2`$.
Keep $`b`$ if present. If it is absent take a second request at
$`c`$ as $`b`$ whenever possible. Otherwise take $`b=u+1`$.
This last situation requires a three-position tail with $`B=1`$.
Indeed with a two-position tail and no interior $`b`$, the even
total forces $`A`$ even.

Let $`A',B'`$ be the remaining counts at $`u+1,u+2`$ after using
$`b,c`$. They have the same parity by the total count. The
exclusive or of $`E,b,c`$ must now have the residue of

```math
d=\begin{cases}
u & A',B'\text{ even}, \\[2pt]
u-1 & A',B'\text{ odd}.
\end{cases}
```

In fact the remaining extras have this exclusive or, since the
three consecutive residues have the same exclusive or as the
fourth one. We have $`c-3\le d<c`$, so $`b`$ cannot close $`E`$.
The [ordinary move][moves] uses precisely this $`d`$ unless
$`Ebc`$ is an exceptional word, treated below.

## The two endings

An ordinary move supplies the baseline from 1 through $`d`$,
the word and pairs, and $`[b]+[c]-[d]`$, where brackets denote
single requests. Its final cursor is $`d+1`$. This cancels
the baseline request at $`d`$, even if it was only formal.

**Even case.** The cursor is at $`u+1`$ and the unsupplied
requests are one at $`u`$ and the counts $`A',B'`$. If $`B'>0`$
then $`A'\ge2`$. Indeed the only time we touch $`u+1`$ in a
three-position tail is when $`B=1`$ and $`B'=0`$.

If $`B'>0`$, take a high row at $`u+1`$, then serve all pairs
at $`u+2`$ at the new cursor, then a low row back at $`u+1`$.
Serve all remaining pairs at $`u+1`$ and take the final low row
at $`u`$. Each pair at the cursor uses local parent 0 in both
lists. The two single steps use local parent 0 going forward
and $`-1`$ going back.

**Odd case.** The cursor is at $`u`$. The baseline request at
$`u-1`$ is still needed, together with one at $`u`$ and the odd
counts $`A',B'`$. When both are one the local lists

```math
H=(0,1),\qquad L=(2,-1)
```

give child slots $`0,1,3,2`$ and width zero. Use the [pair
insertion identity][ins] at cuts $`(1,1,0)`$ and $`(2,2,0)`$.
In a triple $`(j,r,t)`$ we insert local parent $`j`$ after
$`r`$ high rows and after $`t`$ low rows, once in each list per
pair. Apply the later cuts first. This covers all odd counts
and leaves the cursor at $`u`$.

## Seven exceptional moves

All 13 exceptional words in the [move rule][moves] have
$`c-d=2`$ or 3. Thus an exception here needs $`c=u+2`$.
In particular a two-position tail never causes one.
A choice $`b=u+1`$ from the tail would require $`d=u`$ and
$`c-b=1`$. No exceptional word has both differences
$`c-d=2,c-b=1`$. Keep just the words for which the preceding
digits of $`E`$ are below $`u`$ and $`b<u`$ or $`b=c`$.

The following rows supply the **whole** ending from cursor 1
to $`u`$, including the tail. Parent entries in the two lists
are local, so subtract one from each position. The columns
$`A,B`$ are the minimum counts **before** using $`b,c`$.
They follow from the parity rule and the number of copies of
$`c`$ that the move requires.

| Word | $`u`$ | $`A,B`$ | High | Low |
|---|---|---|---|---|
| 014 | 2 | 1,2 | 0,0,3,1 | 2,3,−1 |
| 025 | 3 | 2,1 | 0,1,2,3,1 | 4,3,−1 |
| 033 | 1 | 1,3 | 0,1,2 | 2,2,−1 |
| 066 | 4 | 2,2 | 0,1,−1,4,5,4 | 3,5,2 |
| 077 | 5 | 1,3 | 0,1,2,−1,5,6,6 | 4,6,3 |
| 02225 | 3 | 2,1 | 0,1,2,3,1,1 | 4,1,3,−1 |
| 06669 | 7 | 2,1 | 0,1,2,3,−1,5,8,7,6,5 | 5,5,7,4 |

Use these cuts for all further pairs, including those recorded
in the word. The order shown is earliest first.

| Word | Cuts |
|---|---|
| 014 | (2,3,0) (3,3,0) |
| 025 | (3,3,0) (4,4,0) |
| 033 | (1,1,0) (2,2,0) |
| 066 | (4,5,1) (5,6,1) |
| 077 | (5,7,1) (6,7,1) |
| 02225 | (1,1,0) (3,3,0) (4,4,0) |
| 06669 | (5,8,0) (8,8,1) (7,9,2) |

For each row check the two parent lists against the remaining
baseline, interior extras and tail. Substitution in the slot
formulas gives exactly the required child interval. At each
cut the child slots in the two prefixes are the nonnegative
integers of the parity of $`j`$ below $`2r-j`$, and those of
the other parity below $`2t+1+j`$. This is precisely the pair
insertion identity. Thus these rows cover all exceptional
moves, completing the proof. $`\square`$

## Consequences for siblings

In the [level construction][levels] we can permute the parents
within each sibling family before assigning their children.
If one family has both colors of positions and both parities of
counts, swapping two siblings can set the total parity either
way. Otherwise each family has a fixed contribution and summing
them decides feasibility.

Equivalently, for $`k`$ even counts on $`n`$ positions, the
exclusive or of their residues must be one of the values

```math
\bigoplus_{n-d\le j<n}(j\bmod4),
\qquad 0\le d\le\min(n,3),\qquad d\equiv k\pmod2.
```

Indeed the chosen positions record the change from all counts
one, and the suffix records the change in baseline. Their
combined list must have even size and exclusive or zero.
This version uses the same four possible values as the earlier
levels.

## Verification

The [script][script] checks the list of exceptional words,
the tables and all insertion identities. It also reconstructs
actual labels and lengths from the two lists. The proof uses
only the identities and the [four-residue theorem][test].
The individual assignments are additional checks.

```sh
uv run scripts/labeling-conjectures/check_slot_terminal.py
```

[test]: graceful-slot-residues.md
[xor]: graceful-slot-residues.md#one-pending-request
[slot]: graceful-slot-polynomials.md#the-two-sets-of-rows
[moves]: graceful-slot-residues.md#how-to-choose-a-move
[ins]: graceful-slot-residues.md#three-insertion-identities
[levels]: graceful-levels.md
[script]: ../scripts/labeling-conjectures/check_slot_terminal.py
