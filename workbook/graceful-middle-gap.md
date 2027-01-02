# A gap after even counts

- [The lemma](#the-lemma)
- [Reaching the gap](#reaching-the-gap)
- [Three remaining requests](#three-remaining-requests)
- [The finite rows](#the-finite-rows)
- [Further suffixes](#further-suffixes)
- [Verification](#verification)

## The lemma

In the [last level problem][last] a count at position $`j`$ is the
number of children the parent needs there. With $`N`$ children we
must use each label and length index in $`[0,N)`$ once. For label
index $`x`$ the required length index is $`x+i`$ at $`j=2i`$ and
$`N-1-x+i`$ at $`j=2i-1`$.

**Lemma.** Suppose the counts, starting at 0, have the form

```math
E^k,\ 0,\ V_1,\ldots,V_t,
```

where each $`E`$ is independently a positive even number, $`k`$
is odd and all $`V_i`$ are positive. A placement exists under
either of the following conditions.

- The suffix consists of adjacent pairs whose two counts have
  the same parity. Different pairs need not agree.
- The same holds except for one extra even count at the end,
  the first pair is even and $`t\ge5`$.

Indeed $`N`$ is even and the last level parity test passes. The
two positions of each pair have the same color, since the first
is even and the color is $`\lfloor j/2\rfloor\bmod2`$. For example
$`(4,2,2,0,2,6,1,3,2)`$ satisfies the second condition.

For $`k\equiv1\pmod4`$ we can use **any** positive suffix passing
the test for the whole list if $`t`$ is even, or if $`t\ge2`$
and $`V_2\ge2`$. The test for general $`N`$ uses the color
$`\lfloor(j+(N\bmod2))/2\rfloor\bmod2`$.

## Reaching the gap

Use the [two lists of parents][rows]. Row $`i`$ of the high list
$`H`$ takes child slot $`2i-H_i`$ and row $`i`$ of the low list
$`L`$ takes $`2i+1+L_i`$. Both lists start at zero. A prefix takes
the first $`|H|+|L|`$ slots and advances the cursor by the width
$`w=|H|-|L|`$. It suffices to leave positive counts on a single
interval starting at $`q=w`$ or [one place earlier][signed].
Parity passes to the remaining requests since a parent's
contribution to the sum of length indices minus label indices
modulo two is independent of the child label.

We may drop a trailing zero. Otherwise use the [four-residue
theorem][rows] to serve the largest initial multiple of four
of the even counts. This leaves one or three of them. For each
remaining even count $`2h`$ take $`h`$ high and $`h-1`$ low rows
at that parent, then advance one place. This leaves a single
request at each of the last one or three positions before the gap.

Take the cursor now as 0. If just position $`-1`$ remains before
the gap and $`t`$ is even, [change ends][end]. This replaces
each position $`j`$ by $`j-(-1)^j`$, giving a positive list
on $`[0,t]`$. If $`t`$ is odd, take $`H=(-1,2)`$ and no low rows.
The slots are 1 and 0. We have $`V_2\ge2`$, leaving positive
counts from $`q=1=w-1`$. This proves the stronger assertion.

## Three remaining requests

Suppose there is one request apiece at $`-3,-2,-1`$. We give
the rows as finite lists of integers in [the checker][code],
named `SHORT`, `WHOLE`, `LONG`. Here are the identities they
certify. This also specifies the finite part of the proof
independently of the search for the rows.

**Short prefixes.** In the following list use the indicated
word at the start of $`V`$. Entries of 1 or 2 are exact, except
for entries written as lower bounds. Each row leaves all counts
from some $`q`$ positive, including the last one in the word, so
an arbitrary positive continuation is allowed. The index $`u`$
is 1, 3 or 5.

- $`1^{i-1},\ge3`$ for $`1\le i\le6`$.
- $`1^{u-1},2,\ge4`$.
- $`1^{u-1},2,2,\ge2,\ge2`$.
- $`1^{u-1},2,2,1^i,\ge b_i`$ for $`0\le i\le3`$, with
  $`(b_0,b_1,b_2,b_3)=(3,3,2,3)`$.

For instance for $`V_1\ge3`$ take $`H=(-1,-2,1)`$ and
$`L=(1,-3)`$. The slots are $`1,4,3,2,0`$, leaving positive
counts from 1.

**Whole lists.** Take a word of ones, with twos at $`u,u+1`$ if
$`u>0`$. For $`u=0`$ use $`t=2,4,6`$. For $`u=1,3,5`$ use
$`t=u+1,u+3,u+5`$. These are the twelve entries of `WHOLE`.

**Long prefixes.** Use $`u=0`$ or $`u=1,3,5`$ as above. For
$`u=0`$ take $`y\ge7`$ and $`g=4`$. Otherwise take $`y\ge u+6`$
and set $`g=3`$ for odd $`y`$, $`g=5`$ for even $`y`$.
Let $`q=y-g`$. Take the three negative requests, the word just
described through $`q-1`$, and a single request at $`y`$.
The rows have width $`q+1`$. We may thus use $`V_y\ge2`$, or a
one at $`y=t`$ since deleting it leaves no internal gap.

The seeds in `LONG` use $`7\le y\le11`$ for $`u=0`$ and
$`y-u=6,7,8,9,11`$ otherwise. To increase $`y`$ by $`g+1`$
append to $`H`$ the entries

```math
q,q+1,\ldots,y-1,\ y+g+1.
```

The old request at $`y`$ is now in the initial word. For $`u=0`$
the high and low lengths were $`q+2,1`$, otherwise $`q+3,2`$.
Thus if the old total length was $`s`$, the new slots are
$`s+1,\ldots,s+g,s`$. This proves the extension. The seeds cover
all residues needed for these increments.

## The finite rows

For clarity, these are the full checks on the finite rows.

1. In every row the slot formulas give the integers from zero
   through one less than the row total, exactly once.
2. In `SHORT` a row gives $`q,H,L`$ with $`q=w`$ or $`w-1`$.
   For each listed short word with every lower bound taken at
   equality, some row consumes the three negative requests,
   exactly the demands below $`q`$ and strictly less at every
   positive position from $`q`$ onwards. It has $`q`$ at most
   the first index given by a lower bound.
3. In `WHOLE` and the seeds of `LONG` count the occurrences of
   each parent in $`H,L`$ against the stated multisets.

These finite identities follow by substitution, implemented in
`audit`. To see that they suffice, find the first entry of $`V`$
above one. If absent use the whole or long rule with $`u=0`$.
If its index is at least 7 use that index as $`y`$ with $`u=0`$.
An entry of at least three at an earlier index is a short case.

A first two must be at the start of a pair, at $`u=1,3,5`$.
Its partner is even, so it either gives a short case or is
another two. Look for the next entry above one. If absent then
$`t`$ is even and we use the whole or long rule. Otherwise write
$`y`$ for its index. Use the long rule for $`y\ge u+6`$. For a
smaller index use the short words. Indeed a two in the second
place of a pair cannot follow a one. A two at $`u+2`$ has an
even partner, since an unpaired last entry there would force
$`u=1,t=3`$. This proves the lemma. $`\square`$

## Further suffixes

In the following variants assume the parity test for the
whole list passes.

**Odd $`k`$.** For $`k\equiv1\pmod4`$ we can also use an even
index $`y`$ with $`V_y\ge2`$ if all earlier entries are odd.
In fact while the second entry is one, take $`H=(-1,2)`$ and
no low rows. The new position $`-1`$ has the old first count,
odd. Serve pairs there until one remains, with $`H=L=(-1)`$
per pair. Again the empty position is at 0, but $`y`$ has
decreased by two. This works down to $`y=2`$.

For any odd $`k`$, a suffix beginning with at least six odd
counts, an even number of them, followed by at least two even
counts works. If $`k\equiv3\pmod4`$ use the short rule if
one of the first six counts exceeds one. Otherwise use the
long rule with $`u=0`$ at the first count above one.

**Even $`k`$.** For $`k>0`$ serve the initial multiple of four
leaving two or four even counts. Reduce these to one each as
before. The following rows suffice, with no other restrictions
on the positive suffix.

| Remaining | Require | High | Low |
|---|---|---|---|
| 2 | $`V_1\ge2`$ | −2,1 | −1 |
| 4 | $`V_4\ge2`$ | −4,−3,1,4 | −1,−2 |
| 4 | $`V_2,V_3\ge2`$ | −4,−3,2,3 | −1,−2 |

The first row leaves $`q=w=1`$. The others have $`w=2`$
and leave $`q=1`$ or $`q=2`$, the latter only when the
second row uses up $`V_1`$.

## Verification

```sh
uv run scripts/labeling-conjectures/check_middle_gap.py
```

The script also reconstructs length and label indices for sample
placements. Only the row identities enter the proof.

[last]: graceful-slot-terminal.md
[rows]: graceful-slot-residues.md
[signed]: graceful-mixed-centers.md#the-last-interval
[end]: graceful-two-groups.md#using-either-end
[code]: ../scripts/labeling-conjectures/check_middle_gap.py
