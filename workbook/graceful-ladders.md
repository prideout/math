# Three parents split between the two sides

- [The count test](#the-count-test)
- [From translations to ladders](#from-translations-to-ladders)
- [Forced choices and parity](#forced-choices-and-parity)
- [Filling the strips](#filling-the-strips)
- [Extra restrictions and the next gap](#extra-restrictions-and-the-next-gap)
- [Checks](#checks)

## The count test

In [leaf completion][leaves] there are equally many vacant labels and
unused lengths. When all requests have the same direction the
[dimer argument][dimers] rounds fractional choices at three parents.
Here we allow **two parents on the left and one on the right** of
the new leaves. More generally require only that each parent take
its leaves in the indicated direction. We may reflect throughout.

After translating the sets of places $`U`$ and lengths $`D`$ we have
three rules, called $`A,B,C`$, that give the length at place $`i`$.

```math
A(i)=i,\qquad B(i)=i+h,\qquad C(i)=E-i,\qquad h>0.
```

For example, open $`n`$ places in a [gap][gap] with threshold $`k`$.
Number places and lengths from 0. If the two translation offsets are
$`d,d+h`$ and the reflection offset is $`e`$, subtract $`d`$ from
the outputs. Then $`U=[0,n-1]`$, $`D=[-d,n-1-d]`$ and
$`E=n-1+e-d`$. In the theorem the sets can be arbitrary. Use all
choices that give a length in $`D`$.

**Theorem.** For any three nonnegative counts summing to $`|U|`$,
the following test is exact. It takes $`O(n\log n)`$ comparisons and
arithmetic operations for $`n=|U|`$.

1. Organize the allowed choices into [ladders][ladders]. Subtract the
   forced counts and the [single choices required by parity][forced],
   rejecting impossible steps. What remain are strips of consecutive
   columns and quotas $`2x,2y`$ for $`A,B`$.
2. For a strip of length $`l`$ put $`r=\lfloor l/2\rfloor`$.
   Sum these numbers to get $`R`$. For **even** strips record $`r`$
   on the list of the first horizontal color, $`A`$ or $`B`$.
3. Require $`j=R-x-y\ge0`$. On each of the two lists discard up to
   $`j`$ largest entries. The sum remaining on the first must be at
   most $`x`$, and the sum on the second at most $`y`$.

For example on 12 places take $`i-1,i+2,11-i`$ before translation.
We get strips of lengths 4 and 8 starting with $`B,A`$, respectively,
and one option for a single $`A`$ on the last column of the short
strip. With one $`C`$ and an odd number of $`A`$ we must take this
option. The lengths are now 3 and 8, $`R=5`$ and $`j=0`$. We must
use at least four pairs of $`A`$. Thus $`(7,4,1)`$ fails, but
$`(9,2,1)`$ works. In order of the places use `BAACAAAAABAA`.

This completes the [three-parent test][dimers] for any prescribed
direction at each parent. There is no bound on the offsets or
requirement of many leaves at a particular parent.

## From translations to ladders

Draw a black vertex $`X_i`$ for each input and a white vertex $`Y_i`$
for each output. To see the graph, first use all integer inputs and
outputs. With just the two translations, there is a doubly infinite
path for each residue $`r\bmod h`$. Number its vertices by columns

```math
Y_{r+th}\text{ in column }2t,\qquad
X_{r+th}\text{ in column }2t+1.
```

The edge to the next column is $`A`$ from even columns and $`B`$
from odd columns. On all vertices, taking the neighbor by $`C`$ is
an involution sending the path of $`r`$ to the path of
$`s=E-r\bmod h`$. Choose representatives in $`[0,h-1]`$. For
$`E=r+s+kh`$ the column map is $`u\mapsto2k+1-u`$.

If the paths are distinct, reverse the second path and align it
using this rule. We get a ladder with $`C`$ rungs. Along both rows
the horizontal edges alternate between $`A`$ and $`B`$, with equal
colors above one another.

```text
    A   B   A   B   A
  o---o---o---o---o---o
  |   |   |   |   |   |
  o---o---o---o---o---o
    A   B   A   B   A
```

If $`r=s`$, fold the path between columns $`k`$ and $`k+1`$, keeping
the indices through $`k`$ for the top row. This gives a half ladder.
The central horizontal edge of the old path is now an **alternative
rung** at the last column. There is at most one such alternative of
each color in the entire problem. An $`A`$ alternative needs $`2i=E`$
and a $`B`$ alternative needs $`2i+h=E`$.

Restrict now to the vertices from $`U,D`$. We need only sort these
$`2n`$ vertices by ladder, column and row. Missing columns break a
ladder, so the running time is independent of the sizes of the gaps
between successive indices.

## Forced choices and parity

For each cut between successive columns of a ladder compute the
number of black vertices minus white vertices to its left. Use the
original vertices, before making choices. This imbalance equals
the number of selected horizontal edges going from black on the
left to white on the right, minus those going the other way. The
two rows give opposite directions.

If the absolute imbalance exceeds one, fail. At $`1`$ or $`-1`$
there is a unique required edge. Fail if it is missing or if two
required edges share a vertex. Check also that the imbalance vanishes
after the final column. Record the counts of the required edges and
remove all their ends.

At every cut the imbalance of the remaining vertices is zero, by
subtracting the contribution of the required edges. So each remaining
column is full or empty. Any horizontal choices now use a **pair**
of edges across a cut. This uses two whole columns, a domino, and
both edges have the same color. Split at the empty columns.

Subtract the required counts, failing at a negative count. For each
of $`A,B`$ with odd remaining count we must use its alternative rung.
Fail if it is unavailable. Subtract one and remove its column. For
even counts ignore that alternative. This leaves the strips and pair
quotas of the test. Every column not used by a domino can take $`C`$.

## Filling the strips

In a strip of length $`l`$ use at most $`r=\lfloor l/2\rfloor`$
dominoes. In even length, using all $`r`$ forces the first horizontal
color throughout. **Every other case permits any split**. To see
this, for $`s`$ dominoes with $`2s<l`$ put some starting at columns
$`1,3,\ldots,2a-1`$ in local numbering. Start the others at
$`2a+2,2a+4,\ldots,2s`$. We used $`a`$ of the first color and
$`s-a`$ of the second.

If we fall short of capacity by $`j`$, at most $`j`$ even strips
fail to be full. This proves the two separate sum bounds. To prove
sufficiency let $`E_A,E_B`$ count the even strips of each color.
On each list take the longest prefix of its increasing order that
the quota can afford. Say their sizes are $`u,v`$. We claim

```math
(E_A-u)+(E_B-v)\le j.
```

If one list is exhausted, this is the bound for the other list.
Otherwise $`x`$ is at most the sum of the first $`u+1`$ entries
on its list minus one, and likewise for $`y`$. All uncounted
entries are at least one. Summing gives

```math
x+y\le R-(E_A-u-1)-(E_B-v-1)-2,
```

which proves the claim. Fill the affordable prefixes completely.
Allow each remaining even strip one fewer domino than capacity.
The claim leaves enough room and the remaining splits are free.
This proves sufficiency. $`\square`$

There is also a convexity consequence. After fixing the single choices,
the polynomial in the two **pair** counts has no missing integral
points in its Newton polygon. For each list the sum after discarding
$`j`$ largest entries is convex in $`j`$ by linear interpolation.
Thus every lattice point in that polygon satisfies the test.

## Extra restrictions and the next gap

If some individual choices are forbidden, the same cuts still force
all single horizontal crossings. Split also at a missing horizontal
pair. A missing rung can invalidate the free split argument. Instead
compute the polynomial of a strip of length $`l`$ by its last column.
With variables $`a,b`$ for $`A,B`$ and weight 1 for $`C`$, let
$`R_i`$ sum the allowed rung weights at column $`i`$ and $`q_i`$
be the horizontal color variable between columns $`i-1`$ and $`i`$.

```math
P_0=1,\qquad P_1=R_1,\qquad
P_i=R_iP_{i-1}+q_i^2P_{i-2}\quad(2\le i\le l).
```

The terms are the two ways to use the last column. Start with the
monomial for the forced choices and carry the resulting polynomial
into the next strip as its initial value. This computes the exact
numbers for all counts in $`O(n^3)`$ integer arithmetic operations.

In particular we can keep a gap for insertion at a specified vertex.
For a proposed cut after $`u`$ of the new places, compute the distance
$`k+v`$ from that vertex to a single place inserted there. Require
$`0\le v\le n`$ by the [gap lemma][gap]. For an old parent on the
left keep only edges such that place $`i`$ and its original normalized
length $`j`$ satisfy $`i<u`$ if and only if $`j<v`$. For the parent on
the right require the opposite equivalence. This is exactly the
[crossing test][second]. Use the recurrence with those edges.
It decides the question for each cut without any large-count assumption.

## Checks

[The script][check] compares both tests with direct assignments on
small sets, including missing vertices and forbidden choices.

```sh
uv run scripts/labeling-conjectures/check_ladders.py
```

[leaves]: graceful-leaf-extensions.md#the-problem
[dimers]: graceful-dimers.md#three-or-four-translations
[gap]: graceful-gaps.md#which-gaps-work
[ladders]: #from-translations-to-ladders
[forced]: #forced-choices-and-parity
[second]: graceful-mixed-gaps.md#using-some-of-the-terminal-leaves-early
[check]: ../scripts/labeling-conjectures/check_ladders.py
