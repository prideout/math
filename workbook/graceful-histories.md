# Growing a caterpillar one leaf at a time

- [Which histories are possible](#which-histories-are-possible)
- [Moving siblings](#moving-siblings)
- [The next parent](#the-next-parent)
- [The first family](#the-first-family)
- [When a single child is forced](#when-a-single-child-is-forced)
- [Checks and sources](#checks-and-sources)

## Which histories are possible

Fix a graceful order of a tree $`K`$ with $`m`$ edges. The vertex ranks
$`[0,m]`$ give the absolute differences $`[1,m]`$ on its edges once
each. Start at rank $`p`$ and fix positive integers $`t_1,\ldots,t_r`$.

In round $`i`$ add $`t_i`$ leaves to the current vertex. If there is
another round, choose one of these children as the next parent.
At **every single insertion** the ranks must again be graceful and
all vertices already present must keep their relative order.
Siblings can go anywhere. The shape added is a caterpillar with
one specified end of its spine at the original parent.

**Theorem.** At either extreme every sequence works. Otherwise
one round requires just a [working gap][gap] for $`p`$. For
$`r\ge2`$ compute $`L`$ from the initial order, $`p`$ and $`t_1`$ by
the [formula below](#the-first-family). A history exists exactly if

```math
L<\infty,\qquad t_i\ge L\quad (2\le i<r).
```

There is no lower bound beyond 1 on $`t_r`$. At most two gaps of
the original order are needed in round one. Each later family can
use just one gap. The decision takes $`O(m+r)`$ arithmetic operations.

In particular, if **any** middle family has size 1, allowing the
initial order to vary gives exactly the condition that $`p`$'s
vertex can receive 0 in $`K`$. Thus for some trees with the
[leaf insertion property][arms] a change of order is essential
during growth. The [unrestricted caterpillar construction][cat]
on those trees allows such changes.

The starting point is the obstruction to growing a path in [1,
§§2–3]. That paper also allows interleaved steps on a second path.
Here we allow any number of siblings at each stage of a single
growing path and determine both necessity and sufficiency.

## Moving siblings

A gap $`g`$ has $`g`$ vertices on its left. Let $`D_g`$ count the
edges missing the gap. Call the gap *usable* when the edges that
cross it have lengths $`D_g+1,\ldots,m`$. By the [gap lemma][gap],
it works for a parent just when it is usable and the distance
from that parent to a single insertion there is $`D_g+1`$.
Call this distance the threshold.

Here are three facts from [1, §2].

- Each insertion preserves the strict length order of old edges.
  A usable gap projects to a usable gap in every previous order
  by ignoring the newer vertices. The edges of the earlier tree
  that miss it still form an initial segment in length order.
- Distinct interior usable gaps have distinct counts. Equal counts
  give the same crossing edges and hence the same two sides, by
  connectedness and the position of the leftmost vertex.
- For interior usable gaps $`g,h`$,

```math
|g-h|\le\max(D_g,D_h).
```

Indeed the edge one longer than this maximum crosses both.

An extreme parent can use the opposite exterior gap, taking the
new extreme as the next parent. So take $`0<p<m`$. Only interior
gaps can work, and all working gaps are on the **same side** of
$`p`$. Otherwise their distance would be $`D_g+D_h+1`$. Reflect so
they are on the right. They satisfy $`D_g=g-p-1`$.

**Siblings can be inserted in any order at any of these gaps.**
Moreover no new choices arise except for the order within a gap.
To see this insert one child at $`g`$. A later usable gap projecting
to $`h`$ has count $`D_h`$ if the new edge crosses it and $`D_h+1`$
otherwise. In the first case $`D_h\le D_g`$, in the second
$`D_h\ge D_g`$, by comparison with the new length $`D_g+1`$.
Conversely these inequalities suffice for the projected usable
gap to remain usable, since they put the new length on the right
side of the division into missing and crossing edges.

On the right of $`p`$ the distance from $`p`$ changes by the same
amount as the count. All original choices there survive, including
both sides of the child in its own gap, since working counts
increase with position. For $`h\le p`$ the new edge misses the gap
and $`p-h+1\le g-h\le D_h`$ is too short. Iterate. In particular
the child to continue from can always be taken **last**.

## The next parent

Insert just one child $`u`$ at $`g`$ to the right of a nonextreme
parent $`p`$. For a working gap of $`u`$ the new edge must cross
the gap. Indeed if it misses, the projection $`h`$ has
$`D_h\ge D_g`$ and the required distance is $`D_h+2`$. The actual
distance is at most $`|g-h|+1\le D_h+1`$. This includes a gap
immediately after $`u`$. The exterior gaps cannot work for $`u`$.

Thus the working gap is between $`p`$ and $`u`$, and its projection
satisfies

```math
p<h\le g,\qquad D_h=g-h,\qquad D_h\le D_g.
```

**No usable gap of smaller count lies between this gap and the
child.** If $`h<j<g`$ and $`D_j<D_h`$, the old edge of length
$`D_h`$ crosses $`j`$ and misses both $`h,g`$. Its ends would both
lie in the $`D_h`$ ranks $`[h,g-1]`$. At $`g`$ itself the count just
before $`u`$ is $`D_g`$. This proves the assertion and also
**uniqueness**, since a closer working gap would have smaller
count. Both conclusions hold for the chosen child of a whole
family, by inserting it last.

Now consider a round starting at such a child. Reflect so its
unique working gap $`g`$ is on its right, with threshold
$`k=D_g+1`$. Put $`t`$ children there. For a child in position
$`i`$ numbered from 0, a working gap must project back to $`g`$.
Indeed any other possibility would lie strictly between the
parent and $`g`$, with smaller count, since the new edge crosses
it. If the gap follows $`l`$ siblings, its count is $`k-1+l`$
and the distance to this child is $`i-l+1`$. Thus

```math
i=k-1+2l,\qquad 0\le i<t.
```

Every such choice works with next threshold $`k+l`$. Continuation
therefore requires $`t\ge k`$ and can always keep $`k`$ unchanged
by taking $`l=0`$. This proves the theorem once we know the least
possible threshold after the first family.

## The first family

Still orient the working gaps to the right of $`p`$. Let $`W`$ be
their set, $`t=t_1`$, and let $`f=\min W`$ when nonempty. Consider
all $`g\in W`$ and usable gaps $`h`$ satisfying

```math
p<h\le g,\qquad d=D_h\le D_g,\qquad |g-h-d|<t.
```

If $`g>h+d`$, require also $`f\le h`$ and $`D_f\le d`$. Then

```math
L=\min_{g,h}\bigl(1+\max(d,g-h)\bigr),
```

with the minimum of the empty set taken as infinity.

**Necessity.** Let $`g`$ be the gap of the chosen child $`u`$ and
$`h`$ the projection of its working gap. We know the edge at $`u`$
crosses this cut, so $`p<h\le g`$ and $`d\le D_g`$ by comparison
with original lengths. Of the other siblings, let $`B`$ precede
the cut and $`C`$ lie between it and $`u`$. The threshold equals

```math
1+d+B=1+g-h+C.
```

The left side counts missed edges plus one, the right side gives
the distance. Since $`B+C<t`$, the displayed conditions follow,
including the lower bound on the threshold. If $`B>C`$, a sibling
preceding the cut has gap at most $`h`$ and original count at most
$`d`$, since its edge misses the cut. The earliest working gap
$`f`$ satisfies these same bounds.

**Sufficiency.** For $`g\le h+d`$ put all siblings at $`g`$, keep
the cut at $`h`$ before all of them, and choose $`u`$ with exactly
$`d+h-g`$ siblings before it. For $`g>h+d`$ put $`g-h-d`$ siblings
at $`f`$ before the cut, the rest at $`g`$, and take $`u`$ first
at $`g`$. In either case crossing sibling edges have original
counts at least $`d`$, missed ones at most $`d`$. If both types
occur, the missed ones are shorter because they end earlier.
Thus the cut is usable. The two expressions above agree and attain
the claimed minimum for this pair.

**Linear time.** Compute the usable gaps and counts by the
[interval scan][gap]. Scan backwards to tabulate the first working
gap at or after each position. For each usable $`h>p`$ it suffices
to test the first such $`g`$ at or after

```math
\max(h,p+d+1,h+d-t+1).
```

The cost is nondecreasing in $`g`$ and advancing it can only
tighten the remaining requirements.

**Example.** In order of increasing length take the edges

```math
(1,2),(1,3),(3,6),(0,4),(0,5),(1,7),(0,7).
```

At $`p=1`$ the only usable interior gaps are 4 and 7, both working,
with counts 2 and 5. For $`t=2`$ only $`(g,h)=(7,4)`$ qualifies.
Put the first child at 4, then the next at 8. The latter can grow
at gap 5 with threshold 4. Keeping these two siblings together
would stop the history after just one round.

## When a single child is forced

In the formula $`L=1`$ forces $`g=h`$ and $`D_g=0`$. Equivalently
the original parent is next to a cut crossed by every edge. If a
middle family has size 1, the theorem forces this or an extreme.
Reverse the order on each side of an all-crossing cut separately.
An edge of length $`a`$ now has length $`m+1-a`$, and either vertex
beside the cut moves to an extreme. Complement if necessary.
Conversely 0 permits every sequence, as already seen.

For example take [the two-star tree][exception] $`H(2,1,h)`$ with
$`h\ge2`$. Its tip is a diameter end and can receive one family
of any size. It cannot receive 0. Thus no choice of initial order
permits even the sequence $`(t,1,1)`$ at this tip, for any positive
$`t`$. Yet the [construction allowing reordering][cat] gives a
graceful final tree for every sequence. This is a restriction on
how we can iterate the [leaf reduction][reduction].

## Checks and sources

[The script][script] tries individual insertions by recomputing
the full length set. It compares the least threshold for families
of sizes one to three at every nonextreme rank through six
vertices, includes the split example above, and checks the
possible thresholds in the following round.

```sh
uv run scripts/labeling-conjectures/check_histories.py
```

1. Xuchen Zhang, “Two necessary reorderings in graceful leaf
   deletion,” Hexagon 2612.06295 (2026). [Preprint][zhang]

[gap]: graceful-gaps.md#which-gaps-work
[arms]: graceful-gaps.md#two-stars-and-a-path
[cat]: graceful-caterpillars.md#stripping-a-caterpillar
[exception]: graceful-rotations.md#which-vertices-can-receive-zero
[reduction]: graceful-gaps.md#a-reduction-to-leaves
[script]: ../scripts/labeling-conjectures/check_histories.py
[zhang]: https://hexagonmath.org/pdf/2612.06295#page=2
