# Filling two intervals by a grid walk

- [The two coordinates](#the-two-coordinates)
- [A pair of parents at each level](#a-pair-of-parents-at-each-level)
- [Short walks](#short-walks)
- [Finishing with pairs](#finishing-with-pairs)
- [Finishing with one more parent](#finishing-with-one-more-parent)
- [Checks and sources](#checks-and-sources)

## The two coordinates

In a partially labeled tree we have a vacant interval of vertex
labels $`[a,b]`$ and an equally long interval $`[l,h]`$ of unused
edge lengths, where $`l>0`$. We need to put in leaves at specified
parents and use both intervals exactly once. Parents can repeat and
lie on either side. This occurs in particular when [opening a gap][gap]
in a graceful labeling. The already labeled vertices need not have
formed a graceful order on their own.

Choose a reference value $`M`$. Call the parent with label $`i`$ on
the left $`Y_i`$, and the one with label $`M-j`$ on the right $`H_j`$.
Consider placements which use one end of **each** interval at a time.

**Walk lemma.** Start at

```math
(x,y)=(a-l,M-a-h)=(b-h,M-b-l).
```

A vertical step in column $`i`$ gives one leaf to $`Y_i`$. A horizontal
step in row $`j`$ gives one to $`H_j`$. We can make the placement
exactly when a walk from this start has the specified numbers of
vertical steps per column and horizontal steps per row. The end is
free. The coordinates can be negative.

| Move | Parent | Label used | Length used |
|---|---|---|---|
| U | $`Y_x`$ | $`b`$ | $`h`$ |
| D | $`Y_x`$ | $`a`$ | $`l`$ |
| R | $`H_y`$ | $`a`$ | $`h`$ |
| L | $`H_y`$ | $`b`$ | $`l`$ |

Indeed these are exactly the four ways to use endpoints. In each
row substituting the two smaller intervals in the formula for
$`(x,y)`$ gives the indicated unit step. Conversely a walk with the
required counts uses actual parents at every step. All the lengths
are positive so the formulas also check the assumed sides. This
proves the lemma.

In particular we can **increase any positive count by any even
number**, with the starting coordinates fixed. Insert a step and its
reverse at a visit to the corresponding line. Even a zero count works
if we visit the line. In applications we make the intervals longer
to accommodate the extra leaves. The walk encodes only the choices
of ends. It does not prescribe the physical labels of the leaves.

For example, start at $`(1,0)`$. The walk `UURDRLUR` uses columns
1 and 2 twice each for vertical moves, and rows 1 and 2 twice each
for horizontal moves. It ends at $`(3,2)`$, ready to repeat the
same construction two units farther along both axes.

## A pair of parents at each level

We give two rules for finishing a walk. They are useful when the
two parents with labels summing to $`M`$ must attach to the **same**
vertex, since they can [move together][transfer] between 0 and
$`M`$. See the construction for [diameter five][five].

Start at $`(1,0)`$ with the following slots for parents, in pairs,

```math
Y_1,H_1,\quad Y_2,H_2,\quad\ldots,\quad Y_k,H_k.
```

The slots can be assigned to two groups. Each pair belongs to one
group, in either order. The groups prescribe a multiset of positive
counts each. We can order the pairs freely. In the second rule
there is one additional slot $`Y_{k+1}`$ for the group of odd size.

Write $`o`$ for an odd count and $`e`$ for an even count. We may use
1 and 2 respectively by the walk lemma. Each group is described by
the numbers of $`o`$ and $`e`$ in it. Empty groups are allowed.

**Finishing rules.**

1. For two groups of even size we can finish unless **both** have
   exactly one $`o`$ and one $`e`$.
2. Suppose one group has even size, the other odd. Write $`(u,v)`$
   for the numbers of $`o,e`$ in the even-sized group and $`(x,y)`$
   in the odd-sized one. With the additional slot we can finish
   unless $`y=0`$ and either $`(u,v,x)=(1,1,1)`$ or
   $`u=0,\ v\equiv2\pmod4`$.

These are sufficient conditions. Failure of one rule need not
preclude a different placement. We can translate the entire problem
by $`(r,r)`$, or exchange the two coordinates and the roles of
high and low.

## Short walks

We use the idea of attainable and nicely attainable sequences in
[1, §3.4]. A word such as `eoooe` gives counts at five consecutive
slots. The following are grid certificates. The first four walks
can be followed by another word on the remaining slots. The last
four are for the end of the construction.

```text
word     walk
o        U
eeee     UURDRLUR
eoooe    UURDRUU
eoeeoe   UURDRULURR
eeeo     UURDRLU
eoooo    UURDRU
eeoeeeo  UURURRDLDRLU
eooeo    UURDRUR
```

Check the steps from $`(1,0)`$ using the two coordinates. After
a repeatable word of length $`2i`$ the position is $`(i+1,i)`$.
After one of length $`2i+1`$ it is $`(i+1,i+1)`$. In the latter
case we start the next word horizontally and interchange directions
by reflecting in the diagonal, swapping U with R and D with L.

Any number of $`o`$ followed by any number of $`e`$ works at the
end. Take one step per slot using U and R alternately, then retrace
just the part for $`e`$. Each retraced step contributes to the
same parent as on the outward walk.

## Finishing with pairs

A group of even size can be paired with no mixed pair if its number
of $`o`$ is even, and just one mixed pair otherwise. If at most one
group needs a mixed pair, put all the $`o`$ first, then all the
$`e`$, using the boundary pair for the group that needs it.

If both groups need mixed pairs, take one pair from each. We need
one more pair, of equal parities, which exists except in the stated
exception. Place this pair between the mixed ones.

- With a middle `oo` pair use `eo oo eo`. This is `eoooe` then `o`.
- With a middle `ee` pair use `eo ee oe`.

Both are repeatable by the table. Finish by putting the remaining
odd counts before the even ones.

## Finishing with one more parent

First suppose $`y>0`$. Reserve an $`e`$ for the final slot. If
$`v`$ is even or $`y`$ odd, at most one mixed pair is needed.
The sorted order works with the final $`e`$.

If $`y=0`$ and $`v`$ is even, reserve an $`o`$ at the end.
For $`4\mid v`$ put all other odd counts first, then groups of
`eeee`, then the last `o`. For $`v\equiv2\pmod4`$ we need $`u>0`$,
so $`u\ge2`$. Reserve two mixed pairs of the even-sized group.
Put the remaining pure pairs first, odd pairs followed by groups
of four even counts. Finish with `eo oe o`.

It remains to handle $`v`$ odd and $`y`$ even. Reserve an $`o`$
at the end, possible since $`x`$ is odd. Only the even-sized group
needs a mixed pair. Let $`E=v+y`$ and $`O=u+x`$. In particular
$`O\ge2`$ is even.

- For $`E\equiv3\pmod4`$ use $`O-1`$ odd counts, then $`E-3`$
  even counts, then `eeeo`. The mixed pair is at the first change.
- For $`E\equiv1\pmod4`$ and $`O\ge4`$ use the remaining pure pairs
  first and finish with `eo oo o`.
- For $`E\equiv1\pmod4`$, $`O=2`$ and $`E\ge5`$ finish with
  `ee oe ee o` after groups of four even counts.

In the second case again put the odd pairs before the groups of four
even counts. All endings are in the table. The remaining possibility
$`E=1,O=2`$ is the small exception. This proves both rules.

## Checks and sources

The [diameter-five script][script] reads the short walks here and
checks the constructions and the actual labels and lengths.

1. Matthew C. Superdock, [The graceful tree conjecture: a class of
   graceful diameter-6 trees][thesis], senior thesis, Princeton
   University (2013), §3.4, especially Lemmas 3.17–3.25.

[gap]: graceful-mixed-gaps.md#two-sides-of-a-cut
[transfer]: graceful-junction.md#short-paths
[five]: graceful-diameter-five.md
[script]: ../scripts/labeling-conjectures/check_diameter_five.py
[thesis]: https://arxiv.org/pdf/1403.1564#page=47
