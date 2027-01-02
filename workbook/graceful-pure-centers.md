# The zero label through diameter five

- [Statement](#statement)
- [From the centers to every vertex](#from-the-centers-to-every-vertex)
- [Reduction to a finite set of counts](#reduction-to-a-finite-set-of-counts)
- [The remaining interval](#the-remaining-interval)
- [The first table](#the-first-table)
- [Inserting four arms of size one](#inserting-four-arms-of-size-one)
- [The second table](#the-second-table)
- [Why the identities repeat](#why-the-identities-repeat)
- [Verification and sources](#verification-and-sources)

## Statement

A graceful labeling assigns the labels $`[0,m]`$ to the vertices of
a tree with $`m`$ edges and uses each absolute difference $`[1,m]`$
once. A vertex can **receive 0** if some such labeling puts 0 there.
If this holds for each vertex the tree is *0-rotatable*.

**Theorem.** Every tree of diameter five admits 0 at either center.
The [classification of Van Bussel][vb] extends through diameter five.
More precisely, a specified vertex of a tree of diameter at most five
can receive 0 unless the rooted tree has the following form.

- Join two stars with $`a\ge b\ge1`$ leaves to a common neighbor $`v_0`$
  of their centers. Attach a path $`v_0,\ldots,v_h`$ and prescribe
  0 at $`v_h`$, allowing $`h=0`$.
- For $`m_0=a+b+2`$ there are no integers
  $`2\le r\le m_0/2,\,0\le x\le\min(r-1,b)`$ with $`r,x`$ not
  both odd and $`a=(b+2-x)(r-1)-x`$.

In this exception 0 is impossible. At diameter five we have
$`h=3`$. For instance $`(a,b,h)=(2,1,3)`$ gives such a tree.
The result concerns the choice of vertex. The existence of some
graceful labeling for diameter five is known [1, Theorem 2.58].

**Consequence for the Graceful Tree Conjecture.** Every vertex of
every tree through diameter five admits [leaf insertion][gap].
Outside the exceptions use the exterior gap at 0. At an exception
use the [two-star insertion][insert]. One can even restore a
[caterpillar][cat] at any vertex by an end of its spine. Hence the
core after stripping a caterpillar from a smallest nongraceful tree
must have diameter **at least six**.

## From the centers to every vertex

A tree of diameter five has a central edge $`AB`$. At each center
there are direct leaves and **arms**. An arm is a star joined by
its parent to the center. Its size is its positive number of leaves.
There is at least one arm at each center. A center is *pure* if
all its arms have the same parity of size. The two centers can
have different parities.

Assume for now that 0 is available at either center in every tree
of diameter five. This is proved for a [mixed center][mix]. We
prove the pure case below.

A leaf can have 0 precisely when its neighbor can have 0 after
deleting that leaf. Indeed 0 at a leaf forces the maximum at its
neighbor. Delete and complement the labels. Conversely restore the
leaf at the new maximum and complement. Thus all direct leaves work.

To put 0 at an arm parent $`P`$ at $`A`$, remove its entire arm.
If $`A`$ can receive 0, restore $`P`$ at the new maximum and
complement. Restore its leaves at successive new maxima. The same
argument with one fewer leaf allows 0 at any leaf of the arm.

If arms remain at $`A`$, use the center hypothesis. Otherwise the
smaller tree has diameter at most four. By [1, Theorem 2.57] and
the [exceptional vertices][old] the only possible failure at $`A`$
has the following description. The diameter is four, its center
is $`B`$, and $`A`$ is a direct leaf there. Indeed a nonleaf that
fails would have to be the center. Thus $`B`$ has two arms of sizes
$`a,b`$ failing the displayed arithmetic test, and no other direct
leaves.

Now restore $`P`$ and just one leaf of $`P`$. We have exactly
$`v_0=B,v_1=A,v_2=P,v_3`$ in the exception above. The [penultimate
vertex theorem][pen] puts 0 at $`P`$. Restore all its remaining
leaves at successive maxima. With at least two leaves we can put
0 at any of them by first omitting it. With one leaf its label 0 is
impossible by the deletion equivalence. This proves the claim about
all vertices, subject only to the pure center assertion.

## Reduction to a finite set of counts

Aim for $`A=0`$. Remove the direct leaves at $`A`$, which can be
restored last. Write $`a,b`$ now for the **numbers of arms** at
$`A,B`$ and $`n=a+b`$. When $`n=2`$ the tree is a caterpillar of
diameter five, covered by [2, Theorem 19].

When all arms have size 1 and there are no direct leaves, set
$`B=m=2n+1`$. Number the arms in any order from 1 to $`n`$. Give
parent $`i`$ label $`2i`$ at $`A`$ or $`m-2i`$ at $`B`$, and its
child the complementary label. The lengths are $`2i`$ and
$`|m-4i|`$. The latter are distinct odd numbers less than $`m`$,
since a collision at different indices would force $`m`$ even.

For the remaining cases keep the following seven integers.

- $`s=0,1,2,3`$ for zero, exactly one, positive even, or odd and
  at least three direct leaves at $`B`$, respectively.
- $`a,b`$ and the parities $`i,j`$ of arm sizes on each side.
- $`u,v`$ counting odd arms of size at least 3 on each side.

Use lower bounds $`1,2,3`$ on individual arms. Size 1 is exact,
and all other increases are by pairs. The same convention holds
for $`s`$.

While $`n\ge15`$, remove the four smallest arms on a side with at
least eight arms. The first table permits restoring four arms of
the prescribed parity, of any sizes. The second has a different
extension rule. When a removal has occurred the reduced $`n`$
is at least 11 and every affected side still has at least four
arms. So for $`11\le n\le14`$ we require the second table to allow
growth on **every** side with at least four arms. Each such side
must retain a size-1 arm. Then the removed arms there all have
size 1. The separate case with all sizes 1 and $`s=0`$ cannot
arise by removing the smallest arms from any other case.

## The remaining interval

Use the [slot formulas][slot] with $`M=m-c`$ and $`B=M`$.
Here $`m`$ counts edges after removing the direct leaves at $`A`$.
Take $`Y_i=i,H_i=M-i`$. Give labels $`H_{-c},\ldots,H_{-1}`$
to arm parents at $`A`$. We next specify the edges to the vertices
$`Y_1,\ldots,Y_r,H_1,\ldots,H_f`$. Some may be leaves. Including
$`AB`$, use lengths $`[1,p]`$ and $`[M-r-f+p,m]`$. This leaves
the intervals of labels and lengths

```math
[r+1,M-f-1],\qquad [p+1,M-r-f+p-1].
```

Write $`x=r-p,y=f-p`$. For $`t=0`$ number unused labels alternately
from the bottom and top, starting with the bottom. For $`t=1`$
start with the top. Number the parents by

```math
j(H_i)=2(i-y)-t,\qquad j(Y_i)=2(i-x)+t-1.
```

Include $`H_0=B`$ if $`s>0`$. Subtraction shows that lists $`P,Q`$
of parents using the remaining lengths from the top and bottom,
respectively, give child positions

```math
2i-P_i,\qquad 2i+1+Q_i,\qquad i=0,1,\ldots
```

in their respective lists. It suffices to have the right parent
multiplicities and to get every child position once, starting at 0.

We use the [pair cuts][cuts] in both tables. A cut $`(j,r,f)`$
inserts two more leaves at $`j`$, one after $`r`$ high rows and one
after $`f`$ low rows. Let $`U`$ be the multiset of child positions
for these two prefixes. Check

```math
U+[2r-j]+[2f+1+j]=[0]+[1]+(U+2).
```

Here brackets denote singletons. The remaining child positions
increase by two. Cuts are listed with both coordinates nondecreasing.
Use them backwards so each can be repeated at its original prefixes.

## The first table

A [row][first] gives $`c,x,y,t`$, a possible early leaf, $`d,q`$,
the lists $`P,Q`$ and their cuts. Here $`xy=0`$. To construct
the part before the lists, solve for a nonnegative integer $`k`$ in

```math
n=c+2k+|x|+|y|-e-d
```

where $`e=1`$ if the early leaf is present and 0 otherwise.

1. Place $`H_i,Y_i`$ for $`1\le i\le k`$ as pairs of arms. Choose
   one center for both arms of each pair. Their lengths are
   $`i,M-i`$ in some order.
2. An early leaf marked `Y` or `Y2` uses rank $`i=1`$ or 2.
   Replace this pair by $`H_i`$ at $`A`$ and $`Y_i`$ as a leaf of
   $`Y_{2i}`$. For `H` or `H2` put $`Y_i`$ at $`B`$ and $`H_i`$ as
   a leaf of $`H_{2i}`$. The two lengths stay the same. Require
   $`i\le k`$ and the designated parent to be an arm.
3. If $`x>0`$ add $`x`$ arms at $`B`$ with the next $`Y`$ ranks.
   If $`x<0`$ use $`-x`$ arms at $`B`$ with the next $`H`$ ranks.
   For $`y>0`$ use the next $`y`$ ranks of $`H`$ at $`A`$ and
   for $`y<0`$ the next $`-y`$ ranks of $`Y`$ at $`A`$.
   Thus $`p=k-\min(x,y)`$.
4. If $`d=1`$ require $`s>0`$. Make the arm parent of largest slot
   a direct leaf of $`B`$. It must have been assigned to $`B`$ and
   must have no early child. The edge stays in place.

The lists form a prefix whose children fill an initial interval.
Let $`w=|P|-|Q|`$. Require $`q=w`$ or $`w-1`$. Subtract the prefix
uses and the leaves already placed from each lower bound.

- Below $`q`$ require an even nonnegative remainder and a cut.
  Without a cut require a position of size exactly 1, used up.
- From $`q`$ through the last slot require all positions present
  with positive remainders $`b_j`$. There are no cuts here.
  With $`R=\sum b_j`$ require

```math
\sum_j b_j\left\lfloor\frac{j-w+(R\bmod2)}2\right\rfloor
  \equiv0\pmod2.
```

This suffices by the [last interval theorem][slot]. Adding pairs
does not change the parity test. For the finite check, process
the forced single arms and the free pairs one group at a time.
Fix $`i,j`$ and track $`a,u,v`$ together with the two parities of
the displayed sum for the two possible parities of $`R`$. Each
step tries the permitted centers and lower bounds for its group.
Keep one witness per state. The final parity of $`R`$ is that of
$`ai+bj+s-e-d-|P|-|Q|`$.

For $`n\ge11`$ insert two more pairs before rank $`k+1`$, or before
the pair supplying the direct leaf if that leaf came from a pair.
All subsequent ranks shift by two. The checker requires the early
leaf and its parent to stay fixed and every shifted slot and new
slot to be at or above $`q`$, beyond the prefix uses and cuts.
It checks that this extends the interval by four. Repeating the
same insertion at the same ranks translates the previous four
slots by four and continues both progressions of step two. Each
shifted slot keeps its weight modulo two. Of the four new slots
exactly two have odd weight, one of each kind. Thus four arms of
the same parity preserve the test.

## Inserting four arms of size one

A second insertion works even when the parent slots have gaps.
For example, start with one arm of size 1 on each side and a single
direct leaf at $`B`$. Use $`c=1,p=t=0`$, with the arms at
$`H_{-1},Y_2`$ respectively and the direct leaf at $`Y_1`$.
Then $`P`$ is empty and $`Q=(-1,-2)`$.

To add $`4k`$ arms of size 1, increase both positive $`Y`$ ranks by
$`2k`$. Use $`Y_i,H_i`$ for $`1\le i\le2k`$ as new pairs of arms.
Each pair may be on either side. With $`T=(-3,2,-1,4)`$, use

```math
P=(T,T+4,\ldots,T+4(k-1)),\qquad Q=(4k-1,-2).
```

The high child positions in block $`i`$, starting at 0, are
$`(3,0,5,2)+4i`$. The low positions are $`4k,1`$. Together these
give $`[0,4k+2)`$. This is the row ending in `X 0 0 0 -3 2 -1 4`
in the [second table][second].

## The second table

The first fields of each row give $`s,c,p,t`$, then the parents of
the positive $`Y`$ and $`H`$ ranks in order. Capital `A` and `B` mark
arms. A rank such as `H1` marks a leaf of that arm. Lowercase `b`
marks a direct leaf of $`B`$. Now $`P,Q`$ are **complete** lists.
Count the occurrences at each parent and add the early leaves to
recover the sizes. Require a cut for every size at least two.

An optional final field gives a side, two rank thresholds $`a,b`$,
a row number $`u`$ and four entries $`T`$. For side `A` increase
the $`Y`$ ranks above $`a`$ and the $`H`$ ranks above $`b`$ by two.
Do the same with low length ranks above $`a`$ and high length ranks
above $`b`$, where a high length of rank $`i`$ means $`M-i`$.
For side `B` exchange the **length** thresholds. For `X` require
$`a=b`$ and permit either side.

Check these changes in ranks edge by edge. On opposite ends the
high rank is the sum and on the same end the low rank is the
absolute difference. The shifts preserve rank order. Thus a check
of the coefficients of the shifts proves the rule for any number
of repetitions. The two ranks freed at each end serve four new
arms on the chosen side. These use precisely the four freed length
ranks. Both $`x`$ and $`y`$ stay fixed.

Every moving parent slot increases by four. Require the first
$`u`$ entries of $`P`$ to be fixed and all later entries to move.
Insert $`T`$ after $`u`$ entries. Its multiset must be the four new
parent slots. In $`Q`$ simply shift the moving entries. For each
cut at a moving slot increase its high coordinate by four. The
others stay fixed. A fixed cut must have high coordinate at most
$`u`$ and a moving one at least $`u`$. All fixed cuts come first.
Check the lists and cuts before and after one insertion.

## Why the identities repeat

For $`k`$ insertions use $`T,T+4,\ldots,T+4(k-1)`$ at the same
place. The child positions of a new block increase by four from
one copy to the next. All the original child positions are either
fixed or increased by $`4k`$. This also holds within each cut,
which includes either all or none of the new blocks.

Encode each multiset by the sum of $`z^j`$ over its entries.
The child interval test and the two sides of every cut identity
then have the form

```math
A(z)+z^{4k}B(z)+(1+z^4+\cdots+z^{4(k-1)})C(z).
```

Indeed both singleton entries for a moving cut increase by $`4k`$.
Multiply by $`1-z^4`$. The result is linear in $`z^{4k}`$ over
$`\mathbb Q(z)`$. Agreement at $`k=0,1`$ proves agreement for
all $`k`$. The cut ordering persists because the moving cuts are
last. This proves the extension with all increases in leaf counts
allowed by the row. In case `X` different insertions may choose
different sides since neither the slots nor the sets of lengths
depend on which side is chosen.

## Verification and sources

The [checker][script] verifies the rows and reconstructs the labels
and lengths at the lower bounds and with extra pairs. The ranges
$`3\le n\le14`$, $`1\le a<n`$, $`b=n-a`$, $`0\le u\le ai`$,
$`0\le v\le bj`$ give 15,890 cases after the all-unit case with
$`s=0`$ is removed. The second table covers 205 by 76 rows,
49 of which admit the four-arm insertion. The 117 prefixes in
the first cover the rest. Together with the [mixed case][mix]
this proves the theorem. $`\square`$

```sh
uv run scripts/labeling-conjectures/check_pure_centers.py
uv run scripts/labeling-conjectures/check_mixed_centers.py
```

1. Matthew C. Superdock, “The graceful tree conjecture: a class of
   graceful diameter-6 trees,” senior thesis, Princeton University
   (2013). [Theorems 2.54–2.58][sd]
2. Atílio G. Luiz, C. N. Campos and R. Bruce Richter,
   [Some families of 0-rotatable graceful caterpillars][lcr],
   Technical Report IC-17-12, Universidade Estadual de Campinas, 2017.

[vb]: labeling-conjectures.md#zero-at-a-chosen-vertex
[gap]: graceful-gaps.md#a-reduction-to-leaves
[insert]: graceful-gaps.md#two-stars-and-a-path
[cat]: graceful-caterpillars.md#putting-the-leaves-back
[mix]: graceful-mixed-centers.md
[old]: graceful-gaps.md#the-exceptional-vertices
[pen]: graceful-caterpillars.md#the-vertex-before-the-tip
[slot]: graceful-mixed-centers.md#the-last-interval
[cuts]: graceful-mixed-centers.md#how-to-check-the-cases
[first]: ../scripts/labeling-conjectures/pure_prefixes.txt
[second]: ../scripts/labeling-conjectures/pure_loops.txt
[script]: ../scripts/labeling-conjectures/check_pure_centers.py
[sd]: https://arxiv.org/pdf/1403.1564#page=28
[lcr]: https://ic.unicamp.br/%7Ereltech/2017/17-12.pdf#page=12
