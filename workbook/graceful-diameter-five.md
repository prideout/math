# Prescribing zero in trees of diameter five

- [Two kinds of arms on each side](#two-kinds-of-arms-on-each-side)
- [The central edge and the arms](#the-central-edge-and-the-arms)
- [Starting the walk](#starting-the-walk)
- [Choosing the pairs](#choosing-the-pairs)
- [The remaining walks](#the-remaining-walks)
- [Leaf insertion](#leaf-insertion)
- [Checks and sources](#checks-and-sources)

## Two kinds of arms on each side

A tree of diameter five has a central edge $`AB`$. Each neighbor
of either center, apart from the other center, is a leaf or the
parent of a nonempty group of leaves. Call a parent and its group
an *arm*. Call it odd or even according to the number of leaves
in the group. A leaf directly at $`A`$ or $`B`$ is not an arm.

A graceful labeling uses $`[0,m]`$ on vertices and $`[1,m]`$ on
absolute edge differences, each once, where $`m`$ counts the edges.
All trees of diameter five are graceful [1, Theorem 2.58], [2]. Here we
want 0 at a **specified** vertex.

**Theorem.** Suppose there is **at least one odd arm and at least
one even arm at each center**. Either center can receive 0, as can
any leaf directly at a center. The number of such leaves is arbitrary.

If each of the four kinds of arm occurs at least twice, the tree is
*0-rotatable*. Every vertex can receive 0 in some graceful labeling.

A [second proof](graceful-mixed-centers.md) weakens both
hypotheses. For either center it suffices to have both parities
at one center. Both parities at both centers already give
0-rotatability. The [pure cases](graceful-pure-centers.md)
complete the classification through diameter five.

For example the arm sizes at $`A`$ could be $`1,4,5,8`$ and those
at $`B`$ could be $`2,2,3,3`$. The second conclusion applies whether
or not either center also has direct leaves.

We use the idea of [moving two arms together][move] from the
diameter-five proof. We arrange the parents in pairs before assigning
the leaves. Several short walks choose which pair gets which two
parities. The [finishing rules][finish] handle unbounded numbers
of pairs.

## The central edge and the arms

Aim for $`A=0`$. Delete the direct leaves at $`A`$. We may restore
them at successive new maxima without losing 0. From now on $`m`$
refers to the tree after this deletion.

Take $`c=0`$ or 1, put $`B=M=m-c`$ and write

```math
Y_i=i,\qquad H_j=M-j.
```

For $`c=1`$, put one arm at $`A`$ with parent $`H_{-1}=m`$. In
both cases use $`k`$ pairs of parents $`Y_i,H_i`$ for $`1\le i\le k`$.
Give both arms of each pair to the same center, freely chosen.
Their lengths at that center are $`i,M-i`$ in one order or the other.

We allow a few more arms according to the following table. The
column called *end* in subsequent tables specifies this choice.
Here $`k`$ is determined by counting all arms, including any
$`H_{-1}`$ and these additional ones.

| End | Additional parents | Attached to | Start |
|---|---|---|---|
| – | none | | $`(0,0)`$ |
| `b` | $`Y_{k+1}`$ | $`B`$ | $`(1,0)`$ |
| `bb` | $`Y_{k+1},Y_{k+2}`$ | $`B`$ | $`(2,0)`$ |
| `a` | $`Y_{k+1}`$ | $`A`$ | $`(0,-1)`$ |
| `A` | $`H_{k+1}`$ | $`A`$ | $`(0,1)`$ |

The unused labels form an interval, as do the unused lengths.
With no additional arms both are $`[k+1,M-k-1]`$. For `b` or
`bb` remove one or two labels at the low end and the same number
of lengths at the high end. For `a` or `A` remove the same low or
high endpoint of both intervals. This gives the indicated starts
by the [walk lemma][walk].

In a walk from this start, vertical steps in column $`i`$ put leaves
at $`Y_i`$ and horizontal steps in row $`j`$ put leaves at $`H_j`$.
The direct leaves at $`B`$ use row 0. We need to realize their count
and every arm size. Each positive count can be increased by any
even number by inserting two opposite steps at the same line.
Thus we use $`o=1`$ and $`e=2`$ for odd and even arms. For direct
leaves at $`B`$ let $`s=0,1,2`$ according as their count is zero,
odd or positive even.

## Starting the walk

Let $`a,b`$ be the **numbers of arms** at $`A,B`$, respectively.
In the table the two digits under `ab` give their parities, 0 for
even. Write `O` for an odd-odd pair of arms, `E` for an even-even
pair and `M` for a mixed pair. The lower-case initial letter in
the counts column, when present, is the arm at $`H_{-1}`$. The
other letters describe the successive pairs, each assignable to
either center. This column omits the $`s`$ direct leaves at $`B`$.

```text
s ab  c  end  prefix         counts used
0 00  1   a   RUUR           o M
0 01  0   b   -              -
0 10  0   A   -              -
0 11  1   b   DRUULURR       o ME
1 00  0   -   R              -
1 01  0   b   UDRURLUR       EM
1 01  0   b   RULURR         OM
1 10  1   -   RDRUULURR      o ME
1 11  1   b   DRULURUR       o MM
1 11  1   b   DRLURURLUR     e EM
2 00  1   a   RURLUR         o M
2 01  0   b   LR             -
2 10  1   -   RDRULURUR      o MM
2 10  1   -   RDRLURURLUR    e EM
2 11  1   b   DRURLULURR     o ME
```

The walks are short enough to verify by following the coordinates.
Each accounts for exactly the listed arms and uses row 0 exactly
$`s`$ times horizontally. After the first $`r`$ pairs the walk is
at $`(r+1,r)`$, except for end `A` where it is at $`(r,r+1)`$.
Thus the remaining pairs have just the start in the finishing
rules, with the axes interchanged for `A`.

For example take the first row. Here $`M=m-1`$, and `RUUR` starts
at $`(0,-1)`$. Give one leaf to $`m`$, two to 1 and one to $`M-1`$.
The first arm belongs to $`A`$. Give the mixed pair to $`B`$.
The start for the remaining pairs is now $`(2,1)`$, with an extra
slot at the end for $`A`$.

## Choosing the pairs

Here we check that a row works or reduces to one of the explicit
walks below. Denote the numbers of odd and even arms by

```math
(u,v)\text{ at }A,\qquad (x,y)\text{ at }B.
```

All four numbers are positive. In using a row always subtract
the arms in the counts column. On what remains we apply a
[finishing rule][finish]. With no additional slot the only case
to avoid is $`(1,1,1,1)`$. With a final slot for one side it
always suffices to have an even arm left on that side.

### Even number of direct leaves at B

For `00` use the example just given, inserting `RL` at row 0 if
$`s=2`$. An even arm at $`A`$ remains. For `01` an even arm at
$`B`$ remains. For `10` with $`s=0`$ the same applies at $`A`$.

For `10` with $`s=2`$ there is no final slot.

- If $`u\ge2`$, use `o MM` with one mixed pair on each side.
  If this leaves $`(1,1,1,1)`$, the original counts were
  $`(3,2,2,2)`$. Use `e EM` with the mixed pair at $`A`$ and
  the even pair at $`B`$.
- If $`u=1`$, then $`v`$ is even. Use `e EM` with the mixed
  pair at $`A`$. Take the even pair at $`B`$ if $`y\ge2`$, or
  at $`A`$ if $`v\ge4`$. This leaves no odd arm at $`A`$.
  Otherwise $`(u,v,x,y)=(1,2,x,1)`$ with $`x`$ odd.

For `11` use `o ME` with the final slot at $`B`$.

- If $`v,y\ge2`$, take the mixed pair at $`B`$ and the even
  pair at $`A`$. If $`v=1,y\ge2`$, reverse this choice, using
  $`u\ge2`$. Then no even arm at $`A`$ remains, so the second
  finishing rule still works.
- If $`v=y=1`$, set aside the case $`(u,1,x,1)`$ with $`u,x`$
  both even.
- Let $`v\ge2,y=1`$. Take the mixed pair at $`B`$, the even
  pair at $`A`$. The remaining counts are
  $`(u-1,v-2,x-1,0)`$. For the small exception $`(1,1,1,0)`$
  take both pairs at $`A`$ instead. The other exception gives
  $`(1,v,x,1)`$ originally, with $`4\mid v`$ and $`x`$ even.

### Odd number of direct leaves at B

For `00` only $`(1,1,1,1)`$ needs a separate walk.

For `01` take a mixed pair at $`A`$ and an odd pair at $`B`$
if $`x\ge2`$. If $`x=1`$ then $`y\ge2`$. Use a mixed pair at
$`B`$ and an even pair at $`A`$ if $`v\ge2`$. Otherwise use
both a mixed and an odd pair at $`A`$ if $`u\ge3`$. This leaves
an even arm at $`B`$ in all three cases. If none apply then
$`u=v=1`$. Use a mixed pair at $`A`$ and an even pair at $`B`$,
exhausting $`A`$.

For `10` use `o ME`. If $`v\ge2`$, take the mixed pair at $`B`$
and the even pair at $`A`$. If this leaves $`(1,1,1,1)`$, we
started at $`(2,3,2,2)`$ and may take both pairs at $`A`$ instead.
If $`v=1`$, then $`u\ge2`$. Take the mixed pair at $`A`$ and the
even pair at $`B`$ if $`y\ge2`$. This leaves no even arm at $`A`$.
The remaining case is $`(u,1,x,1)`$ with $`u`$ even and $`x`$ odd.

For `11` use `o MM` or `e EM`.

- If $`u,y\ge2`$, use one mixed pair on each side. If $`u=1`$
  and $`y\ge2`$, then $`v\ge2`$. Use `e EM` with both pairs at
  $`A`$ if $`v\ge4`$. For $`v=2`$ take the even pair at $`B`$
  instead, exhausting $`A`$.
- For $`y=1,u\ge2`$ take one mixed pair on each side. We are left
  with $`(u-2,v-1,x-1,0)`$. For the small exception $`(1,1,1,0)`$
  take both mixed pairs at $`A`$. The other exception has
  $`u=2,v\ge3`$. Use `e EM` with the even pair at $`A`$ and the
  mixed one at $`B`$. This leaves two odd arms at $`A`$.
- For $`y=u=1`$ take `e EM` entirely at $`A`$ if $`v\ge4`$.
  This leaves $`(0,v-4,x,1)`$. Otherwise we have $`(1,2,x,1)`$
  with $`x`$ even.

## The remaining walks

Here are **complete** walks for the cases set aside. Four digits give
$`(u,v,x,y)`$. A plus sign permits the changes explained below.
For the last three rows a positive even number of direct leaves at
$`B`$ works as well, by prepending `LR` as often as needed.

```text
s  case    c  end   walk
1  1111    0   bb   UDRULLU
1  2111    0   A    RDRUULUR
1  2131+   1   bb   DL W URURURUU
2  1211+   1   -    RD Z RULURURR
1  1221+   1   b    D Z RURULLURR
0  2121    1   b    DRRUULUR
0  2141+   1   b    DRU W URURURR
0  1421+   1   b    DRUDRUUR F URL W UR
```

Use $`W=(\mathrm{UR})^i`$, $`Z=(\mathrm{RU})^i`$ and
$`F=(\mathrm{UURDRLUR})^j`$, with $`i,j\ge0`$. A power denotes
repetition. Compared with the four digits we add $`2i`$ odd arms,
and in the last row also $`4j`$ even arms at $`A`$.

- At `2131+` and `2141+` the $`2i`$ arms are extra odd pairs
  at either center. The odd pair already included in the digits
  can also be at **either** center. These rows cover respectively
  $`(u,1,x,1)`$ for $`u`$ even, $`x`$ odd, $`u+x\ge5`$ and
  $`u,x`$ even, $`u+x\ge6`$.
- At `1211+`, `1221+` and `1421+` the $`2i`$ extra odd arms
  belong to $`B`$.

For a check, the columns below count visits to the lines used for
the arms, recording the parities as before. The last column lists
the unpaired slots specified by the end column. Pair **order** is
irrelevant in this check. In each power of `UR` or `RU`, both
coordinates increase by one with one visit in each direction.
Each copy in $`F`$ uses two successive lines of each kind twice,
then advances both coordinates by two.

```text
case    H(-1)    pairs           end
1111      -      M               eo
2111      -      MM              o
2131+     o      M O^(i+1)       oe
1211+     o      ME O^i          -
1221+     o      EM O^i          o
2121      e      OO              e
2141+     o      MM O^(i+1)      o
1421+     e      OM E^(2j+1)     e      i=0
1421+     e      MM E^(2j+1) O^i o      i>0
```

At `1421+` put all `E` pairs at $`A`$ with one mixed pair.
The rest are at $`B`$. Thus $`v=4+4j`$ and $`x=2+2i`$.
In all rows the required slots are accounted for. This proves
the assertion at $`A`$, and exchanging the two centers gives it
at $`B`$.

## Leaf insertion

At any vertex labeled 0 we can put back leaves above the old
maximum. Making a specified leaf last and complementing the labels
puts 0 there. This proves the assertion for direct leaves as well.

To put 0 at a parent in an arm or any leaf of that arm, remove
the arm. If the four kinds are still present then its center,
say $`A`$, can receive 0. Restore the parent at a new maximum and
complement to put 0 at the parent. Its leaves can now be restored,
with a last complementation if needed. This proves 0-rotatability
under the stated multiplicity condition. $`\square`$

In the [leaf reduction][red] we can therefore attach a [whole
caterpillar][cat] at either center under the first hypothesis,
and at any vertex under the second. In particular a smallest
nongraceful tree cannot have such a stripped core and attachment
vertex. This argument does not settle the case of arbitrary arm
parities or larger diameters.

## Checks and sources

The [script][script] reads the walk tables, constructs the orders
and checks the labels and differences. It also checks the selection
of the prefixes independently of the sizes of the arms.

```sh
uv run scripts/labeling-conjectures/check_diameter_five.py
```

1. Matthew C. Superdock, [The graceful tree conjecture: a class of
   graceful diameter-6 trees][five], senior thesis, Princeton
   University (2013). See Lemma 2.46 on moving branches and
   Theorem 2.58 on trees of diameter five.
2. Pavel Hrnčiar and Alfonz Haviar, [All trees of diameter five
   are graceful][original], *Discrete Mathematics* **233** (2001),
   133–150.

[original]: https://doi.org/10.1016/S0012-365X(00)00233-8

[move]: https://arxiv.org/pdf/1403.1564#page=24
[five]: https://arxiv.org/pdf/1403.1564#page=29
[finish]: graceful-center-walks.md#a-pair-of-parents-at-each-level
[walk]: graceful-center-walks.md#the-two-coordinates
[red]: graceful-gaps.md#a-reduction-to-leaves
[cat]: graceful-caterpillars.md#stripping-a-caterpillar
