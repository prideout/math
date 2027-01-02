# Zero at the junction of two stars and a path

- [The junction and its neighbor](#the-junction-and-its-neighbor)
- [Short paths](#short-paths)
- [Long paths](#long-paths)
- [The alternating part](#the-alternating-part)
- [The final interval](#the-final-interval)
- [Three small pairs of stars](#three-small-pairs-of-stars)
- [The junction without a path](#the-junction-without-a-path)
- [Checks and sources](#checks-and-sources)

## The junction and its neighbor

Let $`H(a,b,h)`$ have two stars with centers $`A,B`$ and $`a,b\ge1`$
leaves. Join both centers to a new vertex $`c`$, and attach a path
$`c=v_0,v_1,\ldots,v_h`$ there. A graceful labeling uses the integers
$`[0,m]`$ for vertices and the absolute differences $`[1,m]`$ for
edges, each once, where $`m=a+b+h+2`$.

**Theorem.** For $`h\ge1`$ the junction $`c`$ can receive 0. For
$`h\ge2`$ the first vertex $`v_1`$ can receive 0 as well. Except
possibly at $`h=5`$ we give the two vertices opposite extreme labels
in the same labeling for $`h\ge2`$.

Both lower bounds are necessary. For $`a=2,b=1,h=0`$ the junction
cannot receive 0 [1, Theorem 2.54]. At $`h=1`$ a 0 at the leaf
$`v_1`$ would force the maximum at $`c`$. Deleting that leaf and
complementing would give the impossible labeling.

This strengthens [gap insertion][internal] there. We can attach a
[whole caterpillar][cat] at either of the indicated vertices, with
any prescribed number of leaves along the added path.

## Short paths

Here is how we vary the star sizes. Start with a graceful order with
some leaves already in place, allowing zero leaves. Suppose a gap
before $`g`$ [takes leaves at $`A`$][gap] with threshold $`k`$.
Thus $`k`$ is the distance to a single inserted place and exactly
the lengths from $`k`$ upwards cross the gap. Suppose $`B`$ is on
the other side, with distance $`k-w`$ or $`k+w`$. Then we can add
$`x`$ leaves at $`A`$ and $`y`$ at $`B`$ provided

```math
x\ge w,\qquad y\text{ even or }x+y-w\text{ odd}.
```

Indeed in the $`x+y`$ new places all but $`w`$ form [reflected
pairs][pairs], with one midpoint when their number is odd. Give
$`B`$ a subset of size $`y`$ closed under this reflection. Their
lengths are those at $`A`$ permuted. In particular for $`w=1`$ and
equal initial counts, **all increases** are possible after possibly
interchanging the stars. If both increases are positive and the
total is odd take $`y`$ even. A single positive increase can all go
to $`A`$.

For $`h=1`$ use the [penultimate vertex theorem][pen]. For
$`2\le h\le11`$ use the following table, in which $`w=1`$ throughout.
The path includes $`c`$. The two leaf columns give the initial
labels at $`A,B`$, a dash denoting no leaf.

```text
h   A  B   leaves   g    path
2   1  3    -  -    3    0 4 2
3   2  6    5  1    5    0 7 3 4
4   6  2    3  7    4    0 8 1 5 4
5   9  3    4  5    6    0 8 1 7 6 2
5   1  7    5  2    4    8 0 9 3 6 4
6   9  3    5  4    6    0 10 2 7 1 8 6
7   8  2    4  7    5    0 11 1 10 3 9 6 5
8   3  9    -  -    7    0 10 2 7 1 8 4 6 5
9  10  2    7  8    7    0 13 1 12 3 11 4 9 5 6
10  3  9    8  7    7    0 14 1 13 2 12 4 11 5 6 10
11  9  3    -  -    6    0 13 1 12 2 10 5 11 4 8 6 7
```

These are direct difference and crossing checks. For $`h=5`$ use
the first row for $`c`$ and the second for $`v_1`$. All the other
rows have $`c=0`$ and $`v_1`$ at the maximum. The interior insertions
preserve both extremes.

## Long paths

Take $`h\ge12`$ and write $`h=3u-1-e`$, $`0\le e\le2`$. Then
$`u\ge5`$. We first take just $`e`$ leaves at $`A`$ and none at
$`B`$. For this smaller tree set

```math
M=3u+1,\qquad c=0,\qquad A=u,\qquad B=M-w,
\qquad g=2u+1,\qquad k=u+1,
```

where $`w=1`$ or 2. We build the path in two parts.

1. Go from $`0`$ to $`u+w`$ in $`2u`$ steps, alternating across gap
   $`g`$. Use all labels $`[0,u-1]`$ and
   $`[2u+1,M]\setminus\{B\}`$, then $`u+w`$. Together with $`cB`$
   these edges have lengths $`[u+1,M]`$ and $`v_1=M`$.
2. Use the interval $`[u+1,2u]`$ to finish the path and give $`A`$
   its $`e`$ leaves. These edges have lengths $`[1,u-1]`$ and stay
   below the gap. Edge $`cA`$ supplies $`u`$.

Thus the gap works at $`A`$, and the distance to $`B`$ is $`k-w`$.
The test for the remaining leaves becomes

```math
a\ge e+w,\qquad b\text{ even or }a+b-e-w\text{ odd}.
```

For $`e=0`$ take $`w=1`$ and, if necessary, exchange the stars.
For $`e>0`$ assume $`a\ge b`$. If $`a\ge e+2`$ we can choose the
parity of $`w`$. For $`a=e+1`$ take $`w=1`$, which works regardless
of $`b`$ since $`a+b-e-1=b`$. The remaining cases have $`a\le2`$
and are handled [separately](#three-small-pairs-of-stars).

## The alternating part

Replace every second entry in the following rank lists by $`M`$
minus that entry. We need low ranks $`[0,u-1]`$ followed at the
end by $`u+w`$, high ranks $`[0,u]\setminus\{w\}`$ and consecutive
sums $`[0,2u]\setminus\{w\}`$. Here are the starts.

```text
w  u    ranks
1  1    0 0 2
1  4    0 0 2 2 1 4 3 3 5
2  3    0 0 1 3 2 1 5
2  5    0 0 1 4 2 1 3 5 4 3 7
2  7    0 0 1 3 2 1 5 6 6 7 3 4 4 5 9
```

To increase $`u`$ by $`w+1`$, leave the last rank $`u+w`$ in place
and change the high labels to use the new maximum. From low $`u+w`$
use high $`u+1+i`$, then low
$`u+i-1`$ for $`i=w,w-1,\ldots,1`$. Finish with high $`u+1`$ and
low $`u+2w+1`$. The sums run down from $`2u+2w+1`$ to $`2u+1`$,
then give $`2u+2w+2`$. This fills exactly the new ranks and sums.
The starts cover every required residue. Subtracting sums from $`M`$
and including $`cB`$ now proves the first part.

## The final interval

Subtract $`u`$ from its labels. Now $`A`$ is at 0. Use a path in
$`[1,u]`$ starting at $`w`$, containing $`u`$ and omitting exactly
$`e`$ entries. Its successive differences must be its entries other
than $`u`$, each once. Indeed the omitted labels become leaves at 0
and fill the missing lengths. This uses the same idea as [positive
consistent labelings][positive].

For $`e=0`$ we need only $`w=1`$. Use $`1,u,2,u-1,\ldots`$.
For $`e=1,2`$ we give four rules. Write $`U_j=u-j`$, with a bare
$`U`$ denoting $`u`$. The final entry of each prefix belongs to the
indicated interval. Starting there, use a graceful path through the
interval, possible by [2, Theorem 1].

```text
w e  minimum u    prefix                     interval
1 1      8        1 U2 2 U 5                 [3,U3]
1 2     13        1 U3 2 U4 3 U 8            [4,U5]
2 1     12        2 U 3 U2 4 U3 1 U7         [5,U4]
2 2     16        2 U3 1 U5 4 U4 3 U 10      [5,U6]
```

The omitted labels are $`U_1,\ldots,U_e`$. For an interval of size
$`s`$ the differences of the prefix are exactly $`[s,u-1-e]`$ by
subtraction. The final interval gives $`[1,s-1]`$.

Below these bounds the following are complete lists, again before
adding $`u`$. Each row is checked by taking its differences.

```text
w e  u   list
1 1  5   1 3 2 5
1 1  6   1 4 6 2 3
1 1  7   1 5 3 2 7 4
1 2  5   1 5 4
1 2  6   1 2 6 4
1 2  7   1 4 2 3 7
1 2  8   1 5 8 3 2 4
1 2  9   1 6 3 9 5 4 2
1 2 10   1 7 2 5 4 6 10 3
1 2 11   1 8 2 7 11 3 6 4 5
1 2 12   1 9 2 8 4 7 12 3 5 6
2 1  5   2 4 5 1
2 1  6   2 5 6 1 3
2 1  7   2 7 3 1 4 5
2 1  8   2 8 3 6 4 5 1
2 1  9   2 9 3 7 5 4 1 6
2 1 10   2 10 3 8 4 1 7 5 6
2 1 11   2 11 3 9 4 7 6 8 1 5
2 2  5   2 5 3
2 2  6   2 1 3 6
2 2  7   2 1 3 7 4
2 2  8   2 5 4 8 3 1
2 2  9   2 6 1 4 5 3 9
2 2 10   2 7 1 5 4 6 3 10
2 2 11   2 8 1 6 3 11 7 5 4
2 2 12   2 9 1 7 12 3 6 8 4 5
2 2 13   2 10 1 8 3 13 7 4 6 5 9
2 2 14   2 11 1 9 3 14 7 4 8 10 5 6
2 2 15   2 12 1 10 3 15 7 11 5 8 9 4 6
```

## Three small pairs of stars

It remains to treat $`(1,1),(2,1),(2,2)`$ for $`h\ge12`$. Use these
shorter starting trees. The path includes $`c`$, and $`g`$ gives a
gap crossed by **every** edge.

```text
a b   A  B   at A   at B   g    path
1 1  11  9    1      2     7    0 12 4 10 5 8 6 7 3
2 1   7  9    2 3    1     6    0 10 4 6 5 8
2 2  12 11    2 3    4 5   9    0 15 1 14 6 10 7 9 8 13
```

**Extending at a cut.** Open $`t`$ places at such a gap. The missing
lengths are $`[1,t]`$. To extend the path by $`t`$ edges, it suffices
that $`t`$ be at least the distance from its old tip to a single
inserted label. Indeed one place is then distance $`t`$ from the tip
after the shift. Start there and follow a graceful path on the new
interval [2], using all the other lengths.

The distances are 4, 3 and 5 in order. Thus we have covered all
these cases except possibly $`(2,2)`$ at $`h=12,13`$. At 13 the
[long path argument](#long-paths) works with $`e=1`$. At 12 take
$`A=2,B=15`$, leaves $`9,13`$ at $`A`$ and $`7,10`$ at $`B`$ and
use the path

```math
0,18,1,17,3,16,4,14,5,6,12,8,11.
```

This finishes the proof of the theorem. $`\square`$

## The junction without a path

There is also a uniform bound for the exceptional attachment
vertex itself. For $`a\ge b\ge1`$, in $`H(a,b,0)`$ we can put $`c`$
within **three** labels of an end. In fact choose

```math
d=\begin{cases}
(a-b)\bmod 2 & b\text{ even},\\[2pt]
(a-b)\bmod 4 & b\text{ odd}.
\end{cases}
```

Put $`r=(m-d)/2`$, $`A=0`$, $`B=r`$ and $`c=2r`$. Then $`r-1\ge b`$.
Give all leaves to $`A`$ initially. Their labels are
$`[1,m]\setminus\{r,2r\}`$, exactly the lengths left after labeling
$`Ac,Bc`$. Transfer $`b`$ leaves from $`[1,r-1]`$ to $`B`$ in a set
closed under $`x\mapsto r-x`$. When $`b`$ is odd, $`r`$ is even
and the midpoint is available. This proves the bound.

This order works in the [pendant path construction][bound] even if
$`c`$ cannot receive 0. Here $`d`$ is a sufficient distance, with
no claim that it is the least possible.

## Checks and sources

[The script][check] reads the lists, checks the prefix extensions,
the transfers and the full labelings.

```sh
uv run scripts/labeling-conjectures/check_junction.py
```

1. Matthew C. Superdock, “The graceful tree conjecture: a class of
   graceful diameter-6 trees,” senior thesis, Princeton University
   (2013). [The center obstruction][vb]
2. Francesco Monopoli, “Absolute differences along Hamiltonian paths,”
   *Electronic Journal of Combinatorics* **22** (2015), P3.20.
   [Paper][mono]

[internal]: graceful-gaps.md#internal-vertices
[cat]: graceful-caterpillars.md#stripping-a-caterpillar
[gap]: graceful-gaps.md#which-gaps-work
[pairs]: graceful-leaf-extensions.md#two-parents-in-one-gap
[pen]: graceful-caterpillars.md#the-vertex-before-the-tip
[positive]: graceful-gaps.md#how-many-extra-leaves-suffice
[bound]: graceful-gap-paths.md#the-question-at-a-leaf
[check]: ../scripts/labeling-conjectures/check_junction.py
[vb]: https://arxiv.org/pdf/1403.1564#page=28
[mono]: https://doi.org/10.37236/5159
