# Alternating lists for replacing an edge

- [The list to insert](#the-list-to-insert)
- [The three largest sums](#the-three-largest-sums)
- [Three more sums](#three-more-sums)
- [One endpoint at zero](#one-endpoint-at-zero)
- [Both endpoints positive](#both-endpoints-positive)
- [The short prefixes](#the-short-prefixes)
- [Checks](#checks)

## The list to insert

Here are the lists needed to [replace an edge][replace] when putting
an extreme label at the parent of a group of leaves. They involve
only small prescribed ranks at the two ends. A rank on one side is
distinct from the same rank on the other. Use every rank and sum
in each specified set exactly once.

For $`s,a,b\ge0`$ put $`n=2s+a+b`$. We want an alternating list
$`R(s,a,b)`$ with the following data.

```math
\begin{array}{ll}
\text{ends} & Y_b,\ X_a, \\[2pt]
Y\text{ ranks} & [0,n]\setminus\{s\}, \\[2pt]
X\text{ ranks} & [0,n-1], \\[2pt]
\text{sums} & [1,2n-1].
\end{array}
```

Given $`i+j=c`$ we may use **either** $`(a,b)=(i,j+1)`$ or
$`(a,b)=(i+1,j)`$. Here are all the choices used, followed by
their constructions.

## The three largest sums

For $`0\le c\le2`$, $`s\ge3-c`$ we can handle every $`i+j=c`$.

- If $`j=0`$ and $`i>0`$, use $`(i+1,0)`$.
- If $`i=0`$, use $`(0,j+1)`$ unless $`s=j+1`$. In that event
  use $`(1,j)`$. The only possibilities then are
  $`(s,a,b)=(2,1,1),(3,1,2)`$.
- The remaining case is $`i=j=1`$. Use $`(1,2)`$, switching to
  $`(2,1)`$ if $`s=2`$.

## Three more sums

For the [exceptional smaller path][exception], $`s=2D-1-c`$ and
$`D\ge3`$. For $`c=3,4,5`$ respectively the choices are as follows.

| $`D`$ | $`c=3`$ | $`c=4`$ | $`c=5`$ |
| --- | --- | --- | --- |
| 3 | $`(1,3)`$ | $`(5,0)`$ | $`(2,4)`$ |
| 4 | $`(2,2)`$ | $`(3,2)`$ | $`(6,0)`$ |
| at least 5 | $`(2,2)`$ | $`(3,2)`$ | $`(3,3)`$ |

For $`s=0`$ we have $`b\ge1`$. Use an [ordinary list][alt] of
length $`2n`$ starting at $`Y_{b-1}`$, then increase all $`Y`$
ranks by one. Its other end is $`X_{n-b}=X_a`$.

## One endpoint at zero

Suppose $`s\ge1`$.

**When $`a=0`$.** We have chosen $`b\ne s`$. Take the [two-hole
list][B] $`B(s,b)`$ from $`X_0`$ to $`X_{s+b-1}`$. Its sums are
$`[1,2(s+b)-2]`$ and it omits $`Y_s,Y_b`$ through rank $`s+b`$.
Append $`Y_j,X_{j-1}`$ for $`j=s+b+1,\ldots,n`$, then $`Y_b`$.
These supply sums $`[2(s+b),2n-1]`$ and finally $`2(s+b)-1`$.
Reverse the result.

**When $`b=0`$.** Here $`a\ge2`$. Take the [two prescribed ranks
list][two] with parameters $`q=3s-1+a`$, $`d=2s-1`$, calling its
high side $`Y`$. The inequality $`3d<2q`$ holds and the exceptional
pair is avoided. Its start is $`Y_d`$ followed by $`2s`$ vertices
$`X_0,Y_0,\ldots,X_{s-1},Y_{s-1}`$, forced by the first sums.

Delete just the first $`2s`$ vertices so the first remaining one
is $`Y_{s-1}`$. The removed sums are $`[0,2s-1]`$. Subtract
$`s-1`$ from the remaining $`Y`$ ranks and $`s`$ from the $`X`$
ranks. The missing $`Y`$ rank becomes $`s`$. The last rank becomes
$`q-d-s=a`$ and the remaining sums become $`[1,2n-1]`$.

## Both endpoints positive

In the following four cases take these lists directly, starting
on side $`Y`$.

```text
s a b   R
2 1 1   1 0 3 3 5 2 0 4 6 5 4 1
1 1 2   2 0 3 2 4 3 5 4 0 1
2 2 1   1 0 3 1 4 3 5 4 6 5 7 6 0 2
2 1 3   3 2 5 3 0 6 8 7 6 4 7 5 4 0 1 1
```

The only cases left have

```math
\begin{array}{cl}
(a,b)&s \\[2pt]
(1,2)&s\ge3, \\[2pt]
(2,2)&s\ge4\text{ even}, \\[2pt]
(3,2)&s\ge3\text{ odd}, \\[2pt]
(3,3)&s\ge4\text{ even}.
\end{array}
```

Put $`h=b\bmod2`$ and $`v=s+a+\lfloor b/2\rfloor`$. First build
$`F(s,a,b)`$ from $`Y_b`$ to $`X_v`$ if $`h=0`$, or to
$`Y_{v+1}`$ if $`h=1`$. Its data are

```math
\begin{array}{ll}
Y\text{ ranks} & [0,v+h]\setminus\{s\}, \\[2pt]
X\text{ ranks} & [0,v]\setminus\{a\}, \\[2pt]
\text{sums} & [1,2v+h-1].
\end{array}
```

From the last vertex of $`F`$ continue in the order
$`X_v,Y_{v+1},X_{v+1},Y_{v+2},\ldots,Y_n`$, picking up at the
vertex already reached. Finally append $`X_a`$. The continuation
gives $`[2v+h+1,2n-1]`$ and the last edge gives
$`n+a=2v+h`$. This supplies exactly the missing ranks and sums.

## The short prefixes

For each $`(a,b)`$ use the prefix of length $`2r+1`$ below.

```text
a b r   prefix
1 2 3   2 4 0 2 1 0 5
2 2 6   2 0 1 8 3 1 5 5 0 3 4 4 8
3 2 4   2 1 3 2 0 7 1 0 6
3 3 6   3 9 0 4 4 1 2 0 1 5 5 2 9
```

Each prefix goes from $`Y_b`$ to $`Y_{r+b}`$ with sums $`[1,2r]`$.
The $`Y`$ ranks are $`[0,r-1]`$ and $`r+b`$. The $`X`$ ranks
are $`[0,r-1]\setminus\{a\}`$ and $`r+a`$.

Join this prefix to $`F(s-r,a,b)`$ with every rank increased by
$`r`$, using their common endpoint once. The new sums follow
those of the prefix, the $`Y`$ hole rises to $`s`$, and the
$`X`$ hole $`r+a`$ in the shifted part is filled by the prefix.
This gives the induction step. Here are the starting lists,
covering all required residue classes modulo $`r`$.

```text
s a b   F
3 1 2   2 0 1 2 4 3 5 4 0 5
4 1 2   2 0 1 2 6 3 3 4 0 5 5 6
5 1 2   2 0 1 2 3 3 6 5 7 6 4 4 0 7
4 2 2   2 0 1 4 5 3 0 6 7 5 6 1 3 7
6 2 2   2 0 1 6 8 7 9 8 5 5 7 4 4 1 3 3 0 9
8 2 2   2 0 1 6 9 8 10 9 11 10 6 7 7 5 5 4 4 1 3 3 0 11
3 3 2   2 1 1 0 4 2 6 4 5 6 7 5 0 7
5 3 2   2 0 1 2 4 1 3 4 6 5 7 6 8 7 9 8 0 9
4 3 3   3 1 2 8 0 2 5 4 1 0 6 5 7 6 8 7 9
6 3 3   3 2 5 1 2 0 1 10 0 4 4 5 7 6 8 7 9 8 10 9 11
8 3 3   3 12 0 4 5 5 6 2 4 1 2 0 1 6 7 7 9 8 10 9 11 10 12 11 13
```

All entries in the three tables can be checked by taking adjacent
sums. This completes the constructions. $`\square`$

## Checks

The [terminal zero script][check] reads all three tables. It checks
rank intervals and sums both before and after the joins, including
the edge being replaced.

[replace]: graceful-terminal-zero.md#replacing-one-edge
[exception]: graceful-terminal-zero.md#the-exceptional-smaller-path
[alt]: graceful-gap-paths.md#alternating-paths
[B]: graceful-even-paths.md#both-ends-low
[two]: graceful-odd-paths.md#a-path-with-two-prescribed-starting-ranks
[check]: ../scripts/labeling-conjectures/check_terminal_zero.py
