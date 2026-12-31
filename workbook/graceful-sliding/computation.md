# Exhaustive verification

- [Overview](#overview)
- [Computational evidence](#computational-evidence)
  - [Checking reflections and spokes](#checking-reflections-and-spokes)
  - [Pruning with the earlier cuts](#pruning-with-the-earlier-cuts)
  - [Stopping at an extreme leaf](#stopping-at-an-extreme-leaf)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

The [spoke search](#checking-reflections-and-spokes) verifies connectivity
through **25 vertices**. At **26 vertices** the
[extreme leaf test](#stopping-at-an-extreme-leaf) finds a class where the
spoke count must increase. All 32 trees in that class reach a star.

**Builds on** the [recursion for a
prefix](staircases.md#computing-exact-fibre-components), [individual
reflections](reflections.md#reflecting-individual-edges) and the [reduction of
the edges at both
ends](extreme-spokes.md#reducing-the-number-of-edges-at-both-ends).

## Computational evidence

The source directly enumerated the slide graph through 15 vertices and
verified larger cases through 20 vertices using token classes. The table
records the quotient sizes in the largest cases. At 20 vertices, each
class or its reflection reaches a star by increasing the lexicographic
word. This computation is compatible with the eventual failure of that
rule at 23 vertices. [[5, E71, E73, E77 and E105]][ref]

| Vertices | Token classes |
| ---: | ---: |
| 16 | 196,299,724 |
| 17 | 1,563,659,406 |
| 18 | 14,028,102,288 |
| 19 | 125,846,601,198 |
| 20 | 1,254,692,770,682 |

The [spoke search](#checking-reflections-and-spokes) extends this
verification through **25 vertices** by reducing the number of
edges at the ends. The [prefix recursion][prefix] verifies
connectivity through **22 vertices** with the second-longest edge
held fixed. The last
column gives the largest number of components seen in a subproblem.
This is a lower bound on the maximum over all prefixes, since the
[recursion](staircases.md#computing-exact-fibre-components) can skip branches.

| Vertices | Largest count seen |
| ---: | ---: |
| 14 | 36 |
| 15 | 49 |
| 16 | 99 |
| 17 | 173 |
| 18 | 381 |
| 19 | 760 |
| 20 | 1,421 |
| 21 | 3,185 |
| 22 | 8,576 |

The optional cache size is the base-two logarithm of the number of
entries for the word cache. The checker compares full keys on hits,
including in the separate caches for small graphs. The `--parallel`
version uses one cache for each of the three positions of length
$`N-2`$. The `--jobs` option instead distributes the distinct words
after lengths $`N-2,N-3`$ among the indicated number of workers.

At 21 vertices the run below recorded 2,547,084,900 misses,
490,796,112 of them with a disconnected fibre. At 22 vertices the
counts were 21,240,259,868 and 4,270,287,449 respectively. These
include repeats after eviction.

The audit compares the partition with direct slide
enumeration at **every** prefix word. At 12 vertices the audit sees
5,432 distinct words, 936 with a disconnected fibre, and checks
5,715,974 completion vectors across them.

```sh
cd scripts/graceful-sliding
clang++ -std=c++20 -O3 -pthread check_prefixes.cpp -o /tmp/prefixes
/tmp/prefixes 12 --audit
/tmp/prefixes 12 --audit --compact
/tmp/prefixes 20 23
/tmp/prefixes 21 23 --parallel
/tmp/prefixes 22 23 --parallel
```

### Checking reflections and spokes

The [reflection checker](../../scripts/graceful-sliding/check_reflections.cpp)
generates trees admitting no slide that increases depth and no
reflection from right to left. Every terminal class contains one,
by minimizing the mask of right edges. We choose positions in order
of decreasing length. For each selected edge of length $`d`$ every
position preferred to it must have a path avoiding $`d`$ in the
final tree.

For pruning, represent each vertex by the bit mask of lengths on
its path to a chosen vertex of the current tree. A final labeling
by paths from 0 must differ by a constant mask on each current
tree. For each preferred pair we equate bit $`d`$ of the two final
labels. We store the resulting constraints on the bitwise exclusive
or of the unknown masks for each pair of trees. Joining two trees
specifies their relative mask completely. Reject an inconsistency
and otherwise close the equations under transitivity in each bit.
At the last join these tests are exact.

For each candidate explore its class under individual reflections.
Discard it if another member has a smaller right mask or if the
class admits a deeper slide. Check the
[binomial identities](reflections.md#a-binomial-distribution) and search for
a path of up to four slides increasing the **total** depth, starting
anywhere in the class. Initial reflections are free. The first
count in each row below is the number of terminal classes.

| $N$ | Classes | Centered | Two slides | Three slides | Four slides |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 45,899 | 1 | 44,732 | 1,166 | 0 |
| 17 | 227,665 | 1 | 222,907 | 4,755 | 2 |
| 18 | 703,094 | 1 | 696,664 | 6,421 | 8 |
| 19 | 3,846,822 | 1 | 3,816,711 | 30,102 | 8 |
| 20 | 12,603,809 | 1 | 12,560,299 | 43,505 | 4 |
| 21 | 77,141,186 | 1 | 76,915,347 | 225,828 | 10 |

Through $`N=21`$ all terminal classes were cubes, and the one
centered class at each order was the only one without a gain
in at most four slides. Four are first necessary for $`N=17`$.
One example is

```math
 p=(8,1,12,7,4,6,3,5,3,4,0,2,0,3,2,0,0).
```

With `--families` the checker tests for a deeper slide after
reflecting two individually blocked edges together. If this
fails from every member of a terminal class it tests the full
family by enumerating orientations from scratch. The first
column after $N$ counts terminal classes where only the
full test finds an inward slide. This first happens at
$`N=19`$. All stationary families in the table have size
$`2^{\lfloor N/2\rfloor}`$. The last two columns count their
terminal classes and those among them with **no** tree
having an extreme leaf. The latter first occur at $`N=15`$.

| $N$ | Full test needed | Stationary families | Classes | No leaf |
| ---: | ---: | ---: | ---: | ---: |
| 19 | 94 | 1,640 | 21,752 | 3,596 |
| 20 | 190 | 7,073 | 94,935 | 14,848 |
| 21 | 1,130 | 12,221 | 267,132 | 64,560 |

For [spoke
reduction](extreme-spokes.md#reducing-the-number-of-edges-at-both-ends), skip
trees with only the mandatory spoke. Search the class preserving $`S`$ until a
decrease is possible or we find a better representative, maximizing total
depth and breaking ties by least right mask and then least position vector. In
a class with no decrease the optimum must be among the generated trees. The
checker also tests for a decrease in two slides by updating one cut. A new
path across a spoke cut requires the first slide to cross that cut and the
path of the new spoke position to contain the first length before the slide.

The `--spokes` test found no obstruction through $`N=22`$.
There were 246,782,413 candidates at $`N=21`$. At $`N=22`$
we partitioned the search by numbering surviving prefixes of
eight edges in traversal order from 0 and taking residues
modulo 4. The four counts were 302,782,623, 312,755,301,
300,047,231 and 308,744,071, totaling **1,224,329,226**.
Each part tests whole classes even when the better representative
of a class belongs to another part.

With `--fixed-sides` we also forbid switching a spoke, so for a
right spoke we omit its left reflection from the preferred
positions. By symmetry fix the side of length $`N-1`$. The
[two-tree example](extreme-spokes.md#a-switch-of-sides-can-be-necessary)
is the only obstruction through $`N=19`$ up to this symmetry.
At $`N=20`$ there are two more among 62,223,153 candidates.
Here is a representative of one of the classes, of size 16.

```math
 p=(9,16,3,8,2,5,6,7,5,6,9,0,7,5,1,4,0,1,0,0).
```

### Pruning with the earlier cuts

For `--lex-spokes` prefer the deepest position, then the left
one, **one length at a time** in the order of the search. For
$`N\ge16`$ use the order

```math
 N,N-1,\ldots,12,1,2,\ldots,11 .
```

At smaller sizes use decreasing length. We may start length
$`N-1`$ on the left. Indeed reflection of all labels preserves
the existence of an obstruction. Choose the best representative
of a class having a member with that length on the left.

Consider a class with no decrease in $S$. After choosing a
prefix of this representative, maintain equations valid for
**every** member sharing the prefix. For the next length $d$,
an interior candidate $`x,x+d`$ inconsistent with those equations
must have both ends on the same side of cut $d$. Otherwise we
could slide to that position. A spoke would disappear, or the
result would belong to the class with the prefix unchanged,
contrary to the equations. Impose these equalities even for
positions we like less than the one chosen. Then impose the
equalities for all preferred positions as usual. Sliding to
one of these would either drop a spoke or improve an earlier
entry than any possible loss. This proves the assertion about
the equations by induction. Restricting the first test to
interior positions matters since $S$ could grow on a slide
to an end.

For the final six decisions in the longer order, encode all
cuts of the current trees in one 64-bit word. At $`D+1`$
trees put tree 0 on side zero and let bit $b$ stand for the
cut with the remaining sides given by the $D$ binary digits of
$b$. Discard all cuts separating a forbidden pair. As we scan
the positions of $d$ in order, assign each surviving cut to
the first position it separates. All cuts assigned to one
position must separate its endpoints. Any common equalities
or differences of sides are propagated to the next decision.

As a check, `--lex-fixed` uses this order and prohibits
switching the side of a spoke. This recovers the same
obstructions as `--fixed-sides` through $`N=20`$, including
both obstructions at $`N=20`$ among 386,652 candidates.

For $`N=23`$, `--lex-spokes` found **no obstruction** in
**5,219,553** candidates. We used 1,024 parts and checked
that each was present once. Grouped by part number modulo
four the counts were 1,229,603, 1,211,441, 1,339,311 and
1,439,198. These candidate counts use different pruning
from `--spokes` above.

For $`N=24`$ the same search found **no obstruction** in
**19,893,091** candidates. We checked all 3,072 part numbers
for uniqueness, coverage and zero obstructions. Grouping as
before gives 4,694,710, 4,640,192, 5,182,528 and 5,375,661
candidates.

### Stopping at an extreme leaf

For `--ends` it suffices to find, in every class with fixed
$S$, a decrease or a tree with a leaf at 0 or $N$. In the
latter case delete the leaf, translate the labels if necessary
and use connectivity at $N-1$. These two choices of leaf lead
to the two [extreme stars](near-stars.md#double-stars), which are connected.
We can omit $`|S|\le2`$ by the [two-spoke argument][twoext].

Use the same comparison of positions as before. With
$`b=\min(12,N-6)`$, the comparison of trees in one class uses
the following order of lengths.

1. Take $N$ down to $b+1$ in decreasing order.
2. Take the remaining spokes in decreasing order.
3. Take the remaining internal lengths in increasing order.

For step 2 enumerate the subset and the positions together.
Length 1 cannot be a spoke since the interior pairs of that
length connect all internal labels. For a spoke impose the
equalities for **all** its internal pairs. Also impose the
equality for the left position if we chose the right one.
Step 3 uses the same earlier-cut test as before, now with
only internal choices. The order depends only on $S$, so
all these tests apply throughout the class with the stated
prefix. The last seven decisions can use the cut calculation
above with up to 128 bits.

Here are the extra restrictions on a class with neither a
decrease nor an extreme leaf.

- A spoke of length $d$ can switch sides if its internal tree
  contains both $d$ and $N-d$. These switches are independent
  since they leave the internal forest unchanged. Thus some
  spoke on **each** side must be unable to switch. After step 2
  discard a prefix if the paths already show that all spokes
  on the left can switch, or if there are none on the right.
- If $`p_{N-2}=1`$ then length $N-1$ can always switch.
  Set it aside in this case. If only one left spoke $d$
  remains, require $N-d$ to be on the same side of cut $d$
  as 0. This holds in every completion sharing the prefix
  within the class, so include it in the earlier-cut test.
- Choose the best representative over the class **and its
  reflection**. We have $`p_{N-1}=0`$. If $`p_{N-2}=2`$,
  length $N-1$ cannot switch, since a switch followed by
  reflection would put both on the left. Thus 1 and 0 must
  agree on cut $N-1$ throughout this prefix.
- When $`p_{N-2}=1`$, reflection followed by restoring
  length $N-1$ gives $`p_{N-3}\le1`$. If in addition
  $`p_{N-3}=1`$ and $`p_{N-4}=2`$, we can also restore
  length $N-3$. The two fixed pairs $`\{1,N-1\}`$ and
  $`\{2,N-2\}`$ connect the respective ends of its two
  positions. Hence $`p_{N-5}\le2`$.

Finally apply the same class search as for `--lex-spokes`.
It suffices that no representative survives. For example,
at $`N=17`$ all 3,709 candidates were eliminated.

At $`N=25`$, part 10854 of 32,768 (numbered from zero) reported one
obstruction among 189 candidates. The [class of 32
trees](extreme-spokes.md#a-necessary-increase-at-26-vertices) has neither
a decrease nor an extreme leaf. An [independent
check](extreme-spokes.md#checking-the-32-trees) verifies the obstruction
and a path to a leaf using one extra spoke. This part alone settles the
monotone reduction question. It leaves connectivity at 26 vertices open.

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_reflections.cpp \
    -o /tmp/reflections
/tmp/reflections 2 21 --families
/tmp/reflections 2 21 --spokes
for i in 0 1 2 3; do /tmp/reflections 22 22 --spokes --part "$i" 4; done
/tmp/reflections 2 20 --fixed-sides
/tmp/reflections 2 20 --lex-fixed
/tmp/reflections 2 19 --lex-spokes
seq 0 1023 | xargs -P 6 -I % \
    /tmp/reflections 23 23 --lex-spokes --part % 1024
seq 0 3071 | xargs -P 7 -I % \
    /tmp/reflections 24 24 --lex-spokes --part % 3072
/tmp/reflections 8 17 --ends
/tmp/reflections 25 25 --ends --part 10854 32768
```

[prefix]: ../../scripts/graceful-sliding/check_prefixes.cpp
[ref]: references.md
[twoext]: extreme-spokes.md#reducing-the-number-of-edges-at-both-ends
