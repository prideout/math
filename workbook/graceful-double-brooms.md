# Zero at any vertex of a double broom

- [Two stars joined by a path](#two-stars-joined-by-a-path)
- [Filling a cut with a tree](#filling-a-cut-with-a-tree)
- [The root of a broom](#the-root-of-a-broom)
- [Keeping the chosen vertex extreme](#keeping-the-chosen-vertex-extreme)
- [The middle of the path](#the-middle-of-the-path)
- [Centers three edges apart](#centers-three-edges-apart)
- [Checks and sources](#checks-and-sources)

## Two stars joined by a path

Join the centers of stars with $`a,b\ge1`$ leaves by a path of
$`h`$ edges. Write $`A=v_0,\ldots,v_h=B`$ for this path. A graceful
labeling uses $`[0,m]`$ on the vertices and gives each absolute
difference $`[1,m]`$ once on the edges, where $`m=a+b+h`$.

**Theorem.** If $`h\ge3`$, this double broom is *0-rotatable*.
Every vertex receives 0 in some graceful labeling.

The bound matters. When $`h=2`$, the [center criterion][center]
fails for $`a=2,b=1`$, among infinitely many other pairs. For
$`h=3,4`$ the result follows also from the theorem for all caterpillars
of diameter five or six [1, Theorems 19 and 22].

In particular we can [attach a caterpillar][cat] by an end of its
spine at **any one vertex** of a double broom with $`h\ge3`$ and
obtain a graceful tree. This includes a tree with three paths
meeting at a vertex, stars of arbitrary sizes at two far ends and
arbitrary numbers of leaves along the third path. The first two
paths together must have at least three edges. The case of two
edges follows from the [two-star construction][cat].

We use both kinds of insertion. The first part will have the
desired extreme label. The rest of the tree must fit **inside**
it, so we need a prescribed label at the first vertex of that
part. For this we can use the lists originally made to put new
vertices **outside** an old labeling.

## Filling a cut with a tree

An $`\alpha`$-labeling is a graceful labeling with a gap before
$`g`$ crossed by all edges. Let $`w`$ be a vertex on the high
side, labeled $`g+d`$. We can always arrange that side by
complementing the labels, which means subtracting from the maximum.
Thus $`d`$ counts the places strictly between $`w`$ and the gap.

**Cut lemma.** Join $`w`$ to the root of a disjoint tree $`R`$ on
$`n`$ vertices. Putting $`R`$ in the gap works exactly when $`R`$
has a graceful labeling with root label $`d`$. Both old extremes
are preserved.

Indeed the old high labels increase by $`n`$ and so do all old
lengths. The remaining lengths are $`[1,n]`$. The bridge must
have length $`n`$, since no two of the inserted labels can give it.
Its new endpoint must therefore be $`g+d`$. Subtract $`g`$ from
the inserted labels to get the assertion. This is the threshold
one case of [attaching a rooted tree][graft].

## The root of a broom

Let $`R`$ consist of a path $`x_1,\ldots,x_p=B`$ on $`p\ge1`$
vertices with $`b\ge1`$ further leaves at $`B`$. The root is
$`x_1`$. Here $`p`$ counts the edges from the old vertex $`w`$
to $`B`$, including the bridge.

**Root lemma.** Every integer $`0\le d\le\lfloor p/2\rfloor`$ is
possible at the root. For $`b=1`$ or $`p=2`$ every label is possible.

When $`b=1`$ use the [path endpoint theorem][path]. When $`p=2`$
the root is a leaf of a star. Put the center at either extreme and
assign the other labels as desired.

For the main range first take $`p=2d`$. Read the path from $`B`$
as $`0,p-1,1,p-2,\ldots,d`$. Its lengths decrease by one. Put all
the remaining labels at leaves of $`B`$. For $`p=4,d=1`$ use instead
$`1,2,4,0`$ from the root and put the other labels at 0. The path
uses lengths $`1,2,4`$.

In all remaining cases apply the [alternating broom theorem][broom]
with $`t=b`$. If $`p=2q+1`$ we have $`d\le q`$. If $`p=2q`$ with
$`q\ge3`$ we have $`d\le q-1\le 2q-4`$ and can assume $`b\ge2`$.
For $`q=2`$ only $`d=0`$ remains. The theorem gives two classes
of ranks, starting with $`H_d`$, with edge sums $`[0,p+b-2]`$.
Convert them to actual labels in $`R`$ by

```math
H_i\longmapsto i,\qquad L_j\longmapsto p+b-1-j.
```

The two rank intervals start at 0 and their sizes sum to $`p+b`$.
Hence we use each label once. Subtracting the sums from $`p+b-1`$
gives all lengths and proves the lemma.

Thus in **any** $`\alpha`$-labeling we can attach such a broom
at $`w`$ when $`p\ge2d`$ and retain both extremes. For example
if $`w`$ is extreme, $`d`$ is the size of its color class minus
one. The number of vertices on the opposite side does not enter.

## Keeping the chosen vertex extreme

We first dispose of $`A`$ and its leaves. Starting at $`A`$ use
the first $`h+1`$ entries of

```math
0,h+b,1,h+b-1,\ldots
```

on the path. The unused labels in $`[0,h+b]`$ lie consecutively
on one side of $`B`$ and give its leaves lengths $`[1,b]`$.
Put the $`a`$ largest labels at leaves of $`A`$. This gives 0
at $`A`$ and the maximum at any specified leaf there. Complement
for 0 at that leaf. The argument at $`B`$ is the same.

Take an internal vertex $`v_j`$. Reverse the path and exchange the
star sizes if necessary so that $`j\le h-j`$. Put

```math
r=\lceil j/2\rceil,\qquad p=h-2r.
```

We will label the part through $`w=v_{2r}`$, including all the
leaves at $`A`$, and fill its cut with the remaining broom rooted
at $`v_{2r+1}`$.

Here is a choice of prefix that we can vary. Take an alternating
list $`T`$ of $`2r-1`$ ranks, starting high, with high ranks
$`[0,r-1]`$, low ranks $`[0,r-2]`$ and sums $`[0,2r-3]`$ on
successive pairs. For $`r=1`$ take the singleton 0. Write $`s`$
for the first rank and require $`s\le a`$. Set

```math
g=a+r,\qquad A=g,\qquad v_1=r-1+s.
```

Use the other labels in $`[r-1,g-1]`$ at leaves of $`A`$. Use
$`T`$ from $`v_2`$ to $`w`$, reading

```math
H_i=g+1+i,\qquad L_i=r-2-i.
```

The star at $`A`$, including $`v_1`$, gives lengths $`[1,a+1]`$.
The step to $`v_2`$ gives $`a+2`$. The remaining lengths are the
sums plus $`a+3`$. Thus every edge crosses the gap and the label
of $`w`$ is $`g+1`$ plus the last rank.

Normally use $`T=0,0,1,1,\ldots,r-1`$. This puts the two extremes
at $`v_{2r-1},v_{2r}`$ and gives $`d=r`$ at the cut. By the root
lemma we are done for $`p\ge2r`$. This includes every even $`j`$.

## The middle of the path

Only $`j=2r-1`$ and $`p=2r-2,2r-1`$ remain, since $`h\ge2j`$.
For $`r=1`$ only $`h=3`$ is possible, treated below.

For $`r\ge2`$, $`r\ne3`$, use the [last low rank lemma][last] with
$`q=r-1`$ and first rank 1. At $`r=2`$ this just means $`1,0,0`$.
Otherwise $`q\ge3`$. The list ends at low $`r-2`$, high $`r-2`$.
Thus $`v_j`$ still has 0 but now $`d=r-1`$. Both remaining lengths
satisfy $`p\ge2d`$.

For $`r=3`$ the prescribed high ends of that list would coincide.

- At $`h=11`$ use the normal prefix. We need $`p=5,d=3`$.
  Use $`3,4,1,5,0`$ from the root, with lengths $`1,3,4,5`$.
  The other labels go to leaves at 0.
- At $`h=10`$ the target is exactly central. If either star has
  just one leaf, take it as the last star and use the normal prefix.
  The remaining broom is a path with $`p=4,b=1`$, so $`d=3`$ works.
  Otherwise extend the prefix through $`v_8`$, using $`r=4`$ in
  the prefix rule with $`T=2,1,3,2,0,0,1`$. Its pair sums are
  $`3,4,5,2,0,1`$. This gives $`v_5=0`$ and $`d=2`$, and leaves
  $`p=2`$ where every root label is possible.

## Centers three edges apart

For completeness here are direct transfers for the case
$`h=3,j=1`$, as in the diameter-five argument [1, Lemma 18].
A set of labels closed under $`x\mapsto A+B-x`$ can move from
one star to the other, since this permutes their lengths. In the
following lists the four entries give $`A,v_1,v_2,B`$.

Take $`m,0,m-1,1`$. Initially give all labels $`[2,m-2]`$ to
$`B`$. They supply $`[1,m-3]`$. The subinterval $`[3,m-2]`$ is
closed under reflection in the sum $`m+1`$. It has $`a+b-1`$
places, so we can transfer $`a`$ to $`A`$ in pairs, using the
midpoint if necessary, unless $`a`$ is odd and $`b`$ even.

In that case use $`m,0,m-2,2`$. Put leaf 1 at $`A`$, and
$`m-1`$ and $`[3,m-3]`$ at $`B`$. The single leaves give
$`m-1,m-3`$, the interval gives $`[1,m-5]`$, and the path
supplies $`m,m-2,m-4`$. Among the $`a+b-1`$ leaves at $`B`$,
reflection in the sum $`m+2`$ loses at most one label, 4. Hence
we can move the even number $`a-1`$ to $`A`$ in pairs. This
finishes the proof. $`\square`$

## Checks and sources

[The script][script] constructs the labelings and checks the two
bijections and the chosen extreme, with both small and large stars.

```sh
uv run scripts/labeling-conjectures/check_double_brooms.py
```

1. Atílio G. Luiz, C. N. Campos and R. Bruce Richter,
   [Some families of 0-rotatable graceful caterpillars][lcr],
   Technical Report IC-17-12, Universidade Estadual de Campinas, 2017.

[center]: labeling-conjectures.md#zero-at-a-chosen-vertex
[cat]: graceful-caterpillars.md#stripping-a-caterpillar
[graft]: graceful-gaps.md#attaching-a-rooted-tree
[path]: graceful-junction.md#the-final-interval
[broom]: graceful-brooms.md#the-extension-theorem
[last]: graceful-even-paths.md#the-last-low-rank
[script]: ../scripts/labeling-conjectures/check_double_brooms.py
[lcr]: https://ic.unicamp.br/%7Ereltech/2017/17-12.pdf#page=11
