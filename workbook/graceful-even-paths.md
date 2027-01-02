# Prescribing the last two ranks of an alternating path

- [An even path with leaves](#an-even-path-with-leaves)
- [The last low rank](#the-last-low-rank)
- [Two lists with holes](#two-lists-with-holes)
- [Both ends low](#both-ends-low)
- [Starting high](#starting-high)
- [Consecutive holes](#consecutive-holes)
- [Assembling the path](#assembling-the-path)
- [The exceptional length with two leaves][extra]
- [Checks and sources](#checks-and-sources)

## An even path with leaves

Take any graceful labeling of a tree $`K`$ with $`m`$ edges, using
$`[0,m]`$ on vertices and the absolute differences $`[1,m]`$ on
edges, each once. Attach a path of $`p=2q`$ edges at a vertex $`z`$,
then $`t\ge1`$ leaves at its new tip $`r`$. Put $`d`$ equal to the
distance of the label of $`z`$ from the nearer end of $`[0,m]`$.

**Theorem.** The resulting tree is graceful, keeping the labeling
of $`K`$ up to translation and reflection, whenever

```math
p\ge3d,\qquad p\ne4d.
```

This improves the [bound for even paths][path] when we include the
leaves in the construction. For example, for $`d=6`$ it covers
$`p=18,20,22`$ as well as every even $`p\ge26`$. This is a statement
about the specified final tree. We need not retain a working gap in
the intermediate tree with no leaves at $`r`$. With [two or more
leaves][extra] and $`d\ge2`$, even $`p=4d`$ works.

The number of leaves can improve the bound much further. The
[exact criterion](graceful-terminal-zero.md) for putting 0 at
$`r`$ uses the path lemma below for its one-leaf case. For the
finished tree alone see the [broom theorem](graceful-brooms.md).

Reflect the old labels if necessary so that $`z`$ has label $`d`$.
Shift them up by $`q`$. Number the free places outwards on each side
by their *ranks*, starting at zero,

```math
H_i=m+q+1+i,\qquad L_j=q-1-j.
```

Use the $`2q`$ path vertices and **one** leaf as an alternating path
starting at $`H_d`$. The bridge to it has length $`m+1`$. Each other
new edge has length $`m+2+i+j`$ between $`H_i`$ and $`L_j`$.
We want sums $`[0,2q-1]`$. If the penultimate vertex $`r`$ gets
$`L_{q-1}=0`$, put the other leaves at $`H_{q+1},\ldots,H_{q+t-1}`$.
Each supplies its own label as length. In particular the same
construction gives **0 at the tip with one or more leaves**.

There is another choice for a given $`t`$. Write $`d'=q+t-1-d`$.
If $`d'\ge0`$, the same conditions on $`d'`$ instead of $`d`$ suffice.
Take the entire list with leaves for $`d'`$ and reflect the ranks
on each side separately, sending $`i`$ to $`q+t-1-i`$ on the high
side and $`j`$ to $`q-1-j`$ on the low side. This puts the first high
rank at $`d`$ and reverses the interval of sums. Here $`r`$ need
not be extreme.

## The last low rank

**Path lemma.** With $`q\ge1`$ and $`0\le d\le q`$, there is an
alternating list using high ranks $`[0,q]`$ and low ranks $`[0,q-1]`$,
starting at $`H_d`$, ending at $`L_{q-1},H_{q-d}`$ and giving
successive sums $`[0,2q-1]`$ if and only if
$`q=1`$ or both $`3d\le2q`$ and $`q\ne2d`$.

For $`q=1`$ use $`0,0,1`$ or $`1,0,0`$. Assume $`q\ge2`$ from now on.

With just the first rank prescribed, only $`q=2d`$ is excluded by
the [ordinary endpoint theorem][alpha]. The last high rank is
forced by summing the successive sums, which counts each internal
rank twice. Thus $`q=2d`$ would repeat a vertex.

To see the additional bound, read backwards and measure ranks down
from their maxima. Each sum is now its deficit from $`2q-1`$. The
list must start with high rank $`d`$ and low rank 0 in these new
coordinates. Suppose $`d>0`$. Deficits $`0,\ldots,d-1`$ force the
next $`d`$ steps starting at this low 0, with ranks

```math
0,0,1,1,2,2,\ldots
```

starting low. Indeed the first step must join the two zeros. At
each stage the used vertices except the current end have their
incidences filled. The next smallest deficit can only use that end
and the least unused rank on the other side. Thus high rank
$`q-d`$, the required end, cannot have $`2(q-d)<d`$. It would
occur while following these forced steps, strictly before the end
of the list. This proves necessity.

For $`d=0`$ take $`H_0,L_0,H_1,L_1,\ldots,H_q`$. For $`d>0`$ we
construct the rest of the list left after the forced steps. The next
three sections give the auxiliary lists. One can read [the assembly
first](#assembling-the-path).

## Two lists with holes

Write $`n=a+b`$ with $`a<b`$. Always use every indicated rank and
every indicated sum once. In a list of numbers the sides alternate
starting on the side specified. Rank 0 on the two sides represents
two different vertices.

- $`B(a,b)`$, for $`a\ge0`$, uses low ranks $`[0,n-1]`$ and high
  ranks $`[0,n]\setminus\{a,b\}`$. It goes from $`L_0`$ to
  $`L_{n-1}`$ with sums $`[1,2n-2]`$.
- $`C(a,b)`$, for $`a\ge1`$ except the pairs $`(1,2),(1,4)`$,
  uses low ranks $`[0,n-2]`$ and the same high ranks. It goes from
  $`H_0`$ to $`L_{n-2}`$ with sums
  $`[1,2n-2]\setminus\{2n-3\}`$.

Reorder the two arguments whenever necessary. To join lists at a
common vertex use that vertex just once.

Here is a short rule used twice below. Starting with a low $`j`$
already in the list, append

```math
j+1,\ j+1,\ j-2,\ j+2.
```

The four sums are $`[2j-1,2j+2]`$ in some order. Repeat with $`j`$
increased by two while $`j\le a`$. If $`j=a-1`$ occurs, use instead
the following final six entries,

```math
a-1,\ a+1,\ a+1,\ a,\ a-3,\ a+2.
```

Their sums are $`[2a-3,2a+2]`$. In either case we finish at low
$`a+2`$. We use the rule only where every rank is nonnegative.

## Both ends low

We construct $`B(a,b)`$ by induction. For $`a=0`$ use the ranks
$`0,1,1,2,2,\ldots,b-1,b-1`$. Otherwise put $`r=a+1`$, increasing it
to $`a+2`$ if $`b=2a+1`$. We will start at $`L_0`$ and reach $`L_r`$
with the low ranks $`[0,r]`$, high ranks
$`([0,r-1]\setminus\{a\})\cup\{a+r\}`$ and sums $`[1,2r]`$.

- For $`r=a+1`$ start with $`0,2a+1,1`$, then append $`i,i+2`$ for
  $`i=0,\ldots,a-1`$. The first two sums are the largest, the others
  increase from 1.
- For $`r=a+2`$ and $`a\ge2`$ start with $`0,1,1,2a+2,2`$. These
  give sums $`1,2,2a+3,2a+4`$. Apply the short rule from $`j=2`$.
  Its high entries $`j+1,j-2`$ fill the unused odd and even ranks,
  with the final six entries taking care of the other parity of
  $`a`$. For $`a=1`$ use $`0,2,2,4,1,0,3`$.

Now join $`B(a,b-r)`$ with every rank increased by $`r`$. Indeed
$`b-r\ge0`$ and $`b-r\ne a`$. The shifted high ranks start at $`r`$
with holes $`a+r,b`$, so the prefix fills exactly the first hole.
Its sums are followed by $`[2r+1,2n-2]`$. This proves the claim
for $`B`$.

## Starting high

We now construct $`C(a,b)`$ by induction. These six lists start high.

```text
a b   ranks
1 3   0 1 2 0 4 2
1 6   0 1 2 0 4 2 3 4 5 3 7 5
2 3   0 1 1 2 4 0 5 3
2 4   0 1 1 3 3 0 5 2 6 4
2 5   0 1 1 2 3 3 6 4 4 0 7 5
4 6   0 1 2 0 5 2 7 4 8 6 9 7 3 5 1 3 10 8
```

For $`b=a+1`$ see [the next section](#consecutive-holes). For all
other pairs outside the table use the following two steps.

### Adding at the start

Suppose $`b\ne2a+1`$. Take $`r=a+1`$. We will join a list from
$`H_0`$ to $`H_r`$ to $`C(a,b-r)`$ shifted up by $`r`$. The latter
exists by induction since $`b-r\ge1`$ and $`b-r\ne a`$. The table
takes care of every case that would call one of the two excluded
pairs.

The first list needs lows $`[0,r-1]`$, highs
$`([0,r]\setminus\{a\})\cup\{a+r\}`$ and sums $`[1,2r]`$.
For $`a=1,2`$ respectively use

```math
0,1,3,0,2\qquad\text{and}\qquad 0,2,1,0,5,1,3.
```

For $`a\ge3`$ start with $`0,1,2a+1,0,2`$. The sums are
$`1,2a+2,2a+1,2`$. From high $`j=2`$ append

```math
j+1,\ j-1,\ j,\ j+2
```

for each even $`j<a`$, increasing $`j`$ by two each time. If
$`j=a-2`$ occurs use instead the final six entries

```math
a-2,\ a-3,\ a,\ a-1,\ a-1,\ a+1.
```

The ordinary groups give sums $`[2j-1,2j+2]`$, the final six give
$`[2a-5,2a]`$. The lows after the start are $`[2,a]`$, and the
highs are $`[1,a-1]\setminus\{2\}`$ together with $`a+1`$. Again
the shift leaves high holes $`a+r,b`$ and we have filled the first.

### Adding at the end

Suppose $`b=2a+1`$, now with $`a\ge3`$. Put $`r=a+2`$ and begin
with $`C(a-1,a)`$, whose parameters sum to $`n-r`$. To describe
the extension use ranks measured downwards from low $`n-2`$ and
high $`n`$. Starting low in these coordinates, use

```math
0,0,2,2,1,2a+2,3
```

and apply the [short rule](#two-lists-with-holes) from $`j=3`$.
This uses low ranks $`[0,r]`$ and high ranks
$`([0,r-1]\setminus\{a\})\cup\{r+a\}`$ in the reversed coordinates.
The sums are $`0,2,4,3,2r-1,2r+1`$ and $`[5,2r-2]`$.

Read the result backwards and join it to the first list. In the
original ranks it starts at $`L_{n-r-2}`$ and ends at $`L_{n-2}`$.
Its high ranks are $`[n-r+1,n]`$ except for $`b`$, together with
$`a-1`$, one of the missing ranks of the first list. Subtracting
the sums from $`2n-2`$ gives the missing sum $`2(n-r)-3`$ of the
first list and the remaining interval $`[2(n-r)-1,2n-2]`$ with
$`2n-3`$ omitted.

## Consecutive holes

To give $`C(a,a+1)`$ for $`a\ge3`$, we first need a variant of
$`B(u,u+1)`$, $`u=a-1`$. Keep its ranks and sums but move the two
ends in one position, to $`L_1`$ and $`L_{2u-1}`$.

For $`u=3`$ use

```math
1,1,0,5,2,2,6,0,3,6,4,7,5.
```

For $`u\ge2`$, $`u\ne3`$, start with an ordinary alternating list of
$`2u-1`$ vertices, beginning low at rank 1. By the [endpoint
theorem][alpha] it exists and ends at low rank $`u-2`$. Raise its
high ranks by 1. It now uses lows $`[0,u-1]`$, highs $`[1,u-1]`$
and sums $`[1,2u-2]`$.

The next list starts low. We give its ranks before shifting. Begin
with $`0,1,2,0,4`$. For each even $`j`$ from 4 through $`u`$ append

```math
j-1,\ j-1,\ j-2,\ j+2,
```

except that for $`j=u-1`$ append instead

```math
u-3,\ u-2,\ u-1,\ u,\ u-2,\ u+2.
```

The sums are $`[1,4]`$, then $`[2j-3,2j]`$ per ordinary group
and $`[2u-5,2u]`$ for the final six if used. The list uses lows
$`\{0,u+2\}\cup[2,u]`$ and highs $`[0,u-1]`$. Increase lows by
$`u-2`$, highs by $`u+2`$ and join to the first list. This brings
us to $`L_{2u}`$ and supplies sums $`[2u+1,4u]`$. Finish with
$`H_0,L_{2u-1}`$ for the two missing sums.

To turn the variant into $`C(a,a+1)`$, let $`n=2a+1`$ and increase
every rank by 1. Prepend $`L_0,H_0`$ and append $`H_n`$. The first
two sums are $`0,2`$ and the last is $`2n-3`$, with $`[3,2n-4]`$
in between. This uses precisely the ranks for $`C`$. Reverse the
list and subtract the ranks from $`n`$ on the high side and $`n-2`$
on the low side. The high holes interchange and the missing sum
becomes $`2n-3`$, as required. This finishes the induction.

## Assembling the path

Take $`d>0`$ and write $`d=2s+\epsilon`$ with $`\epsilon=0`$ or 1.
Put

```math
b=q-s,\qquad S=s+\epsilon,\qquad A=b-d,\qquad n=S+A.
```

Then $`A\ge\epsilon`$ by $`2q\ge3d`$, and $`A\ne S`$ by $`q\ne2d`$.

For **even** $`d`$ take $`B(S,A)`$. For **odd** $`d`$ take
$`C(S,A)`$. If this calls for an excluded pair use the following
complete answers to the path lemma, starting high.

```text
q   d   ranks
3   1   1 1 0 0 3 2 2
5   1   1 1 0 0 3 3 2 2 5 4 4
5   3   3 2 1 1 0 0 4 3 5 4 2
11  7   7 3 5 0 0 1 1 2 2 4 3 6 6 5 8 7 9 8 10 9 11 10 4
```

Otherwise append $`H_j,L_{j-1-\epsilon}`$ for $`j=n+1,\ldots,b`$,
then $`H_A`$. This gives highs $`[0,b]\setminus\{S\}`$ and lows
$`[0,b-1-\epsilon]`$. The successive sums are exactly
$`[1,2b-1-\epsilon]`$. Indeed the appended pairs supply

```math
[2n-\epsilon,2b-1-\epsilon],
```

and the final $`H_A`$ supplies $`2n-1`$ for even $`d`$ or the
missing $`2n-3`$ for odd $`d`$.

Read this list backwards and complement each rank on its own side.
The result starts at $`H_d`$, ends at $`L_{b-1}`$ for even $`d`$
or $`H_b`$ for odd $`d`$, and gives sums $`[0,2b-2-\epsilon]`$.
The one missing high rank is $`b-S=q-d`$.

For odd $`d`$ append $`L_{b-1}`$ first. In either case append the
pairs $`H_i,L_{i-1}`$ from $`i=b+1`$ through $`q`$, then $`H_{q-d}`$.
These are precisely the unused ranks. The new pairs give
$`[2b,2q-1]`$ and the extra low in the odd case gives $`2b-1`$.
The last step supplies $`2q-1-d=2b-1-\epsilon`$. This completes
the path lemma and the theorem. $`\square`$

## The exceptional length with two leaves

For $`p=4d`$ the two high ends would coincide in the path lemma.
However for $`d\ge2`$ and $`t\ge2`$ we can again give $`r`$ label
0. We may then attach the remaining leaves at the successive maxima.

Take $`q=2d`$ and two leaves of high ranks $`2d,d+1`$. The bound
for one leaf does not apply because neither of these is the greatest
high rank. In the two small cases $`d=2,4`$ use the following paths
starting high, before adding the two leaves.

```text
d   ranks
2   2 2 1 1 0 0 5 3
4   4 2 0 0 1 3 2 1 7 6 3 4 6 5 9 7
```

Otherwise measure high ranks down from $`2d+1`$ and low ranks down
from $`2d-1`$. The leaf ranks are now $`1,d`$. Reading from $`r`$
back towards the core, we need a list starting at $`L_0`$ and ending
at $`H_{d+1}`$ in these coordinates. The required sums are
$`[0,4d]\setminus\{1,d\}`$.

Take $`C(1,d)`$, reverse it and complement its ranks within their
own intervals. We have the desired ends, highs
$`[0,d+1]\setminus\{1,d\}`$, lows $`[0,d-1]`$ and sums
$`[0,2d-1]\setminus\{1\}`$. Replace the edge $`H_xL_y`$ of sum $`d`$
by an alternating path through the unused lows $`[d,2d-1]`$ and
highs $`[d+2,2d+1]`$. From $`H_x`$ use the ordinary alternating
list on $`2d`$ vertices starting low at rank $`y`$, hence ending
high at rank $`d-1-y`$, before shifting to those intervals.

The joins give sums $`x+d+y=2d`$ and
$`d+2+(d-1-y)+y=2d+1`$. The internal sums are $`[2d+2,4d]`$.
Thus only the two sums supplied by the leaves are missing. $`\square`$

In particular, for a **positive** distance $`d\ge2`$ and at least
two leaves, every even $`p\ge3d`$ works. The single-leaf exception
cannot be removed within this construction. If the core is kept
consecutive and $`m\ge4d+1`$, the [forced alternation][force] also
rules out any other placement of the $`4d+1`$ new path vertices
for this fixed labeling.

## Checks and sources

[The script][script] implements both inductions and checks rank sets,
sums and the actual graceful extensions. The only external ingredient
is the ordinary endpoint theorem of Cattell, with a proof in
[Wu, Lemma 5.1][wu].

```sh
uv run scripts/labeling-conjectures/check_even_paths.py
```

[path]: graceful-gap-paths.md#the-question-at-a-leaf
[extra]: #the-exceptional-length-with-two-leaves
[force]: graceful-gap-paths.md#what-a-consecutive-core-forces
[alpha]: graceful-gap-paths.md#alternating-paths
[wu]: https://aixiv.online/pdf/2612.04431v1#page=13
[script]: ../scripts/labeling-conjectures/check_even_paths.py
