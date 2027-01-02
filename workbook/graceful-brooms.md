# Exact bounds for a path ending in leaves

- [The extension theorem](#the-extension-theorem)
- [The two ends of the rank interval](#the-two-ends-of-the-rank-interval)
- [The rank constructions](#the-rank-constructions)
- [Many leaves](#many-leaves)
- [Fewer leaves](#fewer-leaves)
- [The middle rank](#the-middle-rank)
- [Consequences for a smallest counterexample][conseq]
- [Checks](#checks)

## The extension theorem

Fix a graceful labeling of a tree $`K`$ with $`m`$ edges. Its labels
are $`[0,m]`$ and the absolute differences on its edges are $`[1,m]`$,
each once. At a vertex $`z`$ attach a *broom*, a path
$`z=x_0,\ldots,x_p=r`$ of length $`p\ge1`$ followed by $`t\ge1`$
leaves at $`r`$. This is the form of the branch in the [reduction to
a leaf][reduce] when we continue to the first branch vertex.

Keep the old labels consecutive and alternate the new vertices
between the two sides of this interval, starting above it. The leaves
are on the side opposite $`r`$. Before translating the old labels
write $`d`$ for the label of $`z`$. We may try either $`d`$ or $`m-d`$
by complementing.

**Theorem.** Such an extension exists precisely in the following
cases, for the chosen orientation.

- For $`p=2q+1`$, we need $`d\le q`$.
- For $`p=2`$, we need $`d\le t`$.
- For $`p=2q`$ with $`q\ge2`$, put $`M=q+t-1`$. We need

```math
0\le d\le M,\qquad \min(d,M-d)\le 2q-4,\qquad
(t,q)\ne(1,2d).
```

If $`p+t\le m+1`$ this also decides **every** extension keeping the
old labeling consecutive up to translation or reflection. Indeed two
new vertices on the same side would be at distance at most $`p+t-1`$,
too small for a new edge. We must try both orientations.

For example, at $`p=10`$ the first and last seven ranks work. With
nine leaves this covers $`[0,13]`$. With ten leaves the middle rank
7 fails. The theorem concerns the given order kept consecutive.
Opening a gap inside the old order or relabeling the core could
still work.

### Ranks

If there are $`l`$ new vertices below the old labels, translate the
old labels up by $`l`$. Write the new ones as

```math
H_i=m+l+1+i,\qquad L_j=l-1-j.
```

The bridge $`zx_1`$ must supply $`m+1`$, since the other new edges
have lengths $`m+2+i+j`$. Thus $`x_1=H_d`$. We need all the sums
$`[0,p+t-2]`$ on the remaining edges.

For odd $`p`$ the available high ranks are $`[0,q]`$. This proves
necessity, and [the odd path constructions][odd] with their
[exceptional length][exception] prove sufficiency, including
$`d=0`$ by ordinary alternation. For $`p=2`$ take $`H_d,L_0`$ and
use all other high ranks as leaves.

Henceforth $`p=2q`$, $`q\ge2`$, with high ranks $`[0,M]`$ and low
ranks $`[0,q-1]`$. Reflecting ranks on the two sides separately
reverses the sums. Thus $`d`$ and $`M-d`$ are interchangeable
without changing the old order. For $`t=1`$ the whole new part is
an alternating path with $`2q+1`$ vertices. The [endpoint
theorem][alt] gives exactly the exception $`q=2d`$. For $`q\ge3`$
the inequality in the theorem then holds automatically, and for
$`q=2`$ it excludes just the exceptional rank 1.

## The two ends of the rank interval

Write $`r=L_s`$ and $`R=q-1-s`$. Let $`X`$ be the $`q`$ high ranks
on the path, including $`d`$, and put $`Y=X\setminus\{d\}`$.

Subtract $`s`$ from every sum. The leaves now account for their own
ranks. Thus the **path** must give exactly the outputs

```math
[-s,-1]\ \cup\ X\ \cup\ [M+1,M+R].
```

For each path edge draw an arrow from its high rank $`x`$ to its
output $`x+j-s`$, where $`j`$ is the low rank. Every member of
$`X`$ has one incoming arrow and two outgoing arrows, except that
$`d`$ has only one outgoing arrow.

Pair the incoming arrow at each $`x\in X`$ with one outgoing arrow.
Following the pairs decomposes the arrows into cycles and paths from
the $`q-1`$ members of $`Y`$ to the $`q-1`$ outputs outside $`X`$.
Each strictly negative step $`-i`$ for $`1\le i\le s`$ occurs twice,
and likewise each positive step $`i`$ for $`1\le i\le R`$. The one
step of size zero is at $`r`$.

Let $`A`$ be the $`s`$ starts reaching negative outputs. Their total
drop is bounded by the sum of the magnitudes of **all** negative
steps. Hence

```math
\sum_{x\in A} x+\frac{s(s+1)}2\le s(s+1).
```

If $`s>0`$ the largest of these starts is at most $`2s-1`$, since
the other $`s-1`$ are distinct nonnegative integers. Similarly
every start reaching the right interval is at least $`M-(2R-1)`$.

The arrow **into** $`d`$ comes from some member of $`Y`$. The only
loop is at the last high vertex, different from the first. If the
source is in $`A`$ and $`R>0`$, then

```math
d\le 2s-1+R\le 2q-4.
```

For $`R=0`$ the step must be strictly negative, again giving
$`d\le2q-4`$. For a source in the other group reflect the ranks to
get $`M-d\le2q-4`$. This proves necessity.

In particular to put **0 at $`r`$** we have $`R=0`$, so the bound
on $`d`$ itself holds however many leaves we add. In this case all
the paths to negative outputs together must realize every drop,
since there are no strictly decreasing cycles. Thus

```math
\sum_{x\in Y}x=q(q-1)/2.
```

This identity suggests taking the smallest $`q-2`$ ranks and just
one large rank, as in the next construction.

## The rank constructions

Every list below gives the path starting at $`H_d`$. Its unused
high ranks are the leaves at $`L_s`$. It suffices to check the
outputs of the path, as above. When the sides are clear we give
just the ranks.

We use two kinds of alternating lists.

1. An [ordinary list][alt] of length $`N`$ starts on either side,
   uses ranks starting at 0 on each side, and gives sums
   $`[0,N-2]`$. If it starts at rank $`i`$ it ends at
   $`\lceil N/2\rceil-1-i`$. We require $`i<\lceil N/2\rceil`$
   and $`N\ne4i+1`$.
2. Write $`D(n,v)`$ for the [two prescribed ranks][two] list with
   highs and lows $`[0,n]`$, sums $`[0,2n]`$, starting
   $`H_v,L_0`$ and ending at $`L_{n-v}`$. We use it when
   $`3v<2n`$ and $`(n,v)\ne(3,1)`$. For $`v=0`$ just alternate
   the ranks in increasing order.

For $`v\ge2`$ the list $`D(n,v)`$ begins $`H_v,L_0,H_0,L_1`$,
forced by sums 0 and 1. Delete its first three entries, **reverse**
the rest and subtract each entry from $`n`$. Call this $`U(n,v)`$.
It has the data

```math
\begin{array}{ll}
\text{ends} & L_v,\ L_{n-1}, \\[2pt]
\text{low ranks} & [0,n-1], \\[2pt]
\text{high ranks} & [0,n-1]\setminus\{n-v\}, \\[2pt]
\text{sums} & [0,2n-2]\setminus\{2n-v\}.
\end{array}
```

Indeed the deleted sums are $`v,0,1`$, and subtraction reverses all
sums about $`n`$.

## Many leaves

Suppose $`t\ge q-2`$ and put $`k=q-2`$. We prove the stronger result
that every $`0\le d\le2k`$ gives **0 at $`r`$**, except for
$`(q,d)=(4,3)`$. Reflecting ranks then covers the other end of the
interval for the extension theorem. Here $`M\ge2k+1`$.

**Small ranks.** For $`d\le k`$ take an ordinary list of length
$`2q-2`$ starting at $`H_d`$. It ends at $`L_{q-2-d}`$. Append

```math
H_{q-1+d},\qquad L_{q-1}.
```

The join gives $`2q-3`$, just after the ordinary sums. Subtracting
$`q-1`$ now gives all negative outputs and $`[0,q-2]`$. The final
edge supplies $`q-1+d`$.

**Large ranks.** For $`k<d\le2k`$, $`2d\ne3k`$, take

```math
H_d,\quad P,\quad H_{2k+1},\quad L_{k+1},
```

where $`P`$ is an ordinary list of length $`2k+1`$ starting low at
$`2k-d`$. It ends low at $`d-k`$. The excluded equality is exactly
the exception in the ordinary list. Its sums are $`[0,2k-1]`$ and
the first edge supplies $`2k`$. Subtract $`k+1`$ to get all negative
outputs and $`[0,k-1]`$. The final two outputs are $`d,2k+1`$.

**The coincident ends.** For $`2d=3k`$ with $`k\ge4`$, put $`w=k/2`$
and take

```math
H_d,\quad U(k+1,w+1),\quad H_{d+1},\quad L_{k+1}.
```

Here $`3(w+1)<2(k+1)`$. The interior list omits high $`w`$ and
sum $`k+1+w`$. The first edge supplies $`2k+1`$. After subtracting
$`k+1`$ we have the negative outputs and $`[0,k]\setminus\{w\}`$.
The last two outputs are $`d,d+1`$.

**The eight-edge path.** For $`q=4,d=3`$ use

```math
3,1,0,0,2,3,M,2.
```

The outputs are $`2,-1,-2,0,3,M+1,M`$. This puts $`r`$ at
$`L_2`$, one place short of 0. In fact $`L_3`$ is impossible.
The three high ranks other than 3 would have to sum to 6. The
largest must be adjacent to $`L_3`$ to give itself as an output.
Thus the three ranks are $`0,1,5`$ or $`0,2,4`$. In the first case
sums 6 and 4 would both require low 1. In the second, sums 6 and 5
would both require low 2. In either case that low would have to
connect the first and last high ranks, leaving no room for the
other two.

## Fewer leaves

It remains to treat $`2\le t<q-2`$, so $`q\ge5`$. By reflecting
ranks take $`d\le M/2`$. Thus $`d\le q-2`$. If $`3d\le2q`$
the [last low rank theorem][last] and its [two-leaf case][double]
already work. We may assume $`3d>2q`$, hence $`q\ge7`$.

### Finishing on the right

Take $`s+R=q-1`$. We describe the final part of the path for
$`v=0`$, or for $`v=1`$ with $`R\ge4`$. Delete **just the first**
entry from $`D(R,v)`$ and reverse. Add $`s`$ to its low ranks and
$`M-R`$ to its high ranks. Call this list $`W(s,v)`$.

The list runs from $`L_{s+R-v}`$ to $`L_s`$. It uses lows
$`[s,q-1]`$ and highs

```math
Z=[M-R,M]\setminus\{M-R+v\}.
```

The deleted sum was $`v`$. Subtracting $`s`$ after the translations
gives the outputs $`Z\cup[M+1,M+R]`$.

### Supplying the first rank at the join

Put $`a=\lfloor(q-1)/2\rfloor`$. First suppose $`a\le d<2a`$.
Take $`s=a`$ and $`v=R-a`$, either 0 or 1. If $`v=1`$ then
$`q\ge8`$ and $`R\ge4`$. Use

```math
H_d,\quad P,\quad W(a,v),
```

where $`P`$ is an ordinary list of length $`2a`$ starting low at
$`2a-1-d`$. Thus it ends high at $`d-a`$. The two groups of high
ranks are disjoint since $`M-R=a+t>d`$ by $`2d\le M`$ and $`t\ge2`$.

The first edge gives $`2a-1`$, just after the sums of $`P`$. This
supplies the outputs $`[-a,a-1]`$. The join from $`H_{d-a}`$ to
$`L_{2a}`$ supplies exactly the output $`d`$. The right part
supplies all remaining outputs as required.

## The middle rank

The only case left is $`q=2a+2`$ and $`d=2a`$. Indeed for odd $`q`$
we have $`d\le q-2<2a`$. The inequalities $`2d\le M`$ and
$`t\le q-3`$ now force $`t=q-3`$ and $`M=4a`$.

For $`a=3`$ take this list, with leaf ranks $`3,8,10,11,12`$.

```math
6,0,0,1,1,2,2,3,4,4,5,6,7,5,9,7.
```

For $`a\ge4`$ take $`s=a+1`$, $`R=a`$ and use

```math
H_{2a},\quad U(a+1,2),\quad H_{a+1},\quad W(a+1,1).
```

The middle list $`U`$ uses lows $`[0,a]`$, highs
$`[0,a]\setminus\{a-1\}`$ and sums $`[0,2a-1]`$. It begins at
$`L_2`$ and ends at $`L_a`$, so the two joins give $`2a+2,2a+1`$.
Subtracting $`a+1`$ we have all the negative outputs, together with
$`[0,a+1]\setminus\{a-1\}`$. The join to $`W`$ goes to $`L_{2a}`$
and supplies the output $`2a`$. The right part again supplies the
rest. This proves the theorem. $`\square`$

## Consequences for a smallest counterexample

Delete the leaves at the second vertex of a diameter and then the
last $`p`$ vertices of any bare run leading to that vertex, as in
[the path reduction][path]. There must be **no** successful choice
of $`d`$ for any graceful order of the remaining tree. We can try
both ends of each order and every length $`p`$ within the run.

For instance suppose $`p=2q`$, $`q\ge3`$, $`t\ge2`$. The excluded
labels at the attachment vertex, measured from either end, include

```math
[0,2q-4]\ \cup\ [M-(2q-4),M]
```

intersected with $`[0,M]`$. If $`t\le3q-6`$ this is the whole
interval $`[0,M]`$. In particular the remaining tree must then
have at least $`2(q+t)`$ edges. This uses the actual number of
terminal leaves.

For a run ending **before** the last branch we may want to continue
along a [caterpillar][cat]. If $`t\ge q-2`$ and $`q\ge2`$, the
[many-leaf construction](#many-leaves) lets us do that whenever
$`d\le2q-4`$ except at $`(q,d)=(4,3)`$. The bound and exception are
both sharp for putting $`r`$ at 0 in this orientation.

## Checks

[The script][check] builds the paths and verifies the two sets of
ranks, the sums and the actual extensions. It checks the criterion
independently for $`q,t\le4`$.

```sh
uv run scripts/labeling-conjectures/check_brooms.py
```

[conseq]: #consequences-for-a-smallest-counterexample
[reduce]: graceful-gaps.md#a-reduction-to-leaves
[odd]: graceful-gap-paths.md#an-odd-number-of-edges
[exception]: graceful-gap-paths.md#the-odd-exception
[alt]: graceful-gap-paths.md#alternating-paths
[two]: graceful-odd-paths.md#a-path-with-two-prescribed-starting-ranks
[last]: graceful-even-paths.md#an-even-path-with-leaves
[double]: graceful-even-paths.md#the-exceptional-length-with-two-leaves
[path]: graceful-gap-paths.md#a-smallest-counterexample
[cat]: graceful-caterpillars.md#any-intervening-run-without-side-branches
[check]: ../scripts/labeling-conjectures/check_brooms.py
