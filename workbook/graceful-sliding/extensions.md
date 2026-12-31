# Prescribed positions

- [Overview](#overview)
- [Restricting the positions of every
  length](#restricting-the-positions-of-every-length)
- [Completing a prescribed forest](#completing-a-prescribed-forest)
- [Keeping the longest third and more](#keeping-the-longest-third-and-more)
- [Many impossible extensions](#many-impossible-extensions)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

We can [restrict every length](#restricting-the-positions-of-every-length)
independently to $`\lfloor N/3\rfloor+1`$ consecutive positions, or all its
positions if fewer exist, and still find a graceful tree. This is sharp. With
the unit edge set aside the forests in each such box are connected. Only the
other edge needs a displacement bound when lifting a path with simultaneous
unit-edge exchanges.

Any $`t`$ positions from a tree admit a
[completion](#completing-a-prescribed-forest) with at most $`3t-1`$ edges
missing 0 when $`1\le t\le N/12`$. This is sharp. For sufficiently large $`N`$
and fixed $`0<\epsilon<1/6`$ the component of the star
[realizes](#keeping-the-longest-third-and-more) every pattern consisting of
the longest third and any $`\lfloor(1/6-\epsilon)N\rfloor`$ other positions of
a tree. In any other component, each pattern of $`N/100`$ or fewer positions
would also occur in [bad locks preserving
it](#locks-preserving-an-arbitrary-prescription) for quadratically many pairs
of missing lengths.

We prove a [gap between components](#many-impossible-extensions). Even with no
positions fixed initially, or with the longest third of any tree held fixed,
adding $`O(\sqrt N)`$ positions within the component can already exclude
choices at $`\Omega(N)`$ different lengths on just $`O(\sqrt N)`$ labels. With
a small linear number of additions this rises to $`\Omega(N^2)`$ exclusions.
Each excluded choice is available in the star component with all these
positions fixed.

**Builds on** the [extension theorem](projection.md#prescribing-many-edges),
the results on [usable forests](locks.md#projecting-away-other-lengths) and
[partners](locks.md#how-many-lengths-must-be-active), and the
[arms](edge-intervals.md#covering-the-components-of-a-prefix) of the covering
theorem.

## Restricting the positions of every length

Suppose each length $`d`$ is given its own interval of
$`\min(k,N+1-d)`$ consecutive lower endpoints. The intervals can
be placed independently. Here $`N\ge3`$.

**Window theorem.** *Put*

```math
 k_0=\lfloor N/3\rfloor+1,\qquad k_1=\lfloor(N+1)/3\rfloor+1 .
```

- *At width $`k_0`$ every such choice of intervals contains a
  gracefully labeled tree.*
- *At the same width, if we omit the unit edge the forests in the
  intervals are nonempty and connected by same-length exchanges.*
- *At width $`k_1`$ this last assertion holds with any length
  below $`N`$ omitted, or with several lengths below $`N`$ omitted.*

It follows that in the [unit-edge
relaxation](locks.md#locks-involving-the-unit-edge) we can limit the
displacement of the other edge to $`\lfloor N/3\rfloor`$ at every step. To see
this, cover the position grid by the boxes of width $`k_0`$. Move one interval
at a time by one position. Two successive boxes have a common forest missing
the unit edge. Indeed, shrinking one interval by one loses at most one in any
graphic rank, and we prove a surplus of one before shrinking. Rado's
independent transversal theorem gives the common forest. Connect within boxes
and restore a unit edge at each step. Hence **some bad lock** in a
counterexample must admit its two different length-$`d`$ joins at positions at
most $`\lfloor N/3\rfloor`$ apart.

For example, at $`N=8`$ three consecutive choices suffice for
existence, and for connectivity with length 1 omitted. A fourth
choice gives the rank surplus for arbitrary omissions. The first
threshold and both thresholds for the rank surplus are sharp.
We do not know the optimal displacement for paths that can pass
between boxes.

### Counting unavoidable lengths

Contract $`\{0,N\}`$. For any nonempty set $`I\subseteq[1,N-1]`$,
write $`r(I)`$ for the graphic rank of the union of its allowed
positions. We will prove

```math
 r(I)\ge |I|+1
```

at width $`k_0`$ if $`1\notin I`$, and at width $`k_1`$ for
every proper $`I`$. The first inequality also gives
$`r(I)\ge |I|`$ at width $`k_0`$ for all sets, by removing length 1.
This proves the existence assertion by Rado's theorem.

Write the component names of the union as a word of length
$`n=N+1`$, including the two equal symbols at 0 and $`N`$.
If it has $`q`$ symbols then $`r(I)=N-q`$. We can assume
$`2\le q\le N-1`$, since there is a nonloop edge and the claim is
immediate for a connected union. Call a length *unavoidable* if
every interval of the stated width has a pair with different
symbols. We need $`q-1`$ unavoidable lengths among $`2,\ldots,N-1`$
at the first width, and $`q`$ among $`1,\ldots,N-1`$ at the second.
This extends the word argument for full position sets
[[10, §5.2]][ref].

Write $`n=2k+h`$, where $`k`$ is the width under consideration,
so $`1\le h\le k`$ for the first width and $`1\le h<k`$ for
the second, apart from the small cases treated below. Separate
the word into two ends of size $`k`$ and a middle of size $`h`$.
Let $`e`$ be the number of symbols on the ends together and
$`w=q-e`$ the number confined to the middle.

**Ends.** A mismatch between the two ends makes its length
unavoidable. Indeed a shift comparing positions $`i,j`$, with
$`i<k`$ and $`j\ge n-k`$, must include this comparison in every
interval for $`j-i`$. We obtain at least $`e-1`$ such lengths,
all at least $`h+1`$. Choose one representative on an end for
each symbol, taking both 0 and $`N`$ for their common symbol.
If the sets of left and right representatives have sizes $`a,b`$,
the positive differences from left to right take at least
$`a+b-1=e`$ values. Only $`N`$ comes from equal symbols.

**Middle.** When $`w>0`$ the following lengths are unavoidable.

```math
 h-w+1\le d\le k+w-1.
```

Suppose $`k`$ consecutive comparisons at distance $`d`$ agree.
For $`d\ge k`$ the two compared intervals leave a gap of
$`d-k`$ labels. If $`d\ge h`$, a symbol confined to the middle
cannot participate in any comparison, since the middle has only
$`h`$ labels. The first interval starts no later than the middle
and the last ends no earlier than its end. Thus for $`d\ge k`$
we need $`w\le d-k`$, and $`h\le d<k`$ is impossible.

For $`d<h`$ the two intervals cover a single interval of
$`k+d`$ labels. If they cover the middle, each confined symbol
needs a comparison wholly inside it. There are at most $`h-d`$
such comparisons. Otherwise reflect so the covered interval
ends inside the middle. Its start is less than $`h-d`$, so the
first $`d`$ labels in the middle are compared with labels to
its left. Again $`w\le h-d`$. This proves the assertion.

At width $`k_0`$, if $`w<h`$ we have the required count from
the ends and the $`w`$ additional lengths up to $`h`$. If
$`w=h`$, all lengths from 2 through $`k+h-1`$ are unavoidable.
Among the remaining lengths $`k+h,\ldots,N-1`$, let $`b`$ be
the number that can be avoided. For these, *all* positions
match. They force $`2b`$ different interior labels on the ends
to have the symbol at 0, by the comparisons touching 0 or $`N`$.
Thus $`e\le2k-1-2b`$. If $`b>0`$ this gives $`q\le N-2b`$,
so $`N-2-b\ge q-1`$ as needed. If $`b=0`$ use $`q\le N-1`$.

### Allowing the unit length in the rank bound

Use $`k=k_1`$ so $`h<k`$. When $`e=1`$ we have $`w\ge1`$.
The middle already gives $`k-h+2w-1\ge w+1=q`$ lengths.
Otherwise the ends and middle give the desired $`e+w`$ lengths
unless the ends yield exactly $`e-1`$ distinct mismatch distances.

Here is the equality case for $`k\ge3`$. Number the two ends
from their respective extremes by $`0,\ldots,k-1`$. Distances
between them are $`N`$ minus sums of the two indices. If one end
is constant and the other is not, there are at least $`k`$
mismatch sums and $`e\le k`$. If there are just two symbols
and only one mismatch sum, comparisons with the two extremes
show that the second symbol occurs only at this index on each
end. Comparing it to a third index gives another mismatch.

Otherwise use representatives as above, with at least two on
each side. Their index sets must attain equality in the sumset
bound. They are arithmetic progressions of the same step.
Indeed every increasing path across the rectangle of sums,
advancing one index at a time, lists the whole sumset. Taking
the two ways around any cell equates the corresponding gaps.
The common step must be 1. For a larger step, index 1 on the
left would have to match both the first and second right
representatives, since neither sum is a multiple of the step.

Thus the mismatch sums are exactly $`1,\ldots,e-1`$. Put
$`r=2k-e`$. If $`r\ge3`$, each end's final index matches the
last $`\min(k,r-1)`$ indices of the other end. If this covers
an entire end we get $`e=1`$. Otherwise the common terminal
symbol costs $`2r-3`$ repetitions, besides the equal extremes.
This exceeds $`r`$. Consequently $`r\le2`$, and when $`r=2`$
the only repetition besides the extremes is at the two final
indices.

If $`w>0`$ and $`r=2`$, the middle supplies the missing
distance $`h+1`$ as well, since the two final indices agree.
If $`w>0`$ and $`r=1`$, there are only $`1+h-w<k`$ repetitions
in the entire word. No $`k`$ consecutive comparisons can agree,
since the upper labels of these pairs repeat earlier symbols.
All shorter lists of positions have a mismatch on the ends
except at length $`N`$.

It remains to consider $`w=0`$. A matching interval of length
1 would need a constant run of $`k+1`$ labels. The middle has
at most $`k-1`$ labels, so this requires $`r=2`$, $`h=k-1`$
and the whole middle equal to the two final symbols. In that
case length 2 is unavoidable. Its only matches are inside this
run, with just $`k-1`$ comparisons, and $`2\le h`$. In all cases
this gives the extra distance.

The small cases $`3\le N\le6`$ can also be checked directly by
[enumerating the partitions](#computational-checks). This covers
$`h=0`$ and the equality argument for $`k<3`$.

For sharpness take $`t=\lfloor N/3\rfloor`$. At width $`t`$
we can isolate label $`t`$ by taking the last positions for
$`d\le t`$ and the first positions for $`d>t`$. This rules out
both existence and a rank surplus with the unit length omitted.
When $`N=3k-1`$ we also need the extra position in $`k_1`$.
At width $`k`$ omit length $`k`$, take the last positions for
$`d<k`$ and the first positions for $`d>k`$. This isolates
label $`k`$.

### Connectivity from the rank surplus

Here is a determinant proof of the reconfiguration step, also a
consequence of [[6, Lemma 3.3]][ref] applied to a matroid complex.
For a list of finite sets of vectors $`E_1,\ldots,E_m`$ over the
rationals, suppose the union of every nonempty sublist has rank
strictly greater than its size. Then the independent choices of
one vector per set are connected by changing one choice at a time.
We may even require the union of the two choices at each
exchange to be independent, including all the unchanged vectors.

Take the exterior product $`D(v)=v_1\wedge\cdots\wedge v_m`$
and let $`D_C`$ agree with it on one component and be zero on
all other tuples. Extend both multilinearly in **formal** linear
combinations of choices, with separate variables for the
coefficients. For any $`i`$,

```math
 v_i\wedge D_C(v)=0 .
```

Indeed fix the other choices. If dependent, they contribute
nothing. Otherwise work modulo their span. If the options at
$`i`$ have rank at most one there, each option wedges to zero
with the exterior product from any other. If they have rank
at least two, all choices with nonzero product are connected,
even with the independence requirement. For parallel options
use a third one in a different direction. Thus the equation
is either the usual exterior identity or the zero identity.
It persists when we expand the other rows.

Over the field of rational functions, $`D`$ is nonzero by Rado's
theorem. Thus $`D_C=cD`$, since an $`m`$-vector divisible by
each of $`m`$ independent vectors is a multiple of their product.
Fix the variables outside row $`i`$ and consider the two linear
maps in this row. The map for $`D`$ has rank at least two.
Indeed we may repeat set $`E_i`$ once and still apply Rado by
the rank surplus. This gives a nonzero minor even before
specialization.

Two linear maps with proportional outputs and with the second
of rank at least two are constant multiples of each other.
Compare inputs with independent images and their sum, then
compare each remaining input with one of those two. The kernel
is handled by adding its elements to both inputs. Thus the ratio
$`c`$ is independent of row $`i`$. This holds for every row, so
it is constant. Reading off coefficients gives $`c=1`$ and just
one component. Applying this to incidence vectors proves the
remaining assertions of the window theorem.

## Completing a prescribed forest

**Sharp completion theorem.** *Suppose $`t\ge1`$, $`N\ge12t`$.
Prescribe $`t`$ edges of different lengths below $`N`$. They
extend to a gracefully labeled tree if and only if we can
adjoin the missing lengths from $`N-t+1`$ through $`N`$
and obtain a forest. If so, some completion has at most
$`3t-1`$ edges missing 0. This bound is best possible for
every such $`N,t`$.*

For $`t\le\delta N/\log N`$ and sufficiently large $`N`$, with $`\delta>0`$
sufficiently small, the [near-star
theorem](near-stars.md#trees-close-to-a-star) joins this completion to the
star. We will [allow more prescriptions](#keeping-the-longest-third-and-more)
when we only need **some** completion in the component of the star. In
particular a tree in a different component could never be certified as such
from just this many positions. The path to the star need not keep these
positions.

### The sharp example

Take the $`t`$ edges from $`3t`$ to $`U=[N-t,N-1]`$. Their
lengths form the interval $`S=[N-4t,N-3t-1]`$. At most one
spoke from 0 to $`U`$ can stay, by acyclicity. In a completion
rooted at 0, each label of $`S`$ also needs its own parent edge.
None can be a spoke or a prescribed edge. None can even have
length in $`U`$, since these lengths are too large at every
label of $`S`$. This accounts for $`t+(t-1)+t`$ edges missing 0.

To attain equality, use the prescribed edges and the edge from
$`\max S`$ to $`N-1`$ of length $`3t`$. For each $`i=2,\ldots,t`$
use $`\{i,N\}`$ and the length-$`i`$ edge from $`N-4t-2`$ to
$`N-4t-2+i`$. Complete with all remaining spokes. The last
block of length-$`i`$ edges attaches all labels of $`S`$
except its maximum to the same spoke.

### Which spokes to leave free

Add the edge $`0N`$ and identify its ends as the root. Assume
the forest condition of the theorem. Let $`S`$ now be the set
of prescribed lengths and $`F`$ their forest after identification.

In each component not containing the root, root the tree at
a label closest to either end of the interval, preferring the
larger label in a tie. Write $`D`$ for the $`t`$ child labels
of $`F`$. Let $`L`$ be the first $`t`$ positive integers outside
$`S`$. We will omit the spokes indexed by a set $`H`$ containing
$`S\cup D`$. All other spokes can be kept together with $`F`$,
since each meets its tree only at the root of that tree.

Put $`B_r=[1,r]\cup[N-r,N-1]`$ and choose

```math
 q=\max\big(\{0\}\cup\{1\le r<t: |D\cap B_r|>r\}\big).
```

Start with $`H=S\cup D\cup L\cup B_q`$. For $`q>0`$ this has
size at most $`3t-1`$. Indeed the first $`q`$ indices already
belong to $`S\cup L`$. The overlap with $`D`$ there saves
strictly more than the number of new indices needed among
the last $`q`$.

Suppose $`|H|=3t`$. Then $`q=0`$, the three sets are disjoint,
and $`D`$ misses $`[1,t]`$. We want some prescribed edge
$`\{p,p+d\}`$ with $`p\in D`$. If there is none, change the
root of one nontrivial tree to its largest label, then
recompute $`D,q,H`$. This works for the following reasons.

- No prescribed edge meets 0 since that would put its length
  in $`D`$. An edge at $`N`$ would already give the desired $`p`$.
  Every nontrivial tree is therefore a star at its least label.
- We have $`N-1\notin D`$ by the original root rule. The change
  adds only one child, the old root, and it is below $`N-1`$.
  Thus there is at most one child in $`[1,t]`$ and still none
  at $`N-1`$. In particular $`q`$ remains zero.

If $`|H|=3t`$ still, drop $`\max L`$ from $`H`$. Now always
$`|H|\le3t-1`$, with at least $`t-1`$ free lengths in $`[1,2t]`$.
If $`[1,t]`$ is not entirely in $`H`$, we dropped $`t`$ itself,
$`[1,t]`$ misses $`S\cup D`$, and we have the edge with
$`p\in D`$ just obtained.

### Checking the ranks

Contract the kept spokes and $`F`$. The remaining rank is
$`|H|-t`$, the number of free lengths. For every nonempty
$`K\subseteq H\setminus S`$ we need rank at least $`|K|`$
on all positions of those lengths. This suffices by Rado's
theorem. Put $`i=\min K`$.

**Short lengths.** Suppose $`i\le t`$ and the rank fails.
The graph of the contracted edges and all the positions in
$`K`$ has more than $`|H|-t-|K|`$ components outside the root.
Each contains a whole residue class modulo $`i`$, hence at
least 12 labels, all in $`H`$. So fewer than $`t/4`$ free
lengths are missing from $`K`$.

Let $`g`$ be the greatest common divisor of the members of
$`K`$ up to $`2t`$. Whole residues modulo $`g`$ are connected.
Indeed after grouping residues modulo $`i`$ we can translate
them by any of these lengths, using all starts from 0 to
$`i-1`$. Thus $`g\ge5`$, since for $`g\le4`$ one residue
already has more than $`|H|`$ labels. But there are more than
$`3t/4-1`$ members of $`K`$ in $`[1,2t]`$, too many multiples
of $`g`$ for $`t\ge3`$. For $`t\le2`$ already $`g\le i\le2`$.

**Middle lengths.** Suppose $`t<i\le N-t`$. Before contracting
$`F`$ take the $`|K|`$ spokes of $`K`$ and the length-$`i`$
edges $`\{j,j+i\}`$ for $`j=1,\ldots,t`$. If $`[1,t]\subseteq H`$
these edges are independent even after contracting the kept
spokes, since each $`j`$ is fresh. Contracting $`F`$ costs at
most $`t`$, as required.

If we dropped $`t`$, use only $`1,\ldots,t-1`$ as starts.
A failure now requires every edge of $`F`$ to be redundant
over these edges and the spokes. Every nonroot component
before adding $`F`$ is a singleton or just one length-$`i`$
edge. The latter cannot coincide with an edge of $`F`$.
Thus every edge of $`F`$ lies in the root component. In
particular for the edge $`\{p,p+d\}`$ above, $`p\in K`$.
Indeed $`p\in D`$ has no kept spoke, and $`p>t`$ cannot
join the root via a fresh start unless already there.
But $`d\in S`$ is also above $`t`$ and has no spoke at all.
The additional length-$`p`$ pair $`\{d,p+d\}`$ therefore
gains one rank, enough.

**Long lengths.** In the remaining case put $`r=N-i<t`$.
All endpoints for $`K`$ are in $`B_r`$ or at the root.
If $`r\le q`$, each tree of $`F`$ touching $`B_r`$ away
from the root component has its chosen root in $`B_q`$.
Here $`q>0`$, so we never changed a root. The kept spokes
therefore make no further identifications on the endpoints
after contracting $`F`$. Use the assumed forest extension on
the longest lengths.

If $`r>q`$, take the spokes of $`K`$ and again the pairs
$`\{j,j+i\}`$, now for $`1\le j\le r`$. They have rank
$`|K|+r`$ before contracting $`F`$, since $`[1,t-1]\subseteq H`$.
Only the edges of $`F`$ with child in $`B_r`$ can cost rank.
Indeed add the edges with child outside first in order away
from their respective roots. Each uses a fresh child, since
all children belong to $`H`$. The possible loss is therefore
at most $`|D\cap B_r|\le r`$. This proves the theorem.

### Locks preserving an arbitrary prescription

One can force many obstructions even after specifying edges
that the locks must keep.

**Prescribed lock theorem.** *Fix $`0<\epsilon<1/6`$ and let
$`N`$ be sufficiently large. Take a tree $`T`$ in a component
$`C`$ missing the star. Fix any $`f\le(1/6-\epsilon)N`$ of
its edges of lengths below $`N`$.
For an unfixed $`a<N`$ let $`t`$ count the different $`d`$
for which there is a lock missing $`a,d`$ that keeps the
prescription and has a completion in $`C`$ and one outside.
Then*

```math
 t\ge \frac{N-8a}{40}-f-\frac{3\lceil\sqrt N\rceil+8}{5}.
```

*For $`a\le5`$ we also have*

```math
 t\ge N/4-f-16\lceil N^{1/3}\rceil^2.
```

Thus even a single prescribed pattern of this size must occur
in bad locks for at least $`N^2/1280-O(Nf+N^{3/2})`$ distinct
pairs. Sum the first bound as in the
[density theorem](locks.md#how-many-lengths-must-be-active), skipping
the fixed lengths. The two completions must stay separated
when **all** slides are allowed.

We give the changes to the density proof. First we have to
obtain one bad lock without disturbing the prescription.
Write $`P`$ for its set of lengths, fix the longest edge as
well, and put $`w=\lceil\sqrt N\rceil`$. We can suppose the
first claimed bound is positive when proving it.

**Preparing the projection.** For the first bound set
$`R=f+2`$ and $`B=a+2R+2w`$. Use the
[low rank rule](locks.md#putting-aside-lengths-of-low-rank) with
$`M=N-1-f`$ free lengths, taking $`B`$ as the minimum number
to leave free and the added positions from $`T`$. Thus at
each step with $`j`$ added lengths, contract all the current
fixed edges and add a nonempty set $`K`$ if

```math
 j+|K|\le M-B,\qquad \mathrm{rank}(E_K)\le |K|+R .
```

This never fixes $`a`$ by its residue paths. In the final
set $`J`$ each individual length has rank at most $`R`$.
The same marked symbol count gives

```math
 b\le2R+(f+1+j)/w\le2R+w,\qquad
 j\le f+1+b+2w\le3f+5+3w .
```

Indeed the number of remaining symbols is at least $`B+1>b`$.
Hence $`M-j-B\ge(N-1)/2`$ for large $`N`$, since $`f<N/40`$
and $`a<N/8`$. Each remaining set has rank at least its size
plus $`R+1`$ up to full rank, using [[10, Corollary 5.4]][ref]
for the larger sets. None of the first $`f+2`$ lengths can
have rank as low as $`R`$ by the residue count. Thus the least
remaining length $`h\ne a`$ is at most $`f+2`$. We have
$`N>8(a+f+j+h)`$ by positivity of the bound. Hence the
[second length argument](locks.md#connecting-the-residues-of-a-second-length)
connects the usable forests missing $`a`$.

For the second bound use a simpler preparation. After contracting
the prescribed edges and the longest, take a maximal set $`J`$
of remaining lengths whose rank is its size, allowing the empty
set but excluding $`a`$. Such a set has $`j\le f`$, since
[[10, Corollary 5.4]][ref] gives rank at least
$`\min(2j-f,M)`$ and $`j<M`$. Fix its positions in $`T`$.
These span all positions of its lengths, so each now has rank
zero. Every nonempty subset of the remaining lengths other than
$`a`$ has rank at least its size plus one by maximality and the
existence of $`T`$. The
[homological argument](homology.md#the-homology-reduction) connects the
forests missing $`a`$ and they are
[all usable](locks.md#when-every-forest-is-usable).

**Obtaining the lock.** In the first preparation positivity
gives $`f<N/40`$, hence $`f+j\le4f+5+3w<N/8`$. In the second,
every $`i\in J`$ satisfies

```math
 N+1-i\le f+1+j\le 2f+1,
```

by its residue paths and rank zero. So $`i>2N/3`$. In both
cases [the projection onto prescribed positions](#keeping-the-longest-third-and-more)
gives a tree in the component of the star keeping the positions
in $`P\cup J`$ from $`T`$. In the connected projection
just obtained, mark a forest by membership of its completions
in $`C`$. This is well defined since the missing edge can
slide between the completions. Some exchange changes the mark,
giving a bad lock retaining all the fixed positions.

**Counting partners.** Count just the partners having such a
change of mark with $`P\cup J`$ fixed. Let $`D`$ be their
set and put $`u=f+|D|`$. Apply the density proof with
$`P\cup D`$ as the excluded lengths, so its count parameter
is $`u`$. Start at a lock for $`d\in D`$. In the low rank rule
start with $`J`$ already added.

To check this initialization, suppose the desired bound fails.
Then the corresponding size hypothesis of the density proof
holds with $`u`$. In the first version $`j\le3f+5+3w`$
fits the bound $`3u+6+3w`$ and the initial ranks are at
most $`f+2\le u+3`$. In the second use $`r=1`$. Here
$`j\le f`$ and the initial ranks are zero. In both cases
there is room to start the rule, and the individual rank
bounds can only decrease under the extra contractions.

The rest of the counting and path construction is unchanged.
In assigning values we use just the two marks. Any exchange
changing a mark would give a partner in $`D`$, since every
fixed position from $`P\cup J`$ is still present. Closing
the cycle equates the two marks of the chosen lock, which
is impossible. This proves both inequalities.

## Keeping the longest third and more

**Projection onto prescribed positions.** *Fix $`0<\epsilon<1/6`$
and let $`N`$ be sufficiently large. Put $`m=\lfloor 2N/3\rfloor`$.
Choose positions of all lengths above $`m`$ and of at most*

```math
 (1/6-\epsilon)N
```

*other lengths, possibly including 1. If they form a forest,
some completion lies in the component of the star.*

In particular, given **any** tree, one can keep this many arbitrary
positions in addition to its longest third. We need not assume
that slides can get from that tree to the completion. The gap
between the two statements is important here.

The difficulty with the [arms](edge-intervals.md#moving-the-end-of-a-path) is
that we may have to avoid a positive fraction of all lengths, and still find a
way to reach every target. We will give the few exceptional targets their own
edges. They can use new vertices even when comparing two different sets of
arms.

### A path with prescribed ends

Let $`Q`$ be a set of $`b`$ forbidden lengths, including $`1,m`$.
Suppose $`W`$ is a set of labels of diameter at most $`m`$ with
$`|W|\ge 2b+\rho N`$ for some fixed $`\rho>0`$. Join labels at
distances at most $`m`$ outside $`Q`$. Any two distinct labels
with at least $`\rho N`$ neighbors each in $`W`$ can be connected
by a path of bounded length through $`W`$, using distinct lengths.
We can also forbid $`o(N)`$ further lengths and internal vertices,
by decreasing $`\rho`$. Bounds here can depend on $`\rho`$.

We first check expansion within $`W`$. Across any partition into
two sets $`U,V`$ of size $`\Omega(N)`$ each, there are
$`\Omega(N^2)`$ edges. Indeed, the two lists

```math
 v-\max U\quad(v\in V),\qquad \max V-u\quad(u\in U)
```

have just one entry in common, at the maximum of the first and
minimum of the second. At most $`2b+1`$ different entries are
excluded by $`Q`$ or zero. Thus at least $`\rho N-2`$ edges cross
at the two maxima together. Discard both maxima and repeat for
a small positive fraction of $`N`$ steps. The counted edges are
disjoint between steps.

Remove the two given endpoints from $`W`$ if present. Start
from the first endpoint $`x`$. After two steps $`\Omega(N)`$
vertices of $`W`$ each admit $`\Omega(N)`$ paths with distinct
lengths. Indeed the first step has that many choices, and for
each there are that many second steps by the degree bound.
Only one continuation could repeat the length away from $`x`$.
Count by last vertex, with at most $`N+1`$ paths to each.

Each of these vertices can therefore be reached avoiding any
bounded list of additional lengths and internal vertices. For a
fixed endpoint pair each exclusion spoils at most four two-step
paths. Include more vertices in rounds, adding every vertex with
at least $`\tau N`$ neighbors already reached, for a sufficiently
small fixed $`\tau>0`$. While at least $`\rho N/4`$ vertices
remain outside, expansion gives $`\Omega(N)`$ additions in a
round. Afterwards the degree bound adds all remaining vertices.
Hence we use boundedly many rounds.

The avoidance property persists. Choose a last edge from the
previous set, avoiding the exclusions, and also exclude its
length and the new endpoint on the path to its other end. This
increases the list by just two per round when working backwards.
One last step gives the other specified endpoint in the same way.

### Serving the trees

Write $`F`$ for the given forest with $`s`$ short edges. We will
add $`O_\epsilon(N^{2/3})`$ edges of distinct unused lengths in
$`[2,m-1]`$. Among them are arms, and every tree after the additions
will have a target served by all the arms.

We allow the following extra requirements.

- We can forbid any extra $`o(N)`$ lengths.
- We can name one prescribed short edge to drop **after** the
  additions. Require a served target in every tree even then.
- Given two previous sets of $`O_\epsilon(N^{2/3})`$ extra edges,
  each independent over $`F`$, we can avoid their lengths. The
  additions will be independent together with either previous set
  separately over $`F`$.

Choose a representative per tree of $`F`$, preferring a label in
$`I=[N-m,m]`$ when possible. Take these as the requested targets,
with one more from the unrepresented side of a cut if a short
edge is to be dropped. As available labels $`A`$ take the original
representatives except those of trees hit by previous sets.
Forbid all prescribed short lengths, $`1,m`$, the lengths of
the previous sets and the extra list. With $`b`$ forbidden
lengths we have

```math
 b\le s+o(N),\qquad
 |A|\ge m+1-s-o(N),\qquad
 |A\cap I|\ge 2m-N+1-s-o(N).
```

Indeed no long edge touches $`I`$. Thus the central set has at
least $`b+\epsilon N`$ members. The counts of $`A`$ in
$`[0,m]`$ and $`[N-m,N]`$ sum to $`|A|+|A\cap I|`$. Take
$`W`$ to be the larger of these two subsets of $`A`$. It has
at least $`2b+\epsilon N`$ members. Every label has at least
$`\epsilon N/2`$ allowed neighbors there. For labels outside
$`I`$ use the central set, with all distances distinct. Inside
$`I`$ use all of $`W`$, losing at most two per forbidden length
and the label itself.

Call an allowed length plentiful if at least $`N^{2/3}`$ pairs
in $`A`$ realize it. All but $`O_\epsilon(N^{2/3})`$ requested
targets have at least $`\epsilon N/4`$ partners in $`A`$ at
plentiful lengths. Indeed only $`O_\epsilon(N^{2/3})`$ requests
are outside $`A`$, and at most $`2N^{5/3}`$ ordered pairs
in $`A`$ fail the multiplicity test among allowed distances.
Call the targets with this supply good.

Form the arms on $`A`$, serving all good targets. There are enough consecutive
pairs for the tips since $`|A|-N/2=\Omega(N)`$. Reserve the center and tips.
As in the [sampling step](edge-intervals.md#sharing-the-edges-among-targets),
sample labels and plentiful lengths independently with probability
$`C_\epsilon\sqrt{(\log N)/N}`$ for each arm in turn. Exclude previously used
and reserved items. Each good target still has at least $`\epsilon N/10`$
choices with different lengths and different labels. Thus for large enough
$`C_\epsilon`$ the miss probability is at most $`N^{-3}`$ per target. We can
take samples of total size $`O_\epsilon(\sqrt{N\log N})`$ covering them all,
by the union bound and Markov's inequality.

Choose a disjoint edge of each sampled length, avoiding all
sampled labels and previously reserved or used vertices. This
costs $`o(N^{2/3})`$ options for each edge. Join the pieces as
before, edges preceding sampled labels, using the paths just
proved with fresh lengths and internal labels. The whole
construction still costs only $`O_\epsilon(\sqrt{N\log N})`$
vertices and lengths.

Finally, from **each** remaining requested target draw one edge
to a good representative in $`A`$ at a fresh allowed distance.
Choose the receiving tree of $`F`$ fresh each time, avoiding all
trees hit by the arms or the previous sets and all trees with
a remaining request. Only $`o(N)`$ neighbors in $`W`$ are lost.
These edges work even for the extra request at a cut, since the
receiving labels are good targets themselves. Every receiving
tree is new, so the additions are independent as claimed. The
arms themselves used just one label per tree, in trees untouched
by either previous set.

### Dropping the prescriptions

First suppose length 1 is free. Take any such additions to $`F`$.
We claim that completions exist and all belong to a single global
component. Indeed let $`p`$ count the short prescriptions including
the additions. Even when combining two compatible choices we have

```math
 p\le (1/6-\epsilon/2)N.
```

Use the [extension theorem](projection.md#prescribing-many-edges) and its rank
bounds, with $`h=N+1-m`$. After the contractions a single unused length has
rank at least $`(h+2-2p)/3`$, hence at least two. Any set of two or more
unused lengths excluding 1 has rank at least its size plus one, since $`h>p`$,
$`\lceil m/2\rceil>p`$ and we have omitted 1. Thus the projection omitting 1
is connected by the [rank surplus](#connectivity-from-the-rank-surplus). The
[arm lift](edge-intervals.md#moving-the-end-of-a-path) applies at every step
since the trees of the prescribed forest all contain served targets. This
proves the claim.

The component is independent of the additions. Indeed a third
choice as above has a common completion with either, by the
extension theorem. It also stays the same when a short prescription
is dropped. Choose the additions allowing this drop. They still
give a forest with a served target per tree, so completions before
the drop also give the component after it. In these comparisons
the construction works against any two earlier choices of bounded
multiples of $`N^{2/3}`$ edges, since all such exclusions are
$`o(N)`$. Equivalently one may compare choices of size
$`O_\epsilon(N^{2/3})`$ by a third of the same order.

If the original prescription includes length 1, make additions
allowing that edge to be dropped. Complete **with** it by the
extension theorem. The tree so obtained belongs to the component
just described after the drop.

It remains to identify this component with no short prescriptions. Use the
[value lemma](omissions.md#how-many-short-edges-can-be-prescribed) on the full
interval, since $`2m-N`$ is linear. Its arms have $`O(\sqrt{N\log N})`$ edges
and serve a representative of every tree. Hence they give the same component
by the comparison above. This value is the star by the [comparison of
consecutive prefixes](edge-intervals.md#comparing-consecutive-prefixes) on the
full interval and the [final
comparison](edge-intervals.md#starting-and-finishing-with-spokes). This proves
the projection theorem.

## Many impossible extensions

Write $`m=\lfloor 2N/3\rfloor`$. Fix a component $C$ missing the
star. In any tree of $C$ keep **any subset** of its positions
above $m$ and at most $`N/10000`$ others. Call this forest $F$.
We can [extend](#keeping-the-longest-third-and-more) $F$ in
the star component. Here we keep extending **in $C$** and ask
how many choices can fail at one step.

**Extension gap theorem.** *There are absolute constants
$`c,K>0`$ with the following property for every*

```math
 K\sqrt N\le s\le cN.
```

*We can add at most $25s$ edges of lengths at most $m$ to
$F$ to get a forest $P$ in a tree of $C$ such that*

- *for at least $`cN`$ unused lengths through $m$ there are at least
  $`cs^2/N`$ positions each that we cannot add in $C$,*
- *each addition separately is acyclic and has a completion
  in the star component,*
- *all the excluded edges can be taken on the same set of
  at most $2s$ labels.*

In particular, even $`O(\sqrt N)`$ new positions can exclude
choices at a positive fraction of **all** lengths. At a linear
scale we exclude $`\Omega(N^2)`$ positions at once. The choices
already made are the same for all these exclusions.

We give a new way to [lift an
exchange](edge-intervals.md#moving-the-end-of-a-path). Instead of a path to a
tip, take a tree of labels and move its attachment **twice**. The first slide
chooses which edge will carry the tree in the second slide. We only have to
reach most labels this way. To handle the rest we choose the length to omit
**after** seeing the tree to which we will apply the lift.

### Moving an attachment twice

Use a tree $L$ and 22 further trees $`R_i`$, all vertex-disjoint.
Attach each $`R_i`$ to $L$ by an edge of length $`b_i`$. For
each of at least $`N/500`$ lengths $`a\le N/200`$, require a
pair of labels at distance $a$ between $`R_1,R_2`$, another
between $`R_3,R_4`$, and so on through $`R_{21},R_{22}`$.

Also give each $`R_i`$ its own set of auxiliary edges $xy$
from $`x\in L`$ to new leaves $y$. All these leaves are
different. Say that $`R_i`$ serves $`z\in[0,N]`$ if it has
such an edge with

```math
 y+b_i\in R_i,\qquad z+x-y\in R_i.
```

Require each $`R_i`$ to serve all but at most $`\delta N`$
labels, where $`\delta=10^{-5}`$.

**Lifting lemma.** *For sufficiently large $N$, suppose this
whole construction is in a gracefully labeled tree, uses only
lengths through $m$ and has at most $`N/2000`$ edges. Then the
tree reaches the star.*

Call a label served if **all** the trees $`R_i`$ serve it.
Root the given tree at any served label. For each of the at
most $`22\delta N`$ unserved labels, fix the edge to its parent.
Fix the construction and all edges above $`q=N-\lfloor N/16\rfloor`$
as well. Every component of these fixed edges contains a served
label, by following parent edges.

Write $t$ for the number fixed through $q$. Then $`t\le N/1000`$. Choose one
of the indicated lengths $a$ still free, and let $j$ be the least other free
length, so $`j\le t+2`$. We can apply the [projection with fixed
edges](locks.md#connecting-the-residues-of-a-second-length) to omit $a$.
Indeed $`N>8(a+f+j)`$ for $`f=N-q-1+t`$. By the [rank
estimates](projection.md#prescribing-many-edges), after contracting the fixed
edges, one free length has rank at least $`(N+1-q)/3-t`$. For two or more free
lengths $I$ the rank is at least

```math
 \min(q-t,\, |I|+N+1-q-t,\, |I|+\lceil q/2\rceil-t).
```

These give the required lower bound $`\min(q-t,|I|+j)`$ for
large $N$. Thus the usable forests are connected by exchanges.

In lifting a change between two such forests, we need only
handle the case of [two joins](locks.md#locks-involving-the-unit-edge)
on three trees. Take a served target $z$ in each of the two
ends. Protect both targets and all endpoints of the changing
positions and both completions at $a$. Delete the construction
edges from the common forest. Each remaining tree contains at
most one vertex of the construction. Thus at most ten indices
$i$ have a protected label carried at a vertex of $`R_i`$ or
at one of its auxiliary leaves. Choose a pair of indices from
the eleven pairs avoiding these ten, one index per target.

For each chosen index slide its attachment to
$`\{y,y+b_i\}`$, then slide $xy$ to $`\{z,z+x-y\}`$.
The first slide carries the whole tree $`R_i`$. The second
carries it together with $y$. These branches miss the protected
labels and each other, so the slides work in both completions.
The two labels at distance $a$ now give a common position
between the ends. Switch to it, change the position in question,
restore length $a$ on the new side and undo the preparations.
This proves the lift. The fixed edges have a completion in the
star component by the
[projection theorem](#keeping-the-longest-third-and-more),
keeping also the original positions above $m$. This proves
the lemma.

### A supply of labels and lengths

Let $H$ consist of **all** positions above $m$ in the
initial tree. Use one representative per tree of $H$, omitting
trees touched by any edge of $F$ outside $H$. This gives a
set $A$ with

```math
 |A|\ge m+1-2N/10000,\qquad
 |[N-m,m]\setminus A|\le 2N/10000 .
```

Every label of the central interval $`[N-m,m]`$ is originally
isolated. Write $B$ for the integers in
$`[0.002N,0.005N]`$ other than lengths already used in $F$.
We use $B$ for the attachments.

Set $`p=s/N`$. Give each representative an independent random
color, using each of $`0,1,\ldots,22`$ with probability $p$
and leaving the rest blank. Call the color classes $`A_i`$.
For $`0\le i,j\le22`$ and $`h\ne0`$ put

```math
 n_{ij}(h)=|\{(x,v)\in A_i\times A_j:v-x=h\}|.
```

Use a small absolute $`\gamma>0`$. We can achieve all of
the following, making $c$ small and $K$ large throughout.

1. Each color has at most $s$ labels and at least $`0.30s`$
   central labels. From any given label, at most $`0.05s`$
   labels of each color are at distances used in $F$ through $m$.
2. For all $i,j$ we have
   $`\sum_{h\ne0}n_{ij}(h)^2=O(s^4/N)`$.
   For each $`i\ne j`$ we have $`n_{ij}(h)\ge0.1s^2/N`$ at
   all but $`\gamma N`$ positive lengths through $`N/200`$.
3. For each $`1\le i\le22`$ and all but $`\gamma N`$ members
   $b$ of $B$, the following holds for all but $`\delta N/2`$
   labels $z$. There are $`\Omega(p^3N^2)`$ ordered pairs
   $`x,y`$ of representatives with

```math
 x\in A_0,\quad y\text{ blank},\quad
 v=y+b,\ r=z+x-y\text{ both in }A_i,
```

where the four labels $`x,y,v,r`$ are distinct and
$`|x-y|`$ is at most $m$ and unused in $F$.

### Checking the supply

Property 1 follows by binomial concentration and a union
bound, since the expected loss at each label is at most
$`2s/10000`$. In property 2, a count at fixed $h$ has
expectation at most $`p^2(N+1)`$ and variance $`O(p^2N)`$.
Indeed each pair intersects only boundedly many pairs at
the same signed distance. Thus the expectation of the sum
of squares is $`O(s^2+s^4/N)=O(s^4/N)`$.
For $`1\le h\le N/200`$ there are at least $`0.30N`$
possible pairs in the central interval. By Chebyshev's
inequality the chance of missing the lower bound at this
length is $`O(N/s^2)=O(K^{-2})`$.

For property 3 first count pairs before sampling. For
$`z\le N/2`$ take $y$ between $`0.347N`$ and $`0.36N`$.
For $`z>N/2`$ reflect just this range of $y$ about $`N/2`$.
There are $`\Omega(N)`$ choices with $`y,y+b\in A`$, both
central and $`y\ne z`$. Fix such a $y$. Write
$`u=|y-z|\le0.36N`$. There are at least $`0.02N`$ choices
of $`x\in A`$ with $`r=x+z-y\in A`$.

- For $`u\le0.31N`$ use the intersection bound
  $`2|A|-(N+1+u)`$.
- Otherwise count pairs at distance $u$ with a central
  representative at one end. Each of the two translates of
  the central set retains at least $`0.30N`$ labels in range
  before requiring membership in $A$. The translates are
  disjoint, so together lose at most $`N+1-|A|`$ more. Even
  allowing double counting gives the assertion.

The distance $`|x-y|`$ is at most $m$. Discard collisions
and lengths used in $F$. At least $`0.01N`$ choices remain.
Thus the expected count of successful tests at $`b,z`$ is
$`\Omega(p^3N^2)`$, using $`1-23p\ge1/2`$.

For the variance, any test shares a label with $O(N)$
others. Only $`O(1)`$ share two or more **colored** labels,
since any two of $`x,v,r`$ determine the test for fixed $`b,z`$.
So the variance is $`O(p^5N^3+p^3N^2)`$. Dividing by the
square of the expectation gives $`O(1/s+N/s^3)=o(1)`$.
Thus the expected number of exceptional pairs $`b,z`$ is
$`o(N^2)`$.

Finally apply Markov's inequality to the sum of squares and
the two exception counts, taking $K$ sufficiently large in
terms of $`\gamma`$. There are only boundedly many color pairs.
This gives all three properties simultaneously.

### Building the trees within the component

We add edges one by one, always requiring that the forest
so far occurs in $C$. Only the positions in $F$ and our
additions have to occur there. We require independence over
$`F\cup H`$ to guarantee completions in the star component.

All our lists of proposed edges have endpoints in two given
colors, possibly equal, with one color possibly translated
by a fixed amount. A set of $w$ lengths costs at most

```math
 O\big(\sqrt{w/N}\ s^2\big)
```

proposals, by Cauchy–Schwarz and property 2. Indeed each length
uses at most two signed differences before translation, and
we always use different original representatives. Thus the
lengths of at most $25s$ new edges cost $`O(\sqrt c\,s^2)`$.

Suppose the conclusion of the theorem never holds at the
forests we build. From a list of acyclic additions at unused
lengths we lose at most $`O(\sqrt c\,s^2)`$ proposals to
failure in $C$. Indeed the list uses at most $2s$ labels,
and each addition on it has a completion in the star component
by the projection theorem, since $`N/10000+25s+1<N/10`$.
Fewer than $cN$ lengths can have $`cs^2/N`$ failures each.
Use the preceding bound on these, and charge at most $`cs^2`$
failures to all other lengths.

Choose a small constant $`\eta>0`$. In each color build a
connected tree missing at most $`\eta s`$ of that color. Use
only edges within the color of lengths at most $m$, always
joining different current trees. All such joins are independent
over the earlier choices since the labels are representatives
of different original trees.

While the desired tree does not exist, group the current
trees of that color into two sides each of size at least
$`\eta s/2`$. Take a largest tree alone if it is large
enough, and otherwise accumulate trees to reach this bound.
One side has at least $`0.15s`$ central labels. Every label
on the other side can reach at least $`0.10s`$ of these by
property 1, allowing for exclusions from $F$. There are
$`\Omega(\eta s^2)`$ possible joins. Taking $c$ sufficiently
small compared with $`\eta`$ leaves an available join at each
step. Keep the unused smaller trees in our forest as well.

Use the large tree of color 0 as $L$, the others as $`R_i`$.
For each required pair of trees, property 2 provides at least
$`0.1s^2/N`$ pairs per length through $`N/200`$ with at most
$`\gamma N`$ exceptions. Discarding $`\eta s`$ labels per color
destroys at most $`2\eta s^2`$ pairs. Thus at most a further
$`20\eta N`$ lengths per pair of trees can lose all choices.
For small $`\gamma,\eta`$ at least $`N/500`$ common lengths
survive.

Attach each $`R_i`$ to $L$ at a fresh length $`b_i\in B`$
satisfying property 3. By property 2 there are $`\Omega(s^2)`$
choices at such lengths before discarding labels. We lose
$`O(\eta s^2)`$ to the omitted labels, and again the bounds for
used lengths and failures leave an available join.

### Adding the auxiliary edges

For each $i$ use the lists of property 3 with $`b=b_i`$.
While more than $`\delta N`$ targets $z$ remain unserved by
$`R_i`$, the count of triples $`x,y,z`$ on their lists is at
least

```math
 \Omega(\delta N\cdot p^3N^2)=\Omega(\delta s^3).
```

Regard these as triples $`x,v,r`$, which determine $`y,z`$.
Omitted labels in any of the three colors or roles cost at
most $`3\eta s^3`$ triples. We can afford up to $`\eta s`$
previous auxiliary edges in all, excluding their leaves $y$ at
a further cost of at most $`\eta s^3`$. Remaining leaves are
blank and therefore distinct from the earlier tree vertices.
Each proposed $xy$ is an acyclic addition.

The proposals are between color 0 and a translate of color $i$.
Losing $`O(\sqrt c\,s^2)`$ proposals to new lengths already used
and failures in $C$ costs $`O(\sqrt c\,s^3)`$ triples, since
each proposal has at most $s$ choices of $r$. Take $`\eta`$
sufficiently small and then $c$ sufficiently small. There are
still $`\Omega(\delta s^3)`$ triples left. Among at most $`s^2`$
proposals, one serves $`\Omega(\delta s)`$ new targets. Add it.

Thus we need only $`O(N/s)`$ additions for all 22 trees, below
$`\eta s`$ by taking $K$ sufficiently large. We used at most
$25s$ new edges in total, within the bound of the lifting lemma.
A tree in $C$ containing them would reach the star, a contradiction.
This proves the theorem.

## Computational checks

The [width checker](../../scripts/graceful-sliding/check_width.py)
tests the [window theorem](#restricting-the-positions-of-every-length)
by enumerating partitions with $`0,N`$ identified. For each
length it measures the longest run of matching pairs in the word.
At $`N=11`$ it checks 678,568 partitions, omitting the discrete
and indiscrete partitions after contraction.

```sh
uv run scripts/graceful-sliding/check_width.py --max-length 11
```

The [completion checker][pattern] tests all one- and two-edge
prescriptions forming a forest with the longest edge at
$`N=12`$ and $`N=24`$ respectively, and samples three to five
edges. In 43,784 tests the direct check on the longest lengths
and the ranks with the specified spokes kept agree, including
seven infeasible cases. It constructs each feasible completion
by augmenting paths and checks the
[sharp examples](#the-sharp-example) through $`t=64`$.

```sh
uv run scripts/graceful-sliding/complete_pattern.py
uv run scripts/graceful-sliding/complete_pattern.py --n 36 --edges 9 33 9 34 9 35
```

[pattern]: ../../scripts/graceful-sliding/complete_pattern.py
[ref]: references.md
