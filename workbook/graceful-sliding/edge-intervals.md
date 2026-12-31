# Conditions on the edge intervals

- [Overview](#overview)
- [Nearly nested edge intervals](#nearly-nested-edge-intervals)
- [Covering the components of a prefix](#covering-the-components-of-a-prefix)
- [An overlap condition](#an-overlap-condition)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

For a sufficient condition to reach a star, look at the intervals spanned by
the edges. A tree reaches a star if no shorter interval extends more than
three positions past a longer one. The [finite
induction](#three-extra-labels-in-a-window) permits slides that exceed this
bound. For large lengths we can [relax the condition](#an-overlap-condition)
to an overlap of order $`\sqrt{d\log d}`$ for shorter length $`d`$. In fact
the [covering theorem](#covering-the-components-of-a-prefix) only asks for a
short star to start with and, for each subsequent $`m`$, an interval of length
at most $`2m-C\sqrt{m\log m}`$ meeting every tree left by the edges longer
than $`m`$. We use paths with consecutive tips to lift exchanges in seven
slides. A count of Schur triples supplies the lengths.

**Builds on** the [extension theorem](projection.md#prescribing-many-edges),
the [rank surplus](extensions.md#connectivity-from-the-rank-surplus), the
[adaptive spoke lemma](spokes.md#choosing-a-sparse-set-around-exclusions) and
the [prefix recursion](staircases.md#computing-exact-fibre-components).

## Nearly nested edge intervals

Write $`q_i=p_i+i`$ and $`I_i=[p_i,q_i]`$. Although our labels
are integers, measure an interval by the difference of its ends.
For $`i<j`$ put

```math
 b(i,j)=\max(0,p_j-p_i,q_i-q_j),\qquad
 o(i,j)=\min(q_i,q_j)-\max(p_i,p_j)=i-b(i,j).
```

Thus $`b(i,j)`$ measures how far the shorter interval sticks out,
and $`o(i,j)`$ is the overlap, negative for disjoint intervals.
Call $`\max_{i<j}b(i,j)`$ the *excess*, zero for a staircase.

**Three extra positions.** *Every tree of excess at most 3 reaches
a star, for every $`N`$.* The bound concerns the starting tree.
We will give an example where the path must exceed it.
For long edges we can [allow much larger errors](#an-overlap-condition).

### One extra position

For a position vector $`s`$ on $`[0,N-1]`$ consider the adjacent
box on $`[0,N]`$ in which $`p_i=s_i`$ or $`s_i+1`$ for $`i<N`$.
These are the boxes in the
[polynomial test](polynomials.md#signed-counts-in-adjacent-boxes).

**Staircase boxes.** *If $`s`$ is a staircase then all trees in
the box are connected by slides staying in that very box.*

In decreasing order of $`i`$, the intervals
$`[s_i,s_i+i+1]`$ shrink by one label at a time. In the current
interval, translated to $`[0,m+1]`$, suppose just one pair of
labels is identified. Let that pair be any two among
$`0,1,m,m+1`$. Initially it is the two extremes. We prove by
induction that the completions in the given box are connected.
At $`m=1`$ all are adjacent.

By reflection suppose the next step drops the right end. The
options now are $`L=\{0,m\}`$ and $`R=\{1,m+1\}`$. If the
identification misses $`m+1`$, we must use $`R`$ and keep the
old pair. Otherwise write the pair as $`x,m+1`$. Using $`L`$
leaves the pair $`0,m`$ and using $`R`$ leaves $`1,x`$, the latter
allowed only if $`x\ne1`$. All the new pairs are again among
the outer two labels at each end. Thus each choice gives a
connected family.

When both are possible we have $`x=0`$ or $`x=m`$. In the first
case take every remaining position at the larger choice. These
edges form a staircase tree on $`[1,m]`$, leaving 0 isolated.
In the second take all the smaller choices, leaving $`m`$ isolated.
Either way the same completion works for both pairs. This gives
the slide between the two families.

### Three extra labels in a window

Here is the [finite induction][nested] we will use. Take an
interval $`[0,m+3]`$ with $`m\ge10`$. Identify some labels in the
set of the first four and last four, so those eight labels form
five blocks. All other labels are singletons. On the resulting
$`m+1`$ vertices take trees with lengths 1 through $`m`$, measured
before identification.

Call a tree *nested in windows* if there are intervals

```math
 W_1\subset W_2\subset\cdots\subset W_m=[0,m+3],
 \qquad I_d\subset W_d,\qquad |W_d|=d+4.
```

Thus $`W_d`$ has length $`d+3`$.

**Lemma.** *All such trees belong to a single component under
slides in $`[0,m+3]`$. For $`m\ge11`$ that component contains a
tree with the star at 4 on $`[4,m-2]`$.*

At $`m=10`$ apply the [word
recursion](staircases.md#computing-exact-fibre-components) to the entire
interval. This works for arbitrary identifications as long as the word has
$`m+1`$ names. Indeed, before we choose length $`d`$ there are $`d+1`$ names
and just $`d`$ paths of length-$`d`$ pairs. The checker follows the resulting
component function only on choices allowed by nested windows. It sees at most
one component for each of the 1,050 partitions. The full graph splits for 145
of them.

For $`m\ge11`$ mark a first choice by $`(p,b)`$, the position of
$`e_m`$ and the end to discard, with $`b=1`$ for the left end.
Require a nonloop and require all remaining names to be represented
after the deletion. These tests are necessary since all shorter
positions lie in the smaller window. The smaller word is again of
the stated kind. The new identification involves only the outer
four at either end, and forgetting one end preserves this
property. Thus each marked family is together by induction.

Fix the star on $`[4,m-2]`$ and contract it. There remain the
six lengths $`m,m-1,\ldots,m-5`$. Their slide graph is independent
of $`m`$. A position of length $`m-i`$ has left and right offsets
$`p,3+i-p`$ from the ends, with $`0\le p\le3+i`$. The maximum
offset is 8, so a left offset of at least 4 and a right offset
of at least 5 always land in the contracted middle.

In each of the 1,050 graphs one component meets **every** required
mark. To test membership for a given mark, start the left endpoint
of the next window at $`b`$. At each of the five positions $`p`$
remaining, intersect the possible left endpoints with $`[p-3,p]`$,
then allow an increase of zero or one. The final interval of
possibilities must meet $`[1,4]`$, so the last window contains
$`[4,m-2]`$. We can now drop right ends for the remaining star
edges. All these tests are independent of $`m`$ as well.
Expanding the middle star gives the required paths and finishes
the induction.

### From windows to the whole tree

Suppose the excess is at most 3 and $`N\ge13`$. Fix the longest
three edges and put $`m=N-3`$. They give precisely the type of
word in the lemma. For every $`i`$ the hull of $`I_1,\ldots,I_i`$
has length at most $`i+3`$. Indeed, for two intervals the excess
bounds how far an end of the shorter one can go past the longer.
Thus starting at $`[0,N]`$ we can discard one end at each step,
keeping the hull of the remaining edges. The tree is nested in
windows.

By reflection take $`p_{N-1}=0`$. If $`p_{N-2}=0`$ or 1,
there is a staircase with these top three choices. Otherwise
start from the staircase with top positions

```math
 p_N=p_{N-1}=0,\qquad p_{N-2}=p_{N-3}=1,
 \qquad p_i=2\quad(i\le N-4).
```

Slide $`p_{N-2}`$ to 2. The path from 2 to $`N`$ goes through
$`N-2,1,N-1,0`$, so this works. The result still has excess
at most 3. The lemma therefore connects every starting tree
to a staircase or a neighbor of one. The
[small orders](#computational-checks) finish the proof.

### The path may need more room

On $`[0,13]`$ take

```math
 p=(6,9,6,5,3,3,1,2,4,3,2,0,0).
```

Its component among trees of excess at most 3 consists of this
tree and the two trees obtained by changing just $`p_1`$ to 7 or
just $`p_3`$ to 7. All three have excess 3, as one can
[check by single slides][boxes]. But changing $`p_1,p_5,p_{12}`$
in turn to $`7,7,1`$ gives a tree with 0 a leaf, reaching excess 4
on the way.

## Covering the components of a prefix

Write $`F_m`$ for the edges longer than $`m`$ in a given tree on
$`[0,N]`$. It is a forest with $`m+1`$ trees. An interval *covers*
a forest if it meets every one of its trees. As before the length
of an interval is the difference of its ends. Put

```math
 t_m=\sqrt{m\log m}.
```

**Covering theorem.** *There are absolute constants $`C,K`$ with
the following property. Suppose the first $`k`$ edges in order
of increasing length form a star on $`k+1`$ consecutive labels,
with $`k\ge K`$. Suppose for each $`k<m<N`$ some interval of length
at most*

```math
 2m-Ct_m
```

*covers $`F_m`$. Then the tree reaches the star at 0.*

The covering intervals need not be nested. The condition becomes
automatic as soon as the bound reaches $`N`$. One way to verify it
is to bound the hull of the first $`m`$ edges, since they connect
the trees of $`F_m`$. In a least failure we can start with **any**
tree of the first $`k`$ lengths on consecutive labels. Indeed we
can change this part to a star with the longer edges fixed, by
minimality if $`k<N`$. We require $`k<N`$ in this last assertion.

The proof uses a set of short edges that can lift an exchange
with just **two** preparatory slides and their reversals. We use
the rank surplus to compare different choices of these edges and
then pass from $`m`$ to $`m+1`$.

### Moving the end of a path

Consider a tree consisting of 22 paths from one center, disjoint
except there. Call them arms. Pair up the arms, requiring the two
tips of each pair to be consecutive labels. Use distinct lengths
in $`[2,m-1]`$ throughout. Given a set $`Z`$ of targets, require
the following property on **each** arm for each $`z\in Z`$.

- There is an edge of some length $`h`$ and a label $`r`$ on
  its tip side with $`|z-r|=h`$.

We say that such a set of arms serves $`Z`$. Consider two forests
missing length 1, both containing the arms and differing in one
other position. As in the
[two-target lift](near-stars.md#giving-the-two-ends-a-common-unit-edge), if
there is no common unit completion the intersection has three
trees. The changing joins have a common tree and two different
ends. Suppose each end contains a target.

Choose a target in each end. Protect both targets and all the
endpoints of both choices of the changing edge and of two given
unit completions. On deleting the arms from the intersection,
each remaining tree contains at most one vertex of the arms.
At most ten arms can therefore carry a protected label away from
the center. Take a pair of arms neither of which does.

On each of the two arms slide the indicated length $`h`$ to
$`\{r,z\}`$ for its target. This reattaches the tip side of
the cut, together with everything hanging from it, to a label
outside it. The two moved trees are disjoint and avoid both
targets, so the slides work in both completions. Now the tips
give a common unit edge between the ends. Use it to make the
exchange and undo the two moves. Thus seven slides suffice,
including the changes of the unit edge.

A [test of the lift](../../scripts/graceful-sliding/check_arms.py)
builds 22 paths with disjoint lengths using progressions
and blocks of consecutive labels. It checks every target on
each path, completes the forest with two singleton ends and
recomputes the tree after each slide. For $`N=65536`$ the
paths together have 21,868 edges.

### Choosing arms from representatives

Here is the density calculation underlying the construction.
We allow $`t\ge t_m`$ so that we can also handle longer
lists of exclusions.

**Arm lemma.** *For each fixed $`B`$ there are constants $`D,L`$
such that the following holds for large $`m`$. Let $`J`$ be an
interval of length at most $`2m-Dt`$. Take $`m`$ different labels
$`A\subset J`$. We can form arms on $`A`$ serving all of $`A`$
and one additional target anywhere in $`J`$, using at most
$`Lt`$ edges. We may avoid any $`Bt`$ labels as vertices and
any $`Bt`$ lengths.*

Exclusions never remove a target from the request. We will use
$`O(t)`$ exclusions, with constants depending on $`B`$. First
establish the bounds for the construction, then take $`D`$
sufficiently large for all of them. All the bounds on cost
below are independent of $`D`$. Since $`J`$ contains $`m`$
labels, we have $`Dt\le m+1`$. Thus $`t/m`$ can be required
to be as small as needed.

Choose the center and eleven disjoint pairs of consecutive tips.
Each choice is possible even after excluding $`O(t)`$ labels,
since more than half the labels of $`J`$ remain. We construct the
arms in turn. For an arm we first specify some disjoint edges
of lengths $`h`$ and a separate set of labels $`r`$. The edges
will all occur before the labels on the path from the center.
We need each target to have a match $`|z-r|=h`$.

**A single target.** Even after $`O(t)`$ exclusions we can
arrange one match with three fresh labels. Look on one side of
$`z`$ and take the set $`E`$ of distances from $`z`$ to remaining
labels of $`A`$ there. If there are $`s`$ labels of $`J`$ on this
side, then $`E\subset[1,s]`$. On at least one of the two sides

```math
 2|E|-s\ge Dt/2-O(t),
```

by summing the left side over the two sides of the target. Take $`h`$ among
the first $`Dt/10`$ members of $`E`$, outside the excluded
lengths, also avoiding $`1,m`$. We have $`h<m`$ since

```math
 h\le s-|E|+Dt/10 \le s/2-Dt/10
```

for sufficiently large $`D`$. Moreover the number of $`x`$
with $`x,x+h\in E`$ is at least

```math
 |E\cap[1,s-h]|+|E\cap[h+1,s]|-(s-h)
 \ge 2|E|-s-Dt/10 .
```

Take $`x\ne h`$. Use the labels at distances $`x,x+h`$ for the
edge and the label at distance $`h`$ for $`r`$. This is the
Schur triple $`x+h\in E`$ with both summands in $`E`$.

### Sharing the edges among targets

To handle all but $`O(t)`$ targets at once, use lengths with
many realizations. Let $`A'`$ be the labels still free at the
start of this arm. Call a length in $`[2,m-1]`$ plentiful if
it has at least $`10^6 t`$ pairs in $`A'`$. Do not use any of
the already excluded lengths.

We use the following sampling step on a group of $`n`$ labels
of $`A'`$. Suppose each target under consideration has at least
$`n/10`$ partners $`r`$ in that group giving allowed plentiful
lengths. Suppose also that $`n\ge 100t`$. Sample each label in
the group with probability $`100t/n`$ and each allowed plentiful
length with probability $`100t/m`$, independently. A given target
has at least $`n/20`$ choices with different lengths, hence the
chance of missing it is at most

```math
 \exp(-500t^2/m)\le m^{-500}.
```

We can therefore cover all these targets with at most $`800t`$
sampled labels and lengths combined, by the union bound and
the expectation of the sample size.

- Suppose no interval of length $`m`$ contains $`4m/5`$ labels
  of $`A'`$. Take the entire $`A'`$ as one group. Each of its
  labels $`z`$ has at least $`m/5-O(t)`$ possible partners
  before requiring plentifulness. Indeed labels at distance
  greater than $`m`$ lie on just one side and in an interval
  of length $`m`$. Excluded distances each cost at most two
  partners. In all there are at most $`2m\cdot10^6 t`$ ordered
  pairs at lengths failing the multiplicity test. Thus only
  $`O(t)`$ targets can fall below the threshold for sampling.
- Otherwise every length from 2 through $`m/4`$ is plentiful.
  Indeed within that interval of length $`m`$ the intersection
  of the chosen labels with their translate by $`h`$ has size
  at least $`8m/5-(m+1+h)`$. Divide $`J`$ into at most nine
  intervals of length at most $`m/4`$ and group $`A'`$ accordingly.
  Use the sampling step within each group large enough that
  the $`O(t)`$ exclusions and distances 0 and 1 leave half
  the group as partners, requiring $`n\ge100t`$ too. The groups
  skipped have $`O(t)`$ labels in total.

Take the union of the samples and choose an edge for each
sampled length, avoiding all sampled labels and the ends of
earlier chosen edges. At most $`7200t`$ labels and lengths were
sampled, and each forbidden label precludes at most two pairs
of a given length. The multiplicity bound suffices. Finish with
the single-target construction for the $`O(t)`$ remaining targets,
including the original exclusions from $`A`$ and the possible
additional target. The total cost is still $`O(t)`$.

### Joining the pieces of an arm

Order the chosen edges first and the chosen labels afterwards,
between the center and tip. We can connect successive pieces by
at most three edges, using fresh internal labels in $`A`$ and
distinct fresh lengths in $`[2,m-1]`$. Reserve all the chosen
edges and labels before doing this.

For endpoints $`x<y`$ at distance at most $`m`$, their common
neighborhood of radius $`m`$ misses at most $`m-Dt`$ labels
of $`J`$. Indeed if only one end is missed use the length
of $`J`$ and the reach of $`m`$ toward that end. If both are
missed, the common neighborhood has length at least $`m`$.
Thus we have at least $`Dt`$ candidates in $`A`$ for a two-edge
path. Exclude the midpoint, used labels and the bounded cost
per forbidden length at the two ends.

For $`y-x>m`$, exclude used labels, the midpoint and every
label giving a forbidden distance to either end, with $`1,m`$
also forbidden. Take the last remaining $`u\in A`$ in
$`(x,x+m]`$. It exists since every subinterval of $`J`$ of
$`m`$ labels contains at least $`Dt-1`$ members of $`A`$.
If $`y-u\le m`$ use just $`u`$. Otherwise there are still
$`Dt-O(t)`$ choices $`v`$ in $`(u,u+m]`$ after the same exclusions.
They are past $`x+m`$, hence within $`m`$ of $`y`$. Avoid
forbidden distances to $`u`$ and the three possible equalities
between the lengths on $`x,u,v,y`$. This gives the connection.

There are $`O(t)`$ pieces and a fixed number of arms. At the
start of each arm the previous cost is part of the exclusions,
so the constants in the bounds may increase a fixed number of
times. This finishes the arm lemma.

### Comparing consecutive prefixes

Return to the covering theorem. We will use
the [rank estimates for prescriptions](projection.md#prescribing-many-edges).
Write $`F_m`$ for its original edges longer than $`m`$. Call a
short prescription a set of edges of distinct lengths in
$`[2,m]`$, independent over $`F_m`$.

**Rank observation.** Suppose $`h=\min(m,N+1-m)`$ is sufficiently
large. We may make up to $`h/4`$ short prescriptions. Then the
completions exist, and their projections omitting length 1
are connected as forests by exchanges of unprescribed lengths.

Indeed if $`b\le h/4`$ edges are prescribed, any single remaining
length had rank at least $`h/3`$ before contracting them, by the
one-length estimate with no prescriptions. For a set $`I`$ of
two or more remaining lengths excluding 1, the two-length
estimate gives rank after contraction at least

```math
 \min(m-b,\,|I|+N+1-m-b,\,|I|+\lceil m/2\rceil-b)
 \ \ge\ |I|+1.
```

Apply [connectivity from the rank
surplus](extensions.md#connectivity-from-the-rank-surplus) and put back any
unit edge joining the two trees. A prescription containing arms serving a set
of targets gives a **single global slide component** provided every tree of
$`F_m`$ has a target. Indeed this ensures a target in each end of every lock
encountered. Only the prescribed lengths used for lifting need to move
temporarily.

Set $`q=N-\lfloor N^{3/4}\rfloor`$. Replace $`k`$ by
$`\min(k,q)`$ if necessary. The shorter star remains, and
every newly required covering bound holds on $`[0,N]`$.
We can take $`K`$ large enough to allow this small reduction.
For $`k<m\le q`$ choose a covering interval $`J_m`$ as in
the theorem. Take one target per tree of $`F_m`$ within it.
Removing one of these targets leaves $`m`$ representatives
of the trees of $`F_{m-1}`$, since $`e_m`$ joins two trees.

Use the arm lemma on these representatives with no exclusions.
The resulting prescription $`S_m`$ is independent over
$`F_{m-1}`$, since its vertices belong to different trees.
Its lengths are at most $`m-1`$. Over $`F_m`$ it determines
a single global component by the rank observation and the lift.
Indeed $`t_m=o(\min(m,N+1-m))`$ throughout this range.

For $`k<m<q`$ both $`S_m`$ and $`S_{m+1}`$ are short
prescriptions over $`F_m`$. Make a third choice by the arm
lemma on $`J_m`$, excluding the lengths of both and all
representatives in trees of $`F_m`$ hit by either. This costs
at most $`Bt_m`$ for an absolute $`B`$ from the first application
of the lemma. Take $`C`$ to suffice for both applications.
The third choice works together with either of the first two
over $`F_m`$, since they use disjoint lengths and disjoint
trees. Use the rank observation twice to obtain the two
common completions. Both contain the third choice and so are
connected. This proves equality of the components for
$`m,m+1`$. In particular the comparison does not require
an intersection between $`J_m`$ and $`J_{m+1}`$.

### Starting and finishing with spokes

At $`m=k`$, fix a set from the
[adaptive spoke lemma](spokes.md#choosing-a-sparse-set-around-exclusions)
on the given star. Take the interval in local coordinates
$`[0,k]`$ with the center at 0. It meets every tree of
$`F_k`$ exactly once. If $`k<q`$, avoid the lengths of
$`S_{k+1}`$ and all leaf labels representing trees touched
by $`S_{k+1}`$. These cost just $`O(t_k)`$ exclusions.
The prescriptions together are independent since each
spoke adds a fresh leaf. They have a common completion
over $`F_k`$ by the rank observation, since even the cost
$`O(\sqrt k\,(\log k)^{13})`$ is $`o(\min(k,N+1-k))`$.
The lift with the adaptive set works throughout for targets
on $`[0,k]`$. Thus the comparison starts in the component
of the given tree.

We have reached a prescription over $`F_q`$, using $`S_q`$
if $`k<q`$ and the initial adaptive set otherwise. Finally
take an adaptive set of spokes at global 0 on $`[0,N]`$,
avoiding all lengths above $`q`$, all lengths of this
prescription, and as leaves all endpoints in it or $`F_q`$.
The number of exclusions is $`O(N^{3/4})=o(N/\log N)`$.
The new spokes just add leaves. The rank observation again
gives a common completion over $`F_q`$. Now the adaptive set
at 0 alone gives the star, proving the covering theorem.

## An overlap condition

Here is a consequence in terms of the original edge intervals
alone. For an absolute integer $`K`$ sufficiently large, set

```math
 G(x)=
 \begin{cases}
 x & (1\le x\le K), \\[2pt]
 \sqrt{Kx\log x/\log K} & (x>K).
 \end{cases}
```

Both $`G(x)`$ and $`x-G(x)`$ are nondecreasing by differentiation.

**Overlap theorem.** *A gracefully labeled tree reaches a star if*

```math
 o(i,j)\ge G(i)-3\qquad(1\le i<j\le N).
```

Here $`o(i,j)=\min(q_i,q_j)-\max(p_i,p_j)`$. For $`i\le K`$
the shorter interval can extend up to three positions beyond
the longer. For large $`i`$ the required overlap is only of
order $`\sqrt{i\log i}`$. No minimality hypothesis is needed.

For each $`m`$, the hull of $`I_1,\ldots,I_m`$ has length
at most $`2m-G(m)+3`$. Indeed the hull of any two of these
intervals has length at most the longer length plus their
excess. Apply monotonicity of $`x-G(x)`$. For $`m>K`$ the
bound suffices for the [covering theorem](#covering-the-components-of-a-prefix)
by choosing $`K`$ large enough that $`\sqrt{K/\log K}>C+1`$.

If $`N<K+3`$, all pairs have excess at most 3 for $`N\le K+1`$.
More generally for $`N\le K+2`$, a shorter length above $`K`$
has only $`N-1`$ as a possibility and the other length must
be $`N`$, giving excess zero. The
[three extra positions theorem](#nearly-nested-edge-intervals)
suffices. Now take $`N\ge K+3`$, with $`K`$ an integer.

Write $`[L,R]`$ for the hull of the first $`K`$ edge intervals
and $`[A,B]`$ for the intersection of $`I_j`$ with $`j\ge K`$.
Then

```math
 R-L\le K+3,\qquad B-A\ge K-3,\qquad
 A-L\le3,\qquad R-B\le3.
```

The second bound follows by comparing the intervals determining
the two extremes of the intersection. The last two follow by
comparing a shorter interval with a longer one.
There is a window
$`W=[a,a+K+3]`$ containing $`[L,R]`$ with every longer edge
meeting $`W`$ only in its outer four positions at either end.
Indeed choose an integer

```math
 \max(0,R-K-3,A-3)\le a\le\min(N-K-3,L,B-K).
```

The four bounds above and $`A\le N-K`$, $`B\ge K`$ verify
the inequalities. Thus the identifications on $`W`$ have
exactly the form of the
[window lemma](#three-extra-labels-in-a-window). For $`i\le K`$
the hull of the first $`i`$ intervals has length at most $`i+3`$.
So we can successively discard ends of $`W`$, and the original
completion is nested in windows.

Use the lemma to obtain a star on $`[a+4,a+K-2]`$ with center
$`a+4`$. The paths lift with $`F_K`$ fixed, since the word
records all the identifications. For $`K-6<m\le K`$,
the new first $`m`$ edges still lie in $`W`$, which suffices
for the covering bound. For $`m>K`$ the forests $`F_m`$ have
not changed. Apply the covering theorem starting from the
star with $`k=K-6`$. This proves the overlap theorem.

## Computational checks

### Checking nearly nested intervals

The [window induction checker][nested] generates restricted growth strings on
eight letters with five distinct symbols. In the base calculation it uses the
[same recursion][prefixlib] as the [prefix
program](computation.md#computational-evidence). The unit and all longer
lengths may move anywhere in the thirteen-step interval. At each choice in a
nested input discard either endpoint only if all names are still represented.
When the classifier is constant, include the value immediately, even if a
nested continuation might fail to exist. This can only enlarge the set being
checked.

The second calculation enumerates the outer positions on
$`[0,14]`$ with $`[4,9]`$ contracted, as in the
[lemma](#three-extra-labels-in-a-window). It uses all six outer
lengths at once and marks the connected components by the possible
first choices. Across the 1,050 partitions there are 2,925,500
outer trees. Both versions give the same results.

```sh
cd scripts/graceful-sliding
clang++ -std=c++20 -O3 check_nested.cpp -o /tmp/nested
/tmp/nested
/tmp/nested --compact
```

[boxes]: ../../scripts/graceful-sliding/check_boxes.py
[nested]: ../../scripts/graceful-sliding/check_nested.cpp
[prefixlib]: ../../scripts/graceful-sliding/prefix_search.hpp
