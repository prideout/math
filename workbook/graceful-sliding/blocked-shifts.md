# Shifts toward the middle

- [Overview](#overview)
- [Shifting towards the middle](#shifting-towards-the-middle)
- [How many marks can survive a shift?](#how-many-marks-can-survive-a-shift)
- [At most two classes](#at-most-two-classes)
- [Two simultaneous periods](#two-simultaneous-periods)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

In a smallest failure, an available interval of $`m+1`$ labels with
$`m\le N-2`$ can be [shifted one place](#shifting-towards-the-middle) toward
the middle, or can grow, if $`m+1\ge6\lfloor(N-m-1)/m\rfloor+28`$.

In a failed shift toward the middle the repeated pairs must generate [exactly
two classes](#at-most-two-classes) even with [many long edges
fixed](#keeping-the-blocked-tree-fixed). If a translation within the tree
blocking the shift crosses a nonperiod, a second tree must contain a whole
subtree of [simultaneous periods](#two-simultaneous-periods).

A [separate count](#how-close-to-an-end-can-a-shift-fail) lets us shift an
interval toward the middle from within $`(1-\epsilon)m^2`$ positions of an end
for all sufficiently large $`m`$.

**Builds on** [available intervals and the interval
lemma](growing-intervals.md#growing-an-interval), [exchanges of the repeated
pair](growing-intervals.md#moving-the-repeated-pair), the [reverse order
lemma](growing-intervals.md#making-the-changes-in-reverse-order), the [value
of a forest](omissions.md#changing-one-prescription) and the [omission
theorem](omissions.md#leaving-out-long-lengths).

## Shifting towards the middle

Here is a result for much shorter intervals. As before, assume
$`N`$ is the least failure and set $`c=m+1`$, $`L=N-c`$.
For $`m\le N-2`$ suppose

```math
 c\ge 6\left\lfloor\frac{N-c}{c-1}\right\rfloor+28.
```

**Shift theorem.** *An available interval $`[a,a+m]`$ with
$`a\le L-a+1`$ can be shifted one place to the right, or we
can grow to size $`m+1`$. The reflected statement holds too.*

In particular the condition holds for sufficiently large $`N`$ and
$`m\ge 3\sqrt N`$. We can bring a short tree of this size to
the middle of the label set, or grow it. To grow by the earlier
sweep one must also move **away** from the middle when the fixed
edge of length $`c`$ is far out on one side.

We first strengthen the interval lemma. This lets us interchange
two lengths, holding an outside branch temporarily by the unit
edge. The proof of the shift theorem then counts how many such
branches a failure would require.

### A unit edge on a prescribed cycle

On $`[0,n]`$, with $`9\le n<N`$, let $`h,k`$ be two chords and
$`g=\{i,i+1\}`$ with $`4\le i<i+1\le n-4`$. Suppose the three
pairs are distinct, no one vertex belongs to all three, and
$`h,k`$ are not the exceptional pair of the interval lemma.

**Unit lemma.** *The selected components for $`h,k`$ have a
common completion in which the unit edge is $`g`$, and this edge
lies on the unique cycle when both chords are present.*

Equivalently, with the chords and unit edge removed, the three
pairs give a triangle on the three remaining trees. We describe
three ways to reduce the interval at the right. Each keeps $`g`$
inside the remaining interval. Use one only when the projected
chords are nonloops and the smaller unit test passes.

1. Fold off $`n`$ by $`\{1,n\}`$, projecting $`n`$ to 1.
2. Fold off the last two labels by $`\{0,n-1\},\{2,n\}`$,
   projecting $`n-1,n`$ to $`0,2`$.
3. For chords on $`\{1,2,n\}`$ only, fold off the last three
   labels by $`\{0,n-1\},\{0,n-2\},\{3,n\}`$.

All three give the cycle assertion by contraction. We must
verify membership in the selected components for each chord.
All folds used below leave intervals of length at least 8.

For the first fold, if the chord misses $`n`$ this is clipping.
If it meets $`n`$, take a common completion on $`[0,n-1]`$ of
the projected chord and $`\{0,n-1\}`$. The interval lemma gives
one. Slide length $`n-1`$ to $`\{0,n-1\}`$, making $`n`$ a leaf
on its chord. This proves membership, since the smaller selected
component is connected. Folding at the left works by reflection.

We can also change between two consecutive intervals of equal
length when their two unshared endpoints represent the same
vertex and all other vertices are distinct. If the shared vertex
of the quotient lies on the chord, take a graceful tree on the
overlap, using the leaf rule. Otherwise clip the unshared
endpoint and slide its edge from the attachment on one side to
the attachment on the other, keeping a selected completion on the
overlap. This joins the two selected families.

For the second fold, use the first rule at the left and then
at the right. This gives the required two edges, with remaining
interval $`[1,n-1]`$. Change to $`[0,n-2]`$ by the preceding
observation since 0 and $`n-1`$ represent the same vertex.

For the third fold, start with the proposed edges and a selected
completion on $`[0,n-3]`$. Change to $`[1,n-2]`$ since 0 and
$`n-2`$ are identified. Now slide $`\{0,n-2\}`$ to
$`\{1,n-1\}`$, reattaching the pair $`\{0,n-1\}`$. Neither
of these labels is on the chord. Change to $`[2,n-1]`$ since
1 and $`n-1`$ are identified. This is the result of first folds
at the left, left and right, so belongs to the selected family.

**Induction.** The [interval checker][intervals] starts at $`n=8`$,
recording all unordered pairs of chords and all unit positions
with the desired common completion. It then uses only the first
two folds and their reflections through $`n=13`$, retaining even
certificates with the unit edge near the boundary. The numbers
of required cases for $`n=9,\ldots,13`$ are
889, 2,716, 5,967, 11,260 and 19,360. All pass.

For $`n\ge14`$, reflect so there are at least seven labels after
$`i+1`$. The folds preserve the margins and cannot create a new
incidence with $`g`$. If the first fold fails there are three
possibilities.

- One chord is $`\{1,n\}`$. The second fold sends it to
  $`\{1,2\}`$. Failure of this fold requires the other chord to
  be $`\{1,2\}`$ or $`\{2,n\}`$, since $`\{0,n-1\}`$ was excluded.
- The chords become equal. They had the form $`\{1,x\},\{n,x\}`$.
  The second fold works unless $`x=2`$.
- Their images are the smaller exceptional pair. One chord is
  $`\{0,n-2\}`$, the other $`\{1,n-1\}`$ or $`\{n,n-1\}`$.
  The second fold works.

In the outstanding cases the two chords are on $`\{1,2,n\}`$,
and the third fold works. This proves the unit lemma.

### Exposing an edge off the path

Use the interval $`W=[a,a+c]`$ and its admissible prefixes.
Call a length *exposed* in a prefix when its edge is on the path
of the repeated pair. Suppose length $`d`$ is exposed. Remove
its edge to get one tree at each root in $`W`$. Let $`h`$ be the
old join of roots. Positions of length $`d`$ between different
trees already give exchanges. We now use one **within** a tree.

Suppose $`x,y`$ are at distance $`d`$ in the tree of $`w`$, and
length $`f`$ is on the path between them. Cut $`e_f`$, calling
the part away from $`w`$ the branch $`V`$, say with $`x\in V`$.
Take another pair of length $`f`$ between different original roots.

- If the pair meets $`V`$, reattach the branch by that pair,
  keeping the original short completion. Now exchange $`e_d`$ to
  $`xy`$. The new repeated pair joins $`w`$ to the new root of
  $`V`$, and $`f`$ is exposed.
- Otherwise call its root pair $`k`$. Suppose $`x`$ has a unit
  neighbor outside $`V`$ with root $`s`$, and $`h,k,g=\{w,s\}`$
  satisfy the unit lemma in $`W`$. Use the common completion.
  Slide the unit edge from $`g`$ to the pair from $`x`$ to that
  neighbor. Slide $`e_f`$ to the new pair giving $`k`$, then
  $`e_d`$ to $`xy`$, then the unit edge back to $`g`$.

To check the four slides, contract the three short trees of the
unit lemma and the rooted prefix trees, keeping $`V`$ separate.
The first slide replaces the side $`g`$ of the triangle by a
two-edge path via $`V`$. After the second, $`h,k`$ form a tree
and $`V`$ hangs by the unit edge alone. The third restores the
two-edge path, now with $`k`$ in place of $`h`$. The fourth
restores the short completion with chord $`k`$, as required.

For a fixed $`W`$ use the original exchanges and both these moves.
The marks generated by all attainable repeated pairs are still
invariant. In the first move all labels changing roots go between
the two new repeated roots. In the second, after the swap,
removing the new $`f`$-edge gives exactly the same rooted partition
as removing the old $`d`$-edge before the swap. Consequently every
length ever exposed is still a period of the marks.

### Counting translated intervals

Write $`b=L-a`$. Suppose we can neither grow nor discard $`a`$.
Let $`\chi`$ be the word of marks, so $`\chi(a)`$ occurs only once
in $`W`$. Write $`d`$ for the least length ever exposed. We have
$`d>c`$ since exposing $`c`$ would give growth.

Suppose $`d\le\max(a,b)`$. We have a full copy $`J=[v,v+c]`$ of
the marks on $`W`$, with $`|v-a|=d`$, and the mark $`\chi(a)`$
occurs again **after** $`J`$.

- For $`d\le a`$ use $`v=a-d`$.
- Otherwise $`a<d\le b`$. Use $`v=a+d`$. The initial repeated
  path has two distinct end lengths, each at most $`b+c`$.
  One is $`e>d`$. Thus $`\chi(a+e)=\chi(a)`$, which forces
  $`a+e>v+c`$ by uniqueness in the copy.

Fix a prefix exposing $`d`$ and form the word $`R`$ of roots
after removing its edge. Choose any available join $`h`$ for
$`d`$ by the original exchange, avoiding the exceptional chords
if possible. In coordinates on $`W`$ starting at 0, these are
$`\{0,c-1\},\{1,c\}`$. The first is impossible since it would
let us discard $`a`$. If we have to use the second, it is the
only join of distinct roots for $`d`$. In that case also use the
word $`R'`$ obtained from $`R`$ by identifying both exceptional
pairs. It has period $`d`$ and agrees on corresponding positions
of $`W,J`$.

Consider periods of $`\chi`$ and, if needed, $`R'`$ that occur
as lengths of prefix edges meeting $`[v+4,v+c-4]`$. For **each**
word there are at most

```math
 D+2,\qquad D=\left\lfloor\frac{N-c}{c-1}\right\rfloor
```

such periods. Indeed, full copies of the respective word on $`J`$
have starts spaced by at least $`c-1`$, by the unique first mark
for $`\chi`$, or because the first $`c-1`$ symbols are distinct
for $`R'`$. A period fitting a full translate in either direction
translates the leftmost copy to another full copy on its right.
This accounts for at most $`D`$ lengths.

Among the remaining periods, at most one can give a partial
translation to the right. For $`\chi`$, two would put the initial
mark twice in a segment of length at most $`c`$ at the right end,
the earlier copy still requiring distinctness from that mark
at the later position. For $`R'`$, both translations would map
different positions of $`[v+4,v+c-1]`$ to $`N`$, impossible.
For a partial translation to the left the $`R'`$ argument uses
$`[v+1,v+c-4]`$ and 0. For $`\chi`$, suppose two such periods
are $`v<p<q\le v+c-4`$. Their difference is a period on
$`[p,N]`$, by subtracting $`p`$ and adding $`q`$. The later
occurrence of $`\chi(a)`$ after $`J`$ then gives this mark
in $`[p,q-1]`$, impossible. This proves the count.

### Three consecutive positions

Each of the counted lengths touches at most one of the central
$`c-7`$ labels of $`J`$ by its prefix edge. Also exclude the two
positions corresponding to the ends of $`h`$. Since
$`\lfloor(c-7)/3\rfloor>2(D+2)+2`$, there are three consecutive
unexcluded labels. Each belongs to the tree of its corresponding
root in $`W`$. Otherwise exchange length $`d`$ to that label and
its corresponding root. The first edge towards its old root would
be exposed, so its length was counted.

Let $`x`$ be the middle label, $`w`$ its corresponding root.
The first edge from $`x`$ to $`w`$, say of length $`f`$, has
uncounted length. In particular it is not a period of $`\chi`$.
There is a pair of length $`f`$ joining roots of different marks.
If its join $`k`$ is exceptional opposite $`h`$, use instead
any pair violating period $`f`$ of $`R'`$. This exists since
$`f`$ was uncounted. Its join is neither exceptional chord.
Thus in all cases we have a join $`k\ne h`$ compatible with $`h`$.

Apply the move off the path with $`y=w`$. If the new pair misses
$`V`$, take for $`s`$ either neighboring root of $`w`$, choosing
$`\{w,s\}\ne k`$. The neighbors of $`x`$ have precisely these
roots, and all three roots avoid $`h`$, so the unit lemma applies.
Either move exposes $`f`$, a contradiction.

Hence $`d>\max(a,b)`$. In the offset notation of the growth
theorem this gives $`t<\min(a,b)+c`$. The argument immediately
after that bound gives $`t<a`$ and $`b\le s<t`$. Thus failure
requires $`a\ge b+2`$, proving the shift theorem.

## How many marks can survive a shift?

There is a restriction on the [shift problem](#shifting-towards-the-middle)
which does not depend on $`N`$. Take $`W=[a,a+c]`$ with $`c=m+1`$,
$`b=N-a-c`$. Assume as before that $`N`$ is the least failure
and $`[a,a+m]`$ is available. Allow the ordinary exchanges and
the changes of prefix proved below, keeping $`W`$ fixed.

**Bounded marks theorem.** *For all sufficiently large $`m`$,
if $`a\le b+1`$ and we cannot grow or discard $`a`$, the number of
classes on $`W`$ generated by the attainable repeated pairs is
bounded by an absolute constant.*

In particular almost all of the initial $`m+1`$ components must be
identified in forming the word of marks. The result still permits
just two classes, one of them the isolated left endpoint on $`W`$.

The proof counts several translates of $`W`$ **at once**. We
first extend the lift to a neighborhood with representatives of
many different rooted trees, even if all their roots are close
to an endpoint. We then keep track of all lengths reached by
paths of certain changes, including lengths we have yet to expose.

### Using a short distance or a root near the boundary

Use the notation of the [distant
lift](growing-intervals.md#reaching-a-distant-component). Here we start with
only boundedly many unavailable spokes, including those carrying protected
labels. Say at most 100. Suppose we have one or two targets $`x`$, each with
at least $`C_0`$ different rooted trees represented among the labels within
distance $`m/4`$ of $`x`$. With an absolute $`C_0`$ large enough we can again
arrange for each target to carry a local label. In counting the trees we may
ignore a bounded number of split trees by increasing $`C_0`$.

For each target choose a label $`z`$ at distance $`j`$ in a tree
with an available spoke $`t`$. We want to put $`t`$ behind $`e_j`$
and then slide $`e_j`$ to $`\{x,z\}`$ as before. Fix $`K=1000`$
and a sufficiently large absolute constant $`J`$. Require

```math
 J\le j\le m/4,\qquad J\le t\le m-J .
```

Reserve $`j`$ and the indices $`2^i t`$, $`0\le i\le K`$,
ignoring indices above $`m`$. Make all reservations avoid the
unavailable spokes and the other target's reservations. This
costs only boundedly many choices. At most two labels are at
any given distance from $`x`$.

If $`j=2^i t`$ for one of those indices, just grow from $`t`$
to $`j`$ by doubling. Otherwise use the previous construction
with parameters chosen as follows.

- For $`t>3m/4`$ take $`X=t`$, omitting the growth from $`t`$.
  Otherwise choose $`0.82m\le X\le0.86m`$.
- Choose $`2\le p\le\min(j,m-X)/100`$. Reserve $`X,X+p`$
  and $`2^i p,2^i(j+p)`$ through $`i=K`$. As before ignore
  indices above $`m`$. We can make the reservations distinct
  apart from the specified coincidence $`X=t`$. Choose the
  variable $`X`$ first, then avoid finitely many equations in
  $`p`$. The expressions involving $`p`$ are pairwise distinct
  as functions of $`p`$. The lower bound on $`J`$ can take
  account of all these exclusions.

We need up to six growths from $`s`$ to $`H`$, namely from
$`p`$ to $`j`$, and from $`j+p,t`$ to $`X`$, for each target.
In each $`s\le0.95H`$. Here are details to handle very small
$`s`$. Put $`\eta=2^{-2K}`$. If $`s<\eta H`$ first double
through $`2^K s`$. Continue doubling to reach $`\eta H`$.
If blocked at $`u`$, use two steps

```math
 u\longrightarrow u+2^i s\longrightarrow 2(u+2^i s)
 \qquad (0\le i<K).
```

All the increments are available within the branch. We can avoid
the exclusions in $`(u,4u]`$. Indeed each reserved list of powers
contributes at most two there, each earlier preliminary growth
at most six since it doubles at least every two steps, and the
at most 100 original exclusions and the individual reservations
still leave the total below $`K/2`$. Each excluded index rules
out at most two choices. We finish below $`4\eta H`$.

Do all these preliminary growths first. Finish by the branch lemma
in increasing order of $`H`$, working on scale $`H`$. At most
$`O(1+\log H)`$ excluded or previously used indices lie on that
scale, even from the preliminary stages for larger targets.
Here $`J`$ is chosen large enough for the branch lemma at every
scale used. As in the original lift we can meet at the prescribed
final root and continue from a branch already attached at 0.
Now the same slides of $`e_j,e_X`$ work, with just the final
attachment at $`e_j`$ needed in the direct doubling case.
This proves the extended lift.

### Changing only edges within rooted trees

Start with any exposed length $`d`$, and remove its edge to get
the forest $`R`$ with one tree at each label of $`W`$. Let $`h`$
be the old join. Call an outside label *usable* if at least
$`C_0+2`$ distinct trees of $`R`$ are represented within
distance $`m/4`$ of it. Labels of $`W`$ are always usable.

Starting from $`d`$, use the search of the
[path lemma](growing-intervals.md#a-path-to-the-next-length) with the following
restriction. Use a pair to reach the edges on its path only when
its endpoints are usable and in the **same** tree of $`R`$.

**Change of join.** *For any reached length $`f`$ we may use
any position joining two distinct roots in $`R`$ to give a new
join $`k\ne h`$. We finish with $`f`$ exposed, and deleting its
new position recovers exactly the old rooted partition.*

The case $`f=d`$ is the ordinary exchange. For the rest use a
shortest path to $`f`$, with positions $`f_i`$ as in the
[reverse order lemma](growing-intervals.md#making-the-changes-in-reverse-order).
Here $`d_l=f`$ and $`f_l`$ gives $`k`$. Every subset of the
replacements of $`e_{d_{i+1}}`$ by $`f_i`$ for $`i<l`$
preserves each rooted tree's label set. Indeed these are internal
replacements and in decreasing order their paths stay intact.

Choose the short positions of lengths $`2,\ldots,m`$ making a tree on $`W`$
together with $`h,k`$, using all but a bounded number of spokes. The [nearby
swap](growing-intervals.md#swapping-with-a-nearby-branch) gives these
positions except for the two exceptional chords.

For the exception take a position of length $`m`$ giving a third join $`z`$ in
$`R`$, as in the [ordinary
exchange](growing-intervals.md#moving-the-repeated-pair). To choose the
lengths $`2,\ldots,m-1`$, identify local $`c`$ with 1 by one chord. On
$`[0,m]`$ the remaining two chords are now $`\{0,m\}`$ and the image of $`z`$.
They are distinct nonloops and cannot be exceptional there. The nearby swap
gives the desired short positions on this smaller interval.

In this exceptional construction we can still enter and leave the selected
completions. At either end of the path allow the extra position $`z`$ for
length $`m`$. The rank proof in the [choice of
completions](growing-intervals.md#which-completions-are-selected) continues to
hold. Use the common fixed spokes avoiding the chord endpoints and those of
$`z`$, and leave length $`m`$ free. Its rank can only increase. The paths lift
just as there, since the prefix trees are fixed at this stage and the extra
position acts as a join between roots. Compare with any ordinary completion
within a bounded number of changes of the star.

Make the changes $`e_{d_i}\to f_i`$ in descending order of $`i`$,
omitting the unit edge. To check an intermediate state or a
change, first leave out the positions realizing $`h,k`$ and
all short positions. In an intermediate state the remaining forest
is one of the rooted forests above with one edge missing. When
also deleting the edge to be changed there are at most two edges
missing. In fact they can always be taken to be among the
$`f_i`$ for $`i<l`$. For a change at $`0<i<l`$, make all the
internal replacements with indices at least $`i-1`$, then delete
$`f_{i-1},f_i`$. At $`i=l,0`$ delete just $`f_{l-1}`$
or $`f_0`$, respectively, from the corresponding forest.

Restoring the joins on the roots cannot give a cycle since their
images form a forest even before the splitting of the trees.
Thus the states have two components and the changes have three.
Every component missing $`W`$ contains a usable endpoint of one
of the deleted internal positions. At most two rooted trees have
split. For each change, exclude their roots and the ordinary
bounded list of spokes carrying exceptional short edges, the
two joins, the changing positions, the targets or the two unit
completions. This costs fewer than 100 spokes. All remaining
spokes still carry exactly their original sets of labels. Use the
extended lift for each end missing $`W`$ and the ordinary lift
for the change, undoing the preparations each time. This proves
the change of join, with no bound on the number of internal
replacements.

### Counting copies simultaneously

Assume the shift and growth both fail. Let $`S`$ consist of **all** lengths
reached by these restricted searches, over every prefix attainable with $`W`$
fixed and every exposed starting edge. It includes all exposed lengths. Let
$`\chi`$ be the word of marks in the [reachability
question](growing-intervals.md#the-remaining-reachability-question). The marks
are invariant. In the new change of join the two rooted partitions are
identical once the exposed edges at the two ends are removed.

All lengths of $`S`$ are periods of $`\chi`$. For a search
reaching a length $`f`$, any pair at this length between
different roots either gives the old chord or gives an attainable
chord by the change of join. Thus its marks agree. In particular
$`c\notin S`$, since the first mark on $`W`$ occurs there only
once.

Form a graph $`D`$ using the **initial** prefix positions of
the lengths in $`S`$, with the labels of $`W`$ identified. Two
observations will be useful.

1. Every later position of a length in $`S`$ has its ends
   connected in $`D`$. Induct on the changes. In an ordinary
   exchange, the path after identifying $`W`$ through the new
   position consists of exposed edges, so the other edges of
   that path belong to $`S`$ and were already present. In a
   change of join each internal replacement is spanned by its
   original path, all of whose lengths were reached in the
   search. For the final join use its new exposed path again.
2. Fix a search reaching $`f`$. For any length-$`f`$ pair
   with usable ends in the same tree of $`R`$, its ends are
   connected in $`D`$. Indeed all lengths on its path in $`R`$
   lie in $`S`$. The same holds for a pair between distinct
   roots different from the old join by the preceding observation.
   So the only possible exceptions among pairs with usable ends
   have the mark of that one join.

Suppose the number of marks on $`W`$ exceeds $`5(C_0+20)`$.
Take a subinterval of length at most $`m/4`$ on $`W`$ with
at least $`C_0+15`$ different marks, by dividing into five
parts. Choose ten indices of different marks there. In **every**
full copy of the word on $`W`$, those ten positions are usable
in every search. Distinct marks require distinct rooted trees.

We show that no exposed length $`d`$ satisfies
$`d\le\max(a,b)`$. Otherwise there is a copy of the word on
$`W`$ disjoint from $`W`$ with a later occurrence of the first
mark, as in the
[translated interval count](#counting-translated-intervals).
Take the least exposed length for that argument. Write $`v`$
for the start of the leftmost full copy. All full copies are
disjoint by uniqueness of the first mark within a copy.

Let $`Q`$ consist of the lengths $`f\in S`$ with
$`v+c+f\le N`$. There is at least one, since a full translate
was possible. For each $`f\in Q`$ we have a copy starting at
$`v+f`$. At least nine of our ten pairs of corresponding
positions in the copies at $`v,v+f`$ have their ends connected
in $`D`$, by observation 2. Thus outside $`W`$ each of these
ends requires an incident initial edge of a length in $`S`$.

Consider all copies except the rightmost. Only the lengths in
$`Q`$ and at most one more can have an edge meeting any of
these copies. Indeed at most one period has $`v\le N-f<v+c`$,
by the partial translate argument on the right. If $`N-f<v`$,
a pair meeting a copy could only have its upper endpoint there.
A later full copy would then translate left by $`f`$ into a full
copy starting before $`v`$, impossible.

Put $`q=|Q|`$. For $`q\ge2`$ at least $`q-1`$ of our $`q+1`$
copies are neither $`W`$ nor the rightmost. This requires

```math
 9(q-1)\le 2(q+1),
```

a contradiction. For $`q=1`$ the leftmost copy alone would
require nine incident labels unless it is $`W`$ itself. In
that case the copy with a later occurrence of the first mark
is the translate by the least exposed length. Even if this
copy is rightmost, at most one additional period can meet it
by partial translation to the left, by the same
[count](#counting-translated-intervals). Nine incident labels
still cannot be covered by three edges.

This proves the claimed exclusion of $`d`$. The [sweep
argument](growing-intervals.md#sweeping-to-a-specified-position) now gives
$`b\le s<t<a`$ for the two largest exposed offsets, impossible for
$`a\le b+1`$. This proves the bounded marks theorem.

### How close to an end can a shift fail?

There is a complementary count with **no** hypothesis on the
number of marks. Write $`u=\min(a,b)`$ and $`M=\max(a,b)`$.
As above, $`N`$ is the least failure and $`m`$ is sufficiently
large. Use the same moves and the same set $`S`$.

**Shift near an end.** *If we cannot grow or discard $`a`$
and some exposed length is at most $`M`$, put
$`q=|S\cap[1,M]|`$. Then, for an absolute $`K`$,*

```math
 \max(1,q-1)(c-K)
 \le q+1+\left\lceil\frac{u}{c+1}\right\rceil .
```

In particular, if $`a\le b+1`$, a failed shift requires

```math
 a>(c+1)(c-K-4).
```

Indeed in this orientation some exposed length must be at most $`M`$, by the
[sweep argument](growing-intervals.md#sweeping-to-a-specified-position). For
any fixed $`\epsilon>0`$ we can thus shift toward the middle or grow whenever
$`a\le(1-\epsilon)m^2`$, independently of $`N`$.

For each $`f\in S\cap[1,M]`$, take the translate $`W-f`$ if
$`f\le a`$, and $`W+f`$ otherwise.
All $`q`$ translated intervals are disjoint copies of the word
of marks on $`W`$. We claim that in **each** such copy all but
a bounded number of labels are in the component of $`W`$ in
$`D`$.

Use the particular search that reached $`f`$, with its own
rooted trees and old join $`h`$. For a pair of corresponding
labels in $`W`$ and its translate, different roots already
give the connection by observation 1 and the change of join,
except possibly at the two indices on $`h`$. For equal roots,
divide the translate into five consecutive parts as equal as
possible. In a part representing at least $`C_0+2`$ different
trees every label is usable, so observation 2 applies. In a
part with fewer trees **at most** $`C_0+1`$ labels can have the
same root as their partners in $`W`$, since the latter roots
are distinct. This proves the claim with at most
$`K-1=5(C_0+2)+2`$ exceptions.

Omit the rightmost full copy of the word on $`W`$ if it is one
of the translates and $`q>1`$. For $`q=1`$ the sole translate
has a later occurrence of the first mark, by the
[translated interval argument](#counting-translated-intervals)
for the least exposed length. Thus every retained translate
has a later occurrence of this mark, and there are at least
$`\max(1,q-1)`$ retained translates.

Let $`v`$ start the leftmost full copy. Among periods
$`g>M`$ with $`v+c+g\le N`$ there are at most
$`\lceil u/(c+1)\rceil`$ possibilities, since $`v+g`$ starts
a full copy and these starts are at least $`c+1`$ apart in
an interval of at most $`u`$ positions. At most one more
period has $`v\le N-g<v+c`$ by the partial translate count.

If $`N-g<v`$, a period meeting a retained translate must
move some label of it to the left. A later full copy would
then shift left to a full copy starting before $`v`$. This
leaves only the case $`q=1`$ with the retained translate
itself rightmost. It cannot shift left in full, again by
minimality of $`v`$. At most one period can shift it partially
to the left by the same partial translate count, since it has
a later occurrence of the first mark.

Finally take a spanning tree of the component of $`W`$ in
$`D`$ and give each counted label its first edge toward
$`W`$. All these edges have **distinct** lengths in $`S`$,
and every one meets a retained translate. We have at least
$`\max(1,q-1)(c-K+1)`$ such labels and at most
$`q+2+\lceil u/(c+1)\rceil`$ available lengths. This proves
the inequality.

## At most two classes

There is a sharper restriction than the
[bounded marks theorem](#how-many-marks-can-survive-a-shift).
Fix an available interval $`[a,a+m]`$ and its global slide
component. In $`W=[a,a+c]`$, $`c=m+1`$, take **all** admissible
prefixes with the given value, so their selected completions
belong to this component. Make a graph on $`W`$ by drawing the
repeated pair of each such prefix. Call its components classes.

**Two classes theorem.** *Suppose $`N`$ is the least failure,
$`N\ge2m`$, $`m`$ is sufficiently large and $`a\le b+1`$,
where $`b=N-a-c`$. If we cannot grow or discard $`a`$, the
classes are exactly $`\{a\}`$ and $`[a+1,a+c]`$.*

The conclusion concerns connectivity in the graph generated by
attainable pairs. It does not assert that we can realize any two
roots other than $`a`$ as a repeated pair.

We will suppose there are at least three classes. Use two
positions in the largest of three groups of classes, and search
for a way to join different groups. The two positions take turns
in the search. This lets us use two short attachments even when
both have to reach the same group. We then combine several such
searches, counting the rank of their positions together.

### Choosing two indices

Group the classes into three nonempty marks $`A,X,Y`$ with
$`A=\{a\}`$ and $`|X|\ge|Y|`$. This is possible since $`a`$
on a repeated pair would give a shift by the leaf rule.
Take an initial prefix $`P`$ in which $`a+c`$ belongs to
the repeated pair. Label every vertex by the mark of its tree's
root in $`W`$. The repeated roots agree. Call the resulting word
$`\chi`$. A copy means a full copy of its word on $`W`$.
All copies are disjoint by uniqueness of the first mark.

Use local indices $`0,\ldots,c`$. Call distances in $`[2,m]`$
short in this proof. Choose a pair of indices $`i,j`$ of
$`X`$ as follows.

1. Their distances to 0 and to some fixed index $`t`$ of
   $`Y`$ are short. Each index has two different distances,
   and the two distances to $`t`$ differ.
2. There is a common short length $`r`$ at which each of
   $`i,j`$ sees some index of $`A`$ or $`Y`$.

We can choose **ten** such pairs with no index in common.
If $`|Y|<100`$, fix $`t`$ in $`Y`$. For $`t\le c/2`$ use
$`j=i+t`$, and for $`t>c/2`$ use $`j=t-i`$. In each case
$`r=i`$ works. Out of at least $`c/2`$ possible indices
only a bounded number need exclusion, by membership in
$`A,Y`$, forbidden distances, coincidences or earlier choices.
If $`|Y|\ge100`$, use as candidates unused indices of $`X`$
in $`[2,m]`$. Each sees at least $`|Y|-4`$ members of $`Y`$
at short distances. Each distance occurs at most twice per
candidate. Since there are at least $`(c+1)/2-O(1)`$ candidates,
two have a common such distance. Now choose $`t`$ in $`Y`$,
excluding the forbidden distances and midpoints of
$`0,i,j`$ taken in pairs.

For one such pair fix a third index $`z`$ of $`X`$ whose
distances to $`0,t,i,j`$ are short and outside the list

```math
 L=\{i,j,|i-t|,|j-t|,r\}.
```

This again costs only a bounded number of exclusions.
Call indices $`i,j`$ in any copy selected. From each we have
a menu of three short contacts in its own copy, to 0, to $`t`$,
and to the chosen index at distance $`r`$, allowing repetitions.

### Searching with alternating indices

Identify $`W`$ as in the [path
lemma](growing-intervals.md#a-path-to-the-next-length). Begin with all lengths
on the unique cycle of $`P`$, at depth zero. Process the reached lengths in
order of first discovery. For a length $`f`$ of even depth use all pairs of
corresponding indices $`i`$ in copies with starts differing by $`f`$. For odd
depth use $`j`$. Reach the lengths on the tree paths of these pairs, assigning
newly reached lengths depth one greater and recording the discovering pair.
For edges off the initial cycle the choice of deleted cycle edge does not
matter.

**Claim.** *Every reached length is a period of $`\chi`$.*

Suppose otherwise. Follow the recorded discoveries to a
nonperiod, writing the path in forward order as
$`d_0,\ldots,d_l`$. Let $`f_i`$ now denote the position used
for arc $`i`$, and choose $`f_l`$ of length $`d_l`$ with ends of
different marks. Write $`k`$ for this last pair. For $`l=0`$
the [ordinary exchange](growing-intervals.md#moving-the-repeated-pair) already
gives a repeated pair of different marks, impossible. Take
$`l\ge1`$. The pairs $`f_i`$ for $`i<l`$ have ends of mark
$`X`$ and alternate between our two selected indices.

As in the [reverse order
lemma](growing-intervals.md#making-the-changes-in-reverse-order), make the
changes $`e_{d_i}\to f_i`$ in decreasing order. From the rooted forest
$`P-e_{d_0}`$ we can replace any subset of $`e_{d_{i+1}}`$ by the
corresponding $`f_i`$ and retain one tree per root. Indeed the path used to
discover $`d_{i+1}`$ uses none of the edges discovered later along this chain.
These replacements preserve marks within trees and leave the original repeated
path minus $`e_{d_0}`$ intact.

Call a tree missing $`W`$ detached. Consider an intermediate state
or the common part of a change. First omit $`e_{d_0}`$ and $`k`$
if present. What remains is one of the rooted forests just
described less at most two of the $`f_i`$ for $`i<l`$. In an
intermediate state only one is missing. For the change at
$`0<i<l`$ use replacements with indices at least $`i-1`$ and
delete $`f_{i-1},f_i`$. At the two ends delete just $`f_0`$
or just $`f_{l-1}`$ from the corresponding forest.

Thus each detached tree has mark $`X`$ and contains a selected
label. When there are two, we can choose labels of different
selected indices, one per tree. Indeed orient the deleted
edges towards the roots and use their child endpoints.
Restore $`e_{d_0}`$ and $`k`$ when present. The first joins
two rooted trees of the same mark, and $`k`$ joins different
marks, so the result is still a forest. A detached tree can
disappear on restoring $`k`$, but the others are unchanged.

### Carrying the detached tree

Each intermediate state now has at most one detached tree.
We complete it using a single temporary short contact from this
tree to a rooted tree. We track the value from the
[completion lemma](omissions.md#forests-meeting-the-interval) with this
contact prescribed. We can change contacts of equal length by
the [exchange lemma](omissions.md#changing-one-prescription). We can change
between contacts of different lengths reaching different rooted
trees by adding one before dropping the other.

Here are the rules for a step between states.

- If only one state has a detached tree, keep a contact from it
  throughout the change, then drop it on the rooted side.
- If the two detached trees overlap, they are nested. Use a
  contact from the smaller throughout the change.
- If they are disjoint, use contacts of different lengths from
  the two trees, prescribing both for the change. On each side
  drop the contact no longer needed.

Indeed each state adds one edge to the common part, with at
most two detached trees. With two, each side must attach one
tree or join the two. This gives the nesting and disjointness
alternatives. In the disjoint case we can use the two different
selected indices. In every rule use contacts to marks that
remain separate from $`X`$ even after identifying the marks
of $`k`$. This ensures acyclicity on both sides. Even when
two contacts go to the same mark, one starts in a detached tree
and the other joins previously separate marks. The exchange
lemma then applies to the long change.

If $`k`$ meets $`X`$, use the one remaining mark as destination,
at 0 or $`t`$ in each copy. Different selected indices give
different lengths. Within an intermediate state we can switch
between any two such contacts. For different lengths, take a
copy supplying one of them and use its index $`z`$. If the
label there lies outside the detached tree, use the contact
to it from the selected index. Otherwise use the contact from
$`z`$ to the **other** one of $`0,t`$. Either auxiliary contact
has length outside $`L`$ and reaches a rooted tree separate from
the destination mark. This bridges the two choices.

### When the other two marks merge

Suppose $`k`$ joins $`A,Y`$. All menu contacts are now available,
but their destinations may lie in a single tree. Call a state
with a detached tree *flexible* if that tree has a contact of
short length outside $`L`$ to a rooted tree of mark $`X`$.
As before we can switch between any menu contacts in a flexible
state.

In every other state with a detached tree, the tree contains
**both** selected labels in every copy where it has one.
Otherwise the two steps via $`z`$ would give flexibility.
Thus all menu lengths are available there. Each individual
selected label offers at least two lengths, one of them $`r`$.

For clarity, assign contact lengths through the whole sequence.
Take a maximal stretch of consecutive states with detached
trees and without flexibility. Combine consecutive states
with overlapping detached trees into a single group. Within
a group we can keep any one menu length. Indeed at each step
the smaller tree supplies both indices, and contacts of the
same length can slide.

Across group boundaries within the stretch we need unequal
lengths. At an end adjoining a flexible state with an overlapping
detached tree, restrict that end group's length to the menu of
one selected label in the smaller tree. This list still has at
least two entries and contains $`r`$. A single group can meet
both end restrictions by using $`r`$. With multiple groups
choose greedily from left to right, avoiding the preceding
length. The remaining steps cause no conflict. A flexible state
at a disjoint step can choose a length different from its
neighbor's, and can change it before the next step.

This realizes the sequence between the values of its two ends,
with at most two short positions prescribed at once. The final
prefix has one rooted tree at each label of $`W`$ before $`k`$
is added. Hence its repeated pair joins different marks, a
contradiction proving the claim.

### Combining the searches

Let $`d`$ be the least length on the initial cycle. It exceeds
$`c`$ since length $`c`$ would give growth. If $`d>\max(a,b)`$,
the [sweep argument](growing-intervals.md#sweeping-to-a-specified-position) with
the largest two offsets of the initial cycle gives $`b\le s<t<a`$,
impossible here. It uses only the periods of these lengths and
uniqueness of the first mark within $`W`$. Thus at least one
full translate of $`W`$ exists.

Run the ten searches separately. Let $`v`$ start the leftmost
copy, and for search $`p`$ let $`Q_p`$ consist of its reached
lengths $`f`$ with $`v+c+f\le N`$. Each $`Q_p`$ contains $`d`$.
Put

```math
 Q=\bigcup_p Q_p,\qquad D=\sum_p |Q_p|.
```

For each $`f\in Q_p`$ draw the pair used by search $`p`$
between the copies at $`v,v+f`$. It was examined since $`f`$
is a period. All the drawn edges together form a forest of
stars, one possible center at each selected index of the
leftmost copy. Indeed the index pairs of different searches are
disjoint. The rank is $`D`$. After identifying $`W`$, each
drawn pair is spanned by the initial edges of reached lengths,
by the search rule.

If the last copy has a later occurrence of its first mark, keep
all copies. Otherwise omit the last copy. Identify all labels
outside the kept copies with the contracted $`W`$. At most
$`|Q|+2`$ reached lengths can have initial edges surviving this
contraction. Indeed any reached period with $`v\le N-f<v+c`$
gives a partial translate to the right, of which there is at
most one. For $`N-f<v`$, it could only meet a kept copy by
shifting left. Any later copy would shift to a full copy before
$`v`$. So this can only happen on the last copy if kept, and
only by a partial shift. There is at most one such period by
the [partial translate count](#counting-translated-intervals).

Identifying $`W`$ alone loses no rank in the stars, since it
identifies at most one vertex per star. If no copy was omitted,
or the omitted copy is $`W`$, this gives $`D\le|Q|+2`$.
But $`D\ge|Q|+9`$ from the shared length $`d`$.

In the remaining case omitting the last copy can lose at most
ten more in rank, one leaf per search. Now **both** end edges
of the initial repeated path have lengths in every $`Q_p`$.
Indeed they meet $`W`$, which is a kept copy, so the only
possible exception would give a partial translate of the
leftmost copy to the right. Its first mark would occur beyond
the last full copy's start, hence beyond that copy, contrary
to omission. The end lengths are distinct since the path
joins two labels of $`W`$ by lengths exceeding $`c`$. Thus

```math
 |Q|+18\le D\le |Q|+12,
```

a final contradiction. This proves the two classes theorem.

### Keeping the blocked tree fixed

Keep the hypotheses of the two classes theorem. Choose any initial
prefix $`P`$ of the specified value whose repeated pair contains
$`a+c`$. Let $`U`$ be its tree at $`a`$, and let $`D`$ be the
set of periods of the indicator word of $`U`$ on $`[0,N]`$.

**Restriction.** *The same conclusion holds using just prefixes
in which the tree $`U`$ is unchanged and every edge of length
outside $`D`$ is unchanged.*

Indeed use only these prefixes to define the classes. If there are
three or more, use the same proof starting with $`P`$. The positions
$`f_i`$ before the final pair $`k`$ have both ends of mark
$`X`$. All the removed edges other than $`e_{d_0}`$ lie in
trees of mark $`X`$, and the old repeated path avoids $`U`$.
All lengths before the first nonperiod of $`\chi`$ belong to
$`D`$ since the mark $`A`$ identifies $`U`$.

If $`k`$ meets $`U`$, the final prefix lets us discard $`a`$.
Otherwise it leaves $`U`$ intact. The last length $`d_l`$ is
exposed in that prefix, so it too belongs to $`D`$. Otherwise
we could exchange to a pair meeting $`U`$ just once, again
discarding $`a`$. Thus the new repeated pair between marks
$`X,Y`$ occurs within the restricted family. This is the same
contradiction as before, including when $`l=0`$.

In particular on the complement of $`U`$, draw **all** pairs
of lengths in $`D`$ not used by the tree $`U`$. Then the
$`c`$ labels of $`W`$ other than $`a`$ must be in a single
component. Every edge on any of the restricted repeated paths
has such a length, by the same exchange argument.

## Two simultaneous periods

The omission theorem gives a test for an interval that cannot
shift. The obstruction has to persist even when one of the other
trees splits in two. This forces lengths in the second tree to
be periods of both the blocked tree and a branch of it.

Fix $`W=[a,a+c]`$, $`c=m+1`$, $`N\ge2m`$, with $`m`$ sufficiently
large. Use the [value](omissions.md#changing-one-prescription) of a prefix
covered by $`W`$. Suppose **no** prefix of this value is covered
by $`W\setminus\{a\}`$. Thus the tree $`U`$ at $`a`$ meets $`W`$
only at $`a`$. We use tree names also for their label sets. A
period of a set means a period of its indicator word on $`[0,N]`$.

Remove an exposed edge of length $`d`$, leaving a forest $`R`$
with one tree per root in $`W`$. Any join of two of these trees
at length $`d`$ may replace the old join. Thus $`d`$ is a period
of $`U`$. Suppose

- $`y=a\pm d`$ starts a full copy of the word on $`W`$ for this
  indicator, so $`y\in U`$ and $`[y+1,y+c]`$ misses $`U`$,
- some length $`h`$ on the path from $`a`$ to $`y`$ in $`U`$ is
  **not** a period of $`U`$.

Call the parts separated by $`e_h`$ in $`U`$ the trees $`A,V`$,
containing $`a,y`$ respectively. Call distances in $`[2,m]`$
short. Use eligibility in the
[omission theorem](omissions.md#leaving-out-long-lengths) with $`b=1`$.

**Two periods theorem.** *The following conditions are necessary.*

1. *Length $`h`$ is ineligible. There is a single tree $`S`$ of
   $`R`$ containing every label outside $`U`$ at a short distance
   from $`V`$. Every length-$`h`$ pair leaving $`U`$ joins $`A`$
   to $`S`$.*
2. *Write $`a+s`$ for the root of $`S`$. In $`S`$ take the minimal
   subtree $`L`$ spanning*
   $`Z=\{y+i:2\le i\le m,\ i\ne s\}`$.
   *Every length on $`L`$ is a period of both $`U`$ and $`V`$.*
3. *If $`U`$ has a label after $`y+c`$, then $`S`$ has at
   least $`(m-3)(m-1)`$ labels. In fact $`V`$ contains the
   starts of at least $`m-3`$ disjoint full copies, each with
   all its labels at indices $`2,\ldots,m`$ in $`S`$.*

The second hypothesis on $`h`$ is important. The result does not
require that the path in $`U`$ always has such an edge.

### One destination for the short edges

No length-$`h`$ pair can join $`V`$ to a tree outside $`U`$.
Otherwise put $`e_h`$ there, then put $`e_d`$ at $`ay`$. On the
first change $`V`$ goes to another rooted tree. On the second
$`A`$ joins that tree, allowing us to discard $`a`$. These
changes preserve the value by the
[exchange lemma](omissions.md#changing-one-prescription).

So take a pair of length $`h`$ from $`A`$ to a tree $`S`$ outside
$`U`$. If a short edge joins $`V`$ to a tree other than $`U,S`$,
use the [contact lemma](omissions.md#one-contact-to-another-tree). It
puts $`e_h`$ at the chosen pair and $`e_d`$ at $`ay`$, again
discarding $`a`$. Since $`V`$ has short contacts out of $`U`$
at $`y`$, the tree $`S`$ is unique.

If $`h`$ is eligible, prescribe a short edge from $`y`$ into
$`S`$. Drop $`e_h`$, move $`e_d`$ to $`ay`$ and drop the short
edge. Now put $`e_h`$ at the pair joining $`A,S`$. Each step
keeps a forest covered by $`W`$. In particular dropping $`e_h`$
leaves $`V`$ on the short edge, and moving $`e_d`$ attaches it to
$`A`$ as well. The omission theorem preserves the value, giving
the same contradiction.

### Splitting the destination tree

Take an edge $`e_g`$ of $`L`$. Let $`D,E`$ be the two parts
of $`S`$ on cutting it, with the root in $`D`$. Both parts
contain labels of $`Z`$. Choose $`y+i`$ in $`E\cap Z`$.
Move $`e_d`$ to the pair from $`y+i`$ to $`a+i`$. This joins
$`S`$ to a third tree $`I`$ since $`i\ne s`$.

Now $`e_g`$ is exposed. On removing it, $`D`$ and $`E`$ are in
different rooted trees, the latter with $`I`$. Thus $`g`$ is
a period of $`U`$. If a pair of length $`g`$ joins $`V,A`$,
we can use this pair in place of $`ay`$ in the contact
argument. Indeed $`V`$ has short edges from $`y`$ to **both**
$`D,E`$, so one goes to a different tree from the outside
endpoint of the chosen length-$`h`$ pair. This discards $`a`$.
Hence $`g`$ is a period of $`V`$ too.

For the count, use the first edge at each label of $`Z`$ on
a path in $`L`$ to another such label. The lengths are distinct
since none of these edges can have both ends in $`Z`$. Add
each signed step to $`y`$ to get a new copy start. There is
at most one partial translate in either direction by the
[partial translate count](#counting-translated-intervals),
using the later label in $`U`$ for leftward steps. Hence at
least $`|Z|-2\ge m-4`$ of these new copies are full. By the
periods of $`V`$ their starts are in $`V`$. The copies are
disjoint by uniqueness of the first letter, and we can count
the original copy at $`y`$ as well. This proves the theorem.

### Cutting within the branch

There is a further restriction on **every** position of any
length $`g`$ from $`L`$. Take such a pair within $`V`$. Take
any length $`k`$ on its path there. Cut $`e_k`$ to give $`B,C`$
with $`y\in B`$.

**Branch test.** *No length-$`k`$ pair joins $`C`$ to a label
outside $`V`$. If $`k`$ is eligible and $`C`$ has a short
contact outside $`U`$, then $`k`$ is a period of $`V`$.*

Use the preceding split of $`S`$ and keep the new $`d`$ position.
On contracting the unchanged trees we have the following data.
Here $`BC`$ denotes a join, with the length specified separately.

| Length | Current join | Another choice |
| --- | --- | --- |
| $`d`$ | $`IE`$ | $`AB`$ |
| $`g`$ | $`DE`$ | $`BC`$ |
| $`h`$ | $`AB`$ or $`AC`$ | $`AT`$ for $`T\in\{D,E\}`$ |
| $`k`$ | $`BC`$ | $`CX`$ if the test fails |

There are also short contacts $`BD,BE`$. Of the pieces only
$`B,C,E`$ miss $`W`$. Suppose $`X`$ lies outside $`V`$.

- If $`X=A`$, use the short contact from $`B`$ to the one of
  $`D,E`$ other than $`T`$. We want to put $`h`$ at $`AT`$
  and $`k`$ at $`CA`$. If $`h`$ starts at $`AB`$, change
  $`k`$ first, add the short contact, then change $`h`$.
  Otherwise add the short contact, then change $`h`$ and
  $`k`$ in that order. In either case change $`g`$ to $`BC`$
  and drop the short contact.
- For $`X\ne A`$, if $`h`$ starts at $`AB`$, change $`k`$
  to $`CX`$ and $`g`$ to $`BC`$.
- Otherwise $`h`$ starts at $`AC`$. For $`X\in\{D,E\}`$
  add the short contact from $`B`$ to the other part, change
  $`k`$ to $`CX`$, change $`g`$ to $`BC`$ and drop the short
  contact. For any further tree $`X`$, including $`I`$, add
  $`BE`$, change $`k`$ to $`CX`$, change $`d`$ to $`AB`$
  and drop $`BE`$.

In each case the joins give a forest covered by $`W`$ at every
step and finish with $`A`$ connected to another root. A
[check on the contracted trees][cuts] verifies these sequences.
The exchange lemma therefore rules out $`CX`$.

Finally suppose $`k`$ is eligible and both $`B,C`$ have short
contacts outside $`U`$. Attach the one away from $`e_h`$ by
such a contact. Drop $`e_k`$, change $`e_g`$ to $`BC`$ and
drop the contact. Indeed the cut part hangs by the contact
until reattached by $`e_g`$, and $`E`$ still has the root
in $`I`$. We have a forest of the same value, missing just $`k`$,
with $`D,E`$ at separate roots. A length-$`k`$ pair from $`V`$
to another tree outside $`U`$ can be inserted immediately.
For one from $`V`$ to $`A`$, use the short contact from $`B`$
to the part other than $`T`$, change $`e_h`$ to $`AT`$,
insert that pair and drop the contact. Both possibilities
allow us to discard $`a`$, proving the branch test.

[cuts]: ../../scripts/graceful-sliding/check_two_periods.py

[intervals]: ../../scripts/graceful-sliding/check_intervals.cpp
