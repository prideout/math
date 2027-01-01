# The ends of a bad lock

- [Overview](#overview)
- [Moving a longer edge](#moving-a-longer-edge)
  - [The two sides of the run](#the-two-sides-of-the-run)
  - [The crossing to look for](#the-crossing-to-look-for)
  - A short route when $`m\ge2t-1`$
  - A longer route when $`m\ge t+8`$
  - [The smallest active length](#the-smallest-active-length)
  - [If every bad lock has two singleton
    ends](#if-every-bad-lock-has-two-singleton-ends)
    - [The gap between two singleton
      ends](#the-gap-between-two-singleton-ends)
    - [Cuts of the third tree that cannot
      occur](#cuts-of-the-third-tree-that-cannot-occur)
    - [Forests missing length 1](#forests-missing-length-1)
    - [Keeping an edge away from the
      extremes](#keeping-an-edge-away-from-the-extremes)
    - [At most one isolated label](#at-most-one-isolated-label)
    - [The longest missing spoke](#the-longest-missing-spoke)
    - [A label that never appears in the unit
      cut](#a-label-that-never-appears-in-the-unit-cut)
    - [A longest staircase in one mark](#a-longest-staircase-in-one-mark)
    - [Every unit cut isolates a label](#every-unit-cut-isolates-a-label)
    - [Moving a leaf into the long tree](#moving-a-leaf-into-the-long-tree)
    - [The first five leaf positions](#the-first-five-leaf-positions)
    - [Removing the fixed prefix](#removing-the-fixed-prefix)
    - [Walking the isolated label through the
      middle](#walking-the-isolated-label-through-the-middle)
  - [Every distance across a separation](#every-distance-across-a-separation)
  - [An end of least diameter](#an-end-of-least-diameter)
  - [Both ends at once](#both-ends-at-once)
  - [A forced progression for two missing
    lengths](#a-forced-progression-for-two-missing-lengths)
  - [Minimizing the span](#minimizing-the-span)
  - [Transferring part of the third tree](#transferring-part-of-the-third-tree)
  - [At most three progressions](#at-most-three-progressions)
  - [Which lengths can cross?](#which-lengths-can-cross)
  - [Counting translations](#counting-translations)
  - [Four labels at the ends](#four-labels-at-the-ends)
  - [Isolating one symbol](#isolating-one-symbol)
  - [A singleton at the smallest active
    length](#a-singleton-at-the-smallest-active-length)
- [Computational checks](#computational-checks)
  - [Checking locks with two singleton
    ends](#checking-locks-with-two-singleton-ends)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

In a first obstruction, [moving one of the longest
edges](#moving-a-longer-edge) bounds the two missing lengths by 1 and
$`\lfloor(N+7)/3\rfloor`$, respectively. Also, [every distance between the two
sides](#every-distance-across-a-separation) must pair with **every** length
below the first obstruction in a bad lock.

For the smallest active length $m$ we can always find a bad lock whose end
labels are pairwise more than $m$ apart. For $`m\ge3`$ we minimize [the span of
the ends](#minimizing-the-span). For $`m=2`$ we [grow one
end](#transferring-part-of-the-third-tree) and track the times when the longest
edges enter it. The end labels form [at most three
progressions](#at-most-three-progressions) after further minimization. The proof
uses two short walks that interchange the attachments. For $`N\le4m+6`$ we can
reduce the ends to [at most four labels](#four-labels-at-the-ends). For
$`N\le5m`$ we can always find a [bad lock with a singleton
end](#a-singleton-at-the-smallest-active-length) at this same length $`m`$. The
proof isolates small trees by Rado's theorem and counts their longest edges. If
**every** bad lock missing 1 has two [singleton
ends](#if-every-bad-lock-has-two-singleton-ends), the first split must occur at
$`m=2`$. A shortest gap at this split forces a [specified
spoke](#a-forced-spoke-at-the-shortest-gap), and [many cuts of the third
tree](#cuts-of-the-third-tree-that-cannot-occur) are excluded. The
[counterexample](counterexample.md#consequences-for-locks) gives such a
marking at $`N=52`$, refuting the [forest claim](#forests-missing-length-1).
In this case we can [project away length
two](#keeping-an-edge-away-from-the-extremes) with an edge kept away from
the extremes. A longer prefix with [at most one isolated
label](#at-most-one-isolated-label) also determines a mark. Maximizing
the spokes from the longest down leaves an isolated
label where the [longest missing spoke](#the-longest-missing-spoke) does
not fit. Its label is [excluded from the unit
cut](#a-label-that-never-appears-in-the-unit-cut) even if we give up
shorter spokes. Using a [longest staircase](#a-longest-staircase-in-one-mark)
excludes both ends of the free interval. Counting the lengths on leaves
then shows that [every unit cut isolates a
label](#every-unit-cut-isolates-a-label). A [leaf
exchange](#moving-a-leaf-into-the-long-tree) puts it in the open middle
third. The [first few leaf positions](#the-first-five-leaf-positions)
restrict it further to at most ten labels around the middle. We can
[remove the prefix](#removing-the-fixed-prefix) by induction, so these
restrictions apply to the entire mark opposite the star.
A [walk through the middle](#walking-the-isolated-label-through-the-middle)
forces the three shortest remaining edges onto leaves near the ends.
In **any** bad lock with two singleton ends missing 1 and another
length, [their distance](#the-gap-between-two-singleton-ends) is active too.

**Builds on** [bad locks and active
lengths](locks.md#which-missing-lengths-could-fail), the [projection
theorem](projection.md#the-longest-free-edge), [usable
forests](locks.md#when-every-forest-is-usable), the [rank
surplus](extensions.md#connectivity-from-the-rank-surplus) and the [translation
trace](extremal-trees.md#the-translation-trace).

## Moving a longer edge

Here is a restriction on where a disconnection can first appear.
It uses the projection theorem twice, with different prefixes.

**First obstruction theorem.** *Suppose $`\mathcal S_N`$ is disconnected.
Take the least $`m`$ such that some prefix with $`m`$ free lengths has
completions in different global components. Then*

```math
 2\le m\le\min\left(
 \left\lfloor\frac{2N-2}{5}\right\rfloor,
 \left\lfloor\frac{N+7}{3}\right\rfloor\right).
```

Indeed, one free length gives a clique, and the prefix consisting of
the longest edge alone allows every tree. Fix a witnessing prefix
$`P`$. With a specific length-$`m`$ edge fixed, all completions are in
one global component by minimality. Call this component the *value*
of the edge. Values are constant along $`J`$, so $`J`$ is disconnected.

By the theorem $`H`$ is connected. Take two incident edges of $`H`$
with different values. Their common symbol $`v`$ must be a cut vertex
of $`G`$, with the other two ends in different components of $`G-v`$.
Otherwise a cycle through both would put them in the same block.

Delete the occurrences of $`v`$ from the word of the prefix. Two
consecutive survivors in different components of $`G-v`$ are separated
in the original word by at least $`m`$ copies of $`v`$. All labels of
this separating run have an incident prefix edge.

This forces $`N\ge2m+2`$. For $`N\le2m`$ the run would include a label
of $`[N-m,m]`$, which has no partner at distance greater than $`m`$.
For $`N=2m+1`$, labels $`m,m+1`$ cannot both be in the run, since each
would need the unique available edge of length $`m+1`$. A run avoiding
one of them must occupy $`[1,m]`$ or $`[m+1,2m]`$. Then its required
edge of length $`m+1`$ puts both extremes into $`v`$, contradicting the
choice of the run.

### The two sides of the run

Write $`N=2m+t`$, so $`t\ge2`$. We will rule out each of

```math
 \text{(i)}\quad m\ge2t-1,\qquad
 \text{(ii)}\quad m\ge t+8 .
```

In either case $`t<m`$. There is only one separating run, and $`v`$
contains both extremes. Indeed, two runs would use at least $`2m`$
labels of $`v`$ and hence at least $`2m-1`$ prefix edges. If $`v`$
contains the extremes as well it needs two more edges, and otherwise
the longest edge is outside $`v`$. Both exceed the $`m+t`$ available.
If $`v`$ missed the extremes, the word would start and end in the same
component of $`G-v`$, requiring at least two changes.

Thus $`G-v`$ has two components, left and right. Every length-$`m`$
edge from $`v`$ into a given side has the value of that side, since
any two such edges are on a common cycle. The two values differ.

Write $`x,y`$ for the labels just before and after the separating run.
It cannot contain the whole interval $`[m,m+t]`$. Those $`t+1`$ labels
can use only lengths $`m+1,\ldots,m+t`$, each covering at most one
of them. Reflecting the labels if necessary gives

```math
 1\le x,\qquad x+m+1\le y\le m+t,\qquad x\le t-1 .
```

Let $`B`$ be the set of labels on the right, so $`y=\min B`$. Put
$`r_j=x+m-j`$ for $`0\le j<m`$. All these labels are in $`v`$.
There are just $`t-1`$ repetitions left in the word after counting the
$`m+2`$ occurrences of $`v`$ at these labels and the two extremes.
Here a repetition is any occurrence beyond the first of a symbol.
Consequently the interval

```math
 I=[x+m+1,x+2m]
```

contains at least $`m-t+1`$ distinct right symbols, and at most $`t-1`$
positions of $`[y,N-1]`$ are outside $`B`$. At most $`t-2`$ occurrences
of $`v`$ are available strictly between $`x+m`$ and $`N-1`$, because
one of $`1,N-1`$ belongs to $`v`$ by the fixed edge of length $`N-1`$.

### The crossing to look for

Let $`T_v`$ be the tree of the prefix on the labels of $`v`$. We seek
a length $`k`$ whose edge is in $`T_v`$, with $`z=x+k\in B`$. We will
slide this edge to $`xz`$ in two different completions.

For the left value use the edge $`xr_0`$ of length $`m`$. For the right
value use $`w(w-m)`$ with $`w\in I\cap B`$ and $`a_w\ne a_z`$. In each
case prescribe a path from $`x`$ to $`z`$ passing through $`e_k`$.
The parts of the path within prefix trees are already fixed. Once
the prescriptions extend to a tree, $`e_k`$ can slide to $`xz`$,
since it lies on the unique path between these labels.

Both slides produce the same new prefix $`P'=P-e_k+xz`$. In its word
$`v`$ has split in two and $`a_x,a_z`$ have merged. The two chosen
length-$`m`$ edges are on a common cycle. Connect $`a_z`$ to $`a_w`$
along the old right side, which is still connected. At the other
ends, $`r_0,w-m`$ are either in the same new component or adjacent
since both labels lie in $`[x+1,x+m]`$. The projection theorem for
$`P'`$ now equates the two global values, a contradiction.

### A short route when $`m\ge2t-1`$

Put $`h=\max(2,t-1)`$. In the minimal subtree of $`T_v`$ spanning
$`r_0,\ldots,r_{h-1}`$, take one incident edge at each of these labels.
They are distinct since no two of the labels are more than $`m`$ apart.
Each has length $`k=m+a`$, where

```math
 1\le a\le\max(x,t-x+h-1).
```

For $`t\ge3`$ this gives $`a\le2t-3<m`$. Among the $`h`$ choices at
least one has $`z=x+m+a\in B`$, since at most $`t-2`$ positions here
belong to $`v`$. For $`t=2`$ we have $`x=1`$ and two choices with
$`a\le2`$, so take $`a=1`$, which also gives $`z\in B`$.

The chosen edge separates $`r_0`$ from some $`r_j`$, $`1\le j<h`$.
For the left value use $`xr_0`$ and connect $`z`$ to $`r_j`$. For
the right value use $`xr_j`$ and connect $`z`$ to $`r_0`$. If
$`a+j<m`$ the direct connections work. The two shorter lengths for
the right value are $`m-j`$ and $`a`$, which differ.

If $`a+j\ge m`$ then $`t\ge3`$. For either connection, to $`r_i`$
with $`i=j`$ or $`0`$, go by $`u=x+m+b\in B`$ with
$`1\le b\le m-j-1`$. The two lengths are $`a-b,b+i`$, both positive
and less than $`m`$. For $`i=0`$ use the direct edge if $`a>m-j`$,
and the detour only if $`a=m-j`$, so neither detour length then
equals $`m-j`$. There are at least $`t`$ candidates for $`b`$, since
$`j\le t-2`$. At most $`t-2`$ are lost to $`v`$ and at most one to
$`a-b=b+i`$. If $`a_u=a_z`$ omit the first step.

For the right value choose $`w`$ from a right symbol in $`I`$ unused
on the path. There are at least $`t`$ such symbols before excluding
the path, which uses one if $`t=2`$ and at most two otherwise.
The prescriptions form a forest after contracting $`P`$, a path
through $`v`$ with at most one extra leaf. They use at most three
shorter lengths, so the extension lemma applies.

### A longer route when $`m\ge t+8`$

We may suppose $`m\ge17`$, since otherwise case (i) applies.
Use the set of labels

```math
 S=\{r\ge y-m+1:a_r=v\}.
```

It includes $`r_0`$ and has size $`N-y+m-|B|`$. The minimal subtree
of $`T_v`$ spanning $`S`$ therefore has at least $`N-y+m-|B|-1`$
edges. One of their lengths is $`k=z-x`$ for some $`z\in B`$.
Otherwise these lengths together with the $`|B|`$ possibilities
$`z-x`$ would exceed the $`N-m`$ prefix lengths, since $`y<2m-1`$.
Fix such an edge. It separates $`r_0`$ from another member of $`S`$.

Every $`r\in S`$ has a neighbor $`u\in B`$ at distance
$`\ell\in[1,m-1]`$. For $`r<y`$ use $`y`$ itself. From $`y`$ onwards
at most $`t\le m-8`$ positions, including $`N`$, are missing from $`B`$.
We claim that from $`z`$ to $`u`$ there is a path in $`B`$ of at most
three steps of distinct lengths below $`m`$, avoiding $`\ell`$.

To see this, let $`p<q`$ be the two labels if they differ. For
$`q-p<m`$ take the direct edge unless its length is $`\ell`$. In that
case there are at least nine labels of $`B`$ within distance $`m-1`$
of both ends. Indeed, this common neighborhood including the ends,
clipped to $`[y,N-1]`$, either contains the whole interval or has
at least $`m`$ labels, and at most $`m-9`$ are missing. Also
$`|B|\ge m-t+1\ge9`$. Avoid the ends, their midpoint and any label
at distance $`\ell`$ from either end.

For $`q-p\ge m`$, look at the $`m-1`$ positions just after $`p`$ and
the $`m-1`$ just before $`q`$. Each list contains at least eight
members of $`B`$. The lists overlap since $`N-1-y<2m-2`$. If no
two-step route works, the overlap has at most
three members of $`B`$, among $`p+\ell,q-\ell,(p+q)/2`$. In the first
list outside the overlap take the last member $`s`$ of $`B`$ other
than $`p+\ell`$. In the second outside the overlap take the first five
members other than $`q-\ell`$. These exist since the overlap and the
excluded labels together discard at most three per list. For any of
these five choices $`b`$ the distance $`b-s`$ is at most
$`(m-9)+3+4+1=m-1`$, counting missing positions, the three possible
exceptions, earlier choices and the last step. With $`s`$ fixed, at
most four choices fail. The middle length can equal $`\ell`$, or two
of the three lengths of $`p,s,b,q`$ can coincide. This proves the claim.

Thus $`z`$ can be joined to any chosen $`r\in S`$ by at most four
shorter lengths. Erase loops and repeated portions on passing to
prefix symbols. For the left value use $`xr_0`$ and join $`z`$ to
a member of $`S`$ on the other side of $`e_k`$. For the right value
at least five of $`x+8,\ldots,x+m-1`$ lie on the same side of $`e_k`$.
Join $`z`$ to a member of $`S`$ on the opposite side. Attach $`x`$
at one of those five labels avoiding the at most four lengths used.
Choose $`w`$ from a right symbol in $`I`$ outside this path, possible
since there are at least nine choices of symbol.

Again we have a forest. To check extension, if there are four edges
on the route from $`z`$ to $`r`$, one has length at least 6, since
the three steps within $`B`$ span a distance of at least $`m`$.
If there are five shorter edges in all, one has length at least 8
and another at least 6. With four in all, one has length at least 6.
Thus a descending step with four or five shorter lengths prescribed
has $`s\ge7`$ or $`s\ge9`$, respectively. In each case
$`\min(s,N+1-s)`$ exceeds twice the number of these lengths minus
two. The residue count in the extension lemma still works. This
finishes the proof.

### The smallest active length

The least $`m`$ in the first obstruction theorem is also the
[smallest active length](locks.md#which-missing-lengths-could-fail).
Indeed, a bad lock missing $`1,d`$ witnesses a split with $`d`$ free
lengths. Conversely take two positions of length $`m`$ with different
values. They admit common choices down to length 2 by the
common-extension argument. The two-length problem that remains
must be a bad lock.

In **every** bad lock at this smallest length $`m`$, every distance
between the ends exceeds $`m`$. Otherwise add two length-$`m`$ edges
joining the respective ends to the third component. This makes
a tree. A shorter edge between the ends closes a cycle through
both added edges. Contracting the prefix above $`m`$ leaves a
cycle in $`G`$ through these two positions. By the projection
theorem they have the same value, a contradiction.

Thus disconnection requires at least two active lengths, with a
strictly larger one given by the gap test. It suffices to open
the locks with the bounds on $`m`$ above, a cut vertex in the
prefix above $`m`$ and all distances between the ends greater
than $`m`$.

### If every bad lock has two singleton ends

Here is a restriction on which locks we need to open. Allow
an arbitrary nonconstant marking of slide components. In this
section call a lock missing $`1,d`$ bad if its two assignments
have different **marks**, and use $m$ for the first split
for these marks. The preceding proof that this is the smallest
active length applies unchanged.

**Theorem.** *If every bad lock has two singleton ends then
$`m=2`$.*

Thus we can first identify the marks across **all** locks with
at least one larger end. If there is still a difference, we
can detect it with just the two shortest lengths free.

Assign a forest missing 1 the mark of any completion. By the
[two-length test](locks.md#locks-involving-the-unit-edge), changing one
position can change this mark only if both forests isolate a
label and the two isolated labels are different. Moreover their
distance is at least $m$. Indeed if shorter it cannot be 1, and
the [bridge test](locks.md#which-missing-lengths-could-fail) would join
the labels in another bad lock. After joining them there cannot
be two isolated labels, since we have split just the third tree
and it contains $`0,N`$ still joined.

Suppose $`m\ge3`$. We derive a contradiction by moving an isolated
label one step toward the center. First we need the shape of
**every** prefix $P$ with lengths above $m$ admitting two marks.

#### The prefix has only one nonsingleton tree

By the [projection theorem](projection.md#the-longest-free-edge), $H$ is
connected. Recall that its edges have length $m$, the vertices
being the symbols of $P$. There is a symbol $v$ with incident
edges of different marks. It is a cut vertex of $G$, which
includes all the shorter edges too. Hence $v$ has a run of at
least $m$ labels. In particular $v$ is nonsingleton, and the
edges of **each** length below $m$ connect the symbols, by
stepping along each residue class to this run.

Take any two length-$m$ positions of different marks. We may
prescribe some edges of distinct lengths in $`[2,m-1]`$ provided
they form a forest together with both positions on the symbols.
Use the remaining lengths of this interval to complete the
forest to a tree, possible by the preceding connectivity.
Removing both positions gives a bad lock. Indeed restoring either
gives a forest missing 1, with the corresponding mark. Thus
**each** of the two positions must touch a singleton component
after the prescribed and completing edges have been used.

Take first a neighbor $x$ of $v$ in $H$ and use the position
$`vx`$ with a differently marked position $`vy`$. Thus $x$
is a singleton. It has no neighbor other than $v$ at any
distance in $`[2,m-1]`$. A neighbor at $y$ would give a mixed
cycle in $G$, and for any other symbol we could prescribe the
edge, leaving neither endpoint of $`vx`$ isolated.

Continue outwards along a simple path in $H$ from $v$. All its
edges have the mark of the first one, since deleting a singleton
symbol leaves $G$ connected. Indeed we can skip its label by
a step of two, so all incident edges are in one block.
Suppose $x$ has been handled and $w$ comes next. Use $`xw`$
and the same $`vy`$, prescribing an edge from $x$ to $v$ of
a length in $`[2,m-1]`$. Thus $w$ is a singleton. Again no
length in this interval can join $w$ to $y$, by the cut at $v$,
or to $x$, since their distance is $m$. If it joined $w$ to
a further symbol other than $v$, we would have at least five
symbols, hence $`m\ge4`$. Prescribe that edge too, choosing a
different length for $`xv`$, a contradiction.

Consequently $P$ consists of one tree $T$ on the labels of $v$
and a set $S$ of $m$ isolated labels. No two labels in $S$
have distance in $`[2,m-1]`$. Each $`s\in S`$ has a well-defined
mark on its incident length-$m$ positions, and adjacent members
of $S$ have the same mark by the block condition.

#### Moving one of the isolated labels

Call $`s\in S`$ available if there are length-$m$ positions
of two different marks avoiding it. Put $`D_s=\max(s,N-s)`$.
Take any $`m<k\le D_s`$ and any label $u$ at distance $k$
from $s$. Replace $`e_k`$ by $`su`$ to make a new prefix.

For each of the two marks use its chosen length-$m$ position
and the lengths $`[2,m-1]`$ to make a forest missing 1 and
isolating $s$. This just attaches the other isolated labels
to $T$, since every one of these shorter lengths can attach
any such label. If the chosen position joins two members of
$S$, attach just one of the two to $T$ by a shorter length.

In both forests the replacement at $k$ is legal, since $s$
is isolated. If $`T-e_k`$ had two nonsingleton pieces, neither
new forest could isolate a label, so the marks would persist.
The new prefix would have two marks and two nonsingleton trees,
impossible. Thus every such $`e_k`$ is pendant in $T$.

In particular let $`z\notin S`$ be an interior label with
$`0<|s-z|<m`$. Take the first edge of $T$ from $z$ towards 0.
If its length $k$ is at most $`D_s`$, it must therefore hang
$z$ as a leaf. The two replacements preserve the marks again.
The only possible new isolated label is $z$, too close to $s$
to change a mark. Thus the new prefix has both marks. We must
have $`u\notin S`$, since otherwise the new pair and the tree
containing 0 are both nonsingleton. Its isolated set is

```math
 (S\setminus\{s\})\cup\{z\}.
```

This move is automatic if $`D_z\le D_s`$. If $`D_z=D_s+1`$,
the only possible obstacle is the edge of length $`D_z`$ from
$z$ to the farther extreme.

#### The central positions

There cannot be two members $`s,t`$ of $S$ at distance $m$.
Reflect so that $`s<t`$ and $`D_s\ge D_t`$. Then $s$ is
available. Indeed $t$ has another length-$m$ neighbor to the
right. Otherwise $`N-t<m`$, and $`s\le N-t<m`$ leaves no
other neighbor for $s$ either, contradicting connectivity of
$H$. A position of a different mark automatically avoids $s$.
Move $s$ to $`s+1`$, which is outside $S$ since its distance
to $t$ is $`m-1`$. This creates a forbidden gap.

Now all length-$m$ positions at $S$ go to $T$. Thus
$s$ is available whenever the marks on $`S\setminus\{s\}`$
are not constant. At least two labels are available, since
$`m\ge3`$ and the marks vary. Adjacent members of $S$ are
either both available or both unavailable.

We rule out adjacent available labels $`a,a+1`$. A step of
either away from the other would create the forbidden gap 2.
The destination is outside $S$ by the same gap restriction.
If both labels lie strictly on one side of the center,
the inner one can take this step toward the center.
At the two central labels for odd $N$, both outward steps
would require the same length to block them at two different
positions.

For even $`N=2b`$ this leaves, up to reflection, $`b-1,b`$.
The two obstacles must be the edges

```math
 \{b-2,N\},\qquad \{0,b+1\}.
```

Move $`b-1`$ instead to $`b+1`$, possible since the distance
is $`2<m`$ and their $D$ values agree. The move replaces
the second obstacle by $`\{b-1,N\}`$. The two positions of
different marks used in the move still witness availability
of $`b+1`$, since no length-$m$ position joins two isolated
labels before or after the move and the positions avoid
$`b-1`$. Indeed any such position now touching $`b+1`$
would join two new isolated labels. Thus $`b+1`$ is available
beside $b$. Its outward step cannot be blocked. The required
length $`b+2`$ is still used at $`b-2`$.

Finally minimize $`\sum_{s\in S}D_s`$ over the witnessing
prefixes. Some available label is strictly outside the one
or two central positions, since there are at least two and
they are not adjacent. Step it inward by one. This reduces
the sum, the final contradiction.

#### Two cuts of the remaining tree

Keep the assumption on all bad locks. Take **any** bad lock
with isolated labels $`x,y`$ and missing lengths $`1,h`$.
Write $T$ for the remaining tree. Call a cut of $T$ by one of
its edges useful here if both pieces have at least two labels
and some length-$h$ pair in $T$ crosses the cut.

**Cut bound.** *At most two useful cuts have lengths at most
$`\min(D_x,D_y)`$. If there are two, the edges meet at a vertex
of degree two in $T$.*

First, the edge of length $`|x-y|`$ is pendant. Otherwise
move it to $`xy`$ in each forest obtained by attaching either
$x$ or $y$ with length $h$ to $T$. The two new forests have
no isolated labels and differ only at $h$, impossible.

Suppose edges of lengths $d,e$ give two useful cuts, with
$`d\le D_x`$ and $`e\le D_y`$. Removing them gives three trees
$`L,C,R`$ in order, with $d$ joining $`L,C`$, and $e$ joining
$`C,R`$. Assume $C$ also has at least two labels. Use
$`d_x,e_y`$ for pairs attaching $x,y$ respectively to labels
of $T$ at the indicated lengths. They exist by the bounds
and the exclusion of $`|x-y|`$. Write $`d_0,e_0`$ for the old
edges. Use $`h_L,h_R`$ for length-$h$ pairs of labels of $T$
crossing the two cuts, $`h_x,h_y`$ for attachments at $x,y$.

In the forests missing 1 make these changes at $`(d,e,h)`$.

```math
\begin{aligned}
(d_0,e_0,h_y)&\to(d_x,e_0,h_y)\to(d_x,e_0,h_L)
  \to(d_x,e_y,h_L)\\[2pt]
 &\to(d_x,e_y,h_R)\to(d_0,e_y,h_R)
  \to(d_0,e_y,h_x)\to(d_0,e_0,h_x).
\end{aligned}
```

All triples give forests. In the second and third triples we
use the cut at $d$, in the sixth and seventh the cut at $e$.
In the two middle triples we join two of $`L,C,R`$ and hang
$x,y$ from any of the three trees. Every exchange has at least
one side with no isolated labels, a contradiction. Therefore
$C$ is a singleton. This proves the cut bound, since a third
edge cannot meet both at a vertex of degree two.

**Consequence.** *For $`h=2`$ put $`D=\min(D_x,D_y)`$. Of
the edges of $T$ of lengths $`3,\ldots,D`$, at most five are
not pendant.*

Indeed all the length-two pairs on the labels of $T$ form
at most four paths, by deleting $x,y$ from the parity paths.
Deleting all edges of $T$ whose cuts none of these pairs cross
leaves at most four trees, so deletes at most three edges.
The other nonpendant edges are covered by the cut bound.

#### A shortest gap at length two

Choose a bad lock missing $`1,2`$ with $`x<y`$ minimizing
$`y-x`$. Put $`z=x+2`$, $`w=y-2`$. These are strictly between
$x$ and $y$. The following combination is impossible.

- Both $z$ and $w$ are leaves of $T$.
- For the length at $z$ there is a pair from $x$ to a label
  of $T$ other than $`z,w`$. For the length at $w$ there is
  such a pair from $y$.

Suppose first $`z\ne w`$. Write $`d_0,e_0`$ for the two leaf
edges and $`d_x,e_y`$ for the indicated alternatives. Starting
with $T$ and $`xz`$, change $`d_0`$ to $`d_x`$, then $`xz`$
to $`yw`$, then $`e_0`$ to $`e_y`$. The first and last moves
keep the same label isolated. The middle move exchanges the
isolated labels $y$ and $z$ at length 2, so preserves the
mark by minimality. Make the symmetric changes starting with
$T$ and $`yw`$. The results agree except for length 2, and this
last exchange swaps $z$ and $w$, again too close to change
the mark.

If $`z=w`$ just one of the alternative pairs suffices. With
$`xz`$ present change $`d_0`$ to $`d_x`$, then $`xz`$ to
$`yz`$, then $`d_x`$ back to $`d_0`$. After the middle move
the separate piece is the pair $`yz`$, so the last two moves
also preserve the mark. This completes the contradiction.

#### A forced spoke at the shortest gap

There is a more restrictive test at the same shortest gap.

**Spoke theorem.** *If all bad locks have two singleton ends,
take one missing $`1,2`$ with $`x<y`$ minimizing $`g=y-x`$.
Up to reflection,*

```math
 y\le N/2,\qquad \{y-1,N\}\in T.
```

*This holds with $x,y$ fixed through arbitrary slides in $T$,
in the indicated orientation.*

We can assume $`N\ge11`$ by the finite checks.
Call a prefix with lengths above 2 **constant** if all forests
obtained by inserting length 2 have the same mark. A nonconstant
prefix must have two singleton trees, at distance at least $g$.
In particular $`g\ge3`$.

Put $`v=x+1`$, $`w=y-1`$. Orient $T$ toward 0 and let $d,f$ be
the lengths of the parent edges of $v,w$ respectively. We show
that we cannot have both

```math
 d\le D_x,\qquad f\le D_y .
```

This proves the result. Indeed if $`f>D_y`$, then
$`D_w=D_y+1`$ and the only possible edge is $`wN`$, with
$`y\le N/2`$. The case $`d>D_x`$ is its reflection. The two
exceptions cannot coexist. Slides in $T$ keep both marks,
by retaining either attachment of length 2 throughout.

**The two orders.** Suppose both inequalities hold. Change $d$
to a pair at $x$ and $f$ to a pair at $y$, in either order.
Deleting the two old edges from $T$ leaves three trees $`V,W,R`$
rooted at $`v,w,0`$. The final prefix simply attaches $x,y$
to these, possibly one through the other. It is constant,
since only $v,w$ could be isolated, and $`w-v<g`$.

Start with a forest with $x$ isolated, $y$ attached by length 2.
Make the change at $d$. This preserves the mark since the only
possible new isolated label is $v$, adjacent to $x$. The new
prefix is constant, since only $v,y$ could be isolated and
$`y-v<g`$. To continue we reset length 2 as follows.

- If the new pair is not $`xy`$, choose a length-two pair
  joining the two trees other than $y$. This is possible by
  the [projection with one label removed][punct]. Indeed on
  deleting $y$ the forest has lengths 3 through $N$ and its
  only possible isolated label is $v$, neither 1 nor $`N-1`$.
- If the new pair is $`xy`$, then $`d=g`$, so the old edge
  was pendant by the cut bound argument. It hung $v$ alone.
  Use the pair from $v$ to $`x-1`$, leaving $`xy`$ separate.

[punct]: unit-edge.md#projecting-layer-1

Now change $f$ to its pair at $y$. This gives a forest. In
the first case $y$ was isolated. In the second, $`xy`$ was a
separate piece and $`f\ne g`$. In that case the mark persists
since there was no isolated label before the change. In the
first case the mark persists unless the new isolated label
is $v$, since $w$ is adjacent to $y$.

Make the symmetric argument starting with $y$ isolated and
changing $f$ first. If both orders preserve the marks, the
constant final prefix gives the contradiction.

**Nested cuts.** Consider the exception in the first order.
For $v$ to be isolated at the end we need $`V=\{v\}`$.
Also $v$ was not isolated just before changing $f$, so the
old edge of length $f$ must join $v$ to $w$. Thus
$`f=g-2\ge3`$. If either $`x-1`$ or $`x+3`$ belongs to $R$,
use its pair with $v$ in resetting length 2. It joins $V$
to $R$ while $W$ is still attached to $V$, and keeps $v$
from being isolated. So suppose both belong to $W$.
In particular $`|W|\ge3`$ and both original cuts are
nonpendant. The exception in the opposite order would be
the reflected situation.

If $`d\le D_y`$, we can interchange which length goes to
which label. Send $f$ to $x$, possible since $`f=g-2`$,
and $d$ to $y$. The first change in each order now gives a
forest without isolated labels, and a constant prefix. When
changing $f$ first reset length 2 to $`\{v,x-1\}`$, crossing
the cut at $f$. Thus $v$ cannot end up isolated. When changing
$d$ first reset as before, leaving $x$ isolated. In the last
change the only possible new isolated label is $v$, adjacent
to $x$. These arguments apply since neither nonpendant edge
has length $g$. This again gives a constant final prefix with
both marks.

**A long parent edge.** It remains to handle $`d>D_y`$.
We claim the cut at $d$ is useful. Otherwise no length-two
pair in $T$ crosses from $`V\cup W`$ to $R$. Thus $x$ is
even since $`x-1`$ is on the side away from 0 and we can
step down by twos. Also $`x-2\in R`$. The other endpoint
of the parent edge at $v$ must be $`v+d>y+1`$ in $R$.
Stepping up by twos from $w$ shows that every label above $y$
of that parity belongs to $W$. Consequently $`x+d=v+d-1`$
belongs to $W$.

Take the two attachments of length 2, using $`\{x,x-2\}`$
for $x$. Change $d$ to $`\{x,x+d\}`$ in both forests. With
$x$ initially isolated we get a forest without isolated
labels. With $y$ initially isolated we still isolate $y$,
since $x$ now joins the two pieces of $T$. The new forests
differ only at length 2, so the two marks agree. This proves
the claim.

The cut at $f$ is useful too, by $`\{v,x-1\}`$. Consider
the first edge of $W$ on the path from $w$ to $`x-1`$.
If it does not already reach $`x-1`$, its cut is also useful
by the same pair. Its length is at most $`D_y`$, since the
only possible exception at $w$ would go to $N$ outside $W$.
Together with the cut at $d$ this contradicts the seven
exchanges, since these two edges are disjoint.

Thus $W$ contains $`\{w,x-1\}`$, of length $g$. This is a
pendant edge at $`x-1`$. Replace the edge of length $f$ in
$T$ by $`\{v,x-1\}`$. The resulting tree still gives a bad
lock with isolated labels $x,y$, now missing $`1,f`$.
Indeed, starting with $x$ isolated and $y$ attached by
length 2, change $f$ to a pair at $x$, then 2 to the
indicated pair. The intermediate forest has no isolated
label. Do the same with $x,y$ interchanged. The two final
marks differ.

But the edge of length $g$ is no longer pendant. On one
side it has $v$ and $`x-1`$, on the other at least two
members of $W$. This contradiction proves the spoke theorem.

The [check][singleton-lock-check] runs through 16,914 binary
markings of candidate isolated sets for $`5\le N\le21`$,
up to reversing the marks. This includes 302 uses of the
two-step argument at an even center. It also checks all 324
choices of attachment trees in the seven exchanges, and both
shortest-gap paths.

For the forced spoke the check enumerates all 42,812 trees $T$
over choices of $x,y$ with $`5\le N\le11`$ and $`y-x\ge3`$.
Of these, 1,914 have the indicated spoke in one orientation.
For the others it checks the marks by searching on contracted
trees, allowing a change of isolated label at length 2 whenever
the gap decreases. Freeing the gap length suffices in the
11,314 cases with a nonpendant gap edge. Freeing the two parent
edges suffices in all 29,584 remaining cases.

```sh
uv run scripts/graceful-sliding/check_singleton_locks.py
```

[singleton-lock-check]: ../../scripts/graceful-sliding/check_singleton_locks.py

#### The gap between two singleton ends

This theorem needs no assumption on the other bad locks.

**Gap theorem.** *Suppose a bad lock missing $`1,e`$ has the ends
$`\{x\},\{y\}`$. Then $`g=\lvert x-y\rvert`$ is an active length. In fact
there is a bad lock missing $`1,g`$ one of whose ends is $`\{x\}`$ or
$`\{y\}`$.*

**Proof.** Let $`x<y`$ and let $`T`$ be the third tree. Clearly
$`g\ne1,e`$. Suppose that $`g`$ is inactive. By the
[bridge test](locks.md#which-missing-lengths-could-fail) another bad lock
missing $`1,e`$ has $`xy`$ instead of $`e_g`$. Its ends are the two parts
$`U,V`$ of $`T-e_g`$, where $`0,N\in U`$. No pair of length 1 or $`e`$ joins
$`U`$ to $`V`$. All pairs of length $`e`$ from $`x`$ go to one part, and all
those from $`y`$ to the other.

Since no unit pair joins the parts, $`[0,x-1]`$ and $`[y+1,N]`$ are in $`U`$.
So $`V=[x+1,y-1]`$.

- If $`e<g`$, then $`x-1`$ and $`x-1+e`$ are in different parts, a
  contradiction.
- If $`e>g`$, no label of $`V`$ has a neighbor at distance $`e`$ in $`[0,N]`$.
  From $`x+1`$ and $`y-1`$ we get $`x+e\ge N`$ and $`y\le e`$. Since $`x`$ and
  $`y`$ take $`e`$, this leaves $`x+e=N`$ and $`y=e`$. Their only neighbors at
  this distance are $`N`$ and 0, both in $`U`$, a contradiction.

The bridge test only exchanges length $`g`$ while $`x`$ or $`y`$ hangs by
$`e`$ from a part of $`T-e_g`$. One of these exchanges must change the mark. In
it the other one of $`x,y`$ is an end, since the pair $`xy`$ has length
$`g`$.

At the **largest** active length $`e`$ we get $`g<e`$.

#### Cuts of the third tree that cannot occur

Keep a bad lock with the ends $`\{x\},\{y\}`$, missing $`1,e`$, with the third
tree $`T`$. Let $`k\ne1,e`$ and let $`e_k`$ split $`T`$ into $`P`$ and $`Q`$. A
*neighbor* at distance $`\ell`$ is any label at this distance. As above, mark
each forest missing 1 by its completions. If all bad locks missing $`1,\ell`$
have two singleton ends, an exchange of length $`\ell`$ can only change the mark
if both forests isolate a label, and these labels differ.

**Separation lemma.** *Suppose every bad lock missing $`1,e`$ or $`1,k`$ has two
singleton ends. If $`x`$ has a neighbor at distance $`e`$ in $`P`$ and one at
distance $`k`$ in $`Q`$, then $`P`$ is a single label, and its distance from
$`y`$ is not $`e`$. The same holds with $`x`$ and $`y`$ interchanged.*

**Proof.** Start with $`T`$ and $`x`$ hanging from $`P`$ by $`e`$, so that
$`y`$ is isolated. Slide $`e_k`$ to the pair from $`x`$ to $`Q`$. This still
isolates $`y`$. Then move the edge of length $`e`$ from $`x`$ to a pair at
$`y`$. This gives a forest without isolated labels if $`y`$ hangs from $`P`$.
Otherwise $`y`$ hangs from $`Q`$ and we use $`\lvert P\rvert\ge2`$. Finally
put $`e_k`$ back. Every step keeps the mark. But we now have $`T`$ and $`y`$
hanging by $`e`$, which has the other mark.

For the rest of this section suppose that all bad locks missing 1 have two
singleton ends. Two consequences restrict **every** tree that slides inside
$`T`$ can reach.

**Path between two neighbors.** *If $`x-e`$ and $`x+e`$ are in $`T`$, every edge
on the path between them in $`T`$ is longer than $`D_x`$ or hangs one of these
two labels as a leaf.* Indeed let $`k\le D_x`$. For $`k=g`$ the edge is pendant
by the [cut bound argument](#two-cuts-of-the-remaining-tree). Otherwise $`x`$
has a neighbor at distance $`k`$ on one side of the cut and one at distance
$`e`$ on the other. So the lemma applies. The same holds for $`y`$.

**A leaf next to the gap.** *Let $`z`$ be $`x`$ or $`y`$ with $`z\pm e\in T`$
and $`2z+e\le N`$. Then $`z+e`$ is a leaf of $`T`$, or $`T`$ contains
$`\{z-e,z+e\}`$ and $`z-e`$ is a leaf.* Edges longer than $`D_z=N-z`$ join
labels below $`z`$ to labels above $`N-z`$. None of them meets $`z+e`$. So the
first edge on the path from $`z+e`$ to $`z-e`$ is pendant at one of these two
labels.

For $`e=2`$ this holds for both $`x`$ and $`y`$, apart from labels equal to 1
or $`N-1`$ and labels within $`1/2`$ of the center, after reflection if
necessary.

**Two leaves.** *Let $`e=2`$ and let $`T`$ have more than five labels. Let
$`b_1,b_2,f_1,f_2`$ be different leaves of $`T`$ such that the edge at $`b_i`$
can slide to $`\{b_i,f_i\}`$. Suppose the edges at $`f_1,f_2`$ have lengths at
most $`\min(D_x,D_y)`$. Then for some $`i`$ no pair of length 2 in $`T`$ joins
$`\{b_i,f_i\}`$ to another label.* Otherwise make both slides. The edges at
$`f_1,f_2`$ now give two useful cuts. By the [cut
bound](#two-cuts-of-the-remaining-tree) they meet at a label of degree two, so
$`T`$ has only five labels.

**Inactive lengths.** The next lemma needs less. *Suppose only that every bad
lock missing $`1,e`$ has two singleton ends. Let $`k\le\min(D_x,D_y)`$ be
inactive.*

1. *If $`P`$ and $`Q`$ both have at least two labels, no pair of length $`e`$
   joins them.*
2. *If one of them is a single label $`b`$, its distances from $`x`$ and $`y`$
   are not $`k`$. Suppose also that $`x,y,b`$ have neighbors at distance
   $`e`$ in $`T-b`$. Then there is a bad lock missing $`1,e`$ with the ends
   $`\{x\},\{b\}`$ or $`\{y\},\{b\}`$. Its third tree is $`T-b`$ with the
   other one of $`x,y`$ hanging by $`k`$.*

**Proof.** We have $`k\ne g`$ by the gap theorem, so $`x,y`$ have neighbors in
$`T`$ at distance $`k`$. Exchanges of length $`k`$ keep the mark.

In part 1 let $`pq`$ be such a pair. Start with $`x`$ hanging by $`e`$. Move the
edge of length $`k`$ to $`y`$, which leaves no isolated label. Then move the
edge of length $`e`$ to $`pq`$. This gives $`T-e_k+pq`$ with $`y`$ hanging by
$`k`$, and it has the same mark. Starting with $`y`$ we get the same tree with
$`x`$ hanging by $`k`$. These two forests differ only at $`k`$, a contradiction.

In part 2 first suppose $`\lvert b-y\rvert=k`$. Start with $`x`$ hanging by
$`e`$ and slide $`e_k`$ to $`by`$. No label is isolated. Move the edge of length
$`e`$ to $`y`$. Since $`k\ne e`$ it goes to $`T-b`$. Then slide the edge of
length $`k`$ back to $`b`$. So the two marks agree, a contradiction. The case
$`\lvert b-x\rvert=k`$ is the same. Now hang all three labels from $`T-b`$ and
write $`(x{:}e,b{:}k)`$ if $`y`$ is isolated, and so on. In

```math
\begin{aligned}
(x{:}e,b{:}k)&\to(x{:}e,y{:}k)\to(b{:}e,y{:}k)\to(b{:}e,x{:}k)\\[2pt] 
 &\to(y{:}e,x{:}k)\to(y{:}e,b{:}k)
\end{aligned}
```

the mark changes at the second or the fourth step. These exchange length $`e`$
between $`x,b`$ and between $`b,y`$.

#### Forests missing length 1

Consider the forests with two trees on $`[0,N]`$ that use each length from 2 to
$`N`$ once. Join two of them if they differ at just one length, unless both
isolate a label and these labels are different.

**Forest claim (false).** *For $`N\ge6`$ this graph is connected.*

The [counterexample](counterexample.md#consequences-for-locks) with
$`N=52`$ gives a nonconstant marking of these forests. It can change
only when one isolated label replaces another. Thus it is constant on
each component of this graph. In particular, opening all locks missing
1 with an end of at least two labels would still leave the two marks
separate. The [checker](#checking-locks-with-two-singleton-ends)
verifies the claim for $`6\le N\le11`$. It fails for $`N=5`$ too.

Suppose again that all bad locks missing 1 have two singleton ends.
There are two natural choices of a lock to study.

- *Missing 1, 2 with the smallest gap.* Here we have the [forced
  spoke](#a-forced-spoke-at-the-shortest-gap) $`\{y-1,N\}`$, which cannot slide.
  For $`N\le12`$ slides inside $`T`$ always lead from it to a cut that the
  separation lemma excludes, or to an edge of length $`g`$ that is not pendant.
  By the same theorem $`y\le N/2`$. If also
  $`2y<N-1`$, the label $`y+2`$ is a leaf in all these trees, or $`y-2`$ is a
  leaf joined to it. Moreover, at most five edges of lengths
  $`3,\ldots,N-y`$ are not pendant. So consider the slides that hang one leaf
  from another.
- *Missing 1 and the **largest** possible $`e`$.* For $`N\le12`$ every such lock
  opens if we assume only that the locks missing 1 with a larger $`e`$ or a
  larger end do.

#### Keeping an edge away from the extremes

Here is a projection in which the marks can only change at a more
restricted set of exchanges. We need two missing lengths. Take
$`N\ge25`$ and use the forests $`P`$ of lengths $`3,\ldots,N`$ with
**at least two nonsingleton trees**. Equivalently, there is some edge
in a tree missing $`0,N`$. We call such an edge a witness here.

**Connectivity lemma.** *These forests are connected by changing one
position at a time. For each specified witness the forests keeping that
witness are connected too.*

**Proof.** Fix a witness $`uv`$ of length $`k`$. Omit it and the longest
edge, and identify $`0,N,u,v`$ to one vertex. The required condition
on the remaining choices is exactly that they form a forest after this
identification. Indeed, on undoing the identification the four labels
must be in separate trees. There are $`N-4`$ remaining colors and the
full graphic rank is $`N-3`$.

For $`s`$ of these colors the rank is at least

```math
 \min(2s-2,N-3)
```

by the [rank bound](locks.md#forests-with-a-missing-length) with just
$`0,N`$ identified. This gives a surplus of one for $`s\ge3`$. A single
length $`d`$ has rank at least $`N+1-d-3`$ by the residue paths, so
rank at least two except possibly for $`d=N-3,N-2,N-1`$. For these
three lengths the pairs are disjoint before identification. At
$`N-3`$ at most two pairs can disappear, and the remaining ones are
independent. Hence only the last two lengths can have rank one, and
no length has rank zero since we have a forest with this witness.

A tight pair of colors, of rank two, can only use the last three
lengths. Indeed at $`N-4`$ the five positions still have rank five
after identifying $`0,N`$, since these lie in different residue
classes. The positions of $`N-3`$ together with those of either
longer length have rank at least five before identifying $`u,v`$ with
the root. Indeed, after identifying $`0,N`$, length $`N-3`$ joins
$`3,N-3`$ to the root and gives the two disjoint pairs
$`\{1,N-2\},\{2,N-1\}`$. Either longer length increases the rank.
For $`N-2,N-1`$ the union joins $`1,2,N-2,N-1`$ to the root. Rank two
therefore requires $`u,v`$ among these four. Since $`k\ge3`$, these
use opposite sides and length $`N-1`$ or $`N-2`$ has rank one.

Thus whenever there is a tight set of colors there is a rank-one
color. Its nonloops are interchangeable. Fix one and contract it.
There can only be tight singletons now, by the surplus for triples
and larger sets. Contract again if needed. The [rank surplus
argument](extensions.md#connectivity-from-the-rank-surplus) proves
connectivity for the remaining choices.

To pass between witnesses, use an auxiliary pair $`ab`$ of interior
labels in $`[7,N-7]`$ disjoint from both proposed witnesses, of
length at least three different from both their lengths. Such a pair
exists for $`N\ge25`$. Indeed at least eight labels remain, and from
the first of them at most four larger labels are forbidden. For either
witness $`uv`$ we can keep it and $`ab`$ in distinct nonroot trees.
Identify all six labels including $`0,N`$ and omit the three specified
edges. For $`s\ge4`$ of the $`N-5`$ remaining colors the rank bound
$`\min(2s-4,N-5)`$ suffices for Rado's theorem. For $`s\le3`$, if a
length is at most $`N-7`$, it alone has rank at least three by the
path count. For the last six lengths the positions are disjoint at
each length. Here $`a,b`$ have no effect, so the rank bounds for the
original witness suffice. This proves the lemma.

By the projection lemma below, if two marks occur on this graph,
there is a bad lock in which length two cuts the third tree into two
nonsingleton pieces. Indeed at an exchange changing the mark we can
insert a common pair of length two. It must join the two nonsingleton
trees, since both isolated labels must still be isolated before the
two positions at the exchanged length are restored.

If only one mark occurs, then in every forest missing 1 of the other
mark the tree missing the extremes is a singleton or just the edge of
length two. Indeed, any other edge there would still be a witness on
deleting length two.

#### At most one isolated label

The restriction on the exchange extends to longer prefixes. Keep the
hypothesis that all bad locks missing 1 have two singleton ends. For
$`r\ge1`$ take the prefixes with $`r`$ free lengths in which at most
one tree is a singleton.

**Projection lemma.** *Such a prefix has just one mark on its
completions. Suppose that two such prefixes $`P,P'`$, differing only at
length $`d>r`$, have different marks. Then their common edges give
$`r`$ nonsingleton trees and two isolated labels $`x,y`$, with*

```math
 |x-y|>r,\qquad |x-y|\ne d .
```

*For $`r\ge2`$, for each of $`x,y`$ all its neighbors at the distances*

```math
 2,\ldots,r,\ d
```

*belong to one of the nonsingleton trees.*

**Proof.** Use induction starting with the rule for forests missing 1.
Adding any allowable pair of length $`r`$ to a prefix with $`r`$ free
lengths still leaves at most one isolated label. Two choices cannot
isolate different labels, so their marks agree by induction.

For the second assertion use a common pair of length $`r`$, by
[common extension](locks.md#forests-with-a-missing-length). The
induction hypothesis forces different isolated labels even after the
addition, so the original prefixes already isolated $`x,y`$, one each.
The two $`d`$ positions therefore each join one of these to a remaining
tree. There could for now be a third isolated label $`z`$ if both
positions meet it. By induction $`|x-y|\ge r`$ and $`|x-y|\ne d`$.
Equality with $`r`$ is impossible since the pair $`xy`$ itself would
work on both sides.

Use the union of the two prefixes, including both positions of length
$`d`$. It is a forest with $`r`$ trees. Each position attaches one
of $`x,y`$. Suppose a pair at $`x`$ of length $`j\in[2,r]`$ joins
different trees of this forest. We claim we can include this pair and
complete the union to a tree using lengths $`2,\ldots,r`$ once each.
Then removing either position of length $`d`$ gives two forests
missing 1 whose marks must still disagree. But $`x`$ is no longer
isolated in either, impossible.

To prove the claim take the pair, then use descending lengths skipping
$`j`$. At a step $`s`$ we have $`s`$ trees, or $`s-1`$ if $`j<s`$.
If no join is possible, each residue class modulo $`s`$ lies in one
tree. The first count is impossible since length $`s+1`$ has been
used. For the second count, all but two of the $`s`$ residue classes
form separate trees. Each has at least two labels, since the common
forest had at least $`r-1`$ nonsingleton trees, giving $`N+1\ge2r`$.
A residue class with $`b`$ labels forming its own tree requires $`b-1`$
edges with only the $`b-2`$ lengths $`2s,\ldots,(b-1)s`$ available.
So it must use both copies of $`d`$. This is impossible even for
a single such class, since it would then contain $`x`$ and its
neighbor at distance $`j<s`$. There is at least one such class since
$`s>j\ge2`$.

This excludes the third isolated label. The union would have a tree
on $`x,y,z`$, whereas a neighbor of $`x`$ at distance 2 cannot be
$`z`$ or $`y`$. Finally the position of length $`d`$ at $`x`$ can be
changed to any other such position without changing the mark. The label
$`y`$ stays the same. Applying the conclusion with $`j=2`$ shows that
all these $`d`$ neighbors must lie in the same tree. The argument at
$`y`$ is identical.

**A further cut.** Write $`Q`$ for the common forest and take $`r\ge2`$.
Delete any edge $`e_k`$ of $`Q`$ that leaves two nonsingleton pieces
of its tree. For each of $`x,y`$ the neighbors at distances $`k,d`$
must still be in a single tree if neighbors at distance $`k`$ exist.

Indeed, suppose $`x`$ has neighbors at these two distances in different
trees after the deletion. Use that choice at $`d`$ for the prefix
isolating $`y`$. In both prefixes change $`e_k`$ to the pair at $`x`$.
These are forests. One still isolates $`y`$, and the other isolates
no label. So each has retained its mark by the lemma. Yet they differ
only at length $`d`$ and cannot have different marks, a contradiction.
If $`k=|x-y|`$, use the pair $`xy`$ instead. Both new prefixes have
no isolated label, again impossible.

Thus all the $`d`$ neighbors of $`x`$ lie together even after deleting
**all** such edges of lengths at most $`D_x`$. The same holds at $`y`$.
This gives the [separation
lemma](#cuts-of-the-third-tree-that-cannot-occur) for nonsingleton
pieces before the shorter edges have been chosen.

#### The longest missing spoke

There is also a restriction that uses no choice of a bad lock. Suppose
there are two marks and every bad lock missing 1 has two singleton
ends. For a forest missing 1 put $`b_j=1`$ if $`e_j=\{0,j\}`$ and
$`b_j=0`$ otherwise. Call the former lengths *correct*. Take the mark
opposite the star at 0. Among the forests with this mark maximize

```math
 (b_N,b_{N-1},\ldots,b_2)
```

lexicographically. Thus gaining a spoke pays for losing any number of
shorter spokes. Write $`q`$ for the longest incorrect length, which exists
since the star with its unit edge removed has the other mark.

**Theorem.** *Every maximizer has an isolated label $`h`$. Moreover*

```math
 N-q<h<q.
```

*Put $`D=\max(h,N-h)`$. The edges of lengths above $`D`$ form a single
tree on their endpoints. Every incorrect length at most $`D`$ hangs
a leaf from that tree or from a correct spoke.*

**Proof.** We can change any one position that leaves a forest, keeping
the mark if either forest has no isolated label or if the isolated
labels agree or are adjacent. This is where we use the hypothesis on
bad locks. If the tree $`B`$ avoiding $`0,N`$ has at least two labels,
take $`j>1`$ in it and put $`e_j`$ at $`\{0,j\}`$. Adding this pair joins
the two trees, so we can remove the old edge, gaining a spoke. Thus
$`B=\{h\}`$.

Root the other tree at 0. For every $`2\le k\le D`$ we can move $`e_k`$
to a pair at $`h`$. If the branch below it has at least two labels,
the new forest has no isolated label. Indeed $`k<N`$ so the other
side contains $`0,N`$. This gives two rules.

1. Every incorrect $`k\le D`$ hangs a leaf. Otherwise we keep or
   improve the word and get a forest without an isolated label.
2. Below a correct $`k\le D`$ every label is at most $`k`$. Otherwise
   make the move and then gain a spoke at a larger label of the
   branch. This works whichever side $`h`$ joins.

Consider the forest formed by the edges longer than $`D`$ on their
endpoints. Any component missing $`0,N`$ would have to hang by a
shorter edge. By rule 1 it is a correct spoke at some $`k\le D`$.
The longer edge incident to $`k`$ goes to a larger label, contrary
to rule 2. The description of the shorter incorrect edges now follows
from rule 1.

Suppose $`q\le D`$. The labels above $`q`$ hang directly from 0. Any
other label $`v`$ apart from 0 and $`h`$ without a correct spoke is a
leaf on some incorrect length $`c\le q`$. We must have $`v<c`$. For
$`v=c`$ we could slide to $`\{0,v\}`$. For $`v>c`$, move $`e_c`$ to
$`\{v-c,v\}`$. If $`v-c=h`$ this gives a pair as $`B`$ without losing
a spoke. Otherwise $`v-c`$ is now a parent, so by rule 1 it has a
correct spoke, contrary to rule 2.

It follows that $`h=q`$. Also $`q\ge3`$ and $`q-1`$ is correct.
Otherwise $`q-1`$ hangs by $`q`$, and moving that edge to $`\{0,q\}`$
exchanges adjacent isolated labels, gaining a spoke. This includes
$`q=2`$.

Now move $`e_{q-1}`$ to $`\{1,q\}`$. If 1 is below this spoke, the
new $`B`$ contains $`1,q`$ and we can gain the spoke at $`q`$.
Otherwise the new $`B`$ is the old branch at $`q-1`$, so even if it
is a singleton we keep the mark by adjacency. The edge at 1 in the
original forest had some length $`c`$. If $`c=q`$, slide it to
$`\{0,q\}`$. Otherwise put it at $`\{q-1,q-1+c\}`$ if this pair fits,
or at $`\{q-1-c,q-1\}`$. Indeed $`c\le q-2`$. The piece $`\{1,q\}`$
cut off by this move is now in $`B`$, whichever part the old $`B`$
joined. We have no isolated label, so we can gain the spoke at $`q`$
again. This proves the theorem.

#### A label that never appears in the unit cut

Keep the two marks, the hypothesis on locks and the longest missing
spoke $`q`$ above. Put $`t=N-q`$. In the opposite mark to the star,
keep only the spokes longer than $`q`$ fixed. Call this family of forests
$`\mathcal F`$. There is no requirement to keep any shorter spoke.
Write $`B`$ for the tree missing the extremes. The previous theorem
gives $`q\ge t+2`$.

**Exclusion lemma.** *In every forest in $`\mathcal F`$ we have
$`q\notin B`$.*

If $`B`$ contains $`q`$ and is not a singleton, changing $`e_q`$ to
$`\{0,q\}`$ gives a forest of the same mark, impossible by our choice of
$`q`$. Suppose then that $`q`$ is isolated. Root the other tree at 0
and let $`d`$ be the length to the parent of $`q-1`$. The edge of length
$`q`$ joins a label at most $`t`$ to a label above $`q`$, so
$`2\le d\le q-1`$. Move $`e_d`$ to $`\{q-d,q\}`$. This keeps the mark.
Indeed, if the new forest isolates a label, it can only be $`q-1`$,
adjacent to the old one.

Now $`q`$ belongs to the tree of 0, since otherwise it is in $`B`$
together with $`q-d`$. Take the parent edge of $`q-d`$ in this tree.
Its length $`k`$ is at most $`q`$. For $`k=q`$ the branch contains $`q`$,
so the slide to $`\{0,q\}`$ works. For $`k<q`$ move the edge to
$`\{q-1-k,q-1\}`$, using $`q-1\in B`$. This puts $`q-d,q`$ together
in the new $`B`$, again impossible.

**Consequence.** *If $`B`$ meets $`[1,t]`$ it is a singleton. In that
case each label of $`[1,t]`$ can in turn be isolated in $`\mathcal F`$,
and the remaining labels of this interval and $`q`$ are all leaves.*

Indeed, if $`x\in B\cap[1,t]`$, any length $`k\le q`$ can be used at
$`x`$. For any $`z\in[1,q]\setminus B`$ take its parent edge and move
it to a pair at $`x`$. This gives a forest, putting the whole branch at
$`z`$ in the new tree missing the extremes. With $`z=q`$ it must change
the mark, so $`B=\{x\}`$ and $`q`$ is a leaf. With $`z\le t`$, a branch
of at least two labels would keep the mark and contradict the singleton
conclusion. Taking $`z`$ adjacent to $`x`$ now lets us walk the isolated
label through the interval.

#### A longest staircase in one mark

We can exclude **both** ends at once by letting the fixed edges form
any [staircase](staircases.md#staircases-and-token-classes). Still
assume every bad lock missing 1 has two singleton ends. Take a longest
staircase among all forests missing 1 with the mark opposite the star.
Keep this prefix fixed and consider all forests in that mark with the
prefix. Let $`m`$ be the longest free length. In the original labels
$`[0,N]`$, write $`[a,b]`$ for the $`m`$ labels outside the prefix
tree, with $`a\ge1`$ and $`b<N`$. We have $`m\ge2`$, since a complete
staircase reaches the star by the staircase extensions. In particular
$`e_m`$ cannot occupy either position extending the staircase.

Write $`I`$ for the union of the sets $`B`$ in these forests and put

```math
 \alpha=\min I,\qquad \beta=N-\max I,\qquad
 D=N-\alpha,\qquad w=N-\alpha-\beta+1,
```

reflecting if necessary to take $`\alpha\le\beta`$. Here reflection
may simply be used to rename the labels in the argument. The mark of
the reflected trees need not be specified.

**Theorem.** *In this family of forests the following hold.*

1. *Neither $`a`$ nor $`b`$ is in $`I`$. We have $`D<m`$. Whenever
   $`\alpha\in B`$, the edge $`\{\alpha-1,N\}`$ is present. At the other
   end, $`N-\beta\in B`$ forces $`\{0,N-\beta+1\}`$. In particular
   $`\alpha,\beta\ge2`$.*
2. *Every $`B`$ with at least two labels lies in $`[N-w,w]`$.*
3. *When $`\alpha\in B`$, we have $`B=\{\alpha\}`$. The edges of lengths
   greater than $`D`$ form one tree $`K`$ on their endpoints. Of the
   labels outside $`[\alpha,N-\beta]`$, exactly $`\beta-1`$ are outside
   $`K`$. They are all leaves. In fact **every** label outside
   $`[N-w,w]`$ and outside $`K`$, apart from $`\alpha`$, is a leaf.*

**Proof.** Contract the prefix to the root. To exclude $`b`$ use the
[exclusion lemma](#a-label-that-never-appears-in-the-unit-cut) in
coordinates translated to $`[1,m]`$. There is just one extra case to
check. If $`b`$ is isolated and $`b-1`$ has parent length $`m`$, move
$`e_m`$ directly to $`\{a-1,b\}`$. This keeps the mark since only
$`b-1`$ could become isolated. Reflect to exclude $`a`$.

We use the following observation repeatedly. If $`x\in B`$ and
$`z\in[a,b]\setminus B`$ has parent length $`k\le\max(x,N-x)`$, we
can change $`e_k`$ to a pair at $`x`$. This puts $`z`$ and its entire
branch in the new $`B`$. It keeps the mark if either $`B`$ has at
least two labels, or the old and new isolated labels are adjacent.

Take $`x=\alpha`$ and $`z=\alpha-1`$. By minimality of $`\alpha`$,
the parent length must exceed $`D`$, forcing $`\{\alpha-1,N\}`$.
Thus $`D<m`$. Reflect for the other end. If $`|B|\ge2`$ and $`x\in B`$,
each of the $`m-w`$ labels of $`[a,b]`$ outside $`[\alpha,N-\beta]`$
must have parent length greater than $`\max(x,N-x)`$. There are only
$`m-\max(x,N-x)`$ such lengths, proving part 2.

Since $`w=D-\beta+1<D`$, now take $`B=\{\alpha\}`$. Every position of
every length above $`D`$ has both labels outside $`[\alpha,N-\beta]`$.
If some component of these edges missed the root, the parent edge of
its top label would have length at most $`D`$. Moving that edge to
$`\alpha`$ would put the component in $`B`$ without changing the mark.
Thus $`K`$ is connected. It contains $`\alpha+1`$ labels, leaving
$`\alpha+\beta-(\alpha+1)=\beta-1`$ outside it and outside the interval.
For any nonleaf outside $`K`$ we can again move its parent edge to
$`\alpha`$. The new $`B`$ has at least two labels, so the nonleaf
belongs to $`[N-w,w]`$ by part 2.

#### Every unit cut isolates a label

**Theorem.** *In the same family, $`4\alpha\ge N+4`$. Every $`B`$ is
a singleton. When $`B=\{\alpha\}`$, each length $`2,\ldots,D`$ joins a
leaf to $`K`$, and every possible neighbor of that leaf at that distance
belongs to $`K`$.*

**Proof.** Take a forest with $`B=\{\alpha\}`$. Call the distance of a
label from the nearer extreme its index. All labels in $`K`$ have index
less than $`\alpha`$.

Any label outside $`K`$ and $`[N-w,w]`$, except $`\alpha`$ itself,
is a leaf attached **directly** to $`K`$. Indeed if its parent too were
outside $`K`$, moving the parent edge of that parent to a pair at
$`\alpha`$ would give a nonsingleton $`B`$ containing this label. The
same argument after sliding the leaf to any other neighbor at its
length shows that all such neighbors belong to $`K`$. A neighbor at
$`\alpha`$ itself would allow us to make a pair in $`B`$ containing
$`\alpha`$.

Suppose $`N\ge4\alpha-3`$. The labels of indices $`0,\ldots,2\alpha-2`$
make two disjoint intervals. They miss $`[N-w,w]`$, since
$`N-w=\alpha+\beta-1\ge2\alpha-1`$. Put

```math
 t=N-(2\alpha-2)-(\alpha-1)=N-3\alpha+3 .
```

We count leaves requiring lengths in $`[t,D]`$. There are just
$`2\alpha-2`$ such lengths.

- Among the labels of indices $`\alpha,\ldots,2\alpha-2`$ there are
  $`2\alpha-3`$ leaves, allowing for the isolated label. Each needs
  length at least $`t`$. Indeed take its neighbor in $`K`$ toward the
  middle, meaning on the side of the leaf away from the nearer extreme.
  This neighbor, if in range, is in the other interval, at distance at
  least $`t`$. If out of range we have an even larger length.
- Among the labels of indices below $`\alpha`$ there are
  $`2\alpha-(\alpha+1)=\alpha-1`$ leaves. An attachment in the other
  interval again needs length at least $`t`$. In the same interval it
  has length at most $`\alpha-1`$. Equality would require the leaf to
  have index $`\alpha-1`$ and hang at the nearest extreme, since both
  extremes belong to $`K`$. But the second neighbor then has index
  $`2\alpha-2`$, outside $`K`$.

For $`\alpha\ge3`$ at most $`\alpha-3`$ leaves in the second group
can use lengths $`2,\ldots,\alpha-2`$. Thus at least two require the
longer lengths, one too many. For $`\alpha=2`$ we have
$`K=\{0,1,N\}`$. The leaf $`N-1`$ must hang on 1. But then the forced
edge $`\{1,N\}`$ can slide to $`\{0,N-1\}`$, a contradiction. This
edge is free, since $`1=\alpha-1\ge a`$.

This proves $`N\le4\alpha-4`$. Thus $`2(N-w)\ge4\alpha-2>N`$ and
$`[N-w,w]`$ is empty. Both the singleton conclusion and the description
of all the leaves follow.

#### Moving a leaf into the long tree

The extra freedom to slide some edges of $`K`$ improves the middle half
to the open middle third. Continue to take $`B=\{\alpha\}`$. Refer to
the intervals $`[0,\alpha-1]`$ and $`[D+1,N]`$ as the two sides. Every
edge of $`K`$ has one endpoint on each side.

**Exchange lemma.** *Suppose a leaf $`v`$ has two possible neighbors at
its length $`d`$, both on the same side as $`v`$. Write $`i`$ for the
index of $`v`$ and $`x,y`$ for the neighbors of indices $`i+d,i-d`$.
We can exchange $`v`$ with $`x`$. More precisely, a slide in $`K`$ after
choosing the parent of $`v`$ puts $`v`$ in $`K`$ in place of $`x`$, and
$`x`$ becomes a leaf on length $`d`$.*

Indeed $`x,y\in K`$ by the preceding theorem. Take the first edge on
the path from $`x`$ to $`y`$ in $`K`$, of length $`k`$. It is free, since
$`v`$ is outside the fixed prefix and $`x`$ is farther in on the same
side. Also $`k\le N-i-d`$, so $`v`$ has a neighbor $`z`$ at distance
$`k`$ on the opposite side.

Cut this edge of $`K`$ in thought. Attach $`v`$ by length $`d`$ to the
one of $`x,y`$ opposite $`z`$ and slide $`e_k`$ to $`\{v,z\}`$. The
isolated label has not changed. Hence the new long edges are again
connected on $`\alpha+1`$ labels. They gained $`v`$, so some old label
disappeared. It must have been a singleton of the cut in $`K`$. The
part containing $`y`$ also contains the opposite-side endpoint of the
cut edge. Thus $`x`$ disappeared, $`v`$ had been attached to $`x`$ and
the exchange is as claimed.

**Middle third theorem.** *We have $`3\alpha>N`$.*

Take a forest minimizing the sum of indices of $`K`$ over the choices
with $`B=\{\alpha\}`$. Suppose $`N\ge3\alpha`$. Consider each length

```math
 2\le d\le\lfloor\alpha/2\rfloor+1 .
```

Its leaf cannot be in $`[\alpha,D]`$. Indeed both neighbors there
would be in range, hence in $`K`$, one on each side. Their distance
would be at least $`D+2-(\alpha-1)=N-2\alpha+3`$, since $`D+1`$
cannot be in $`K`$. Its only possible long edge would use length
$`D+1`$, already taken by $`\{\alpha-1,N\}`$. But $`2d\le\alpha+2`$.

Thus the leaf is on one of the two sides. Its possible neighbors are
on the same side, by the distance between sides. Its index $`i`$ must
satisfy $`i<d`$, or the exchange lemma decreases the sum. Its neighbor
of index $`i+d`$ belongs to $`K`$. Hence

```math
 2i<i+d\le\alpha-1 .
```

There are at most $`j`$ labels outside $`K`$ of index at most $`j`$
for $`0\le j<\alpha`$. Indeed the $`j+1`$ longest edges form a forest on
at least $`j+2`$ of the $`2j+2`$ labels there. With
$`j=\lfloor(\alpha-2)/2\rfloor`$ we need room for
$`\lfloor\alpha/2\rfloor`$ leaves, a contradiction.

#### The first five leaf positions

In fact the interval allowed for the isolated label has bounded width.

**Theorem.** *Put $`s=N-2\alpha`$. Then $`s\le9`$. In a forest minimizing
the sum of indices as in the middle third theorem, for each
$`1\le i\le\lfloor s/2\rfloor`$, one label of index $`i`$ hangs by
length $`i+1`$ from the label of index $`2i+1`$ on its side. The other
label of index $`i`$ hangs from the opposite extreme by length $`N-i`$.*

**Proof.** We have $`s<\alpha`$. For every
$`2\le d\le\lfloor s/2\rfloor+1`$ the leaf on length $`d`$ is on one
of the two sides. Indeed $`d\le\alpha`$ so from $`[\alpha,D]`$ it would
need two neighbors in $`K`$, at distance at least $`s+3`$ from each
other. As before it can only hang on its own side and has index
strictly below $`d`$.

Thus for each $`j\le\lfloor s/2\rfloor`$, all $`j`$ lengths
$`2,\ldots,j+1`$ use leaves of index at most $`j`$. This attains the
bound of $`j`$ such labels outside $`K`$. Taking successive differences
proves the rule for the leaves. The $`j+1`$ longest edges use all the
remaining $`j+2`$ labels of index at most $`j`$. In particular the one
label of index $`j`$ among them has to use length $`N-j`$, proving the
spoke rule.

Suppose $`s\ge10`$. By symmetry say the leaf at index 1 is label 1.
It hangs on 3, so 3 hangs on $`N`$ by length $`N-3`$. This edge is free
since the free labels include 1 and 3. The label $`N-2`$ hangs on 0,
or hangs on $`N-5`$ which hangs on 0. In either case slide
$`\{3,N\}`$ to $`\{1,N-2\}`$. The new long edges would have to lose
a vertex of index greater than 1 and gain label 1, or fail to form a
tree on $`\alpha+1`$ labels. Both are impossible.

#### Removing the fixed prefix

The choice of a longest staircase can in fact be dropped. This also
gives a different formulation of the forest claim.

**Theorem.** *Under the same hypothesis on the two marks, **every**
forest missing 1 in the mark opposite the star has $`B=\{x\}`$, with*

```math
 |2x-N|\le9 .
```

*For $`M=\max(x,N-x)`$, the edges longer than $`M`$ form one tree.
All other edges hang leaves directly from this tree. All neighbors of
each such leaf at the length of its edge are in the tree.*

**Proof.** For each staircase prefix in the opposite mark let $`m`$
denote the number of free lengths, counting length 1. We prove in order
of increasing $`m`$ that all forests of this mark with this prefix
isolate a label $`x`$, with

```math
 \min(x,N-x)>N-m .
```

There is no such forest for $`m=1`$. For the induction, use $`[a,b]`$
as in the [longest staircase argument](#a-longest-staircase-in-one-mark).
By induction any forest in this family where $`e_m`$ extends the
staircase must isolate a label of index greater than $`N-m+1`$.

We show again that $`b\notin B`$. If $`b`$ lies in a nonsingleton
$`B`$, put $`e_m`$ at $`\{a-1,b\}`$. This keeps the mark and extends
the staircase. But if the resulting forest isolates a label it is an
endpoint of the removed edge, of index at most $`N-m`$.

Now suppose $`b`$ is isolated. As in the exclusion lemma, take the
parent edge of $`b-1`$, of length $`d`$. For $`d=m`$ move it to
$`\{a-1,b\}`$. Otherwise move it to $`\{b-d,b\}`$. In either case
the mark stays the same and $`b-1`$ is in the new $`B`$. This rules
out $`d=m`$ by induction, since $`N-b+1\le N-m+1`$. Otherwise
$`b-d,b`$ are in the root tree, by the nonsingleton case. For the
parent length $`k`$ of $`b-d`$ use $`\{a-1,b\}`$ if $`k=m`$, again
contradicting induction with $`b-1\in B`$. If $`k<m`$, put its edge
at $`\{b-1-k,b-1\}`$, giving the forbidden nonsingleton containing
$`b`$. Reflect to exclude $`a`$.

The rest of the longest staircase argument used only these exclusions.
It gives $`N-\alpha<m`$, and the [count of
leaves](#every-unit-cut-isolates-a-label) shows that every $`B`$ is a
singleton. This completes the induction.

Apply the [bound on the first leaf
positions](#the-first-five-leaf-positions) with just $`\{0,N\}`$
fixed. This gives the stated interval. In any one of the forests, an
edge of length at most $`M`$ cutting off a branch of two or more labels
could move to a pair at $`x`$, giving a nonsingleton in this mark.
Thus each hangs a leaf. Sliding one to a different parent gives the
same conclusion, and hanging it at $`x`$ would again give a nonsingleton.

#### Walking the isolated label through the middle

We can now use the short lengths even when $`s`$ is small. Work with
$`N\ge25`$, still assuming that every bad lock missing 1 has two
singleton ends. Use just the longest edge as prefix. Keep the notation
$`\alpha,D,s`$ with $`\alpha\le\beta`$. Thus $`s=D-\alpha\le9`$ and
$`\alpha\ge9`$ by the middle third theorem. Take a forest isolating
$`\alpha`$ and write $`K`$ for its tree of lengths above $`D`$.

**Walk lemma.** *We have $`s\ge2`$. For some
$`\lceil s/2\rceil\le b<s`$ we can walk the isolated label from
$`\alpha`$ to $`\alpha+b`$ in unit steps. Each step from $`x`$ to
$`x+1`$ moves just the original leaf edge of $`x+1`$ to hang $`x`$
instead. In the original forest the edge at $`\alpha+b+1`$ joins it
to 0.*

Indeed write $`M(x)=\max(x,N-x)`$. If no length above $`M(x)`$ meets
$`x+1`$, the [theorem without a prefix](#removing-the-fixed-prefix)
makes it a leaf. Its edge can move to a pair at $`x`$. This keeps the
mark by adjacency and must isolate $`x+1`$. Before we reach $`D`$ the
edge moved is the original one, by induction. These labels all started
as leaves at $`K`$ and the steps so far have changed only the edges of
earlier leaves.

The only way to stop is with $`x\ge N/2`$ and the edge
$`\{0,x+1\}`$. In fact we cannot even reach $`D`$. We would have to
stop there by the definition of $`\beta`$, but the edge of length
$`D+1`$ is still $`\{\alpha-1,N\}`$. This proves the lemma.

**Short lengths.** *Minimize the sum of the indices of $`K`$ among
forests isolating $`\alpha`$. For $`d=2,3,4`$ the leaf on length $`d`$
has index $`d-1`$ and its parent has index $`2d-1`$ on the same side.*

First, for $`2\le d\le6`$, if a leaf $`v`$ has two neighbors at this
distance, then

```math
 |2v-N|\le d .
```

Otherwise one neighbor $`x`$ has larger index than $`v`$. Apply the
[exchange argument](#moving-a-leaf-into-the-long-tree) with the first
edge from $`x`$ towards the other neighbor. It is short enough to use
at $`v`$. The side of the cut containing the other neighbor cannot be
a singleton, since the two neighbors are only $`2d\le D`$ apart. So
we again decrease the sum of indices. If there is just one neighbor,
the leaf has index $`i<d`$ and its parent has index $`i+d<\alpha`$ on
the same side. Indeed $`i+d\le2d-1\le D`$ and the parent belongs
to $`K`$.

Suppose $`d\le4`$ and there are two neighbors. Write
$`v=\alpha+t`$. The neighbors have to be on different sides, or the
exchange argument applies. We have

```math
 |2t-s|\le d,\qquad l=d-t\ge1,\qquad r=d+t-s\ge2 .
```

Indeed the neighbors are $`\alpha-l,D+r`$ and $`D+1\notin K`$.
Also $`t\notin\{-1,0,b+1\}`$. For $`t\notin[1,b]`$ the only possibility
is $`d=4,s=2,t=3`$. Here $`v=D+1`$ can hang on $`\alpha-1`$. This
would let us move the forced spoke $`\{\alpha-1,N\}`$ to $`\{0,D+1\}`$,
since $`\alpha-1`$ has no other edge in $`K`$.

Otherwise put $`a=s-b`$. At the end of the walk the long tree consists
of the edges of length greater than $`D-a`$. It still contains $`K`$,
and $`v-1`$ now hangs by length $`d`$. Thus this tree must contain
the four labels

```math
 \alpha-l,\quad D+r,\quad \alpha-l-1,\quad D+r-1 .
```

The first two need incident edges from $`K`$. The four edges are
distinct, since the span is $`2d+1`$. Express their lengths as
$`D+h`$. All four need $`h\ge1-a`$, the first two need $`h\ge1`$,
and the respective upper bounds are $`l,r,l+1,r-1`$. Only
$`\alpha-1`$ can use $`h=1`$, as $`D+1`$ is the length of the forced
spoke. Also $`h=1-a`$ is used at $`\alpha+b+1`$, outside the four
labels.

Here is the entire count, using $`l+r=2d-s`$.

- For $`s=2,3`$ we have $`a=1`$. The possibilities for $`(l,r)`$ are
  $`(2,2),(1,2),(3,3),(3,2),(2,3)`$. The largest upper bound is at
  most 4, and it is at most 2 when $`l=1`$. There are too few choices.
- For $`s=4`$ we have $`(2,2)`$ or $`(1,3)`$. The former needs
  $`h=2`$ twice in $`K`$. The latter has $`t=3`$, so $`a=1`$, and the
  four upper bounds are at most 3.
- For $`s\ge5`$ only $`s=5,(l,r)=(1,2)`$ is possible. Now $`a\le2`$,
  giving at most $`0,1,2`$.

Thus there is just one neighbor for each of the three lengths. The
[successive counts](#the-first-five-leaf-positions) give the stated
indices, and force the spokes at the other labels of indices 1 to 3.

**A forced branch.** Name the sides so that the leaf at index 1 is
label 1. Then the leaves at indices 2 and 3 are $`N-2,N-3`$. In the
tree rooted at 0 the branch at 3 contains $`N-5`$ and misses $`N-7`$.

Indeed 3 is a parent so it hangs on $`N`$. As before,
$`\{1,N-2\}`$ cannot replace this edge. Thus $`N-2`$ belongs to the
branch and must hang on $`N-5`$. And $`N-3`$ cannot belong to the
branch, or $`\{0,N-3\}`$ could replace the edge. In that case the long
tree would gain $`N-3`$ without losing 3, which is still on the path
to $`N-5`$. This proves the assertion since $`N-3`$ hangs on $`N-7`$.

### Every distance across a separation

Take any witnessing prefix $`P`$ at this least $`m`$. Let $`v`$ be a
cut symbol of $`G`$, with edges of $`H`$ into two components of
$`G-v`$ having different values. Let $`A,B`$ be the sets of **all
labels** of these components. One may take unions of components
on either side if the sets of values on the two sides are disjoint.

**Distance theorem.** *Each of the lengths*

```math
 k\in\{m\}\cup\{|a-b|:a\in A,\ b\in B\}
```

*is a partner of every $`j<m`$. For each such pair there is a
bad lock keeping every edge of $`P`$ except possibly $`e_k`$.*

Thus these $`m-1`$ partner sets have at least
$`1+\lceil(|A|+|B|-1)/2\rceil`$ common members, or $`|A|+|B|`$
when one set lies entirely to the left of the other. Indeed,
increasing the first argument and then decreasing the second
in $`a-b`$ gives $`|A|+|B|-1`$ strictly increasing differences.
We can split all components of $`G-v`$ into two sides according
to value at $`v`$. Then $`|A|+|B|\ge m`$, so this alone gives
at least $`(m-1)\lceil(m+1)/2\rceil`$ pairs.

First take $`k=|a-b|`$, so $`m<k<N`$ by the definition of
$`G`$ and the longest edge. Put $`g=ab`$, $`Q=P-e_k`$ and
$`P'=Q+g`$. This last prefix
is a forest. On the components of $`Q`$, take all length-$`m`$
edges and all shorter edges internal to the components of $`P`$.
This graph is connected. Indeed every residue modulo $`m`$ is
connected by the length-$`m`$ edges. The symbol $`v`$ contains
a run of $`m`$ consecutive labels, meeting all residues and
joined by the shorter edges.

Take a simple path here from the symbol of $`a`$ to that of $`b`$.
On passing back to $`P`$ the path becomes a walk, with all
nonloop steps in $`H`$. It must enter $`v`$ from the side of
$`a`$ and leave it for the side of $`b`$. Choose the corresponding
two length-$`m`$ positions. They have different values in $`P`$.
In $`P'`$ the path has become a cycle, so they have the same
value by the projection theorem and minimality of $`m`$.

Hence some one of the two positions, say $`u`$, changes value.
We have two forests using lengths $`m,\ldots,N`$ with different
values, $`Q+u+e_k`$ and $`Q+u+g`$. For $`k=m`$ take instead
$`P`$ together with either of the two original positions of
different values. In both cases write the forests as $`F+p,F+q`$
where $`p,q`$ have length $`k`$. Then $`F+p+q`$ is a forest,
since parallel joins on $`F`$ would allow a slide.

Fix $`j<m`$. We will choose all shorter lengths except $`j`$
in common, keeping the union with $`F+p+q`$ acyclic. We need
each side to be usable with length $`j`$ at the end.

For $`j\le5`$ this is automatic by the
[usability test](locks.md#when-every-forest-is-usable). Otherwise let
$`E_j`$ be all length-$`j`$ positions. Since the run in $`v`$
meets every residue, $`P\cup E_j`$ is connected. Thus
$`F\cup E_j`$ has at most two components. If there are two,
prescribe one shorter edge joining them. Indeed $`F+p+q`$
has $`m-1`$ components, and at most two contain $`p`$ or $`q`$.
Take a label in any other component. Within distance $`j-1`$
it sees every residue, hence some label across the cut of
$`F\cup E_j`$. The resulting edge is independent even of
$`F+p+q`$. This prescription ensures usability on both sides.

Choose the remaining lengths in descending order. At step $`t`$
we have at least $`t+1`$ components if $`t<j`$ and there is no
prescription still below $`t`$. Otherwise we have $`t`$ or
$`t-1`$. With $`t`$ components, $`t\ge2`$ and length $`t+1`$
is present unless $`t+1=j`$. In the latter case the prescribed
edge has length less than $`t`$ and also joins different residues
modulo $`t`$. Thus we cannot have $`t`$ separate residue classes.
With $`t-1`$ components we have $`t>j\ge6`$. If the components
group whole residues modulo $`t`$, at least $`t-2`$ are single
classes, all with multiple labels since $`N\ge2m+2`$. Each
such tree needs a repeated length since $`t`$ is missing, and
only $`k`$ is repeated. This too is impossible.

We now have common choices except for $`j,k`$, with completions
of different values using $`p`$ and $`q`$. This proves the theorem.

In particular, in **every** bad lock missing $`1,m`$, every
distance between its two ends pairs with every $`j<m`$.
Indeed take the prefix
above $`m`$ and two length-$`m`$ edges from the ends into the
third tree. Join these through that tree by a
simple path on prefix symbols. Color every edge of $`G`$ by the
value of the edges of $`H`$ in its block, well defined since
$`H`$ is connected. The two chosen edges have different values.
Where the path changes value it passes a cut symbol in the
third tree, with its neighbors on opposite sides. Both ends
are connected sets of symbols avoiding the cut symbol, so
the distance theorem applies.

### An end of least diameter

We can constrain the ends themselves. The diameter of a label set here
means its largest label minus its smallest.

**Least diameter theorem.** *At the smallest active length $`m`$, choose
a bad lock and an end $`A`$ minimizing the diameter of the end, breaking
ties by minimizing $`|A|`$. Then $`A`$ is a singleton or a full residue
class modulo some $`p>m`$.*

Write $`B`$ for the other end and $`R`$ for the third component. Since
at least one end misses $`0,N`$, the chosen end misses both. Call a
label of $`A`$ an *anchor* if it has neighbors in $`R`$ at both
distances 1 and $`m`$. Any member of $`A`$ facing a gap of at least
$`m`$ consecutive labels outside $`A`$ is an anchor, since no label
of $`B`$ is within distance $`m`$.

If an edge of length $`h`$ splits the tree on $`A`$ into $`X,Y`$
with an anchor in $`X`$, no label of $`Y`$ has a neighbor outside
$`A`$ at distance $`h`$. Indeed use the anchor for both assignments
of the missing lengths. Then the edge can slide to any such pair
in both trees, since $`Y`$ is attached only by that edge. The two
trees are still in different global components, giving another bad
lock. Its ends are $`X`$ and either $`B`$ or $`B\cup Y`$, according
as $`Y`$ has been attached to $`R`$ or $`B`$. This contradicts the
choice of $`A`$.

In particular, every edge of the minimal subtree spanning the anchors
has length a period of the word recording membership in $`A`$. Both
sides contain anchors, so no pair of that length leaves $`A`$.

Split the increasing list of $`A`$ into groups at differences larger
than $`m`$. Suppose first there are $`q\ge2`$ groups. The two labels
at every split are anchors. Each period used by the subtree shifts
an initial segment of the list onto a final segment in order. Hence
it shifts group indices by a fixed number $`j`$. The number is positive,
since a period mapping the first label within its own group would
carry the label just before the first split into the gap or duplicate
that split earlier. More explicitly, write $`x,y`$ for the labels
on either side of the first split. A period $`h\le x`$ would translate
$`x,y`$ back to another split, so $`h>x`$. Thus the first label goes
at least as far as the second group.

For $`1\le j\le q-2`$ at most one length gives shift $`j`$. It maps
the first split to split $`j+1`$, which determines the length. For
$`q\ge3`$, identify all subtree vertices in the first and last groups
to one vertex. All other vertices remain connected to it using just
these $`q-2`$ possible lengths. Since every interior group contains
an anchor at each extreme, each must be a singleton and every shift
must occur. In particular the shift by one maps the entire first
group into the second and maps part of the penultimate group onto
the entire last group. So all groups are singletons.

If $`q=2`$, write $`a=\min A`$ and $`b=\max A`$. A period $`h`$
of the subtree must send $`a`$ at least as far as $`y`$ and send
$`b`$ back to at most $`x`$. Thus

```math
 h\ge\max(y-a,b-x).
```

A subtree edge at $`x`$ can only go to the right, so it must reach
$`b`$. Likewise one at $`y`$ must reach $`a`$. Both would have
the same length by the bound, so they are the very same edge. Again
both groups are singletons.

Now all labels are anchors, so every edge length in $`A`$ is a period.
The [residue class argument](unit-edge.md#the-residue-class) shows that $`A`$ is
a full class, and its spacing exceeds $`m`$ by the splits.

Finally suppose there is only one group and $`|A|>1`$. Write
$`a=\min A`$, $`x=\max A`$. Every label of $`B`$ is strictly below
$`a-m`$ or strictly above $`x+m`$. Reflect so that some label of
$`B`$ is above $`x+m`$. Then $`x`$ is an anchor, and no period
$`h\le x-a`$ is possible. Indeed $`x+h`$ cannot be in range, so
$`h>N-x>m`$. Translating the gap after $`x`$ backwards by $`h`$
would leave at least $`m`$ missing labels just after $`x-h\in A`$
and before $`x`$, against the single group.

Consequently $`a`$ is not an anchor, so $`a<m`$. All of $`B`$ must
be above $`x+m`$. By minimality $`x-a\le\max B-\min B<N-x`$. Take
the second largest label $`z`$ of $`A`$ and the first edge on its
path to $`x`$, of length $`h`$. We have $`z+h\le N`$, so the anchor
test forces $`z+h\in A`$, hence $`z+h=x`$. But $`2\le h<m`$ by the
single group and the two missing lengths. Thus $`z+1,z+m`$ lie in
$`R`$, making $`z`$ a second anchor. This is impossible and proves
the theorem.

### Both ends at once

Still take the smallest active length $`m`$. This time minimize
$`|A|+|B|`$ first over all its bad locks. Then minimize the diameter
of an end $`A`$, breaking ties by minimizing $`|A|`$. The least
diameter proof still applies. Its only changes of the lock decrease
the total size or leave it fixed.

**Two ends theorem.** *For this choice, one of the following holds.*

- *All labels of $`A\cup B`$ are pairwise more than $`m`$ apart.
  In particular $`|A|+|B|\le 1+\lfloor N/(m+1)\rfloor`$.*
- *$`N\ge4m+7`$ and, up to reflection, $`A=\{a\}`$ with
  $`B`$ a single group.
  Writing $`c=\min B`$ and $`x=\max B`$, we have*

```math
 1\le c<m,\qquad x+m<a<N,\qquad 2(x-m)>N+c.
```

*In either case $`A`$ is a singleton or a full residue class
as above.*

Here a group still means a maximal part of the increasing list
with successive differences at most $`m`$. Use the same definition
of anchor for either end.

**Periods for the second end.** In the minimal subtree of $`B`$
spanning its anchors, every edge length $`h`$ is a period of $`B`$
or of $`A\cup B`$. Indeed, deleting such an edge leaves an anchor
on each side. No pair of length $`h`$ can go from $`B`$ to $`R`$,
by the same two slides as in the least diameter proof. This time
they would decrease the total size.

If no pair of length $`h`$ goes from $`B`$ to $`A`$ either, we
have a period of $`B`$. Otherwise slide to such a pair in both
assignments. The new ends are the part left behind and the other
part joined to $`A`$. Their total size is unchanged, so it is
still minimal. The new edge separates two anchors in the enlarged
end, one in the transferred part and one in $`A`$. Thus no pair
of length $`h`$ goes from $`A`$ to $`R`$ either, proving the
period claim.

Moreover, on a path between two anchors in the **same group** of
$`B`$, every edge length is a period of $`B`$. The transfer to
$`A`$ would split the group between the ends of a new bad lock
at $`m`$, leaving some two labels of opposite ends at distance
at most $`m`$.

**Several groups.** Suppose $`B`$ has $`q\ge2`$ groups, numbered
from left to right. First we show that each interior group is a
singleton. If there are $`t>0`$ nonsingleton interior groups, let
$`i,j`$ be the first and last of their indices. Reflect so that
$`q-i\ge j-1`$.

For each of the $`t`$ groups take the tree path joining its first
and last labels, both anchors. The lengths on the union of these
paths are periods of $`B`$. As in the least diameter proof, each
acts by a positive shift $`s`$ on group indices. A length touching
one of the $`t`$ groups has $`s\le q-i`$, by considering the two
directions. If $`s<q-i`$, it maps the entire group $`i`$ into the
interior group $`i+s`$, so there are at most $`t-1`$ choices of
this shift. At most one length gives each shift, including
$`q-i\le q-2`$.

This leaves at most $`t`$ edges incident to the $`2t`$ specified
labels on the paths. Each needs an incident edge. Equality would
give a matching on the labels with no other incident edge, and
every edge goes between different groups. This cannot give the
paths we chose.

If the first group has more than one label, take a subtree edge
at its last label $`z`$. Whether its length $`h`$ is a period of
$`B`$ or of $`A\cup B`$, it shifts groups forward or backward.
The groups of the union are just those of $`B`$ and the singleton
groups of $`A`$. The edge lies in $`B`$, so it goes forward.
Translating the first group by $`h`$ puts all its labels into one
group, which therefore must be the last group of $`B`$. Also
$`z+h=\max B`$, since any next label in that group would translate
back into the gap after $`z`$.

Likewise a subtree edge at the first label $`w`$ of the last group
must go to $`\min B`$. Its length is $`w-\min B`$. Translation of
the two groups gives

```math
 \max B-z\ge w-\min B,\qquad w-\min B\ge\max B-z .
```

So the two distinct edges have the same length, impossible. By
reflection this proves the assertion also for the last group.

**A single group.** Suppose $`B`$ is one group with more than one
label. Reflect so that some label of $`A`$ lies above $`x+m`$.
Then $`x`$ is an anchor. No edge of the anchor subtree is possible.
A period of $`B`$ is ruled out as in the single group case above,
and a period of $`A\cup B`$ would shift between different groups.
So $`x`$ is the only anchor. In particular $`c<m`$ and all of
$`A`$ lies above $`x+m`$. The extremes are in $`R`$.

Root $`B`$ at $`x`$. For each edge of length $`h`$ let $`Y`$ be
its detached part and $`X=B\setminus Y`$. No length-$`h`$ pair
goes from $`Y`$ to the outside of $`B`$. A slide to $`R`$ would
decrease the total size, and a slide to $`A`$ would split the group
between the new ends.

In fact $`Y`$ cannot have both a unit and a length-$`m`$
contact to $`R`$, even at different labels. We could put the
attachment of $`B`$ in $`Y`$ for both assignments. The same argument
would then forbid every length-$`h`$ contact from $`X`$ to either
$`R`$ or $`A`$, making $`h`$ a period of $`B`$. Thus in **each**
branch at $`x`$ at most one of the two kinds of contact occurs.
This remains true after arbitrary slides internal to $`B`$,
since the two assignments can keep using $`x`$ throughout.

We need one more observation. If $`Y`$ has a unit or length-$`m`$
contact to $`R`$, then $`h>m`$. Otherwise put the length-$`h`$
edge at $`\{x,x+h\}`$, joining $`X`$ to $`R`$. The new forest
missing $`1,m`$ has ends $`A,Y`$ and third component $`R\cup X`$.
Both missing lengths join $`Y`$ to that component, by looking right
from $`\max Y`$. The prefix above $`m`$ has not changed.

Assigning length $`m`$ to $`A`$ therefore has its old value.
Assigning it to $`Y`$ has the old value for $`B`$ if we can
use a contact to $`R`$. Otherwise $`Y`$ has a unit contact to
$`R`$. A length-$`m`$ edge from $`Y`$ to $`X`$ lies on a cycle
with the length-$`m`$ edge from $`x`$ to $`x+m`$, using that unit
contact and paths within $`X,Y,R`$. The cycle survives contraction
of the prefix, so the projection theorem again gives the old value
for $`B`$. This makes the new lock bad, contradicting minimality
of the total size.

**The last gap.** Among trees obtainable by slides internal
to $B$, minimize the sum of positions. Attach $B$ at $x$.
No edge in $B$ can slide to its translate one step to the
left. An internal slide would lower the sum. A slide leaving
$B$ would require a contact from the detached part, already
excluded. As $`c\ge1`$, the reflected
[translation trace](extremal-trees.md#the-translation-trace) at $x$ now
gives $`x-1\notin B`$.

Hence the second largest label is $`z=x-m`$. An intermediate
gap would make this label another anchor. Since $z$ has
a unit contact, its first edge toward $x$ has length $`h>m`$.
Then $`z+h>x`$, so $`z+h>N`$ by the detached part condition.
As $`h\le z-c`$ this gives $`2(x-m)>N+c`$. Hence $A$ cannot
have two labels, since a full residue class with at least
two labels begins below $`N/2`$.

Here is the extra bound on $`N`$. Let $`r`$ be the first
positive label outside $`B`$. The edge of length $`a`$ must
belong to $`R`$, since $`a>x`$. Its lower endpoint cannot
be 0, which would put the other endpoint at $a$. Thus
$`N-a\ge r`$ and $`N-x\ge m+1+r`$. Substitution gives

```math
 N\ge 4m+2r+c+3\ge 4m+7 .
```

The last inequality uses the fact that $r,c$ are distinct
positive integers. In particular, for $`N\le4m+6`$ the first
case always applies.

### A forced progression for two missing lengths

Here is an extra restriction in the exceptional single group
case with $`m=2`$. We have $`c=1`$. No internal slide in $B$
can translate an edge by one place, by the
[translation theorem](extremal-trees.md#balancing-translations-in-two-layers).
There is a further constraint because $`x-2\in B`$.

Among trees obtained by internal slides, minimize the size of
the subtree $Y$ at 1, still rooting at $x$. Write $`h+1`$
for the parent of 1. Then

```math
 h\ge N-x+5,\qquad
 Y\setminus\{1\}\ \text{is a union of full residues modulo }h
```

on $`[0,N]`$, including the residue of $`-1`$.

Indeed the [two-step
balance](extremal-trees.md#when-just-one-label-goes-out-of-range) gives
$`h-1\in Y`$, with $`h\ge3`$ since 1 and 2 are missing. No position of length
$h$ can join $`Y\setminus\{1\}`$ to the outside of $Y$. This would give an
exit from $B$ or allow us to reattach $Y$ away from 1, making its subtree
smaller. No such position joins this set to 1 either. This proves the residue
assertion.

Nor can we exit from $Y$ rooted at 1 after internal slides
there. We would shrink $B$ or decrease $`|Y|`$. Since
$`\max Y\le x-2`$, the positive direction of the translation
theorem shows that no other member of $Y$ can be within
$`N-x+2`$ of 1. Here only the right margin is needed, as is
clear from the trace. Apply this to $`h-1`$ to get the bound.

There is also a restriction on **all** short lengths in $B$. Put $`w=N-x`$.
For each length $`d\le w`$ used in $B$ the [one-sided leaf
theorem](extremal-trees.md#a-leaf-from-a-margin-on-just-one-side) gives an
attainable leaf $`y\in[2,d-1]`$ attached at $`y+d`$. Indeed 1 cannot be a leaf
since its parent minus 2 must be in its subtree and 2 is missing as a length.

For instance, length 3 in $B$ requires $`[1,6]\subset B`$.
Its leaf 2 has a length-2 contact to 0. Thus the branch
containing 2 and 5 has no unit contact, forcing 3, 4 and 6
into $B$. Here $`5<x`$ by the last gap bound. In particular
if the first positive label outside $B$ is below 7, length 3
is used in $R$.

### Minimizing the span

**Separation theorem.** *Let $`m\ge3`$ be the smallest
active length. Some bad lock missing $`1,m`$ has all the
labels of its two ends pairwise more than $m$ apart.*

Here is the selection rule. First minimize the span

```math
 \max(A\cup B)-\min(A\cup B).
```

Then minimize the total size and break ties as in the two
ends theorem. That proof still works, since every change of
the two ends there keeps their union or takes a subset.

Suppose we have the second case of that theorem. Use its
notation, so $`A=\{a\}`$, $`B\subset[c,x]`$, $`x+m<a<N`$,
and $R$ is the third tree. All gaps of $B$ are at most $m$.
There must be a member incongruent to $x$ modulo $m$.
Otherwise the labels of $B$ would be consecutive terms of
a progression with too few differences without length $m$.

Let $z$ be the largest such member. Then $`z+m\in R`$,
so $`z+1\in B`$ since only $x$ is an anchor. It follows
that $`z+1\equiv x\pmod m`$ and

```math
 [z+2,z+m]\subset R .
```

Root $B$ at $x$ and take the last edge $qx$ on the path
from $z$ to $x$, of length $`h=x-q`$. Write $X,Y$ for the
parts at $x,z$, respectively. By the single group argument
every edge on this path has length greater than $m$, and
$Y$ has no unit contact to $R$. Thus $`s=q+1\in B`$.
In fact $`s\in X`$ since $`s+h=x+1\in R`$ and there is no
length-$h$ contact from $Y$ to $R$.

**A proposed slide.** Replace $qx$ by $`\{s,x+1\}`$.
This joins $X$ to $R$ and leaves the smaller ends $A,Y$.
In the assignment of length $m$ to $B$ we can make this
slide by using $`\{z,z+m\}`$. We shall try to make it
also with length $m$ at $A$, keeping the position of
length $m$ fixed during the slide.

In this second assignment we may first choose the edges
shorter than $m$ afresh. The value, meaning the global
slide component, is fixed by the positions from $m$ up,
by minimality of $m$. If we succeed we may likewise
restore the original lengths $`2,\ldots,m-1`$ afterwards,
completing with a unit edge. The resulting forest missing
$`1,m`$ has the two different values just obtained, a bad
lock with a smaller span or a smaller total size. So this
second assignment must always fail.

**Trying each shorter length.** Fix $`2\le j<m`$. Try to
put length $j$ at $`\{z,z+j\}`$. This would give the
desired slide if the path from $s$ to $`x+1`$ goes through
$qx$. We describe all the required choices.

- Suppose the original length $j$ is in $B$. Its removal
  detaches a part $D$ from $x$, missing the whole path
  from $z$ to $x$. If $`s\notin D`$, make the proposed
  choice of $j$. Attach $A$ by length $m$ to $R$ and
  choose any unit pair joining $D$ to the rest. This works.
- If $`s\in D`$, there is a unit pair from $D$ to the rest
  of $B$, since $D$ has no unit contact to $R$ by the
  single group argument. Attach $D$ there. If this joins it
  to $`X\setminus D`$, use the proposed edge from $z$.
  If it joins it to $Y$, put length $j$ at $`\{x,x+j\}`$
  instead. In either case the path crosses $qx$.
- Thus length $j$ is in $R$. Removing it must separate
  $`z+j`$ from $`x+1`$. Otherwise use the proposed edge
  from $z$, attach $A$ by length $m$ and join the remaining
  two parts by any unit pair.
- Moreover no unit pair can join the two parts of $R$.
  Otherwise use that pair to restore $R$ after moving
  length $j$. For the same reason the two parts cannot be
  linked via $A$ by a unit edge and a length-$m$ edge.

**The forced path.** Delete all lengths $`2,\ldots,m-1`$
from $R$. Each interval in $R$ stays together, since none
of its unit pairs was separated by any deletion. All
labels in $R$ outside $`[c,x]`$ are in one tree $U$.
Indeed $0,N$ stay together and we cannot separate
$`a-m`$ from $`a+1`$, by the link via $A$.

The interval $`[z+2,z+m]`$ lies in a tree $V$ different
from $U$, since there was at least one deletion. Contract
the trees left in $R$. Every deleted edge was on the path
from $U$ to $V$, so $V$ is a leaf of this path. Move its
incident edge, say of length $j$, to $`\{x,x+j\}`$.
This joins $B$ to $U$ and leaves $V$ separate.

The resulting forest again has completions using length
$m$ at $A$ or at $`\{z,z+m\}`$, with the original two
values since only shorter positions changed. In particular
$V$ has a unit contact at $`z+2`$ to $`z+1`$ in $B$.
We have a bad lock with ends $A,V$. But
$`V\subseteq[c+1,x-1]`$, contradicting minimum span.

### Transferring part of the third tree

**Separation at 2.** *If a bad lock missing $`1,2`$ exists,
some such lock has all labels of its two ends pairwise more
than two apart.*

Assume otherwise. We will use the [two ends theorem][te] twice.
Its minimizations can be restricted to locks whose ends have
union contained in any prescribed set, provided such a lock
exists. Indeed all the changes in that proof preserve the
union or take a subset.

First apply it without restrictions. We must have a singleton
$`\{a\}`$ and a single group $B$ with minimum 1, maximum $x$
and successive differences at most two. We have

```math
 2(x-2)>N+1,\qquad x+2<a\le N-2.
```

For the upper bound on $a$, length $a$ must occur in the
third tree and its lower endpoint can be neither 0 nor 1.
We have $`3\in B`$ since otherwise 1 would be a second
anchor. Also $B$ contains an even label. Otherwise it consists
of all odd labels up to $x$ and has too few available differences
without 2.

There can be **no** bad lock with ends $`\{a\},V`$ where $V$
is a subset of the original third tree. Indeed those ends
miss 1 and $V$ avoids every label within two of $a$. Apply
the restricted two ends theorem with $`\{a\}\cup V`$.
The exceptional group would have to start at $`N-1`$ and
reach down below $`N/2`$. It cannot pass the gap at $a$.

[te]: #both-ends-at-once

#### Growing the end containing 1

Keep the singleton. Write $E$ for the growing end, initially
$B$, and $R$ for the remaining third tree. Consider this
operation on an edge of length $h$ in $R$.

- Its removal leaves parts $U,V$, each with contacts of
  **both** lengths 1 and 2 to $E$.
- Suppose a pair of length $h$ joins $U$ to $E$. For both
  assignments of the missing lengths, attach $E$ to $V$.
  Now slide to this pair in both trees. The three components
  before restoring the missing lengths are $`\{a\},E\cup U,V`$.
- The two completions still have different values. Thus we have
  another bad lock. Both missing lengths join $`E\cup U`$
  to $V$, so the singleton must still be an end. The other
  end cannot be $V$, as just proved. Consequently we can
  replace $E$ by $`E\cup U`$ and $R$ by $V$.

Here we used the [two-length test](locks.md#locks-involving-the-unit-edge)
after the slide. We can interchange $U,V$ in the operation.
Repeat while possible. The sets $E$ only grow, and each step
changes just **one** position in the forest missing 1 and 2.

#### The remaining labels have no large gap

At termination put $`D=R\cup\{a\}`$. Call a label in $R$ a
contact label if it has neighbors in $E$ at both distances.
Let $P$ be the minimal subtree of $R$ spanning the contact
labels, empty if there are none. Each length $h$ on $P$ has
**no** pair between $R$ and $E$, since its edge separates
contact labels. We claim that

```math
 h\ge a+2,\qquad h\text{ is a period of membership in }D.
```

Indeed $`a-2,a-1,a+1,a+2`$ all belong to $R$, but $R$
has no consecutive labels in $`[1,x]`$. For $`3\le h\le a-3`$
subtract $h$ from the pair $`a-2,a-1`$ repeatedly until both
are at most $x$. They stay positive, since after the first
subtraction either we are done or $`h<a-1-x<x-1`$. Neither can
leave $R$. For $`a-2\le h\le a`$ subtract once from the pair
$`a+1,a+2`$. Again we get an impossible pair. For $`h=a+1`$
we reach 1 from $`a+2`$. This proves the bound. Since
$`a>N/2`$ no pair at this distance uses $a$, giving the period.

Suppose now that $D$ has a gap of more than two between
successive labels. Both ends of the gap are contact labels.
They are both below $a$ or both above it. Put $p$ equal
to the smallest length in $P$, and write

```math
 L=D\cap[0,N-p].
```

The copy in $`[p,N]`$ is exactly $`L+p`$. All edges of $P$
go from $L$ to this copy. Thus the two ends of the gap lie
in one copy and $L$ itself has at least two groups, splitting
at differences greater than two.

For a length $`p+t`$ of $P$ with $`t>0`$, membership in $L$
on $`[0,N-p]`$ has period $t$, by comparing the two periods
of $D$. Translation by $t$ maps an initial segment of $L$
onto a final segment, taking each label to a **later group**.
Indeed if the first split is between $i$ and $j$, then
$`t>i`$ or we could subtract $t$ to get an earlier split.
The first label therefore goes past the first split and all
subsequent gaps in the translated list are preserved.

The first label of the last group of $L$ is a contact label.
So is the last label of the first group in $`L+p`$. Neither
can use an edge of length $`p+t`$ with $`t>0`$ in $P$.
Both would need length $p$, at two different positions.
This proves that $D$ is one group.

It follows that $`\min D\ge3`$. Starting at 0 or 2, the
group would have to advance by twos through $`[1,x]`$,
avoiding 1 and with no consecutive labels there. That would
include every even label through $x$, contradicting the even
label in $B$.

There is now no edge in $P$. A period $`h\ge a+2`$ used in
$R$ would carry $`\min D`$ to another label in $D$ and
the two preceding gaps to two gaps immediately before it.
This contradicts the single group. Since $`\min D`$ is a
contact label, it is the only one. Hence $`\max D=N-1`$,
as $N$ stays with 0 and a smaller maximum would be another
contact label. We also have $`N-3\in D`$, since $`N-1`$
has a unit contact with $N$.

#### When each length changed sides

Give each label its time of entry into $E$, with 0 for $B$
and infinity for labels that never enter. Labels 0 and $N$
have the same finite positive time $T$. So the times, read
inward from the two ends, start as follows.

```math
\begin{array}{c|cccc}
 i & 0 & 1 & 2 & 3 \\ \hline
 \text{time at }i   & T & 0 & u & 0 \\[2pt]
 \text{time at }N-i & T & \infty & v & \infty
\end{array}
```

Here $u$ is finite. All three lengths $`N-1,N-2,N-3`$
start in the third tree and finish in the growing end.
For the last assertion just inspect their positions in the
table. For each length its time of entry is the minimum
of the endpoint times at its **old** position and the maximum
at its **new** position. Indeed it either enters with both
endpoints or is the edge changed in that step.

Length $`N-1`$ must change position at $T$. Length $`N-2`$
must enter by $T$ from its old endpoints, and no earlier
than $T$ from its new ones. It therefore keeps its position
at that step, so $`u=T`$ or $`v=T`$.

For $`N-3`$ the old endpoints give time in $`\{T,u\}`$,
and the new ones in $`\{T,v\}`$. It too must enter at $T$.
But no pair of length $`N-3`$ has **both** times $T$.
This would require a second position change at the same step,
a contradiction.

The [transfer checker][ltransfer] tests the slide on the four
parts for all nine patterns of contacts at the singleton.
It also checks the time comparison and enumerates 378,906
candidate sets with their parameters through $`N=25`$,
using only necessary conditions on the edges between contact
labels.

```sh
uv run scripts/graceful-sliding/check_lock_transfer.py
```

[ltransfer]: ../../scripts/graceful-sliding/check_lock_transfer.py

### At most three progressions

Here is more information in the widely spaced case of the two
ends theorem. Write $`S=A\cup B`$ and let $`D`$ consist of the
$`|S|-2`$ lengths used inside the two ends.

**Three progressions theorem.** *Among bad locks missing
$`1,m`$ in which the labels in $S$ are pairwise more than
$m$ apart, minimize $`|S|`$, optionally after first minimizing
the span. Then one of the following holds.*

- *Each end is a singleton or a full residue class.*
- *Deleting one edge leaves three pieces, each a singleton or a
  full residue class. The deleted length is a period of $`S`$.
  It has exactly two positions within $`S`$, joining two different
  pairs of pieces.*

*Each nonsingleton piece with $`r`$ labels and step $`p`$ uses
all lengths $`p,2p,\ldots,(r-1)p`$. Every pair in $`S`$ of any
of these lengths lies in that same piece.*

We prove this by studying forests on $`S`$ alone. The key is that
a closed walk of exchanges can return to the original forest with
the two attachments interchanged.

**Moving the attachments.** Every label in $`S`$ can attach to
$`R`$ by either missing length, since $`N\ge2m`$ and the labels
are widely spaced. Start with the given two trees on $`S`$. At any
exchange keeping a forest with the same lengths, we can carry both
assignments along by slides.

Indeed, if an edge of one tree splits it into $`U,V`$, we may
put its attachment in either part. An exchange rejoining the parts
preserves both trees' attachments. If the new edge joins $`V`$ to
the other tree $`W`$, keep the attachments at $`U,W`$. Thus $`V`$
changes which attachment it uses. We may choose the precise labels
for the attachments afresh before each exchange. Every resulting
forest still gives a bad lock with the same union of ends.

In any such forest an edge length in either tree has **no** pair
from that tree to $`R`$. Otherwise use an attachment on the side
opposite the contact and slide the edge to it in both assignments,
decreasing the total. Also, if a length used in one tree has a
position between the trees, it is a period of $`S`$. Exchange
to this position. The other tree has joined the moved part,
so its contacts to $`R`$ at this length are excluded too.

**Two ways to interchange the attachments.** Contract any fixed
forest within $`S`$ and denote its pieces by single letters.

- If three pieces remain and the last length offers all three
  joins, go around $`AB,BC,CA,AB`$. At each step the common
  vertex of the two successive edges changes attachment. All
  three vertices have changed at the end.
- If four pieces remain, suppose one length offers $`AB,AC`$ and
  another $`AD,BC`$. Follow
  $`(AB,AD),(AB,BC),(AC,BC),(AC,AD),(AB,AD)`$. Starting with
  $`ABD`$ on the unit edge, the successive sets on the unit
  edge are $`D,D,ACD,C`$.

Either walk contradicts badness if its starting forest is reachable.

### Which lengths can cross?

Draw arrows on $`D`$ using the original forest. Mark a length
if it has a pair between the trees. For each pair within one tree
whose length $`d`$ belongs to $`D`$, draw arrows from $`d`$ to
all lengths on its tree path. Let $`M`$ consist of the lengths
from which a mark can be reached, including the marks.

Every length in $`M`$ is a period of $`S`$. Indeed take a shortest
path to a mark and make exchanges backwards, starting by moving
the marked edge between the trees. This separates the endpoints
of the pair witnessing the last arrow. Continue in the same way.
Each original path witnessing an arrow avoids the edges strictly
later than the head of that arrow by shortestness, so it is intact
until the exchange that separates its endpoints. Thus the initial
length can also occur between the trees, proving the assertion.

Keep just the edges of lengths in $`D\setminus M`$. They form
$`t=|M|+2`$ pieces. Every pair in $`S`$ of one of the retained
lengths is internal to some piece, by the arrow rule. Within the
piece using that length there is no pair of that length going
outside $`S`$ either. So every retained length is a period of
its own piece.

It follows that each nonsingleton piece is a full residue class.
Indeed its $`r-1`$ lengths give distinct differences from its
first label to the others and hence exhaust these differences.
Repeatedly adding and subtracting the smallest one gives the
whole class, as in the [unit leaf argument](unit-edge.md#the-residue-class).
Moreover a retained length can occur inside **only** its own
piece. Any other piece realizing that difference would have to
use the same length too.

After contracting the pieces, the lengths of $`M`$ have the
[rank surplus](extensions.md#connectivity-from-the-rank-surplus). To see
this, take a nonempty subset $`J\subseteq M`$. If all its
positions together had rank $`|J|`$, they would be spanned
by the original edges of $`J`$. Thus no length in $`J`$ could
be marked or have an arrow into $`M\setminus J`$. This is
impossible. Consequently every forest using the lengths of
$`M`$ on these pieces is reachable, with the other edges
held fixed.

### Counting translations

For $`h\in M`$, translation by $`h`$ takes an initial list
of $`n_h`$ labels of $`S`$ onto its final list of the same
size. All $`n_h`$ are distinct, since the last label determines
the last possible start for a given translation. We have

```math
 2\le n_h\le t.
```

The lower bound is rank surplus. For the upper bound, the
initial list meets each piece at most once. Otherwise two of
its labels in one piece translate to two labels with a retained
difference. They too belong to this piece, forcing $`h`$
itself to be a retained difference. The same argument works
for the final list.

If $`t=2`$ we are done. If $`t=3`$, the sole length in $`M`$
cannot have three starts. That would give a permutation on the
three pieces without fixed points and hence all three joins,
opening the lock. Thus it has two positions, giving distinct
joins by rank surplus. This proves the theorem for $`t\le3`$.

**Four or more pieces.** Assume $`t\ge4`$. Let $`l`$ be the
largest $`n_h`$. We have $`t-2`$ distinct sizes among
$`2,\ldots,t`$, so $`l\ge t-1`$.

Suppose first that $`S`$ is not an arithmetic progression.
Except when the sizes are $`2,4`$, the first and last $`l`$
labels each form an arithmetic progression, with the same step.
Indeed if $`l-1`$ also occurs, comparing the translations of
sizes $`l,l-1`$ makes all successive gaps equal in these lists.
Otherwise $`l=t\ge5`$, and this comparison works for
$`l-2,l-3`$. The first and last $`l-2`$ labels of the initial
list of size $`l`$ therefore have the same constant step, since
the whole list translates to the final one. They overlap, which
proves the claim.

The two lists of size $`l`$ must be disjoint or else all of
$`S`$ is a progression. At least $`2l-t`$ pieces occur in both
lists. Each such piece must use the first and last of its own
labels, and their distance has a unique realization anywhere
in $`S`$. Between two progressions of the same step and size
only the longest and shortest distances are unique. Hence
$`2l-t\le2`$, forcing $`t=4,l=3`$. The lists of pieces must
be $`A,B,D`$ and $`D,C,A`$ in order. The translation of size
2 offers $`AC,BA`$ and that of size 3 offers $`AD,BC`$.
This gives the four-piece interchange.

In the exception $`t=l=4`$ the two lists have the same gaps
$`p,q,p`$ by the translation of size 2. Number each list
$`0,1,2,3`$. Both contain all four pieces. If $`|S|=5`$, the
translation of size 4 already makes $`S`$ a progression. So
the first two labels of the initial list are absent from the
final list. Their pieces must have unique distances to their
respective matches in the final list. The only possible matches
are indices $`3,2`$, respectively. Indeed any distance from
index $`i`$ to index $`j`$ recurs from $`3-j`$ to $`3-i`$.
But then the translation of size 2 offers two parallel joins,
violating rank surplus.

**A progression.** Write $`S`$ in coordinates $`0,\ldots,k`$
along the progression. The lengths in these coordinates are
$`1,\ldots,k`$ with one $`r`$ missing. The
[forest theorem](locks.md#forests-with-a-missing-length) makes every
forest with these lengths reachable. In the following constructions
put all unused lengths $`d`$ at $`0d`$, unless otherwise specified.

- If $`r=2`$, leave length 1 free. The labels $`0,1,2,3`$
  have piece names $`A,B,C,A`$, giving the three-piece interchange.
- If $`r\ge4`$, do the same after moving length 2 to
  $`\{r-2,r\}`$. For $`r=4`$ the piece of 2 now includes 4.
  For $`r>4`$ the piece of 0 includes $`r`$.
- If $`r=3`$, leave 1 and 2 free. Use the four-piece
  interchange with $`(A,B,C,D)=(1,0,2,3)`$, denoting each
  piece by a representative.
- If $`r=1`$ and $`k\ge4`$, leave 3 and 2 free. Use
  $`(A,B,C,D)=(0,1,3,2)`$, since 4 is with 0.
  For $`k=3`$ the length 3 has only one position so cannot
  be in $`M`$, giving $`t\le3`$.

This rules out $`t\ge4`$ and proves the three progressions
theorem.

### Four labels at the ends

**Corollary.** *For $`N\le 4m+6`$ the two ends together have
at most four labels. We may choose a singleton end unless
both ends are full residue classes of size two. If $`N\le 3m+5`$
we can always choose a singleton.*

Indeed the widely spaced case applies. Neither extreme can
be in $`S`$. Otherwise both are there by the longest edge,
leaving no position for length $`N-1`$ since $`1,N-1`$ are
in $`R`$. Moreover $`1,N-1`$ cannot **both** be in $`S`$
either, again by length $`N-1`$. Thus the span of $`S`$ is at
most $`N-3`$. With gaps of at least $`m+1`$ this gives the
claimed size bounds.

If we have four labels in three pieces, the piece of size two
is incident to at least one of the two possible joins. Use that
join, making an exchange if necessary. The remaining piece is
a singleton, as required.

### Isolating one symbol

Take $`m\ge4`$ at the smallest active length, and any witnessing
prefix $`P`$. Recall that $`G`$ contains all lengths through $`m`$
and $`H`$ just length $`m`$. Let $`v`$ be a cut symbol with incident
edges of different values. In particular $`v`$ contains a run of
at least $`m`$ labels.

**Isolation lemma.** *Any symbol $`C\ne v`$ containing at most
$`m-3`$ labels occurs as one end of a bad lock missing $`1,m`$.
If the symbol lies entirely between two runs of at least $`m`$
labels of $`v`$, we may allow $`m-2`$ labels.*

Indeed $`G-C`$ is connected, since we can skip the deleted
labels in reading the word. Thus all length-$`m`$ positions
at $`C`$ have the same value. Take one such position $`p`$,
using connectivity of $`H`$, and one $`q`$ of a different value.
It suffices to complete $`q`$ to a tree on the remaining $`m`$
symbols using lengths $`2,\ldots,m-1`$. Deleting $`q`$ then
allows either $`p`$ or $`q`$ to be added, followed in each
case by a unit edge. The values differ, so we have a bad lock
with end $`C`$.

Contract $`q`$ and use Rado's theorem. Take a nonempty set $`D`$
of the shorter lengths in question, $`b=|D|`$. Suppose the
graph of all their positions avoiding $`C`$, before contracting
$`q`$, has $`r`$ components on the $`m`$ symbols. For $`r=1`$
the rank after contraction is $`m-2\ge b`$. For $`r>1`$ it is
at least $`m-1-r`$.

On the left of the run take the largest label of each component
other than that of $`v`$ represented there, forming a set $`T`$.
All labels of $`T+D`$ must be in $`C`$. They are in range, and
cannot jump over the run. This accounts for at least
$`|T|+b-1`$ labels if $`T`$ is nonempty. Do the same on the
right using smallest labels and subtracting $`D`$. The counts
are disjoint and cover at least $`r-1+b-1`$ labels in all.
For $`|C|\le m-3`$ this proves $`m-1-r\ge b`$.

With runs on both sides all labels exterior to the runs are
in the component of $`v`$, by stepping toward the runs at
any one length of $`D`$. Take the smallest label of each
other component and subtract $`D`$, accounting again for at
least $`r-1+b-1`$ labels of $`C`$. The largest label outside
the component of $`v`$ gives $`b`$ more by adding $`D`$.
This proves the stronger version.

**A long edge.** Suppose there is no bad lock at $`m`$ with
a singleton end. If an isolated symbol as in the lemma lies
entirely in $`[m,N-m]`$, it contains an edge longer than
$`N/3`$.

To see this, take a smallest connected subtree of its prefix
tree occurring as an end of any bad lock at $`m`$. Its label
set $`U`$ has at least two members. By the
[anchor argument](#an-end-of-least-diameter), every edge of
the subtree spanning the anchors has length a period of $`U`$.
Indeed, either slide used there would leave a proper connected
subtree as an end. Both extremes of $`U`$ are anchors. A single
group is impossible, since any period used on their path exceeds
$`N-\max U\ge m`$ and carries the gap after $`\max U`$ back
inside the group. For two or more groups the same argument as
in that proof gives a full residue class. Its edge lengths
include its diameter $`\Delta`$. For the step $`p`$ we have
$`N<\Delta+2p\le3\Delta`$, as required.

### A singleton at the smallest active length

**Singleton theorem.** *If $`m`$ is the smallest active length
and $`N\le5m`$, there is a bad lock missing $`1,m`$ with a
singleton end.*

By the [prefix computation](staircases.md#computing-exact-fibre-components)
we may suppose $`m\ge5`$. Suppose no such lock exists. Then in
any witnessing prefix **every symbol occurs at least twice**,
by the isolation lemma.

Take the lock of the [two ends theorem](#both-ends-at-once).
Its ends $`A,B`$ are widely spaced, so each forms one prefix
symbol. They cannot lie one entirely before the other. Indeed
reflect so that in such an ordering the full residue class $`A`$
comes first. Its step exceeds $`N-\max A\ge |B|(m+1)`$, giving
$`N>|A||B|(m+1)`$. Thus both ends would have size two. Both are
then full classes by the [four-label argument](#four-labels-at-the-ends).
Their steps each exceed $`2(m+1)`$ and the gap between them
exceeds $`m`$, impossible.

As in the [distance theorem](#every-distance-across-a-separation),
take a cut symbol $`v`$ separating the two ends with different
values at $`v`$. Declare the component of $`G-v`$ containing
$`A`$ one side and the rest the other. Reading the word without
$`v`$, there are at least two changes of side. There are at most
$`3m+1`$ copies of $`v`$, and each change needs at least $`m`$.
Three changes would also require both extremes to be $`v`$, since
the extremes have one symbol and the first and last sides differ.
Thus there are exactly two changes.

Choose $`m`$ consecutive copies of $`v`$ in each separating run.
This leaves an interval of $`L`$ labels between them and two
exterior intervals. Suppose $`s`$ symbols other than $`v`$
occur inside and $`e=m-s`$ outside. Both counts are positive.
Each symbol other than $`v`$ occurs on just one side.

The exterior intervals together have at least $`2e+2`$ labels.
If the symbol of $`0,N`$ is exterior, it has at least four
labels by lengths $`N,N-1,N-2`$. Each of the latter two has
to touch a label already joined to the extremes. Otherwise
$`0,N`$ and at least one of $`1,N-1`$ are in $`v`$ outside
the two runs, giving at least $`2e+3`$ labels. This last case
is compulsory if $`e=1`$, since the sole exterior symbol is
one of the two ends. Therefore

```math
 L\le N-4m+2s-1\le m+2s-1,
```

with strict first inequality for $`s=m-1`$.

Choose the longest edge of each of the $`s`$ interior symbols.
They have distinct lengths greater than $`m`$ and disjoint
endpoints. Their sum is at most $`s(L-s)`$, by using the first
and last $`s`$ labels. Hence the excess of the sum over
$`sm+s(s+1)/2`$ satisfies

```math
 0\le E\le s(N-5m)+s(s-3)/2 .
```

In particular $`s\ge3`$. All but at most
$`u=\lfloor(m-1)/(m-3)\rfloor`$ of these edges are longer
than $`N/3`$, by isolation between two runs and the long edge
argument. Indeed each exception needs at least $`m-1`$ labels
and we have at most $`m-1`$ labels to spare beyond two per
symbol. It follows by distinctness that

```math
 E\ge(s-u)(\lfloor N/3\rfloor-m-u).
```

Increasing $`N`$ to $`5m`$ only relaxes the comparison, since
the upper bound increases by $`s`$ per step. For $`m\ge6`$ we
have $`u=1`$ and $`\lfloor 2m/3\rfloor\ge s/2`$. This forces
$`(s-1)(s/2-1)\le s(s-3)/2`$, impossible. For $`m=5`$ we have
$`u=2`$, so $`s-2\le s(s-3)/2`$. This fails for $`s=3`$ and
requires equality for $`s=4`$, when the upper bound is strict.
This proves the theorem.

## Computational checks

The [ends checker](../../scripts/graceful-sliding/check_ends.py)
tests the [three progressions theorem](#at-most-three-progressions).
It follows exchanges of two-tree forests directly, tracking the end
on the unit edge. It discards a forest if some exchange sequence
reverses the attachments or gives a length with a contact from
its own tree to the outside. To test the remaining forests it
tries every possible cut, independently of the arrow argument.

Translate the smallest label to 0 and ignore possible exits
beyond the extreme labels. This can only remove exits. One can
scale the labels apart to make all gaps larger than the missing
lengths. The check passes up to seven labels of span at most 12
before scaling. At span 12 there are 3,037,837 forests, with 363
remaining of the first type and 12 of the second.

```sh
uv run scripts/graceful-sliding/check_ends.py --span 12
```

### Checking locks with two singleton ends

The [unit lock checker][unitlocks] finds all trees $`T`$ for locks with two
singleton ends missing $`1,e`$, and their classes under slides inside $`T`$. Its
modes `lemmas` and `randlemmas`
[check](unit-edge.md#checking-locks-missing-length-1) the gap theorem, the
separation lemma, the path between two neighbors and both parts of the lemma on
inactive lengths.

With `larger` it assumes that all locks missing 1 with a larger end open. It
frees one more length and counts the classes that do not open.

| $`N`$ | Classes | Not opened at once | With locks for a larger $`e`$ |
| ---: | ---: | ---: | ---: |
| 6 | 12 | 2 | 0 |
| 7 | 39 | 2 | 0 |
| 8 | 109 | 2 | 0 |
| 9 | 324 | 6 | 0 |
| 10 | 786 | 4 | 0 |
| 11 | 1,796 | 4 | 0 |
| 12 | 3,867 | 20 | 0 |

With `forests` it finds the components of the [graph of
forests](#forests-missing-length-1). There are two for $`N=5`$ and just one for
$`6\le N\le11`$. The last graph has 431,588 forests.

With `cuts` it looks for trees $`T`$ without a contradiction. Here this means a
cut excluded by the separation lemma, or an edge of length $`g`$ that is not
pendant. For $`e=2`$ we get the following numbers.

| $`N`$ | Locks | No contradiction | Classes | No tree with one |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 128 | 40 | 32 | 2 |
| 9 | 772 | 134 | 81 | 2 |
| 10 | 5,142 | 414 | 209 | 0 |
| 11 | 36,744 | 1,640 | 482 | 0 |
| 12 | 287,780 | 7,272 | 1,049 | 2 |

For $`e>2`$ and $`N\le11`$ the only such classes have $`e=3`$, four for each of
$`N=9,10,11`$. With `randcuts` it counts the slides inside $`T`$ that lead from
a random tree to a contradiction.

| $`N`$ | $`e`$ | Locks | At once | One slide | More | None found |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: |
| 12–20 | 2 | 11,081,002 | 10,919,746 | 157,876 | 2,810 | 570 |
| 21–50 | 2 | 2,723,415 | 2,720,003 | 3,411 | 1 | 0 |
| 12–20 | any | 9,880,897 | 9,622,336 | 253,086 | 5,143 | 332 |
| 21–50 | any | 2,617,039 | 2,600,452 | 16,578 | 9 | 0 |

The number of samples depends on the machine. All cases without a contradiction
have $`N\le16`$.

With `spoke` it only takes $`e=2`$, $`y\le N/2`$, $`y-x\ge3`$ and the trees in
which the [forced spoke](#a-forced-spoke-at-the-shortest-gap) is present and
cannot slide. The last two columns count those without a contradiction, at once
and after one more slide.

| $`N`$ | Locks | Spoke | Cannot slide | At once | After one slide |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 12 | 4 | 4 | 3 | 1 |
| 9 | 39 | 13 | 9 | 3 | 0 |
| 10 | 695 | 162 | 114 | 14 | 0 |
| 11 | 3,195 | 778 | 517 | 45 | 6 |
| 12 | 46,114 | 8,953 | 5,700 | 214 | 10 |
| 13 | 269,473 | 53,023 | 33,195 | 853 | 6 |

```sh
clang++ -std=c++20 -O3 scripts/graceful-sliding/check_unit_locks.cpp \
    -o /tmp/unit_locks
/tmp/unit_locks larger 12
/tmp/unit_locks forests 11
/tmp/unit_locks cuts 11
/tmp/unit_locks cuts 12 2
/tmp/unit_locks randcuts 1 12 20 2 50
/tmp/unit_locks randcuts 2 21 50 2 50
/tmp/unit_locks randcuts 3 12 20 0 50
/tmp/unit_locks randcuts 4 21 50 0 50
/tmp/unit_locks spoke 13
```

[unitlocks]: ../../scripts/graceful-sliding/check_unit_locks.cpp
