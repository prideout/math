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

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

In a first obstruction, [moving one of the longest
edges](#moving-a-longer-edge) bounds the two missing lengths by 1 and
$`\lfloor(N+7)/3\rfloor`$, respectively. Also, [every distance between the two
sides](#every-distance-across-a-separation) must pair with **every** length
below the first obstruction in a bad lock.

For the smallest active length $m$ we can always find a bad lock whose end
labels are pairwise more than $m$ apart. For $`m\ge3`$ we minimize [the span
of the ends](#minimizing-the-span). For $`m=2`$ we [grow one
end](#transferring-part-of-the-third-tree) and track the times when the
longest edges enter it. The end labels form [at most three
progressions](#at-most-three-progressions) after further minimization. The
proof uses two short walks that interchange the attachments. For $`N\le4m+6`$
we can reduce the ends to [at most four labels](#four-labels-at-the-ends). For
$`N\le5m`$ we can always find a [bad lock with a singleton
end](#a-singleton-at-the-smallest-active-length) at this same length $`m`$.
The proof isolates small trees by Rado's theorem and counts their longest
edges. If **every** bad lock has two [singleton
ends](#if-every-bad-lock-has-two-singleton-ends), the first split must occur
at $`m=2`$. A shortest gap at this split forces a [specified
spoke](#a-forced-spoke-at-the-shortest-gap).

**Builds on** [bad locks and active
lengths](locks.md#which-missing-lengths-could-fail), the [projection
theorem](projection.md#the-longest-free-edge), [usable
forests](locks.md#when-every-forest-is-usable) and the [translation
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
