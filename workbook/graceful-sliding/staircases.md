# Staircases and upward trees

- [Overview](#overview)
- [Staircases and token classes](#staircases-and-token-classes)
- [Staircases with a shorter outer
  interval](#staircases-with-a-shorter-outer-interval)
- [Sorting upward trees](#sorting-upward-trees)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

The proposed [gate induction](#a-counterexample-to-the-gate-induction) fails
on **15 vertices**. We give a component of 24 trees in which the longest free
edge always has an end outside the target interval. Moving one of the fixed
edges opens the component in two slides. Even for a
[staircase](#one-nested-position-can-be-out-of-reach) one of two target
positions can be inaccessible. The weaker staircase induction only needs a
move toward either target. A [puzzle
argument](#staircases-with-a-shorter-outer-interval) proves connectivity of
staircase fibres with $`m`$ free lengths when one outer interval has at least
$`m-\sqrt m/50`$ labels.

For [upward trees](#sorting-upward-trees) we have polynomial paths for every
outer interval size, quadratic when there are at least four labels on the
right. In another approach we can bring the [first five
lengths](#the-fifth-length) into the free interval in order for $`m\ge6`$. At
length 9 this strategy can fail.

A [cubic bound](#separated-descending-cycles) on the path to a star holds for
token permutations with one or two descending cycles on disjoint intervals,
with no limit on their lengths. This includes [every class with one
excedance](#one-excedance).

**Builds on** [double stars](near-stars.md#double-stars).

## Staircases and token classes

A *prefix* fixes one edge of every length above $`m`$, acyclically. In its
*fibre*, only the lengths at most $`m`$ slide. Contract the components of
the prefix to study the fibre. A *staircase* prefix satisfies
$`p_c-p_{c+1}\in\{0,1\}`$ for consecutive fixed lengths. Its only
nonsingleton component consists of two outer intervals, with a free interval
$`[a+1,a+m]`$ between them. The two ways to extend the staircase by length
$`m`$ have lower endpoints $`a`$ and $`a+1`$.

Here are the two useful induction statements.

- If the largest free edge can be moved toward its staircase position from
  each component with that edge held fixed, all staircase fibres are
  connected. The two staircase extensions are joined by taking a tree
  containing $`\{a,a+m\}`$ and $`\{a+1,a+m\}`$ and sliding length $`m`$ to
  $`\{a+1,a+m+1\}`$. The open step is to free the other positions of the
  largest free edge. [[4, T35–T38]][ref]
- If at least $`m-1`$ fixed labels lie on one side of the free interval, the
  fibre is connected. This includes the fibre fixing $`\{0,c\}`$ for every
  $`c>m`$ when $`m\le\lceil N/2\rceil`$. The unrestricted conjecture has only
  one fixed label on each side. [[3, §6]][ref]

### Bringing the short edges inside

Translate the $`m`$ free labels to $`[1,m]`$. The two outer
intervals of $`L,R`$ labels are one root. Call a free edge
*internal* if both ends are free labels, and *external* otherwise.

One could try to make lengths $`1,\ldots,m-1`$ internal, in
order, allowing changes of all free edges while keeping the
previous lengths internal. At the end the internal edges make
a tree and $`e_m`$ can slide to either nested position. We give
the first steps and a limitation of this approach.

For $`L=R=1`$ this strategy works through
[20 vertices](#computational-checks), with every intermediate
restriction still giving a connected graph. This includes the
unrestricted graph as the initial stage. At the final stage the
graph is the product of the slide graph on the $`m`$ free labels
and a single edge, recording the two positions of $`e_m`$.

**Four internal lengths.** *For $`m\ge5`$, one can make
lengths 1 through 4 internal, in order as above.*

When trying to move an external $`e_k`$ inside, let $`B`$ be its
branch, the set of labels away from the root after cutting it.
Write $`C=[1,m]\setminus B`$. This set is nonempty for $`k<m`$
since $`e_m`$ is also external. If a length-$`k`$ pair joins
$`B,C`$, we are done. Otherwise both sets are unions of whole
residue classes modulo $`k`$ on $`[1,m]`$. This proves the
first step. A single class of size $`s>1`$ cannot be $`B`$,
since its tree would need $`s-1`$ lengths among
$`2k,\ldots,(s-1)k`$ divisible by $`k`$. This proves the
second step too.

### A unique attachment

Suppose the step at $`k`$ fails. Keep the shorter lengths
internal and minimize $`|B|`$ in this component. A label in
$`B`$ that can attach to the root by length $`k`$ is a
possible root of the tree on $`B`$. Sliding $`e_k`$ suffices.

**Claim.** *Let $`m\ge2k-1`$. If the binary word of membership
in $`B`$ on the residues has no nontrivial rotational symmetry,
there is only one possible root in $`B`$.*

Suppose there are two. Take the first edge $`e_h`$ on the path
between them, starting at one of them, $`y`$. No allowed pair
of length $`h`$ can join $`B`$ to its exterior. Indeed, root
$`B`$ on the side of $`e_h`$ opposite the endpoint in $`B`$
of such a pair. Sliding $`e_h`$ to it would shrink $`B`$.

If $`h<k`$, this says that membership in $`B`$ has period
$`h`$ on the free interval. Since $`m-h\ge k`$, this gives a
forbidden rotation. If $`h>k`$, reflect to put $`y-k`$ in
the left outer interval. Then $`y\le k`$, so the other end of
$`e_h`$ is $`y+h`$. Consequently $`y+h-k\in B`$, yet this label
can attach to $`y-k`$ by length $`h`$, also impossible.

**Consequence.** *For $`k\ge3`$ and $`m\ge2k`$, the set
$`C`$ cannot consist of a single residue.*

In this case the claim applies. Reflect so that the unique
attachment is on the left. The right interval offers the
first $`\min(R,k)`$ positions of $`[m-k+1,m]`$ as possible
attachments by length $`k`$. Since $`m\ge2k`$, all of these
must be in $`C`$. Thus $`R=1`$ and $`C`$ is the class of
$`m+1`$. On the left, just one of the last $`\min(L,k)`$
positions of $`[1,k]`$ belongs to $`B`$, giving $`L\le2`$.

Length $`m`$ must attach a label of $`C`$ among the first
$`R`$ or last $`L`$ free labels. Neither $`m`$ nor $`m-1`$
is in $`C`$, so it attaches 1. Thus $`k\mid m`$ and both
$`k-1,k`$ are in $`B`$, forcing $`L=1`$. Now length $`m-1`$
has no position. Its sole internal pair $`1,m`$ crosses
between $`C,B`$, and its external pairs attach 2 or $`m-1`$,
both in $`B`$.

To finish the four steps for $`m\ge2k`$, each set needs at
least two residues, settling $`k=3`$. For $`k=4`$ two pairs
of residues cannot supply both lengths 1 and 2 internally.
They are either both adjacent pairs or both opposite pairs.
The [finite check][internal] for $`5\le m<2k`$ completes
the proof.

The lower bound $`m\ge5`$ matters. With $`m=4,L=1,R=2`$
take the lower endpoints $`(3,1,0,2)`$. Keeping lengths 1 and 2
internal permits just $`p_3=0,3`$. The only length-three pair
inside is $`1,4`$ and both labels are in the branch of $`e_4`$.
Allowing $`p_1=4`$ permits $`p_3=1`$.

### The fifth length

**Theorem.** *For $`m\ge6`$, after bringing the first four
lengths inside one can bring length 5 inside as well.*

The [direct check][internal] covers $`m\le9`$. Suppose
$`m\ge10`$ and take a smallest branch $`B`$ as above for
$`k=5`$. Each of $`B,C`$ contains at least two residue classes.
The unique attachment claim applies since 5 is prime. Reflect
to put the attachment $`y`$ in $`[1,5]`$. Thus $`L,R\le4`$.

Orient the tree toward the root. Write $`S_d`$ for the
subtree of free labels cut off by $`e_d`$, so $`S_5=B`$.
Call a free label *forbidden* for $`d`$ if it is an endpoint
of an allowed length-$`d`$ pair crossing between $`B`$ and
its complement, which includes the root. For $`d\ne5`$ the
following restrictions apply.

- If $`S_d\subset B`$, it contains no forbidden label for
  $`d`$. Otherwise a slide would shrink $`B`$.
- If $`S_d\subseteq C`$ contains a forbidden label for $`d`$,
  a slide enlarges $`B`$ by $`S_d`$. The enlarged branch must
  still be a union of classes, so $`S_d`$ itself is one.
  It cannot be just one class since its tree misses length 5.
  It cannot be all of $`C`$, since length $`m`$ cannot come
  inside and $`d=m`$ could not give such a slide. Consequently
  $`C`$ has three classes of which $`S_d`$ has two.

The latter exception occurs for at most one length $`t`$ in a
given tree. Two such subtrees cannot be disjoint and neither
can properly contain the other.

We give a [finite enumeration][fifth] of partial forests at the
two ends. In the exceptional case try all pairs of classes
$`D=S_t`$ in $`C`$. All edges besides $`e_5,e_t`$ must stay
within the parts $`B,D,C\setminus D`$, putting the root in
the last part. In the ordinary case use just $`B,C`$ with
the root in $`C`$.

Use the eight lengths

```math
 1,2,3,4,\qquad m-3,m-2,m-1,m.
```

Omit $`t`$ if exceptional and listed. Try both orientations
of allowed pairs within the parts. The child cannot be the
root, $`y`$, or forbidden for that length. Omit a short length
$`d`$ entirely if some remaining child for it has both partners
in $`[1,m]`$. For the lengths retained choose one pair each.
Together with $`e_5`$ they must have distinct children and no
cycle. Reject any choice in which a path from a label forbidden
for $`d`$ already uses $`e_d`$ on its way toward the root.

This is a fixed calculation for $`m\ge20`$, one per remainder
modulo 5. For a short length, children with both partners
available occur at $`d+1,\ldots,m-d`$. Each class occurs at
least twice there, so excluding $`y`$ still leaves every class.
Every retained short pair lies among the first or last eight
labels. Every long pair uses only the first or last seven free
labels and possibly the root. Tests at these two ends depend
only on the remainder, including which partners lie in the
outer intervals. The smaller cases use the same rules directly.

No exceptional case passes. Here is the full list of parameters
that pass in the ordinary case, counting partial forests.

| $`m\bmod5`$ | Residues in $`B`$ | $`L`$ | $`R`$ | Count |
| ---: | --- | ---: | ---: | ---: |
| 2 | 0, 1 | 4 | 1 | 8 |
| 2 | 0, 1 | 4 | 2 | 26 |
| 3 | 0, 1 | 4 | 1 | 10 |
| 2 | 1, 2, 4 | 3 | 1 | 2 |

In the first three rows let $`j`$ be the last free label
congruent to 2. In every surviving forest $`e_3`$ points from
$`j`$ to $`j-3`$, and $`e_j`$ attaches $`j-3`$ to the root.
Move $`e_j`$ to attach $`j`$ instead. This preserves $`B`$
and reverses $`e_3`$. Now $`j-3`$ is forbidden for 3 by its
partner $`j-6\in B`$. This would be the excluded exception.

In the last row $`e_{m-1}`$ joins 1 and $`m`$, and one of these
points inward by $`e_1`$. The child $`x`$ of $`e_4`$ is 2 or
$`m-1`$. It is forbidden for 1, hence outside $`S_1`$. Slide
$`e_1`$ to attach the pair $`1,m`$ at $`x`$ by the nearer
endpoint. This preserves $`B`$ but puts 1 in $`S_4`$, impossible
since $`1+4\in C`$. This finishes the proof.

### A failed step at length nine

There is a larger example even if we stop as soon as the
longest edge reaches either nested position. Take
$`m=12,L=1,R=2`$, on $`[0,14]`$ with $`p_{13}=p_{14}=0`$.
Use

```math
 (p_1,\ldots,p_{12})=(11,1,4,2,3,3,4,3,5,0,0,2).
```

Under slides keeping the first eight lengths internal, the
component consists of the eight independent choices

```math
 p_3\in\{4,7\},\qquad p_4\in\{2,6\},\qquad p_{11}\in\{0,3\},
```

with all other positions fixed. In particular length 9 cannot
move inside, and length 12 cannot move at all.

Here is a cut check. The vertices 7 and 6 are leaves at lengths
3 and 4. The following
table gives the other detached sets, away from the root.
An optional label occurs for some of the eight choices.

| Length | Always present | Optional |
| --- | --- | --- |
| 1 | 12 | |
| 2 | 1 | |
| 5 | 8 | |
| 6 | 9 | |
| 7 | 4 | 7 |
| 8 with $`p_{11}=0`$ | 1, 3, 8, 9 | |
| 8 with $`p_{11}=3`$ | 4, 11, 12 | 7 |
| 9 | 5 | |
| 10 | 10 | 6, 7 |
| 11 | 1, 3, 4, 8, 9, 11, 12 | 7 |
| 12 | 2 | 6 |

Checking pairs crossing each cut gives exactly the choices
above. Allowing length 8 outside suffices to reach a nested
position by $`p_8=0,\ p_5=1,\ p_{12}=1`$.

### A counterexample to the gate induction

For a general prefix let $`\Omega`$ be the block containing $`0,N`$.
A window $`W`$ is an interval containing all labels outside $`\Omega`$.
The entry of an outside label is the first label of $`\Omega`$ on
its path to 0. The source proposes two steps [[4, T38]][ref].

1. **Gates (C40).** If an outside label $`u`$ has $`u-m`$ or $`u+m`$
   in $`W`$, every component of the fibre has a tree in which the
   entry of $`u`$ lies in $`W`$.
2. **Pairs (C41).** Suppose $`e_m`$ hangs a subtree from a label
   of $`\Omega`$ outside $`W`$, and both ends of a pair of length $`m`$
   in $`W`$ lie in this subtree. Then we can move within the fibre
   to a tree with both ends of $`e_m`$ in $`W`$.

The second assertion for all prefixes would give the first by induction
on $`m`$, and the first would imply the staircase step above.

**Both assertions are false for every** $`N\ge14`$. Take $`m=4`$,
$`W=[1,10]`$, and use the prefix

```math
 (p_5,\ldots,p_{10})=(8,1,3,1,1,4),\qquad p_k=0\quad(k\ge11).
```

Its blocks are $`\Omega=\{0,4,8\}\cup[11,N]`$,
$`B=\{1,3,7,9,10\}`$ and the singletons $`2,5,6`$.
Consider all 24 choices

```math
 p_1\in\{1,2\},\quad p_2\in\{3,5\},\quad p_3\in\{3,6\},\quad
 p_4\in\{7,9,10\}.
```

Lengths 1, 2 and 3 attach the three singletons to $`B`$ in order.
Both possible partners of each singleton lie in $`B`$. Length 4
attaches the resulting tree to $`\Omega`$. Its labels are precisely
the nonmultiples of 4 in $`W`$, so **no** pair of length 4 inside
$`W`$ crosses this cut. The only crossing pairs are $`7,11`$,
$`9,13`$ and $`10,14`$. This proves closure under every free slide,
and each coordinate can be changed independently.

All outside labels enter at 11, 13 or 14. In particular 2 and 6 are behind
$`e_4`$ together, refuting both statements. This also rules out the one-switch
version C42 [[5, §2c]][ref]. The [exhaustive
check](computation.md#computational-evidence) gives the first failures at this
order. In the full slide graph take the least displayed choice for each free
position. Slide $`e_5`$ from $`\{8,13\}`$ to $`\{3,8\}`$, then $`e_4`$ from
$`\{7,11\}`$ to $`\{4,8\}`$.

### Long outer intervals

The same construction works with at least $`m`$ root labels on
**each** side of the window. This refutes even the version C45
that asks for a split of a pair while holding $`e_m`$ fixed.
Use $`N=21`$, $`m=4`$, $`W=[4,17]`$ and

```math
 (p_5,\ldots,p_{21})=(5,8,10,6,5,6,0,3,4,7,0,2,1,0,0,0,0).
```

Here $`\Omega`$ is the complement of $`W`$ together with $`7,11,15`$.
The other blocks are $`B=\{4,5,6,8,10,14,16,17\}`$ and the three
singletons $`9,12,13`$. Attach these to $`B`$ by lengths 1, 2 and 3
in order. Both partners of each singleton are again in $`B`$.
The outside labels now omit just the residue 3 modulo 4 in $`W`$.
All six crossing positions $`p_4=0,1,2,14,16,17`$ attach $`B`$ to
the exterior. This gives a component of 48 trees. Both outer
intervals can be extended arbitrarily. To add a label on the right
join it to 0 by the new longest edge. To add one on the left first
translate the tree up by one and join 0 to the new maximum.

### One nested position can be out of reach

The staircase case itself also needs care. With $`e_m`$ held in
a nonnested position the proposed gates would give access to **each**
of the two nested positions by one slide of $`e_m`$, after suitable
shorter slides [[4, T38(c)]][ref].

Take $`N=15`$, $`p_{14}=p_{15}=0`$ and hold $`p_{13}=2`$.
The following component permits $`p_{13}=1`$ as a next move,
but never $`p_{13}=0`$. Start at

```math
 (p_1,\ldots,p_{12})=(0,5,5,9,4,0,3,2,0,5,0,0).
```

To check this by hand, allow $`p_1\in\{0,1\}`$, $`p_2\in\{5,7\}`$,
$`p_6\in\{0,6\}`$ and the eight triples

```math
\begin{aligned}
(p_3,p_8,p_{11})\in\{&
(5,2,0),(5,3,0),(5,3,3),(8,0,3),\\[2pt]
&(8,2,0),(8,3,0),(8,3,3),(11,0,3)\}.
\end{aligned}
```

Keep the other positions fixed. The triples are exactly the trees on
the four blocks $`\{3,10\},\{8\},\{11\}`$ and the rest, using
$`p_3\in\{5,8,11\}`$, $`p_8\in\{0,2,3\}`$ and
$`p_{11}\in\{0,3\}`$. They are connected by single-coordinate
changes. Here are the checks that no slide leaves this set.

- For lengths 1, 2 and 6 the detached labels are the singletons
  1, 7 and 6, respectively. For lengths 4 and 5 they are 13 and 4.
  Length 7 detaches just 3 or just 10. In each case all partners
  are accounted for.
- Length 3 detaches just 8 or just 11. For lengths 8 and 11 the
  detached labels lie in $`\{3,8,10,11\}`$. The listed positions
  include every crossing pair.
- The side away from 0 for length 9 is $`\{4,9,13\}`$ with 7
  optional. For length 10 it is $`\{5\}`$ with 7 and 8 optional,
  and for length 12 it is $`\{12\}`$ with 6 optional. None gives
  another crossing pair of its own length.

In all 64 trees the path from 13 to 0 goes through 9, avoiding
$`e_{13}`$. The path from 1 uses $`e_{13}`$ when $`p_1=1`$.
Indeed, starting with the displayed tree, the successive assignments
$`p_1=1,p_{13}=1,p_1=3,p_9=1,p_{13}=0`$ reach the other target
by moving length 13 twice. This leaves the weaker staircase step
open.

### Token maps

For the second statement, root the contraction at the block containing
$`0,N`$. Give each other block the *token* equal to the length of its parent
edge. Trees with the same token map lie at slide distance exactly the number
of parent edges on which they differ. Change a parent edge of least depth in
the target tree first. Its new parent already has the target path to the
root, so the change is a legal slide.

In the thick case, after translation and reflection, the free labels are
$`1,\ldots,m`$, with $`0,m+1,\ldots,2m-1`$ in the root block. For any
permutation $`\sigma`$ of the tokens, use the parents $`i+\sigma(i)`$, with
parent 0 if $`i=\sigma(i)=m`$. This gives one tree of each class. Tokens
$`d<e`$ at positions $`i,i+d`$ can be exchanged by two slides between
these representatives. In the order with $`d`$ first, move the edge of
length $`e`$ to $`\{i,i+e\}`$, then move the edge of length $`d`$ to
$`\{i+d,i+2d\}`$. To sort the permutations, induct on $`d`$: the smaller
tokens can be placed between $`d`$ and its next larger neighbor in the
order restricted to tokens at least $`d`$, so the exchange can move $`d`$
past that neighbor.

In the full graph, token maps are permutations at the labels $`1,\ldots,N-1`$.
A permutation occurs exactly when every vertex reaches $`\{0,N\}`$ in the
digraph with arcs $`i\to i\pm\sigma(i)`$ inside the interval. A slide to a
new attachment vertex reverses the path from the old attachment vertex
inside its detached subtree to the new one, rotating the tokens along that
path. This yields the quotient used in the large computations. Attempts to
always climb in a lexicographic order or by the inner product
$`\sum_i i\sigma(i)`$, even after allowing the reflected tree to climb
instead, have counterexamples at **23 vertices**. There is a
**22-vertex** example whose token class needs three rotations to reach a
class that climbs lexicographically. [[5, §2u]][ref]

A separate induction deletes an extreme leaf. If every component reaches a
tree with 0 or $`N`$ a leaf and $`\mathcal S_{N-1}`$ is connected, then
$`\mathcal S_N`$ is connected. The two copies of $`\mathcal S_{N-1}`$ meet
by one slide: start with the star at 1 on $`[1,N]`$ and add $`\{0,N\}`$,
then slide $`\{1,N\}`$ to $`\{0,N-1\}`$. The missing step is reaching an
extreme leaf from every component. [[3, §5]][ref]

### One excedance

**Proposition.** A token class in the full graph with at most one
index $`a`$ such that $`\sigma(a)>a`$ reaches a tree with $`N`$ a leaf
in $`O(N)`$ slides. It reaches the star at 0 in $`O(N^3)`$ slides.

If there is no such index we have the identity permutation. Otherwise
there is just one nontrivial cycle, of the form

```math
d=i_0>i_1>\cdots>i_t=a,\qquad
\sigma(i_j)=i_{j+1}\ (j<t),\qquad \sigma(a)=d .
```

Indeed each nontrivial cycle requires an increase. Orient every
$`i\ne a`$ toward $`i-\sigma(i)`$, and $`a`$ toward $`a+d`$. This
last parent must exist by feasibility, and it is already attached
to 0 or is $`N`$. These choices therefore form a tree in the class.

Let $`D`$ be the branch cut off by $`e_d`$, initially containing $`a`$.
Bring $`i_{t-1},\ldots,i_0`$ into $`D`$ in order. If $`i=i_j`$ is
still outside, so is its parent $`h=i-i_{j+1}`$. Being smaller than
$`i`$, this parent cannot be in the cycle, since every smaller member
is in $`D`$. Its edge $`e_h`$ is still at $`\{0,h\}`$, since whenever
we move such an edge we add its whole branch to $`D`$. Slide it to
$`\{i,i_{j+1}\}`$, which does exactly that. Finally slide $`e_d`$
to $`\{0,d\}`$. Every edge of length larger than $`d`$ now hangs a
leaf from 0.

The polynomial path to a star follows from the
[descending cycle theorem](#separated-descending-cycles) below.
Thus every token class in **any** component missing the stars has
at least two excedances in each orientation of the label interval.

### How many minima can two excedances force?

Call $`i`$ an excedance if $`\sigma(i)>i`$. Let $E$ be the set of
excedances and $`k=|E|`$. In one token class we can simultaneously
bound the [numbers of positive local minima](local-minima.md#few-local-minima)
on all initial intervals. There is a representative $T$ with

```math
b_m(T)\le |E\cap[1,m]|+
\big|\{x-\sigma(x):x\notin E\}\cap[1,m]\big|,
\qquad b(T)(b(T)+1)\le k(2N-k-1).
```

Choose a representative minimizing the number of parents larger
than their children. A positive local minimum $`v\notin E`$ must
have a child, since otherwise we can point $v$ down. Each such
child $x$ satisfies $`v=x-\sigma(x)`$. This proves the first
inequality. The sum of all positive local minima is at most

```math
\sum_{i\in E}i+\sum_{x\notin E}(x-\sigma(x))
=\sum_{i\in E}\sigma(i)\le k(2N-k-1)/2,
```

which gives the second. In particular the first bound gives a test for the
[local theorem](local-minima.md#counting-minima-in-an-initial-interval)
directly on the permutation.

**Example.** Already for $k=2$ the order $`\sqrt N`$ is sharp.
For infinitely many $N$ there is a token class in which **every**
representative satisfies

```math
b_m(T)\ge \min(\lfloor m/2\rfloor,\ell)-2
\qquad(1\le m\le N),\qquad \ell\sim\sqrt N/4 .
```

One slide changing the permutation, followed by slides within the
new class, suffices to get down to at most two positive minima.

Take a power of two $`\ell\ge4`$. Put $`R=8\ell`$,
$`d=R\ell-2\ell`$ and

```math
y_0=d+1,\qquad y_i=1+R(\ell+i)\quad(1\le i<\ell),
\qquad N=y_{\ell-1}+2,\qquad t=\lfloor N/2\rfloor .
```

Write $`v_i=1+\mathrm{odd}(\ell+i)`$ for $`1\le i<\ell`$, using
the odd part, and $`v_\ell=2`$. This lists the even numbers from
2 to $`2\ell`$ once each, since each odd number in $`[1,2\ell)`$
has exactly one multiple by a power of two in $`[\ell,2\ell)`$.
Set $`z_i=y_i-v_{i+1}`$ for $`0\le i<\ell`$. Use two lists

```math
(1,3,4,\ldots,t,d),\qquad
(2,z_0,y_0,z_1,y_1,\ldots,z_{\ell-1},y_{\ell-1}).
```

Each slot holds the preceding number cyclically. Fix all other
slots. The lists increase and are disjoint since
$`t=R\ell-4\ell+1<z_0<d<y_0`$ and successive $y$'s differ by
at least $R$. The excedances are 1 and 2.

Follow parents from 1. The first step is to $`y_0`$. At each
$`y_i`$ the only option is down to $`v_{i+1}`$, since
$`2y_i-v_{i+1}>N`$. From $`v_i`$ with $`i<\ell`$ we must
iterate $`x\mapsto2x-1`$ until reaching $`y_i`$. Indeed the
intermediate slots, including $`v_i`$, are in $`[4,t]`$ and
carry $`x-1`$, so a downward step would return to 1. Doubling
$`x-1`$ reaches $`R(\ell+i)`$ exactly, and the different odd
parts prevent repetitions. Finally 2 points to $N$. Pointing
all unused slots down now proves feasibility.

Every even label in $`[6,2\ell]`$ points up on that path. No
smaller label can point up to it, since 1 and 2 jump beyond the
interval, 3 can go up only to 4, and the remaining upward
destinations are odd. This proves the lower bound.

In the representative just constructed, $`w=z_0+1`$ is fixed
and points to 0. Slide length $`z_0`$ from $`\{v_1,y_0\}`$ to
$`\{1,w\}`$. This reconnects the branch containing 1 and swaps
the tokens at 1 and $`y_0`$. We can now use the parents
$`1\to w`$, $`2\to N`$, $`y_0\to1`$ and point every other slot
down. These choices form a tree since $w$ points to 0. Thus
$`O(N)`$ slides suffice from any representative, and the
[few minima theorem](local-minima.md#few-local-minima) applies for large $N$.

The [check](../../scripts/graceful-sliding/check_two_excedances.py)
follows every possible parent on the forced path, checks the
change of permutation and verifies the new parent choices for
$`\ell=4,8,\ldots,128`$ (up to $`N=261123`$).

### Computing exact fibre components

There is also a recursion computing the components of an arbitrary
prefix fibre, including those in which some shorter fibres are
disconnected. The state is the word of component names, using the
least label of each component as its name. Two prefixes with the same
word have identical graphs of free position vectors. A choice for the
next edge is legal exactly when its endpoints have different names.
It replaces these names by their minimum. All resulting words admit
completions by descending lengths.

For a word $`w`$ with $`m`$ lengths free, return a function assigning
a component number to every completion. The function is constant
if the fibre is connected, in particular for $`m=1`$. Otherwise store
a branch for each choice of the length-$`m`$ edge, with a map from
the component numbers of that child to those of $`w`$.

1. Take one branch per distinct unordered pair of names at distance
   $`m`$. Parallel positions have identical completions linked by
   a slide. Recursively compute each child's function. Start each
   component of each child in a separate class.
2. For each two branches seek **identical** choices of all the shorter
   positions that work for both. Join the two classes for each common
   completion. These joins are precisely the missing slides of
   length $`m`$. The resulting classes therefore give the required
   component numbers.
3. In this search keep the word for the common edges, leaving out
   the two alternatives of length $`m`$. At each shorter length
   choose a nonloop join distinct from both alternatives, so both
   remain legal. Follow the two child functions and compose their
   maps. Stop a search if every possible answer on both sides already
   belongs to one class. If the alternatives become parallel, the two
   remaining words coincide. Pair up equal component numbers, assigned
   in a deterministic order. If one map has become constant, join
   its value to every value of the other map.

One can often stop after examining just a spanning forest of the
graph of length-$`m`$ joins. In every completed tree the length-$`m`$
edge can slide to a member of this forest. Indeed, the forest path
between its endpoint symbols must cross the cut of the deleted edge.
If all the classes for the selected joins have merged, this proves
connectivity. If they have not, the recursion includes all remaining
joins before reporting any split.

The optional `--compact` calculation switches to graphs on at most
eight symbols, in order of first occurrence. For each remaining
length store only the set of available pairs of symbols. To see why
this suffices even for a common completion, take the graph **before**
either of the two alternative contractions. A shorter choice is a
single pair in this graph. In each child follow the image of that
pair under the corresponding contraction. Any position realizing the
original pair works on both sides. Thus multiplicities can be dropped
even when the two children number their pairs differently. At the
transition from words to small graphs, read the two pair numbers for
each common physical position.

In particular, one may test connectivity with the second-longest edge held at
$`\{0,N-1\}`$. Reflection gives the result for its other position $`\{1,N\}`$.
For $`N\ge3`$ put the edge of length $`N-2`$ at $`\{1,N-1\}`$ in both. This
gives identical words, so some common completion joins the two fibres by a
single slide. [The computation](computation.md#computational-evidence) uses
this stronger test.

## Staircases with a shorter outer interval

We can improve the thick case using the graph version of the
15-puzzle [[16, Theorem 1]][ref]. The point is to find a large
set of labels on which we can permute tokens, even with many
lengths absent from that set.

**Staircase theorem.** *A staircase fibre with $`m`$ free lengths
is connected if one outer interval has at least*

```math
 m-\sqrt m/50
```

*labels.* The earlier bound $`m-1`$ remains useful at small orders.
In particular the improvement over it is unbounded.

Translate and reflect so that the free interval is $`[1,m]`$ and
the root contains 0 and $`[m+1,m+s]`$. Put $`q=m-s`$. We need
only handle $`q\ge2`$ with $`m\ge2500q^2`$. We will bring
$`e_m`$ to $`\{0,m\}`$. This leaves $`m-1`$ free lengths and a
right interval of size $`s+1`$, so induction applies.

### An interval on which to exchange tokens

Call lengths above $`s`$ among the free lengths *long*.
Keep their edges for now and contract their trees, including
the tree containing the root. Every nonroot tree has one outgoing
edge toward the root, of some length $`d\le s`$. If its maximum
label is $`x`$, put this edge at $`\{x,x+d\}`$. These choices
all work together, since the maximum strictly increases until
the root is reached. The [token map argument](#token-maps)
makes the changes by slides.

Use the middle interval

```math
 I=[q,s].
```

A long edge between two free labels misses $`I`$, since the two
labels must be below $`q`$ and above $`s`$, respectively. Any
long edge from $`i\in I`$ goes to the root. We may place it at
$`\{i,i+d\}`$ as well, since $`m<i+d\le m+s`$.

We are now using the parents $`i+d`$ throughout $`I`$, with
arbitrary tokens $`d`$ there. Any permutation of those tokens
gives a tree with everything else unchanged. In fact a path
leaving $`I`$ upwards goes to the root or to a long-edge tree
with maximum above $`s`$, from which it never returns to $`I`$.
Consequently we may use the [two slides](#token-maps) of the
thick case for the following operation on $`I`$.

*Exchange $`d`$ with any larger token at distance $`d`$.*

### Finding two consecutive tokens

At most $`2q-1`$ of all the tokens are outside $`I`$. Thus some
two consecutive tokens $`a,b=a+1`$ in $`[2,4q+1]`$ are present.
In particular $`m\ge100b^2`$.

Here is a way to move a token $`d`$ one step of size $`d`$ in
either direction if there are at least $`d(d+1)/2`$ positions
ahead in the interval. When the destination has a smaller
token $`c`$, move that token one step in the same direction,
recursively. It leaves a strictly larger token in its place.
Repeat until the exchange with $`d`$ is possible. The distance
needed is at most $`d+(d-1)d/2`$, and no position behind the
starting token is used.

Bring $`a`$ into the middle third of $`[1,m]`$ by such steps.
If $`b`$ is outside the middle half, bring it just inside that
half by the same rule. These latter steps stay within $`b^2`$
of the part traversed, so they miss $`a`$.
Now take the tokens $`c<a`$ still in $`I`$ in increasing order.
Walk each left by steps of size $`c`$ until it lies among the
first $`c`$ positions of the remaining interval. Set those
positions aside before proceeding. A token already set aside
needs no move. Each walk can shift either of $`a,b`$ to the right
by at most $`c`$.

Discard the first $`b^2`$ positions of $`I`$ for the moment.
On the remaining interval $`H`$, the tokens $`a,b`$ are the
smallest two and are still far from either end.

### A graph for the puzzle

List the positions in $`H`$ congruent to the position of $`a`$
modulo $`a`$ as $`x_0,x_1,\ldots,x_l`$ in order. Put $`a`$
at $`x_0`$ by successive exchanges. This shifts $`b`$ by
at most $`a`$.

Use $`b`$ as the empty square on a graph on
$`H\setminus\{x_0\}`$. For each pair of positions at distance
$`b`$ we have the following edges of this graph.

- If neither position is listed, use the pair itself.
- If one is $`x_i`$, join the other position to both $`x_i`$
  and $`x_{i+1}`$, whenever the indicated vertices exist.

Both positions cannot be listed since $`a\ge2`$ and $`b=a+1`$.
These puzzle moves can all be performed, returning $`a`$ to
$`x_0`$. For the extra edge to $`x_{i+1}`$, first walk $`a`$
to $`x_l`$, shifting the token at $`x_{i+1}`$ to $`x_i`$.
Make the exchange using $`b`$, then undo the walk.

The graph contains a 2-connected subgraph covering every
position at distance at least $`3b^2`$ from both ends of $`H`$.
To see this, take the consecutive listed vertices $`x_i`$ with
$`i\ge1`$ and $`x_i\pm b\in H`$. Join each to the next by
both two-step paths through $`x_i\pm b`$. Also join each to
the vertex $`b`$ indices later, when both are in the list
just chosen, by steps of size $`b`$ from $`x_i`$ to
$`x_{i+b}=x_i+ab`$. The internal positions on the latter
paths are unlisted by coprimality.

Deleting an unlisted vertex leaves the listed vertices connected
by the two-step paths. Deleting an interior listed vertex leaves
a path jumping over it because there are more than $`b`$ listed
vertices in the chosen range. All other surviving vertices still
reach a listed vertex, proving 2-connectivity. For coverage, start
at any unlisted position in the indicated interior. Stepping by
$`b`$ in both directions reaches the nearest listed positions
within $`ab`$, so this is one of the longer paths above.

This subgraph contains the position of $`b`$, has more than
seven vertices and has vertices of degree at least three.
Wilson's theorem therefore allows every even permutation
of its other tokens, returning $`b`$ to its position. Write
$`P`$ for these other positions. We have

```math
 |P|\ge m-2q-8b^2-1\ge 9m/10.
```

In particular we can specify the positions of any two of the
tokens on $`P`$, correcting parity on two unused positions.
This freedom persists if any token there is replaced by another
larger than $`b`$ while retaining the upward parents on $`I`$
and the same conditions outside.

### Bringing the longest free edge home

Here is a useful move on a long edge of length $`k`$ joining
a free label $`x`$ directly to the root. Suppose $`x\notin P`$.
Find $`y\in P`$ such that $`d=|x-y|`$ is a token on $`P`$ with
$`d>q`$. This is possible since each of the at most $`m/10`$
absent tokens excludes at most two positions, and at most
$`2q`$ more are too close. Put $`d`$ at $`y`$. If necessary,
slide it to $`yx`$, attaching $`y`$ directly to $`x`$.
Slide $`e_k`$ to $`\{y,y+k\}`$ at the root.

Now $`d`$ attaches the former branch of $`x`$ to $`y`$.
Put it in the usual upward position at the maximum of the
long-edge tree just separated from the root. This is possible by
the increasing maxima rule. In detail, $`y`$ had no other long
edge, and all previously nonroot long-edge trees outside $`I`$
keep their outgoing edges. The assignment to long-edge trees
therefore already agrees with the new upward choice, so the token
map argument applies. This move imports $`k`$ into $`P`$ in place
of $`d`$. The freedom on $`P`$ persists.

If $`m`$ is in the long-edge tree at the root, follow its path to
the root. If the last edge has length $`m`$, we can already slide
it to $`\{0,m\}`$ or it is there. Otherwise apply the move just
proved to this last edge. Its free endpoint is outside $`I`$
since $`m\notin I`$ and no internal long edge touches $`I`$.
Now $`m`$ is the maximum of a nonroot long-edge tree.

The edge $`e_m`$ always joins a free label directly to the root.
Import its token into $`P`$ by the same move if necessary. This
does not change the fact that $`m`$ is a nonroot maximum. Let
$`c\le s`$ be its token, so it points to $`m+c`$ in the root.
There are two cases.

1. For $`c\le m/2`$ choose $`y,y+c\in P`$ such that $`d=m-y`$
   is a token on $`P`$. Of the $`m-c`$ candidates, at most
   $`3m/10`$ are excluded. Put tokens $`d,m`$ at $`y,y+c`$,
   respectively. Now $`y`$ points to $`m`$ and $`y+c`$ to the
   root. Slide $`e_c`$ to $`\{y,y+c\}`$. The path from $`m`$
   to the root now uses $`e_m`$.
2. For $`c>m/2`$ choose $`y\in P`$ above $`m/2`$ with $`d=m-y`$
   a token on $`P`$, and put it at $`y`$. Slide $`e_c`$ to
   $`\{y,y+c\}`$, then $`e_d`$ to $`\{m,m+d\}`$. Both new
   upper endpoints are in the root. This exchanges $`d,c`$
   and keeps the upward form, with $`c>b`$. We can now put
   token $`m`$ at $`y`$ using the puzzle again. Slide $`e_d`$
   back to $`\{y,m\}`$.

Either way $`e_m`$ can slide to $`\{0,m\}`$. This proves the
staircase theorem.

## Sorting upward trees

The condition on the **outer interval** can be almost eliminated
if we can first arrange that all parents point the same way.
In fact the following problem just uses permutations.

Take $m$ free labels $`[1,m]`$ and suppose the root includes
0 and $`[m+1,m+s]`$. Call a permutation $P$ of $`[1,m]`$
*upward* if

```math
 x+P(x)\le m+s\qquad (1\le x\le m).
```

Its representative is the tree with parents $`x+P(x)`$. Again
paths stop on reaching the root. Any tree with this token
map reaches the representative by the [token map argument](#token-maps).

**Upward theorem.** *For every $`s\ge1`$ all upward representatives
are in the star component of the fibre. For $`s\ge3`$ they are
connected to one another even by pairs of slides that end
upward. Allowing arbitrary slides, the bounds for $`s=2,3`$
are $`O(m^3),O(m^4)`$ respectively. For $`s\ge4`$ we can use
$`O(m^2)`$ slides with the pairs restriction.*

For $`s=1`$ the only upward order is decreasing. For
$`s=3`$ and $`m\ge3`$ the test includes
$`6\cdot3^{m-3}`$ token maps, by filling slots from the right.
In the full problem there is just one root label on the right,
and many trees have tokens that must point down.

### An exchange with the unit on the right

Let $`y=x+d`$ and suppose both orders of $`d,e`$ at $`x,y`$
are upward. Starting with $d$ at $x$, slide $e$ from $y$ to
$`\{x,x+e\}`$ and then $d$ to $`\{y,y+d\}`$. This works as
long as the upward path from $`x+e`$ avoids $y$. Indeed $x$
points to $y$ before the first slide, and afterwards $y$
points back to $x$. For $`e>d`$ the path test is automatic.

We will also use $`e=1<d`$ when all tokens strictly between
$x$ and $y$ are larger than $d$. The path from $`x+1`$ then
jumps right over $y$. The moves can always be reversed.

### Growing a suffix

Induct on $m$, sorting the tokens into decreasing order.
An exchange at distance one moves 1 to the right past any
neighbor, since the larger token moves left. Thus we can put
1 last. Suppose the last $k$ slots now contain $`1,\ldots,k`$
in decreasing order. Use

```math
 a=m-k,\qquad y=a+1,\qquad t=k+1.
```

We can rearrange this suffix into **any** upward order by
induction, with the same $s$. Its slots translate to $`[1,k]`$
and its paths stay in the suffix until reaching the root.

Walk $t$ to the right by steps of $t$ while still within
$`[1,a]`$. This works since all other tokens there are
larger, and $`a+t=m+1`$. Write $x$ for the slot reached.
If $`x=a`$ we already have a sorted suffix of size $`k+1`$.
Otherwise

```math
 2\le c=y-x\le t .
```

We will put $c$ at $x$ and 1 at $y$.

- If $`c=t`$, just move 1 to the beginning of the suffix.
- If $`c<t`$, arrange the suffix as $`c,1`$ followed by the
  remaining tokens in decreasing order. This is upward since
  no token is shifted right by more than two slots from
  decreasing order. Exchange $c$ at $y$ with $t$ at $x$ by
  distance $c$. Move 1 one slot left past $t$. Here we use
  $`y+1+t=m+3\le m+s`$.

All tokens strictly between $x$ and $y$ still exceed $t$.
Use the exchange with 1 on the right, then move 1 right from
$x$ to $a$. The last $`k+1`$ slots now contain exactly
$`1,\ldots,k+1`$. For $`c=t`$ simply move 1 to the end.
Otherwise the suffix starts $`1,c,t`$, with the rest in
decreasing order. Exchange $`1,c`$ and undo the preparation of
a suffix starting $`c,1`$, this time on $`k+1`$ slots.
This is still a smaller problem since $`x<a`$ gives $`a\ge2`$.

This completes the induction. All free labels now hang from
$`m+1`$. The [double stars](near-stars.md#double-stars) on $`[0,m+1]`$,
with the ends identified, reach the star at 0.

### A linear preparation

For $`s\ge4`$ prepare $`c,1`$ at the front of a decreasing
list of $n$ tokens directly. Omit 1 for the moment. Token 2
can walk by steps of one or two on the shortened list. Insert
1 between the two slots for a step of one, or just after
both for a step of two. The exchange now has distance two.

For $`c=2`$ walk 2 left by single steps to the beginning.
Otherwise walk 2 left to just after $c$. Jump 2 left over
$c$, then take one step right. In the shortened list this
changes consecutive entries by

```math
 (d,c,2)\ \longrightarrow\ (2,c,d)
 \longrightarrow\ (c,2,d).
```

Repeat until $c$ is first, then walk 2 right by single steps
to the end. Insert 1 after $c$. All entries except these
first two are now in decreasing order.

No token larger than two ever moves more than two slots
right of its original slot on the shortened list. Even when
inserting 1 before it we have $`x+P(x)\le n+4`$. Thus we can
walk 1 between successive insertions, using only a bounded
number of steps per jump since we stay next to 2, plus
$`O(n)`$ steps at the ends. This gives $`O(n)`$ slides for
the preparation. Each growth step now takes $`O(m)`$ slides.

The [checker][upcheck] replays the intermediate trees and
orients them afresh. For $`1\le m\le8`$ it checked all 2,187
orders with $`s=3`$ and 8,193 with $`s=4`$, using 1,219,714
individual slides. It also tests random larger inputs.

```sh
uv run scripts/graceful-sliding/check_upward.py
```

[upcheck]: ../../scripts/graceful-sliding/check_upward.py

### Two adjacent labels in the root

Here is a way through the case $`s=2`$, where keeping the
representatives upward after every exchange is too restrictive.
For example at $`m=4`$, starting at $`(3,4,2,1)`$, even
allowing **all** distance exchanges with upward result only
adds $`(3,4,1,2)`$ and $`(2,4,3,1)`$.

Reflect by $`x\mapsto m+2-x`$ and put $`n=m+1`$.
Use only $`[0,n]`$ with 0 and 1 identified. We must sort
tokens on $`[2,n]`$ that permute $`[1,n-1]`$, with each
token $d$ at a slot $`i\ge d`$ pointing to $`i-d`$.
We want the star at 1.

Take the token $a$ at $n$ and put $`h=n-a`$. Every slot
strictly between $a$ and $n$ is fixed, meaning it has its
own token and points to 0. Indeed consider tokens larger
than $a$ in decreasing order. The slots $`[2,a]`$ have an
instance of the same problem. Sort them by induction, carrying
along any attached trees. If $`h=1`$ we are done. Otherwise
put $`m=n-1`$. We will sort the last slot by placing length
$m$ at $`\{1,n\}`$, leaving a downward instance on $`[2,m]`$.

If $`a=1`$, label $n$ hangs from $m$ by length 1. Put $m$
in place as claimed, then slide the unit edge from $`mn`$
to $`\{m-1,m\}`$.

#### When $h$ is in the sorted part

Suppose $`2\le h\le a`$. Make $h$ lie below the edge
$`\{1,a\}`$. If $`h=a`$ this is already true. Otherwise
move the complementary pair $`h,a+1-h`$ from center 1
to center $a$ on $`[1,a]`$. Use the reverse of the
[single pair path](near-stars.md#double-stars), or the middle singleton
move if the labels coincide. Keep length $`a-1`$ fixed.

Use the following new edges in order. The lengths are
$`a-1,m,a`$ respectively.

```math
 \{h,m\},\qquad \{1,n\},\qquad \{0,a\}.
```

Indeed the first slide takes $n$ along with the branch of $a$
to $m$. The second reattaches this branch, now including $m$,
at $n$. The third takes $a$ and its branch off $n$.
Now 1 and $a$ are connected through the root, so undo the
pair move with these two ends identified. This also carries
$m$ hanging from $h$. The smaller instance is sorted through
$`a-1`$, has all intermediate slots fixed, and has token
$`a-1`$ at $m$.

#### When $h$ is beyond the sorted part

Suppose $`h>a\ge2`$ and put $`b=h-1\ge a`$.
Use the two rows of new edges in order, **omitting the two
parenthesized moves** for $`b=a`$.

```math
 \begin{array}{cccc}
 \{a,n\} & \{h,m\} & \{1,n\} & \{b,m\} \\[2pt]
 (\{a,m\}) & \{0,h\} & (\{b-a,b\}) & \{1,a\}
 \end{array}
```

The first edge puts $h$ below $n$ and both below $a$.
Again move the branch at $a$ to $m$ and reattach through
$n$. Move the branch of $h$ containing $m$ to $b$.
For $`b>a`$, also move the branch at $b$ to $a$.
In either case $a$ now has $h$ below it, so its edge of
length $h$ can go to $`\{0,h\}`$. For $`b>a`$ the leaf $b$
can now point down by length $a$. Finally the branch at $m$
contains $a$, giving the last slide.

The smaller instance has token $b$ at $m$. If $`b>a`$
the slot $b$ has token $a$, while $`[2,a]`$ is already
sorted in both cases. This completes the induction.

#### Counting slides for two root labels

After sorting the prefix, call the remaining cost $`F(a,h)`$.
The cases $`h=1`$ and $`a=1`$ cost at most two slides.
When $`2\le h\le a`$ the pair operation costs $`O(a)`$ by
subtractive Euclid, and we recurse with $`(a-1,h)`$.
At $`h=a+1`$ the constant cost moves leave $`(a,a)`$.
Thus $`F(a,h)=O(a^2)`$ for $`h\le a+1`$.

For $`h>a+1`$ the remaining two calls are
$`(a,h-1-a)`$ and $`(h-1,a)`$. The second costs $`O(h^2)`$.
The first decreases $h$ until the earlier bound applies.
Thus in this range $`F(a,h)=O(h^3)`$. In the original
recursion sorting successive prefixes, the gaps $h$ sum to
$`n-1`$ and there are at most $n$ prefixes. The total cost
is $`O(n^3)`$.

This gives a polynomial cost for $`s=3`$ too, if we allow
intermediate trees of arbitrary shape. To prepare a suffix
starting $`c,1`$ followed by decreasing entries, sort that
target and reverse the path. First move 1 to the end. Every
token now fits the upward bound for just **two** root labels
on the right. Apply the two-label result on the suffix.
It uses no label to the left of the suffix. This gives
$`O(m^4)`$ slides over all growth steps.

The [two-label checker][twocheck] verifies 252,863 slides for
all 2,047 downward trees through $`n=12`$. It also checks 40
larger examples. The decreasing chain of tokens from $n$ to 1,
with all other slots fixed, enumerates the inputs.

```sh
uv run scripts/graceful-sliding/check_two_roots.py
```

[twocheck]: ../../scripts/graceful-sliding/check_two_roots.py

### Separated descending cycles

Call a nontrivial cycle **descending** if it has one excedance.
Write it in increasing order from $a$ to $d$. Each label after
$a$ has the previous label as its token, and $a$ has token $d$.
Call $`[a,d]`$ its interval.

**Theorem.** *Suppose there are $k$ nontrivial cycles, all descending
and with disjoint intervals. Order them from left to right. For
each interval $`[a,d]`$ suppose neither $`d+1`$ nor $`a+d`$ starts
a later interval other than the last. Then the tree reaches the
star at 0 in $`O(N+kN^3)`$ slides.*

In particular the extra condition is vacuous for one or two cycles.
Two cycles can have an unbounded number of displaced labels.

#### The attachment outside the interval

Use downward parents except for each $a$, which must go to $`a+d`$.
To see that these choices work, follow the path from $`a+d`$ until
it reaches $`[0,d]`$, counting $N$ as 0. A fixed label takes us to
0. A start of the last interval also leads to 0 since its parent
is beyond the last cycle. In every other case we step down by more
than $d$, arriving at a label $`r<a`$. This proves acyclicity
since each increase is followed by a return strictly below its
starting point. Similarly the path from $`d+1`$ goes to 0
without visiting any label in $`[1,d]`$.

Clear the cycles from left to right. Thus the current cycle is
the first one and every previous interval is fixed at 0. Delete
lengths 1 through $d$. Each remaining tree meets $`[0,d]`$
exactly once. Contract these trees. In this picture length $d$
links $a$ to $r$, and its position 1 would link 1 to 0.
These two facts about the outside trees are all we will use.

We will move length $d$ to position 1 and leave lengths
$`1,\ldots,d-1`$ pointing down from the distinct slots
$`2,\ldots,d`$. The [two-label theorem][two-root] then sorts
these lengths to the star at 1 on $`[1,d]`$. Slide length $d$
to $`\{0,d\}`$, and slide $`d-1,\ldots,1`$ in that order back
to 0. Each step moves the remaining branch at 1 through its
largest label. This clears the interval without moving a longer
edge. The cost per cycle is $`O(d^3)`$.

[two-root]: #two-adjacent-labels-in-the-root

#### Moving the attachment to 1

Write $`(i,x)`$ for setting $`p_i=x`$, and $S$ for the slide
$`(d,1)`$. Before $S$ we regard the link $`\{a,r\}`$ as
a fixed chord. The slide is legal precisely when the chord
lies on the path from 1 to 0. After $S$ we have 1 and 0
identified.

For $`a=1`$ we are already done. If $`r=0`$, use $`(i,1)`$
for $`i=1,\ldots,a-1`$ in order, then $S$. This is the
same branch move as above, in reverse. This case alone proves
the assertion for [one excedance](#one-excedance).

Here are all the other cases with $`a\ge3`$ except
$`(a,r)=(3,2),(4,2)`$. Use $S$ at the end of each.

- For $`r=1`$ do $`(1,a-1)`$. This pulls 1 under $a$.
- For $`r=a-1`$ do $`(a-1,1),(1,a-2)`$. The first
  slide brings both chord endpoints under 1. The second
  reattaches through $`a-1`$, leaving 1 under $a$.
- For $`2\le r\le a-3`$, use [Euclid](near-stars.md#double-stars)
  in reverse on $`[0,a-1]`$ to put the pair $`1,a-2`$
  at center $`a-1`$. The chord carries $a$ along at $r$.
  Do $`(a-1,1),(1,a-3)`$. The first slide takes this
  pair and its center to $a$ via 1. The second points
  $`a-2`$ down. The two slots $`1,a-1`$ are below $a$.
- For $`r=a-2`$ and $`a\ge7`$ use
  $`(1,1),(a-2,2),(2,a-4)`$. This puts 1 under 2, then
  $a$ below 2, then the whole branch under $`a-4`$ via $r$.
  For $`a=5,6`$ respectively use
  $`(1,1),(2,2),(4,1)`$ and $`(1,1),(2,1),(3,3)`$.
  In both cases 1 ends up below $a$, with $r$ still at 0.

In each case after $S$ all slots above 1 point down, as seen
by tracing the branches just moved.

For $`(a,r)=(3,2),(4,2)`$, let $b$ follow $a$ in the cycle.
Use the indicated row from left to right.

```math
\begin{array}{cl}
 b=a+1 & (1,a), S, (1,a-1) \\[2pt]
 b>a+2 & (1,1),(2,a), S,(2,a-2) \\[2pt]
 (a,b)=(3,5) & (2,1),(1,4), S,(1,1) \\[2pt]
 (a,b)=(4,6) & (3,3),(2,1),(4,0),(1,1), S
\end{array}
```

One can check the rows on $`[0,b]`$ alone. Initially $b$ hangs
from $`b-a`$ by length $a$, and all other labels except $a$
are at 0. In the first row $b$ hangs from 1, so the unit slide
attaches it to $a$. In the second, $`a+2`$ is fixed.
The first two slides put 1 under 2 and attach the branch
through $a$ at $`a+2`$. In the third row the chord ends and
5 move below 1 and then 5 attaches to 4. In the last row
3 first attaches to 6. The next slide takes this whole branch
to 1 via 3. Length 4 can now move to 0 via 4, putting 1
below 2 after the unit slide.

#### When the chord is the first unit pair off 0

It remains to handle $`a=2,r=1`$. Take the largest $k$ such
that the cycle starts with $`2,3,\ldots,k`$. Thus
$`3,\ldots,k`$ hang from 1, and $`k+1`$ is fixed at 0
or represents 0 when $`k=d`$.

Do $`(1,k)`$. This attaches the whole branch of 1 via $k$.

- If $`k=2`$, finish with $`S,(1,1)`$.
- If $`k=3`$, do $`(2,0),(1,2),S`$. This pulls 1
  under 2 and attaches 3 to 2.
- Otherwise do $`(k-1,0),(k-2,2),S,(1,1)`$. The branch
  at 1 moves to 0 via $`k-1`$, then 2 and 1 move to $k$
  via 2. After $S$, the branch at $k$ contains 2 and can
  move back to 1.

All three endings meet the required downward condition.

The [checker][desc-check] rebuilds the full tree after each slide.
With all displaced labels at most 11, it tested 8,045 inputs and
810,617 slides. This includes 957 cycles with $`r>0`$. It also
tests larger examples with this interaction forced.

```sh
uv run scripts/graceful-sliding/check_descending.py
```

[desc-check]: ../../scripts/graceful-sliding/check_descending.py

## Computational checks

### Gates and nested positions

With `--gates` the [prefix program](computation.md#computational-evidence)
also computes all possible entries for each outside label in each component.
Merge the symbols at the ends of the longest free edge and use the child
component numbers as above. If a block joins the root, all entries in this new
block map to the endpoint in the old root. The labels of the block itself have
that same entry. Take unions over all branches of the component, including
parallel positions.

For each eligible label and direction it suffices to check the
smallest window containing the outside labels and the specified
partner. For C41 it suffices to use the hull of the outside labels.
If no position of $`e_m`$ in the component lies inside the hull,
then in every tree the branch behind $`e_m`$ is a union of residues
modulo $`m`$ in the hull. Otherwise a pair across the cut would give
such a position. So to detect a pair behind $`e_m`$ just test whether
some label behind it has a partner in the hull. This is read off
before mapping entries in the newly added block to the old root.

The counts are of components over distinct words with at least
one free edge. A component failing several tests for the same
assertion counts once. Both assertions hold through 14 vertices.

| Vertices | Words | Components | Fail C40 | Fail C41 |
| ---: | ---: | ---: | ---: | ---: |
| 14 | 67,311 | 84,872 | 0 | 0 |
| 15 | 255,735 | 312,645 | 4 | 4 |
| 16 | 1,046,669 | 1,248,218 | 40 | 24 |

The `--stairs` test starts at a staircase and holds a nonnested
position $`b`$ of the largest free length. It tests each component
for a common completion with each nested position, and with the
set of positions strictly between $`b`$ and the nearer nested one.
By reflection take the left outer interval no longer than the right.
Through 21 vertices the nearer nested position is always possible.
The first failure for the other position occurs on 16 vertices.
Of 683 cases on 21 vertices, six allow only the nearer choice.

Build `/tmp/prefixes` as in the [prefix
computation](computation.md#computational-evidence).

```sh
cd scripts/graceful-sliding
/tmp/prefixes 15 --gates
/tmp/prefixes 20 23 --stairs
/tmp/prefixes 21 23 --stairs
```

The [internal edge checker][internal] handles the small cases of
[bringing short edges inside](#bringing-the-short-edges-inside).
Contract the root and merge parallel choices for each length.
The outer intervals may be capped at $`m`$ and reflection allows
$`L\le R`$. For each union $`B`$ of residue classes, enumerate
all trees in which exactly $`e_k`$ joins $`B`$ to its complement.
These are exactly the trees with $`e_k`$ external and no direct
move inside. Repeatedly delete trees with a legal slide to any
tree outside the remaining set. No trees survive in these cases.

| $`k`$ | $`m`$ | Trees before deletion |
| ---: | ---: | ---: |
| 3 | 5 | 402 |
| 4 | 5 | 738 |
| 4 | 6 | 5,209 |
| 4 | 7 | 28,277 |
| 5 | 6 | 7,410 |
| 5 | 7 | 66,449 |
| 5 | 8 | 562,472 |
| 5 | 9 | 4,420,984 |

The checker also verifies both closed components and escape
paths at $`m=4,12`$. The [end calculation][fifth] handles
all $`m\ge10`$ for the [fifth length](#the-fifth-length),
including the forced positions used after the table.

```sh
uv run scripts/graceful-sliding/check_internal.py
uv run scripts/graceful-sliding/check_fifth.py
```

For the [internal lengths](#bringing-the-short-edges-inside) test with the
[prefix program](computation.md#computational-evidence), omit **both** end
positions for each length from 1 through $`k`$, for every $`0\le k\le N-2`$.
At each restricted step $`d`$, all $`d+1`$ trees have representatives on
$`[1,N-1]`$ since $`e_{N-1}`$ joins this interval to the extremes. So the
[extension argument](extreme-spokes.md#testing-forbidden-edges) works. These
graphs are connected through **20 vertices**, including 18 restrictions at
that order. The compact audit on 10 vertices checks 3,470 words and 482,086
completion vectors.

```sh
/tmp/prefixes 10 18 --internal --audit --compact
/tmp/prefixes 20 20 --internal --compact
```

[fifth]: ../../scripts/graceful-sliding/check_fifth.py
[internal]: ../../scripts/graceful-sliding/check_internal.py
[ref]: references.md
