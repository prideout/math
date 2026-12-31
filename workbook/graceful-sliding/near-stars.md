# Near stars

- [Overview](#overview)
- [Double stars](#double-stars)
- [Four misplaced star edges](#four-misplaced-star-edges)
- [Disjoint transpositions](#disjoint-transpositions)
- [Trees close to a star](#trees-close-to-a-star)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

We give a quadratic path to a star for [all trees whose edges
touch](#double-stars) 0 or $`N`$, including all trees in the same token
classes. A [finite argument on cones](#four-misplaced-star-edges) gives the
same bound for at most four misplaced edges, for every $`N`$. A [linear
bound](#disjoint-transpositions) holds for permutations consisting of at most
five disjoint transpositions and fixed points.

A separate construction gives a [path to the star at
0](#trees-close-to-a-star) whenever at most $`\lambda N/\log N`$ edges miss 0,
for an absolute $`\lambda>0`$ and sufficiently large $`N`$. The proof uses a
recursion on prime multiples. A matching
[limitation](#a-limit-on-using-spare-leaves) comes from the Schinzel–Szekeres
function. For at most $`k\le N^{1-\epsilon}`$ exceptions with fixed
$`\epsilon>0`$ we obtain $`O(k\log N)`$ slides.

## Double stars

**Theorem.** If every edge touches 0 or $`N`$, the tree reaches the
star at 0 in $`O(N^2)`$ slides. More generally this holds if, after
contracting $`\{0,N\}`$, each label $`i`$ has token $`i`$ or $`N-i`$.

Indeed, in the token version reattach each label directly to the
appropriate extreme, retaining its token. This gives the first case.
The theorem allows intermediate trees of arbitrary shape.

Write $`R_i=N-i`$. In a double star, labels $`i`$ and $`R_i`$ attach
to the same center, since otherwise they would use the same length.
Give the pair bit 0 for center 0 and bit 1 for center $`N`$, writing
$`f_i=f_{R_i}`$ for that bit. The independent bits have indices
$`1,\ldots,m`$ where $`m=\lfloor(N-1)/2\rfloor`$. If $`N`$ is even,
its middle label can switch centers freely.

We use two elementary paths [[5, Propositions 12.22–23]][ref].

- The two stars are joined. In the star at 0, increase the lower
  endpoints for lengths $`1,\ldots,N-1`$ by one in that order, then
  for $`1,\ldots,N-2`$, and so on. Each intermediate vector is a
  staircase.
- A single bit 1 can be cleared. More generally, suppose all edges
  are at 0 except that $`a<b`$ hang from $`a+b`$, each by the other's
  length. Put $`h=b-a`$. Rehang $`b`$ at $`h`$. If $`h\ne a`$ move
  $`e_h`$ from $`\{0,h\}`$ to $`\{a,b\}`$. Now slide $`e_b`$ to
  $`\{0,b\}`$. For $`h=a`$ finish by reattaching $`a`$ to 0. Otherwise
  $`a,h`$ hang from $`b=a+h`$, so subtractive Euclid finishes.

In the sequences below, $`x\to y`$ means to replace the edge of length
$`|x-y|`$ by $`\{x,y\}`$. We give the endpoint in the component detached
from 0 **first**. Thus the arrows also specify how to check the cuts.

### Making the first two bits agree

Induct on $`N`$, the case $`m\le1`$ being immediate. If the first
two bits differ, reflect to make $`f_1=0`$, $`f_2=1`$.

For even $`N`$, the even labels with all the even lengths form a
double star on half the scale. Slide it to the star at 0 by induction.
The odd labels hang from the extremes throughout. This gives $`f_2=0`$.

For odd $`N`$, take the least even $`c\ge4`$ with $`f_c=0`$. Such an
index exists since $`f_{N-1}=f_1`$. If $`c=N-1`$, every bit except
the first is 1, so we can finish by reflected Euclid.

Otherwise put $`A=R_1`$, $`B=R_2`$, $`K=R_c`$. First slide
$`1\to2`$. For $`i=2,4,\ldots,c-2`$ slide $`B\to R_{i+2}`$.
At step $`i`$ this detaches $`R_2,R_4,\ldots,R_i`$ from $`N`$,
building a star at $`B`$ whose last attachment is to $`K`$.
These labels are odd and at least 3. Now use

```math
1\to A,\quad 1\to N,\quad R_{c-2}\to2,\quad
B\to A,\quad 2\to N,\quad K\to0.
```

The first two slides put 2 and $`A`$ under 1. The third hangs the
whole star at $`B`$, including $`K`$, below 2. Sliding the unit edge
from $`\{1,2\}`$ to $`\{B,A\}`$ now puts 2 below $`A`$, so the next
slide detaches the branch at $`A`$ and reattaches it at 2. The last
slide restores $`K`$. For $`i=c-2,c-4,\ldots,2`$ slide $`R_i\to N`$,
then slide $`A\to N`$. This changes just $`f_1`$, giving two 1s.

### Clearing the remaining bits

Reflect as needed to start with $`f_1=f_2=0`$, putting the middle
label at 0 if present. Visit $`a=3,\ldots,m-1`$ in order. If $`f_a=1`$
we replace $`10`$ or $`11`$ at $`a,a+1`$ by $`01`$. All other bits
will be unchanged. Thus only the last pair can remain at $`N`$, and
Euclid finishes.

Put $`h=a-1`$, $`b=a+1`$, and $`(u,v,w)=(R_h,R_a,R_b)`$. Prepare
a star on $`[1,h]`$ at 1 by sliding $`1\to i+1`$ for
$`i=1,\ldots,h-1`$ in order. At step $`i`$ this moves $`[1,i]`$
from 0 to $`i+1`$. The star now hangs from 0 by $`e_h`$. In both
sequences we restore this configuration and then undo the preparation
by $`i\to0`$ for $`i=h-1,\ldots,1`$.

**From 10.** Use these slides in row order.

```math
\begin{array}{llll}
1\to a & 1\to u & 2\to u+2 & u\to v \\[2pt]
1\to b & v\to w & v\to1 & w\to N \\[2pt]
1\to2 & u\to0 & v\to0 & b\to N \\[2pt]
a\to0 & h\to0
\end{array}
```

Here $`u+2\le N`$ is fixed on the root side. The first three slides
make the path $`a,1,u`$ hang by $`1,2,u+2`$. Moving the unit edge
leaves 2 at $`u+2`$ and hangs the rest from $`v`$. The next row first
moves the branch at 1 to $`b`$, then attaches $`v`$ to $`w`$, the pair
$`v,w`$ to 1, and the entire branch at $`b`$ to $`N`$ via $`w`$.
The last two rows separate the branches in turn.

**From 11.** If $`N=3a`$, then $`v=2a`$, and the three slides
$`v\to a,\ v\to0,\ a\to0`$ suffice. Otherwise use

```math
\begin{array}{lll}
2\to b & 1\to v & b\to b+h \\[2pt]
1\to b & 1\to a & v\to0 \\[2pt]
b\to N & a\to0 & h\to0 .
\end{array}
```

The first two slides hang $`b`$ and the prepared star below $`v`$.
The label $`b+h=2a`$ is larger than $`b`$, is distinct from $`v`$,
and stays attached to an extreme. Move $`b`$ there, move the branch
at 1 from $`v`$ to $`b`$, then move the branch at $`b`$ to $`a`$ via 1.
This leaves $`v`$ below 1 and the whole branch below $`a`$, as needed
for the final four cuts.

Each visit takes $`O(a)`$ slides. Outside the sweep we need at most
a constant number of staircase paths, linear work and at most one
recursive call at half the size. This proves the bound.

### Three misplaced star edges

**Corollary.** *Any gracefully labeled tree differing from the star at
0 in at most three edges reaches that star in $`O(N^2)`$ slides.*

We give a sufficient condition covering longer cycles as well. Suppose
the token permutation after identifying the extremes has just one
nontrivial cycle

```math
 z\mapsto x_1\mapsto x_2\mapsto\cdots\mapsto x_t\mapsto z,
 \qquad x_i<z.
```

Put $`h_i=z-x_i`$. Suppose that $`h_i\ne x_j`$ for distinct indices,
and that for each $`i<t`$ one can choose a parent $`x_i\pm x_{i+1}`$
in the label interval outside the set

```math
 P_i=\{z,x_1,h_1,\ldots,x_i,h_i\}.
```

Then we can make a double star on $`[0,z]`$, with all higher labels
hanging from 0.

Use these parents, put $`z`$ under $`h_1`$, and put $`x_t`$ under
$`x_t+z`$, which must exist by feasibility. Attach every other
interior label directly to 0. The choices give a tree, since any
parent of an $`x_i`$ in the cycle must be a later $`x_j`$. Reach
it within the token class.

At step $`i`$, hang the branch containing $`z`$ from $`h_i`$ by
$`e_{x_i}`$, using $`z\to h_i`$. This is already done at step 1.
If $`h_i\ne x_i`$, next slide $`z\to x_i`$ by $`e_{h_i}`$.
The branch now consists of $`P_i`$ and hangs from the chosen parent
of $`x_i`$. Indeed, $`h_i`$ was either $`x_i`$ or a fresh leaf
at 0, and neither it nor $`x_i`$ could have any later $`x_j`$
below it. Thus the next step can move this entire branch by
$`e_{x_{i+1}}`$. Finally slide $`z\to0`$ by $`e_z`$. This proves
the sufficient condition. Apply the double star theorem on $`[0,z]`$
and lift its slides with all higher edges fixed.

For the corollary, a correct edge $`\{0,i\}`$ forces token $`i`$
at $`i`$. Hence the permutation is the identity, a transposition,
or a three-cycle. The first case is immediate and the second is
covered with $`t=1`$. In the third write $`x=x_1`$, $`y=x_2`$
and $`h=z-x`$. We have $`x+y<z+y\le N`$.

- If $`x+y=z`$, put $`x`$ below $`z`$, $`z`$ below $`y`$, and
  $`y`$ below $`y+z`$, with the remaining labels at 0. Sliding
  $`z\to0`$ gives the required double star.
- Otherwise the parent $`x+y`$ works unless $`x+y=h`$. Even then
  $`x-y`$ works when $`x>y`$.
- It remains that $`x<y`$ and $`x+y=h`$. Put $`x`$ below $`h`$,
  $`y`$ below $`y+z`$, and $`z`$ below $`x+z`$, with the remaining
  labels at 0. Slide $`x\to z`$, $`h\to y`$, $`z\to0`$,
  $`y\to0`$, $`h\to z`$. The first two slides build the path
  $`z,x,h,y`$ below $`y+z`$. The last three leave $`x,h`$ below
  $`z`$, clearing the exceptional case.

## Four misplaced star edges

**Theorem (computer assisted).** *If at most four edges miss 0,
the tree reaches the star at 0 in $`O(N^2)`$ slides. More generally
this holds whenever at most four labels have the wrong tokens.*

A correct edge at 0 gives a correct token. Conversely, we can
attach every label with a correct token directly to 0. There
remain, by the [three-edge case](#three-misplaced-star-edges),
just two types of permutation to treat.

### Two transpositions

Here is a useful representation for *any* number of disjoint
transpositions. For each $`(a,b)`$ with $`a<b`$ the label $`a+b`$
exists, since $`a`$ needs a parent at distance $`b`$. Put both
labels below $`a+b`$. This always gives a tree since all the new
arrows point up to larger labels, ending at fixed labels.

- If $`b-a`$ is fixed or equals $`a`$, the first round of
  [Euclid](#double-stars) works unchanged. The other pairs
  can hang from the labels being moved. Indeed, the path up from
  $`a+b`$ avoids $`a,b,b-a`$. We remove a transposition or
  decrease the sum of the displaced labels.
- We can remove $`(a,b)`$ outright if the token arcs
  $`i\to i\pm\sigma(i)`$ give a path from $`b`$ to $`a`$ on
  $`[1,b]`$. Use these parents and keep $`a`$ under $`a+b`$.
  Slide $`e_b`$ to $`0b`$, then $`e_a`$ to $`0a`$. Indeed the
  first edge of the path has length $`a`$, so the second slide
  restores the orientations of all the internal vertices.

For two transpositions write them as $`(q,z),(x,y)`$ with
$`x<y<z`$ and $`q<z`$. If the first rule never applies then
$`y-x=q`$ and $`z-q\in\{x,y\}`$. Since $`z>y=x+q`$ we have
$`z-q=y`$. Now the path $`z,y,q`$ gives the second rule.
There are $`O(N)`$ rounds, each needing at most $`O(N)`$ slides
including any changes within the token class.

### Checking four-cycles on cones

Write the cycle as $`z\mapsto a\mapsto b\mapsto c\mapsto z`$
with $`z`$ largest. Work at the lower bound

```math
 n=\begin{cases}
      \max(z+c,a+b) & a<b, \\[2pt]
      z+c & a>b.
    \end{cases}
```

Indeed, $`c`$ needs a parent at distance $`z`$, and when
$`a<b`$ the parent of $`a`$ must be $`a+b`$. A construction
on $`[0,n]`$ lifts by hanging all higher labels from 0.

Use as active labels the distinct elements of

```math
 A=\{z,a,b,c,z-a,z-b,z-c\}.
```

Fix $`0i`$ for all other positive labels $`i`$, contracting them
to the root. For each $`d\in A`$, the possible joins come from
$`x\in A`$ and $`y=x\pm d`$ in $`[0,n]`$. We can use just the
joins we are sure about. Find a tree with the given tokens by
successively adding any label that can attach to the tree so far,
starting at the root. Then search by slides for either of two goals.

1. At most three tokens are misplaced.
2. Every displaced label $`x`$ has token $`z-x`$. Then we can
   hang these labels from $`z`$ and use the double star theorem
   on $`[0,z]`$.

To do this for *all* sizes, take the six increasing orders of
$`a,b,c`$. The four successive gaps in the sorted list including
$`0,z`$ are positive and otherwise arbitrary. All labels we use
are linear forms in the gaps. Start with the cone of strictly
positive combinations of the four coordinate vectors.

If the sign of a form $`f`$ is undecided, take two generators
$`u,v`$ with $`f(u)<0<f(v)`$. Insert

```math
 w=f(v)u-f(u)v.
```

Use three cones, replacing $`u,v`$ by $`u,w`$, by $`w,v`$, or by
$`w`$ alone. The three possibilities follow by subtracting as
much of $`w`$ as possible from the positive combination of $`u,v`$.
In particular the equality cases are covered. In each cone the
signs on the generators suffice for all comparisons unless both
strict signs occur.

The [checker][four] splits whenever needed to recognize the
exception below, determine $`n`$, or identify equal active labels.
If deciding whether a join is available or where it lands would
need a split, first try the search without that join. Only a failed
search needs further subdivision. A successful search gives one
path for the whole cone, since each join used in it is realized
throughout and the cuts are identical. This leaves one family

```math
 c<a<b,\qquad z=2a+b.
```

### Breaking the exceptional four-cycle

Put $`h=a+b`$. Hang $`z,a`$ below $`h`$, put $`b`$ below $`b+c`$
and $`c`$ below $`z+c`$. The ordinary attempt to slide $`e_h`$
to $`\{z,a\}`$ fails because both ends are already below $`h`$.

Temporarily give $`a`$ a descendant $`x`$ using spare spokes, with
$`x+b`$ on the root side and $`2a`$ outside the branch at $`h`$.
Use the three slides

```math
 x\to x+b,\qquad z\to a,\qquad z\to 2a .
```

These have lengths $`b,h,b`$. The first separates $`a`$ from
$`h,z`$, the second puts $`h,z`$ under $`a`$ via $`z`$, and the
third hangs everything from $`2a`$. Undo the preparation of $`x`$.
We now have $`a,h`$ below $`z`$ and $`z`$ below $`2a`$.

If $`b+c=2a`$, rehang $`b`$ from $`b-c`$. This is possible
unless $`b-c=a`$, in which case $`(a,b,c)=(2c,3c,c)`$.
For this case simply scale the checked path for $`(2,3,1)`$ by
$`c`$, leaving all other labels at 0.

Slide $`z\to b`$ by $`e_{2a}`$ unless $`b=2a`$, when the edge
is already there. Then use

```math
 z\to z-c,\qquad z\to c,\qquad z\to0 .
```

Indeed $`b`$ was outside the branch at $`2a`$ when the first
slide was needed. The branch at $`b`$ then contains $`z`$ and
can move by $`e_c`$. The fresh spoke at $`z-c>h`$ lets us move
the branch to $`c`$ and finish at a double star on $`[0,z]`$.

**Preparing the descendant.** Below $`a`$ we have all spokes
except $`0c`$. A branch hanging from 0 by $`0i`$ and containing
$`j`$ can grow to $`i+j`$ by sliding $`e_i`$ to $`\{j,i+j\}`$.
We can end at $`a`$ itself. Take any label of the resulting
branch other than $`a`$ for $`x`$.

- If $`a`$ is even and $`c\ne a/2`$, use just $`a/2`$.
- For $`c\ge3`$, grow from 1 by steps of 1, skipping $`c`$ by
  a step of 2. The label 2 is already in the branch.
- For $`c=1`$ and odd $`a\ge9`$, meet at 6 from 2 via 4 and from
  3 directly. Add 3, then use steps of 2.
- For $`c=2`$ and odd $`a\ge19`$, meet at 12 in multiples of
  3 and 4. All integers at least 6 are sums of 3s and 4s, so we can
  finish. We can also reach $`a=9,15`$ in multiples of 3.

The remaining eleven cases for $`(a,c)`$ use the following table.
Put $`K=\mathrm{lcm}(k,x)`$, $`H=K+k`$.

| $`a`$ | $`c`$ | $`k`$ | $`x`$ | $`H`$ |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 3 | 5 | 18 |
| 3 | 1 | 2 | 5 | 12 |
| 3 | 2 | 4 | 7 | 32 |
| 4 | 2 | 3 | 7 | 24 |
| 5 | 1 | 2 | 3 | 8 |
| 5 | 2 | 3 | 8 | 27 |
| 7 | 1 | 2 | 5 | 12 |
| 7 | 2 | 3 | 4 | 15 |
| 11 | 2 | 3 | 8 | 27 |
| 13 | 2 | 3 | 10 | 33 |
| 17 | 2 | 3 | 14 | 45 |

For $`b>H`$ change the star on the multiples of $`k`$ up to
$`H`$ into the star at $`H`$ by a scaled staircase. Thus $`K`$
is a leaf attached by $`e_k`$. Grow a branch from $`x`$ in
multiples of $`x`$ up to $`K`$, its first meeting with the other
multiples. Slide $`e_k`$ to $`\{x,a\}`$, using $`|x-a|=k`$.
Neither set of multiples uses $`a,c`$. Also $`2a`$ is not a
multiple of $`x`$, so it stays outside the branch moved to $`a`$.
If $`2a`$ is on the first grid, the reversal simply carries the
subtree at $`2a`$ along. In all rows $`x+b\le z+c`$ and
$`x+b\notin\{h,z\}`$, as required.

For $`a<b\le H`$ the checker directly finds a path to one of the
same two goals using a few more active labels if necessary. All
these bounds give $`O(N^2)`$ slides including the final double
star path.

## Disjoint transpositions

**Theorem (computer assisted).** *If the token permutation consists
of at most five disjoint transpositions and fixed points, the tree
reaches the star at 0 in at most $`201N`$ slides.*

Here ten labels can be displaced. The argument works at every size
and the moves below apply to any number of pairs. We do not know
whether they suffice in general.

Use the [representation by pairs](#two-transpositions), called the
canonical tree below. Write $`S`$ for the set of displaced labels.
Each reduction keeps or decreases the number of pairs and strictly
decreases $`\sum_{x\in S}x`$.

The first two reductions are Euclid and deletion by a token path
as above. For a third, let $`g=b-a`$ be the gap in a pair
$`(a,b)`$. Suppose $`g`$ belongs to another pair $`(g,t)`$ with
$`t<a`$ and $`H=g+t`$ is fixed. Free $`g`$ by running one round of
Euclid backwards, changing $`(g,t)`$ to $`(H,t)`$. This is possible
since $`H+t<b+a\le N`$. Now change $`(a,b)`$ to $`(a,g)`$ by
Euclid. The net change in the support is to replace $`b`$ by
$`H<b`$.

### Complementary pairs along a path

Choose the larger member $`z`$ of any pair. Starting at $`v_0=z`$,
follow the [hub path][hub] in the direction

```math
 v_{i+1}=z-\sigma(v_i).
```

Abandon this choice of $`z`$ if a negative value occurs. Otherwise
we reach 0, since the rule is injective and cannot return to $`z`$.
In particular the largest displaced label always works for this
part of the construction.

Let $`Z=(v_0,\ldots,v_l)`$ stop just before 0. Since $`\sigma`$
is an involution,

```math
 \sigma(v_i)=v_{l-i}.
```

Indeed, reversing the list and applying $`\sigma`$ gives another
list starting at $`z`$ with the same recursion. Consequently at most
one fixed label occurs, and $`Z`$ with its first member removed
is closed under $`x\mapsto z-x`$.

The desired change is to place every edge $`e_d`$ for $`d\in Z`$
at $`\{z-d,z\}`$. The other edges keep their canonical positions.
This gives a tree. In the new involution $`z`$ is fixed and the
other labels of $`Z`$ are paired by complementation, with the middle
label fixed if present. The new support loses $`z`$ and gains at
most one smaller label. Rehang any fixed middle label from 0 to
put the tree in canonical form.

A sufficient condition is that in the **initial** tree the path
from each $`v_i`$ to 0 avoids all earlier members of $`Z`$. Then
slide the edges in the order $`\sigma(v_0),\ldots,\sigma(v_l)`$.
At step $`i`$ the branch at $`v_i`$ contains $`z`$, while the next
label has its old path to 0 avoiding the whole prefix through
$`v_i`$. Thus reattaching the branch at $`z`$ to that next label
is legal. The last attachment is to 0 itself.

The condition holds, for example, if every pair sum exceeds $`z`$.
In general the order can fail. For the pairs $`(1,3),(2,5)`$ and
$`z=5`$ the list is $`5,3,4,1,2`$, but 1 is a child of 4. A detour
works. In the canonical tree on $`[0,N]`$, $`N\ge7`$, take

```math
 4:\{1,5\},\quad 2:\{2,4\},\quad 3:\{2,5\},\quad
 2:\{3,5\},\quad 1:\{4,5\},\quad 5:\{0,5\},
```

where each pair is preceded by its length. Only length 2 moves twice.

### How the number of pairs bounds the search

Write the pairs as $`(a_i,b_i)`$, with $`a_i<b_i`$ and the $`a_i`$
in increasing order. Unless Euclid already applies, each
$`g_i=b_i-a_i`$ is a member of some *other* pair. Specify which
one for each $`i`$. In the equations $`b_i=a_i+g_i`$ a dependence
on $`b_j`$ requires $`b_j<b_i`$. Thus we can discard cyclic
dependencies and otherwise express every $`b_i`$ as a sum of the
$`a_j`$ with multiplicity.

Use the [cone method](#checking-four-cycles-on-cones) on the
successive gaps from 0 through the $`a_i`$. We need only handle
points at which all the labels in the specification are distinct.
Try the three reductions and the ordered slides above. If necessary
use a search with active labels $`S\cup Z`$. All other positive
labels are fixed at 0. The initial edges and the targets are known
to exist. For extra joins we may use any original pair sum as a
lower bound on $`N`$. All active labels exist regardless of that
choice.

Count the cost of a path in excess of the number of edges that
differ between the two trees after contraction. Moving an edge
to its target costs zero, leaving the target costs two, and
any other slide costs one. This follows by adding the change
in the number of disagreements to the slide count. A zero-cost
step strictly decreases that number. The search checks the cut
at every step, requesting a subdivision if necessary. For up to
five pairs, [the check](#computational-checks) succeeds with
at most four extra slides.

There are at most $`10(N-1)`$ reductions by the sum of the displaced
labels. Each costs at most 20 slides. In the deletion rule the token
path stays among the displaced labels. We can change at most
nine parent edges before the two slides and eight afterwards. The path
rule uses at most eleven labels, four extra slides and possibly
one last reattachment. The Euclid rules use at most six slides.
The initial change to canonical form takes at most $`N-1`$ slides,
proving the bound.

## Trees close to a star

**Theorem.** *There is an absolute $`\lambda>0`$ such that for all
sufficiently large $`N`$, a tree with $`k\le\lambda N/\log N`$ edges
missing 0 reaches the star at 0 in $`O(k(\log N)^6)`$ slides.*

We get a better cost for smaller $`k`$. For
$`k\le\lambda N/(\log N)^4`$ we need only $`O(k(\log N)^3)`$ slides.
More generally the first recursion below gives cost
$`O(k(\log N)^C)`$ for $`k\le\lambda_B N/(\log N)^B`$, for every
$`B>2`$, with $`C`$ depending on $`B`$.

For a further improvement put
$`L=\log N`$ and $`u=\sqrt{L\log L}`$. For any fixed
$`\gamma>0`$ the cost is $`O(k\log N)`$ up to

```math
 k\le K=N\exp(-(2+\gamma)u).
```

In particular this second bound works for $`k\le N^{1-\epsilon}`$
for each $`\epsilon>0`$. All statements are for sufficiently large
$`N`$. The key is to use leaves at 0 to lift a change of two edges
to a sequence of slides. We can do this even when all the small
labels are unavailable. A logarithmic cost is necessary already
for $`k=2`$.

### Growing a branch

Suppose $`O(K)`$ labels are forbidden, including $`0,N`$. At every
other label $`i`$ we have a leaf attached to 0 by $`e_i`$. Fix a
constant $`\eta>0`$ and two available labels $`p,H`$ with

```math
 p\ge\eta N,\qquad H-p\ge\eta N.
```

**Branch lemma.** *By sliding only edges indexed by available labels,
we can put $`p`$ in the branch attached to 0 by $`e_H=\{0,H\}`$.
This uses $`O(\log N)`$ labels and slides, with no contact with
forbidden labels except at 0.*

A branch at $`x`$ still attached by $`\{0,x\}`$ can grow to a fresh
label $`x+y`$ whenever $`y`$ belongs to the branch. Slide $`e_x`$
to $`\{y,x+y\}`$. In particular we can double. Starting at $`b`$
we can visit any bounded number of prescribed multiples of $`b`$
in increasing order, ending at $`ab`$, in $`O(\log a)`$ slides.
For each target take the largest visited increment that fits. While
the remainder is at least the current label this doubles the label.
Then it at least halves the remainder, since consecutive visited
multiples have ratio at most two.

Take $`q=\lfloor\sqrt{L/\log L}\rfloor`$ and set

```math
 R=\tfrac12\left(\frac{\eta N}{2(q+1)}\right)^{1/q}.
```

Choose distinct primes $`a_1,\ldots,a_q`$ in $`[R,2R]`$. Write
$`M=\prod_i a_i`$ and $`b_i=M/a_i`$. We will use one branch for
each $`i`$, growing from $`b_i`$ to $`M`$ in multiples of $`b_i`$.
These lists of multiples intersect only at $`M`$. The final step
of each growth can attach to the same $`M`$, still joined to 0.
This puts all visited labels in one branch.

We next grow from $`U=M`$ to $`V=p`$, then from $`U=p`$ to
$`V=H`$. For each of the two stages write

```math
 V-U=jM+\sum_{i=1}^q t_i b_i,\qquad 0\le t_i<a_i.
```

Choose $`t_i`$ by reduction modulo $`a_i`$, where $`b_i`$ is
invertible and the other terms vanish. The remainder is a multiple
of $`M`$, and $`jM\ge\eta N/2`$ since $`(q+1)M\le\eta N/2`$.
Include both stages' nonzero multiples $`t_i b_i`$ among the
prescribed visits on branch $`i`$.

In each stage first advance by $`jM`$, then add the nonzero terms
$`t_i b_i`$ in order. In the first stage we reach $`(j+1)M`$ by
the doubling rule. In the second stage the same list of multiples
of $`M`$ is still available, up to at least $`\eta N/2`$. Repeat
its largest member as needed, then use the same halving rule for
the remainder. The total cost is $`O(q\log R+\log N)=O(\log N)`$.

### Avoiding the forbidden labels

For some absolute $`C`$ there are at least
$`(R/(C\log R))^q`$ ordered choices of the primes, by the prime
number theorem [[11]][ref]. Here $`\log R=(1+o(1))u`$, so the
number of primes available is much larger than $`q`$.

Fix a forbidden positive label $`X`$. An integer in $`[1,N]`$ has
at most $`2q`$ prime divisors in the interval, since $`R^{2q}>N`$
for large $`N`$.

- If $`X`$ is visited on one of the initial branches, all but one
  of the primes divide $`X`$. This rules out at most
  $`q(2q)^{q-1}2R`$ choices, allowing even the unused multiples.
- At any intermediate position $`U<X<V`$ of either later stage,
  each prime divides $`X-U`$ or $`V-X`$. This follows by separating
  the terms already added from the remaining terms. In the first
  stage $`U=M`$ varies, but divisibility of $`X-M`$ is equivalent
  to divisibility of $`X`$. Thus at most $`2(4q)^q`$ choices are
  ruled out by the two stages.

The logarithm of the fraction excluded by all forbidden labels is
at most

```math
 \log K+\log R+q\log(4Cq\log R)-q\log R+O(\log q)
 =(-\gamma+o(1))u.
```

Indeed $`q\log R=L-O(q+\log q)`$ and
$`q\log(4Cq\log R)=(1+o(1))u`$. This proves the branch lemma.

### Using the branch lemma recursively

Here is how to tolerate more forbidden labels. We will grow four
smaller branches on multiples of two primes. For this recursion
it is important that a branch can contain labels **larger** than
the label where it attaches to 0.

Fix $`0<\eta\le1/20`$, put $`J=\lceil 2/\eta\rceil`$ and
$`\rho=\eta/(8J)`$. For $`B>2`$ choose constants
$`0<\alpha<\beta<1/2`$ and $`C>1`$ with

```math
 \int_\alpha^\beta\frac{du}{(1-u)^B}>1,\qquad
 4(1-\alpha)^C<1.
```

These choices are possible since the integral from 0 to $`1/2`$
equals 1 for $`B=2`$. For $`B=4`$ we can use
$`\alpha=2/5,\beta=99/200,C=3`$.

**Recursive branch lemma.** *Suppose the positive forbidden labels
form a set $`E`$ of size at most*

```math
 \max\left(\sqrt N,\frac{\delta N}{(\log N)^B}\right).
```

*For a sufficiently small constant $`\delta>0`$ and sufficiently
large $`N`$, any two available labels $`p,H`$ with $`p\ge\rho N`$
and $`H-p\ge\eta N`$ satisfy the conclusion of the branch lemma,
with at most $`(\log N)^C`$ slides and as many distinct positive
labels.*

We may include $`N`$ as a forbidden label, and always allow the
common vertex 0. The edge $`\{0,H\}`$ stays fixed. We prove the
bound $`(\log N)^C`$ also for the number of positive labels used,
counting $`H`$. When $`|E|\le\sqrt N`$ use the first branch lemma.
Otherwise we use induction.

**Choosing primes.** Write $`n_q=\lfloor N/q\rfloor`$ and
$`E_q=\{i:qi\in E\}`$. Say a prime $`q`$ in
$`[N^\alpha,N^\beta]`$ is good if

```math
 |E_q|\le(1-\tau)\frac{\delta n_q}{(\log n_q)^B}
```

for a small fixed $`\tau>0`$. The good primes have
$`\sum 1/q`$ bounded below by a positive constant. Indeed
$`\sum_q |E_q|\log q\le |E|\log N`$ by counting prime factors
of each forbidden label. On the other hand, uniformly over the
whole prime interval, partial summation of the prime number
theorem [[11]][ref] gives

```math
 \sum_q \frac{n_q\log q}{(\log n_q)^B}
 =(1+o(1))\frac{N}{(\log N)^{B-1}}
 \int_\alpha^\beta\frac{du}{(1-u)^B}.
```

Choose $`\tau`$ so the integral times $`1-\tau`$ still exceeds
one. The good primes must account for a positive fraction of
the last sum. Each summand is $`O(N/(q(\log N)^{B-1}))`$, as
claimed.

**The construction.** Use two distinct good primes $`q,r`$ and
a common multiple $`M`$ in $`[\eta N,1.01\eta N]`$. We will
make two successive trips, from $`M`$ to $`p`$, then from
$`p`$ to $`H`$. Each uses an increment $`x`$ divisible by
$`q`$ and an increment $`y`$ divisible by $`r`$. Choose a
fresh pair for the second trip.

- For a trip from $`U`$ to $`V`$ with $`V-U\ge M/2`$, use
  $`V=U+Jx+y`$ with $`M/10\le y\le M/5`$.
  From the branch at $`U`$, take $`J`$ steps of size $`x`$
  followed by a step of size $`y`$.
- Only the first trip can fail this inequality. For $`p<3M/2`$
  choose $`M/8\le x\le M/4`$ and $`y=M+x+p`$.
  Go from $`M`$ to $`M+x`$. Then slide the edge of length
  $`M+x`$ to $`\{p,y\}`$, which brings the branch to $`p`$
  provided $`y`$ already belongs to it.

To supply the increments, grow four branches with the same root
edge $`\{0,4M\}`$, one for each increment. For $`x`$ use the
induction hypothesis on the multiples of $`q`$, rescaled to
$`[0,n_q]`$, with the prescribed labels $`x/q,4M/q`$.
Use $`r`$ for $`y`$. Each increment lies between $`\rho N`$
and $`3M`$, so the size conditions hold in the smaller problems.
The four constructions are disjoint except at 0 and $`4M`$.
Each can proceed with the earlier branches hanging from $`4M`$.

Now work on multiples of $`M`$. The following seven slides, in
units of $`M`$, put 4 in the branch at 1. Here $`ij`$ denotes
the pair $`\{i,j\}`$.

```math
 01\to12,\quad 02\to13,\quad 12\to23,\quad 03\to14,
 \quad 13\to24,\quad 04\to37,\quad 23\to01.
```

The branch at $`M`$ now contains all four increments. Thus we
can make both trips, always attaching to a fresh label, and end
at $`H`$ with $`p`$ in the branch.

**Avoiding collisions.** Reserve the labels $`M,2M,\ldots,7M`$,
the four increments and the successive destinations on the two
trips. We first check that the parameters can be chosen so these
labels are available and all distinct.

Choose the primes with probabilities proportional to $`1/q`$,
conditioning on being distinct. Choose $`M`$ uniformly from its
allowed multiples, excluding coincidences with $`p,H`$ among
the seven reserved multiples. For each trip the two divisibility
conditions prescribe one residue class for $`x`$ modulo $`qr`$
since $`r>J`$. The interval for $`x`$ has length proportional to
$`N`$, with constants depending on $`\eta`$. Thus we have
$`\Theta(N/(qr))`$ choices at each step, tending to infinity.
Choose uniformly, excluding the bounded number of collisions
with earlier reservations and $`p,H`$ except at the intended
destinations. Within one trip the varying labels are distinct
affine functions of $`x`$, so again only a bounded number of
choices are lost.

For a fixed forbidden label $`Z`$, each reserved position hits
$`Z`$ with probability $`O(1/N)`$. To see this, a hit requires
$`q,r`$ to divide two specified nonzero integers of size $`O(N)`$.
For a multiple of $`M`$ both divide $`Z`$. For the first type
of trip these integers are as follows. Put $`D=V-U`$ and
in the table read $`U`$ as 0 when it denotes $`M`$, so that
$`D`$ then denotes $`V`$. This substitution preserves congruences
modulo both primes.

| Hit | Multiple of $`q`$ | Multiple of $`r`$ |
| --- | --- | --- |
| $`x=Z`$ | $`Z`$ | $`D-JZ`$ |
| $`y=Z`$ | $`D-Z`$ | $`Z`$ |
| $`U+jx=Z`$, $`1\le j\le J`$ | $`Z-U`$ | $`jD-J(Z-U)`$ |

In the last row of the first trip exclude in advance the at
most $`J`$ choices giving $`J(M+jx)=jp`$. For the other type of
trip, a hit on $`x`$ or $`M+x`$ requires divisibility of $`Z`$
and $`p+Z`$, respectively by $`q,r`$. A hit on $`y`$ uses
$`Z-p,Z`$.

Each such integer has only $`O(1)`$ prime factors in the chosen
range. Each candidate pair of primes has probability $`O(1/(qr))`$
and the conditional chance of a hit is $`O(qr/N)`$ by the uniform
choices. This proves the estimate. The union bound over the
bounded list of reservations and $`|E|=o(N)`$ gives the desired
choice.

In each recursive call forbid the reservations other than its
two prescribed labels, and the labels used in earlier calls other
than $`4M`$. This adds only $`O((\log N)^C)`$ forbidden labels.
The slack $`\tau`$ in the good-prime condition absorbs them if
$`\delta n_q/(\log n_q)^B\ge\sqrt{n_q}`$. Otherwise the same
slack below $`\sqrt{n_q}`$ suffices. The total cost, for either
slides or labels, is at most

```math
 4(1-\alpha)^C(\log N)^C+O(1)\le(\log N)^C.
```

To initialize the induction choose a large fixed threshold above
which all the estimates hold uniformly for $`0<\delta\le1`$.
Then take $`\delta`$ so small that the square root bound suffices
until all four smaller orders are above the threshold. This proves
the recursive branch lemma.

### Ordering the primes

**Stronger branch lemma.** *With $`\eta,\rho`$ as in the recursive
branch lemma, we can tolerate $`\delta N/\log N`$ forbidden labels
for some constant $`\delta>0`$, using $`O((\log N)^6)`$ slides and
as many positive labels.*

Here we use the same construction with a different count of the
obstructions. If it fails, then for most possible prime factors
$`q`$ the construction on multiples of $`q`$ must fail too.
Iterating this would count one forbidden label many times. We
will take the primes in **strictly decreasing order** and give
the failures weights that account for the restriction on the
next prime. This is also the order used to factor labels in the
[limitation below](#a-limit-on-using-spare-leaves).

Write $`g`$ for a product of primes already taken, initially 1.
Use real bounds $`n=N/g`$ on the labels after rescaling, and put
$`v=\log n`$. Let $`x=v/\log P`$ if $`P`$ was the last prime
taken, and put $`x=1`$ at the root. At a step with $`n`$ large
use primes

```math
 q=n^u,\qquad \frac{1}{R(v)+1}\le u\le\frac12-v^{-1/4},
 \qquad u<1/x.
```

Here $`R(v)`$ tends to infinity like
$`b\log v/\log\log v`$ with $`b=1/100`$. We will specify it
exactly below. The child parameters are
$`v'=(1-u)v`$, $`x'=(1-u)/u`$.

**A step of the construction.** Use the following budget when there
are $`h`$ levels of recursion left, both for slides and for the
number of positive labels used.

```math
 S(n,h)=\min\{n^{1/20},K_0(2\cdot4^h-1)\}.
```

Fix a sufficiently large constant $`n_0`$. For
$`\sqrt{n_0}\le n\le n_0`$ use the original branch lemma with
at most $`\sqrt n`$ exclusions. Take $`K_0`$ large enough for this
base case and for the bounded cost of the reservations and slides
at any one step. The first budget term also suffices by taking
$`n_0`$ large. The four child budgets fit with room for the local
cost, since $`n/q\le n^{1-1/(R(v)+1)}`$. Use the construction for
$`n>n_0`$ and $`h\ge1`$.

Put $`E_g=\{i:gi\in E\}`$. Call a node *bad* if the conclusion of
the branch lemma with this budget fails for some admissible pair
of labels, with $`E_g`$ forbidden and up to $`n^{1/4}`$ additional
positive labels forbidden. As always the two prescribed labels
have to be available.

Suppose a bad node has $`n>n_0`$, $`h\ge1`$ and
$`|E_g|\le n/\sqrt v`$. The primes in the indicated range
giving children that are not bad have

```math
 \sum_q 1/q < v^{-1/10}.
```

Indeed, fix a witness to badness and let $`D`$ be its set of
additional exclusions. Discard the primes with more than
$`(n/q)^{1/4}/2`$ inherited exclusions from $`D`$. Their reciprocal
sum is at most

```math
 2 n^{-1/4}\sum_q |D_q| q^{-3/4}
 \le 2(R(v)+1)n^{-3/(4(R(v)+1))}.
```

Here a positive label has at most $`R(v)+1`$ prime factors in
range, counted with multiplicity. Thus if the claim failed we
would still have reciprocal sum at least $`v^{-1/10}/2`$ to
choose two distinct primes for the construction above.

Use the same random choices of the two primes, $`M`$ and the
increments. Now each pair $`q,r`$ has probability
$`O(v^{1/5}/(qr))`$. There are still $`\Theta(n/(qr))`$ options
at each subsequent choice since $`n/(qr)\ge\exp(2v^{3/4})`$.
A nonzero integer of size $`O(n)`$ has $`O(R(v))`$ prime factors
in range. Thus the same divisibility table bounds the probability
that a reservation hits any particular label by
$`O(v^{1/5}R(v)^2/n)`$. Summing over $`E_g\cup D`$ gives $`o(1)`$.
The reservations and earlier branches take only $`O(n^{1/20})`$
further labels, within the other half of each child's extra
allowance since $`n/q\ge\sqrt n`$. The four child constructions
therefore work, a contradiction.

### Weighing the failures

Use the following translate of the Dickman function. Set $`F(x)=1`$
for $`x\le2`$ and continue it one unit interval at a time by

```math
 F'(x)=-\frac{F(x-1)}{x-1}\qquad (x>2).
```

Differentiating and checking the initial value gives
$`(x-1)F(x)=\int_{x-1}^x F(t)\,dt`$ for $`x\ge2`$. This rules out
a first zero. The function decreases to zero and
$`\log F(x)\sim-x\log x`$. Indeed the integral gives
$`F(x)\le F(x-1)/(x-1)`$ and, for fixed $`0<\epsilon<1`$,
$`F(x)\ge \epsilon F(x-1+\epsilon)/(x-1)`$. Iterate and let
$`\epsilon`$ decrease to zero. Integration of the derivative gives

```math
 F(x)=\int_{\max(1,x-1)}^\infty F(t)\frac{dt}{t}.
```

This is the identity we need for summing over possible next primes.
Define $`R=R(v)`$ by $`F(R)=v^{-b}`$, which gives the asymptotic
stated above. Write $`a=b/10`$ and use the weight

```math
 W(n,x)=\frac n v \big((1+v^{-a})F(x)-v^{-b}\big)_+ ,
 \qquad z_+=\max(z,0).
```

We claim that a bad node with positive weight satisfying the
hypotheses of the preceding step has

```math
 W(n,x)\le\sum_{q\ \text{giving a bad child}} W(n/q,x').
```

Divide by $`n/v`$. In the sum each term has a factor $`1/q`$,
and the remaining factor is bounded. Thus the cost of discarding
the children that are not bad is $`O(v^{-1/10})`$. Replace the
prime sum by integration against $`du/u`$. The error is
$`O((R+1)/v)`$ by partial summation of Mertens' estimate
$`\sum_{q\le z}(\log q)/q=\log z+O(1)`$ [[12]][ref]. Indeed on
the range the remaining factor has bounded variation, being
obtained by products, sums and positive part from bounded monotone
functions. Extending the upper cutoff to $`1/2`$, still requiring
$`u<1/x`$, costs $`O(v^{-1/4})`$.

Substitute $`t=(1-u)/u`$. The factor $`1/(1-u)`$ from the child
weight changes the measure to $`dt/t`$ in reverse order. With
$`s=\max(1,x-1)`$ and $`v'=vt/(t+1)`$ the integral becomes

```math
 \int_s^R \big((1+(v')^{-a})F(t)-(v')^{-b}\big)_+
                 \frac{dt}{t}.
```

Here $`s<R`$ since $`F(R+1)\le F(R)/R`$ and the parent has
positive weight. Dropping the positive part gives a lower bound.
Compared to $`(1+v^{-a})F(x)`$, the losses are at most

```math
 (1+v^{-a})F(R+1)+2^b v^{-b}\log(R/s).
```

If $`s\ge 3R/5`$ this is less than $`0.7v^{-b}`$, covered by
the subtraction in the parent weight even with all the errors.
Otherwise we also have a gain of at least

```math
 \frac{a v^{-a}}{R+1}\big(F(x)-F(R+1)\big),
```

since $`(1+1/t)^a\ge 1+a/(t+1)`$. This dominates all losses,
as $`F(3R/5+1)=v^{-3b/5+o(1)}`$. This proves the claim.

### Counting each forbidden label

Start a putative bad root at $`h=\lceil4\log\log N\rceil`$.
Iterate the weight inequality, decreasing $`h`$ by one at each
step. Each terminal node has a distinct $`g`$, since its primes
are strictly decreasing. The total weight reaching depth
$`h_0=\lceil4\log\log N\rceil`$ is at most

```math
 2N\,4^{-h_0}\prod_{q\le N}(1+4/q)
 \ll N(\log N)^{4-4\log 4}
 =o(N/\log N),
```

using Mertens' estimate again. Nodes with $`n\le n_0`$ have
bounded weight, and have $`E_g\ne\varnothing`$ by the base case.
Charge each of them to any $`Z\in E`$ divisible by $`g`$.
Each $`Z`$ is charged at most $`n_0`$ times here, since
$`Z/g\le n_0`$ determines $`g`$.

The remaining terminal nodes have $`|E_g|>n/\sqrt v`$. Share
the weight of each among its $`|E_g|`$ forbidden labels, charging
at most $`2/\sqrt v`$ to each. We check that the total charge
to any $`Z\in E`$ is bounded.

Group these nodes by $`D\le v<2D`$ for powers of two $`D`$.
Put $`r=b\log D/\log\log D`$. Consider all their products
$`g\mid Z`$. Every prime in $`g`$ has logarithm at least
$`D/(2r)`$ by the lower cutoff at its step. Indeed
$`w/(R(w)+1)\ge D/(2r)`$ for all $`w\ge D`$ by the asymptotic
for $`R`$. Every prime in $`Z`$ with logarithm greater than
$`2D`$ must be in $`g`$, since $`\log(Z/g)<2D`$.

Only primes with logarithms in $`[D/(2r),2D]`$ are in doubt.
There are $`O(r^2)`$ such prime factors of $`Z`$. To see this,
fix any one qualifying product $`g`$. At most $`4r`$ of the
factors are in $`Z/g`$. At the first step including such a prime
in $`g`$, the current logarithm $`w`$ satisfies
$`w/(R(w)+1)\le 2D`$, so $`w=O(Dr)`$. All subsequent prime
factors in the product have total logarithm at most $`w`$.
This proves the count.

Choosing at most $`4r`$ omitted factors from $`O(r^2)`$ options
gives at most $`D^{8b+o(1)}`$ possible products. Thus the
charges in this group sum to $`O(D^{-1/2+8b+o(1)})`$, summable
over powers of two. This proves the bounded charge.

Consequently the root weight $`(1+o(1))N/\log N`$ is at most
$`O(|E|)+o(N/\log N)`$, impossible for sufficiently small
$`\delta`$. The root budget is $`O((\log N)^{4\log4})`$,
which gives the stronger branch lemma.

### A limit on using spare leaves

The order $`N/\log N`$ is sharp for the stronger branch lemma.
This concerns the restriction to a set of available star leaves.
A path in the full slide graph can also move other edges.

For a positive integer $`i`$ define the Schinzel–Szekeres function

```math
 F(i)=\max_{d\mid i,\ d>1}d P^-(d),\qquad F(1)=1,
```

where $`P^-(d)`$ is the least prime factor of $`d`$. Here $`F`$
is unrelated to the function in the weight calculation. Forbid
all $`i`$ with $`F(i)\le N`$, and also $`N`$. This forbids only
$`O(N/\log N)`$ labels [[13, Theorem 1]][ref].

Factor each remaining label into primes in decreasing order with
multiplicities. Stop at the first partial product $`d`$ with
$`d P^-(d)>N`$. Such a product exists, since any divisor can
be enlarged to a partial product with the same least prime.
All multiples of $`d`$ up to $`N`$ have the same stopping product.
Indeed the extra factor is smaller than $`P^-(d)`$.

Partition the available labels by stopping product. Starting
from the star, the positive endpoints of every edge that can be
moved stay in the part of its length. For a slide of length $`j`$
the new endpoint in the branch detached from 0 is in this part
by the old tree path. The other endpoint differs from it by $`j`$,
so if positive is divisible by the same stopping product and
belongs to the same part. This proves the invariant.

Take primes $`p,H`$ in $`[0.6N,0.7N]`$ and $`[0.8N,0.9N]`$,
respectively, available for large $`N`$ by the prime number
theorem. Their stopping products are distinct. No sequence on
the available labels can put $`p`$ in the branch at $`H`$.

### Giving the two ends a common unit edge

Take two forests $`F,F'`$ missing the unit edge and differing only
at length $`d`$. Choose arbitrary unit completions $`T,T'`$.
Suppose each has at most $`k+1`$ edges away from 0. We show that
these trees are within $`O((\log N)^6)`$ slides under the main
bound on $`k`$. Use the corresponding smaller costs in the two
more restrictive ranges.

If a common unit edge exists, three slides suffice. Otherwise the
two choices at $`d`$ join different pairs of the three components of
$`\Phi=F-e_d`$. Call the shared component the hub and the others
the ends. No unit edge joins the ends. Choose a label in each end,
taking 0 if present. Denote them in increasing order by $`v,w`$,
so $`w\ge v+2`$.

Forbid $`0,N,v,w,1,d`$, every length whose edge misses 0 in either
tree, and the endpoints of all such edges and of both choices at
lengths 1 and $`d`$. This forbids $`O(k+1)`$ labels. Every remaining
label is a leaf at 0 in both trees and in $`\Phi`$.

We will hang two disjoint groups of these leaves from $`v,w`$,
one containing $`s`$ and the other $`s+1`$. A group for 0 can be
just the original leaf. For each target $`z\in\{v,w\}`$ write
$`p=s`$ or $`s+1`$, respectively. Take $`\eta=10^{-4}`$. We can
arrange for each target either

```math
 z\ge 2p+\eta N \qquad\text{or}\qquad z\le p/2-\eta N .
```

Indeed, allow $`s/N`$ to vary within $`\eta`$ of one of
$`0.01,0.05,0.25`$. For large $`N`$ the intervening ranges of
$`z/N`$ excluded by these three windows lie respectively in

```math
 [0.004,0.021],\qquad [0.024,0.101],\qquad [0.124,0.501].
```

Each target can spoil at most one window. In a remaining window
make the following preparations for each nonzero target.

- For large $`z`$ put $`h=z-p`$. Grow a branch through $`p`$ to
  $`H=h`$ and slide $`e_h`$ to $`\{p,z\}`$.
- For small $`z`$ put $`h=p-z`$. Grow a branch through $`p`$ to
  $`H=2h`$, leaving $`h,3h`$ untouched. Here $`3h<N`$. Slide
  $`e_h`$ to $`\{h,2h\}`$, then $`e_{2h}`$ to $`\{h,3h\}`$,
  then $`e_h`$ to $`\{p,z\}`$. In the last cut $`p`$ lies on the
  side of $`2h`$, so the required branch now hangs from $`z`$.

All required labels $`p,h`$ and, in the small case, $`2h,3h`$,
can be taken available and mutually distinct. They are nonconstant
affine functions of $`s`$, no two identical since $`w-v\ge2`$
and we only use $`h`$ for positive targets. Thus we lose $`O(k+1)`$
choices out of an interval of length proportional to $`N`$.
Use the appropriate branch lemma twice as needed, forbidding
the other reserved labels and, on the second use, all labels used
the first time. For the recursive versions take the constants in
the bounds on $`k`$ small enough that the $`O(k+1)`$ original
exclusions use at most half the allowance. The cost of the first
construction in additional exclusions is only polylogarithmic.

Perform these preparations identically in $`T,T'`$. At each step
we have only rearranged pendant trees on the available labels,
attaching each to a single original vertex. The modified common
forest therefore still has three components, with a unit pair
$`s,s+1`$ between its ends. Slide the unit edge to this pair,
change length $`d`$, and slide the unit edge to its position in
$`T'`$. Undo the preparations. This proves the claimed bound.

### The path and its cost

Starting from the given tree, forget its unit edge. As before, let
$`B`$ be the component of the forest missing both extremes. If any
$`b>1`$ belongs to $`B`$, replace $`e_b`$ by $`\{0,b\}`$. Adding
this pair joins the components, so the replacement gives a forest
and gains a correct edge. If $`B=\{1\}`$ and a length above 1 is
still incorrect, take the largest such $`d`$ and replace its edge
by $`\{1,d+1\}`$. We lose no correct edge and 1 now belongs to the
component of 0 via $`\{0,d+1\}`$.

There are at most $`2k`$ changes, with at most $`k`$ incorrect
lengths throughout. Lift each change as above and finish by setting
the unit edge. This proves the theorem.

**Lower bound.** *For $`N\ge3`$, putting just 1 and $`N-1`$ at
center $`N`$ in the star at 0 costs at least $`\lceil\log_2 N\rceil`$
slides.*

Starting at the star, partition the positive labels into singletons.
Keep the positive endpoints of every edge in the same block as its
length, merging blocks as needed. When a slide moves $`e_d`$,
the new endpoint $`x`$ in the component detached from 0 is already
in the block $`A`$ of $`d`$, by the path to the old endpoint. If
the other endpoint $`y`$ is in a different block $`B`$, then
$`y=x\pm d`$ is a multiple of $`\gcd A`$ at most $`2\max A`$.

Write $`r(A)=\max A/\gcd A`$. We have

```math
 r(A\cup B)\le 2r(A)r(B).
```

Indeed, with $`g=\gcd(A\cup B)`$, the coprime integers
$`\gcd A/g,\gcd B/g`$ divide $`y/g`$. The first is therefore at
most $`y/\gcd B\le r(B)`$ and the second at most
$`y/\gcd A\le2r(A)`$. Hence the product of $`r`$ over all blocks
at most doubles per slide. At the target, the edge of length 1
puts 1 and $`N`$ in the same block, proving the bound.

## Computational checks

The [double star checker][stars] constructs a path to the star at
0 and checks the tree after every slide. Through **25 vertices**
it passes all choices of the bits, including the two choices for
a middle label. At 25 vertices there are 4,096 inputs and the longest
path produced takes 612 slides. The example below specifies $`N`$
and the bits in order starting with $`f_1`$.

```sh
uv run scripts/graceful-sliding/check_double_stars.py --max-vertices 25
uv run scripts/graceful-sliding/check_double_stars.py --example 13 010100
```

The [four-cycle checker][four] certifies 2,369 cones by slide paths
of length at most seven, leaving one exceptional cone. The extra
176 small cases from [the table](#breaking-the-exceptional-four-cycle)
take at most 16 slides to one of the two goals. The second search
can give up on a choice of auxiliary labels after 3,000 trees.
Only a successful path counts as a proof.

```sh
uv run scripts/graceful-sliding/check_four.py
```

The [transposition checker][swaps] gives the counts below. A
pattern is one assignment of gaps without a cyclic dependence.
The cones include regions discarded because of duplicate labels.
The last column counts regions using a detour.

| Pairs | Patterns | Cones | Detours |
| ---: | ---: | ---: | ---: |
| 3 | 50 | 96 | 0 |
| 4 | 1,029 | 5,681 | 120 |
| 5 | 26,244 | 1,319,814 | 24,346 |

Of the last 24,346 regions, only 45 need four extra slides in
the search order used here.

```sh
uv run scripts/graceful-sliding/check_swaps.py
```

The [branch checker][branch] exercises the construction for
[trees close to a star](#trees-close-to-a-star) on 30 examples
with $`N=10^{10},\ldots,10^{10}+29`$. A small reflected star
occupies the lowest labels and 16 more pairs have exchanged
lengths. Of 2,940 forest changes, 2,895 need more than a common
unit pair. The checker verifies all 748,291 slides by contracting
the current spokes at 0 and checking the remaining graph for
cycles. These tests illustrate the construction at finite sizes
where the asymptotic guarantee need not apply.

```sh
uv run scripts/graceful-sliding/check_branches.py --cases 30
```

The [recursive checker][recursive] exercises two levels of the
[recursive construction](#using-the-branch-lemma-recursively)
above the first branch lemma. For four branches with $`N`$ near
$`10^{17}`$ the test makes 40 trips, 18 using subtraction, and
checks 14,632 slides including the reversals. It uses fixed finite
ranges of primes to test the slides separately from the asymptotic
existence argument.

```sh
uv run scripts/graceful-sliding/check_recursive.py --cases 4
```

[branch]: ../../scripts/graceful-sliding/check_branches.py
[four]: ../../scripts/graceful-sliding/check_four.py
[hub]: https://github.com/prideout/graceful-sliding/blob/650a16ba3f5490951a242bd453b612630f4cc576/ideas/session-28-routes/route-B-tokens.md
[recursive]: ../../scripts/graceful-sliding/check_recursive.py
[ref]: references.md
[stars]: ../../scripts/graceful-sliding/check_double_stars.py
[swaps]: ../../scripts/graceful-sliding/check_swaps.py
