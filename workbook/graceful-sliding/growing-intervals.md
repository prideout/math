# Interval growth

- [Overview](#overview)
- [Growing an interval](#growing-an-interval)
- [Using nearby labels](#using-nearby-labels)
- [Reaching across a gap](#reaching-across-a-gap)
- [Short paths of long edges](#short-paths-of-long-edges)
- [Growth with small trees on the longest
  edges](#growth-with-small-trees-on-the-longest-edges)
- [Computational checks](#computational-checks)

## Overview

Part of the [graceful sliding workbook](../graceful-sliding.md), which defines
the shared notation.

The [interval growth bound](#reaching-across-a-gap) concerns a smallest
failure. A tree whose shortest $`m`$ edges form a tree on $`m+1`$ consecutive
labels reaches the star if $`m\ge C\sqrt N`$ for an absolute $`C`$. At any
order this holds if the short edges form a [star at one
end](#starting-with-a-star-on-the-interval) of that interval. We first prove
an [explicit bound](#sweeping-to-a-specified-position) $`N\le3m+4`$ using a
finite induction on completions with one prescribed chord. The improvement
uses spare spokes and a sequence of temporary short edges across a gap. A
different [search](#short-paths-of-long-edges) finds a way to grow with only
$`O(\log N)`$ changes of long edges in forests missing the unit edge. We give
a local condition for lifting the whole path.

For a star of $m$ edges at the middle we get [growth in a cubic
range](#growth-with-small-trees-on-the-longest-edges) if the very longest
edges have trees of size at most $`cm^2`$ for an absolute $`c>0`$. We borrow
lengths to find two disjoint paths by minimum-cost flow and use a bicolored
basis exchange.

One cannot reach even an interval of three labels in every
component. The [example at order 53](counterexample.md#other-obstructions)
has no available interval for $`2\le m\le51`$. Its order need
not be the least failure.

**Builds on** the [branch lemma](near-stars.md#growing-a-branch), [carried
subtrees](spokes.md#carrying-subtrees), the [shift
theorem](blocked-shifts.md#shifting-towards-the-middle) with its
[lift](blocked-shifts.md#exposing-an-edge-off-the-path) and, for the cubic
range, the [widening theorem](omissions.md#widening-the-middle-interval).

## Growing an interval

Here is a way to apply induction to the short lengths. Suppose
$`N`$ is the least failure of sliding. Call an interval of $`m+1`$
labels *available* if the prefix above $`m`$ has these labels in
distinct components and we can realize the short edges as a tree
on this interval. Availability refers to a particular global
component. Once we have one such tree we can use every such tree,
by induction on the order.

The case $`m=1`$ is automatic. At $`m=N-1`$ we have an extreme
leaf, which suffices. We give a way to pass from $`m`$ to $`m+1`$.
It uses only the long edges in deciding which moves to attempt. The
main point is that we can change **which** short tree is used, even
when the short edges alone have a disconnected slide graph.

### One prescribed chord

On $`[0,n]`$, prescribe an arbitrary pair $`h`$, called the chord.
Complete it by edges of lengths $`1,\ldots,n-1`$ to obtain a tree.
The chord acts as a separate color, whatever its numerical length.
Only the other edges can slide. A completion is specified by their
lower endpoints, omitting the chord.

**Interval lemma.** *Suppose $`5\le n<N`$. For every chord $`h`$
we can select a connected component $`C_n(h)`$ of its completions
with the following properties.*

1. *If an endpoint of the interval lies on the chord, we include
   every completion in which it is a leaf.*
2. *If the endpoint misses the chord and $`n\ge6`$, we include the
   completions obtained by attaching that endpoint as a leaf by
   length $`n-1`$ to the selected component on the remaining
   interval. Use the translated chord when removing 0.*
3. *Any two selected components have a common completion vector,
   except for the two chords $`\{0,n-1\}`$ and $`\{1,n\}`$.*

The exception is necessary. The two chords force opposite positions
of length $`n-1`$. The two rules about leaves specify two connected
families, since in the first case the remaining tree is graceful.
We call the removal of either endpoint according to its rule
*clipping*. After removing the chord the ordinary clipping rule
attaches either new endpoint to the opposite extreme.

This is a finite-check induction. The [interval checker][intervals]
verifies orders $`5\le n\le10`$ directly. For $`n=5`$ take a
largest component for each chord. At each later order check that
the two prescribed families are together, testing one representative
of each. Check the pairwise intersections by recording, at each
completion vector, which selected components contain it.

For $`n\ge11`$, clip three labels from each side, in any of the
20 orders. Contract the middle $`[3,n-3]`$ to one vertex, leaving
seven vertices. There are just two calculations.

- If the chord lies inside the middle, use a fixed completion there
  from its selected component. The outer lengths are
  $`n-6,\ldots,n-1`$.
- Otherwise use a fixed graceful tree on the middle. We have the
  projected chord and the outer lengths $`n-5,\ldots,n-1`$.

In both cases the available positions after contraction are
independent of $`n`$. For length $`n-j`$ the lower endpoint is
$`p\in[0,j]`$ and the upper endpoint is $`j-p`$ places from the
right end. Neither offset exceeds 6. An offset of at least 3 is in
the middle.

Consider the graph of all choices of these outer positions giving a
tree after contraction, with one position changed per step. Mark
the 20 choices from clipping by the **first** side removed. The
finite check finds a component meeting both marks in each case.
Its paths lift with the fixed middle tree. All the choices with
one mark are already together by induction after the first removal.
Thus both leaf rules hold. For a chord outside the middle there
are 21 possible projected chords. The same check verifies the
intersection property for all of them, so it holds for any two chords
outside the middle by using the same graceful tree there.

It remains to compare a chord $`h`$ inside the middle with any
other chord $`g`$. If they miss a common endpoint, clip it and
use induction. The smaller exceptional pair is impossible since
$`h`$ still avoids the two outermost labels on each side.

Otherwise $`g=\{0,n\}`$, so $`C_n(g)`$ contains all graceful trees
by minimality of $`N`$. Write $`h=\{i,j\}`$ with $`i<j`$ and
reflect if necessary so $`i\le n-j`$. Clip $`i-1`$ labels from
the left, one from the right, then one from the left. The remaining
interval $`[i,n-1]`$ has length at least 5. Clip $`i`$ by the
chord and use a graceful tree on the rest. The initial 0 attaches
to $`n-1`$ and $`n`$ attaches to $`i`$. Hence the path from
0 to $`n`$ uses $`h`$, and replacing $`h`$ by $`g`$ gives a tree.
This finishes the induction.

### Moving the repeated pair

Take $`4\le m\le N-2`$ and let $`W`$ be an interval of $`m+2`$
labels. A prefix above $`m`$ is *admissible* for $`W`$ if each
component meets $`W`$. Exactly one pair of labels in $`W`$ then
belongs to the same component. Call it the repeated pair. After
translating $`W`$ to $`[0,n]`$, where $`n=m+1`$, use this pair
as the chord. A short completion inside $`W`$ gives a tree on all
labels exactly when it gives a tree with this chord. Consequently
a selected component $`C_n(h)`$ specifies one global component.

**Exchange.** *Choose any edge on the prefix path between the
repeated labels. Remove it, then replace it by any edge of the same
length between different components of the resulting forest. This
preserves the global component specified above.*

Indeed, removing the edge of length $`k`$ leaves $`m+2`$ trees,
one rooted at each label of $`W`$. A possible replacement is a
chord between two roots. A common completion vector in the interval
lemma gives the slide, preceded and followed as necessary by slides
of the short lengths.

For the exceptional chords $`h=\{0,m\}`$ and $`h'=\{1,m+1\}`$,
there is a third join between roots, available at length $`m`$.
Otherwise, identifying $`h`$ and $`h'`$ in the word of the
$`m+2`$ rooted trees would leave a word on $`m`$ symbols with
period $`m`$. Thus its symbols would be exactly the residues
modulo $`m`$. Every remaining prefix edge would have length divisible
by $`m`$, impossible since at least one of $`m+1,m+2`$ remains.

Interchange the roles of $`k`$ and $`m`$. In this interpretation
the chord is at length $`m`$, so we can route it through that third
join, using the two intersections of the interval lemma in succession.
The movable position indexed by $`m`$ in the lemma is realized by
length $`k`$, which has both required joins. To see that we start
and end in the correct components, note that with $`h,h'`$ both
present we can use a graceful tree on $`[1,m]`$. It belongs to
the selected family in either interpretation by the leaf rule.
This proves the exchange.

### The remaining reachability question

Start with an available interval of $`m+1`$ labels. Enlarge it by one
label at either end, within $`[0,N]`$, to obtain $`W`$. Its prefix
is admissible. The added label is on the repeated pair, so the
original short tree is in the selected component by the leaf rule.
Use the exchange above, and whenever an endpoint of $`W`$ is on the
repeated pair we may discard it and enlarge again. This last move
uses the same short tree on the overlap.

If the edge of length $`m+1`$ ever lies on the path of the
repeated pair, remove it and use the edge between the endpoints
of $`W`$ instead, by the exchange. We now have an available interval
for $`m+1`$. In particular we reach the goal if $`W`$ ever contains
both endpoints of that edge. Until success, its position stays fixed.

**Question.** *Do these moves always reach a path containing
length $`m+1`$?* This question and reaching the initial size
$`m=4`$ would suffice for the conjecture.

For a restriction on a failure, keep $`W`$ fixed and use just the
exchanges. On its labels form the equivalence relation generated by
all repeated pairs attained. Mark each original label by the class
of its root in $`W`$, using either root in the component with two.
These marks are unchanged by any exchange. Indeed the removed edge
separates two roots of the same class, and its replacement again
joins roots of the same class.

Every length ever used on a path of a repeated pair is a period
of the word of marks. After removing its edge any pair of this
length in two different trees can be used for the next exchange.
Thus, for example, if we can never discard the left endpoint of
$`W`$, its entire prefix component is fixed and the indicator of
that component has all these periods.

### A fixed interval can disconnect the prefixes

A stronger question at any $`m\ge1`$ is whether all prefixes
admissible for the same $`W`$ communicate just by changing one
long position at a time, preserving admissibility. This allows even
changes off the path of the repeated pair. The first failure is
at $`N=11`$, $`m=1`$, $`W=[0,2]`$. It is below the range of
the interval lemma.

Take the six prefixes

```math
 (p_2,\ldots,p_{11})=(i,7,3,j,5,0,0,0,1,0)
```

with the options in the table. The last two columns give **all**
changes preserving admissibility. To check a row, delete one position
and name the resulting three trees. The replacement must join
different trees and leave at least two names on $`0,1,2`$.
Only lengths 2 and 5 allow changes.

| $`i`$ | $`j`$ | New $`i`$ | New $`j`$ |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 4 | 6 |
| 2 | 6 | 4 | 1 |
| 4 | 1 | 2 | 4, 6 |
| 4 | 4 | 6 | 1, 6 |
| 4 | 6 | 2 | 1, 4 |
| 6 | 4 | 4 | |

Throughout this component 0 and 1 belong to one tree and 2
to the other. Start with the first row and $`p_1=2`$. Slide
$`p_4`$ from 3 to 0, then $`p_2`$ from 2 to 1. The tree away
from the extremes in the forest missing length 1 has label set

```math
 \{2,4\}\longrightarrow\{3\}\longrightarrow\{2\}.
```

The same unit edge works throughout. The intermediate prefix
misses the condition at $`W`$, and the last one satisfies it
again outside the six. In fact allowing $`[0,3]`$ as the
interval makes the whole prefix graph connected
[by enumeration](#computational-checks).

### A short edge outside the interval

Put $`c=m+1`$. There is another way to grow, using a short edge
temporarily **outside** $`W`$. In the next argument translate
$`W`$ to $`[0,c]`$. Suppose the repeated pair is $`\{y,c\}`$,
$`1\le y\le m`$, and $`e_c`$ is off its path, joining
$`p\in[1,m-1]`$ to $`p+c`$. Let $`X`$ be the part cut off from
$`W`$ by deleting $`e_c`$.

**Temporary attachment lemma.** *If a length $`k`$ on the repeated
path has any pair crossing from $`X`$ to its complement, we can
grow to $`W`$.*

Remove the edges of lengths $`k,c`$ from the prefix. The remaining
trees have roots $`0,\ldots,c`$, with one further tree $`X`$.
If the crossing pair goes to a root other than $`p`$, use the
exchange at $`k`$. Now $`e_c`$ is on the repeated path. Otherwise
the two choices for length $`k`$ after contraction are
$`\{y,c\}`$ and $`\{X,p\}`$. We want to interchange these roles
of the two lengths.

Start with a graceful tree on $`[0,m]`$. This is allowed by the
leaf rule for $`c`$. First suppose that deleting its longest edge
separates $`0,y`$ and also separates $`p,p+1`$. Make the slides
below. The first uses the original pair $`\{p+c,p+1\}`$ of
length $`m`$.

```math
\begin{array}{c|c|c}
 \text{Length}&\text{Old join}&\text{New join}\\ \hline
 m & \{0,m\} & \{X,p+1\} \\[2pt]
 c & \{X,p\} & \{0,c\} \\[2pt]
 k & \{y,c\} & \{X,p\} \\[2pt]
 m & \{X,p+1\} & \{0,m\}
\end{array}
```

Indeed, on contracting the two parts of the short tree, the joins
from $`c`$ to $`0,y`$ go to opposite parts, as do the joins from
$`X`$ to $`p,p+1`$. Thus each step gives a tree. We finish with
a graceful tree on $`W`$.

Here is how to arrange the separations.

- Start with a double star at $`0,m`$. Each pair of interior
  labels $`i,m-i`$ can be assigned independently to either side,
  putting the whole pair on the chosen side. This gives both
  separations unless $`2p+1=m`$, or $`p=m-1`$ and
  $`y\in\{1,m-1\}`$.
- For $`p=m-1,y=1`$, start from the star at 0. Replace the edges
  of lengths $`m-1,1`$ by $`\{1,m\},\{m-2,m-1\}`$, respectively.
- For $`m=2p+1`$ we have $`p\ge2`$. In the star at 0 replace
  lengths $`p+1,p`$ by $`\{p,m\},\{1,p+1\}`$. The side containing
  $`m`$ is now $`\{p,m\}`$. This covers $`y=p`$. Reflection covers
  every $`y`$ except $`p+1`$. For $`y=p+1`$, in the original star
  replace lengths $`p,1,p+1`$ by
  $`\{p+1,m\},\{p-1,p\},\{1,p+2\}`$.

Finally, if $`p=y=m-1`$, use the star at 0. Make the same four
slides, inserting $`\{0,p\}\to\{1,m\}`$ just after the first slide
and its reverse just before the last. After the insertion the path
from 0 to $`c`$ is $`0,1,m,X,p,c`$. After changing length $`c`$
the path from $`X`$ to $`p`$ is $`X,m,1,0,c,p`$. This verifies
the two middle slides and proves the lemma.

### Sweeping to a specified position

**Growth theorem.** *Suppose $`N`$ is the least failure and
$`4\le m\le N-2`$. If $`N\le3m+4`$, every available interval
of $`m+1`$ labels gives an available interval of $`m+2`$ labels,
in the same global component. Hence this component contains the
star.*

Set $`c=m+1`$ and $`L=N-c\le2c+1`$. In the original coordinates
write $`p`$ for the lower endpoint of $`e_c`$. If the available
interval starts at $`a<p`$, try to shift it one place right.
If $`a>p`$, reflect and do the same. At $`a=p`$ we already have
growth. We show that a shift must succeed or we can grow directly.

Take $`W=[a,a+c]`$, put $`b=L-a>0`$, and assume that exchanges
within $`W`$ never give a path containing $`e_c`$ or a repeated
pair containing $`a`$. The initial repeated pair contains $`a+c`$.
Write $`l_i,r_i`$ for the marks at $`i,N-i`$, respectively.
In particular $`l_a`$ occurs only once within $`W`$.

For every length $`k`$ ever used on a repeated path, call
$`N-k`$ an *offset*. For offsets $`s<t`$ we have

```math
 0\le s<t<L,\qquad l_i=r_{t-i}\quad(0\le i\le t),
 \qquad l_i=l_{i+t-s},\quad r_i=r_{i+t-s}\quad(0\le i\le s).
```

Take $`t,s`$ to be the largest and second largest offsets.
Every repeated path has at least two edges since its lengths
exceed $`c`$. Its first and last edges meet $`W`$, so
$`s\ge\min(a,b)`$. The counting argument below will give

```math
 t<\min(a,b)+c .
```

**Using the bound.** If $`s\ge a`$ then $`l_a=l_{a+t-s}`$,
impossible as $`1\le t-s\le c`$. Thus $`a>b`$ and
$`s\ge b`$. Every $`r_i`$ with $`i<b`$ equals some $`r_j`$
with $`b\le j\le t`$ by repeated addition of $`t-s`$. All these
$`j`$ refer to positions of $`W`$ other than $`a`$. If $`t\ge a`$,
then $`l_a=r_{t-a}`$ with $`t-a<b`$, again impossible.
So $`t<a`$.

Write $`r=L-p<b`$. The fixed edge $`e_c`$ gives
$`l_p=r_r`$. Since $`b\le c`$, the label $`p`$ belongs to
$`W`$. If $`t<c+r`$, neither of its indices $`p,c+r`$ can be
reached by an offset. Its mark occurs just once in $`W`$, yet
$`r_r`$ occurs at an index between $`b`$ and $`t`$, impossible.
Thus

```math
 a\ge t+1\ge c+r+1,\qquad b+r\le c .
```

Let $`X`$ be the part cut off from $`W`$ by $`e_c`$ in the
initial prefix. Take the offsets $`f<g`$ of the two end edges
of its repeated path. Both lie in $`[b,t]`$, since $`t<a`$.

If $`r=0`$ then $`X`$ contains both $`N`$ and 0, by the longest
edge. After deleting the edge of offset $`f`$, the pair
$`\{0,N-f\}`$ could be used to expose $`e_c`$ unless $`N-f=p`$,
since $`N-f`$ is a root in $`W`$. Likewise $`N-g=p`$, impossible.

If $`r>0`$ then $`1\le p-a=b-r\le c-2`$. One of the lengths with
offsets $`f,g`$ has a pair crossing from $`X`$ to its complement.
Otherwise its indicator word would have both periods $`N-f,N-g`$.
Starting at right index $`r`$ and adding $`g-f`$ repeatedly gives
a member of $`X`$ in $`W`$, impossible. Thus the temporary
attachment lemma applies and gives growth.

### Counting labels outside two intervals

It remains to show $`t<\min(a,b)+c`$. In this argument orient
the labels with the shorter outside interval on the left. Thus
$`W=[u,u+c]`$ with $`u=\min(a,b)`$. One of its two end marks
occurs just once in $`W`$, at the endpoint we could not discard.
Use $`l_i,r_i`$ in the new orientation.

Suppose $`t\ge u+c`$. Then $`t-s>c`$. Indeed $`s\ge u`$, so
a smaller difference would repeat the left end mark by adding
$`t-s`$ or the right end mark by subtracting it. Write

```math
 d=N-t=c+e,\qquad t-s=c+h,\qquad
 e,h\ge1,\qquad s+e+h\le c+1 .
```

In particular $`s<c`$. The two intervals $`W`$ and $`W+d`$
are disjoint and the gap between them has $`e-1<c`$ labels.
Call the positions outside their convex hull the *tails*. They
are the $`u`$ left positions of indices below $`u`$ and the
$`s+h-u`$ right positions of indices below $`s+h-u`$.

Pick a prefix in which length $`d`$ lies on the repeated path.
Remove its edge, so each tree now has just one root in $`W`$.
We use a simple observation. If $`w\in W`$ and $`w+d`$ has
right index greater than $`s`$, it belongs to the tree of $`w`$.
Otherwise we could use $`\{w,w+d\}`$ for the exchange. The next
edge of the new path at $`w+d`$ would need an offset exceeding
$`s`$, since both indices there exceed $`s`$. No such offset is
left.

If $`h>u`$, the observation works for all $`w`$. Each of the
$`c+1`$ trees then contains precisely $`w,w+d`$ from the two
intervals. It needs a label from a tail to connect them. The
direct edge is absent, and a route through the gap alone is
impossible. Two successive gap labels are too close, and a
single gap label between $`w,w+d`$ cannot be more than $`c`$
from both, since $`d\le2c`$. But the tails have only
$`s+h\le c`$ labels in all.

Now suppose $`h\le u`$. Only offsets $`s,t`$ can occur on path
edges incident to $`W`$. To see this, suppose there is a third
offset $`v`$ with $`u\le v<s`$. The left end mark repeats in
$`W`$ by adding $`s-v`$. For the right end we have

```math
 l_{u+c}=r_{s+h-u}=l_{u-h}.
```

Adding $`s-v`$ repeatedly to $`u-h`$ gives the same mark at an
index in $`[u,s]`$. This contradicts the uniqueness of one of
the two end marks. Offsets less than $`u`$ cannot reach $`W`$
at all.

Consequently **every** repeated path has its two end edges at
offsets $`s,t`$. Return to the chosen prefix before deleting
length $`d`$. Write $`y`$ for the endpoint of its repeated path
at offset $`t`$. The opposite endpoint lies in $`[u,s]`$, since
an edge of offset $`s`$ can only meet $`W`$ there.

Consider the labels

```math
 w\in [s+1,c+h-1]\setminus\{y\}\subseteq W .
```

There are at least $`h`$ of them. The interval has
$`c+h-s-1\ge e+2h-2`$ labels. If $`h=1`$, the exception $`y`$
is impossible there. Such a $`y`$ is below $`d`$, so its edge
would go to $`y+d`$ of right index exceeding $`s`$, with no
possible next edge.

Each $`w`$ is a single root in the prefix, and its tree contains
$`w+d`$ by the observation above. It contains no other label of
$`W+d`$. Otherwise for some $`w'\ne w`$ exchange the edge of
offset $`t`$ to $`\{w',w'+d\}`$. The other end edge of the
new repeated path would have to meet $`w`$ at offset $`s`$,
which is impossible. As before, each such tree needs a tail
label. There are two exclusions.

- For $`u\le i\le s`$, the label at right index $`s-i`$ is
  excluded. If it belonged to the tree of $`w`$, using its pair
  to $`i`$ at offset $`s`$ would give a path ending at $`w`$.
  The unchanged edge of offset $`t`$ meets $`W`$ only at
  $`y\ne w`$.
- For $`0\le i\le u-h`$, the left label $`i`$ is excluded.
  Its partner of right index $`s-i`$ lies in $`W+d`$ and is
  different from $`w+d`$. If $`i`$ belonged to the tree of $`w`$,
  the pair would join different trees on removing the edge of
  offset $`s`$. Yet this new edge would miss $`W`$, impossible
  for an end edge.

The remaining tail labels come in just $`h-1`$ pairs of offset
$`s`$. Their left and right indices are $`i,s-i`$ for
$`u-h<i<u`$. If either label belongs to the tree of $`w`$, both
do, since an exchange to this pair would again miss $`W`$.
So there are too few pairs for the $`h`$ or more trees.
This proves the bound on $`t`$.

We can now repeat the shift towards $`p`$, which stays fixed
until growth. The bound on $`N`$ continues to hold at every
larger size, so we reach the extreme leaf.

Consequently in a least counterexample **no** tree in a component
missing the star has its shortest $`m`$ edges forming a tree on
$`m+1`$ consecutive labels for $`m\ge\lceil(N-4)/3\rceil`$.

[intervals]: ../../scripts/graceful-sliding/check_intervals.cpp

## Using nearby labels

The lift with spokes lets us get further than the first growth
theorem. The new ingredient is that a branch which comes within
roughly $`m`$ of $`W`$ can be held by the short edges. We need no
information on the roots of the labels adjacent to the branch.

**Growth with nearby labels.** *For every $`\epsilon>0`$ and all
sufficiently large $`N`$, if $`N`$ is the least failure, a global
component with an available interval of $`m+1`$ labels contains
the star whenever $`N\le(4-\epsilon)m`$.*

### Which completions are selected?

We first work on $`[0,c]`$ with $`m=c-1`$ and a chord $`h`$, as
in the interval lemma. Fix any set of spokes $`\{0,i\}`$ with
$`2\le i\le m`$ forming a forest together with $`h`$. Consider
the forests with these fixed edges, the chord, and one edge of
each remaining length from 2 through $`m`$. We omit the unit edge.

**Claim.** These forests are nonempty and connected under changes
of one free edge.

Contract the fixed spokes first. For any nonempty set $`I`$ of
free lengths the spokes of these lengths have rank $`|I|`$. For
$`i\in I`$ with $`i<m`$ we can add both

```math
 \{1,1+i\},\qquad \{c-i,c\}.
```

They use the two still isolated vertices $`1,c`$, each only once.
So after also contracting $`h`$, the positions of the lengths in
$`I`$ have rank at least $`|I|+1`$. For $`I=\{m\}`$ the positions
$`\{0,m\},\{1,c\}`$ have rank at least one after contracting
$`h`$. If it is only one, fix a nonloop of this length and
contract it. All nonloops of that length are then interchangeable,
and the rank inequality for the other sets follows by including
$`m`$ in the set before contraction. Now apply Rado's theorem
and the [homological connectivity argument](homology.md#the-homology-reduction)
for the forest complex. This proves the claim.

For large $`c`$ this has two consequences for actual completions.

- Any two completions with all but $`O(\sqrt c)`$ of the spokes at
  0 communicate. Fix their common spokes of lengths at least 2.
  Along the path in the claim we can always complete by a unit
  edge, since unit pairs connect the interval. Lift each step by
  [carrying subtrees](spokes.md#carrying-subtrees) on these spokes and using
  the original branch lemma. The exclusions still number only
  $`O(\sqrt c)`$.
- The same holds for any two completions containing the spokes
  indexed by $`P_c`$ with at most a bounded number of exceptions
  in each. Use the claim with the common prescribed spokes, and the
  [two scales](spokes.md#two-scales-of-multiples) for the lift.

These two assertions hold at the other end by reflection.
To pass between orientations, first make a completion with at
most one deviation from the star at 0. Use that star for lengths
$`1,\ldots,m`$ if $`c`$ is on $`h`$. Otherwise take a positive
endpoint $`y`$ of $`h`$ and change length $`y`$ to
$`\{c-y,c\}`$. This joins $`c`$ to the tree on $`[0,m]`$.

Keep the path between 0 and $`c`$ unchanged. Reserve all interior
labels on the chord or this path, their complements under
$`i\mapsto c-i`$, and $`P_c`$ and its complements. Every unreserved
pair $`i,c-i`$ consists of leaves at 0. Attach all these leaves to
$`c`$ instead, including a possible middle singleton. This is
another completion and shares all but a bounded number of
$`P_c`$ spokes with the first one. It is missing only
$`O(\sqrt c)`$ spokes at $`c`$. Thus the two orientations give
the same component.

This component is $`C_c(h)`$. Reflect if necessary so the larger
endpoint $`y`$ of $`h`$ satisfies $`y\ge c/2`$. On $`[0,y]`$
the completion with all spokes at 0 belongs to the selected
component by the leaf rule at $`y`$. Extend one label at a time
on the right by clipping in reverse. After each extension we have
at most two deviations from the star at 0, so we can return to
the completion with at most one deviation before extending again.
All interval sizes used here are large enough. This proves the
identification.

### Swapping with a nearby branch

Use the [move off the path](blocked-shifts.md#exposing-an-edge-off-the-path)
with lengths $`d,f`$, branch $`V`$ and joins $`h,k`$.
Suppose the new pair at length $`f`$ misses $`V`$, the joins
$`h,k`$ are distinct and they are not the exceptional pair.
For any fixed $`0<\delta<1`$ and all sufficiently large $`m`$,
we can do the swap whenever $`V`$ has a label at distance at
most $`(1-\delta)m`$ from $`W`$.

Orient and translate $`W`$ to $`[0,c]`$ so the nearby label is
negative. After deleting lengths $`d,f`$ from the prefix,
contract the rooted trees and $`V`$ separately. The two lengths
give the following sequence of joins, writing $`wV`$ for a
join between $`w`$ and the extra vertex.

```math
 (h,wV)\ \longrightarrow\ (h,k)\
          \longrightarrow\ (wV,k).
```

We realize this sequence in forests missing the unit edge.
On $`W`$ choose positions of lengths $`2,\ldots,m`$ making a
tree with $`h,k`$ together. We can prescribe all spokes at 0 of
these lengths except for indices on the chords. Indeed, contract
the prescribed spokes, then both chords, and use Rado's theorem.
The rank count in the claim loses at most two instead of one.
For $`I=\{m\}`$ both positions could become loops only if the
two chords were precisely the exceptional pair, since none of
their endpoints has been identified by the prescribed spokes.

With these short positions, each of the three states is a forest
with two components. For the middle state $`V`$ is isolated.
The first and last states admit unit edges inside $`W`$ and
their completions belong to the selected families by the result
above. It remains to lift the two changes. Each component after
removing the changing edge contains a label in $`W`$ or contains
$`V`$, since all other trees were contracted to these vertices.
Thus each end for the lift has a target in $`[0,c]`$ or the
specified nearby negative target.

Here are the details for a negative target $`z`$. Use the three
windows for the consecutive labels on scale
$`\lfloor\delta m/2\rfloor`$. Give the **larger** label $`p`$
to $`z`$, and put $`j=p-z`$. If $`-z`$ is at least
$`10^{-4}`$ times the scale, grow through $`p`$ to $`j`$ and
slide $`e_j`$ to $`\{p,z\}`$. Here $`j<m`$. Otherwise use the
small-target construction with $`j,2j,3j`$. The other target
is nonnegative and uses the original construction. No two
required affine expressions coincide identically. In particular
$`p-z>p`$, whereas a small positive second target gives an
index below $`p-1`$. We can therefore avoid all collisions and
the bounded number of protected spokes. The positive gaps are
bounded below by a constant times $`m`$. This proves the swap.

### Counting the nearby labels

In the sweep to the position of $`e_c`$ suppose $`a<p`$. Keep
$`W=[a,a+c]`$ fixed and allow all the moves of the shift theorem,
now including the new swap. Their effect on roots is unchanged,
so we still have the invariant marks. Suppose neither growth nor
discarding $`a`$ is possible. The shift theorem's proof applies
since $`N/m`$ is bounded. In particular the largest two offsets
satisfy

```math
 b\le s<t<a,\qquad t<b+c,\qquad b=N-a-c.
```

Take a prefix exposing the length of offset $`t`$. Its repeated
path has an end edge of another offset $`u\ge b`$. On

```math
 T=[0,t]\cup[N-t,N]
```

draw all pairs of offsets $`t,u`$. Every component of this graph
meets $`W`$. Indeed from right index $`i<b`$ we can increase
the index by $`t-u`$ via left index $`u-i`$, repeating until
the right index belongs to $`[b,t]`$. Every left label is paired
with a right label at offset $`t`$.

Put $`H=\lfloor(1-\delta)m\rfloor`$. Take any label of
$`T\setminus W`$ within distance $`H`$ of $`W`$. Let $`f`$ be
the length of its first edge towards $`W`$. If $`N-f>t`$, this
edge is off the repeated path. The branch $`V`$ it cuts off has
a pair of offset $`t`$ or $`u`$ crossing to its complement,
by the preceding observation. Take the length of this pair
as $`d`$ in the move off the path. If the crossing pair joins
different roots after deleting $`e_d`$, the ordinary exchange
already exposes $`f`$. Otherwise it lies in a single rooted tree
and its path contains $`e_f`$.

Write $`h`$ for the repeated pair. Form the word of roots,
identifying the two roots in $`h`$ and, if $`h`$ is exceptional,
also the opposite exceptional pair. This word does not depend
on which of the two exposed edges we remove. Now $`f`$ must be
a period of this word. Otherwise a pair witnessing the failure
gives another join of roots. If the pair meets $`V`$ use the
first move off the path. Otherwise use the new swap, whose chord
conditions hold by the identifications. Either way we expose
$`f`$, contradicting maximality of $`t`$ or giving growth.

Only $`O(1)`$ such periods with $`N-f>t`$ are possible.
On $`W`$ the word has all symbols distinct apart from at most
two identified pairs. Full translates on either side have starts
spaced by at least $`c-1`$, since an overlap of three symbols
would give at least three identifications. For partial translates
to the right use the symbol at $`N`$, and to the left the one at
0. Each can match at most two positions of $`W`$. A translate
to the right always meets the label interval since $`N-f>t\ge b`$.

We may assume $`0<\epsilon<1`$, and take $`\delta=\epsilon/5`$.
If $`b\le H`$, the part cut off by $`e_c`$ meets the right
outside interval, since its endpoint $`p+c`$ is there and
$`p\in W`$. The same crossing argument applies to this branch,
using the endpoints of $`W`$ as the new join for $`c`$. They
have different symbols since we cannot discard $`a`$ and the
extra identification of $`a`$, if any, is only with
$`a+c-1`$. This gives growth. Hence $`b>H`$.

Count the first edges at the nearby labels. They are distinct,
since each is oriented towards $`W`$. There are at least

```math
 H+(t+1-a+H)=t+1+2H-a
```

such labels, counting the right and left intervals respectively.
But there are just $`t+1`$ lengths of offset at most $`t`$,
plus the bounded number of periods. This is impossible since

```math
 a=N-c-b<(3-\epsilon)m-H,\qquad
 2H-a\ge(\epsilon-3\delta)m-O(1).
```

Thus the sweep succeeds. Apply the argument again at each larger
size until reaching an extreme leaf, proving the theorem.

## Reaching across a gap

Here is a stronger result from the same approach. It extends
the order of magnitude in the shift theorem to growth itself.

**Interval growth bound.** *There is an absolute $`C`$ with the
following property. Suppose $`N`$ is the least failure of sliding.
If some global component has an available interval of $`m+1`$
labels with $`m\ge C\sqrt N`$, it contains the star.*

The key is to bring a label near $`W`$ into a branch far from
$`W`$. We can then apply the lift there. We use short edges
at successive positions across the gap, putting their previous
work on long edges. We undo these changes after the swap.

It suffices to prove one step of growth as $`m\to\infty`$ with
$`N=o(m^2)`$, assuming sliding for intervals of lengths at most
$`m+1`$. These are the only smaller instances we use. Indeed,
if no constant worked for the step we could take failing steps
with $`m/\sqrt N\to\infty`$. In a least failure we can repeat
the step until reaching an extreme leaf.

### Choosing positions on the interval

Keep the sweep notation with $`a<p`$ and $`c=m+1`$. In forming
the marks allow all swaps of the form in the
[move off the path](blocked-shifts.md#exposing-an-edge-off-the-path) whenever we
can realize them between selected completions by actual slides.
The proof of invariance uses just the initial and final rooted
partitions. As before we stop if we expose $`c`$ or can discard
$`a`$.

Assume we have stopped short of both objectives, even allowing
all these moves. The shift theorem's proof still gives

```math
 b\le s<t<a,\qquad t<b+c.
```

Fix a prefix exposing the length of offset $`t`$. Again take a
second exposed offset $`u\ge b`$ on the same path. Use the set
$`T=[0,t]\cup[N-t,N]`$ from the count of nearby labels. All
vertices of the repeated path belong to $`T`$, and every
nonempty subset of $`T`$ disjoint from $`W`$ has a crossing
pair of offset $`t`$ or $`u`$. Write $`h`$ for the repeated
pair. For a label outside $`W`$, its path towards $`W`$ stops
at the first root, choosing either way if on the repeated path.
Equivalently we can delete one exposed edge first. Choices of
direction on the repeated path will not affect the argument.

Use the following integer parameters, rounding down.

```math
 H=0.999m,\qquad M=10^{-6}m,\qquad A=10^{-10}m .
```

We have $`b>H`$. Indeed otherwise the branch cut off by $`e_c`$
contains $`p+c`$ in the right outside interval. The argument
for $`b\le H`$ in the preceding theorem uses just the nearby
swap and the crossing property of $`T`$.

Use local coordinates on $`W`$ measured **from the right**,
so $`j`$ denotes the original label $`a+c-j`$. Below, letters
for positions outside $`W`$ retain their original coordinates.
For a prefix length $`g`$ of offset $`k=N-g\ge b+M`$ consider
the $`M`$ positions

```math
 \{a+c-j,k-b-j\},\qquad 1\le j\le M .
```

Call $`g`$ *rich* if at least $`M/4`$ of these pairs join
different components of the fixed prefix. Use this definition
only for $`g\ge c`$, counting lengths with $`k<b+M`$ as not rich.

Among lengths with $`k\ge b+M`$ just $`O(N/M)=o(m)`$ are
not rich. To see this, read the word of prefix components on
$`W`$ in reverse order. The $`M`$ positions outside $`W`$
for a length that is not rich match this block in more than
$`3M/4`$ places. Two starts within $`M/4`$ would give at least
$`M/4`$ matches between different positions in $`W`$, impossible
with a single repeated pair. In particular among lengths of
offset above $`t`$ there are at most $`M+o(m)`$ that are not rich.

### Lifting with a fixed nearby label

In the proof we use forests missing 1, keeping the spokes at 0
in local coordinates with indices

```math
 [2,A]\ \cup\ \{i\in[2,m]: K\mid i\},\qquad K=10^{10},
```

apart from a bounded number. We call these spokes reserved.
One extra label $`v`$ immediately to the left of $`W`$, at
distance at most $`A/10`$, will suffice. A change lifts whenever
all three components after removing the changing edge meet
$`W\cup\{v\}`$.

Indeed a target in local coordinates is between 0 and
$`c+A/10`$. Use the two consecutive labels from the lift on
scale $`\lfloor A/10\rfloor`$ and the ordinary construction
inside $`[0,A]`$ for targets up to $`A`$. For a larger target
$`z`$ choose numbers $`r,H',x`$ with

```math
 A/5\le r\le A/4,\quad H'=z-r,\quad
 2A/5\le x\le A/2,\quad K\mid H',\quad K\mid x.
```

Thus $`H'\le m`$. Grow through the assigned consecutive label
to $`r`$, then through $`r`$ to $`x`$, using the low interval.
Grow from $`x`$ to $`H'`$ in units of $`K`$ by the branch
lemma, then slide $`e_{H'}`$ to $`\{r,z\}`$. All the gaps needed
in the lemma are positive fractions of the respective interval
sizes. The imposed divisibilities cost only constant factors in
the choices. Reserve the endpoints of all constructions first,
avoiding collisions, and exclude all auxiliary labels used so
far at each application. Carry subtrees as in the spoke theorem.
This proves the lifting assertion.

### Moving the nearby label

We describe a sequence of changes in forests missing 1. Throughout
we use the fixed prefix with an exposed edge $`e_d`$ omitted to
describe the rooted trees. The edge itself is present and acts
as $`h`$ in the short forest. We will use either of the two
exposed edges of offsets $`t,u`$ in this role.

Start with the completion for $`h`$ with at most one deviation
from the star at 0, as constructed above. Delete its unit edge
$`\{0,1\}`$ and move one ordinary spoke $`e_q`$ to
$`\{1,1+q\}`$, leaving $`q`$ isolated in the short forest.
Choose $`q`$ between 2 and 20 so $`q`$ is an ordinary leaf and
$`1+q`$ is joined directly to 0. We can use this starting forest
since it has a selected unit completion. The short forest with
$`h`$ now has one tree on all the local labels except $`q`$.
We will use $`q`$ repeatedly.

First plan the route in a rooted forest with the edge $`e_d`$
omitted. In this plan every vertex of $`W`$ remains a root.
If deleting an edge of rich length $`g`$ separates a subtree
$`U`$ containing $`v`$ and a current label $`x`$, we can
continue to another label $`y`$ outside $`W`$ at short distance
$`i=|x-y|`$. When $`y\in U`$ just use $`y`$ as the current label,
retaining the same cut. Otherwise replace the edge of length
$`g`$ by $`\{x,y\}`$ in the plan. We have put $`v`$ below $`y`$.
The edge at $`y`$ towards its root can give the next cut.
Only use edges off the repeated path for these cuts.

The plan does not yet respect lengths. To implement a replacement,
use a rich position $`\{j,l\}`$ of $`g`$, with $`j`$ local.
Choose $`i,j`$ so the following table uses ordinary spokes and
the auxiliary vertices $`q+i,i+j`$ stay directly attached to 0.
We give details on the choices below.

```math
\begin{array}{c|c|c}
 \text{Length}&\text{Old position}&\text{New position}\\ \hline
 i & \{0,i\} & \{q,q+i\} \\[2pt]
 j & \{0,j\} & \{i,i+j\} \\[2pt]
 g & \text{attachment of }U & \{j,l\} \\[2pt]
 i & \{q,q+i\} & \{x,y\}
\end{array}
```

Use a fresh root $`j`$. Its original outside tree misses the
repeated path and all endpoints of all changes in the **whole
plan**. Exclude also every root used for an earlier $`j`$ and
the original roots of the earlier outside endpoints $`l`$.
Thus this tree is untouched and misses $`U`$. The other endpoint $`l`$
is not in this tree by the definition of the rich position.
The first two changes successively separate $`i`$ and $`j`$
from the main tree. The third leaves $`U`$ separate, together
with the tree of $`j`$ if $`l\in U`$. The fourth attaches
$`U`$ at $`y`$ and separates $`q`$ again. Thus $`v`$ now
hangs below $`y`$. Each change lifts by the preceding assertion.
The only separate tree one can get without a local label, even
on deleting the changing edge, contains $`v`$.

To see why we can continue using the plan, temporarily ignore
all the new long attachments $`\{j,l\}`$. The outside forest
is exactly the planned one. Each used $`j`$ has its original
tree in that forest. Its new attachment can go into the tree
of an earlier such root but never its own or a later one.
Thus these attachments make a forest at the remaining roots.
When cutting $`U`$ in the plan we may in reality carry extra
trees of used roots along with it. None contains an endpoint
of a planned change. The short edges on the remaining roots
still give the same tree with $`h`$ away from $`q`$, except
for removing the leaves $`j`$ and reattaching the leaves $`i`$.

### Changing the repeated path and undoing the route

Suppose a rich edge of length $`f`$ with $`N-f>t`$ cuts off a
subtree $`V`$ meeting $`T`$ in the original prefix. There is
a pair $`\{\xi,\eta\}`$ of length $`d`$ of offset $`t`$ or $`u`$
crossing this cut. Take $`\xi\in V`$ and omit this $`e_d`$ in
the rooted forest. If the two roots of $`\xi,\eta`$ are distinct
we already expose $`f`$ by the ordinary exchange.

Suppose our plan leaves the repeated path and the paths from
$`\xi,\eta`$ to their roots unchanged. Require that after the
plan, cutting $`e_f`$ separates $`v`$ from the roots on the
side of $`\xi`$. In this situation we can expose $`f`$ as well.

Choose a fresh final root $`J`$ and a rich position $`\{J,l'\}`$
of $`f`$. In choosing all fresh roots exclude also the original
roots of $`\xi,\eta`$ and the endpoints of the edge of length
$`f`$. If $`l'\in V`$ in the original prefix, the first move
off the path already suffices, without implementing any plan.
Otherwise we will realize the swap, changing lengths $`f,d`$
to $`\{J,l'\},\{\xi,\eta\}`$, respectively.

After implementing the plan use these changes.

```math
\begin{array}{c|c|c}
 \text{Length}&\text{Old position}&\text{New position}\\ \hline
 J & \{0,J\} & \{q,q+J\} \\[2pt]
 f & e_f & \{J,l'\} \\[2pt]
 d & e_d & \{\xi,\eta\} \\[2pt]
 J & \{q,q+J\} & \{z,z\pm J\}
\end{array}
```

Here $`z`$ is the endpoint of $`h`$ separated from 0 on
deleting $`h`$ from the original short tree away from $`q`$.
Use a sign so $`z\pm J`$ is an ordinary leaf at 0.

Indeed the first change separates $`J`$. The second separates
the branch containing $`v,\xi`$, possibly with the outside tree
of $`J`$. This works even if $`l'`$ has come into the branch
during the plan. The third rejoins the branch by the crossing
pair and removes the old chord. This separates the part with
$`z`$. The fourth restores that part and separates $`q`$ again.
As in the previous table every change lifts.

Now undo the ordinary steps in reverse order. To check this,
make the following modification at **every** stage of the plan.

- In the rooted forest replace $`e_f`$ by the crossing pair.
  This is still a rooted forest since the paths from
  $`\xi,\eta`$ to their roots were preserved throughout.
- Use $`\{J,l'\}`$ as an extra attachment and omit the root
  $`J`$. Its original outside tree is untouched and contains
  none of the planned endpoints or the earlier $`l`$'s.
- In the short tree replace the chord and the leaf edge at
  $`J`$ by $`\{z,z\pm J\}`$. This gives a tree on the
  remaining roots away from $`q`$.

Each ordinary step works with these modifications. Indeed,
the changed connection between $`\xi`$ and its root avoids
every planned cut edge on the paths from $`\xi,\eta`$.
More precisely, on deleting any planned cut edge, $`e_f`$
and the crossing pair connect the same two parts of the
forest with both the cut edge and $`e_f`$ removed. The paths
from $`\xi,\eta`$ up to the ends of $`e_f`$, possibly via
their common root, witness this. Thus each step still cuts
off the same planned subtree, with the possible extra trees
of used roots. No later change uses the original tree of
$`J`$. We may therefore run all these steps backwards.

At the end the short forest on $`W`$ with the new chord
can be completed by a unit pair inside $`W`$. It has only a
bounded number of deviations from the star at 0 and hence
belongs to the selected component. This proves the swap,
which contradicts maximality of $`t`$ or gives growth.

### How many choices are needed?

All plans below have $`O(1+N/m)=o(m)`$ steps. We require distinct
step lengths $`i`$ in $`[2,m-2M]`$ outside the reserve. Require
that $`i,q+i`$ miss the fixed exceptional indices of the short
tree and that these pairs for different steps are disjoint.
We can impose the same conditions even at steps that will be
skipped. For the last local tree change we exclude $`z`$ and
the other fixed vertices of the short construction from use
as ordinary leaves.

After planning, choose the rich positions in order. Make
$`j,i+j`$ and finally $`J,q+J,z\pm J`$ avoid the short
indices already used or set aside for other steps, and choose
$`j,J`$ outside the reserve. Use the plus sign if $`z\le c/2`$,
the minus sign otherwise. Within each step the required indices
can be made distinct as well. The conditions on fresh roots and
all index exclusions apart from the reserve cost $`o(m)`$
choices since there are only boundedly many per step, each
excluding boundedly many values. The reserve costs at most
$`A+m/K<M/10`$ more, out of at least $`M/4`$ choices.
This justifies both tables.

### Getting to the left part of the outside set

Call a prefix edge *bad* if its length is rich and its offset
exceeds $`t`$. We show that no bad edge lies on a path to
$`W`$ from either of the following strips of $`H`$ labels
in $`T`$.

```math
 [t-H+1,t],\qquad [N-b+1,N-b+H].
```

For the right strip this follows by the nearby swap, using
a rich position avoiding the exceptional chords. The same
works for any label within distance $`(1-0.0004)m`$ of $`W`$.
Indeed take a crossing pair as above, then a rich position
that avoids the repeated pair and its possible exceptional
opposite. If this pair meets the cut-off part use the first
move off the path.

For the left strip assume $`a-t-1>500M`$, since otherwise
the nearby argument already applies. We describe a route to
any fixed label $`y`$ in this strip through the gap
$`[t+1,a-1]`$. Start at $`v`$ in the first $`A/10`$ places
next to $`W`$. Continue left through successive bands of
width $`100M`$, the last being $`[t+1,t+100M]`$, choosing
one label per band and finally stepping to $`y`$. We can space
the band centers, including that of the starting band, between
$`200M`$ and $`m/3`$ apart, up to rounding. For instance divide
the distance evenly using the least number of steps keeping
the spacing at most $`m/3`$.

Choose gap labels incident only to rich prefix edges. In the
gap both indices of any label exceed $`t`$. Thus at most
$`2M+o(m)`$ labels are lost. In the starting band all incident
offsets are at least $`b+M`$, so only $`o(m)`$ are lost there.
Choose successively, imposing the step length conditions above.
When choosing the last gap label impose both the incoming and
outgoing conditions. Their lengths vary with opposite slopes,
so coincidences between the two pairs of indices also cost
boundedly many choices. There are at most $`O(A+m/K)+o(m)`$
further exclusions per band, with at most two step lengths to
keep outside the reserve. The final step is at most $`H+100M`$.

At the starting label take the first edge to its root for the
cut. After each replacement the first edge from the new label
towards its root can serve again. It is an original rich edge
as long as we are in the gap. Indeed all earlier short links
join labels already visited, and the new one enters the new
label from below. The orientation of some original edges may
change, which is why we excluded both endpoints of each
unsuitable edge. Whenever the next label already belongs to
the cut-off subtree, just retain the cut and advance.

If any of these planned cuts first meets $`T`$ on its detached
side, stop before replacing the edge. Its offset exceeds $`t`$,
and the earlier cuts preserved all paths from $`T`$ to $`W`$.
The original edge thus had the same labels of $`T`$ on its
detached side. Choose the crossing pair now and implement the
plan up to this point, then the swap. The choice of which
exposed edge to omit has no effect on cuts off the repeated
path. This gives a contradiction.

Consequently we can continue to $`y`$ with the paths from
$`T`$ intact in the plan, putting $`v`$ below $`y`$. Now
any bad edge on the path from $`y`$ to $`W`$ gives the
same contradiction, proving the assertion about both strips.

### Crossing one more strip

It remains to count first edges and take just one step more.
For counting give each outside label a single parent by
deleting the edge of offset $`t`$. The two strips account for
$`2H`$ distinct edges. All their offsets are at least $`b-H`$.
At most $`M+o(m)`$ exceed $`t`$, by the absence of bad edges.
Thus

```math
 t-b\ge H-M-o(m),\qquad t-b\le m.
```

In particular there is a label $`y`$ with a bad first edge
$`e_f`$ in the next range on the left,

```math
 b-0.30m\le y\le b-0.20m .
```

Indeed this range is disjoint from the two strips. It has
$`0.10m+O(1)`$ more first edges with offsets at least $`b-H`$,
where the total supply of offsets through $`t`$, plus the
exceptions above $`t`$, is at most $`H+m+1+M+o(m)`$.
Take a crossing pair $`\xi,\eta`$ of offset $`t`$ or $`u`$
for the branch at $`e_f`$. If its ordinary exchange exposes
$`f`$, we are done.

Choose an intermediate label $`x`$ on the left with

```math
 b+0.40m\le x\le b+0.50m .
```

These labels lie in the left strip. We want the first edge
at $`x`$ rich, off the repeated path and away from the paths
to $`W`$ of $`y,\xi,\eta`$. Here is why we have many choices.

Use first edges of the left strip at indices at least $`b`$.
These leave at most $`m-H+M+1+o(m)`$ offsets in $`[b,t]`$,
since at most $`M+o(m)`$ of their offsets can exceed $`t`$.
Consider a path towards $`W`$. Except for the first candidate
$`x`$ on this path, each later candidate requires an incoming
edge along the segment from the preceding one. For paths towards
$`W`$ this is an edge on the preceding candidate's path to
$`W`$, so its offset is at most $`t`$ apart from the same
$`M+o(m)`$ exceptions. Its offset is at least $`b`$ by
incidence with $`x`$. It is not the first edge at one of the
counted left labels since an edge of offset at most $`t`$
runs between the two sides of $`T`$ and we travel towards
the root. Apply this count on each of the two arms of the
repeated path after deleting the edge of offset $`t`$, and
on the portions off the repeated path of the three other paths.
Each portion costs at most $`0.002m`$ candidates. Also
exclude the $`o(m)`$ labels with a nonrich first edge, since
their offsets are at least $`b+M`$.

For any remaining $`x`$, its first edge cuts off a subtree
disjoint from the branch of $`e_f`$. It cannot contain $`y`$,
and $`x`$ cannot belong to that branch since no bad edge
occurs above $`x`$. The two crossing labels and the repeated
path are untouched by this cut.

If the gap has more than $`500M`$ labels, plan the route
through it to $`x`$ as before, then add the step from $`x`$
to $`y`$. We can choose $`x`$ after the gap labels to satisfy
the two additional step conditions. Both lengths are below
$`0.81m`$ and they vary with opposite slopes. The paths from
$`T`$ were intact until reaching $`x`$. So its chosen first edge
still gives the desired cut. After the last step $`v`$ hangs
below $`y`$ and the paths of $`\xi,\eta`$ and the repeated
path are still intact.

For a shorter gap start at $`v=x`$ and use just the step to
$`y`$. Now $`v`$ is within $`0.61m`$ of $`W`$ and only a
bounded number of spokes are missing. In the lift for this
case the extra target has local coordinate $`Z\le1.62m`$.
For $`Z>c`$ use a relay $`r`$ in $`[0.43Z,0.44Z]`$. Grow
through its assigned consecutive label to $`r`$, then to
$`Z-r`$, then slide $`e_{Z-r}`$ to $`\{r,Z\}`$. Both
applications use the ordinary branch lemma, avoiding the
other reserved labels as usual.

In either case the swap and reversal expose $`f`$, a
contradiction. This proves the growth bound.

### Starting with a star on the interval

The least failure assumption lets us start with **any** graceful
tree on the interval. There is a version without that assumption.

**Growth from a star.** *For arbitrary $`N`$, suppose the shortest
$`m`$ edges form a star at one end of $`[a,a+m]`$. If
$`m\ge C\sqrt N`$ for a sufficiently large absolute $`C`$,
the whole tree reaches the star at 0.*

Here are the details of removing the smaller instances from the proof.
On any interval use the component of its two extreme stars. They are
together by the [staircase argument](unit-edge.md#keeping-one-leaf-label).
Require an available interval to have a short tree in this component.
We may then choose any tree **in this component** as the short tree.
An available interval for $`m=N-1`$ still suffices. Use the star
at the endpoint incident to $`e_N`$.

First change the [interval lemma](#one-prescribed-chord). When an
endpoint is a leaf on the chord, require inclusion just for the
remaining trees in the component of the extreme stars. Keep the
other clipping rule and the intersection property. In particular
the selected component for chord $`\{0,n\}`$ is precisely the one
containing the stars.

The small checks still apply. In the six clippings used for the
inductive step, whenever an ordinary graceful tree is required
on the middle, use a staircase. Ordinary clipping in reverse
extends a staircase to a staircase. Thus all the marked choices
still belong to their respective families and the same seven
vertices give the required connections and intersections. For
chords missing a common endpoint the same induction applies.

There is one comparison where the earlier proof used minimality
explicitly. For $`h=\{i,j\}`$ inside the middle and $`g=\{0,n\}`$,
use a staircase on $`[i+1,n-1]`$ in that construction. Replacing
$`h`$ by $`g`$ gives a tree of excess at most one. Indeed besides
$`g`$ and the staircase its edges in decreasing length order are

```math
 \{x,n-1\}\quad(0\le x\le i-2),\qquad
 \{i,n\},\qquad \{i-1,n-2\}.
```

Each shorter interval stays within one position of each longer
one. This tree is in the required component by the
[excess theorem](edge-intervals.md#nearly-nested-edge-intervals).

There is also a direct route. After replacing $h$ by $g$,
slide $`\{x,n-1\}`$ to $`\{x+1,n\}`$ in order from 0
through $`i-2`$. Each new attachment is on the side of
$`n-1`$, including the last one via $`i-1,n-2`$. Now
slide $`\{i-1,n-2\}`$ to $`\{i,n-1\}`$. The new pair
joins the two sides since $i$ hangs at $n$. What remains
is a staircase on the whole interval.
This proves the modified interval lemma.

We check the remaining uses of an ordinary short tree.

- For the [exchange](#moving-the-repeated-pair) in the exceptional
  case and the [unit lemma](blocked-shifts.md#a-unit-edge-on-a-prescribed-cycle)
  on an overlap, take a staircase on the shared interval. The
  clipping and folding arguments then work unchanged.
- In the [temporary attachment](#a-short-edge-outside-the-interval)
  the chosen trees are [double stars](near-stars.md#double-stars) or have at
  most three [misplaced spokes](near-stars.md#four-misplaced-star-edges) at
  one end. They belong to the required component. The final short
  tree adds the new longest edge to the starting short tree, so
  it too belongs to the required component.
- The [comparison with a star](#which-completions-are-selected)
  starts at the actual star when the chord has an extreme
  endpoint. The rest of that proof and the two constructions
  using nearby labels use only slides and the selected families.

Thus a shift allows a star on the overlap, and growing by exposing
$`e_{m+1}`$ allows the star on the enlarged interval by the choice
for the extreme chord. This gives the same explicit growth step
for $`N\le3m+4`$ and the same asymptotic one for $`N=o(m^2)`$.
The argument giving an absolute constant and iterating the step
now proves growth from a star.

## Short paths of long edges

There is a different way to grow the interval. It suffices to
change a logarithmic number of prefix positions if we work in
forests missing length 1. We can lift all the changes when a few
specific neighborhoods contain labels from enough different
prefix components. The short edges used for a lift are restored
before the next change.

### A path to the next length

Suppose $`N>3m+4`$, $`m\ge4`$ and $`[a,a+m]`$ is available.
Set $`c=m+1`$, write $`p`$ for the lower endpoint of $`e_c`$
and reflect if necessary so $`a<p`$. Equality already gives
growth. Take $`W=[a,a+c]`$, $`b=N-a-c`$ and let $`P`$ be
the prefix of lengths $`[c,N]`$. The repeated pair $`h`$ in
$`W`$ includes $`a+c`$. If it includes $`a`$ too, we can
shift towards $`p`$. If $`e_c`$ is on the path of the repeated
pair, the [exchange](#moving-the-repeated-pair) gives growth.
Suppose neither happens.

Identify all vertices of $`W`$ to one vertex. Then $`P`$ is a
connected graph with one cycle. Its cycle lengths, meaning the
lengths of the individual edges on the cycle, are the exposed
lengths. Start a search with all of them. Take as a tree $`R`$
the result of deleting any cycle edge. For every reached
length $`d`$, take every pair at distance $`d`$ and reach
all lengths on its tree path. These are the arcs out of $`d`$.
To reach a length off the cycle, the choice of deleted edge
does not matter. The cut of any edge off the cycle in $`R`$
is independent of that choice.

**Path lemma.** *There is a path of lengths from the starting set
to $`c`$, with at most $`2+\lceil\log_2 N\rceil`$ arcs.*

Write $`D_i`$ for the lengths reached in at most $`i`$ arcs
and $`r_W`$ for graphic rank with $`W`$ identified. Then

```math
 |D_{i+1}|\ge 1+r_W(D_i).
```

Indeed the tree paths span all pairs of lengths in $`D_i`$,
and the deleted edge contributes one more length. Before
identifying $`W`$, the rank for $`s`$ lengths is at least
$`\min(2s-1,N-1)`$ by [[10, Corollary 5.4]][ref]. If length
$`N`$ is present, count it first and apply the corollary to the
rest. Otherwise identifying the extremes only lowers the rank.
Identifying $`W`$ costs at most $`c`$. Thus

```math
 |D_{i+1}|\ge\min(2|D_i|-c,N-c).
```

Once $`|D_i|>c`$, the excess over $`c`$ doubles up to
saturation at $`|D_i|=N-c`$ or more. Then either we have reached
$`c`$ or we have every larger length, including $`N`$. In
the latter case the rank before identifying $`W`$ is $`N`$ by
the same corollary, so one more step suffices.

Here is why $`c\in D_1`$ or $`|D_1|>c`$. Take the largest
offset $`t=N-d`$ of an exposed length. All $`t+1`$ positions
of this length still form a forest after identifying $`W`$
since $`d>c`$ and each residue path meets $`W`$ at most once.
This suffices if $`t\ge c`$. Otherwise $`a>c`$ and $`b\le t`$,
since an exposed edge meets $`a+c`$ and $`a+b>2c`$. There
is a second exposed offset $`u\ge b`$ from an end of the
repeated path.

The pairs of offsets $`t,u`$ form a forest on

```math
 [0,t]\cup[N-t,N].
```

Indeed they are two matchings between the intervals, and two
successive steps of alternating types advance by $`t-u`$ in
one direction. Identifying $`W`$ costs at most $`t-b`$ in
rank here. This gives rank at least $`u+b+2`$, enough when
$`b\ge m/2`$. For smaller $`b`$, the edge $`e_c`$ goes
from $`p\in W`$ to $`p+c`$ in the right interval. Every
component of the two matchings meets $`W`$, by increasing
a right index below $`b`$ repeatedly by $`t-u`$. Hence
some pair crosses the cut of $`e_c`$, proving $`c\in D_1`$.
This finishes the proof of the lemma.

### Making the changes in reverse order

Take a shortest path

```math
 d_0,d_1,\ldots,d_l=c .
```

Use $`R=P-e_{d_0}`$, and choose a witnessing position $`f_i`$
of length $`d_i`$ for each arc, $`0\le i<l`$. Its path in
$`R`$ uses $`e_{d_{i+1}}`$ and no $`e_{d_j}`$ with
$`j>i+1`$, by shortestness. No $`d_j`$ with $`j\ge1`$ is
on the original cycle. We can replace any subset of the edges
$`e_{d_{i+1}}`$ by their corresponding $`f_i`$ and still
have a tree after identifying $`W`$. Do these replacements
in decreasing order of $`i`$. Each required path is still
intact.

For the actual changes we separate $`W`$ again. Put
$`f_l=\{a,a+c\}`$, and call that chord $`k`$. Choose
positions of lengths $`2,\ldots,m`$ inside $`W`$ making
a tree together with $`h,k`$. We may use all spokes at
$`a`$ except for indices on the chords, as in the
[nearby swap](#swapping-with-a-nearby-branch). The two chords
are distinct and cannot be the exceptional pair.

**Reverse order lemma.** *With these short positions and no unit
edge, make the changes*

```math
 e_{d_i}\longrightarrow f_i,\qquad i=l,l-1,\ldots,0.
```

*Every state is a forest with two components. The first and last
have unit completions inside $`W`$, the first in the selected
component and the last giving growth.*

Indeed, after making the change at $`i\ge1`$, omit the original
$`e_{d_0}`$, the new $`k`$ and all short edges. The result
is the tree of the preceding argument using the replacements
indexed by $`i,\ldots,l-1`$, minus the edge $`e_{d_i}`$.
So before identifying $`W`$ we have one tree at each root and
one extra tree. The old repeated path except for $`e_{d_0}`$
is untouched. Restoring that edge, $`k`$ and the short edges
joins all rooted trees into one and leaves the extra tree
separate. At the start we have just the chord $`h`$ on the
roots and at the end just $`k`$, by the same argument with
all the replacements. The assertions follow from
[the choice of completions](#which-completions-are-selected)
for sufficiently large $`m`$. The forest assertions hold for
all the stated sizes.

### Reaching a distant component

Here is an additional use of the [branch lemma](near-stars.md#growing-a-branch).
Use local coordinates $`[0,c]`$ on $`W`$. Assume all but
$`O(\sqrt m)`$ spokes at 0 of lengths $`2,\ldots,m`$ are
available, with the usual convention that each can carry its
own tree. For available indices $`j,t`$ in

```math
 I=[m/10,9m/10]
```

we can put $`t`$ behind the edge of length $`j`$. In other
words its component on deleting that edge misses 0. Here $`t`$
may be larger than $`j`$.

If $`j=t`$ do nothing. Otherwise take

```math
 m/100\le p\le 2m/100,\qquad 94m/100\le X\le 96m/100.
```

Use available and distinct indices $`j,t,p,j+p,X,X+p`$.
Grow through $`p`$ to $`j`$, then separately through
$`j+p`$ to $`X`$ and through $`t`$ to $`X`$. The last
two branches meet only at $`X`$. Reserve all the prescribed
labels first and avoid earlier constructions as usual.
Slide $`e_j`$ to $`\{p,j+p\}`$ and $`e_X`$ to
$`\{p,X+p\}`$. The latter turns the path to 0 around, so
$`t`$ is now behind $`e_j`$. The cost is $`O(\log m)`$
slides and used spokes.

In a change of the reverse order lemma, delete the changing
edge too. This gives three components. Let an end that misses
$`W`$ contain a label $`x`$. Suppose we have an ordinary
unused spoke $`t`$ as above whose tree contains a label $`z`$
at distance $`j`$ from $`x`$, with $`j`$ also available in
$`I`$. Require the carried trees to miss both versions of the
changing edge, both chosen unit completions and the other
target. Put $`t`$ behind $`e_j`$, then slide $`e_j`$ to
$`\{x,z\}`$. This puts the local label $`t`$ in the required
end of the common forest.

Do this for each end missing $`W`$, using disjoint sets of
spokes. The preparations are actual slides on both sides
of the change, with the respective unit edges fixed. Indeed
each moves a branch with no protected endpoint, attaching
it finally to $`x`$ outside the branch. The two ends now
have targets in $`W`$. Apply the ordinary
[lift with carried trees](spokes.md#carrying-subtrees), with at most
$`O(\log m)`$ additional spokes unavailable. Then reverse the
preparations on the other side.

### A necessary concentration of labels

Suppose $`N`$ is the least failure. In a component missing
the star maximize $`m`$ among available intervals and then
minimize $`|p-a|`$. Orient the labels as in the path lemma.
By the [growth theorem](#sweeping-to-a-specified-position)
and the choice of interval all its hypotheses apply. For
$`x`$ outside $`W`$ let $`B(x)`$ count the distinct trees
of $`R`$ rooted at local indices in $`I`$ that contain at
least one label at a distance in $`I`$ from $`x`$.

**Concentration theorem.** *For sufficiently large $`m`$, on
every shortest path from the path lemma some $`e_{d_i}`$,
$`1\le i\le l`$, has its endpoint $`x`$ away from its root
in $`R`$ satisfying*

```math
 B(x)\le 20l+200,\qquad l\le 2+\lceil\log_2 N\rceil.
```

To see this, consider the three components used to lift any
one change. Every component missing $`W`$ contains such an
endpoint $`x`$, since it is separated from $`W`$ by deleting
edges of $`R`$ among $`e_{d_1},\ldots,e_{d_l}`$ and then
adding edges. If the count exceeds the bound at all these
endpoints, choose the two targets and all needed $`j,t`$
before any preparations.

Here are details on the exclusions. Avoid the roots in $`R`$
of the endpoints of all the old and new long positions,
at most $`4(l+1)`$ indices. Avoid also the endpoints of the
nonspokes in the short forest, all missing spokes, the roots
of both unit pairs and the roots of both chosen targets.
This adds at most 30 indices. Each remaining spoke carries
exactly its original rooted tree and misses everything
protected. When choosing the second pair of indices exclude
also the first pair. Each excluded index costs at most one
tree as $`t`$ and two as $`j`$, since there are at most
two labels at any specified distance from $`x`$. Thus we
can make the choices.

The exclusion of all old and new positions is only for choosing
$`j,t`$ and ensuring their original trees are untouched. For
auxiliary spokes in the branch lemma use their **current**
trees. As in the lift with carried trees, it suffices to avoid
the bounded number carrying a protected endpoint of this
individual change or a target, as well as the prescribed
indices and earlier constructions. This costs $`O(\log m)`$
exclusions.

We can therefore lift the whole sequence, changing unit
completions freely within each intermediate forest. This
gives growth and proves the theorem. In particular a
logarithmic bound on $`m`$ suffices for this one growth
step under the stated distribution condition. For a general
prefix, many consecutive labels can belong to just one
rooted tree.

## Growth with small trees on the longest edges

Here is a cubic range for growth at the middle, conditional
on a size bound for trees on the longest edges. We use the
[widening theorem](omissions.md#widening-the-middle-interval) and a
two-color basis exchange. We can borrow a whole set of long
lengths at once and use them to make paths to the middle.

Write $`N=2a+m+\sigma`$ with $`\sigma=0,1`$ and
$`P=[a,a+m]`$.

**Middle growth theorem.** *There are absolute constants
$`\delta,\eta>0`$. Suppose $m$ is sufficiently large,
$`2m\le N\le\delta m^3`$ and the shortest $m$ edges form a
star at one end of $P$. Take just the edges of lengths above*

```math
 \lfloor N/2\rfloor+\eta m^2 .
```

*If each of their trees has at most $`\eta m^2`$ labels,
the original tree reaches the star at 0.*

The size bound is on one tree at a time. The proof makes
many possible routes on different lengths. It uses a
six-step detour to spread them over the labels, then
selects two disjoint paths by a minimum-cost flow.

### Switching one edge with the help of a root

Color the edges of a connected multigraph red and blue. We
use a local version of the bicolored basis theorem [[25]][ref].
Fix a spanning tree $T$. Suppose a red tree edge $e$ can
exchange with a red nontree edge $f$, and some cycle contains
$e$ and a blue edge $b$. Then **this exchange can be made by
exchanges with $b$ alone**. In particular all other blue
edges stay fixed.

In the bipartite graph between tree and nontree edges join
the exchangeable pairs. Every cycle in the multigraph lies
in one component of this graph. Indeed it is the sum modulo
two of its fundamental cycles, one per nontree edge, and a
nonempty proper subset of the cycle cannot be a cycle sum.

Take a shortest path from $b$ to $`\{e,f\}`$ in the bipartite
graph. At distance one we need just two exchanges. Otherwise
exchange $b$ with its neighbor on this path. This works both
in $T$ and in $`T-e+f`$, leaving two trees still differing
at $`e,f`$. The distance from $b$ to the pair drops. Apply
induction and undo this first exchange in the second tree.

For the distance claim, the bipartite matrix is the coordinate
matrix over $`\mathbb F_2`$ of nontree incidences in the tree
basis. Pivoting on an edge interchanges the neighborhoods of
its two ends apart from each other, and toggles adjacencies
between their other neighbors. Thus $b$ becomes adjacent to
the second next vertex on the path and the remaining path
stays intact. The edge $ef$ survives because $b$ is adjacent
to neither end before the pivot. For the same reason pivoting
first on $ef$ preserves the proposed exchange at $b$.

### Paths avoiding a set of labels

Let $L$ be integral with $`L\le N/100`$ and $`L^2/N`$
sufficiently large. Take a set of lengths
$`A\subseteq[1,\lfloor N/2\rfloor]`$ of size at least $`L/4`$.
Let $Q$ be a central interval containing all labels within $L$
of $`N/2`$. Partition the labels into sets called sites, each
of size at most $`cL`$ for a sufficiently small absolute
constant $c$. All labels of $Q$ are singleton sites.

**Path lemma.** *From any label $x$ we can choose a random path
to $Q$ in $`O(N/L)`$ steps of pairwise distinct lengths from
$A$. Each site other than the starting site is visited with
probability at most $`1/32`$. We may also forbid one site
other than the starting site, with the same bounds.*

In particular we can avoid an arbitrary set of $`cL`$ labels
outside $Q$ by treating them as one site.

#### A walk with room to translate

Assume $`x<N/2`$, by reflection or taking a path of length
zero. We will translate a whole auxiliary walk by one unused
length. For constructing the walk, shifting it and taking
shortcuts we use a set $B$ of at least $`L/8`$ lengths. Choose
as $B$ either all members of $A$ through $`N/3`$ or all above
it, taking the larger set.

In the lower case put $`p=0,q=\lfloor N/3\rfloor`$. In the
upper case take $p,q$ to be the least and greatest lengths
of the middle half of $B$ in increasing order. Use

```math
 I=[-p,N-q],\qquad J=[N/2-L/4,N/2] .
```

First get a walk from $x$ to $J$ within $I$, using distinct
lengths in $B$. In the upper case use only the bottom quarter
for this first walk. Until reaching $J$ take a largest
positive difference $`f-g`$ of unused lengths in the supply
that does not take us past $`N/2`$. In the lower case use
$`+f,-g`$ from labels through $`N/3`$ and $`-g,+f`$ above
that. In the upper case take $`-g,+f`$ since $`g\le p`$.
Thus the intermediate label lies in $I$.

This costs $`O(N/L)`$ steps. Indeed stop for inspection after
$`\lceil 200N/L\rceil`$ differences if necessary. Until then
there are still at least $`L/40`$ unused lengths in the
supply. Some positive difference fits by pigeonholing in
intervals of width $`L/4`$. Translate the set of lengths
unused at inspection by each successive starting label of a
difference. Translates at nonconsecutive starts are disjoint.
A coincidence would have offered the entire advance between
the starts at the earlier choice, contradicting maximality.
Even taking alternate translates would use more than the
available $`N+1`$ labels. Thus we finish before inspection.

#### Two shortcuts and a detour

Take a **shortest** walk from $x$ to $J$ in $I$ with distinct
lengths from all of $B$, with vertices $`x_0,\ldots,x_l`$.
For every unused $`t\in B\cap[p,q]`$ we can translate it
by $t$ and stay in $`[0,N]`$. Each label $u$ appears in at
most **seven** translates.

Indeed suppose $`u=x_i+t=x_j+t'`$ with $`j-i>6`$. The shifts
are distinct since the walk is simple. If $`u\in I`$, shorten
the walk via $u$. Otherwise try the common neighbor

```math
 v=x_i-t'=x_j-t=u-t-t' .
```

This works unless $`u>N-q`$ and $`v<-p`$, which requires
the upper case. Then $`0<x_i,x_j<q-p\le N/6`$.

Take two pairs of unused lengths with the same difference

```math
 \Delta=f-g=f'-g',\qquad q-p\le\Delta\le N/6 ,
```

with $`f,f'`$ above $q$ and $`g,g'`$ below $p$ in $B$.
Indeed there are $`\Omega(L^2)`$ pairs, more than $N$, since
the walk uses only $`O(N/L)`$ lengths. Repeating a difference
gives four distinct lengths, all different from $`t,t'`$.
Now shorten using the steps

```math
 -g,\ +f,\ -t',\ +t,\ -f',\ +g' .
```

The first and penultimate stops $`x_i-g,x_j-g'`$ are at
least $`-p`$. Both $`x_i+\Delta,x_j+\Delta`$ are at most
$`N/3`$ and the common neighbor $`v+\Delta`$ is at least
$`-p`$. Hence all six steps stay in $I$. This proves the
seven-translate bound.

#### Choosing the shift

Divide the $`\Omega(L)`$ shifts into bins of width at most
$`L/4`$. Discard bins containing fewer than 200 shifts.
There are only $`O(N/L)`$ bins, so $`\Omega(L)`$ shifts
remain. Choose one of these $t$ uniformly and a different
shift $s$ uniformly in its bin. From $x$ take the step $`+t`$,
follow the translated walk and take $`-s`$ at the end.
This finishes in $Q$ with distinct lengths.

The translated part hits any one site with probability $O(c)$
by the seven-translate bound. The final step hits any given
site with probability at most $`1/199`$, since its destination
is in $Q$. Choose $c$ small enough that the sum is at most
$`1/64`$. Conditioning on missing the forbidden site costs
a factor less than two. Stop at the first contact with $Q$
and erase loops. This proves the lemma.

### Cutting out the lengths for two paths

By [growth from a star](#starting-with-a-star-on-the-interval)
we may assume $`N>\mu m^2`$ for some absolute $`\mu>0`$.
Choose $`L=\Theta(m^2)`$ in the widening theorem, a multiple
of its step size, with $`L\le N/100`$. Take
$`\eta m^2\le L`$ and set

```math
 Q=[a-L,a+m+L],\qquad h=N-a+L .
```

Call lengths in $`[m+1,h]`$ old. Fix the forest $H$ of
lengths above $h$. Its trees, called sites in this proof,
miss $Q$ except for isolated vertices. The size hypothesis
still applies to the sites, since we have only removed edges
from the forest in that hypothesis.

Identify $P$ to one vertex. We compare two spanning trees
using $H$, with at most one old length missing and at most
one short edge each. Use each length at most once in each
tree. Suppose they differ by one exchange $`e\to e'`$ of
**different** lengths. Before identification each forest
has one tree at each label of $P$.

**Exchange claim.** *The two forests have the same value
in the widening theorem.*

Take their intersection before identification. If every tree
still meets $Q$, delete $e$ then add $`e'`$. Otherwise there
is just one tree $U$ missing $Q$, and both new edges attach
it to a tree meeting $Q$.

In the other trees choose a set $D$ of old edges that we can
cut simultaneously, leaving every part meeting $Q$, with

```math
 |D|\ge 2L-2 .
```

Indeed split until each part has just one label of $Q$,
always cutting a path between two such labels. No edge of
$H$ need be cut, since a site contains at most one such label.
Restore the short edge if cut. There were only $`m+1`$ trees
other than $U$, giving the bound.

At least $`L/2`$ of the cut lengths are at most $`N/2`$
since $`h-N/2\le L+(m+1)/2`$. Use these as a supply of
lengths for two paths **after contracting the sites**.
We need paths from the ends of $e$ to $Q$, vertex-disjoint
and with no length repeated even between paths.

### Finding disjoint paths of small total length

The ends are in distinct sites. By the choice of $`\eta`$
sufficiently small compared with $`L/m^2`$, the path lemma
applies. We combine it with minimum-cost flow so that even
a **single** large site needs only its own size bound.

Put $`r=\lceil 10\log(N+1)\rceil`$. Make $r$ paths from
each end in succession, forbidding the starting site of
the other. After contracting sites erase loops. Use the
path lemma with all lengths of previous paths removed.
There are always at least $`L/4`$ lengths left since

```math
 rN/L=o(L)
```

by $`N\le\delta m^3`$ and $`L=\Theta(m^2)`$. We can choose
the paths so that every other site lies on fewer than $r$
of them. Indeed if $n_z$ paths so far use site $z$, give
that site weight $`2^{n_z}`$. Count only sites other than
the two starting sites. At each choice the expected total
weight is at most $`33/32`$ times the previous total, so
we can keep the final weight at most

```math
 (N+1)(33/32)^{2r}<2^r .
```

Send flow $`1/r`$ along each of these paths. We have a flow
of value two from the two starting sites to $Q$, with unit
vertex capacities and total cost $`O(N/L)`$ at unit cost
per step. This includes paths of length zero. There is an
integral flow of no larger cost using just the directed
edges of these paths. Indeed split each site into an entrance
and exit with a unit capacity edge between them. Add a common
source and sink, using capacity one for each starting site
and destination. In a fractional flow the nonintegral edges
have no vertex of degree one, so we can push along an
undirected cycle of them, choosing the cheaper direction
until one more edge has integral flow.

Extract the two paths. They are vertex-disjoint, use a total
of $`O(N/L)`$ steps and have distinct lengths throughout,
since **the entire supply of paths** used each length at
most once.

### Making the exchange

In both forests remove the edges of $D$ of the lengths actually
used on the two paths. Let $k$ be the number removed. We
have $`k=O(N/L)`$. Every component still meets $Q$, and
the deletions preserve the value.

Contract $H$, keeping the labels of $Q$ distinct. Form a graph
whose **red** edges are the union of both remaining forests
and both paths. All have different lengths. Add a new vertex
and a **blue** edge from it to each label of $Q$. Choose the
same blue edges to complete each remaining forest to a spanning
tree. Indeed use just one per tree of their common part except
$U$, which is attached by $e$ or $`e'`$. The red edge $e$
lies on a cycle with a blue edge, by the two disjoint paths.

Apply the two-color exchange above and forget the blue edges.
We get additions and deletions of single red edges, always
keeping every tree incident to $Q$. Uncontract $H$. We verify
the widening bounds for **every** intermediate forest.

- Its size differs by at most one from the size just after
  the $k$ deletions, since only one blue edge can change.
- It uses at most two short edges, and every length above
  $h$ stays fixed.
- At most $`k+1`$ edges are available besides those in the
  first remaining forest. Thus at most $`2k+2`$ edges of the
  original first forest are absent. This also bounds the
  number of trees missing $P$, since a cut creates at most
  one more and additions cannot increase their number.

Consequently all omissions and exceptions are $`O(1+N/L)`$.
This fits the widening theorem on choosing $`\delta`$ small
enough in $`N\le\delta m^3`$. Restore the $k$ cut edges in
the second forest to finish the exchange claim.

### Growing to the whole window

With $P$ identified we can now move to **any** spanning tree
keeping $H$ and using every old length once. Cut an incorrect
edge and replace it across its cut by an edge of length 1.
Such edges connect all labels. For the missing old length,
insert its target position in thought and drop any nontarget
edge on the cycle. One exists since the target is a tree.
This never removes a correct edge. Continue with the newly
missing length until the short edge drops out, and repeat if
needed. Each round gains a correct edge. Every exchange has
the form in the claim.

For the target, enlarge $P$ to $Q$ by one label at a time,
adding the edge between the new extremes. This is independent
over $H$ since $H$ misses $Q$. Add the remaining old lengths
in decreasing order. When adding length $d$ the
forest with $P$ identified has $`d-m-2L+1`$ trees. All
pairs of length $d$ together would leave at most $`d-m-2L`$,
since $Q$ already joins $`m+2L+1`$ distinct residues. Thus
a position exists.

Complete on $P$ with the original short star. The value of a
forest with all long lengths present and one tree at each
label of $P$ agrees with this completion by the widening
theorem. We have made a staircase on $Q$, so can put a star
there by [staircase moves](staircases.md#staircases-and-token-classes).
Since $`m+2L`$ is large compared with $`\sqrt N`$, growth
from a star gives the conclusion.

The [checker][bicolor] tests all 469,278 choices of a spanning
tree, an exchange and a third edge in complete graphs on three
through six vertices. In a path with the distance-two chords
on 24 vertices it checks a sequence of 86 exchanges with one
fixed edge. It also tests 1,000 walks on 200,004 labels
and checks all three shortcuts. In 40 tests with 20 paths
each it checks the rounding procedure on sites with 1,685
instances of overlap away from the starting sites. These
tests use smaller bins and fewer paths than in the proof.

```sh
uv run scripts/graceful-sliding/check_bicolored.py --vertices 6 \
    --samples 1000 --flows 40
```

[bicolor]: ../../scripts/graceful-sliding/check_bicolored.py

### A fixed supply of lengths can fail

The two disjoint paths need not exist for the lengths that
can be cut simultaneously. This happens even for a staircase
in the middle. Put

```math
 w=m+2L,\qquad u=2x,\qquad x>w,\qquad
 h=u+w,\qquad N=2u+w ,
```

with $`m\ge2`$ and $`L\ge1`$. Use a staircase from $P$ out to
$`Q=[u,h]`$, so $`p_w=u`$. Take all lengths above $h$ as
spokes at $N$ except for $`p_{N-x}=0`$. They form one
nonsingleton site

```math
 Z=([0,u-1]\setminus\{x\})\cup\{N-x,N\}.
```

Put $`p_d=u`$ for $`w<d<h`$ and $`p_h=x`$. Thus $`h-x`$
attaches $Z$ to $u$, and length $h$ joins $x$ to $`N-x`$.
All other upper labels outside $Q$ are leaves at $u$.

Consider replacing length $h$ by a unit edge at $`x-1`$.
With both omitted the unrooted tree is just $x$. The only
cuts keeping all other parts incident to $Q$ are at lengths
through $w$. But **all** neighbors of $x$ at these lengths
belong to $Z$. Hence after contraction the two ends of the
old edge cannot have disjoint paths to $Q$ using this supply.

There is a way around this by moving an edge that could not
be cut. Drop length $w$, change $`p_{h-x}`$ to $x$, and
change $`p_h`$ to $u$. Now $x$ hangs from $h$ and $Z$ from
$u$, in different trees. Insert the unit edge, drop length
$h$, restore $`p_{h-x}=u`$ and put length $w$ back. The
[checker][bicolor] verifies coverage at each step on 132
instances. In the range of the widening theorem this route
preserves the value.

## Computational checks

The [interval checker][intervals] verifies the finite steps in
the [interval lemma](#one-prescribed-chord). At $`n=10`$ it
inspects 10,123,848 trees including the choice of chord, with
10,123,536 in the selected components. In the two graphs on seven
vertices it finds 432 of 472 trees in the component used for an
inner chord and 2,186 of 2,300 in the selected components for
the 21 outer chords together.

```sh
cd scripts/graceful-sliding
clang++ -std=c++20 -O3 check_intervals.cpp -o /tmp/intervals
/tmp/intervals
```

The [window checker][windows] enumerates every admissible prefix
for each interval of $`m+2`$ labels, up to reflection, through
12 vertices. The [six prefixes](#a-fixed-interval-can-disconnect-the-prefixes)
give the only split. The other component has 72,836 members.
It also checks the two slides and connectivity for the larger
window in that example.

```sh
uv run scripts/graceful-sliding/check_windows.py --through 12
```

The [route checker][routes] implements
[the two tables](#moving-the-nearby-label) for 100 prescribed
routes of 12 steps, with $`c=10^{10}`$. The examples vary the
chord and where the alternative long edges land, including
landings within the branch being moved. The checker completes
the construction to a gracefully labeled tree on a much larger
interval. Give each missing vertex a different missing length
pointing uphill, with all remaining labels attached to 0. Of
10,000 changes of forests, 8,873 use the branch construction,
including 998 using the carried label as a target. It checks
all 2,359,557 slides and compares the result after the reversal
with the prescribed swap. These are tests of the tables and
the lifts. They do not simulate an entire unsuccessful sweep.

```sh
uv run scripts/graceful-sliding/check_routes.py --steps 12 --cases 100
```

The [chain checker][chains] tests the
[reverse order lemma](#making-the-changes-in-reverse-order)
and the [distant lift](#reaching-a-distant-component). It
constructs 100 paths of 12 arcs each, using $`c=10^{10}`$
and completing the trees by the same rule as the route checker.
The paths need not be shortest. Of 1,300 changes, 1,293 need
the branch construction after the preparations. There are
2,400 temporary attachments, including 864 with $`t>j`$.
The checker verifies all 1,219,910 slides, including the
reversals of the preparations.

```sh
uv run scripts/graceful-sliding/check_chains.py --length 12 --cases 100
```

[chains]: ../../scripts/graceful-sliding/check_chains.py
[ref]: references.md
[routes]: ../../scripts/graceful-sliding/check_routes.py
[windows]: ../../scripts/graceful-sliding/check_windows.py
