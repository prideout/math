# Lists with a common gap

- [Overview](#overview)
- [One fixed label for a common gap](#one-fixed-label-for-a-common-gap)
- [Avoiding a different extreme at each vertex](#avoiding-a-different-extreme-at-each-vertex)
- [Adding an independent set to a common gap](#adding-an-independent-set-to-a-common-gap)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation. Numbers in brackets refer to the [references](references.md).

With a common gap we can [fix any one vertex][one-fixed] or avoid a prescribed
total there. We can also [fix any one edge](#fixing-an-edge-instead). We can
forbid a [different extreme at each vertex][extremes] and allow one interior
target per component.

We can [add an independent set][independent-gap] with smaller gaps on the new
edges and still smaller gaps at the new vertices. For clique neighborhoods the
new edge gaps can be arbitrarily large.

## One fixed label for a common gap

**Theorem 66.** Suppose all vertex and edge lists have a common gap
except at one specified vertex. We can fix the label there arbitrarily
and still obtain a proper solution. If it has two choices instead, its
total can avoid any one prescribed real number. Offsets are arbitrary.

We use the independent sets of Deng and Qiu [7]. The modification is to
favor the specified vertex in ties **at every stage**. This pays for
its missing vertex choice in a matching argument.

### Ordered lists of colors

Here is a more general statement. Give each vertex $`u`$ a strictly
increasing list of real colors

```math
c_u(0)<c_u(1)<\cdots<c_u(d(u)).
```

Mark a set $`M`$ of vertices. Choose high or low on each edge and
at each unmarked vertex. Let $`k_u`$ count the high edges at $`u`$,
plus one if its vertex choice exists and is high. We want
$`k_u\le d(u)`$ and a proper coloring $`u\mapsto c_u(k_u)`$.
For each color $`t`$, consider the graph induced by all vertices
listing $`t`$. It suffices that **each component of this graph
contains at most one mark**.

For Theorem 66 scale the common gap to one and mark just the
specified vertex $`v`$. If we fix its label, use $`c_u(k)=p_u+k`$
everywhere, where $`p_u`$ is the total with the free choices low.
For the assertion about avoiding a number $`T`$, let $`p_v`$ include
its low label and write $`b>0`$ for its gap. Use

```math
c_v(k)=
\begin{cases}
p_v+k & p_v+k<T,\\ {}
p_v+k+b & p_v+k\ge T.
\end{cases}
```

This list is strictly increasing and misses $`T`$. Set the label at
$`v`$ according to the case used. The same argument allows one
target or fixed label per mark whenever the component test holds
for the resulting lists.

### Deciding the counts

Visit all listed colors in increasing order. At $`t`$ take the
vertices still uncolored and listing $`t`$. Give each such $`u`$
weight $`j_u`$ where $`c_u(j_u)=t`$. Choose an independent set
$`I_t`$ maximizing in order

1. the sum of weights,
2. the number of marks,
3. the number of vertices.

Color $`I_t`$ with $`t`$. Every vertex gets a color. Each missed
offer has a neighbor taking it by maximality, and the neighbors
witnessing different misses are distinct. The colors are proper
by independence. Write $`b_u`$ for the index of the chosen color
at $`u`$. We must still realize all these counts simultaneously.

### Paying for a missed offer

Work backwards through the colors, initially with every choice low.
A vertex is hungry if its current count is less than $`b_u`$.
Never exceed these bounds. At $`t`$ consider only vertices colored
**later** until we add edges to $`I_t`$ in the last step below.

- Raise every still low edge between two such vertices if both are
  hungry, in any order. Raise the vertex choice at every such
  unmarked vertex still hungry, if low.
- Let $`U`$ be the hungry later vertices that listed $`t`$. Give
  each one a high edge to $`I_t`$, with at most $`b_x`$ such edges
  at each $`x\in I_t`$.

The second step uses only fresh edges. All slots at vertices of
$`I_t`$ were untouched before it. To justify the step, order $`U`$
by increasing chosen color, breaking ties arbitrarily. Each
$`u\in U`$ has already received a high edge for each offer strictly
between $`t`$ and its chosen color. There are $`b_u-j_u-1`$
of these. Also every edge within $`U`$ is high, and every unmarked
vertex in $`U`$ has its vertex choice high. Its edges to later
vertices of $`U`$ are distinct from the edges received for the
intermediate offers. Hence

```math
1+\#\{\text{later neighbors of }u\text{ in }U\}
\le j_u+\mathbf1_{u\in M}.
```

For any $`W\subseteq U`$, scan it in that order and greedily select
an independent set $`J`$, skipping a vertex if it already has a
selected neighbor. The last inequality gives

```math
|W|\le\sum_{u\in J}j_u+|J\cap M|.
```

In $`I_t`$ replace all neighbors of $`J`$ by $`J`$. The weight
removed must be at least the weight added. In every component
where $`J`$ contains a mark the inequality must be strict, since
that mark was missed and there is no other mark in the component.
The weights are integers. Consequently

```math
\sum_{x\in I_t\cap N(W)} b_x
\ge \sum_{u\in J}j_u+|J\cap M|\ge |W|.
```

Hall's theorem with $`b_x`$ copies of $`x`$ gives the requested
edges. This also proves inductively the assertion about earlier
steps used in the count.

If any vertex were still hungry at the end, it would have received
one high edge for each of its $`b_u`$ missed offers. This proves
the general statement and Theorem 66. $`\square`$

In particular we can delete all bridges, allow a separate common
gap in each remaining component, and put **arbitrary** lists on
the bridges. Fix their labels first. Root each tree of components
and solve from the root outwards. In a child component the one
endpoint of the parent bridge has just one total to avoid. Its
own gap can also be arbitrary.

### Fixing an edge instead

**Theorem 67.** On any graph, give all vertices and all edges
except $`ab`$ lists with a common gap. We can fix the label of
$`ab`$ arbitrarily and still obtain a proper solution.

Again the result holds for ordered lists of colors, indexed from
zero through $`d(u)`$ at each $`u`$. Count high edges other than
$`ab`$, plus the vertex choice. We have to compare $`a,b`$ but
cannot use their edge in the matching. Both have vertex choices.

*Proof.* Start without marks. Choose the sets $`I_t`$ as before,
breaking ties in weight by preferring a set containing either of
$`a,b`$, and then maximizing size. If both endpoints are eligible
at the first color taken by one of them, say $`a`$ takes $`t_0`$,
do the following.

- At $`b`$ skip the offer $`t_0`$ and reserve its vertex choice
  to be high. This pays for the skipped offer.
- Decrease by one the weights at all later offers to $`b`$. Treat
  $`b`$ as marked in the reverse construction, with its required
  count decreased by one too.

All weights are still nonnegative. The sets are maximal, so every
vertex gets a color as before. In all other respects we keep the
rule of Theorem 66.

In reverse, use only edges other than $`ab`$. Exclude $`b`$ from
$`U`$ at the skipped offer if there was one. The count for later
neighbors in $`U`$ still holds in the graph without $`ab`$. Use
the weights in effect at that stage. Indeed, for $`b`$ the number
of intermediate offers and the final required count both exclude
the skipped offer when working below $`t_0`$. Also $`ab`$ cannot
join $`U`$ to $`I_t`$, since this would be precisely the offer we
skipped.

For $`W\subseteq U`$ greedily take $`J`$ as before, in the graph
without $`ab`$. If $`J`$ does not contain both endpoints, the
previous Hall argument works. When the marked $`b`$ belongs to
$`J`$, neither endpoint is in $`I_t`$, so we have the needed
strict inequality.

Suppose $`J`$ contains both endpoints. Name them $`a,b`$ in order
of increasing chosen color. If there is a mark it is $`b`$.
Repeat the greedy scan on $`W\setminus\{b\}`$. It still takes
$`a`$, since deleting a later vertex does not affect earlier
decisions. It gives an independent set even in the full graph,
of weight at least $`|W|-1`$ since the mark is absent. Its
neighbors in $`I_t`$ have **strictly** greater weight by our
tie rule, hence at least $`|W|`$. This proves Hall's condition
also in this case and finishes the construction. $`\square`$

## Avoiding a different extreme at each vertex

**Theorem 69.** With a common gap we may forbid, independently
at each vertex, either its smallest attainable total or its
largest. At one vertex in each component we may instead forbid
**any** total.

The assertion with arbitrary gaps is open here. Even with
common gaps we cannot freely forbid interior totals at all
vertices. On a single edge with all lists $`\{0,1\}`$, forbidding
one at both ends would require totals zero and two, which need
opposite choices on the edge.

### Intervals of allowed degrees

Again give $`u`$ a strictly increasing list of $`d(u)+1`$ colors
indexed from zero. Offer $`j`$ comes with an interval of integers
$`[L_u(j),U_u(j)]`$, contained in $`[0,d(u)]`$. We want a proper
choice of colors and a spanning subgraph whose degree at every
vertex lies in the interval for its chosen color.

The following conditions suffice. At color $`t`$ mark at most
one vertex in each component of the graph of vertices listing
$`t`$, as in [Theorem 66][one-fixed]. Allow the set $`M_t`$ of
marks to depend on $`t`$.
At every vertex require $`L_u(f)\le f`$ for all $`f`$ and, for
$`j<f`$ and $`t=c_u(j)`$, require

```math
L_u(f)\le U_u(j)+f-j-1+\mathbf1_{u\in M_t}.
```

Run the forward rule of Theorem 66 with weights $`U_u(j)`$.
At each color use the marks for that color in breaking ties.
Suppose $`u`$ gets index $`f_u`$. In reverse, admit edges up
to degree $`U_u(f_u)`$ and call a vertex hungry while its degree
is below $`L_u(f_u)`$. There are no vertex choices in this
version. Add edges between hungry later vertices as before,
then match the still hungry later vertices that offered the
current color to vertices just reaching it in the reverse
order. The latter have their full upper capacities available.

To see why the matching works, write $`A`$ for the hungry
vertices to be matched. As before, each $`u\in A`$ with current
offer $`j`$ has received $`f_u-j-1`$ edges for intermediate offers.
The edges to later neighbors in $`A`$ are already present and
are distinct from those. Thus

```math
\begin{aligned}
1+\#\{\text{later neighbors of }u\text{ in }A\}
&\le L_u(f_u)-(f_u-j-1)\\ {}
&\le U_u(j)+\mathbf1_{u\in M_t}.
\end{aligned}
```

This gives precisely the greedy independent set bound in the
Hall argument there. A vertex still hungry at the end would
have received $`f_u`$ edges, enough by the first condition. $`\square`$

### Applying the intervals

Scale the gap to one. If we choose total $`p_u+k`$, with $`p_u`$
the all-low total, use the interval

```math
[\max(0,k-1),\ \min(k,d(u))].
```

A degree of $`k-1`$ calls for a high vertex label, a degree of
$`k`$ for a low one. Delete the forbidden count from
$`0,\ldots,d(u)+1`$, deleting the last one if the forbidden total
is impossible.

For an unmarked vertex the remaining counts are either $`k=j`$
throughout or $`k=j+1`$ throughout. Both satisfy the inequalities.
At the marked vertex we have $`j\le k\le j+1`$ and need just the
extra unit in the marked bound. In fact only offers **below**
the deleted count need a mark. This proves Theorem 69.

### Removing vertices at extremes

Here is a way to use the result with arbitrary gaps outside a
common-gap subgraph. At any stage include previously fixed
contributions in the offsets. Record at most one forbidden
extreme per remaining vertex.

We may finish a vertex at its all-high total if this is allowed
and is at least the all-high total at every remaining neighbor.
Fix its labels accordingly. At each such neighbor the upper
extreme is unchanged. Forbid it if equal to the total just used.
A previously forbidden lower extreme at that neighbor is now
unattainable, since the edge just fixed is high. Use the reverse
rule to finish at an all-low total.

This preserves the stated form of the restrictions after every
step. As soon as each remaining component has a common gap of its
own, Theorem 69 completes the solution. We can even allow one
additional forbidden total in a component at a vertex with no
recorded restriction.

## Adding an independent set to a common gap

**Theorem 68.** Give the vertices and edges of a graph $`H`$ lists
with common gap one. Add an independent set $`C`$ with arbitrary
neighborhoods in $`H`$. Write $`a_{vu}`$ for the gap on a new edge
$`vu`$, with $`v\in C`$, and $`b_v`$ for the gap at $`v`$. List 1-2
holds if

```math
0<b_v<a_{vu}\le 1
```

on every new edge. The offsets are arbitrary. We may also fix the
label at any one vertex of $`H`$.

Here are relaxations, applied separately at each $`v\in C`$.

- For a clique neighborhood allow **any** $`a_{vu}\ge b_v`$.
- Otherwise allow equality $`b_v=a_{vu}`$ on one edge at $`v`$.
  Also allow $`a_{vu}>1`$ whenever $`u`$ is adjacent to all the
  other neighbors of $`v`$. Still require $`a_{vu}\ge b_v`$.

For example, we can add arbitrarily many vertices on overlapping
cliques, using different gaps on every new edge. There is no
assumption about edges between the cliques.

### Shifting an offer

Use the ordered lists of [Theorem 66][one-fixed] on $`H`$, starting
with all new edges low. At $`u\in H`$ these lists start at the
initial total and go up by one. Mark the vertex with fixed label
if there is one.

We can still change a list at $`u`$ when it offers color $`t`$,
before choosing $`I_t`$. To set $`vu`$ high, add $`a_{vu}`$ to this
offer and **every subsequent offer** at $`u`$. This removes $`u`$
from the current round. The earlier offers remain unchanged.
After all such shifts at $`t`$, choose $`I_t`$ and advance past
$`t`$ as in Theorem 66.

This is the ordinary forward algorithm on the lists seen in
retrospect. Every shift preserves strict increase, and a shifted
offer did not count as a miss at its former color. Each edge can
shift only once. Thus the reverse construction realizes the final
indices using just the choices in $`H`$. All shifts at $`u`$ affect
its chosen color, as required.

### Deciding the new edges

At $`v\in C`$ let $`B_v`$ be its total with its vertex label high
and **all undecided edges high**. This is an upper bound. A low
decision subtracts the edge gap, and a high decision preserves
the bound.

First suppose every neighborhood is a clique. At $`t`$ consider
all undecided edges $`vu`$ to vertices offering $`t`$. If

```math
B_v-a_{vu}\le t,
```

set the edge high and shift the offer. Ignore edges to vertices
whose offers have already shifted this round. After choosing
$`I_t`$, set all undecided edges to $`I_t`$ low. At each $`v`$
this costs at most one gap and leaves $`B_v>t`$ whenever we pay.
A high decision, on the other hand, guarantees that the final
total at $`u`$ is at least $`t+a_{vu}\ge B_v`$.

With general neighborhoods we may have to pay several gaps at
once. The issue is that this payment can push $`B_v`$ down to or
past $`t`$. We make provisional low decisions to control the sum.

### Several low decisions at once

In each round $`t`$, scan **all** undecided edges to vertices
offering $`t`$ in order of nondecreasing gap, breaking ties
arbitrarily. Keep ignoring edges to vertices already shifted in
this round. Use the clique rule above at clique neighborhoods
and for gaps greater than one. For all other edges use the
following rule.

At $`v`$ keep a set $`Z_v`$ of provisional low edges, initially
empty in this round. Write

```math
P_v=B_v-\sum_{e\in Z_v}a_e.
```

- If $`P_v-a_{vu}>t`$, put $`vu`$ in $`Z_v`$.
- Otherwise commit all of $`Z_v`$ as low, clear it, and set
  $`vu`$ high, shifting $`u`$. We now have
  $`B_v=P_v\le t+a_{vu}`$, using the old $`P_v`$.

Whenever we shift $`u`$, by **either** rule, discard any still
provisional edges to $`u`$ at other vertices. They remain
undecided. This can only increase those provisional bounds.

At the end of the scan choose $`I_t`$. Set all remaining undecided
edges to $`I_t`$ low and discard other provisional decisions.
Each $`B_v`$ that decreases this round ends strictly above $`t`$.
Indeed, after a commitment in the second step every later edge
at $`v`$ still under consideration must go high by the gap order.
Without such a commitment we pay at most the provisional sum,
or just one gap greater than one. In the latter case the endpoint
of that edge in $`I_t`$ excludes every other neighbor of $`v`$.

We need to check low edges committed **before** choosing $`I_t`$.
If the commitment was triggered by gap $`a`$, each such endpoint
was still offering $`t`$. Its final total is either $`t`$ or at
least $`t+a`$. Indeed, any subsequent shift in this round adds
at least $`a`$, and missing the offer increases the next one by
at least $`1\ge a`$. This is why the scan uses one order across
all of $`C`$.

### The last possible equality

At the end take the high vertex label at $`v`$ unless a neighbor
has total exactly $`B_v`$. A neighbor colored at the time of a
low decision is strictly below the final bound. Each decrease of
the bound left it strictly above the color then under consideration.

An equality must therefore come from a high decision or an early
commitment at some color $`t`$, with triggering gap $`a`$. The
neighbor has total at least $`t+a`$, the bound at that step was
at most $`t+a`$, and the bound never increases. Thus
$`B_v=t+a`$ and there has been no further decrease.

Take the low vertex label instead. The new total
$`B_v-b_v`$ is at least $`t`$ and strictly below $`B_v`$. All
neighbors below the bound have totals at most $`t`$. If
$`b_v=a`$, none can have total $`t`$. At a clique neighborhood
the low decisions in that round would come **after** the shift.
Elsewhere a commitment at that gap has no provisional lows,
since each would need a gap at most $`b_v`$ and only one edge
can have that gap. A gap greater than one cannot have
$`a=b_v`$ at a nonclique neighborhood, since then at least two
nonadjacent neighbors would need gaps at most one and at least
$`b_v`$. This proves all the comparisons. $`\square`$

[one-fixed]: #one-fixed-label-for-a-common-gap
[extremes]: #avoiding-a-different-extreme-at-each-vertex
[independent-gap]: #adding-an-independent-set-to-a-common-gap
