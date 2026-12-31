# Flows and residues

- [Overview](#overview)
- [Independent changes from a flow](#independent-changes-from-a-flow)
- [Four vertices of odd degree](#four-vertices-of-odd-degree)
- [Three colors and four residues](#three-colors-and-four-residues)
- [Prescribing residues](#prescribing-residues)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation. Numbers in brackets refer to the [references](references.md).

With a common edge gap, a [flow argument][flow] allows arbitrary odd multiples
of that gap at the vertices whenever each component has [at most four vertices
of odd degree][four-odd].

On **[all 3-colorable graphs](#three-colors-and-four-residues)** it suffices
that all gaps are odd multiples of one unit. This uses only a spanning tree in
each component left after removing a largest possible color class. There is a
[second tree proof](#three-residues) when vertex and spanning tree gaps are
integers prime to three.

We can even [prescribe residues](#prescribing-residues) modulo four when the
odd-gap edges have minimum degree at least eight and the vertex gaps are odd.

## Independent changes from a flow

**Theorem 41.** Suppose all edge gaps are one and every vertex gap
is an odd integer. If each component has at most two vertices of odd
degree, List 1-2 holds. The offsets can be arbitrary reals.

By scaling, the unit can be any common edge gap. In particular we
may take arbitrary positive odd multiples of that gap for the vertex
gaps on any graph with all degrees even.

### The construction

Work on one connected component. Write $`p_v`$ for the initial
total with all labels low. Take a maximum cut, with signs
$`\sigma_v=1,-1`$ on the two sides. Write $`B`$ for the crossing
edges and $`H`$ for the internal ones. Here
$`\delta_F(S)`$ denotes the edges of $`F`$ leaving $`S`$.

Use integers $`q_v\equiv d_G(v)\pmod 2`$ satisfying

```math
\left|\sum_{v\in S}\sigma_v q_v\right|
 \le |\delta_B(S)|-|\delta_H(S)|\qquad(S\subseteq V). \tag{24}
```

If all degrees are even take all $`q_v=0`$. Otherwise use zero at
the even vertices and take $`\sigma_v q_v`$ equal to $`1,-1`$ at
the two odd vertices. The right side is always nonnegative by
maximality. It is odd whenever $`S`$ separates the two odd vertices.
Thus (24) holds. The proof below works for any solution of (24).

Direct each edge of $`H`$ toward either endpoint. We claim that
by choosing the edge labels we can obtain, **independently** at
all vertices, increments over $`p_v`$ of the form

```math
\frac{d_G(v)+q_v}{2}-k_v+2j_v,\qquad
 k_v=d^-_H(v),\quad 0\le j_v\le k_v,\quad j_v\in\mathbb Z.
```

Choose an order and direct each internal edge toward its later
endpoint. Choose vertex labels to make the floors of the totals
even on one side of the cut and odd on the other. This works since
the displayed increments have fixed parity and each vertex gap is
odd. Now go through the vertices in order. At $`v`$ we have
$`k_v+1`$ choices of total and just $`k_v`$ earlier neighbors on
its side. So the claim implies the theorem.

### Realizing the increments

On $`H`$ place a sign $`x_e=1`$ for high and $`-1`$ for low,
choosing exactly $`j_v`$ incoming edges high at $`v`$. We want
the signs $`u_e`$ on $`B`$ to satisfy

```math
\sum_{e\in B:\,e\ni v}u_e
 = q_v+\sum_{e\in H:\,e\to v}x_e-\sum_{e\in H:\,v\to e}x_e.
```

Here $`v\to e`$ means $`e`$ leaves $`v`$. Adding the incident
signs on $`H`$ makes the outgoing terms cancel and doubles the
incoming terms. Thus the number of high edges is exactly the
claimed increment.

Multiply the equations by $`\sigma_v`$. Each variable on the left
now has opposite coefficients at its ends, so these are prescribed
net outflows on $`B`$. Across every cut the absolute demand is at
most $`|\delta_B(S)|`$ by (24), since internal edges with both ends
in $`S`$ cancel. The demand at each vertex has the parity of
$`d_B(v)`$. Hence the integral flow theorem supplies signs. Indeed
orient each crossing edge from plus to minus and substitute
$`u_e=2f_e-1`$. The new demands are integers and the inequalities
are precisely the cut conditions for capacities $`0\le f_e\le1`$.
An integral solution gives the required signs. $`\square`$

### Allowing more vertex gaps

In fact a single vertex with an odd gap in each component of $`H`$
suffices, even with arbitrary real gaps elsewhere. Call $`v`$
flexible if changing its vertex label toggles the parity of the
floor of $`p_v`$. This remains true after adding any integer.

Take a spanning tree of each component of $`H`$, rooted at a
flexible vertex. Order parents before children and first orient
all internal edges toward their later ends. Visit nonflexible
vertices in reverse order. Reverse the edge to the parent if
needed to give the displayed increment the parity required at
that vertex. No later reversal affects it. Use the vertex choices
at the flexible vertices to get their parities.

At a flexible vertex $`k_v`$ is at least the number of earlier
internal neighbors. Elsewhere it is at worst one short, but now
we can also choose either vertex label. Two distinct translates
of the set of $`k_v+1`$ increments give at least $`k_v+2`$ possible
totals, all of the right parity. The greedy choice still works.

### Unequal edge gaps

There are two ways to vary the edge lists. For the first, keep
unit gaps on $`B`$ and give the edges of $`H`$ positive integer
gaps $`a_e`$. In (24) count each internal edge with multiplicity
$`a_e`$, including when computing degrees for the parity of
$`q_v`$. The conclusion holds, even though the $`a_e`$ copies of
an edge must all get the same sign.

Indeed, use $`a_e x_e`$ in the demand equations. Orient toward
later vertices as before. The increments at $`v`$ now have the
form

```math
\frac{d_G(v)+q_v}{2}-\sum_{e\to v}a_e+2\sum_{e\in J_v}a_e,
```

where $`J_v`$ is any subset of the incoming edges and the degree
counts multiplicities. The initial segments of any ordering of
those edges still give one more choice than the number of earlier
internal neighbors. Use odd vertex gaps as in Theorem 41.

For the second variation use the **unweighted** condition (24).
Let $`r\ge2`$ be an integer. Assume the vertex gaps are odd integers,
every edge gap is congruent to $`1`$ or $`-1`$ modulo $`2r`$, and
there is an order with fewer than $`r`$ earlier neighbors in $`H`$
at each vertex. Then List 1-2 holds. Interchange the two choices
where necessary, so that the increment is always $`1`$ modulo $`2r`$.
Apply the construction with these new initial totals and unit
increments. The $`k_v+1`$ available floors at a vertex are distinct
modulo $`2r`$ since $`k_v<r`$. We can therefore make adjacent
floors distinct modulo $`2r`$, which survives replacing each unit
increment by the actual change.

In particular, **all gaps may be odd integers if $`H`$ is bipartite**
and (24) holds. Take $`r=2`$ and order each component of $`H`$
from a root, parents first in a spanning tree. At the root use its
available residue modulo four. Every nonroot has at least one
incoming edge, so has both residues of the required parity. Use
the two residues on the two parts of that component.

### A limit on the rounding

For any other choice of signs $`\tau`$, let $`c(\tau)`$ be its cut
size. We can rewrite (24) as

```math
\left|\sum_v\tau_v q_v\right|
 \le 2\big(\max c-c(\tau)\big)\qquad(\tau\in\{-1,1\}^V).
```

Indeed (24) gives $`\sum_v\sigma_v q_v=0`$ by taking the full
set. Flip the signs of $`\sigma`$ on $`S`$ to get $`\tau`$.
In particular changing the maximum cut cannot help with (24).

Take $`K_6`$ with the edge $`01`$ deleted. A maximum cut has one
side $`\{0,1,2\}`$ after renaming. The other three vertices can
each exchange places with 2 without reducing the cut size. Thus
(24) forces $`q_2=q_3=q_4=q_5`$. Moreover the switches between
the complementary maximum cuts imply $`q_0+q_1=2q_2`$. At the
two even vertices the singleton bounds give $`|q_i|\le2`$.
Thus zero at every even vertex is impossible. But
$`q=(0,2,1,1,1,1)`$ works. To check the inequality, take the
smaller side to have size $`s\le3`$. Its sum of $`q`$ is $`s`$,
up to an error of one if the cut separates $`0,1`$. The cut
deficit is $`(3-s)^2`$ plus one in that case.

Here is a graph with **no** such $`q`$. Start with a clique on
$`c_1,\ldots,c_4`$ and an independent set $`u_1,\ldots,u_4`$.
Join $`u_i`$ to every clique vertex except $`c_i`$. The cut between
the two sets has size twelve and is maximum. With zero, one or
two clique vertices on the less populated side of the clique, the
clique contributes zero, three or four, and the other edges
contribute at most twelve, nine or eight, respectively.

Moving any one $`c_i`$ across the original cut preserves its size,
so $`q_{c_i}=0`$. Moving two clique vertices and the two independent
vertices with the complementary indices also preserves it. Thus
$`q_{u_i}+q_{u_j}=0`$ for every distinct pair. All four must vanish,
contradicting their odd degrees.

In this example we can leave the demands at all $`u_i`$ unspecified.
In general we may do so at any vertices isolated in $`H`$ with
odd vertex gaps. Check (24) just on subsets of the remaining
vertices. Identify the omitted vertices to a single vertex in the
flow problem, giving it the balancing demand. The cut conditions
follow by taking complements and the parity follows by summing.
After the flow, choose vertex labels at the omitted vertices to
get the correct parities. In the example each clique vertex has
three crossing edges, so $`q_{c_i}=0`$ satisfy all the remaining
inequalities.

## Four vertices of odd degree

**Theorem 47.** Suppose all edge gaps are one and the vertex gaps
are arbitrary positive odd integers. List 1-2 holds if each
component has at most four vertices of odd degree. All offsets
are arbitrary.

The new case has four odd vertices. We can let the rounding in
[Theorem 41][flow] depend on the choices made to avoid ties.
We prepare two assignments of the internal edges. If neither
extends across the cut, their two obstructing sets must have
more internal than crossing edges between their differences.
We arrange for too few internal edges to change sign for this
to happen.

### The two trials

Work on a connected graph with set $`O`$ of four odd vertices.
Use the notation $`B,H,\sigma_v,p_v`$ of Theorem 41 for a maximum
cut. Write $`d_v=d_G(v)`$ and $`b_v`$ for the vertex gap. Put

```math
c(S)=|\delta_B(S)|-|\delta_H(S)|.
```

This is nonnegative and has the parity of $`|O\cap S|`$. It
vanishes exactly when switching $`S`$ preserves maximality.

Take $`w_v=\sigma_v q_v`$ equal to zero off $`O`$, and give it
two signs of each kind on $`O`$. Orient the internal edges toward
the later end in an order, and choose signs $`x_e`$ on them. On
an internal edge directed from $`i`$ to $`j`$ put

```math
t_{j,e}=\sigma_j x_e,\qquad t_{i,e}=-\sigma_j x_e.
```

The demand for the crossing flow at $`i`$ is then
$`w_i+\sum_{e\in H:\,e\ni i}t_{i,e}`$. The total demand is zero
and the parities are right. If the flow fails, some set $`X`$ has
demand exceeding $`|\delta_B(X)|`$. In particular $`w(X)>c(X)`$,
where $`w(X)=\sum_{i\in X}w_i`$. Since $`w(X)\le2`$ and the two
sides have the same parity, we must have

- $`X\cap O`$ equal to the positive pair,
- $`c(X)=0`$, and
- $`t_{i,e}=1`$ at the end $`i\in X`$ of every edge of $`H`$
  leaving $`X`$. Even one minus sign would cost two.

If some pair never occurs as $`X\cap O`$ for a set with
$`c(X)=0`$, use that positive pair and proceed as in Theorem 41.
Otherwise the maximum cuts realize every partition of $`O`$ with
the same side parities as the original one. Indeed the possible
switches on $`O`$ include every pair, the empty set and the full
set. In particular we may use a maximum cut splitting $`O`$
nontrivially. If two odd vertices are nonadjacent, choose the cut
to put such a pair on the same side, still splitting $`O`$.

Choose two odd vertices $`u,v`$ whose signs $`w`$ will be
interchanged, leaving the remaining two with fixed opposite signs.
Try first $`w_u=1,w_v=-1`$, then the reverse. If both flows fail,
let $`X,Y`$ be their respective obstructing sets and put
$`A=X\setminus Y`$, $`D=Y\setminus X`$. Then $`A\cap O=\{u\}`$
and $`D\cap O=\{v\}`$. Counting edges gives

```math
0=c(X)+c(Y)=c(X\cap Y)+c(X\cup Y)+2(e_B(A,D)-e_H(A,D)).
```

The intersection and union each contain an odd number of odd
vertices. Thus $`e_H(A,D)\ge e_B(A,D)+1`$. Every internal edge
between $`A,D`$ must change its $`t`$ at the end in $`A`$ from
$`1`$ to $`-1`$.

In our trials only internal edges at $`u,v`$ can change their
$`t`$ values. At either vertex call a change **adverse** if
$`t`$ is larger in the trial where that vertex has positive $`w`$.
It therefore suffices to have no adverse change. If $`uv\in B`$,
even one adverse edge is allowed since $`e_B(A,D)\ge1`$.

### Choosing comparable signs

Choose a target parity for floors on each side of the cut, even
on one side and odd on the other. Either choice of which side is
even is allowed. For a vertex with $`k`$ earlier internal neighbors
and $`j`$ of those edges high the intended total is

```math
p_i+(d_i+q_i)/2-k+2j+b_i y_i,\qquad 0\le j\le k,
```

where $`y_i=0,1`$ is determined by the target parity. As before
these totals can be used in order to avoid earlier neighbors.
They are realized by the flow if it exists.

Call an odd vertex ready for this $`k`$ if $`y_i=0`$ at
$`q_i=1`$. At $`q_i=-1`$ it then has $`y_i=1`$. Being ready
switches when we reverse the target parities, or when we change
$`k`$ by one. For a ready vertex write the two progressions as
$`C_++2j`$ and $`C_-+2j`$ according to $`q_i`$. Then
$`C_+-C_-=1-b_i\le0`$.

With the same $`k`$ earlier totals forbidden in both trials, we
can choose $`j_+\le j_-`$. Otherwise let $`h`$ be the largest
allowed minus index. The plus indices from zero through $`h`$
and minus indices from $`h+1`$ through $`k`$ are all forbidden.
They give $`k+1`$ distinct totals, impossible. Raise initial
segments of the same ordering of the incoming edges. None of
these edges changes adversely, since
$`w_i=\sigma_i q_i`$ and $`t_{i,e}=\sigma_i x_e`$.

If two odd vertices nonadjacent in $`H`$ can both be ready for
$`k=d_H(i)`$ with the same target parities, take them as $`u,v`$
and put them last. Make identical choices before them and use
the preceding construction at both. This settles that case.

Assume this is impossible. The odd vertices on opposite sides
must require opposite choices of target parities to be ready
for their full internal degrees. Since both sides meet $`O`$,
those on the same side all require the same choice. Hence every
same-side pair is adjacent. By the way we chose the cut, the
four odd vertices form a clique in $`G`$.

### An adjacent pair

Take two odd vertices $`u,v`$ on one side. Choose target parities
making both ready at their full internal degrees. Leave them to
the end, using the same choices everywhere earlier. For either
$`i=u,v`$ set

```math
l_i=d_H(i)-1,\qquad P_i=p_i+(d_i-1)/2-l_i.
```

Consider the following two ways to order the pair. The signs
$`q_u,q_v`$ are opposite, since $`\sigma_u=\sigma_v`$.

1. Put the vertex with $`q=-1`$ first and set $`uv`$ low. Both
   vertex labels are low. The available totals at $`i`$ before
   excluding earlier neighbors are $`P_i+2j`$, $`0\le j\le l_i`$,
   in **both** trials.
2. Put the vertex with $`q=1`$ first and set $`uv`$ high. Both
   vertex labels are high. The totals in both trials are now
   $`P_i+1+b_i+2j`$, $`0\le j\le l_i`$.

In either case $`j`$ counts only high edges to vertices outside
the pair. If one method allows distinct totals for the pair
avoiding the earlier neighbors, use those same totals and earlier
edge choices in both trials. On $`uv`$ we have $`t_{i,uv}=-w_i`$
in either method. So there is no adverse change.

Each progression at $`i`$ has at least one survivor after excluding
its $`l_i`$ earlier neighbors. Failure of both methods forces just
one survivor per progression. Thus the same $`l_i`$ forbidden
totals must occur in both progressions. If $`l_i>0`$, the shift
$`1+b_i`$ must be two, so $`b_i=1`$.

### Finishing across the cut

Change the trials. Keep $`u`$ from the pair and take a new $`v`$
from the opposite side. Reverse the target parities, making the
new $`v`$ ready at its full internal degree. We can start afresh
with the two other odd vertices given fixed opposite signs.

If $`d_H(u)=1`$, put $`u,v`$ last. Choose at $`v`$ with no
adverse change and make any greedy choice at $`u`$. Only its
one internal edge can change adversely, and $`uv\in B`$.

Otherwise $`b_u=1`$. Put $`u`$ immediately before its former
partner, with the new $`v`$ last and everyone else earlier. Now
$`u`$ is ready since its number of earlier internal neighbors
has dropped by one and the target parity has switched. Its two
progressions coincide. Use identical incoming edge choices and
the same total in both trials. This lets its former partner make
identical choices too. At the new $`v`$ use comparable signs as
before. There is no adverse change, completing the proof.
$`\square`$

## Three colors and four residues

**Theorem 42.** Suppose $`G`$ is 3-colorable and all gaps are
odd integers in a common unit. There is a choice of labels for
which the floors of adjacent totals, in that unit, differ modulo
four. In particular List 1-2 holds, with arbitrary real offsets.

*Proof.* Among proper 3-colorings, choose one with a largest
possible first color class $`U`$. Every vertex outside $`U`$ has
a neighbor in $`U`$, since otherwise it could move there. Put
$`H=G-U`$, which is bipartite. We aim to make the floors odd
on $`U`$ and even on $`H`$. For each $`v`$ of $`H`$, reserve one
edge to $`U`$. These edges are distinct.

Work modulo four. Order the choices at each slot so that the
second adds one modulo four to the first. Since the changes
are integers, taking floors affects just the starting totals.

Take a spanning tree in each component of $`H`$ and root it at
a leaf, using the sole vertex for a singleton. Fix all edge
labels except the tree edges and the reserved edges.

At a root $`r`$, its vertex and reserved edge together allow
three consecutive residues. Changing its one tree edge translates
that set by one. The two sets have two consecutive residues in
common, including an even one. Thus we can prescribe an even
residue at $`r`$ now, before deciding the tree edge. This also
works at an isolated root. Prescribe residues $`0,2`$ alternately
on the two parts of the component to agree with that choice.

Work from the leaves toward the root. At each nonroot we have
three undecided slots, its vertex, its reserved edge and the
edge to its parent. They allow all four residues, so attain the
prescribed one. At the root use the choice ensured above. Now
each vertex of $`U`$ can use its own label to make its floor odd.
This settles all edges. $`\square`$

Only the vertex, tree and reserved slots need odd gaps. All
other labels may be fixed arbitrarily before the argument starts.
In particular, if the graph has such a set $`U`$ with an odd-gap
edge into it from every outside vertex, it suffices that the
odd-gap edges connect each component of $`H`$ and that the vertex
gaps are odd.

There is some extra freedom even on the slots used in the proof.
At a vertex of $`H`$ one of the two gaps at its own label and
reserved edge may be two modulo four. In this case those two
slots already give all four residues. Away from the root, any
parent edge whose gap is nonzero modulo four takes a set of
three possible residues to all four by allowing both choices.
Thus only the tree edge incident to the root needs an odd gap.

### Three residues

**Theorem 44.** Let $`G`$ be a connected 3-colorable graph. Suppose
all vertex gaps and the gaps on a spanning tree are integers prime
to three, in a common unit. Then we can make adjacent floors
distinct modulo three. Fix the other edge labels arbitrarily.

*Proof.* Take the two choices at each slot in the order that adds
one modulo three. For a nonsingleton tree choose a leaf as root.
At that vertex, either choice on its sole tree edge allows a common
residue by adjusting the vertex label. Translate a proper 3-coloring
modulo three to give the root this residue. Work from the leaves
toward the root. At every nonroot the vertex and parent edge
together give all three residues. The root can finish as planned.
A singleton needs no comparisons. $`\square`$

In particular, on a 3-colorable graph we may take arbitrary gaps
from $`\{a,2a\}`$ at vertices and edges, for any fixed $`a>0`$.

If the available edges with gaps prime to three contain a spanning
tree and one additional edge, we can **prescribe all residues**
modulo three, with no colorability hypothesis. Keep a spanning
unicyclic subgraph. First prescribe the vertices off its cycle as
above. At each cycle vertex the vertex label allows two residues,
so there is only one forbidden value among $`0,1,2`$ for the sum
of the two incident cycle bits.

Where the forbidden value is one, require the two bits to agree.
At the remaining vertices we can make the bits differ. If the
number of these remaining vertices is odd, make just one of them
an agreement instead, setting the two bits there to the allowed
common value. The number of changes around the cycle is even, so
this prescription is consistent.

This also works if the graph of available edges has several
components, provided every component contains a cycle. For
proper coloring, one tree component is allowed too, by using
the common translation there.

## Prescribing residues

**Theorem 43.** Let $`k\ge3`$ be an integer. Suppose every vertex
gap and the gaps on some spanning subgraph $`J`$ are integers
congruent to $`1`$ or $`-1`$ modulo $`k`$, in a common unit. If
$`\delta(J)\ge4k-8`$, we can prescribe the floors of all totals
modulo $`k`$ arbitrarily. Thus List 1-2 holds for these lists on
every $`k`$-colorable graph satisfying the hypotheses.

For example, take a 4-colorable graph with odd vertex gaps and
at least eight odd-gap edges at each vertex. We may fix all the
other edges arbitrarily. The result also applies with three
colors if each vertex gap and at least four incident edge gaps
are integers prime to three.

The proof adapts the alternating paths of Addario-Berry, Dalal,
McDiarmid, Reed and Thomason [14, Lemma 2.3 and Theorem 2.2].
Here we use the spacing of the allowed degree intervals.

### Two consecutive degrees

**Lemma.** At each vertex $`v`$ of a simple graph prescribe a
residue $`r_v`$ modulo $`k_v\ge3`$. If $`d(v)\ge4k_v-8`$ everywhere,
there is a spanning subgraph $`F`$ with

```math
d_F(v)\equiv r_v\ \text{or}\ r_v+1\pmod{k_v}
```

at every vertex.

This implies Theorem 43. On the slots in use, interchange labels
as needed so the change is one modulo $`k`$. Subtract the initial
floor from the desired residue at each vertex and take $`r_v`$ to
be one less than the difference. Apply the lemma on $`J`$ with
$`k_v=k`$. Change the edges of $`F`$ and use the vertex label for
the last unit if needed.

*Proof of the lemma.* At a vertex abbreviate $`d(v),k_v`$ to
$`d,k`$. Let $`l`$ be the largest integer at most $`d/2`$ with the
prescribed residue. Allow the interval $`[l,l+1]`$. If it does not
contain $`d/2`$, also allow $`[l+k,l+k+1]`$. In this second case

```math
l+1\ge k-2,\qquad d-(l+k)\ge k-2.
```

Indeed $`l\ge\lfloor d/2\rfloor-k+1`$ and
$`l\le\lceil d/2\rceil-2`$. All intervals are within $`[0,d]`$.

Choose one interval $`[a_v,b_v]`$ at each vertex and a subgraph
$`F`$ with $`d_F(v)\le b_v`$ to minimize the total deficiency

```math
\sum_v\max(0,a_v-d_F(v)).
```

Suppose this minimum is positive. Starting at deficient vertices,
follow paths alternately outside and inside $`F`$. Let $`A,B`$ be
the sets reached at even and odd lengths, including length zero.
Switching a path exchanges its selected and unselected edges.
An even endpoint must have degree at most $`a_v`$ in $`F`$, and
an odd endpoint must have degree $`b_v`$. Otherwise switching
improves the minimum. Thus the two sets are disjoint.

All unselected edges from $`A`$ go to $`B`$ and all selected edges
from $`B`$ go to $`A`$. Indeed, extend the reaching path by that
edge. If this revisits a vertex of the wrong parity, switch the
whole path including the closing edge. At the revisited vertex
the net change is $`+1`$ for an even first visit, $`-1`$ for an
odd first visit, or $`+2`$ if it was the deficient start. All
respect the upper bounds and the deficiency decreases.

Write $`d_S(v)`$ for the number of neighbors in $`S`$ in the
original graph. Counting the selected edges between $`A,B`$ gives

```math
\sum_{v\in A}(a_v-d_{V\setminus B}(v))>\sum_{v\in B} b_v.
```

### Bounding the two sides

For $`v\in A`$ put $`t=d_{V\setminus B}(v)`$. We claim
$`a_v-t\le d_B(v)/2`$. This holds if $`a_v\le d/2`$.
Otherwise the upper interval was chosen. Switch an even path
to make $`v`$ deficient while keeping the same minimum. The path
only changes edges between $`A,B`$. If $`t\le a_v-k+1`$, move
to the lower interval, deleting selected edges to $`B`$ as needed
to meet its upper bound. Each neighbor affected falls from its
upper to its lower bound. The deficiency at $`v`$ decreases, a
contradiction. Thus

```math
a_v-t\le k-2\le d-a_v,
```

which gives the claim.

For $`v\in B`$ we claim $`b_v\ge d_A(v)/2`$. Otherwise $`b_v<d/2`$
and the lower interval was chosen. There are at least
$`b_v+1\ge k-1`$ unselected edges from $`v`$ to $`A`$. Take an odd
path reaching $`v`$. Switch just the even prefix to make its
penultimate vertex deficient. Now select $`k-1`$ of those edges,
including the last edge of the path. At $`v`$ we reach the bottom
of the upper interval. All affected vertices of $`A`$ had room for
one more edge and at least one was deficient. Again the minimum
decreases.

The two claims bound the left side of the strict inequality above
by half the number of edges between $`A,B`$ and the right side
from below by the same quantity. This contradiction proves the
lemma. $`\square`$

[flow]: #independent-changes-from-a-flow
[four-odd]: #four-vertices-of-odd-degree
