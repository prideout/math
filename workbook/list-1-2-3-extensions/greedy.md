# Bipartite graphs and the greedy construction

- [Overview](#overview)
- [All bipartite graphs](#all-bipartite-graphs)
- [Allowing edges on the active side](#allowing-edges-on-the-active-side)
- [Where the greedy construction can stop](#where-the-greedy-construction-can-stop)
- [Ties among largest offers](#ties-among-largest-offers)
- [Computational checks](#computational-checks)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation. Numbers in brackets refer to the [references](references.md).

We prove the arbitrary-gap conjecture for **[all bipartite
graphs][bipartite]**, even if the vertex labels on one side are fixed. The
proof uses a lexicographic maximum and one spare edge. There is a
polynomial-time algorithm. It also allows [further changes][margin] on the
fixed side, giving a way to remove an independent set.

We can [allow edges on the active side][active] at a cost of one extra choice
or spare per earlier neighbor.

For general graphs a [greedy construction][greedy] reduces the problem to
breaking ties between equally large offers. Random searches always found a
[good way to break them][ties], though not by the rule of Deng and Qiu.

## All bipartite graphs

**Theorem 40.** Let $`G`$ be a finite simple bipartite graph with parts
$`C,N`$. Fix arbitrary real labels on the vertices of $`N`$. Give
each vertex of $`C`$ and each edge two distinct real choices. We can
distinguish the totals at the ends of every edge.

In particular, the List 1-2 Conjecture holds on all bipartite graphs.
We can fix either part, choosing any one label at each vertex there.

### Keeping a spare edge

Write $`s_v`$ for the total at $`v`$. Call the two choices at each
slot low and high in the usual order on the reals. Require each
$`v\in C`$ to be in one of two states.

1. Its vertex label and all its incident edge labels are low.
2. Its vertex label is high. It beats the other endpoint of every
   high edge, and it has a **spare edge** $`vw`$, meaning the edge
   label is low and $`s_v>s_w`$.

We can start with everyone in state 1. Among assignments satisfying
the requirement, maximize the list of totals on $`C`$, sorted in
nonincreasing order, lexicographically.

Suppose $`vu`$ is tied, with $`v\in C`$. In state 1 raise the
vertex label at $`v`$. This breaks the tie, making $`vu`$ a spare
edge. Nothing else changes on $`C`$, contradicting maximality.

In state 2 the tied edge $`vu`$ must be low. Raise a spare
edge $`vw`$ by its gap $`a>0`$. Since $`w\ne u`$, the new total
$`s_v+a`$ still beats $`s_w+a`$ and now beats $`s_u`$. Thus $`vu`$
is a new spare edge, and $`v`$ still beats its neighbors along all
high edges.

### Repairing the other vertices

The only total that increased on $`N`$ is the one at $`w`$. Reset
every other vertex of $`C`$ whose state was spoiled to state 1,
lowering its vertex label and all its high edge labels. This
operation can only lower totals on $`N`$, so all the states are
now valid. Crucially, resetting one vertex in $`C`$ cannot change
the total at another.

Each reset vertex $`x`$ had old total at most $`s_w+a`$. Otherwise
it would still beat $`w`$ and nothing could have spoiled its state.
But

```math
s_w+a<s_v+a.
```

Thus the new total at $`v`$ exceeds **every** old total we lowered.
All larger totals on $`C`$ are unchanged and the multiplicity of
$`s_v+a`$ has gone up. This is a lexicographic improvement, a
contradiction. $`\square`$

The proof also gives a finite algorithm. Start in state 1 and use
either improvement at any tie, doing all required resets before
looking for the next tie. The sorted list strictly increases at
each step and has only finitely many possible values.

### Avoiding all low labels

In either state each vertex of $`C`$ has at least one low label
among its vertex and incident edges. Negating every list, including
the fixed labels, and negating back at the end gives the same
conclusion with **high** in place of low. In particular this solves
the [auxiliary problem of Theorem 11][split] with its extra
requirement. The argument does not give a squarefree coefficient.

### A margin on the fixed side

For each $`v\in C`$ let $`d_v`$ be the smallest gap among its
vertex and edge lists. At the lexicographic maximum we have

```math
s_v>s_u\quad\text{or}\quad s_v+d_v\le s_u
\qquad(vu\in E,\ v\in C).
```

Indeed, when $`s_v\le s_u`$, let $`a`$ be the gap at the vertex
in state 1 or at a spare edge in state 2. If $`s_v+a>s_u`$,
exactly the same improvement works. This uses the maximum over
all admissible assignments. Stopping as soon as there are no ties
need not give the margin.

Consequently we can lower the fixed contribution at each $`u\in N`$
by any amount less than every $`d_v`$ at its neighbors. None of
the comparisons is lost.

**Corollary.** In an arbitrary graph let $`C`$ be independent and
put $`H=G-C`$. Suppose we can solve List 1-2 on $`H`$ for the given
gaps and arbitrary vertex offsets. It suffices that for every edge
$`vu`$ from $`C`$ to $`H`$,

```math
b_u+\sum_{e\in E(H):\,e\ni u}a_e < d_v,
```

where $`b_u`$ is the vertex gap and $`a_e`$ is an edge gap.

*Proof.* Temporarily use all high labels on $`H`$. Apply the
bipartite theorem to the crossing edges, with the contributions
from $`H`$ fixed. Keep the resulting choices on $`C`$ and the
crossing edges. Now solve on $`H`$ with those edge contributions
as offsets. The displayed bound keeps every crossing comparison
strict. $`\square`$

In particular we may successively remove independent sets whenever
the inequality holds in the remaining graph, stopping for instance
at a bipartite graph.

### A polynomial-time algorithm

We can get the margin without searching for a lexicographic maximum.
Start with all choices low. For each unprocessed $`v\in C`$, find
the largest total $`t_v`$ it can achieve in either state by changing
only its own label and incident edges. In this calculation ignore
the state requirements at other vertices.

State 1 needs no search. For state 2 try each possible spare edge
$`vu`$ in turn. Leave that edge low and start everything else at
$`v`$ high. Repeatedly lower a high edge on which $`v`$ fails to
beat the other endpoint. This deletion is forced. Keeping the edge
high while lowering other labels at $`v`$ cannot help on it. Once
all high edges pass, check the spare edge. If it fails there is no
solution with that spare. Otherwise we have the largest total for
that spare. This takes polynomially many additions and comparisons.

Choose a vertex with largest $`t_v`$, make the corresponding choices
permanent and repeat. The totals chosen are nonincreasing, since
each change on $`N`$ is an increase and can only restrict the
options at unprocessed vertices.

When we choose $`v`$, the margin holds at every incident edge by
the same one-vertex improvement as before. Any later increase on
$`N`$ leaves the changed total strictly below the total just chosen,
by the high-edge requirement. Hence it stays below every earlier
chosen total as well. This preserves all earlier wins and margins.

Both proofs work even if raising $`vu`$ adds $`a>0`$ at $`v\in C`$
and any amount in $`[0,a]`$ at $`u\in N`$. More generally each total
on $`N`$ can be a function of its own incident choices whose
increase on each such change belongs to that interval. The deletion
step uses only that the graph is simple, so no other choice at
$`v`$ changes the total at $`u`$. $`\square`$

## Allowing edges on the active side

Suppose $`N`$ is independent and put $`C=V\setminus N`$. Fix the
vertex labels on $`N`$ and the edge labels inside $`C`$ arbitrarily.
Keep two real choices on each crossing edge and a finite list of
$`l_v`$ distinct real choices at each $`v\in C`$. Again call a low
crossing edge $`vw`$ a spare at $`v`$ if $`s_v>s_w`$.

**Theorem 45.** Order $`C`$ and write $`k_v`$ for the number of
earlier neighbors of $`v`$ in $`C`$. It suffices that

```math
l_v+g_v\ge k_v+2
```

at every $`v\in C`$, where $`g_v`$ is the minimum number of spares
at $`v`$ when its own label and all its crossing edges are low.
Compute this minimum with all other crossing edges high.

Thus if the active side induces a $`k`$-degenerate graph we can
take $`k+2`$ choices at each active vertex, with no condition on
gaps. With the original two choices, the test asks for at least
$`k_v`$ guaranteed spares. Either test can be applied after choosing
the fixed labels to help with the inequalities.

*Proof.* Rank vertices of $`C`$ by total, with a larger total higher,
breaking ties in favor of the earlier vertex. At $`v`$ count

- $`r_v`$, the number of larger choices of its own label plus the
  number of spares, and
- $`h_v`$, the number of earlier neighbors with at least its total.

Require every high crossing edge to be won by its active endpoint
and require $`r_v\ge h_v+1`$. Taking all free labels low works. In
fact we can reset a vertex to these low choices regardless of the
other choices. Maximize lexicographically the decreasing list of
ranks, using the pairs of total and priority.

At a tie on a crossing edge, take its active endpoint $`v`$. At a
tie inside $`C`$, take the later endpoint $`v`$. Either increase
its vertex label to the next choice or raise a spare. This costs
one unit of $`r_v`$. In the first kind of tie we gain a new spare,
since the tied edge was low. In the second kind we lose at least
one from $`h_v`$. Any raised spare is still won, since both totals
increased equally.

Reset every other active vertex ranked below the **new** pair at
$`v`$, using their ranks from before the change. The resets can
only lower passive totals, so they preserve the new conditions at
$`v`$. For each vertex ranked above the new pair, $`h`$ cannot
increase. Indeed $`v`$ can only newly count against a vertex that
it now outranks. The only passive total that could have gone up
is at the other end of a raised spare. That total is strictly
below the new total at $`v`$, hence below every retained total.
So the retained vertices keep their wins and spares.

This is a lexicographic improvement, proving the theorem. The
priority rule matters when a reset vertex had exactly the new
total at $`v`$. $`\square`$

### Computing the offers

We may also forbid a finite set $`F_v`$ of totals at $`v`$. Add
$`|F_v|`$ to the right hand side of the hypothesis and count in
$`h_v`$ each member of $`F_v`$ at least as large as $`s_v`$.
Hitting a forbidden total gives the same improvement as tying an
earlier neighbor.

Here is a polynomial algorithm with a weaker hypothesis. As before,
start low, and for each unprocessed vertex find the largest total
it can offer subject to winning its high crossing edges and having
$`r_v\ge h_v+1`$. In computing $`h_v`$ count the forbidden totals
but only the **processed** earlier neighbors. Choose the highest
ranked offer, make those choices permanent and repeat.

It suffices that at each vertex some offer exists even when all
other crossing edges are high and we charge for all $`k_v`$ earlier
neighbors and all forbidden totals, regardless of value. In fact
it suffices to get through the algorithm without running out of
offers at any vertex.

To find the maximum at $`v`$, let $`q_w`$ be the present total of
each passive neighbor $`w`$, and $`a_w`$ the gap on $`vw`$. An
offer of $`t`$ can raise edges only in

```math
D(t)=\{vw:q_w+a_w<t\}.
```

If it raises $`j`$ of these, we can instead take the $`j`$ largest
gaps in $`D(t)`$, keeping its vertex choice. The total can only
increase. All raised edges are still won and $`h_v`$ cannot
increase. The number of spares was $`|\{w:q_w<t\}|-j`$ and cannot
decrease. So try each initial segment in order of increasing
$`q_w+a_w`$, each number of largest gaps in that segment and each
vertex choice. Check each resulting offer at its actual total.

The ranks chosen decrease, since passive totals can only rise
and processing another vertex can only add charges. Thus any
tie with a processed neighbor must be with an earlier one. Such
a tie, a forbidden total or a crossing tie would allow a larger
offer by the one-vertex change in the proof. Subsequent increases
at passive vertices leave their new totals strictly below the
offer responsible, preserving all earlier comparisons.

## Where the greedy construction can stop

Here is an attempt to run the algorithm on an arbitrary graph.
The obstruction can be traced back to **exact ties for the maximum**
at earlier steps. The question is whether we can always choose
among those maxima so as to finish.

### The rule

Start all labels low. Finishing a vertex fixes its own label and
all edges to unfinished neighbors. At an unfinished vertex $`v`$
write $`p_v`$ for its current total and $`h_v`$ for the smallest
total of a finished neighbor, or $`+\infty`$ if there is none.
Maintain $`p_v<h_v`$. Write $`b_v`$ for the vertex gap and
$`a_{vw}`$ for an edge gap.

An offer at $`v`$ is either $`p_v`$ itself, changing nothing, or

```math
T=p_v+b_v+\sum_{w\in W}a_{vw}<h_v,
```

raising the vertex label and the edges to a set $`W`$ of unfinished
neighbors. In the latter case require

```math
p_w+a_{vw}<\min(T,h_w)\quad(w\in W)
```

and a spare unfinished neighbor $`u\notin W`$ with $`p_u<T`$.

Take a largest offer, preferring one that changes nothing. If two
adjacent unfinished vertices already have this total, stop with
a failure. Otherwise finish the chosen vertex. This maintains
the strict bounds, since every other current total is at most the
largest offer, and any equality gets priority over a raise. If the
process finishes, the assignment is proper.

### A necessary condition for failure

**Lemma.** Suppose the process gets stuck at $`p_v=p_u=t`$ on
an edge $`vu`$. For each endpoint, say $`v`$, some earlier step
finished a neighbor at exactly $`t+b_v`$. At that step $`v`$
also had a largest offer, with $`u`$ as spare neighbor.

*Proof.* With $`h_v>t+b_v`$ we could simply raise the vertex label
now. So look back to the first step that finished a neighbor $`x`$
of $`v`$ at a total at most $`t+b_v`$. Just before that step
$`h_v>t+b_v`$. At $`v`$, offer to raise its own label and every
edge to a currently unfinished neighbor that will be raised by the
time of failure, including $`vx`$ if appropriate. This gives exactly
$`t+b_v`$, with $`p_u\le t`$.

To check the offer, the successive largest offers are nonincreasing.
Indeed, if finishing $`z`$ allowed a larger offer at a neighbor,
we could have made it beforehand, including the edge to $`z`$ if
it was raised. In that case the old total at $`z`$ plus the edge
gap was strictly below its finishing total, which itself respected
its old upper bound. If the larger offer changed nothing, it would
already contradict the bounds just maintained. For a nonneighbor
the options can only shrink.

Thus each edge $`vw`$ proposed for a raise was eventually raised
by a vertex $`w`$ finishing at most at $`t+b_v`$. Its total before
the step at $`x`$, plus $`a_{vw}`$, is strictly below its finishing
total since it also raised its vertex label. This checks both bounds
at $`w`$. Hence $`v`$ could indeed have offered $`t+b_v`$ then.
Maximality gives equality at $`x`$. $`\square`$

### A choice that matters

On $`K_4`$ with vertices $`0,1,2,3`$, take initial totals
$`(1,1,1,0)`$ and all gaps one. Finish vertex 2 at 4, raising the
edges to 1 and 3. The remaining totals at $`0,1,3`$ are $`1,2,1`$.
The largest offer is 3. If we take it at vertex 3, raising the edge
to 0, the remaining pair gets stuck at 2. Instead finish vertex 1
at 3 by raising only its vertex label. Now finish vertex 0 at 2
and vertex 3 at 1.

### Maximizing the final totals can still leave a tie

Consider a direct extension of the [spare edge rule][bipartite].
Require that on every high edge one endpoint strictly beats the
other and has its vertex label high. Require also that each vertex
with high label beats some neighbor on a low edge. Maximize the
list of **all** totals sorted in nonincreasing order.

On the same $`K_4`$ this maximum is $`(4,3,3,0)`$. Indeed, raise the
three vertex labels with initial total one and the two edges from
one of those vertices to the other two. The remaining vertex is a
spare neighbor for all three.

To see optimality, a high vertex has at most two high edges. A
vertex with low label cannot attain the maximum on a high edge.
Thus four is the largest possible total, and attaining it needs
two high edges and a lower neighbor on the third. Two vertices
at four could use neither kind of edge between them.

With one four, consider two threes. The vertex starting at zero
cannot be one of them. It would need two high edges and a spare,
or three high edges, and the edge to the other three can serve
none of these purposes. The two threes must both have high vertex
labels, since only one neighbor can beat them and they need two
increments apiece. Their spare edges must go to the vertex starting
at zero. Their high edges therefore both go to the four. This
leaves no high edge at the last vertex, which also has no lower
neighbor. Its total is zero.

The proper solution above gives $`(4,3,2,1)`$ and meets both rules.
So even perfect optimization of this objective can exclude all
proper solutions.

## Ties among largest offers

The [greedy construction][greedy] can be loosened so that it stops only
at two adjacent vertices that can no longer raise anything. In random
searches some choice among equal offers always avoided even one such
pair. The tie rule that Deng and Qiu [7] use for a common gap does not
carry over to arbitrary gaps.

### Offers that keep the vertex label low

Keep the notation of the greedy construction. An offer at an
unfinished vertex $`v`$ is now any

```math
T=p_v+\varepsilon b_v+\sum_{w\in W}a_{vw}<h_v,
\qquad\varepsilon\in\{0,1\},
```

where $`W`$ is a set of unfinished neighbors with

```math
p_w+a_{vw}<\min(T,h_w)\quad(w\in W).
```

There is no spare neighbor, and the vertex label may stay low even
when $`W`$ is nonempty. With $`\varepsilon=0`$ and $`W=\varnothing`$
the offer is $`p_v`$ itself.

Let $`T`$ be the largest offer. Every current total is an offer, so
$`p_u\le T`$ at every unfinished $`u`$. Call $`u`$ *level* if
$`p_u=T`$. If two level vertices are adjacent, stop with a failure.
If some vertex is level, finish one of them unchanged. Otherwise
finish any vertex at an offer equal to $`T`$, raising its vertex
label if $`\varepsilon=1`$ and its edges to $`W`$.

This keeps $`p_u<h_u`$. For $`w\in W`$ it is the displayed condition.
Every other unfinished neighbor $`x`$ of the finished vertex has
$`p_x\le T`$, and $`p_x=T`$ is impossible. Either no vertex is level,
or the finished vertex was level and its neighbor $`x`$ is not. Each
vertex therefore finishes strictly below every neighbor finished
earlier, and a complete run gives a proper assignment.

Call an unfinished vertex $`v`$ *pinned* if $`p_v+b_v\ge h_v`$.

**Lemma.** If the process stops at an edge $`uv`$, then $`u`$ and
$`v`$ are both pinned and have the same total.

*Proof.* Both are level. If $`p_v+b_v<h_v`$, raising only the vertex
label at $`v`$ is an offer above $`T`$. $`\square`$

No vertex is pinned at the start. So it suffices to choose among the
largest offers so that two pinned unfinished vertices are never
adjacent. Call such a run *careful*.

**Experimental check.** A depth-first search over the choices among
largest offers found a careful run in every random instance with
integer data. Each edge was present with probability 1, 3/4 or 1/2.
One uniformly random choice at each tie got stuck in a small fraction
of the instances, so the choice matters.

| vertices | offsets | gaps | instances | random choice stuck |
|---|---|---|---|---|
| 5 | 0–2 | 1–2 | 15,000,000 | 80,383 |
| 6 | 0–3 | 1–3 | 8,000,000 | 12,935 |
| 7 | 0–4 | 1–4 | 2,400,000 | 1,464 |
| 8 | 0–3 | 1–3 | 600,000 | 1,828 |

Integer data are the hard case, since a stop needs an exact equality
between two totals. Separate exploratory searches of about $`10^8`$
instances on at most seven vertices also found a finishing run every
time.

**Question.** Does every instance have a careful run? A positive
answer would prove the List 1-2 Conjecture, and so would the weaker
statement that some run finishes.

A careful run cannot be built one step at a time from an arbitrary
state. Take a triangle $`012`$ with a pendant vertex $`3`$ at $`0`$.
Let the current totals be $`p=(2,1,0,1)`$ and the vertex gaps
$`b=(2,1,2,1)`$. Let $`a_{01}=a_{12}=a_{03}=2`$ and $`a_{02}=1`$.
A finished vertex outside gives $`h_0=h_1=3`$, while
$`h_2=h_3=+\infty`$. Only vertex $`0`$ is pinned. The largest offer is
2, and vertex $`0`$ is level, so it must finish unchanged. Then
$`h_1=h_2=h_3=2`$, and the adjacent vertices $`1`$ and $`2`$ are both
pinned. The run still finishes, with $`1`$ and $`3`$ at 1 and then
$`2`$ at 0. So an inductive proof needs an invariant that also
restricts which states arise.

In exploratory searches, restricting the choice to moves that leave
the fewest pinned vertices still always allowed a finishing run. But
not every such move works.

### The tie rule of Deng and Qiu

For a common gap, [Theorem 66][one-fixed] follows Deng and Qiu. At each
color it takes an independent set maximizing the number of offers
already missed. Here is the analogue in the descending process. A
vertex *misses* a level $`T`$ if it had an offer equal to $`T`$ while
$`T`$ was the largest offer, and was still unfinished when the largest
offer dropped below $`T`$. Only finish a vertex that lies in some
independent set of the vertices offering $`T`$ that contains every
level vertex and maximizes the total number of misses.

**Example.** Take $`K_7`$ on $`0,\ldots,6`$ without the edges $`02`$,
$`25`$ and $`34`$. The edges $`05`$, $`12`$, $`13`$ and $`24`$ have
gap 1 and all other edges gap 2. The vertex gaps are
$`b=(1,2,1,1,2,1,1)`$, and the totals with every label low are
$`(2,1,0,2,1,2,0)`$. Every run following the rule gets stuck.

Vertices $`1`$ and $`6`$ can each reach 13 by raising everything, and
the rule allows either. Say $`1`$ finishes at 13. Then $`6`$ is the
only vertex that has missed a level, so it must take 12 before its
neighbors. It reaches 12 only with its vertex label low and its edges
to $`0,2,3,4,5`$ raised. Now the totals at $`0,2,3,4,5`$ are
$`6,3,5,5,6`$, all with bound 12, and the largest offer is 11.

The vertices offering 11 are $`0,3,4,5`$, and each has missed 12.
Since $`34`$ is the only nonedge among them, the rule finishes $`3`$ and
$`4`$. Vertex $`3`$ reaches 11 only with its vertex label low and its
edges to $`0,2,5`$ raised. Vertex $`4`$ reaches 11 only with its
vertex label high and its edges to $`0,5`$ raised. Afterwards $`0`$
and $`5`$ both have total 10 and bound 11. Their vertex gaps are 1,
and the edge $`05`$ has gap 1, so both are pinned and the process
stops. If $`6`$ finishes first, then $`1`$ takes 12 and the same thing
happens at 11.

Another run succeeds. Finish $`1`$ at 13 by raising everything, and
$`0`$ at 12 by raising its vertex label and its edges to $`3,4,5,6`$.
Then finish $`3`$ at 11 by raising only its edges to $`2,5,6`$, and
$`4`$ at 11 by raising its vertex label and its edges to $`5,6`$.
Finally $`5`$, $`6`$ and $`2`$ finish at 10, 9 and 4 by raising their
vertex labels. The totals are $`(12,13,4,11,11,10,9)`$.

With a common gap each finished neighbor pays exactly one unit. Then
the misses of a vertex measure both what it is owed and what it can
absorb. Here vertices $`3`$ and $`4`$ have one miss each. But they
reach 11 only by raising three and two edges, and both raise the edges
to $`0`$ and $`5`$.

In random searches on seven vertices the rule failed about once in
$`2\times10^7`$ instances. In separate exploratory searches of about
$`1.7\times10^7`$ instances each, it never failed when all edges have
one gap, nor when each vertex gap is at least every incident edge gap,
nor when it is at most every incident edge gap. It did fail with one
common vertex gap and arbitrary edge gaps.

## Computational checks

The experimental checks in [ties among largest offers][ties] use
[`check_greedy_ties.cpp`][check-ties]. It checks the seven-vertex example and
repeats the random searches in the table. From the repo root run

```sh
mkdir -p build
clang++ -std=c++20 -O2 scripts/0003/check_greedy_ties.cpp \
    -o build/check_greedy_ties
build/check_greedy_ties example
build/check_greedy_ties random 5 2 2 15000000 11
build/check_greedy_ties random 6 3 3 8000000 14
for seed in 21 22 23 24; do
    build/check_greedy_ties random 7 4 4 600000 $seed
done
for seed in 31 32 33 34; do
    build/check_greedy_ties random 8 3 3 150000 $seed
done
```

[one-fixed]: common-gap.md#one-fixed-label-for-a-common-gap
[bipartite]: #all-bipartite-graphs
[active]: #allowing-edges-on-the-active-side
[greedy]: #where-the-greedy-construction-can-stop
[ties]: #ties-among-largest-offers
[margin]: #a-margin-on-the-fixed-side
[split]: bipartite-gaps.md#separating-two-kinds-of-edge-gaps
[check-ties]: ../../scripts/0003/check_greedy_ties.cpp
