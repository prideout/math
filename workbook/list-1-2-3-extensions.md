# Beyond List 1-2-3

- [Where to start](#where-to-start)
- [The affine forms lemma](#the-affine-forms-lemma)
- [Weak weightings](#weak-weightings)
- [Strong weightings](#strong-weightings)
- [Weak weightings with offsets](#weak-weightings-with-offsets)
- [What changes with negative labels](#what-changes-with-negative-labels)
- [Two weights without twins](#two-weights-without-twins)
- [Two weights with small intersections](#two-weights-with-small-intersections)
- [The List 1-2 Conjecture](#the-list-1-2-conjecture)
- [Short relations between gaps][gap-relations]
- [One fixed label for a common gap][one-fixed]
- [Avoiding a different extreme at each vertex][extremes]
- [Adding an independent set to a common gap][independent-gap]
- [All bipartite graphs][bipartite]
- [Allowing edges on the active side][active]
- [Where the greedy construction can stop][greedy]
- [Ties among largest offers][ties]
- [Moving a missing total][missing]
- [Two offset vectors][two-offsets]
- [Decreasing the old contributions][decreasing]
- [Unavoidable totals on a clique][unavoidable]
- [Choosing the new edges first][edges-first]
- [Attaching cliques with arbitrary gaps][attach-cliques]
- [Attaching small graphs][attach-small]
- [Separate targets on trees and cycles][attach-trees]
- [One cycle with trees attached][attach-one-cycle]
- [Two forbidden differences on a tree][two-differences]
- [A density bound for List 1-2](#a-density-bound-for-list-1-2)
- [Reducing to the 3-core](#reducing-to-the-3-core)
- [Five independent cycles](#five-independent-cycles)
- [Ten independent cycles](#ten-independent-cycles)
- [A cut criterion for arbitrary lists](#a-cut-criterion-for-arbitrary-lists)
- [A parity question about orientations](#a-parity-question-about-orientations)
- [An interpolation test](#an-interpolation-test)
- [Using the edges of a maximum cut](#using-the-edges-of-a-maximum-cut)
- [Independent changes from a flow][flow]
- [Four vertices of odd degree][four-odd]
- [Three colors and four residues](#three-colors-and-four-residues)
- [Prescribing residues](#prescribing-residues)
- [Complete multipartite graphs](#complete-multipartite-graphs)
- [Choosing all remaining labels at a vertex][signed-orders]
- [Orders on the totals of a bipartite graph][orders]
- [Adding pairs of vertices](#adding-pairs-of-vertices)
- [Separating two kinds of edge gaps][split]
- [Small vertex gaps](#small-vertex-gaps)
- [Cliques on one side of a cut][cut-cliques]
- [Assigning comparisons to binary digits][digits]
- [Keeping the first bit fixed][fixed-bit]
- [Multiplying before taking coefficients][shift]
- [Induced trees in 4-regular graphs][trees4]
- [Maximum degree four][four]
- [Three earlier neighbors][three]
- [Possible ties at an edge][possible]
- [Degree two on the fixed side][fixed-two]
- [Large degree ratios][ratios]
- [Degrees at most three against degrees at least seven][seven]
- [Averaging with prescribed bits][average]
- [Matching certificates at a maximum cut][match-cut]
- [A connected set of unused edges][connected-unused]
- [Adding a universal vertex][cone]
- [Mixing two and three earlier neighbors][mix]
- [One part of maximum degree three][part-three]
- [Choosing pairs in a forest][pair-forest]
- [A second bit with mixed edge gaps][second-bit]
- [An exact parity criterion for a universal vertex][cone-test]
- [A universal vertex over a 4-regular graph][cone-four]
- [Extending a rooted forest certificate][extend-forest]
- [Adding four or five neighbors][four-five]
- [Two unmatched vertex labels][unmatched]
- [Four arbitrary neighbors][four-any]
- [Adding two adjacent vertices][adjacent]
- [Eleven vertices][eleven]
- [Low-degree functions on orientations][orientation-functions]
- [One edge level at each chosen vertex][local-level]
- [Two possible pairs per edge][two-pairs]
- [A linear test for mixed additions][linear-test]
- [Two edges short of the maximum][two-short]
- [Routing pairs along paths][paths]
- [Arbitrary mixtures starting at five vertices][five-start]
- [Starting from an odd orientation count][odd-start]
- [Several vertices of indegree zero][several]
- [An integral image and its reduction modulo two][integral-image]
- [Two square factors][two-squares]
- [Subdividing edges in the square test][subdivided-squares]
- [Five neighbors on a subdivided star][five-arms]
- [Verification](#verification)
- [References](#references)

## Where to start

The closest hypergraph question is [two weights without twins][two].
On sufficiently large uniform edges, does excluding vertices with
identical incidences let us drop the third weight from the palette
$`\{1,2,3\}`$? There is now a [proposed proof][full] of this conjecture
of Kalkowski, Karoński and Pfender. Below are shorter arguments for
bounded degrees and [small intersections][small], including an explicit
bound for linear hypergraphs.

The next question I'd try is the [list version][versions]. Can each
edge have an arbitrary pair of positive real numbers? We can handle
polynomially bounded degrees, or lists drawn from a fixed finite
positive palette with no degree bound.

For ordinary graphs the closest target is the [List 1-2 Conjecture][total].
Give each vertex two choices and reduce each edge list from three choices
to two. With a common gap we can [fix any one vertex][one-fixed]
or avoid a prescribed total there. We can also
[fix any one edge](#fixing-an-edge-instead). We can forbid a
[different extreme at each vertex][extremes] and allow one
interior target per component. We can
[add an independent set][independent-gap] with smaller gaps on
the new edges and still smaller gaps at the new vertices. For
clique neighborhoods the new edge gaps can be arbitrarily large.
We prove the arbitrary-gap
conjecture for **[all bipartite graphs][bipartite]**, even if
the vertex labels on one side are fixed. The proof uses a lexicographic
maximum and one spare edge. There is a polynomial-time algorithm.
It also allows [further changes][margin] on the fixed side, giving
a way to remove an independent set.
We can [allow edges on the active side][active] at a cost of one
extra choice or spare per earlier neighbor.
For general graphs a [greedy construction][greedy] reduces the
problem to breaking ties between equally large offers. Random searches
always found a [good way to break them][ties], though not by the rule
of Deng and Qiu.
There is also a [local extension rule][missing] for arbitrary
real gaps. It lets us add a vertex while keeping every old label
fixed when the pairs of possible totals at its neighbors form
suitable forests. The new vertex gets at least two possible totals.
Another way to get two totals is to solve the old problem with
[two offset vectors][two-offsets] simultaneously. This lets us add
a universal vertex with a common gap on its edges to **any** graph
already satisfying List 1-2 for arbitrary offsets. A more flexible
[sequence of old solutions][decreasing] suffices when the new
vertex gap is smaller than the sum of any two new edge gaps.
There is no gap restriction if we can [choose the order of the
new edges][ordered-sequence] by the current totals.
We can also [attach a clique][attach-cliques] to one vertex of any
graph already satisfying List 1-2, with arbitrary gaps throughout.
This uses finite differences and the signs of permutations. The
method extends to [all graphs of order at most eight][attach-small],
so in particular it handles graphs with arbitrarily many blocks
of order at most nine. On [trees and cycles][attach-trees] the
new edges can even go to different old vertices. All but one of
the new edges can be fixed arbitrarily, and we can name the one
to keep free. At a single old vertex we can attach [any graph
with just one cycle][attach-one-cycle] by arbitrary edges.
With a common gap inside a clique we also have a second argument using
the [exact set of unavoidable totals][unavoidable].
On forests we can even forbid [two arbitrary differences][two-differences]
on every edge.
The [density argument](#a-density-bound-for-list-1-2) covers
maximum average degree below $`28/9`$. The [3-core argument][core]
covers cliques and cubic components with arbitrary additions of
vertices having at most two earlier neighbors. It also lets us verify
the conjecture for [up to ten independent cycles][ten]. A different
[cut criterion][cuts] covers some dense graphs, including every clique
with a matching removed. On any graph, [a maximum cut][maxcut] supplies
enough edge variables to handle all inequalities within the two sides.
With a common edge gap, a [flow argument][flow] allows arbitrary
odd multiples of that gap at the vertices whenever each component
has [at most four vertices of odd degree][four-odd].
On **[all 3-colorable graphs](#three-colors-and-four-residues)**
it suffices that all gaps are odd multiples of one unit. This uses
only a spanning tree in each component left after removing a largest
possible color class.
There is a [second tree proof](#three-residues) when vertex and
spanning tree gaps are integers prime to three.
We can even [prescribe residues](#prescribing-residues) modulo
four when the odd-gap edges have minimum degree at least eight
and the vertex gaps are odd.
There is also a direct [maximization argument][multipartite] for all
complete multipartite graphs. Its [transfer version][transfers] gives
a certificate that does not depend on the lists. Every connected graph
on at most six vertices has one. One possible route to the full conjecture
is a [parity question about orientations][parity]. There is a
[stronger spanning question][integral-image] in every degree.
The later bipartite arguments give alternative proofs for special
cases by [ordering the totals][orders], [separating two kinds of
edge gaps][split], using [a quadratic objective](#small-vertex-gaps)
or [two successive bits][second-bit]. With [one edge level per
vertex on one side][local-level] we can even forbid an arbitrary
pattern of choices at each of those vertices. The quadratic
argument also handles [disjoint cliques on one side][cut-cliques]
and can forbid one total per isolated vertex on that side.
For graphs of arbitrary chromatic number we can also [assign the
comparisons to binary digits][digits]. This works, for example, when
the gaps of each 2-adic valuation occur on a forest after representing
the vertex lists by edges to one extra vertex. A [second parity
test][fixed-bit] uses pairs of cycle switches.
There is also a [Fourier argument][average]. For instance, if all
gaps are odd in a common unit, it suffices to route each edge inside
the two sides of a cut along a path of crossing edges, with no shared
edges between paths.
We can also use [matching certificates at a maximum cut][match-cut].
When the two vertex gaps on a matched edge differ, we can separate
terms that could otherwise cancel in the average.
For odd edge gaps and even vertex gaps a [connected set of unused
edges][connected-unused] allows a cut one short of maximum. This
gives a stronger coefficient question for arbitrary lists.
With fully arbitrary gaps we can also [add independent pairs][paired]
with equal or nearly equal neighborhoods to any graph satisfying the
cut criterion. For [4-regular graphs][trees4] we prove the conjecture
whenever the vertices split into two induced trees or an induced
tree and an induced cycle. Here we use a [coefficient test][shift]
and parities of numbers of Eulerian orientations. A [deletion
argument][four] goes further, covering **all graphs of maximum
degree at most four** with arbitrary lists. Starting with a triangle
and adding vertices with [exactly three earlier neighbors][three]
also works. This last result uses parity and allows arbitrarily
large degrees. We can also [add a universal vertex][cone] to
**any 2-degenerate graph**, even one with several components.
An [exact criterion for that parity test][cone-test] lets us do the
same when the 3-core has cubic components other than $`K_4`$. These
graphs can also be joined at single vertices.
For a [4-regular base][cone-four] we have a different test. It works
if the number of Eulerian orientations is two modulo four, or if
there are two specified vertices such that an odd number of
orientations have these as source and sink and balance the rest.
With enough independent choices on cycles, we also have a test
using [two odd indegrees](#two-odd-indegrees).
With a [rooted forest certificate][extend-forest] we can add a
vertex with **[any four neighbors][four-any]**. For five neighbors
in one tree it suffices to have one odd path between neighbors
in the tree. The [subdivided-star case][five-arms] also permits
five neighbors in the same color class. These results improve
the [first test][four-five] by orienting paths and using
translation invariance.
If the forest is a matching, we
can add a vertex with **any** neighborhood and still have a rooted
forest certificate. For a squarefree coefficient we can even leave
[two vertex labels unmatched][unmatched]. This uses translation
invariance to restrict the directions in the span lemma.
With a matching we can also [add two adjacent vertices][adjacent]
under conditions on their common neighbors and the matching size.
Together these tests give a finite verification for **[all graphs
on at most eleven vertices][eleven]**, and for graphs whose 3-core
has components of order at most ten.
We can characterize failure of all the rooted forest
certificates using [functions on orientations][orientation-functions].
We can mix [two and three earlier neighbors][mix] arbitrarily
once we have [a triangle and two additions with three earlier
neighbors][five-start]. We can also start with [an odd orientation
count][odd-start]. For [several vertices of indegree zero][several]
we have a test involving their common neighbors.
The [question about squares][two-squares] has a positive answer
for at most two square factors on every simple graph. Bridges and
cycle blocks attached at one vertex can be removed in every degree.
The test also holds in every degree when [every edge is
subdivided][subdivided-squares]. A related reduction handles
some partial subdivisions.
The [linear test][linear-test] works with a
number of other starts. We cover every 3-degenerate
graph with [at least $`3n-8`$ edges][two-short].
For another class of 3-degenerate graphs
it suffices that the vertices with two or three earlier neighbors
[expand in the whole graph][pair-forest]. There is also a
[path criterion][paths] using an odd number of orientations on
a smaller graph.
On **any** graph there is also a [local test][possible]
using just the lists at the two ends of each edge and the adjoining
edges. It suffices that [at most two of the four pairs][two-pairs]
of vertex labels at each edge can give equal totals. For example,
it works if the edge gaps are integers and every vertex gap is
nonintegral.

For bipartite graphs there is also a [calculation with four
colors][fixed-two]. In the auxiliary problem of Theorem 11, it
allows degree two on **either** side and unbounded degree on
the other. This gives a further class of graphs with one side
of degree three and arbitrary lists.
Even with both minimum degrees large, a [bound on their
ratios][ratios] gives a result using just the edge variables.
Using vertex variables too, we can take [degrees at most three
against degrees at least seven][seven]. The [star
argument][part-three] removes the lower bound entirely. It gives a
squarefree coefficient on **every bipartite graph with one part
of maximum degree three**.

First, two questions of Bennett, Dudek, Frieze and Helenius [1, Conjectures
1.6 and 1.5] yield to the affine forms lemma from the proof of List 1-2-3.
The two resulting list theorems have [Lean proofs][lean].

Let $`H=(V,E)`$ be finite, with distinct edges $`e\subseteq V`$. A labeling
chooses $`x_e\in L(e)`$ and gives $`v`$ the sum
$`s(v)=\sum_{e\ni v}x_e`$. An edge is *isolated* if it meets no other edge.
Two vertices are *twins* if they belong to exactly the same edges. Assume
$`r\ge2`$ in the table.

| Goal within each edge | Hypotheses | Sufficient list size |
| :--- | :--- | :--- |
| Weak, two sums differ | Size $`r`$, no isolated edge | $`3`$ positive reals |
| Strong, all differ | Size $`\le r`$, no adjacent twins | $`r(r-1)+1`$ reals |

For triples, these bounds are three and seven. Both are sharp. The strong
bound also allows a fixed offset at each vertex. For weak weightings,
[offsets](#weak-weightings-with-offsets) can force us to use $`r+1`$ labels.
Even without offsets, allowing negative labels makes a difference starting
at [edge size four](#a-four-uniform-obstruction).

## The affine forms lemma

Consider finitely many real affine forms in variables with lists of
$`c+1`$ distinct real numbers. For a subfamily $`S`$, write $`D(S)`$ for
the variables with a nonzero coefficient in some member of $`S`$.

**Lemma.** One can choose from the lists so that every form is nonzero if

```math
2|S|\le c\,|D(S)| \qquad \text{for every } S.
```

Indeed, Wu and Yang [2, Theorem 1.2] give a monomial with nonzero coefficient
in the product of the linear parts, with every exponent at most $`c`$. It
survives in the top degree of the product of the affine forms. Apply Alon's
Combinatorial Nullstellensatz [3, Theorem 1.2]. The case $`c=2`$ is the
lemma in [note 0003][note].

**A useful reduction.** Suppose some system fails. Take an inclusion-minimal
failing family $`R`$. Then

```math
2|R|>c\,|D(R)|,
```

and every variable in $`D(R)`$ occurs in at least $`c+1`$ forms of $`R`$.

For the first claim, maximize $`2|S|-c|D(S)|`$ over $`S\subseteq R`$.
The maximum is positive by the lemma. If a maximizer is proper, satisfy it
by minimality and freeze its variables. For $`T\subseteq R\setminus S`$,
comparison with $`S\cup T`$ gives

```math
2|T|\le c\,|D(T)\setminus D(S)|.
```

The lemma now satisfies the remaining forms, a contradiction. For the second
claim, leave a variable occurring in at most $`c`$ forms to the end. The other
forms can be satisfied by minimality, and each deferred form forbids just one
value.

## Weak weightings

**Theorem 1.** Suppose every edge has size $`r\ge2`$ and no edge is isolated.
From arbitrary lists of three distinct positive reals one can choose labels
so that no edge is monochromatic in the vertex sums.

The common list $`\{1,2,3\}`$ gives [1, Conjecture 1.6]. Kalkowski,
Karoński and Pfender ask for the triple case in [4, Conjecture 10].

*Proof.* If $`e`$ contains a vertex of degree one, its sum is $`x_e`$.
Some other vertex of $`e`$ belongs to a second edge, so its sum exceeds
$`x_e`$. Keep all the variables, but require a test only for edges whose
vertices all have degree at least two.

Choose $`a_e\in e`$ on each such edge and require

```math
F_e=\sum_{v\in e}s(v)-r\,s(a_e)\ne0.
```

Equal sums would make $`F_e=0`$. The coefficient of $`x_f`$ is
$`|e\cap f|-r\,\mathbf{1}_{a_e\in f}`$. It vanishes for $`f=e`$ and for
disjoint edges. For every other $`f`$ the intersection has size between
$`1`$ and $`r-1`$, so the coefficient is nonzero.

For any set $`S`$ of tested edges let $`D=D(S)`$, identifying variables with
edges. Write $`d_S(v)`$ for the number of edges of $`S`$ through $`v`$.
We have $`d_S(v)\le d_D(v)`$ at every vertex.

- If $`d_S(v)=1`$, a second edge through $`v`$ belongs to $`D`$.
- If $`d_S(v)\ge2`$, all those edges belong to $`D`$ since they meet one
  another.

Summing gives $`r|S|\le r|D|`$. The lemma with $`c=2`$ finishes the proof.
$`\square`$

**Why three?** In a six-cycle, replace alternate vertices by groups of
$`r-1`$ twins, enlarging each incident edge accordingly [1, 4]. Each edge
now has size $`r`$. Its two neighboring edges must have different labels,
since their labels are the only contributions beyond its own. In particular
the three alternate edges must have pairwise different labels.

## Strong weightings

**Theorem 2.** Suppose all edges have size at most $`r`$ and no edge
contains twins. Lists of $`r(r-1)+1`$ distinct real numbers suffice to make
all sums within each edge pairwise distinct, even with an arbitrary real
offset $`b_v`$ added to each $`s(v)`$.

This gives [1, Conjecture 1.5] by taking uniform edges, zero offsets and
the common list $`\{1,\ldots,r(r-1)+1\}`$.

*Proof.* Take one form $`b_u+s(u)-b_v-s(v)`$ for each unordered pair
$`uv`$ of distinct vertices sharing an edge. Its variables are the edges
that separate the pair, meaning they contain just one endpoint.

Suppose $`R`$ is a minimal failing family of pairs. Put $`D=D(R)`$ and
$`c=r(r-1)`$. Call a vertex *internal* if every edge through it lies in
$`D`$. Every edge outside $`D`$ contains either both ends or neither end
of each pair in $`R`$. Thus both ends of a pair have the same status.
Call these two ends *partners*.

Write $`k_f`$ for the number of internal vertices in $`f\in D`$. In fact
$`k_f\ge1`$. Otherwise each vertex of $`f`$ lies in some edge outside
$`D`$, which contains all its partners in $`R`$. It has at most $`r-1`$
partners, so $`x_f`$ occurs in at most $`r(r-1)`$ forms, contradicting
the reduction.

Count the two types of pairs separately.

- Each internal pair shares some edge of $`D`$. Counting both ends gives
  at most $`\sum_{f\in D} k_f(k_f-1)`$ incidences.
- In the graph of the other pairs, each connected component lies in a
  single edge outside $`D`$, since membership propagates along pairs. A
  component on $`t\le r`$ vertices has at most $`t(t-1)`$ pair incidences.
  At most one vertex misses $`D`$ altogether, since two such vertices
  would be twins. So the component contributes at least $`t-1`$ vertex
  incidences with $`D`$. This bounds its pair incidences by $`r`$ times
  that number.

Together these give

```math
2|R|\le \sum_{f\in D} \bigl(k_f(k_f-1)+r(r-k_f)\bigr)
\le r(r-1)|D|.
```

The slack in each summand is $`(k_f-1)(r-k_f)\ge0`$. This contradicts the
first inequality of the reduction. $`\square`$

**Sharpness.** Use the projective plane of order $`r-1`$ when $`r-1`$ is
a prime power [1, Theorem 1.1]. Its incident point-line pairs are the
vertices. Make an edge for each point and each line, consisting of all its
incident pairs. These edges have size $`r`$. The sum at $`(p,\ell)`$ is
$`x_p+x_\ell`$. Any two points share a line, so their point edges must
have different labels. There are $`r(r-1)+1`$ points.

**Dual form.** In a family of distinct sets with each element in at most
$`r`$ sets, label the elements so that intersecting sets have different
sums. Take a vertex for each set and an edge for each element, containing
the sets it belongs to. Elements with identical incidence give repeated
edges, which the proof allows by keeping their variables separate. This
gives $`C(r)=r(r-1)+1`$ as a sufficient bound in Grytczuk's Conjecture 14
[5].

## Weak weightings with offsets

**Claim.** In the setting of Theorem 1, allow arbitrary real offsets
$`b_v`$ and test the sums $`b_v+s(v)`$. Then $`r+1`$ arbitrary real choices
per edge are sufficient and sometimes necessary. At $`r=2`$ this is
Theorem 2 of [List 1-2-3][note].

**Reduction to disjoint edges.** Suppose each list has at least three
elements. Take an inclusion-minimal family $`R`$ of edges on which we
cannot avoid monochromatic sums. We claim the edges of $`R`$ are pairwise
disjoint. All edge labels remain available throughout this argument.

For $`S\subseteq R`$, write $`N(S)`$ for the union of the open neighborhoods
of $`S`$ in the edge intersection graph. Maximize $`|S|-|N(S)|`$. Removing
from $`S`$ all edges meeting another member deletes at least as many
neighbors, since all the removed edges leave $`N(S)`$ too. Thus some
maximizer $`M`$ consists of disjoint edges.

If $`M`$ is proper, satisfy its tests by minimality and freeze the labels
in $`N(M)`$. This preserves the tests since each edge's own label cancels.
For every $`T\subseteq R\setminus M`$, comparison with $`M\cup T`$ gives

```math
|T|\le |N(T)\setminus N(M)|.
```

Use the forms $`F_e`$ of Theorem 1 with the offsets included. The right
side counts exactly the unfrozen variables occurring in the forms for
$`T`$. Thus the affine forms lemma with $`c=2`$ satisfies the remaining
tests. This contradicts failure, so $`R=M`$.

**Upper bound.** Every edge of $`R`$ meets some other edge $`f`$. By
disjointness, $`f`$ meets at most $`r`$ members of $`R`$. Satisfy the tests
avoiding $`x_f`$ by minimality, then choose $`x_f`$ last. Each remaining
test forbids at most one value, since $`f`$ meets a proper nonempty part
of that edge. One of the $`r+1`$ choices works.

**Lower bound.** Take a central edge $`\{v_1,\ldots,v_r\}`$. At each
$`v_i`$ add a pendant edge containing $`r-1`$ new vertices. Give every
edge the list $`\{1,\ldots,r\}`$. Put offset zero at the central vertices
and offset $`i`$ at all new vertices on pendant edge $`i`$. Choosing
$`i`$ on the central edge makes that pendant edge monochromatic, whatever
its own label. $`\square`$

## What changes with negative labels

In Theorem 1, positivity only handles vertices of degree one. If every
nonisolated vertex has degree at least two, the proof already works for any
three real labels, even with fixed vertex offsets. In general the following
example separates the weak list problem from its positive version.

### A four-uniform obstruction

Take four variable edges $`A,B,C,D`$ with lists $`\{0,1,2\}`$ on $`A,B`$
and $`\{0,-1,-2\}`$ on $`C,D`$. Make one vertex for each of the nine words

```math
A,\quad B,\quad C,\quad D,\quad AD,\quad BD,\quad BC,\quad ABC,\quad ACD.
```

Each variable edge consists of the four words containing its letter. For
each word, add a test edge containing that vertex and three fresh vertices
used nowhere else. Give all test edges the list $`\{1,2,3\}`$.

Each test edge is monochromatic exactly when the labels of the letters in
its word sum to zero. The singletons force nonzero labels. The three pairs
force $`|x_A|=|x_B|`$ and $`|x_C|=|x_D|`$, with the two magnitudes different.
If $`x_A=1`$, then $`ABC`$ sums to zero. If $`x_A=2`$, then $`ACD`$ does.
This rules out all $`3^4=81`$ choices. Adding fresh vertices to each edge
gives the same obstruction in every larger uniformity.

### Why triples escape

**Claim.** For $`r\ge3`$, lists of $`r`$ distinct arbitrary reals suffice
for a weak weighting of an $`r`$-uniform hypergraph without isolated edges.
In particular the worst-case list sizes for triples and quadruples are
exactly three and four.

Take a minimal failing family as in the preceding reduction. On each
tested edge, subtract its own label from all its sums. A test asks that
the resulting $`r`$ sums are not all equal. Each variable that occurs in
the tests occurs at most $`r`$ times, since the tested edges are disjoint.
It must occur exactly $`r`$ times. Otherwise, as before, we can label it
last.

Thus each variable meets just one vertex of each test it occurs in. At a
test, group the variables according to this vertex. An empty group has
sum zero. Call a test *simple* if it has only one nonempty group, in which
case that group's sum must be nonzero.

**Simple tests.** These can all be met even with one extra requirement
that a nonempty group sum avoid a specified constant, provided each variable
still occurs at most $`r`$ times in total. Delete duplicate singleton tests.
In any subfamily of $`m`$ requirements on $`n`$ variables, at most $`n+1`$
are singletons. Counting occurrences gives

```math
2m\le rn+n+1,\qquad m\le (r-1)n
```

by integrality and $`r\ge3`$. Hall's theorem with $`r-1`$ copies of each
variable assigns each requirement a variable in its sum. In the product
of the linear parts the resulting monomial cannot cancel, since all
coefficients are positive. Apply the Combinatorial Nullstellensatz.

**Separating the groups.** Form the bipartite incidence graph of tests and
variables in the minimal failing family. It is connected by minimality.
Remove any nonsimple test $`T`$. No remaining component can meet two of
its groups. To see this, suppose variables $`x,y`$ in different groups
were still connected. Replace $`T`$ by the stronger requirement that the
group sum of $`y`$ differ from the sum of a third group, possibly empty.
This omits $`x`$ and retains $`y`$.

The modified system still fails. Any minimal failing subfamily must contain
the new requirement, since the original tests other than $`T`$ are
satisfiable. Again every variable it uses must occur in $`r`$ requirements.
Starting at $`y`$, this forces every test along the path to $`x`$ into
the subfamily. But $`x`$ now occurs at most $`r-1`$ times, a contradiction.

**Finishing.** If there is a nonsimple test, choose such a $`T`$ and a
component of its deletion of smallest possible order, minimizing over all
choices of $`T`$. That component has only simple tests. Otherwise deleting
a nonsimple test in it would yield a smaller component away from $`T`$,
by the separation just proved.

Satisfy all tests outside this component except $`T`$ by minimality. Only
one group of $`T`$ meets the component. Require its sum to differ from
another group's now fixed sum. Subtracting any fixed contributions leaves
one extra requirement on the variables inside the component. It replaces
one occurrence of $`T`$ for each variable it uses. The simple-test argument
now satisfies everything, a contradiction. $`\square`$

## Two weights without twins

**[Conjecture 12][kkp12]** (Kalkowski, Karoński and Pfender [4]).
For all sufficiently large $`r`$, every twin-free $`r`$-uniform hypergraph
has a weak weighting with labels in $`\{1,2\}`$.

The [proposed proof][full] treats arbitrary degrees and intersections.
Here we develop the rank and probability estimates on two special cases.

The six-cycle example depends on twins. The simplest place to test what
replaces it is where all vertices have degree two. Make one graph vertex
per hyperedge and one graph edge per original vertex, joining its two
incident hyperedges. The result is a simple $`r`$-regular graph, since
parallel edges would be twins in the original hypergraph.

The label of a graph vertex adds the same amount to every sum in its
hyperedge. Hence **every open neighborhood must contain both colors**.
These neighborhoods, counted with multiplicities, form an $`r`$-uniform
$`r`$-regular hypergraph. This is the setting of Thomassen's theorem for
$`r\ge4`$ discussed in [4].

### A bound from the rank of an incidence matrix

Suppose the maximum vertex degree is $`d\ge2`$. Let $`K`$ be the smallest
nonnegative integer with

```math
\sum_{j=0}^{d-1}\binom{K}{j}\ge r.
```

**Claim.** Even arbitrary two-element real lists suffice if

```math
2^K\ge \mathrm e \bigl(1+r^2(d-1)^2\bigr).
```

For example, $`r=200`$ and $`d=3`$ give $`K=20`$, and
$`2^{20}>\mathrm e\cdot160001`$.

*Proof.* For each edge $`e`$, take the incidence matrix with rows indexed
by $`v\in e`$ and columns by $`f\ne e`$. Its rows are distinct since there
are no twins. Subtract the first row from all rows, and let $`k`$ be the
real rank of the result. Pick $`k`$ columns that span the column space.
The original rows remain distinct on those columns. If two agreed there,
the corresponding difference would vanish on every column. Each original
row has at most $`d-1`$ ones, so $`k\ge K`$.

Choose all labels independently and uniformly from their lists. Condition
on all choices except the $`k`$ selected ones. A monochromatic edge would
give a linear system of rank $`k`$ in those $`k`$ labels. There is at most
one solution, so the probability is at most $`2^{-K}`$.

The event uses at most $`r(d-1)`$ labels, because its own label cancels.
Each label occurs in at most that many events. Joining events that share
a variable gives a dependency graph of maximum degree at most
$`r^2(d-1)^2`$. Apply the symmetric Lovász local lemma [9]. $`\square`$

### Using fewer vertices in a test

Here is a stronger asymptotic bound. Put $`K=\lceil3\log_2 r\rceil`$.
For a twin-free hypergraph, arbitrary two-element real lists suffice if

```math
d-1\le\frac{r}{20K^2}.
```

For each edge $`e`$ we will test equality only on a subset $`U_e`$.
Let $`W_e`$ be the labels on which this test depends, those whose edges
meet a proper nonempty part of $`U_e`$. Write $`B(e)`$ for the event
that all sums on $`U_e`$ agree. We also choose at most $`K`$ labels in
$`W_e`$ to leave undecided. Whatever the other labels, the probability of
$`B(e)`$ is at most $`q_e/2`$ for the bounds below.

- If the rank of the difference matrix is at least $`K`$, use all of
  $`e`$. Leave $`K`$ independent columns undecided and put $`q_e=2r^{-3}`$.
- Otherwise, whenever a column has between one and $`r/(2K)`$ ones on
  the current rows, delete those rows. This lowers the rank of the
  differences, since the new differences vanish on that column and some
  previous difference did not. Thus fewer than $`K`$ steps leave a set
  $`U_e`$ of more than $`r/2`$ vertices. If the remaining rank is $`k`$,
  then $`2^k\ge|U_e|`$ by distinctness on the pivot columns. Leave those
  $`k`$ labels undecided and put $`q_e=4/r`$.

For a fixed $`f`$, at most $`r(d-1)`$ tests of the first kind use it.
Each test of the second kind using $`f`$ accounts for at least $`r/(2K)`$
incidences on $`f`$, so there are at most $`2K(d-1)`$ of them. Hence

```math
\rho=\max_f \sum_{e:\, f\in W_e} q_e
  \le (d-1)(2/r^2+8K/r) \le 1/(2K).
```

We claim that given avoidance of any set $`S`$ of other tests, the
conditional probability of $`B(e)`$ is at most $`q_e`$. Induct on
$`|S|`$. First omit all tests using an undecided label of $`e`$. Under
this weaker conditioning these labels remain independent and fair, so the
bound is $`q_e/2`$. If anything was omitted, induction and a union bound
show that the probability of any omitted bad event under this conditioning
is at most $`K\rho\le1/2`$. Reinstating the tests therefore costs at most
a factor of two. The same induction gives positive probability of
avoiding $`S`$, by adding one member at a time. $`\square`$

For example, this handles unbounded vertex degrees as $`r`$ grows. With
the original palette we can drop any degree bound if the intersections
are small enough.

## Two weights with small intersections

**Claim.** For all sufficiently large $`r`$, a twin-free $`r`$-uniform
hypergraph has a weak weighting from $`\{1,2\}`$ if distinct edges meet in
at most

```math
c=1+\frac{r-2}{4096}
```

vertices. There is no maximum degree assumption. For *linear* hypergraphs,
where two edges meet in at most one vertex, $`r\ge256`$ suffices.

**Idea.** An edge whose vertices have high degree can depend on many
labels that also occur in tests at low-degree vertices. We leave some
labels undecided at each of several vertices. Once the other labels are
fixed, the remaining low-degree tests act on the reserved labels one at
a time. Either there are enough free choices to make a tie unlikely, or
many low-degree tests are each one change away from a tie. We bound the
second probability by induction.

### Which edges can be monochromatic?

Choose all labels independently and uniformly from $`\{1,2\}`$. Keep as
*candidates* only edges $`e`$ where the minimum degree is at least two and
the maximum degree is at most twice the minimum. A vertex of degree one
was handled in Theorem 1. The other restriction follows from
$`\deg(v)\le s(v)\le2\deg(v)`$.

Put $`t_e=\min_{v\in e}\deg(v)-1`$. Use the same notation $`U_e`$, $`W_e`$
and $`B(e)`$ as above, with two choices of tests.

- For $`t_e\le r^{1/4}`$, use the preceding construction with its bounds
  $`q_e`$ and at most $`K=\lceil3\log_2 r\rceil`$ reserved labels.
- For $`t_e>r^{1/4}`$, take $`U_e=e`$ and set $`q_e=r^{-3}t_e^{-2}`$.

Call these candidates small and large, respectively. For every $`v\in e`$
we have $`t_e\le\deg(v)-1\le 3t_e`$. Consequently

```math
|W_e|\le3rt_e,\qquad
\sum_{g:\, f\in W_g}\frac{1}{t_g}\le 3r.
```

Indeed, at a vertex of $`f`$ of degree $`D+1`$ there are at most $`D`$
terms, each at most $`3/D`$ when $`D>0`$. Thus at most $`3ru`$ tests
with $`t_g\le u`$ use $`f`$. In the preceding estimate for $`\rho`$ we
can use $`3r^{1/4}`$ in place of $`d-1`$ for the small candidates, since
any vertex on such an edge has at most that many other incident edges.
Adding the large candidates gives

```math
\rho=\max_f\sum_{g:\,f\in W_g} q_g
\le 3r^{1/4}(2/r^2+8K/r)+3r^{-2}
=O(r^{-3/4}\log r).
```

### Reserving labels for a large candidate

Fix a large candidate $`e`$ and put $`t=t_e`$. We can choose $`M=512`$
vertices of $`e`$ each with at least $`t/2`$ labels other than $`e`$ that
touch none of the other chosen vertices. Take $`2M`$ vertices uniformly
without replacement. Given that $`v`$ was chosen, any other edge through
it meets another chosen vertex with probability at most

```math
\frac{(2M-1)(c-1)}{r-1}<\frac14.
```

By Markov's inequality the expected number of chosen vertices losing more
than half their labels is less than $`M`$. Keep $`M`$ of the others.

Set $`h=\lfloor t^{1/16}\rfloor`$ and $`L(t)=t^{1/8}/(3r)`$. We want
to reserve $`h`$ labels at each of the $`M`$ vertices. They must stay
separate even when we recurse on candidates $`g`$ with $`t_g\le L(t)`$.
Define sets of labels recursively by

```math
B_t(f)=\{f\}\cup
   \bigcup_{g:\, f\in W_g,\ t_g\le L(t)} D_g,
\qquad D_g=\bigcup_{j\in W_g} B_{t_g}(j).
```

This is well defined since $`L(t)<t`$. Both $`|B_t(f)|`$ and the number
of $`f`$ for which $`B_t(f)`$ contains a specified label are at most
$`t^{1/3}`$. To see this, put $`L=L(t)`$. For $`L<1`$ the sets are
singletons. Otherwise, in either direction the inductive bound is

```math
1+(3rL)^2 L^{1/3}\le1+t^{7/24}\le t^{1/3},
```

since $`t\ge(3r)^8`$. Going forward we choose $`g`$, then $`j`$, then a
member of $`B_{t_g}(j)`$. Going backward from a label, first find the
$`j`$ whose $`B_{\lfloor L\rfloor}(j)`$ contains it, then choose $`g`$
and $`f`$. Here we used that $`B_t(j)`$ grows with $`t`$.

Reserve the labels so that their $`B_t(f)`$ are pairwise disjoint.
For $`L<1`$ just choose distinct labels, since $`h\le\lceil t/2\rceil`$.
Otherwise each previous choice rules out at most $`t^{2/3}`$ labels.
Greedy selection works since $`Mh t^{2/3}\le rt^{19/24}<t/2`$.

### The conditional bound

For a set $`S`$ of candidates, let $`\Pr_S`$ denote conditioning on the
avoidance of all $`B(g)`$ for $`g\in S`$. A *target* $`A_e`$ is $`B(e)`$
or the same test performed after flipping one specified label, exchanging
one and two. We claim the conditioning event has positive probability
and, whenever the sets $`D_e`$ for $`e\in T`$ are pairwise disjoint,

```math
\Pr_S\left(\bigcap_{e\in T} A_e\right)\le \prod_{e\in T}q_e.
```

Induct first on $`|S|`$, then on $`\sum_{e\in T}t_e`$. Positivity follows
by adding one member to a smaller $`S`$ and using the singleton bound
there. Empty $`T`$ is immediate.

Take $`e\in T`$. Put $`Q=\prod_{g\in T\setminus\{e\}}q_g`$. The other
targets use none of the reserved labels of $`e`$. If $`e`$ is small,
omit all constraints in $`S`$ using those labels as in the preceding
section. The reserved labels remain fair, even with one flipped. The
probability of the intersection is at most $`Qq_e/2`$ under the weaker
conditioning by induction on the other targets. Returning to $`S`$ costs
at most a factor of two since $`K\rho=o(1)`$.

If $`e`$ is large, put $`t=t_e`$, $`L=L(t)`$. From $`S`$ temporarily remove
every $`g`$ with $`t_g>L`$ whose $`W_g`$ contains a reserved label. Write
$`S'`$ for what remains. If we removed anything, induction for $`S'`$
bounds the probability of any removed bad event by the sum of their
$`q_g`$. This is uniformly $`o(1)`$.

- If $`L\le r^{1/4}`$, use $`Mh\rho`$, since
  $`h\le\sqrt{3}\,r^{5/8}`$.
- If $`L>r^{1/4}`$, only large candidates were removed. Use
  $`Mh\,r^{-3}(3r/L)\le9M/r`$ by the weighted estimate.

Thus returning to $`S`$ again costs at most a factor of two. We bound
the probability under $`\Pr_{S'}`$ in two cases.

**Enough free labels.** Reveal all unreserved labels. Each remaining
constraint involves at most one reserved label, by disjointness of the
$`B_t(f)`$. Hence under $`\Pr_{S'}`$ the reserved labels are conditionally
independent, each forced or fair. The other targets are already determined.

If every chosen vertex has at least $`h/2`$ fair labels, the maximum
point probability of its sum is at most $`2t^{-1/32}`$. Indeed, the
largest atom of a fair binomial on $`n\ge1`$ trials is at most
$`1/\sqrt n`$, and $`h\ge t^{1/16}/2`$. The chosen sums are conditionally
independent. After fixing the first, all the rest must match. By induction
on the other targets this case contributes at most

```math
Q(2t^{-1/32})^{511}=o(Qq_e),
```

since $`r^3 t^2\le t^{14}`$ and $`511/32>14`$.

**Many forced labels.** Otherwise one vertex has at least $`h/2`$ forced
labels. Each such $`f`$ has a witness $`g\in S'`$ whose test would fail
if $`f`$ took the other value. Thus the corresponding flipped target
holds, $`t_g\le L`$, and $`D_g\subseteq B_t(f)`$. For distinct reserved
labels these witnesses have disjoint $`D_g`$, also disjoint from the sets
of the other targets. We may replace $`e`$ in the induction by these
witnesses since $`hL<t`$.

For each forced label the sum of $`q_g`$ over possible witnesses is at
most $`\rho`$. A union bound over the vertex, the subset of labels and
the witnesses costs at most

```math
Q M 2^h \rho^{h/2}=o(Qq_e).
```

Indeed $`h`$ grows as $`t^{1/16}`$, $`4\rho`$ tends to zero and
$`1/q_e\le t^{14}`$. All estimates are uniform in the hypergraph.
Adding the two bounds and restoring the removed constraints proves the
induction. Taking $`S`$ to be all candidates proves the claim for large
$`r`$. $`\square`$

### Explicit bounds for linear hypergraphs

When $`r\ge256`$ we can instead treat every candidate as large. Use
$`M=\lceil20\log_2 r\rceil`$, $`h=\lfloor t^{1/8}\rfloor`$ and
$`q_e=r^{-5}t^{-2}`$. The same proof works even with twins if there is
no isolated edge and distinct edges intersect in at most
$`1+(r-2)/(8M)`$ vertices. Indeed, for linear hypergraphs all $`r`$
vertices already have separate labels, and otherwise the intersection
bound permits the same sample of $`2M`$ vertices.

Here $`\rho\le3r^{-4}`$ and the cost of omitted events in probability is
at most $`Mh\,r^{-5}(3r/L)\le9/r^2`$. With enough free labels the point
probability at a vertex is bounded by

```math
\min(1/2,2t^{-1/16})\le 2^{-1/2}t^{-1/64}.
```

Raising this to $`M-1`$ gives at most $`q_e/4`$. The forced-label case
costs at most $`Qr(12r^{-4})^{h/2}\le Qq_e/4`$. For the last step a
witness requires $`L\ge1`$, hence $`h\ge3r`$. Now
$`t^2<(h+1)^{16}\le 2^{8h}\le r^h`$ and $`4r^6\le r^{h/2}`$.

### Beyond small intersections

The [full argument][full] uses the following dichotomy. If a pair of
vertices shares a large fraction of its incident edges but differs on
many others, we have enough variables to forbid a whole interval of
differences between the two sums. Each label participates in few such
pairs. After removing the edges settled by those pairs, we can test
either a set of vertices with many private labels or a large group of
similar incidence rows.

The proof alternates between the two kinds of tests, settling them in
order of increasing size. Rounding controls how many labels can still
change each difference. It also gives [two list versions][versions].
The case of completely unrestricted positive pairs and unbounded
degrees remains a question.

## The List 1-2 Conjecture

**Conjecture** (Wong and Zhu, independently Przybyło and Woźniak [6, 7]).
Give each vertex and edge of a finite simple graph a list of two distinct
real numbers. Can one always choose $`y_v`$ at vertices and $`x_e`$ on edges
so that adjacent values of $`y_v+\sum_{e\ni v}x_e`$ differ?

Isolated edges are allowed. Deng and Qiu [7] prove the case when all lists
have the same gap, including the ordinary $`\{1,2\}`$ problem. The question
here allows the gaps to vary independently.

Choose an orientation of each edge and form

```math
P=\prod_{uv\in E}\left(y_u-y_v+
   \sum_{e\ni u}x_e-\sum_{e\ni v}x_e\right).
```

A nonzero squarefree coefficient suffices by the Nullstellensatz. This is
the stronger permanent-index conjecture [8]. The support bound of Wu and
Yang [2, Theorem 5.1] needs $`2k-1`$ variables for every $`k`$ factors.
On a connected graph with $`n`$ vertices and $`m`$ edges we have only
$`n+m`$ variables. The bound already fails on the full product when
$`m\ge n+2`$.

### Where the full problem stands

The arbitrary-list case is still open here. With the smaller choices
absorbed into offsets, we have one positive increment per vertex and
per edge. A solution must work for **every** choice of these increments
and offsets. The following bounds apply to a smallest counterexample.

- It is connected, has at least twelve vertices and has a vertex of
  degree at least five, by [Theorem 53][eleven] and [Theorem 17][four].
  Its 3-core has a component on at least eleven vertices.
- It is neither [bipartite][bipartite] nor
  [complete multipartite][multipartite]. Some disjoint sets $`A,B`$
  satisfy $`e(A,B)>e(A)+e(B)+|A|+|B|`$, by [Theorem 6][cuts].
- Its gaps satisfy a [short integer relation][gap-relations] with
  nonzero coefficient sum. In particular, with $`m\ge2`$ edges its
  largest gap is at least $`m/(m-1)`$ times its smallest gap.

Four questions would each settle the full problem.

1. **Can we add one vertex by a decreasing sequence?** In
   [Theorem 65][ordered-sequence] we can solve the old graph separately
   after each change of offset by minimality. The missing step is to
   choose those solutions together so the old contributions never
   increase at the neighbors and we can raise the next edge at a
   neighbor with largest current total among the remaining ones.
   The proof only needs a weaker ordering at two specific values.
2. **Can we lift a coefficient through one vertex deletion?** The
   [inclusion after Theorem 31](#a-question-about-deleting-one-vertex)
   would preserve a rooted forest certificate at every step. A
   different sufficient condition is [equation (28)][connected-unused]
   on every connected graph. It passes through nine vertices. The
   extra connectedness makes this a stronger demand than finding a
   squarefree coefficient. Failure of either test would still leave
   the original conjecture open.
3. **Can we always break ties among largest offers?** In the
   [descending greedy construction][ties] a stop needs two adjacent
   pinned vertices with equal totals. Random searches always found a
   run in which no two pinned vertices are ever adjacent. The tie rule
   of Deng and Qiu fails, and no rule that sees only the current state
   is known to work.
4. **Does every graph have a transfer set?** A [transfer
   set][transfers] is a finite set of coefficient vectors that settles
   all lists on a graph at once. Every connected graph on at most six
   vertices has one, but the boxes needed grow quickly.

The common-gap results and [Theorems 70][match-cut] and
[71][connected-unused] allow more variation in particular lists.
There is no reduction here from arbitrary increments to those cases.
One intermediate target with unrestricted lists is all 3-degenerate
graphs. The [path question][paths] addresses this for graphs of
minimum degree three with no cut vertex. Another approach uses
[squares in characteristic two][two-squares].

## Short relations between gaps

Write $`g_s`$ for the positive gap at slot $`s`$, a vertex or an
edge, and $`p_i`$ for the all-low total at $`i`$. The totals
for a choice of bits $`x`$ are $`p_i+\sum_{s\ni i}x_s g_s`$,
counting the vertex slot at its own vertex.

**Proposition.** If a list assignment fails, its gaps satisfy
an integer relation $`\sum_s c_s g_s=0`$ with $`\sum_s c_s\ne0`$.
The relation is supported on slots meeting a simple cycle $`C`$
of $`G`$, allowing the two traversals of one edge as a two-cycle.
Its coefficients have absolute value at most two, at most one
at vertex slots, and satisfy

```math
\sum_s |c_s|\le \sum_{i\in V(C)} \deg_G(i).
```

### Preserving all ties

For each binary choice $`x`$ and each edge $`ij`$ tied under
that choice, put a copy of $`ij`$ in a multigraph, labeled with
$`x`$. It imposes the equation

```math
p_j-p_i=\sum_{s\ni i}x_s g_s-\sum_{s\ni j}x_s g_s.
```

For a second gap vector $`g'`$, keep these equations with the
same bits and ask for offsets $`p'_i`$. Such offsets exist
exactly when the right-hand sides sum to zero around every
cycle of the multigraph. Indeed, determine the offsets along
a spanning forest and use the cycle formed by each remaining
edge and its forest path to check its equation. These cycles
are simple, including cycles of two parallel edges.

Around such a cycle the contribution of a vertex to the
coefficient of any of its slots is the difference of two bits.
An ordinary edge slot can contribute at two vertices. If the
slot is a cycle edge, its own comparison cancels its two
contributions there, leaving a difference of just two bits
from the other comparisons. In a two-cycle the repeated
edge slot cancels from both equations. Counting one unit per
slot occurrence at cycle vertices gives
$`\sum_{i\in V(C)}(\deg_G(i)+1)`$. The cancellation saves at
least one unit for each cycle edge, or two units for the
repeated edge in a two-cycle. This gives the stated bound.

Each cycle relation vanishes at $`g`$. If all of them also
vanished at $`g'=\mathbf1`$, the offsets $`p'`$ would preserve
all the original ties, including at least one for each binary
choice in a failing instance. This would contradict the
common-gap theorem [7]. Hence at least one of these
relations has nonzero coefficient sum. More generally, we can
use any positive template $`g'`$ that works for arbitrary
offsets. It suffices that every cycle relation vanishing at
$`g`$ also vanish at $`g'`$. The possible relations can be
generated from simple cycles and arbitrary bits on their
individual edge occurrences, independently of the offsets.

### An explicit interval of gaps

Let $`\Lambda`$ be the largest sum of degrees on a cycle of
the indicated kind. Suppose $`\Lambda\ge3`$ and the ratio
of the largest gap to the smallest is less than

```math
1+\frac{1}{\lfloor(\Lambda-1)/2\rfloor}.
```

Then List 1-2 holds for arbitrary offsets. Indeed write $`P,N`$
for the sums of positive and absolute negative coefficients
in a relation with nonzero coefficient sum. Reverse its sign
if necessary so that $`P>N`$. With positive gaps a vanishing
relation requires $`N>0`$ and a ratio at least $`P/N`$.
Since $`P+N\le\Lambda`$, this is at least the displayed
bound. If $`\Lambda\le2`$, no relation of the required kind
can vanish. In particular, since $`\Lambda\le2m`$, it suffices
on any graph with $`m\ge2`$ edges that the ratio be less than
$`m/(m-1)`$.

There is also a separated-gap version. Suppose the distinct
gap sizes in increasing order are $`a_1,\ldots,a_\ell`$ and
$`a_{i+1}>(2m-1)a_i`$ for each $`i`$, where $`m>0`$. In any
cycle relation collect the coefficients by gap size. If the
largest size with a nonzero collected coefficient is $`a_j`$,
its contribution has magnitude at least $`a_j`$. The smaller
sizes can supply at most $`(2m-1)a_{j-1}`$ in total, or zero
if $`j=1`$. Thus every vanishing relation has all collected
coefficients zero and the proposition applies.

### A finite range for integer counterexamples

For a graph with $`n`$ vertices, $`m>0`$ edges and maximum
degree $`\Delta`$, put $`N=n+m`$ and $`B=2\sqrt m`$. If
some assignment fails, one fails with all gaps positive
integers at most

```math
M=\left\lceil B^N+2mN B^{N-1}\right\rceil
```

and all-low totals integers of absolute value at most
$`(n-1)\Delta M`$.

Take a basis $`C`$ of the cycle equations for a failing
assignment, keeping the original integer rows. Scaling its gaps
to be at least one shows that $`Cy=-C\mathbf1`$ has a nonnegative
solution. Choose one with minimum support. Its columns are
independent, since a dependence would allow a move preserving
the equations until one more positive entry reached zero.
If the support has size $`r>0`$, use $`r`$ independent rows
to solve for its entries. Each row of the square matrix has
Euclidean norm at most $`B`$, since its coefficients have
absolute value at most two and sum of absolute values at most
$`2m`$. The determinant has absolute value at most $`B^r`$.
Each Cramer numerator is bounded by $`2mrB^{r-1}`$, by
expanding in the replacement column, whose entries have
absolute value at most $`2m`$. Multiplying $`\mathbf1+y`$ by
the absolute determinant gives positive integer gaps at most
$`M`$. Empty support already gives unit gaps.

These gaps satisfy all cycle equations. Integrating the tie
equations from offset zero in each component gives integer
offsets. Each tree edge changes the offset by at most
$`\Delta M`$, since the common edge cancels from its comparison.
The new parameters still preserve every selected tie and hence
still fail. This reduces the continuous conjecture on any fixed
graph to a finite search.

### A certificate for the unrestricted problem

Choose one proposed tied edge for every binary labeling, whether
or not the equations can be realized by lists. Form the matrix
$`C`$ of the resulting cycle relations as above. These proposed
ties can all occur for a single assignment of lists exactly when
$`\ker C`$ contains a strictly positive vector. A positive vector
gives offsets by integration along the forest, and any lists
realizing the ties give such a vector.

Equivalently, proving List 1-2 amounts to showing that for
every such selection the row space of $`C`$ contains a nonzero
vector with all entries nonnegative. A vector of this form
rules out positive gaps by taking its dot product with them.
Conversely, if the kernel misses the open positive orthant,
separate them by a hyperplane. Since the kernel is a subspace,
the separating normal annihilates it, and since the orthant
is unbounded in each positive coordinate, the normal can be
taken nonnegative. The common-gap theorem provides a row
combination with nonzero coefficient sum. The additional
requirement here is to control the signs separately.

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

## Moving a missing total

Here is an extension argument that uses the order of the reals.
Fix all labels except the label of a vertex $`v`$ and the labels of
the edges incident to it. Suppose the edges outside the closed
neighborhood of $`v`$ are already proper.

Each neighbor $`u`$ of $`v`$ now has two possible totals
$`l_u<h_u`$. First suppose that neither choice can tie an adjacent
vertex outside the closed neighborhood. Form a multigraph $`M`$
on the real line with one edge $`l_u h_u`$ for each neighbor.
Parallel edges count as a cycle of length two.

**Theorem 48.** Join two neighbors of $`v`$ if they are adjacent
in $`G`$ and their pairs of possible totals intersect. For each
connected component of this graph, take the corresponding edges
of $`M`$. If each such set of edges is a forest, we can complete
the labeling. In fact we can obtain at least two distinct totals
at $`v`$ in proper completions.

For example, suppose $`v`$ is universal and, with its incident
edges low, the old totals are all distinct. Then $`M`$ itself is a
forest. The smallest value on any cycle would be the lower total
of two neighbors. Thus **any** such assignment extends, even with
one forbidden total at $`v`$. We can also have repeated totals if
the lower totals are distinct within each component of the graph
in the theorem.

### Choices on the trees

Choosing the total at $`u`$ amounts to directing its edge of $`M`$
toward one end. The total $`t`$ at $`v`$ is a constant plus its
vertex label plus the sum of the chosen ends. Indeed the change
from low to high is the same at both ends of $`vu`$.

Consider a component of $`M`$ with set of values $`S`$. If it
is a tree we may leave any one value $`x`$ missing. Direct its
edges away from $`x`$. This uses each value of $`S`$ except $`x`$
once, with contribution

```math
\sum_{s\in S}s-x
```

to the sum of the chosen ends.

If the component has a cycle, split its edges into the forests in
the hypothesis and then into trees. Different trees in this split
cannot give a tie on an edge of $`G`$. Indeed the two neighbors
would be joined in the graph of the hypothesis, and their edges
would share the value at the tie. In each tree move its missing
value down the ordered set of values of that tree, one step at a
time. Do this for one tree after another. Each step strictly
increases $`t`$, and the number of steps is the number of edges in
the component, at least $`|S|`$. No more than $`|S|`$ distinct
totals at $`v`$ can be blocked by this component.

### Ordering the changes

For the components that are trees we get only $`|S|-1`$ steps.
We show that each such component blocks at most $`|S|-1`$ of the
totals along a suitable sequence of changes.

Start each missing value at the largest possible and the vertex
label at $`v`$ low. Make all the changes for the cyclic components
first. On a tree component avoid moving the missing value from
$`q`$ down to its immediate predecessor $`p`$ when $`t=p`$.
As long as two or more tree components have moves left, we can
always make a move. At most one is excluded since their sets
of values are disjoint. With only one tree left, if its next
move is excluded, raise the vertex label at $`v`$. Now $`t>p`$
and all remaining moves are safe. If the vertex label has not
yet been raised, raise it at the end.

Suppose a tree blocks $`t`$ at every value of $`S`$. At the
smallest such value its missing value must be larger, and at
the largest it must be smaller. So at two consecutive blocked
values $`p<q`$ the missing value changes from above $`p`$ to
below $`q`$. In between, including the two endpoints, it must
move from $`q`$ to $`p`$. This increases $`t`$ by $`q-p`$, so
it must do so starting at $`t=p`$, just what we avoided.

All totals at $`v`$ in the sequence are strictly increasing.
Each component blocks at most as many totals as it supplied steps.
We also have the starting total and one step for the vertex label.
At least two totals therefore work. $`\square`$

We may even fix some of the edges at $`v`$ in advance if their
other ends all get the same total $`c`$ and are pairwise
nonadjacent. Apply the theorem to the remaining neighbors, treating
the fixed vertices as outside vertices for the no-tie hypothesis.
Use one of the two completions avoiding $`c`$ at $`v`$.

### An obstruction to freezing the old labels

The assumption on repeated totals matters. Give a universal
vertex $`v`$ initial total zero and vertex gap one. On its five
neighbors take all edges except the edge between the two with
initial total two. With all old labels fixed, use these pairs
of possible totals in order.

```math
(0,1),\quad(1,2),\quad(2,3),\quad(2,4),\quad(3,4).
```

The lower totals give a proper assignment on the old graph.
To clear the value two we would have to use both three and four
on the middle pair, leaving no choice at the last vertex. Hence
the first two totals stay at zero and one. The only possible sets
of raised edges, indexed from one, are
$`\varnothing,\{4\},\{5\},\{3,5\}`$. The two choices at $`v`$
then give respectively $`(0,1),(2,3),(1,2),(2,3)`$. In each case
both are blocked. The example concerns extension with old labels
fixed. It leaves open how to choose those labels in an induction.

### Even the old vertex labels can be free

Freeing all the vertex labels still need not suffice. Take seven
pairs of vertices, indexed by $`i=0,\ldots,6`$, with all edges
between different pairs and none within a pair. Add a universal
vertex $`v`$. Fix all old **edge** labels at zero. At the first
and second vertices of pair $`i`$ give vertex lists $`\{i,a_i\}`$
and $`\{i,b_i\}`$, respectively, where

| $`i`$ | $`a_i`$ | $`b_i`$ |
| --- | --- | --- |
| $`0,1`$ | $`4`$ | $`6`$ |
| $`2,3,4`$ | $`0`$ | $`6`$ |
| $`5,6`$ | $`0`$ | $`2`$ |

Use $`\{0,1\}`$ at $`v`$ and on its edges to the first vertices,
and $`\{0,2\}`$ on its edges to the second vertices. With all new
edges low there is a proper old assignment using $`i`$ on pair
$`i`$.

In a proper completion the seven pairs must occupy disjoint sets
of totals in $`\{0,\ldots,8\}`$. The two vertices of a pair can
agree only at $`i`$, with both new edges low, as is seen from the
table. At most two pairs can have different totals, so the total
at $`v`$ is at most $`1+2(1+2)=7`$.

Thus one of the nine values must be missing on the pairs. At most
one pair can now have different totals. This brings the bound at
$`v`$ down to four. If $`v`$ has total $`i\le4`$, pair $`i`$
must be the exception. Its two vertices must use seven and eight,
since the other six pairs occupy all the other values except
$`i`$. But the first vertex in that pair gets at most five.

This graph itself satisfies the [cut criterion][cuts]. The issue
is which labels an extension is allowed to change.

## Two offset vectors

**Theorem 54.** Write $`G=H+v`$. Suppose one choice of labels on
$`H`$ distinguishes the old edges both when all new edges are low
and when they are all high. We can complete the labeling with at
least two distinct possible totals at $`v`$. If $`\deg v`$ is even
we may instead fix its vertex label arbitrarily and still complete.

For example, suppose the old problem is solvable for all vertex
offsets. We may join $`v`$ to any number of whole components of
$`H`$, using a common gap on the edges to each component. Indeed
we can absorb the low contributions into the old offsets. Raising
all the new edges translates each component by a constant. There
are no restrictions on the old gaps or on the gap at $`v`$.

We can allow a little more freedom. At each neighbor $`i`$ we
may use different vertex labels in the two solutions, keeping
the old edge labels fixed. If $`a_i>0`$ is the gap on $`vi`$ and
$`p_i,q_i`$ are the initial and final totals at $`i`$, require

```math
0\le q_i-p_i\le a_i.
```

The labels at nonneighbors must stay fixed.

### Choosing the time to raise the vertex label

Order the $`d`$ neighbors by $`p_1\ge\cdots\ge p_d`$. Raise the
new edges in that order, changing the old vertex label at $`i`$,
if necessary, at the step for $`vi`$. Every intermediate state is
proper on $`H`$. Indeed on an old edge from a changed neighbor
$`i`$ to an unchanged neighbor $`j`$ we have $`q_i\ge p_i>p_j`$.
Edges to nonneighbors are proper by the two given solutions.

Let $`t`$ be the initial total at $`v`$ with its own label low,
and $`b`$ its vertex gap. Put

```math
S_j=\sum_{i=1}^j a_i,\qquad
\lambda_i=p_i-S_{i-1}.
```

The $`\lambda_i`$ strictly decrease. Raise the vertex label
after the first $`h`$ edges, where $`h`$ counts the entries
$`\lambda_i\ge t+b`$. This gives $`d+2`$ strictly increasing
totals at $`v`$, including the initial one.

The difference between the totals at $`v`$ and $`i`$ increases
strictly at every step except possibly the step for $`vi`$, when
it does not decrease. It cannot be zero just before that step.
For $`i\le h`$ we have $`t<\lambda_i`$, and for $`i>h`$ we have
$`t+b>\lambda_i`$. Thus each neighbor blocks at most one of the
$`d+2`$ totals. This proves the first assertion.

With a fixed label at $`v`$, suppose all $`d+1`$ states are
blocked. Some neighbor $`i`$ blocks two consecutive states at its
own step. This forces $`\lambda_i`$ to equal the fixed starting
total, so there is only one such neighbor. Every other neighbor
must block one state, with no overlaps. The $`i-1`$ states before
the repeated tie have totals below $`p_i`$ and hence can be blocked
only by later neighbors. The $`d-i`$ states after it can be blocked
only by earlier ones, since the difference at each later neighbor
is already positive just after the repeated tie. So
$`i-1=d-i`$ and $`d`$ is odd. $`\square`$

### A case using the bipartite margin

Let $`H`$ be bipartite with parts $`C,N`$, and set $`a_i=0`$ at
nonneighbors of $`v`$. For $`i\in C`$ let $`d_i`$ be the minimum
of the gaps at $`i`$ and on the old edges incident to $`i`$.
The theorem applies if

```math
0\le a_i-a_j<d_i\qquad(ij\in E(H),\ i\in C).
```

Indeed solve with the new edges low by [Theorem 40][margin].
When we raise them all, a win at $`i`$ stays a win, and a loss
had margin at least $`d_i`$. Here the labels on $`N`$ may be
fixed. The new vertex may have neighbors in both parts.

### An obstruction to simultaneous choices

Given two arbitrary vectors of offsets $`p,q`$ on a graph, can
we choose the same labels so that the totals are proper both
after adding $`p`$ and after adding $`q`$? Adding a constant to
one whole vector does not matter. Thus we can take $`q-p`$ to
be nonnegative and interpret it as the gaps on a new star, with
zeros at nonneighbors.

The answer is **no**. Take $`K_5`$ on $`a,b,c,d,e`$ minus $`ab`$,
give every slot the list $`\{0,1\}`$, and use

```math
p=(0,1,0,0,0),\qquad q=(3,1,1,1,1).
```

Here is a finite check. Start with just the zero vector of
length five. For each vertex and then each edge, keep the current
set of vectors and take its union with its translate by the
indicator of the vertex or edge. This gives $`2508`$ possible
vectors $`s`$ before adding offsets. Keep only those with
$`s_c,s_d,s_e`$ distinct. For the first offset these three entries
must avoid $`s_a,s_b+1`$, leaving $`180`$ vectors. For the second
they must avoid $`s_a+2,s_b`$, leaving $`240`$. The two sets are
disjoint.

The relaxation in Theorem 54 works here. Raise the old edges
$`bc,ad,bd`$ and the vertices $`b,c,d`$ only. With the first
offset the totals are $`(1,4,2,3,0)`$. With the second, lower
the labels at $`c,d`$, giving $`(4,4,2,3,1)`$. The four neighbors
of the new vertex are $`a,c,d,e`$, with gaps $`3,1,1,1`$.

## Decreasing the old contributions

Even the relaxation in [Theorem 54][two-offsets] has an
obstruction. On $`K_4`$ with vertices $`a,b,c,d`$ and lists
$`\{0,1\}`$, change the offset at $`a`$ from $`-1`$ to $`1`$.
Keep the other offsets zero. A proper solution at both steps
can require changing labels away from $`a`$.

Indeed suppose we can only lower the label at $`a`$ or leave
everything unchanged. Let $`r`$ count high edges at $`a`$.
By complementing all labels and reversing the two steps we can
assume $`r\le1`$. The three other totals must be distinct.

- If $`r=0`$ they are in $`\{0,1,2,3\}`$. Depending on the two
  choices at $`a`$, they must avoid $`\{-1,1\}`$, $`\{0,2\}`$ or
  $`\{0,1\}`$. Only $`\{0,2,3\}`$ could remain, but totals zero
  and three would require opposite labels on their common edge.
- If $`r=1`$ they are in $`\{0,1,2,3,4\}`$ and must avoid
  $`\{0,2\}`$, $`\{1,3\}`$ or $`\{1,2\}`$. Each remaining triple
  contains four. This rules out zero and leaves only
  $`\{1,3,4\}`$. The four uses the unique high edge at $`a`$, so
  the three must have both its triangle edges high too. That
  leaves at least two at the last vertex.

Instead take high edges $`ab,bc`$ and high vertices $`a,b,c`$.
Lower the labels at $`b,c`$ when the offset changes. The two
vectors of totals are $`(1,3,2,0)`$ and $`(3,2,1,0)`$.

### A sequence of proper solutions

**Theorem 56.** In $`G=H+v`$ order the $`d`$ new edges arbitrarily
and write $`a_i`$ for the gap on edge $`i`$. Suppose the vertex
gap $`b`$ at $`v`$ satisfies

```math
b<a_i+a_j\qquad(i\ne j).
```

At step $`k`$, for $`0\le k\le d`$, set the first $`k`$ new edges
high and the others low. Suppose there is a sequence of solutions
proper on $`H`$ at these steps in which, at each neighbor of $`v`$,
the contribution from its vertex and its **old** edges is
nonincreasing. Then some step and some label at $`v`$ solve
List 1-2 on $`G`$.

*Proof.* Consider the $`2(d+1)`$ states $`(k,y)`$, where $`y`$
is zero or one according as the label at $`v`$ is low or high.
Group them by $`k+y`$. There are $`d+2`$ groups.

Index the neighbors by their new edges. Say neighbor $`i`$ blocks
a state if its total equals the total at $`v`$. With $`y`$ fixed,
the difference of the totals at $`v`$ and $`i`$ increases by at
least $`a_j`$ at step $`j\ne i`$, and does not decrease at
step $`i`$. Thus two blocked states with the same $`y`$ must
be at steps $`i-1,i`$.

If $`i`$ blocks $`(k,1)`$ and $`(l,0)`$, we must have $`l>k`$.
Between them the difference for the low label increases by
exactly $`b`$. At most one step other than $`i`$ can intervene.
Hence $`l=k+1`$ or $`l=k+2`$, with step $`i`$ among the two
steps in the latter case.

It follows that among all groups other than group $`i`$, neighbor
$`i`$ can block states in at most one. Indeed any two blocked
states in different groups must have one in group $`i`$. Also,
if it blocks both states of group $`i`$ it blocks nothing else.
In that case the difference for the low label increases strictly
even at step $`i`$.

Have each neighbor name the one other group it blocks in, if
there is one, and otherwise its own group. At least two groups
are unnamed. In an unnamed group $`i`$ only neighbor $`i`$ could
block anything, and it cannot block both states. In the two end
groups there is no corresponding neighbor. Thus every unnamed
group supplies a solution. $`\square`$

### Choosing the order during the sequence

**Theorem 65.** In the setting of Theorem 56, suppose that just
before each step the neighbor whose edge we are about to raise
has a largest current total among those whose edges are still low.
Then we can allow **any** vertex gap at $`v`$, and get at least
two possible totals there.

Indeed it suffices that the numbers $`\lambda_i`$ below occur in
nonincreasing order. Write $`p_i(k)`$ for neighbor $`i`$'s total
at step $`k`$ less the increment on its new edge, so that
$`p_i(k)`$ is nonincreasing in $`k`$. Set

```math
S_k=\sum_{j=1}^k a_j,\qquad
\lambda_i=p_i(i-1)-S_{i-1}.
```

The rule in the theorem gives
$`p_i(i-1)\ge p_{i+1}(i-1)\ge p_{i+1}(i)`$, so it even makes
the $`\lambda_i`$ strictly decreasing.

*Proof.* As in [Theorem 54][two-offsets], write $`t`$ for the
initial total at $`v`$ with the low vertex label. Raise that
label after the first $`h`$ edges, where $`h`$ counts the
$`\lambda_i\ge t+b`$. This gives $`d+2`$ strictly increasing
totals at $`v`$.

The difference from neighbor $`i`$ increases strictly except
possibly at step $`i`$, when it cannot decrease. Just before
that step the difference is

- $`t-\lambda_i<0`$ for $`i\le h`$,
- $`t+b-\lambda_i>0`$ for $`i>h`$.

Thus each neighbor blocks at most one total. $`\square`$

**Question.** Can we always choose the old solutions and the
edge order together to get such a sequence? This would prove
the full conjecture. To get the two totals it is enough to keep
the $`\lambda_i`$ equal to $`t+b`$ before those equal to $`t`$.
Indeed we can raise the vertex label anywhere separating the
two groups. No other value of $`\lambda_i`$ can give a tie just
before step $`i`$.

An arbitrary order really can fail to give a solution *along the
chosen sequence*. Take four independent neighbors with constant
old contributions, including the low edge labels, of $`0,3,2,5`$
in that order. Use $`t=0`$, $`b=2`$ and all $`a_i=1`$. At the
five steps the blocking neighbors are as follows.

| Label at $`v`$ | 0 | 1 | 2 | 3 | 4 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Low | 1 | 1 | 3 | 3 | 2 |
| High | 3 | 2 | 2 | 4 | 4 |

Reordering the same contributions from largest to smallest
satisfies the theorem.

### An equivalent obstruction

Fix the order. Consider the finite set of all old labelings,
preordered by the vectors of their old contributions on the
neighbors of $`v`$, coordinate by coordinate. Write $`x\le x'`$
for this comparison. There is no decreasing sequence as in
Theorem 56 if and only if we can assign to every old labeling
$`x`$ a failing step $`f(x)\in\{0,\ldots,d\}`$ such that

```math
x\le x'\ \Longrightarrow\ f(x)\ge f(x').
```

Failure at a step means that some **old** edge is tied there.

Indeed on a decreasing sequence $`x_0,\ldots,x_d`$ the map
$`k\mapsto f(x_k)`$ would be nondecreasing and have a fixed point,
by iteration from zero. Conversely, if there is no such sequence,
let $`f(x)`$ be the first step through which no proper decreasing
sequence can end at a labeling at least $`x`$. This function has
the required monotonicity. If $`x`$ itself worked at that step
we could append it to a sequence through the preceding step,
or start with it at step zero. This proves the equivalence.

## Unavoidable totals on a clique

Call a number *unavoidable* if every proper solution uses it at
some vertex. Take a clique on $`n\ge1`$ vertices with the same gap
at the vertices and edges. Scale the gap to one. Write $`p_i`$ for
the total at vertex $`i`$ with all choices low, including any fixed
offsets. Raising a label now adds one at each incident vertex.

**Theorem 57.** If the $`p_i`$ are not all congruent modulo one,
there is no unavoidable total. Otherwise take a median $`c`$ among
the $`p_i`$ and put $`L=\sum_i|p_i-c|`$. The unavoidable totals are
exactly

```math
\{c+j:j\in\mathbb Z,\ L<j<n-L\}.
```

For example, on ten vertices with eight initial zeros, one $`-1`$
and one $`2`$, precisely $`4,5,6`$ are unavoidable. The choice of
labels avoiding a given number can depend on that number.

### Two starting assignments

Number the vertices from one in nondecreasing order of $`p_i`$.
Think of a vertex label as the diagonal entry of a symmetric
zero-one matrix and of an edge label as the two corresponding
off-diagonal entries. The row sums are the increments over $`p`$.
The two rules

```math
i+j\ge n+2,\qquad i+j\ge n+1
```

for placing ones give row sums $`i-1`$ and $`i`$, respectively.
Either gives a proper assignment.

Suppose there is more than one residue class. To avoid a target
$`t`$, first use the first rule within its class, leaving all
edges to the other classes low. Pick one vertex outside the class.
Raise its edges to every vertex of the class now at or above $`t`$.
This skips $`t`$ and preserves distinctness. On the remaining
vertices sort again with the new offsets and use the first rule.
Different classes can never tie.

Henceforth subtract the median and take all $`p_i`$ integral.
We only have to consider an integer target $`t`$.

### A lower bound on the spread of the offsets

Let $`s_i`$ be the final totals. For disjoint sets $`A,B`$ of
sizes $`a,b`$ we have

```math
\sum_{i\in A}s_i-\sum_{i\in B}s_i\le a(n-b)+L.
```

Indeed the edges between the sets cancel. Each row in $`A`$ has
only $`n-b`$ remaining entries, and the offsets contribute at
most $`L`$.

Suppose the totals are distinct and avoid $`t`$. Let $`k`$ be
the number below $`t`$. If $`2k<n`$, take the largest $`k+1`$
and the smallest $`k`$ totals for $`A,B`$. The largest ones are
at least $`t+n-k,t+n-k-1,\ldots,t+n-2k`$ in descending order.
The smallest ones are at most $`t-1,\ldots,t-k`$ in descending
order. Thus the difference is at least
$`(k+1)(n-k)+t`$, giving $`L\ge t`$.

If $`2k>n`$, complement the matrix and negate the offsets, taking
$`s_i`$ to $`n-s_i`$. The same argument gives $`L\ge n-t`$.
If $`2k=n`$, take both sets of size $`k`$. Skipping $`t`$ gives
a difference of at least $`k(k+1)`$, so $`L\ge k`$.
In all cases $`L\ge\min(t,n-t)`$.

### Skipping a target

Conversely suppose $`L\ge\min(t,n-t)`$. By the same complementation
we can assume $`t\le n/2`$, so $`L\ge t`$. Let $`q,r`$ count
the negative and positive offsets, respectively. Neither exceeds
$`n/2`$.

If $`t<q`$, start with row sums $`i-1`$. Only a negative-offset
vertex could have total $`t`$. If one does, raise its diagonal
entry and those of all later vertices with the same offset.
These entries were zero, and the next larger offset leaves room
for the increase.

Now suppose $`q\le t`$. Split $`t=a+b`$ by taking

```math
a=\min\left(t,\sum_{p_i<0}|p_i|\right),\qquad b=t-a.
```

Thus $`q\le a`$ and the positive offsets sum to at least $`b`$.
We first use reduced offsets and aim for totals

```math
1,\ldots,n\quad\text{with one subtracted at positions }1,\ldots,t.
```

Reduce the negative magnitudes to positive integers summing to
$`a`$ and the positive ones to positive integers summing to
$`\max(b,r)`$. In each group retain one per vertex, then retain
as many further units as needed, starting at the smallest original
magnitudes, working outwards from the median. The discarded
**signed** offsets are nondecreasing in vertex order. On restoring
them, the negative ones are confined to the first $`t`$ positions
and the positive ones to the last $`n-t`$. Hence the desired totals
will remain strictly increasing and still skip $`t`$.

Here is how to get the desired totals with the reduced offsets.
First imagine the $`a`$ negative units spread one each over the
first $`a`$ vertices and the $`\max(b,r)`$ positive units spread one
each over the last $`\max(b,r)`$ vertices. Start with row sums
$`i`$. Lower the edges

```math
(a+j,n+1-j)\qquad(1\le j\le b)
```

and the diagonal entries at $`n+1-j`$ for $`b<j\le r`$.
All were high. The first $`t`$ totals have dropped by one, and
all other totals equal their indices.

### Concentrating the units

To put the negative units at their intended vertices, move the
units at $`q+1,\ldots,a`$ in this order to the first $`q`$ vertices,
as required. When moving a negative unit from $`i`$ to $`j`$ we
must transfer one unit of row sum from $`i`$ to $`j`$ to preserve
both totals. Row $`i`$ still has sum $`i`$, and row $`j`$ has sum
at most $`q+(i-q-1)=i-1`$.

Such a transfer is always possible between rows of strictly
decreasing sums. Their common edge cancels. Either the two
diagonal entries allow the transfer, or some third vertex has
a high edge to the first and a low edge to the second. Swap
the two labels in question. No other row sum changes.

If $`b>r`$, concentrate the positive units in the same way on the
last $`r`$ vertices. In reverse order the last $`b`$ row sums are
$`n-1,\ldots,n-b`$, so after complementing the matrix the very
same transfers apply. Complement back. This proves the construction
and the theorem. $`\square`$

## Choosing the new edges first

Here is another possible induction on $`G=H+v`$. Mark the
neighbors of $`v`$ in $`H`$. Can we fix the labels of the new
edges so that for **each** real number $`t`$ there is a proper
solution on $`H`$ avoiding $`t`$ on the marked vertices?
The old labels may depend on $`t`$. A positive answer would even
allow the vertex label at $`v`$ to be fixed.

**Theorem 58.** The answer is yes if $`H`$ is a disjoint union
of cliques with a common gap internally in each clique. The gaps
on the new edges are arbitrary.

*Proof.* Work separately on each clique and scale its gap to one.
Among the choices on the new edges minimize the largest multiplicity
of any initial total $`p_i`$, including the new edge contributions.
If the target is avoidable on the entire clique, use Theorem 57.

Otherwise $`L<\lfloor n/2\rfloor`$ and the offsets are congruent.
At least $`n-L`$ vertices have offset $`c`$. None of those vertices
is marked. Indeed changing its new edge would lower the largest
multiplicity, since $`n-L>\lceil n/2\rceil`$. Now use row sums
$`i-1`$ in order of increasing offset. At most $`L`$ vertices
are below the median and at most $`L`$ above. Accordingly each
marked vertex has total below $`c+L`$ or at least $`c+n-L`$.
This avoids every unavoidable target on the marked
vertices. $`\square`$

In particular we can attach these cliques to **any** vertex $`v`$
of a graph satisfying List 1-2 for arbitrary offsets, joining any
subset of each clique to $`v`$. First fix the joining edges, then
solve on the original graph with their contributions included.
Finally use its total at $`v`$ as the target on each clique.

### Why the choice matters

Even with all gaps one, we cannot always start a prescribed
vertex and **all** its incident edges low, or all high. For any
$`k\ge1`$ take two disjoint cliques of size $`2k`$, join them by
a matching of size $`k-1`$, and add a vertex $`v`$ adjacent to
everyone. The graph is $`k`$-connected. If we delete $`v`$ and
fewer than $`k-1`$ other vertices, a matching edge remains.

Give $`v`$ initial total zero and give the two cliques initial
totals $`-k`$ and $`3k`$, respectively. With all choices at $`v`$
low, the first clique must use zero. Indeed the matching adds
one at at most $`k-1`$ vertices, so the median stays $`-k`$ and
$`L\le k-1`$. With all choices at $`v`$ high, the same argument
forces $`4k+1`$ in the second clique, again the total at $`v`$.

Instead raise just the edges from $`v`$ to the second clique,
leaving the matching low. This gives $`2k`$ at $`v`$, strictly
between the ranges of the two cliques. Either starting assignment
from Theorem 57 works inside each clique.

## Attaching cliques with arbitrary gaps

**Theorem 59.** We can drop the common gap hypothesis in
[Theorem 58][edges-first]. In fact, pair the marked vertices of
each clique in any way, with at most one left over per clique.
In each pair fix one of the two joining edges arbitrarily.
Fix the joining edge at a leftover vertex arbitrarily as well.
We can choose the remaining joining edges so that the following
holds.

Give each pair its own forbidden total and each leftover vertex
its own forbidden total, **after** all joining edges are fixed.
There is a proper solution on the cliques avoiding the assigned
totals at all marked vertices.

For attachment at one vertex, use its final total for all these
targets. Thus a graph satisfying List 1-2 for arbitrary offsets
still does so after attaching a clique by any set of edges from
one old vertex. We can repeat the operation with a different
old vertex each time.

### A finite difference test

In a graph $`H`$ with marked set $`S`$, form

```math
F(z)=D_H(z)\prod_{i\in S}z_i,\qquad
D_H(z)=\prod_{ij\in E(H)}(z_i-z_j).
```

Write $`X_H`$ for the list of forms $`z_i`$ and $`z_i+z_j`$
corresponding to old vertices and edges. For a sublist product
$`Q`$ put $`R=Q(\partial)F`$. Suppose there are disjoint pairs
$`M`$ in $`S`$ such that

```math
R(z)=C\prod_{ij\in M}(z_i-z_j),\qquad C\ne0.
```

Then we can choose the joining edges in advance for **one common
target** on $`S`$. To allow a separate target per pair and per
leftover, with any number of leftovers, use the extra condition
below.

Indeed, with targets $`t_i`$ equal within each pair, we need a
nonzero value of

```math
F_t(z)=D_H(z)\prod_{i\in S}(z_i-t_i)
```

at the vector of totals. Require $`Q(\partial)F_t=R`$ for all
allowed targets. For a common target this follows by translating
every variable by the same amount. We verify it for separate
targets on a clique below.

Fix every old slot outside $`Q`$ arbitrarily. For each slot of
$`Q`$ take the difference between high and low evaluations of
$`F_t`$ divided by the gap. By the fundamental theorem of calculus
the iterated difference is the average of $`R`$ with those old
slots varying independently over the intervals between their
labels. It is independent of the targets.

Keep one joining edge per pair free. In this average the coefficient
of the product of their labels is $`\pm C`$. Indeed each label
appears in just the corresponding difference. Thus we can make the
average nonzero by choosing those labels from their lists, by
multilinear interpolation. For every choice of targets some term
in the iterated difference is then nonzero, as needed.

### Getting the pairs on a clique

Take $`H=K_n`$. Write $`s=|S|`$, $`T=V(H)\setminus S`$,
$`k=\lfloor s/2\rfloor`$ and $`l=\lfloor |T|/2\rfloor`$.
In addition to the $`k`$ prescribed pairs $`M`$, take a matching
$`N`$ of size $`l`$ on $`T`$ and choose one end of each edge of
$`N`$. Use

```math
Q=\prod_{i\in S}z_i
  \prod_{i\text{ chosen}}z_i
  \prod_{ij\notin M\cup N,\ i<j}(z_i+z_j).
```

The degree of $`Q(\partial)F_t`$ is at most $`k`$. It changes
sign on exchanging the ends of any pair of $`M`$. Indeed $`Q`$
is invariant under the exchange, and the Vandermonde factor in
$`F_t`$ changes sign. Thus the derivative is divisible by the
product of the $`k`$ differences. Its part of degree $`k`$ comes
only from $`F`$, so the scalar $`C`$ is independent of all targets.

It remains to show that

```math
\left\langle F,Q\prod_{ij\in M}(z_i-z_j)\right\rangle
=2^k C\ne0
```

using the [differentiation pairing][cuts]. As in the
[clique calculation](#cliques), the exponents from the Vandermonde
are a permutation of $`0,\ldots,n-1`$. Each such indegree vector
comes from a unique order. Write the ranks as $`1,\ldots,n`$ in
order of increasing indegree. The two copies of $`\prod_{i\in S}z_i`$
in the pairing turn the factorial weight into

```math
\left(\prod_{j=0}^{n-1}j!\right)\prod_{i\in S}\,\mathrm{rank}(i).
```

An order contributes its permutation sign, with an additional
sign for each pair of $`M`$ according to which end comes later.
On $`N`$ the chosen end must come later.

Fix the set of ranks occupied by $`S`$. Within the subsequence
on $`S`$ inspect consecutive positions in pairs, swapping the
first two occupants who are not partners. This reverses the sign
and preserves every pair order. Do the same within $`T`$. The
surviving orders have intact pairs on each side with any leftover
last on its side. Permuting blocks of size two preserves sign.
Exchanging partners in $`M`$ changes two signs. Thus all
$`2^k k! l!`$ survivors contribute with the same sign.

Up to a fixed sign the shuffle of the two subsequences contributes
$`(-1)^{\sum_{i\in S}\,\mathrm{rank}(i)}`$. After summing over
the rank sets, the only factor still in question is therefore

```math
c_{n,s}=[x^s]\prod_{j=1}^n (1+(-1)^j jx).
```

### The alternating ranks

In fact $`c_{n,2a}`$ has sign $`(-1)^a`$ and $`c_{n,2a+1}`$ has
sign $`(-1)^{n+a}`$ whenever the index is in range. Induct on $`n`$
using

```math
c_{n,s}=c_{n-1,s}+(-1)^n n c_{n-1,s-1},
```

with out-of-range coefficients zero and $`c_{0,0}=1`$.
At even indices the two terms agree in sign when both are present,
so the absolute values are nondecreasing in $`n`$. At an odd index
$`2a+1`$ the terms oppose each other. The first term has magnitude
at most $`(n-1)|c_{n-2,2a}|`$ when present, by the preceding
recursion and the signs already proved. This is strictly less
than $`n|c_{n-1,2a}|`$. Thus the second term wins. This proves
nonvanishing and finishes Theorem 59. $`\square`$

## Attaching small graphs

**Theorem 60.** Let $`H`$ be connected on at most eight vertices
and let $`S`$ be any nonempty set of its vertices. Join the vertices
of $`S`$ to a new vertex $`v`$. With arbitrary two-element lists,
we can fix the joining edges so that **for every real $`t`$** we
can solve on $`H`$ avoiding $`t`$ on $`S`$.

Thus we can attach $`H`$ at any vertex of a graph already satisfying
List 1-2 for arbitrary offsets. We even preserve the existence of a
nonzero squarefree coefficient. This gives List 1-2 on all graphs
whose blocks have order at most nine, with the label of one vertex
per component fixed arbitrarily. Indeed build outwards from that
vertex one block at a time. Removing the attachment vertex of the
block leaves a connected graph, including a singleton for a bridge.
By [Theorem 59][attach-cliques] we can also allow clique blocks of
arbitrary order.

### A criterion for arbitrary order

Use $`F=D_H\prod_{i\in S}z_i`$ as before and put
$`d=|E(H)|+|S|`$. For a product $`Q`$ of distinct old slots write
$`R_Q=Q(\partial)F`$. Suppose some linear combination

```math
R=\sum_Q c_Q R_Q,\qquad \deg Q=d-r,
```

is invariant under common translations and has a nonzero
squarefree term supported on $`S`$. This includes a nonzero
constant when $`r=0`$.

This already suffices for a **squarefree coefficient**, even
when attaching $`H`$ to an old graph at $`v`$. To see this,
first consider only the factors for the edges of $`H`$ and
the joining edges. They form $`F`$ at the totals in $`H`$ with
the total at $`v`$ subtracted from every entry. Apply the
combination of derivatives in the internal labels specified
by the products $`Q`$. This gives $`R`$ at those arguments, so
the subtraction drops out. Set the internal labels to zero.
We are left with $`R`$ evaluated at the joining labels on $`S`$
and zeros elsewhere. Extract the given squarefree term. In the
full graph take also the old squarefree monomial at the other
side of the attachment. Its degree accounts for every old
factor, so none of them can contribute a joining label.

For the stronger statement about choosing the joining edges
**first**, one product $`Q`$ suffices if $`R_Q`$ itself passes
the criterion. Indeed use the iterated difference from Theorem 59
with a common target. The average is independent of the target
and has the same top-degree terms in the joining labels as $`R_Q`$
restricted to $`S`$. Apply the Nullstellensatz. With a linear
combination we must check that the lower terms in the averages
do not reintroduce the target.

### One extra degree

Pair vertices of $`S`$ with identical closed neighborhoods in $`H`$,
forming a matching $`M`$ of size $`k`$. Write
$`B=\prod_{ij\in M}(z_i-z_j)`$. Use products $`Q`$ which are
invariant under exchanging partners and which all use the same
slots incident to vertices covered by $`M`$. As in Theorem 59,
the derivatives are divisible by $`B`$.

1. In degree $`d-k`$ for $`Q`$, one nonzero derivative suffices.
2. In degree $`d-k-1`$ write $`R_Q=B\ell_Q`$ for linear forms
   $`\ell_Q`$. It suffices that their span contain a form $`\ell`$
   with $`\ell(\mathbf1)=0`$ and a nonzero coefficient at some
   unpaired vertex of $`S`$. The product $`B\ell`$ then has the
   required squarefree term.

For the second test take the same combination of normalized
iterated differences, fixing each slot outside its product at
its low label. The average for $`Q`$ uses

```math
B(z)\big(\ell_Q(z)-t\ell_Q(\mathbf1)\big).
```

The average of $`B`$ is the same for every product since the
slots affecting it are the same. The terms in $`t`$ therefore
cancel. The top-degree argument again fixes the joining labels
independently of $`t`$.

### Finite verification

Here are counts with all nonempty marked sets on one representative
of each connected graph. The first test column counts failures
with the initial product below. The last column counts those still
left after varying the product and allowing one extra degree.

| Order | Marked graphs | First test failures | Remaining |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 0 |
| 2 | 3 | 0 | 0 |
| 3 | 14 | 0 | 0 |
| 4 | 90 | 13 | 0 |
| 5 | 651 | 74 | 0 |
| 6 | 7,056 | 876 | 0 |
| 7 | 108,331 | 8,763 | 0 |
| 8 | 2,834,835 | 125,088 | 1 |

To reproduce the calculation use `geng -qc n`. In each class of
identical closed neighborhoods pair as many marked vertices as
possible and separately as many unmarked vertices as possible.
These give $`M,N`$ respectively. The initial product is the one
from Theorem 59, using just the edges of $`H`$. Choose either end
of each edge of $`N`$. Permutations within a class are automorphisms,
so one can also group the marked sets by their sizes in the classes.

Try products obtained from this initial product by adding at most
one unused vertex slot, deleting at most one original vertex slot
and deleting at most one edge slot. Keep the slots incident to
$`M`$ unchanged, and use only the two indicated degrees.
For the linear test form rows consisting of $`\ell_Q(\mathbf1)`$
and the coefficients at unpaired marked vertices. Check whether
the rank exceeds the rank of the first column.

All these checks can use integers. Expand $`F`$ and apply the
derivatives one slot at a time, using the sum of the two endpoint
derivatives for an edge slot. To extract the scalar or the linear
form apply also $`B(\partial)`$, giving a factor $`2^k`$.
Indeed $`\ell_Q`$ is symmetric in each pair. Equivalently pair
$`F`$ with $`QB`$ or, for the linear coefficients, with $`QBz_i`$.

The last graph is a clique on $`a,b,c,d`$ with a private leaf
$`a',b',c',d'`$ at each vertex. All eight vertices are marked.
Take every slot except the edge slots $`aa',bb'`$. The quadratic
$`R_Q`$ changes sign on exchanging $`a,b`$ together with their
leaves, and likewise for $`c,d`$. Hence it is a sum of products of
one difference from each of the two groups, so is translation
invariant. The coefficient of $`z_a z_{c'}`$ has absolute value
$`3456`$, by the same differentiation rule. The single-product
test applies. $`\square`$

**Open step.** Does the translation-invariant combination in the
criterion exist on every connected marked graph? This would
suffice for the full conjecture. Delete any vertex and apply
the criterion to each remaining component, marking the neighbors
of the deleted vertex.

## Separate targets on trees and cycles

**Theorem 61.** Let $`H`$ be a tree or a cycle, with two distinct
real choices per vertex and edge. At **any one** specified vertex
$`r`$ give two choices of an extra offset. We can fix that offset
so that, for **every** subsequent assignment of one forbidden
total per vertex, there is a proper solution avoiding them all.

If one vertex has no forbidden total, we need no extra choice of
offset anywhere.

In particular we can add $`H`$ to any graph satisfying List 1-2
for arbitrary offsets, with at most one edge from each vertex of
$`H`$ to the old graph. The old endpoints can be arbitrary. If
everyone has such an edge, choose any one to supply the extra
offset. Fix all other joining edges arbitrarily. After choosing
the offset, solve on the old graph, then use the old endpoint
totals as the forbidden totals.

Even for a single edge with lists $`\{0,1\}`$ throughout, we
cannot just drop the extra offset if both vertices have targets.
Every proper solution has a total of one at one of its ends.

### Using the next coefficients

Write $`F=D_H\prod_i z_i`$ and let $`d`$ be the number of
vertex and edge slots of $`H`$. For each slot $`g`$ take the
product $`Q_g`$ of all the other slots in $`X_H`$. Form rows
indexed by the vertices, with entries

```math
V_{ig}=\langle F/z_i,Q_g\rangle,\qquad
D_{ig}=\langle\partial_i F,Q_g\rangle.
```

If the coefficient using all $`d`$ slots is nonzero, no extra
offset is needed, even with all vertices marked. Otherwise we
claim that every $`V_i`$ is nonzero and, for every $`r`$,
$`D_r`$ lies outside the span of the $`V_i`$ over the reals.

The first claim gives the assertion with no target at $`i`$ by
the Nullstellensatz. For the second take a column combination
annihilating all $`V_i`$ but not $`D_r`$. Apply that combination
of [normalized differences](#a-finite-difference-test) to
$`D_H\prod_i(z_i-t_i)`$, fixing each omitted slot at its low
label. The derivatives have order $`d-1`$, so the only dependence
on the targets is through the constants $`-\sum_i t_i V_{ig}`$.
These cancel. The result is affine in the extra offset at $`r`$
with nonzero slope given by the combination on $`D_r`$. We can
therefore choose the offset in advance.

On an even cycle the top coefficient works. On an odd cycle
the [cycle calculation](#cycles-of-cubic-vertices) below gives
both claims, using rotation to take any $`r`$.

### Selecting the vertex on a tree

Use the [path pairing](#the-rank-calculation) below, working
modulo three. Write $`p_i,p_e`$ for the vertex and edge indicators
on paths, $`q_i`$ for the multiplicity of $`i`$ among the two
ends, and $`q_u=\sum_i u_i q_i`$ for a vector $`u`$.
Thus $`2p_i=q_i+\sum_{e\ni i}p_e`$. The signs $`\chi_i`$ of the
two parts sum to zero since the top coefficient vanished.

In this pairing $`V_i`$ is represented up to a nonzero factor
by $`p_i`$, and $`D_r`$ by $`q_r`$. Indeed the surviving terms
of $`F`$ are indexed by a root $`a`$ of exponent one, with all
other exponents two. Differentiating at $`r`$ and pairing leaves
the same factorial weight $`2^{n-1}`$ for every root, where
$`n=|V(H)|`$. Thus the entry is proportional to

```math
\sum_a\chi_a p_g(a,r)=\chi_r\langle q_r,p_g\rangle.
```

For $`a=r`$ this uses $`-2=1`$ in the field.

Call an edge active when the signs on either side sum to a
nonzero element. Every vertex touches an active edge. We show
that the $`n`$ rows represented by the $`p_i`$, together with
the row represented by $`q_r`$, are independent.

Suppose $`\sum_i 2u_i p_i-cq_r`$ pairs to zero with every column.
By the endpoint identities in the path pairing, testing against
all $`q_v`$ gives

```math
u_i+u_j=0\quad(ij\text{ active}),\qquad
\sum_i\chi_i(u_i-c\mathbf1_{i=r})=0.
```

Indeed the active edge pairings and the signed sum are independent
functionals of $`v`$. An inactive edge pairs to zero with every
column. For two distinct edges the pairing is the product of the
signed sums on their two outer sides, and for one edge paired
with itself it is the product on the two sides. Testing against
each active edge now gives

```math
\sum_{i\in A}\chi_i(u_i-c\mathbf1_{i=r})=0
```

on either side $`A`$ of that edge. By subtraction this holds
on every component of the inactive edges, including singletons.

Form a bipartite graph on the components of the active edges
and the components of the inactive edges, including isolated
vertices on both sides. Each original vertex gives an edge
between its two components. This graph is connected with $`n`$
edges and $`n+1`$ vertices, so it is a tree.

On an active component $`\chi_i u_i`$ is constant. Thus each
active component carries a value, and at every inactive component
the neighboring values sum to zero except possibly at the one
containing $`r`$. Root the tree there. Every active component
has degree at least two. A deepest active component of nonzero
value would therefore violate the equation at one of its children.
Hence $`u=0`$ and then $`c=0`$. This proves independence modulo
three and hence over the reals, as required. $`\square`$

## One cycle with trees attached

**Theorem 62.** The conclusion of [Theorem 60][attach-small] holds
for a connected graph $`H`$ with just one cycle, of arbitrary order.
Thus given a marked set $`S`$ we can fix the edges from $`S`$ to
one old vertex before we know its total. At most one of those
edges needs a special choice. We also preserve the existence of
a nonzero squarefree coefficient.

In particular this gives List 1-2 on any graph that becomes a
pseudoforest on deleting a vertex, even prescribing the label at
that vertex. Here a pseudoforest is a graph with at most one cycle
per component. Use [Theorem 61][attach-trees] on tree components.

### Reduction to a rank of two

If the cycle is even, we may forbid one arbitrary total per vertex
with no extra offsets. Modulo cubes over $`\mathbb F_3`$ the
polynomial $`F=D_H\prod_i z_i`$ has just the term with all powers
two, with coefficient $`\pm2`$. Indeed directing each edge toward
the variable chosen gives indegree one everywhere, with two
choices on the cycle and all other edges pointing away from it.
Use the [injectivity argument](#connected-sets-of-negative-weight).

If some cycle vertex $`j`$ is unmarked, use $`F/z_j`$ instead.
Choose any other cycle vertex as a source and direct both arcs
toward $`j`$, keeping the other edges outward. This orientation
is unique with its indegrees and every exponent is at most two.
Again the same argument applies.

So suppose the cycle is odd and entirely marked. Prune unmarked
leaves until all leaves are marked. We may fix the pruned edge
labels arbitrarily and put the leaves back in reverse order by
choosing their vertex labels. For coefficients use the vertex
variable of each pruned leaf in its edge factor in deletion order.

Use $`F`$ on the remaining graph, imposing the same target at
**every** vertex, even unmarked ones. In the notation of Theorem 61
we show that the rows $`D_i`$ for cycle vertices and leaves have
rank at least two. A column combination can then kill
$`\sum_i V_i=\sum_i D_i`$ without killing all these rows. The
equality follows by differentiating in the common translation
direction. The normalized differences from Theorem 61 now allow
one joining edge to be chosen independently of the target, with
all others fixed arbitrarily.

For squarefree coefficients use the same combination as in
[Theorem 60](#a-criterion-for-arbitrary-order), including the
extra factors at unmarked vertices. If a product has a nonzero
squarefree coefficient, each factor has one, by working modulo
the squares of all slots.

### Three numbers at a root

Index the cycle clockwise, and root the attached trees at the
cycle vertices. Use $`z_u-z_v`$ on an edge from a child $`u`$ to
its parent $`v`$, and $`z_j-z_{j+1}`$ on cycle edges. Recall
that

```math
D_{ig}=\langle F,z_iQ_g\rangle.
```

In ordinary branches the orientations on the two sides of this
pairing agree, by peeling leaves. For a rooted tree let
$`A,B,C`$ be its signed sums of factorial weights with $`0,1,2`$
extra incoming edges at the root, respectively. More precisely
the weights include the vertex factors of $`F`$, so with child
trees indexed by $`h`$ the three numbers are

```math
M(q)=\sum_k (1+q+k)!\,[x^k]\prod_h(B_h-A_hx),
\qquad (A,B,C)=(M(0),M(1),M(2)).
```

An edge pointing into the root contributes $`-A_hx`$. An edge
pointing away contributes $`B_h`$. Thus $`B`$ is prime to three
by induction, and $`C`$ is a multiple of three.

Write $`a=A/B`$ and $`c=C/(3B)`$ modulo three. If $`s_1,s_2`$
are the first two elementary symmetric functions of the child
values $`a_h`$, the formula gives

```math
a=(1+s_1)/2,\qquad c=1-s_1-s_2.
```

Call a root flexible if deleting one child tree changes $`c`$.
At a root that is not flexible **both $`a,c`$ are nonzero**.
Indeed the change on deleting $`h`$ is
$`a_h(1+s_1-a_h)`$. If all changes vanish, all nonzero child
values equal $`1+s_1`$. If there are $`k`$ of them,
$`(1-k)(1+s_1)=1`$, so $`k`$ is zero or two modulo three.
Substitution gives $`c=1`$ or $`-1`$, respectively.

### Two columns at each cycle vertex

Let $`Y_j`$ denote the column omitting the vertex slot at $`j`$,
and $`E_j`$ the column omitting the cycle edge from $`j`$ to
$`j+1`$. Use the columns

```math
L_j=Y_j-E_j,\qquad R_j=Y_j-E_{j-1}.
```

Divide all entries by $`3\prod_k B_k`$, the product taken over
the cycle. In the following calculations we need only entries
with row and column at different cycle vertices. These entries
are integral at three, so we can reduce them modulo three.

Start the numbering at $`j=0`$ and write $`l`$ for the cycle
length. For the ordinary row at $`1\le i<l`$ the two entries are

```math
a_0\sum_{k=1}^{i}(-1)^k c_k,\qquad
a_0\sum_{k=i}^{l-1}(-1)^k c_k. \tag{26}
```

Here is a derivation. On the signed side let $`x_k=1`$ mean
that edge $`k`$ points clockwise. The two cyclic orientations
cancel since they have the same indegrees and opposite signs.
For $`Y_0`$ the plus side must move one unit of indegree from
$`i`$ to zero. Thus it reverses a directed path from zero to
$`i`$. There is one contribution per such path, including both
if both arcs work.

For $`E_0`$ instead, fill the omitted edge back in. Its head must
send one unit along the remaining path to $`i`$, possibly a path
of length zero. If its head is 1 this counts the clockwise paths
in $`Y_0`$. If its head is zero this counts just the counterclockwise
paths with $`x_0=0`$. Hence $`L_0`$ counts counterclockwise paths
with $`x_0=1`$, so zero is a source. Likewise $`R_0`$ counts
clockwise paths with zero a source.

Each sink contributes a factor divisible by three, so after
division only one sink $`k`$ remains. The first $`k`$ edges
point clockwise and the rest counterclockwise. The two path
conditions give exactly the ranges in (26).

### Changing a row or a column

At a flexible vertex $`i`$ we can also use a row giving at
$`L_0,R_0`$ the entries

```math
a_0(-1)^i,\qquad a_0(-1)^i. \tag{27}
```

Indeed choose the child whose deletion changes $`c_i`$, and
use the row at a leaf of that child tree. The signed side must
send the unit down the path from $`i`$ to the leaf, and the plus
side reverses it. This follows by counting indegrees in each
subtree along the path. Thus at $`i`$ we use the weights with
that child tree deleted. The path below contributes a common
factor prime to three, a product of $`B`$ values for the trees
left at its vertices after removing its edges. Divide out this
factor and normalize the new $`B_i`$ to the old one. Subtract the
old row. In (26) only $`c_i`$ changes, giving (27) after rescaling.

At **every** cycle vertex $`j`$ we can form a column $`Z_j`$
giving the sum of the two entries in (26) or (27) with $`a_j`$
replaced by one. For $`a_j\ne0`$ use $`(L_j+R_j)/a_j`$.
Otherwise choose a child $`h`$ with $`a_h\ne0`$, which exists
since $`1+s_1=0`$. Use the column omitting its vertex slot.
Now the signed path from $`h`$ to the row starts by going up to
$`j`$. At $`j`$ the weights for zero or one incoming cycle edge
become $`-A_h B'`$ and $`-A_h C'`$, respectively, where the
prime indicates deletion of that child tree. The first is a
unit modulo three, the second vanishes modulo three. The path
requires an outgoing cycle edge at $`j`$. Since a cycle sink
already accounts for the factor three, only a source at $`j`$
survives, with both paths counted when applicable. Rescaling
by the unit $`-A_h B'/B_j`$ gives the claimed column.

### Finding the rank

Suppose the rank were at most one over the rationals.

If no vertex is flexible, each $`L_j`$ is nonzero at row $`j+1`$.
Hence all rows and columns of this submatrix are nonzero modulo
three off the diagonal somewhere. If an off-diagonal entry were
zero modulo three, use the nonzero entries in its row and column
to contradict rank one. For this argument the diagonal entries
of the ordinary rows are also integral at three, since the cyclic
orientations cancel and every other orientation has a sink.
In particular (26) at $`i=j+2`$ forces $`c_{j+1}\ne c_{j+2}`$
at every step, impossible with two nonzero values on an odd cycle.

Suppose there is a flexible vertex and some vertex $`j`$ that
is not flexible. Number from $`j=0`$. At the flexible row (27)
the columns $`L_0,R_0`$ agree and are nonzero. Thus (26) must
also agree in its two entries for every $`i\ne0`$. Comparing
successive equations gives $`c_i=c_{i+1}`$ for $`1\le i<l-1`$.
The first equation then forces all these $`c_i`$ to be zero.

This leaves at most one vertex that is not flexible, including
the case where all are flexible. Use (27) wherever possible.
At the possible exception use (26) divided by its nonzero $`c_i`$.
On the columns $`Z_j`$ the resulting off-diagonal entries are
$`2(-1)^{d(j,i)}`$, where $`d`$ is clockwise distance. These
are nonzero and skew-symmetric since $`l`$ is odd. On any three
indices the two products around the triangle have opposite signs,
whereas rank one makes them equal. This contradiction finishes
the proof. $`\square`$

## Two forbidden differences on a tree

**Theorem 55.** The simultaneous question has a positive answer
on forests. More generally, orient the edges of a forest and
for each $`ij`$ forbid any two real values of $`s_i-s_j`$.
There are choices from arbitrary two-element lists at the
vertices and edges avoiding all the forbidden values.

*Proof.* Work on one tree $`T`$ with at least one edge. The
product of the two affine factors per edge has top part
$`D_T(s)^2`$, where $`D_T(z)=\prod_{ij\in E(T)}(z_i-z_j)`$.
We prove that a squarefree coefficient is nonzero modulo three.
The Nullstellensatz then applies over the reals.

As in the [pairing argument][cuts], use the inner product
$`\langle f,g\rangle=g(\partial)f(0)`$. A squarefree coefficient
is a pairing of $`D_T^2`$ with a product of distinct slots,
using $`z_i`$ for a vertex and $`z_i+z_j`$ for an edge.

Take a leaf $`l`$ with neighbor $`r`$ and let $`U=T-l`$. Write

```math
Q_U=\prod_{i\in V(U)}z_i\prod_{ij\in E(U)}(z_i+z_j).
```

Subtract the two tests omitting, respectively, the leaf vertex
and the leaf edge. The difference of the test products is
$`(z_l+z_r)Q_U-z_lQ_U=z_rQ_U`$. Thus the difference of the
coefficients is

```math
\langle D_T^2,z_rQ_U\rangle
=\langle z_r^2 D_U^2,z_rQ_U\rangle,
```

since only the terms free of $`z_l`$ can contribute.

Modulo three we can discard cubes in this pairing, since monomials
pair with their factorials. Modulo the cubes,

```math
z_r^2D_U^2=\prod_{i\in V(U)}z_i^2.
```

Indeed start at $`r`$ and take the edges in order away from it.
Once the parent is squared, the corresponding factor can supply
only the square of the child. On the other side the same monomial
has coefficient one, by directing all edges away from $`r`$.
Hence the difference is $`2^{|V(U)|}`$ modulo three, as required.
$`\square`$

### Contracting the edges with two constraints

More generally let $`F`$ be the edges with two forbidden values
and put one forbidden value on every other edge of a graph $`H`$.
Suppose $`F`$ is a forest. Contract its edges, retaining all
other edges with multiplicity. If the graph polynomial of the
result is nonzero modulo three and the cubes of the variables,
all the constraints can be met. A loop makes this test fail.
For instance a loopless 2-degenerate contraction works, counting
multiplicity in the degrees.

For a component of $`H`$ containing a cycle, consider
$`D_H D_F`$ modulo three and the cubes. Change coordinates to
the differences along $`F`$ and one root coordinate per tree.
This is invertible, and cubes map to sums of cubes. All the
difference coordinates are already squared. In the remaining
factors we must therefore identify vertices in the same tree,
leaving exactly the graph polynomial of the contraction. The
[injectivity argument](#connected-sets-of-negative-weight) now
gives a nonzero squarefree coefficient. For a tree component
we can use Theorem 55 directly. For the 2-degenerate case take
the leading monomial in a deletion order.

## A density bound for List 1-2

**Theorem 3.** If every nonempty subgraph of $`G`$ has average degree
less than $`28/9`$, then $`P_G=P`$ has a nonzero squarefree coefficient.
In particular, the List 1-2 Conjecture holds for these graphs. This
includes all graphs of maximum average degree at most three.

Call a graph *good* if its polynomial has such a coefficient. This
property holds component by component. We work modulo three to certify
that certain integer coefficients or minors are nonzero. The final
application of the Nullstellensatz is over the reals.

### Proof sketch

Take a counterexample with the fewest vertices. Every proper induced
subgraph is good. The graph is connected with minimum degree at least two,
since a leaf can be removed by the deletion rule [8, Theorem 1]. Write

```math
w(U)=\sum_{i\in U}(\deg_G(i)-3).
```

1. We prove that $`w(U)\ge-1`$ on every connected set. If $`G[U]`$
   contains a cycle then $`w(U)\ge0`$. The difficult case is a tree
   with one edge leaving it at each vertex. We use a rank calculation on
   paths in the tree.
2. We exclude cycles of cubic vertices. The odd case needs a separate
   coefficient computation.
3. It follows that the vertices of degree two or three induce a forest.
   We count the ways its components can meet vertices of higher degree.
   This gives $`|V(G)|\le9w(V(G))`$, contradicting the density hypothesis.

### Connected sets of negative weight

We first rule out connected sets of weight at most $`-2`$, then connected
sets of weight $`-1`$ containing a cycle. In either step choose a minimal
such set $`U`$. All proper connected subsets have weight at least $`-1`$.

Delete vertices in $`U`$ of current degree at most two, always leaving
vertices outside $`U`$ in place. This process removes all of $`U`$. If
it got stuck with a nonempty set $`R`$ remaining, then $`w(R)`$ would be
at least the number of edges from $`R`$ to $`U\setminus R`$. Each
component of $`G[U\setminus R]`$ has weight at least $`-1`$ and meets
such an edge. This would give $`w(U)\ge0`$.

Suppose first that $`H=G[U]`$ contains a cycle. Use as *internal variables*
the vertex and edge variables of $`H`$. Put

```math
z_i=y_i+\sum_{e\in E(H):\,i\in e} x_e,\qquad i\in U.
```

Let $`b_i`$ count edges from $`i`$ to the outside. The top internal part
of the product of factors for edges touching $`U`$ is, up to sign,

```math
F(z)=\prod_{i\in U}z_i^{b_i}\prod_{ij\in E(H)}(z_i-z_j).
```

First regard the $`z_i`$ as indeterminates. In lexicographic order with
the earliest deleted vertices first, the exponent of $`z_i`$ in the
leading monomial is its degree at deletion, at most two. Its coefficient
is $`\pm1`$. So $`F`$ is nonzero in
$`\mathbb F_3[z_i:i\in U]/(z_i^3:i\in U)`$.

The substitution above maps this ring into the ring of internal variables
over $`\mathbb F_3`$ modulo their squares, since cubes of sums vanish.
It is injective. Any nonzero homogeneous element of the source can be
multiplied by a monomial to get a nonzero multiple of $`\prod_i z_i^2`$.
Just take the complement of any term. And the image of $`\prod_i z_i^2`$
is nonzero. Use every vertex variable and the edges of a connected spanning
subgraph with exactly one cycle. The coefficient is $`2^{|U|}`$ times
the number of orientations of this subgraph with indegree one everywhere.
There are two, one for each direction around the cycle, with all other
edges directed away from it.

Thus $`F`$ supplies a nonzero squarefree coefficient using only internal
variables. Combine it with one for $`G-U`$, setting the external edge
labels to zero. No term of lower internal degree can interfere.

The remaining case is a tree $`T=G[U]`$ with $`w(U)\le-2`$. It has at
least two vertices. Removing a leaf shows $`w(U)=-2`$ by minimality.
Each side of each edge then has weight $`-1`$. At $`i`$, summing over
the branches gives $`\deg_G(i)-3-\deg_T(i)=-2`$. Thus each vertex has
exactly one neighbor outside $`T`$. We next prove that this tree can
also be removed, completing both steps.

### A tree with one external edge per vertex

We prove that adding such an induced tree $`T`$ to a good graph preserves
goodness. Write $`n=|V(T)|`$, and let $`z_i`$ be the internal sums as
above. Denote the label of the external edge at $`i`$ by $`a_i`$, and the
sum at its outside endpoint by $`s_i`$. Several of those endpoints may
coincide. The factors for edges touching $`T`$ give

```math
\prod_i(z_i+a_i-s_i)
  \prod_{ij\in E(T)}(z_i-z_j+a_i-a_j).
```

There are $`2n-1`$ factors and just as many internal variables. Let
$`F=\prod_i z_i\prod_{ij}(z_i-z_j)`$ be their top internal part. If the
coefficient of the product of all internal variables is nonzero, we are
done as before.

Otherwise form a square matrix $`C`$. Its rows are indexed by the factors
of $`F`$, its columns by internal variables. Entry $`C_{fg}`$ is the
coefficient in $`F/f`$ of the product of all internal variables except
$`g`$, after substitution. We will show that $`C`$ has rank greater than
$`n`$.

It follows that a real linear combination of the columns kills the
$`n`$ vertex rows while leaving some edge row nonzero. Apply this
combination of coefficient extractions to the displayed product. Taking
internal degree $`2n-2`$ means exactly one factor supplies its external
part. Thus we get a nonzero linear form

```math
\sum_{ij\in E(T)} c_{ij}(a_i-a_j).
```

It is nonzero since edge differences on a tree are independent. The
remaining factors of $`P_G`$ contain no internal variables. Take just
one $`a_i`$ with nonzero coefficient and use no other external edge
labels. This extracts a nonzero multiple of $`P_{G-V(T)}`$. Since the
extraction was a linear combination of squarefree coefficient extractions,
at least one gives the desired coefficient.

### The rank calculation

Work over $`\mathbb F_3`$ and give the two parts of the tree signs
$`\chi_i=\pm1`$. Put $`s=\sum_i\chi_i`$. For a polynomial in the $`z_i`$,
extraction of a squarefree monomial after substitution is differentiation
along one direction per selected variable, followed by evaluation at zero.
A vertex variable gives $`\partial_i`$ and an edge variable gives
$`\partial_i+\partial_j`$. Thus the pairing of the original polynomial
with the product of the corresponding *plus* factors matches equal
exponent vectors $`\alpha`$ with multiplier $`\prod_i\alpha_i!`$.
Only exponents at most two survive.

In $`F`$ each surviving term has exponent one at a root and two elsewhere.
Direct each edge to the endpoint chosen from its factor. Then all edges
point away from the root. Moving the root across one edge reverses one
sign, so the coefficients are $`\chi_i`$ up to a common sign. In the plus
product all are one. The vanishing top coefficient forces $`s=0`$.

For $`C`$, the surviving terms have degree $`2n-2`$. Index them by
unordered pairs $`a,b`$, allowing $`a=b`$, subtracting one from exponent
two at each of $`a,b`$. Write $`p_f(a,b)`$ for the indicator that the
path from $`a`$ to $`b`$ contains the vertex or edge indexing $`f`$. A
one-vertex path has no edges.

- Omitting an edge factor splits the tree in two. We need one root in
  each part, precisely when the path crosses that edge.
- Omitting a vertex factor at $`i`$ allows two roots whose paths meet
  at $`i`$, including the cases $`i=a`$ or $`i=b`$. The path edges point
  toward $`i`$ and all off-path edges point away from the path.

These orientations are unique. The signed coefficients are
$`\chi_a\chi_b p_f(a,b)`$ up to a sign depending only on $`f`$. For
a missing edge use the root sign on each side. For a missing vertex
$`i`$, start with root $`a`$ and reverse the path from $`i`$ to $`b`$.
The plus coefficients are
$`p_g(a,b)`$. The factorial multipliers for distinct and coincident roots
have opposite signs modulo three. Thus up to row signs, $`C`$ is the
matrix on these path indicators of the bilinear form

```math
\langle p,q\rangle
 =\sum_{a<b}\chi_a\chi_b p(a,b)q(a,b)
  -\sum_a p(a,a)q(a,a).
```

The indicators span every function $`p_u(a,b)=u_a+u_b`$. Indeed, twice
the indicator of a vertex minus those of its incident edges counts its
occurrences as an endpoint. Write $`w_A(u)=\sum_{i\in A}\chi_i u_i`$
and $`w=w_{V(T)}`$. Using $`s=0`$ and $`3=0`$ gives

```math
\langle p_u,p_v\rangle=w(u)w(v).
```

Root the tree arbitrarily. For each edge $`e`$ let $`A`$ be the side
away from the root and $`s_A=\sum_{i\in A}\chi_i`$. Then

```math
\langle p_u,p_e\rangle
 =s_A\bigl(w(u)-2w_A(u)\bigr).
```

Call an edge active if $`s_A\ne0`$, and let $`k`$ count the active edges.
Every vertex touches at least one, since the sums on the branches at
$`i`$ add to $`-\chi_i\ne0`$. Thus $`2k\ge n`$.

The forms $`w`$ and $`w_A`$ for all rooted branches are independent.
Subtracting the child sums from a branch sum recovers the signed value at
its top vertex. Hence $`w`$ together with the $`k`$ active edge pairings
are independent as well. Choose $`k+1`$ endpoint functions dual to these
forms and adjoin the $`k`$ active path indicators. Their matrix is

```math
\begin{pmatrix}1&0&0\\ 0&0&I_k\\ 0&I_k&*\end{pmatrix}.
```

This gives rank at least $`2k+1>n`$ modulo three, hence also over the
reals, as required. $`\square`$

### Cycles of cubic vertices

Take a shortest cycle of cubic vertices. It has no chord, so each vertex
has one external edge. Use the same internal sums $`z_i`$ and the same
matrix $`C`$ as for the tree. Write $`n`$ for the cycle length and index
vertices cyclically. The top polynomial is now

```math
F=\prod_i z_i\prod_i(z_i-z_{i+1}).
```

Modulo three only the monomial with all exponents two contributes to the
top coefficient. It has coefficient $`1+(-1)^n`$ in $`F`$ and two in the
plus product, from the two directed cycles. Thus even cycles are done.

For odd $`n`$ let $`V_i`$ be the row for $`F/z_i`$. Let $`D_i`$ be the row
of the same coefficient extractions applied to $`\partial_i F`$. It
suffices that some $`D_i`$ is outside the real span of the $`V_j`$. As
in the tree proof, take a column combination annihilating the vertex
rows. The external part left over now has nonzero coefficient at $`a_i`$,
since that coefficient comes from differentiating in $`z_i`$.

The $`V_i`$ sum to zero over the integers. For each column, reflect the
cycle fixing its vertex or edge. This permutes the rows and changes the
sign of all $`n`$ differences. We show that adjoining the $`D_i`$ gives
rank at least $`n`$.

**Vertex rows.** The surviving exponents in $`F/z_i`$ modulo three are
all two except a one at $`a`$. The coefficient is zero if $`a=i`$, by
cancellation of the two directed cycles. Otherwise both arcs point from
$`a`$ to $`i`$, giving sign $`(-1)^{d(a,i)}`$ where $`d`$ is clockwise
distance. In the plus product, omitting an edge factor gives one for all
$`a`$, and omitting vertex factor $`j`$ gives $`1+\mathbf1_{a=j}`$.
The common factorial multiplier is $`2^{n-1}=1`$ modulo three. The signs
sum to zero, so $`V_i`$ vanishes on edge columns and its vertex entries
are the signs just computed, with a zero at $`i`$. Consecutive rows add
to differences of consecutive unit vectors. Their rank is $`n-1`$.

**Derivative rows.** These are divisible by three. In the pairing for
$`\partial_i F`$ a term of $`F`$ with exponents $`\alpha`$ carries the
factorial multiplier $`\prod_j\alpha_j!`$, including the factor from
differentiation. The term with all exponents two cancels. After division
by three, only terms with just one exponent three survive modulo three.
They have a source $`a`$ of exponent one, a sink $`b`$ of exponent three,
and sign $`(-1)^{d(a,b)}`$. The new multiplier is $`2^{n-1}=1`$.

Omit one edge column, leaving a path ordered $`0,\ldots,n-1`$ clockwise.
If $`i=a`$ the exponents after differentiation cannot match the plus
product, which has every vertex factor. If $`i=b`$ we get one path
orientation per source and the signs cancel. Otherwise there is one
orientation precisely when $`b`$ is strictly between $`a`$ and $`i`$.
For $`a<i`$ the sum of signs over intermediate sinks is $`-1`$ if the
distance is even, zero otherwise. For $`a>i`$ the sign reverses. Hence
the edge entry of $`D_i/3`$ modulo three is

```math
\left\lfloor\frac{n-1-i}{2}\right\rfloor
-\left\lfloor\frac i2\right\rfloor
=\frac{n-1}{2}-i.
```

Some entry is nonzero. This proves the required rank bound and excludes
the odd cycle too.

### Moving an exponent bound across a tree

For the count and for the next theorem we use the following rule.
Allow nonnegative integer bounds on the exponents of vertex variables.
All edge bounds stay at one. A *certificate* is a monomial with nonzero
coefficient within the bounds.

Let $`T`$ be an induced tree on $`k`$ vertices with vertex bounds one
and exactly $`k+1`$ edges to the outside. Suppose we can delete its
vertices successively at current degree at most two, keeping all outside
vertices in place. Choose distinct external edges $`f=ui`$, $`g=vj`$
with $`i,j\in T`$. If $`u`$ has positive bound, delete $`T`$, lowering
the bound at $`u`$ by one and raising that at $`v`$ by one. The two
changes cancel if $`u=v`$. Any certificate after this operation gives
one before it.

Indeed, take one derivative in each internal variable and also take

```math
\partial_{x_f}-\partial_{y_u}.
```

This last direction increments just the sum at $`i`$, since the changes
at $`u`$ cancel. These $`2k`$ directions act only on the $`2k`$ factors
touching $`T`$. The resulting scalar from these factors is nonzero
modulo three. In the pairing for the top internal part only exponents
all two survive.

- In $`F`$ the leading term in the given deletion order already has
  these exponents by total degree, with coefficient $`\pm1`$.
- The plus product uses every vertex and edge of $`T`$ with one extra
  vertex factor $`z_i`$. There is exactly one orientation giving the
  required exponents, away from $`i`$.

Set all external edge variables except $`x_g`$ to zero. The remaining
graph polynomial has $`y_v+x_g`$ in place of $`y_v`$. If necessary use
$`x_g`$ for one copy of $`y_v`$ in the certificate. The two summands
of our last derivative use at most one extra copy of $`y_u`$ and no
copy of $`x_g`$. This gives a nonzero linear combination of coefficient
extractions within the original bounds, proving the rule.

### Counting the remaining components

Call vertices of degree at least four *high*. The other vertices induce
a forest. Indeed, a cycle through a vertex of degree two among them
would have negative weight, and a cycle of cubic vertices was just
excluded. Each tree contains at most one vertex of degree two. Call it
*negative* if there is one, *neutral* otherwise.

A negative tree on $`k`$ vertices has $`k+1`$ external edges. It can
be deleted starting at its vertex of degree two and proceeding outward.
The bipartite multigraph of contacts between high vertices and negative
trees is a forest. A cycle, including two parallel edges, would let us
move a unit of exponent bound successively around it. This removes the
trees on the cycle and restores all other bounds, contradicting minimality.

For a high vertex $`u`$ let $`t_u`$ count the negative trees meeting it.
The connected set consisting of $`u`$ and those trees has weight at least
$`-1`$. Thus $`s_u=\deg(u)-2-t_u\ge0`$. Call $`u`$ *tight* if $`s_u=0`$.
Such a vertex has two remaining edges, each to another high vertex or
to a neutral tree.

No direct edge or neutral tree can account for two such incidences.
Otherwise join the high vertices involved, together with their negative
trees, by that edge or neutral tree. For distinct vertices with no
common negative tree, this gives a connected set of weight $`-2`$.
With one common tree it gives a cycle in a set of weight $`-1`$.
Two common trees were just ruled out. If the same tight vertex meets
a neutral tree twice, we again get a cycle at weight $`-1`$.

Let $`h`$ count high vertices, $`u`$ the number of them that are not
tight, $`a`$ the number of negative trees, and $`b`$ the number of
neutral trees plus the number of direct edges between high vertices.
Write $`D=\sum_{\rm high}(\deg(v)-3)`$ and $`W=w(V(G))=D-a`$. Counting
incidences, using $`D\ge h`$ and at least two contacts per negative tree,
gives

```math
u\le \sum_{\rm high}s_v
 \le D+h-2a\le 2W,\qquad b\ge2(h-u).
```

Each tree has two more external edges than its number of cubic vertices.
Thus $`3h+D`$, the sum of the high degrees, equals the number of cubic
vertices plus $`2a+2b`$. Counting all vertices gives

```math
|V(G)|=4h+W-2b\le4u+W\le9W.
```

This proves Theorem 3. $`\square`$

## Reducing to the 3-core

The *3-core* $`K`$ is what remains after repeatedly removing vertices of
degree at most two. It is the largest induced subgraph of minimum degree
at least three, possibly empty.

**Theorem 4.** A graph is good if each component of its 3-core is either
cubic or complete. This allows arbitrarily large cliques joined by trees
and also arbitrarily high degrees outside the core.

For example, start with disjoint copies of $`K_5`$ and the cube graph.
Join them by any number of internally disjoint paths of length at least
two with new internal vertices. We may then add vertices one at a time,
each with at most two neighbors already present. All these graphs have
the same 3-core. Earlier results cover subcubic graphs [8, Corollary 2]
and graphs with empty 3-core [11, Corollary 6].

### Two sufficient conditions

We prove the theorem with a more general hypothesis. Each component
$`C`$ on $`n`$ vertices of $`K`$ should satisfy at least one condition.

1. The ordinary graph polynomial $`\prod_{ij\in E(C)}(z_i-z_j)`$ has
   a monomial with all exponents at most two and coefficient nonzero
   modulo three.
2. There is a rooted spanning forest $`F`$ in $`C`$ for which the
   following monomial has nonzero coefficient in $`P_C`$. Isolated
   vertices count as one-vertex rooted trees.

```math
\prod_{e\in E(C)\setminus E(F)}x_e
 \prod_{v\text{ not a root of }F} y_v.
```

For example, if the forest edges form a matching, replace each matched
edge variable by the variable at one endpoint. The other endpoint is
its root. This is the case needed for cliques and for the finite check
below. The empty matching is allowed.

Suppose we have a smallest counterexample. Removing any set of vertices
outside $`K`$ leaves the same core. Removing some whole components of
$`K`$ as well leaves just the other components as core, since the original
deletion order still works on the remaining vertices outside $`K`$.
In particular we may assume minimum degree at least two.

**Components satisfying condition 1.** Set aside the core components
that fail condition 1. If any other core component remains, take the
vertex set $`U`$ of its connected component in the graph left over,
including the vertices outside the core that it can reach.

Use the top internal polynomial $`F`$ from the density proof. In the
deletion order on $`U\setminus K`$, first take the leading powers of
these variables. Their exponents are at most two and their coefficient
is, up to sign, the product of the ordinary graph polynomials of the
core components in $`U`$. Indeed, none of these core components has an
edge to a core component set aside. Apply condition 1 to each. Since
$`G[U]`$ is connected and contains a cycle, the injectivity argument
from the density proof supplies a squarefree certificate, and we can
remove $`U`$. This contradicts minimality.

**Vertices outside the core.** The same argument removes any cyclic
component outside $`K`$, keeping $`K`$ fixed. A remaining tree $`T`$ on
$`k`$ vertices with $`b`$ external edges has
$`k-1+b\le2k`$, by summing degrees at deletion. If $`b\le k`$ then
$`w(T)=b-k-2\le-2`$. Take a minimal connected subset of $`T`$ of
weight at most $`-2`$. As in the density proof it has one external
edge per vertex, so we can remove it. Hence $`b=k+1`$ for every tree.

### Keeping enough vertex variables

For each tree choose any two distinct external edges. Form a multigraph
on the core vertices by joining their outside endpoints with one edge
per tree. Loops are allowed. We want to direct each edge and use the
tree rule to transfer one unit of exponent bound along it.

Fix forests as in condition 2. In each rooted tree of these forests,
pair the odd-degree vertices of the multigraph by edge-disjoint paths
in the tree. If the number is odd, leave one vertex unpaired with
an edge-disjoint path to the root, possibly of length zero. To do
this work up from the leaves. Pair the unpaired ends arriving from
the children together with the current vertex if odd, passing at most
one end to the parent. At the root, pair the child ends first. Thus
if the root is odd and the total number is odd, the leftover is the
root itself.

Pair the leftover vertices globally. Add an artificial edge for each
pair, including the pairs within trees. Direct an Euler circuit in
each nontrivial connected component of this augmented multigraph.
Cut at the artificial edges, discarding them. This gives directed
trails and circuits on the original edges.

Process each trail or circuit in order. A trail starts at a vertex with
one more outgoing than incoming edge. It has its initial unit available
since no other trail starts there. Each later step passes on the unit
just received. A circuit in a component without artificial edges can
start anywhere. Thus the transfers are legal. Even-degree vertices
finish with bound one. Each pair of odd-degree vertices finishes with
bounds zero and two, in some order.

We can recover the coefficient from condition 2 with these new bounds.
Regard its extraction as differentiation followed by evaluation at zero.
When a nonroot $`u`$ now has bound zero, follow its path to its partner
$`v`$ of bound two, or to the root $`v`$ if $`u`$ was left unpaired
in its tree. In the latter case the root had even degree, so it has
bound one and its variable was unused.

On a path $`u=u_0,\ldots,u_l=v`$ we can replace the missing direction by

```math
\partial_{y_u}
=\sum_{j=1}^l(-1)^{j-1}\partial_{x_{u_{j-1}u_j}}
  +(-1)^l\partial_{y_v}.
```

Indeed $`P_C`$ depends only on the vertex sums, so differentiation in
an edge variable is the sum of the two endpoint directions. The paths
use disjoint sets of previously unused edge variables, and each final
vertex has a spare copy of its vertex variable. Expanding the
substitutions gives a nonzero linear combination of derivatives within
the new bounds. Hence some coefficient works. Undoing the transfers
proves the general assertion.

### Cliques

Let $`k=\lfloor n/2\rfloor`$. Take a matching $`M`$ of size $`k`$
and choose one endpoint of each edge. Use precisely the chosen vertex
variables and all edge variables outside $`M`$.
By the differentiation formula the coefficient pairs the Vandermonde
polynomial $`\prod_{i<j}(z_i-z_j)`$ with

```math
Q=\prod_{i\text{ chosen}}z_i
  \prod_{ij\notin M,\ i<j}(z_i+z_j).
```

The exponents in each Vandermonde term are a permutation of
$`0,\ldots,n-1`$, with coefficient the sign of the permutation up to a
fixed sign. In $`Q`$ regard each matched edge as forced toward its
chosen endpoint. An orientation with these indegrees is unique if it
exists. The vertex with indegree $`n-1`$ must receive every incident
edge, and we continue in descending order. Thus we sum the signs of
orders in which each chosen vertex precedes its partner.

Inspect consecutive pairs of positions $`(1,2),(3,4),\ldots`$. Swap the
first pair of occupants that are not partners. This preserves the order
conditions and reverses sign. Only the $`k!`$ orders of intact pairs
survive, with the unpaired vertex last if present. They all have the
same sign. Including the factorials gives the nonzero coefficient

```math
\pm k!\prod_{j=0}^{n-1}j!.
```

This proves condition 2.

### Cubic components

Suppose $`C`$ is connected and cubic and differs from $`K_4`$. It has
an even cycle. An endpoint of a longest path has three neighbors on
the path, two in positions of the same parity. Take a shortest even
cycle. Each chord joins positions of the same parity, since otherwise
there would be a shorter even cycle.

There is at most one chord. Two chords have disjoint endpoints by
cubicity. If they do not cross, replacing the two disjoint even arcs
by the chords gives a shorter even cycle. If they cross, the two ways
of using both chords and opposite arcs give even cycles. Their lengths
sum to the original length plus four, so one is shorter unless the
original length is four. Then the two chords give a whole $`K_4`$
component.

In the ordinary graph polynomial take the **lowest** available powers
at vertices off the cycle, in decreasing order of distance to it. This
directs each edge at such a vertex toward the later endpoint. Each
vertex off the cycle has a later neighbor, hence indegree at most two.
For the remaining factors on the cycle ask for exponent one everywhere.
If there is a chord, increase the exponent at one of its endpoints
$`p`$ to two. These exponents still give at most two in total, since
only vertices without a chord receive an edge from off the cycle.
The two cyclic orientations, with the chord
pointing to $`p`$ if present, have equal signs. Reversing the chord
allows one more orientation, with both arcs pointing to $`p`$. Its sign
is opposite since one even arc and the chord were reversed. The
coefficient is thus $`\pm2`$ or $`\pm1`$, proving condition 1 and
finishing the theorem. $`\square`$

## Five independent cycles

**Claim.** If $`G`$ is connected and $`m\le n+4`$, then $`P`$ has a
squarefree monomial with nonzero coefficient. Thus the two-element lists
can have arbitrary gaps. For comparison, Wu, Luo and Gao [10] treat
$`m=n`$ and $`m=n+1`$.

*Proof.* Give each variable an exponent bound, initially one. By the
deletion rule of Wong and Zhu [8, Theorem 1], we may remove a vertex of
bound $`j`$ by raising the bounds of $`j`$ of its remaining neighbors by
one and lowering the others by one. No bound may become negative. Edge
bounds stay at one. A nonzero coefficient within the new bounds then
gives one within the old bounds. We may always lower a bound voluntarily.

**Preliminary deletions.** A leaf can be removed by raising its neighbor.
On a cycle attached only at $`z`$, delete a neighbor of $`z`$ on the
cycle, lowering $`z`$ and raising the next vertex. Delete successive
leaves around the cycle, passing the increase forward until $`z`$ is
restored. This also works on a cycle alone. These operations preserve
connectivity and the bound on $`m-n`$, and a single vertex is trivial.

**Choosing two vertices.** We may therefore assume minimum degree at least
two and no such cycle. We need adjacent vertices $`v,w`$ with
$`\deg v\le3`$, $`\deg w\ge3`$ and $`H=G-\{v,w\}`$ connected.

- If $`G`$ is 2-connected with a vertex of degree two, take a degree-two
  vertex $`v`$ adjacent to a vertex $`w`$ of higher degree. Removing $`w`$
  leaves $`v`$ a leaf in a connected graph.
- If $`G`$ has a cut vertex, consider its end blocks, the maximal
  2-connected subgraphs attached at just one vertex. There are at least
  two, since minimum degree two rules out an end block consisting of a
  bridge. The cycle ranks $`|E|-|V|+1`$ of the blocks sum to
  $`m-n+1\le5`$. Some end block has rank at most two, hence exactly two
  by the preliminary deletions. In that block the degree excess over
  two sums to two. There are two vertices of degree three, since deleting
  a vertex of degree four would disconnect the block. At least two
  vertices have degree two since the graph is simple. After removing the
  attachment vertex both types remain in a connected graph. Choose an
  adjacent pair of different types there. Again $`G-w`$ is connected
  and $`v`$ is a leaf in it.
- In the remaining case $`G`$ is 2-connected with minimum degree at least
  three. The edge bound forces a vertex $`v`$ of degree three. Some
  neighbor $`w`$ is not a cut vertex of $`G-v`$. Indeed, if $`G-v`$ has
  a cut vertex, each end block contains a neighbor of $`v`$ away from its
  attachment, by 2-connectivity of $`G`$.

Delete $`v`$, raising $`w`$. Now delete $`w`$, raising two of its remaining
neighbors, a set $`A`$. Include all common neighbors of $`v,w`$ in $`A`$.
There are at most two. At each $`u\in H`$ the resulting bound is

```math
1-|N_G(u)\cap\{v,w\}|+2\mathbf1_{u\in A}.
```

Here $`N_G(u)`$ denotes the neighbors of $`u`$. We will choose $`A`$ so
that the support criterion of [2, Theorem 5.1] applies on $`H`$, changing
$`v`$ once if necessary.

**The count.** Take a nonempty set $`S`$ of $`s`$ edges of $`H`$, with
endpoint set $`U`$. Let $`i`$ count the single-edge components of $`(U,S)`$
and $`t`$ the other components. For $`X\subseteq V(H)`$ let $`p_X`$ count
the edges from $`X`$ to $`\{v,w\}`$. Put $`p=p_U`$, $`a=|A\cap U|`$ and
let $`b`$ count the edges of $`H`$ outside $`S`$ touching $`U`$.

The vertex variables in these factors have total bound $`|U|-p+2a`$.
An edge in $`S`$ occurs in the support exactly when it meets another
edge in $`S`$. So edge variables contribute $`s-i+b`$. The total must
be at least $`2s-1`$, or equivalently

```math
s-|U|+p+i\le 1+2a+b. \tag{1}
```

Put $`X=V(H)\setminus U`$, with $`j`$ components in $`H[X]`$. Contracting
these and the components of $`(U,S)`$ gives $`b\ge i+t+j-1`$. Counting
all edges of $`G`$ gives

```math
s-|U|+p+i
 = m-n+1-p_X+|X|-|E(H[X])|-b+i
 \le 6-p_X-t\le4+a-t,
```

since $`|X|-|E(H[X])|\le j`$ and $`p_X\ge 2-a`$.

- If $`t\ge1`$, (1) holds whenever $`a+b\ge2`$. If $`a<2`$ then
  $`X\ne\varnothing`$ and $`b\ge1`$. So failure requires $`a=0`$,
  $`b=1`$, $`i=0`$, $`j=t=1`$, and equality throughout the count.
  In particular **$`H[X]`$ is a tree** attached to the rest of $`H`$
  by one edge. Its only contacts with $`v,w`$ are the two edges from
  $`w`$ to $`A`$.
- If $`t=0`$, (1) asks for $`p\le1+2a+b`$. There are at most six edges
  from $`v,w`$ to $`H`$, since $`H`$ is connected. Hence $`p\le4+a`$.
  Also $`p\le2i+a`$ since only members of $`A`$ can be counted twice.
  If $`a=2`$, use $`b\ge i-1`$. Otherwise $`b\ge i`$. The only possible
  failure has $`i=b=2`$, $`a=0`$, $`p=4`$. Then **$`H`$ is a tree**
  with all six contacts present. Four distinct vertices outside $`A`$
  account for four contacts and form two disjoint edges.

**Avoiding the first failure.** If $`v,w`$ share a neighbor, neither
failure is possible. The mandatory increase there accounts for two
contacts instead of one. Otherwise root $`H`$ at any neighbor of $`v`$.
The trees $`H[X]`$ in the first failure lie on the far sides of bridges
from the root. Such vertex sets are nested or disjoint. Each contains
exactly two neighbors of $`w`$, so the forbidden pairs $`A`$ are identical
or disjoint. With three or more choices of neighbors we can avoid them.

If $`\deg w=3`$ there is just one pair $`A`$. A tree $`H[X]`$ as above
has three edges to its exterior in $`G`$, so the sum of $`\deg_G(u)-2`$
over $`u\in X`$ is one. There is a unique vertex $`z`$ of degree three
there. All others have degree two. Thus the two paths from $`w`$ into
$`X`$, followed through vertices of degree two, both end at $`z`$.
At least one starts at a degree-two neighbor $`v'`$. Use $`v'`$ in
place of $`v`$. Removing $`w`$ still leaves a connected graph with
$`v'`$ a leaf. A second failure would force the third path from $`w`$,
through the original $`v`$, to end at $`z`$ too. Then $`G`$ consists of
three paths between $`w,z`$, whereas failure required $`m=n+4`$.

**Avoiding the matching failure.** If minimum degree is at least three,
the four matching vertices would need total degree at least twelve.
Their two edges and four contacts contribute eight. The two other edges
touching them contribute at most three since one goes to $`X`$. Thus we
need only consider $`\deg v=2`$, $`\deg w=6`$. There are ten pairs $`A`$
among the five remaining neighbors of $`w`$, of which at most two are
forbidden by the first failure.

The six contacts in $`H`$ induce a forest. If the sole remaining neighbor
of $`v`$ has degree $`d`$ in this forest, at most $`d(5-d)\le6`$ matchings
of size two cover it. Each such matching rules out just one pair $`A`$,
the two unused vertices. Thus some choice avoids both failures. This
proves (1) for every $`S`$ and finishes the proof. $`\square`$

For $`m=n+5`$ the two deletions leave total vertex bound
$`|E(H)|-2`$, one short even on the full product. In $`K_5`$ every
adjacent pair has three common neighbors. The 3-core argument offers
a way past both problems.

## Ten independent cycles

**Theorem 5** (computer-assisted). Every graph in which each component
of the 3-core has cycle rank at most ten is good. In particular the
List 1-2 Conjecture holds for every connected graph with $`m\le n+9`$.

The cycle rank of a connected graph is $`m-n+1`$, the number of edges
outside a spanning tree. It cannot increase on taking a connected
subgraph, since a spanning tree of that subgraph extends to one of the
whole graph.

Let $`C`$ be a connected 3-core component with $`n`$ vertices and
$`m\le n+9`$ edges. Since $`3n\le2m`$, we have $`4\le n\le18`$. The
maximum degree is at most $`2m-3(n-1)\le21-n`$. These bounds make the
check finite, even though the original graph can be arbitrarily large.

For every such $`C`$ the [checker][check12] found a matching satisfying
[condition 2](#two-sufficient-conditions). It tries a greedy matching
first, then searches matchings recursively as needed. It takes the
smaller numbered endpoint of each matched edge as the nonroot.

For the coefficient, index rows by differences $`s_u-s_v`$ with
$`u<v`$, and columns by the variables in the proposed monomial.
An entry is the coefficient of that variable in that difference.
The permanent of this square matrix is exactly the desired coefficient.
It is computed modulo $`2^{64}`$ by expansion along a column, caching
results for the remaining row sets. Only a nonzero residue is accepted.
The check used 8,639,271 coefficients on 8,323,927 graphs. This proves
the claim by the reduction to the 3-core. $`\square`$

### Reproducing the check

Use `geng` from [nauty][nauty] to generate the connected simple graphs
once each up to isomorphism. From the repo root run

```sh
mkdir -p build
clang++ -std=c++20 -O3 scripts/0003/check_list12.cpp -o build/check_list12
set -o pipefail
for n in {4..18}; do
    geng -qcd3D$((21-n)) "$n" "0:$((n+9))" | build/check_list12 || break
done
```

All fifteen runs should report zero failures. The graph counts are

| $`n`$ | Graphs | $`n`$ | Graphs | $`n`$ | Graphs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | 9 | 13,626 | 14 | 2,142,214 |
| 5 | 3 | 10 | 87,518 | 15 | 1,752,357 |
| 6 | 19 | 11 | 358,595 | 16 | 926,407 |
| 7 | 132 | 12 | 967,918 | 17 | 284,331 |
| 8 | 1,455 | 13 | 1,748,050 | 18 | 41,301 |

Add `--show` to the checker to print each graph, its matching bitmask
in graph6 edge order and the coefficient residue. For example, the
complete graph on five vertices gives 576, in agreement with the
[clique formula](#cliques).

**Next question.** Does every connected graph of minimum degree at
least three have a certificate of the rooted forest form? A positive
answer would imply List 1-2 without a cycle bound. A negative answer
would only rule out this particular route.

## A cut criterion for arbitrary lists

Write $`e(A)`$ for the number of edges inside $`A`$ and $`e(A,B)`$ for
the number between disjoint sets $`A,B`$.

**Theorem 6.** The polynomial $`P_G`$ has a nonzero squarefree coefficient
if, for every pair of disjoint vertex sets,

```math
e(A,B)-e(A)-e(B)\le |A|+|B|. \tag{2}
```

Thus the List 1-2 Conjecture holds for these graphs. In particular, we
may delete a matching of any size from a clique. Indeed, in a clique
the left side is

```math
\frac{|A|+|B|-(|A|-|B|)^2}{2}.
```

Deleting a matching increases this by at most $`(|A|+|B|)/2`$. The
criterion also covers line graphs of simple graphs. Partition the edges
of a line graph into the cliques on the edges incident to each original
vertex. Each line graph vertex belongs to two of these cliques. Summing
the clique bound gives (2).

### A span of products

Here is the fact from zonotopal algebra that we need [12, Theorem 4.10].
We give a short proof using all directions. For a list $`X`$ of linear
forms in $`z`$, let $`\mathcal P(X)`$ be the real span of all products
of sublists, including the empty product. Write $`\deg_a f`$ for the
degree in $`t`$ of $`f(z+ta)`$, with $`z`$ still indeterminate.

**Lemma.** $`f\in\mathcal P(X)`$ if and only if in every direction $`a`$,

```math
\deg_a f\le \#\{\ell\in X:\ell(a)\ne0\}.
```

*Proof.* Each product satisfies the bounds. For the converse discard
zero forms and induct on the length of $`X`$. An empty list allows
only constants. Remove one form $`\ell`$, leaving $`Y`$. Restrict to
the hyperplane $`\ell=0`$. In directions parallel to this hyperplane,
the degree cannot increase and $`\ell`$ contributed nothing to the
bound. By induction the restriction is a combination of products from
the restricted list $`Y`$. Lift these same products to a polynomial
$`g\in\mathcal P(Y)`$. Then $`f-g=\ell h`$. In each direction with
$`\ell(a)\ne0`$, division lowers the degree by one. In the remaining
directions it leaves the degree unchanged. Thus $`h`$ satisfies the
bounds for $`Y`$. Induction gives $`h\in\mathcal P(Y)`$, as required.
$`\square`$

### Pairing a polynomial with itself

Put

```math
D_G(z)=\prod_{ij\in E}(z_i-z_j), \qquad
X_G=(z_i:i\in V)\ \cup\ (z_i+z_j:ij\in E).
```

Use the real inner product
$`\langle f,g\rangle=(g(\partial)f)(0)`$, in which distinct monomials
are orthogonal and $`\langle z^\alpha,z^\alpha\rangle=\prod_i\alpha_i!`$.
The squarefree coefficients of $`P_G`$ are exactly the pairings of
$`D_G`$ with products of $`m`$ members of $`X_G`$ taken without
replacement. This follows by taking one derivative per selected variable
in $`P_G`$. In particular, if $`D_G\in\mathcal P(X_G)`$, at least one
pairing is nonzero since $`\langle D_G,D_G\rangle>0`$.

The directional degree of $`D_G`$ counts the edges with $`a_i\ne a_j`$.
Compare this with the number of nonzero members of $`X_G`$ at $`a`$.
An edge contributes equally to the two counts unless its endpoint
values are equal or opposite and nonzero. Group the vertices with
each absolute value $`r>0`$ into $`A_r=\{i:a_i=r\}`$ and
$`B_r=\{i:a_i=-r\}`$. The first count minus the second is

```math
\sum_{r>0}\big(e(A_r,B_r)-e(A_r)-e(B_r)-|A_r|-|B_r|\big),
```

where we sum over absolute values present. By (2) this is nonpositive.
The lemma proves Theorem 6. Conversely, directions with entries in
$`\{0,1,-1\}`$ show that (2) is necessary for this particular span
membership. It is stronger than goodness. For example, $`K_{3,3}`$
is cubic but its two parts violate (2). $`\square`$

## A parity question about orientations

Let $`c_\alpha=[z^\alpha]D_G`$, $`\alpha!=\prod_i\alpha_i!`$ and let
$`v_2`$ count factors of two, with $`v_2(0)=\infty`$. Put

```math
h=\min_\alpha v_2(\alpha!c_\alpha),\qquad
W=\{\alpha:v_2(\alpha!c_\alpha)=h\}.
```

Every member of $`W`$ is an indegree vector of an orientation. Indeed,
in expanding $`D_G`$ we choose a head for each edge. The coefficient
$`c_\alpha`$ is a signed count of these orientations.

**Question.** Can we always choose a rooted spanning forest $`F`$ so
that an odd number of orientations of $`G`$ have indegree vector in
$`W`$ and point away from the roots on $`F`$?

This would imply the full List 1-2 Conjecture. To see why, define the
integer linear functional

```math
\lambda(Q)=2^{-h}\langle D_G,Q\rangle
=\sum_\alpha \frac{\alpha!c_\alpha}{2^h}[z^\alpha]Q.
```

It is integer-valued on polynomials with integer coefficients. Take

```math
Q_F=\prod_{i\text{ not a root}} z_i
    \prod_{ij\in E\setminus E(F)}(z_i+z_j).
```

The coefficient of $`z^\alpha`$ in $`Q_F`$ counts the orientations
with the prescribed heads on $`F`$. Modulo two, $`\lambda(Q_F)`$
therefore gives precisely the parity in the question. If it is odd,
the [rooted forest coefficient](#two-sufficient-conditions) is nonzero
and has valuation exactly $`h`$. This is the smallest valuation possible
for any nonzero squarefree coefficient.

Two cautions about the division by $`2^h`$ are useful. First, all the
original coefficients can be even. Second, $`W`$ can include vectors
with even $`c_\alpha`$. On the four-cycle, $`h=1`$ and the two cyclic
orientations contribute with the same sign to $`c_{(1,1,1,1)}`$.
For computation one can use

```math
v_2(\alpha!c_\alpha)
=m-\sum_i s_2(\alpha_i)+v_2(c_\alpha),
```

where $`s_2(k)`$ counts ones in the binary expansion of $`k`$. This
follows by summing $`\lfloor k/2^j\rfloor`$ over $`j\ge1`$.

**Example.** For $`K_n`$ the Vandermonde determinant gives all
permutations of $`0,\ldots,n-1`$ as $`W`$. Every corresponding
orientation is transitive. Delete the vertex of indegree zero and
repeat to recover its unique linear order. Prescribing a directed
Hamiltonian path fixes this order, so the count is one.

**Experimental check.** The parity question has a positive answer on
all connected simple graphs through eight vertices, including the
11,117 on eight vertices. This was a separate exploratory calculation.
Here is a way to reproduce the test. Expand $`D_G`$ one edge at a time
over the integers to get $`W`$. For each candidate $`F`$, start with
one copy of every vector in $`W`$. Subtract one from each nonroot
coordinate, discarding any vector with a negative entry. For each edge
$`ij`$ outside $`F`$, replace each vector by two copies, decrementing
coordinate $`i`$ on one and $`j`$ on the other. Discard negative vectors
and cancel identical vectors in pairs after every step. Success means
one copy of the zero vector remains. One can try forests in any order
and stop at the first success.

### Acyclic orientations can miss the minimum

It does not suffice to compute $`h`$ from degeneracy orders, or
even from all acyclic orientations. On the octahedral graph
$`K_{2,2,2}`$ with parts $`\{0,1\},\{2,3\},\{4,5\}`$, the
vector $`(3,3,2,1,0,3)`$ has coefficient one with the signs
$`z_i-z_j`$ for $`i<j`$. To see this, set $`z_4=0`$ and strip
its four incident factors. The remaining target has exponent
zero at $`3`$, so set $`z_3=0`$ as well. Up to the minus sign
from the factor $`z_3-z_5`$, we now need the coefficient of
$`z_0z_1z_2z_5^2`$ on the graph on $`\{0,1,2,5\}`$. Reading
the coefficients of $`z_0`$ and $`z_1`$ there gives
$`(z_2+z_5)^2(z_2-z_5)`$, whose coefficient of $`z_2z_5^2`$
is $`-1`$. The factorial valuation of the original vector is
four.

For any acyclic orientation the last three vertices in its
order have indegrees at least two, three and four, respectively.
They contribute at least five to the factorial valuation. The
bound is attained by taking vertices from the parts in order
$`A,B,B,C,C,A`$, with indegrees $`0,1,1,3,3,4`$.

The gap can be arbitrarily large on connected graphs. Join
$`k`$ copies by identifying all their vertices labeled $`4`$.
The coefficient from the displayed vector multiplies across the
copies, because the exponent of the shared vertex is zero. Its
factorial valuation is $`4k`$. An acyclic orientation restricts
to one on each copy, giving total valuation at least $`5k`$.
Combining the indegrees at the shared vertex can only increase
that sum, by integrality of the corresponding multinomial
coefficient.

### Why two linear conditions are insufficient

Reduce $`\lambda`$ modulo two. For every $`\beta`$ of degree $`m-1`$
we have

```math
\sum_{i\in V}\lambda(z^{\beta+\mathbf e_i})=0,
```

since $`D_G`$ is unchanged on adding the same number to all variables.
Also $`\lambda(z^\alpha)=0`$ unless $`\alpha`$ is an indegree vector.
In particular $`\sum_{i\in S}\alpha_i\ge e(S)`$ for every $`S`$.

These two properties alone do not suffice. Here is a small
computational obstruction on $`K_8`$. Define a functional $`\mu`$
over $`\mathbb F_2`$ on monomials of degree 28. Give $`z^\alpha`$
value one exactly when sorting $`\alpha`$ gives one of the following
strings of eight digits.

```text
12444445  03444445  22234555  12344446  01444456  12234556  12225556
02235556  01245556  01344466  01244566  01234666  02344447  01444447
```

This gives 48,608 vectors. In every string the first $`j`$ digits sum
to at least $`\binom j2`$. By Hall's theorem we can assign each edge to
one endpoint, giving each vertex exactly its specified indegree. For
the translation equation, decrement each positive coordinate of each
vector in turn and cancel equal outputs in pairs. Nothing remains.

Yet $`\mu`$ vanishes on all products of 28 distinct members of $`X_G`$.
Here are details for checking the finite calculation.

1. Generate the 436 graphs $`F`$ on eight vertices with at most eight
   edges up to isomorphism (`geng -q 8 0:8`). For each choose all
   sets $`S`$ of $`|E(F)|`$ vertices. There are 5,168 pairs. These
   cover every product up to renaming vertices, since $`F`$ records
   the omitted edge factors and $`S`$ the included vertex factors.
2. Start with the indicator vector of $`S`$. For each edge $`ij`$ of
   $`K_8-F`$, replace each vector by the two vectors obtained by
   incrementing coordinate $`i`$ or $`j`$. Cancel duplicates in pairs.
   Count the remaining vectors whose sorted form is in the table.
   The count is always even.

One can skip pairs in which two vertices with the same open neighborhood
in $`F`$ have the same membership in $`S`$. Swapping the vertices pairs
the orientations of $`K_8-F`$ without fixed points, since it reverses
the edge between them. This leaves 1,571 pairs to check.

In contrast the actual $`W`$ for $`K_8`$ consists of the permutations
of `01234567`. A general proof by parity needs to use more than these
two conditions.

### Identities from a common change of variable

There is a further constraint on $`W`$ which rules out this
obstruction. Write $`O`$ for the vertices of odd degree, and $`A`$
for the adjacency matrix of $`G`$ over $`\mathbb F_2`$. Let $`B`$
be the adjacency matrix of the clique on $`O`$, with zeros in all
other positions.

**Proposition.** Every $`\alpha\in W`$ has at least

```math
\tfrac12\max\big(\mathrm{rank}\,A,\ |O|,\
                       \mathrm{rank}(A+B)\big)
```

odd entries. For instance on $`K_8`$ it needs at least four. The
first string for $`\mu`$ has only two.

*Proof.* Work in the commutative ring over $`\mathbb F_2`$ with
variables $`u_v`$ whose squares vanish. For each vector $`\beta`$ of
nonnegative integers put

```math
L_\beta=\sum_{S:\,2\beta+\mathbf1_S\in W}\ \prod_{i\in S}u_i.
```

Thus we fix all but the lowest binary digit of every entry. We
claim the following polynomial identity in two parameters.

```math
L_\beta\prod_{i\in O}(1+a u_i)
        \prod_{ij\in E}(1+b u_i u_j)=L_\beta. \tag{3}
```

For any integer polynomial $`f`$ for which all
$`\alpha![z^\alpha]f`$ are divisible by $`2^h`$, read off

```math
\frac{\alpha!}{2^h}[z^\alpha]f\pmod2,
\qquad \alpha=2\beta+\mathbf1_S,
```

as the coefficient of $`\prod_{i\in S}u_i`$. Here $`h`$ stays fixed
at its value for $`D_G`$. This operation takes multiplication by
$`z_i`$ to multiplication by $`u_i`$. Indeed increasing an exponent
from $`k`$ to $`k+1`$ contributes the extra factor $`k+1`$, which
vanishes modulo two whenever it would change $`\beta`$.

Apply this operation to $`D_G(g(z_1),\ldots,g(z_n))`$, where
$`g(t)=t+at^2+ct^3`$. Substitution does not change the result
$`L_\beta`$. In $`g(t)^k`$ the term of degree $`k+1`$ has coefficient
$`ka`$ and gets the extra factor $`k+1`$. All higher terms gain at
least two consecutive factors and so vanish too.

On the other hand the substitution multiplies $`D_G`$ by the product
over edges of

```math
1+a(z_i+z_j)+c(z_i^2+z_i z_j+z_j^2).
```

In the new ring each factor becomes
$`(1+a u_i)(1+a u_j)(1+(c+a^2)u_i u_j)`$. Since
$`(1+a u_i)^2=1`$, putting $`c=b+a^2`$ proves (3).

For any symmetric zero-diagonal matrix $`M`$ over $`\mathbb F_2`$
write

```math
E_M(t)=\prod_{i<j}(1+t M_{ij}u_i u_j).
```

Equation (3) gives $`L_\beta E_A(t)=L_\beta`$. The even powers of
$`a`$ in the first product also give $`L_\beta E_B(t)=L_\beta`$,
since each set of $`2k`$ vertices of $`O`$ has an odd number of
pairings. Multiplying gives the same identity for $`A+B`$.

Suppose $`M`$ has rank $`2r`$. By an invertible linear change of
variables its quadratic form $`\sum_{i<j}M_{ij}u_i u_j`$ in this
ring becomes $`\sum_{j=1}^r x_j y_j`$. Indeed choose a nonzero
off-diagonal entry, split off its pair by row and corresponding
column operations, and repeat. The same change gives

```math
E_M(t)=\prod_{j=1}^r(1+t x_j y_j).
```

To check this for all coefficients, it suffices to check swaps and
adding one variable to another. Each factor affected by the latter
operation splits into two factors with a common variable, so their
cross term is zero. Repeated factors cancel in pairs.

Take any nonzero homogeneous $`L`$ satisfying $`L E_M(t)=L`$. Group
its terms by their variables outside the pairs and by the pairs
where exactly one variable is used, specifying which one. Suppose
there are $`s`$ such singletons. On the remaining $`r-s`$ pairs the
terms of this group use both variables on some $`d`$-set $`D`$ of
pairs, and neither elsewhere. Write $`c_D`$ for their coefficients.
Comparing positive powers of $`t`$ shows that

```math
\sum_{D\subseteq H,\,|D|=d} c_D=0\qquad (|H|>d).
```

If $`2d<r-s`$, fix $`D_0`$ and sum these equations over all $`H`$
containing the complement of $`D_0`$ among the remaining pairs.
Only $`c_{D_0}`$ occurs an odd number of times. Thus this whole
group is zero. Every nonzero group therefore has degree at least
$`s+2d\ge r`$.

Apply this to each nonzero $`L_\beta`$, homogeneous of degree
$`m-2\sum_i\beta_i`$. Finally $`B`$ has rank $`|O|`$, since
$`|O|`$ is even and on those coordinates the square of the clique
adjacency matrix is the identity. $`\square`$

### The next digit

The same calculation gives a constraint involving two digits. Write
$`L`$ for the graph Laplacian over $`\mathbb F_2`$. For every
$`\alpha\in W`$,

```math
\#\{i:\alpha_i\text{ odd}\}
+\#\{i:\lfloor\alpha_i/2\rfloor\text{ odd}\}
\ \ge\ \mathrm{rank}\,L.
```

To see this, use a ring with one square-zero variable $`u_{ij}`$ per
vertex $`i`$ and binary position $`j\ge0`$. Encode the divided
monomial $`z^\alpha/\alpha!`$ by the product of variables for the
one bits of $`\alpha`$. This respects multiplication modulo two, since
the product of two divided monomials picks up one binomial coefficient
at each vertex. This coefficient is odd exactly for addition with no
carries, by the formula for $`v_2(k!)`$. We may use any polynomials
with integer coefficients in the divided monomial basis.

Let $`R`$ encode $`2^{-h}D_G`$, so its terms encode precisely $`W`$.
In fact for every integer $`r\ge1`$,

```math
R\prod_{ik\in E}
  \left(1+b\prod_{j=0}^{r-1}(u_{ij}+u_{kj})\right)=R.
```

Use $`g(t)=t+b t^q/(q-1)!`$ for $`q=2^r`$. Substitution leaves the
encoding unchanged. Indeed the coefficient of $`b^s`$ in the
expansion of $`g(t)^k/k!`$ is

```math
\frac{t^{k-s}}{(k-s)!}\,
q^s\frac{(t^q/q!)^s}{s!}.
```

The last quotient is integral in the divided basis, since
$`(qs)!/((q!)^s s!)`$ counts partitions into $`s`$ blocks of
size $`q`$. Thus all terms with $`s>0`$ disappear. For an edge the
extra factor after substitution is

```math
1+b\sum_{a=0}^{q-1}
  \frac{z_i^a}{a!}\frac{z_k^{q-1-a}}{(q-1-a)!}
  \binom{q-1}{a}^{-1}.
```

These inverses have odd denominators, which are harmless modulo two.
The digits of $`a`$ and $`q-1-a`$ are complementary in the first
$`r`$ positions. This proves the identity.

For $`r=2`$ each edge factor splits into four elementary factors,
one per choice of an endpoint for each of the two digits. Indeed
terms sharing a variable vanish and the two disjoint pairings cancel.
The resulting product is $`E_M(b)`$ for

```math
M=\begin{pmatrix}0&L\\ {}L&0\end{pmatrix}
```

on the two sets of variables. Its rank is twice the rank of $`L`$.
Fix the higher digits and take any homogeneous part in these two
sets. The rank argument above gives the claimed inequality.

## An interpolation test

The same signed counts $`c_\alpha`$ have another use. We may test all
degrees up to $`m+n`$, even though the graph polynomial has degree
$`m`$.

**Lemma.** $`P_G`$ has a nonzero squarefree coefficient if and only if
some $`Q\in\mathcal P(X_G)`$ satisfies

```math
\sum_\alpha c_\alpha Q(\alpha)\ne0. \tag{4}
```

*Proof.* Work over the rationals modulo the squares of all the label
variables. If $`s_i`$ is the sum of the variables incident to $`i`$,
including $`y_i`$, then

```math
D_G(e^{s_1},\ldots,e^{s_n})=
\sum_\alpha c_\alpha \prod_i(1+\alpha_i y_i)
   \prod_{ij\in E}(1+(\alpha_i+\alpha_j)x_{ij}).
```

The series terminate by nilpotence. The left side is $`P_G`$ times a
unit, since $`e^u-e^v`$ is $`u-v`$ times a series with constant term
one. A coefficient on the right is exactly (4) for a sublist product.
This proves the equivalence by linearity. $`\square`$

For instance it would suffice to isolate one vector $`\alpha`$ with
$`c_\alpha\ne0`$. For each vertex we may forbid one value of $`z_i`$
and for each edge one value of $`z_i+z_j`$. If the chosen vector avoids
all forbidden values and every other vector with nonzero coefficient
hits at least one, take the product of the corresponding affine factors.
It belongs to $`\mathcal P(X_G)`$ by expansion.

The use of orientation counts can also be varied. Choose nonzero real
numbers $`r_e`$ and replace each factor in the exponential product by
$`e^{r_e s_i}-e^{r_e s_j}`$, working over the reals. The multiplier of
$`P_G`$ is still a unit, with constant term $`\prod_e r_e`$. Thus the
same test works on **weighted** indegree vectors, where each edge
contributes $`r_e`$ to its head and the signs of the orientations are
unchanged.

**Open step.** Is it always possible to isolate one vector, possibly
using weights? Even if isolation fails, the equivalence only needs a
nonzero signed sum.

## Using the edges of a maximum cut

**Theorem 7.** Let $`B`$ be the edges crossing a maximum cut of any
finite simple graph and let $`H`$ be the spanning graph of all other
edges. Fix the vertex labels and the labels on $`H`$ arbitrarily.
From any two-element real lists on $`B`$, we can choose labels making
the sums different on every edge of $`H`$.

*Proof.* Write $`\delta_F(U)`$ for the edges of $`F`$ with exactly
one endpoint in $`U`$. Flipping all vertices of $`U`$ to the other
side of the cut gives

```math
|\delta_H(U)|\le|\delta_B(U)| \qquad (U\subseteq V).
```

Take any direction $`a`$. Sum these inequalities over the level sets
$`\{i:a_i=c\}`$ of $`a`$. Each edge with unequal endpoint values
is counted twice. Thus $`D_H`$ satisfies the directional bounds for
the list $`(z_i-z_j:ij\in B)`$. By the lemma it is a combination
of products of these differences taken without replacement.

Negate the variables on one side of the cut. Each edge of $`H`$
lies within one side, so $`D_H`$ changes only by an overall sign.
Each difference on $`B`$ becomes a sum up to sign. Pairing with
$`D_H`$ now gives a nonzero squarefree coefficient using only edges
of $`B`$. The fixed labels affect only lower degrees. Apply the
Combinatorial Nullstellensatz. $`\square`$

### When parity settles the crossing edges

For example, suppose the vertex lists have odd integer gaps and
the lists on $`B`$ have even integer gaps. All offsets and all lists
on $`H`$ can be arbitrary reals. First fix the labels on $`H`$ and
temporarily use the lower labels on $`B`$. Choose the vertex labels
to make the floors of the sums even on one side and odd on the other.
Changing labels on $`B`$ preserves those parities. Theorem 7 finishes
all remaining comparisons.

In general Theorem 7 leaves the comparisons on $`B`$ open. Even on
a triangle, two crossing edges with lists $`\{0,1\}`$ and all fixed
labels zero illustrate the difficulty. The third edge requires the
crossing labels to differ, which forces a tie on a crossing edge. Here
we need the freedom to change some of the fixed labels too.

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
edges and $`H`$ for the internal ones. As before,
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

## Complete multipartite graphs

**Theorem 8.** The List 1-2 Conjecture holds for every complete
multipartite graph, with no restriction on the number or sizes of
its parts. Wong, Yang and Zhu [13, Theorem 3.1] treat the case where
at most two parts have more than one vertex.

*Proof.* Write $`s_v`$ for the total at $`v`$. On an $`n`$-vertex
graph choose the labels and a numbering $`v_1,\ldots,v_n`$ jointly
to maximize

```math
\sum_{i=1}^n c_i s_{v_i},
\qquad c_i=i-\frac{n+1}{2}-\frac14.
```

For fixed labels, a maximizing numbering puts the totals in
nondecreasing order, with complete freedom within ties. For fixed
numbering, the coefficient of a vertex label is $`c_i`$ and that of
an edge label is $`c_i+c_j`$. Each positive coefficient forces the
larger label and each negative one forces the smaller.

Suppose adjacent vertices have equal totals. Put them in consecutive
positions $`i,i+1`$. Swapping them keeps the same labels optimal.
Consequently no label coefficient can change sign.

The shift by a quarter ensures that for $`k=n+1-i`$,

```math
c_i<-c_k=c_i+\tfrac12<c_{i+1}.
```

If $`k=i`$ or $`k=i+1`$, then $`c_i<0<c_{i+1}`$, so a vertex
coefficient changes sign. Otherwise $`v_k`$ is adjacent to at least
one of the two vertices, since they belong to different parts. On
that edge the coefficient switches between $`-1/2`$ and $`1/2`$.
Both cases are impossible. $`\square`$

On an arbitrary graph the same argument rules out a tie on any edge
whose endpoints together see every other vertex. For a general tied
edge the vertex at position $`k`$ could be adjacent to neither endpoint.

### A sufficient condition using transfers

Here is a version with no prescribed ordering. Seek a finite nonempty
set $`R\subset\mathbb R^V`$ with the following property. For every
$`r\in R`$ and every edge $`uv`$ there is another $`r'\in R`$ with

```math
r'-r=t(\mathbf e_u-\mathbf e_v)
```

such that some form $`\ell\in X_G`$ takes strictly opposite signs at
$`r,r'`$. Here $`\mathbf e_u`$ is a coordinate vector, and the forms
are the coordinates and the sums of adjacent coordinates.

This suffices for List 1-2. Maximize $`\sum r_v s_v`$ over the choices
of labels and $`r\in R`$. If $`s_u=s_v`$ the transfer leaves this value
unchanged, but switching the label for $`\ell`$ then strictly increases
it. In fact we can take a separate threshold $`b_\ell`$ for each form,
requiring $`\ell(r)-b_\ell`$ to switch sign. Just subtract
$`\sum_\ell b_\ell w_\ell`$ from the objective, where $`w_\ell`$ is
the corresponding label. This still leaves the objective unchanged
under the transfer with labels fixed.

The permutations in Theorem 8 work with thresholds zero. To swap
nonconsecutive positions $`i<j`$, the same $`-c_k`$ lies strictly
between $`c_i`$ and $`c_j`$. The property also survives attaching a
leaf $`w`$ at $`u`$. Start with each old vector extended by a zero at
$`w`$ and add either sign of $`\varepsilon(\mathbf e_w-\mathbf e_u)`$.
For the old edges transfer with the perturbation fixed. All the old
strict sign changes survive for small enough $`\varepsilon>0`$, by
finiteness. For $`uw`$ just flip the perturbation, using threshold
zero at $`w`$.

For given thresholds and a finite set of candidates there is an exact
test. For each edge $`uv`$, group vectors that agree off $`u,v`$ and
have the same $`r_u+r_v`$. With no form at its threshold, delete a
whole group if the signs are constant on it. Keep repeating for all
edges. No possible family can lose a vector this way, and at termination
any nonempty remainder works.

Call a set with this property a *transfer set*. It does not mention
the lists, so one transfer set settles all lists on its graph at once.
Along a line in the direction $`\mathbf e_u-\mathbf e_v`$ the forms
through $`u`$ increase, those through $`v`$ decrease, and the rest are
constant. So the test keeps a line exactly when its remaining vectors
do not all lie between the same two consecutive thresholds.

**Experimental check.** Take the integer vectors in $`[-K,K]^V`$ with
coordinate sum $`-2`$, threshold $`-1/2`$ on each coordinate and
$`1/2`$ on each edge sum. Transfers keep the coordinate sum, so one
sum suffices. The exact test leaves a transfer set on every connected
graph with 3, 4, 5 or 6 vertices for $`K=3,3,4,12`$ respectively. On
six vertices $`K=8`$ already covers 104 of the 112 graphs. With these
parameters the next smaller box fails on some graph of each of the
first three orders, and $`K=7`$ fails on six vertices. With $`K=3`$
no coordinate sum and no pair of thresholds from
$`\{\pm1/2,\pm3/2,\pm5/2\}`$ give a transfer set on all 5-vertex
graphs. So the boxes grow with the order, at least while one threshold
serves all coordinates and one serves all edge sums.

**Question.** Does every graph have a transfer set? A positive answer
would prove the List 1-2 Conjecture. Attaching a leaf preserves the
property, as shown above, and so a smallest graph without one has
minimum degree at least two.

## Choosing all remaining labels at a vertex

Choose an order of the vertices and a sign for each vertex. When
a vertex is processed, choose the high label on both its own slot
and every edge to a later vertex if its sign is positive. Choose
all low labels there if its sign is negative. Does every instance
of List 1-2 admit a proper solution of this form?

This asks for a proper total vector at a vertex of a zonotope.
Write $`p_i`$ for the all-low totals and $`b_i,a_{ij}`$ for the
positive vertex and edge gaps. The convex hull of the attainable
vectors is the Minkowski sum

```math
p+\sum_i[0,b_i]\mathbf e_i+
\sum_{ij\in E(G)}[0,a_{ij}](\mathbf e_i+\mathbf e_j).
```

A linear objective exposing a vertex has a nonzero coefficient
on every slot. We may perturb its vertex coefficients $`r_i`$
so their magnitudes are distinct while keeping the same vertex
exposed. On an edge the larger magnitude determines the sign of
$`r_i+r_j`$. Thus ordering by decreasing magnitude and using
the signs of $`r_i`$ gives precisely the rule above. Conversely,
any order and signs can be realized by choosing distinct
magnitudes in that order.

The rule suffices on all complete multipartite graphs, since the
maximizer in [Theorem 8](#complete-multipartite-graphs) uses
nonzero coefficients for all slots. The property also survives
adding a leaf $`w`$ at $`u`$. Absorb the two respective labels of
$`uw`$ into the two choices at $`u`$ in the old graph, adding the
low labels and the high labels. Use a signed order on the old
graph with this new list at $`u`$. Put $`w`$ last. The sign at
$`u`$ gives the correct label for $`uw`$ and either sign at $`w`$
leaves the total at $`u`$ unchanged. At least one sign avoids
equality. In particular the rule works on all forests.

### Cycles with arbitrary gaps

The rule also works on every cycle. We first prove that on a path
it can distinguish neighbors while avoiding the all-high total
at each endpoint. On a two-vertex path keep the edge low by
processing the first vertex with negative sign. The other
vertex can use either sign and both endpoints stay below their
all-high totals.

For a longer path, try an interior vertex as the first vertex.
Process each arm in order away from this root. At any vertex on
an arm, regard its own total and sign as given while considering
the rest of the arm. The arm excludes at most one pair of this
sign and total. For a single remaining edge, a negative
sign leaves two choices at the end. A positive sign forces the
end's vertex label low to avoid its all-high total, excluding
one total at the current vertex.

For the induction, the next vertex has two totals, one for each
sign, after computing the edge label to it. Its shorter arm
excludes at most one sign and total. For that sign, the two
possible labels on the edge from the current vertex give
distinct totals. Thus at most one sign at the current vertex
can place the next vertex at the excluded pair. Only in this
case does just one choice remain at the next vertex and forbid
one total at the current vertex.

Suppose every interior root fails with both signs. At each such
root the two arms then exclude opposite signs, at the actual
totals of the root for those signs. Consider consecutive interior
vertices $`i,j`$, with $`j`$ to the right of $`i`$. When
processing $`j`$ after $`i`$, the total at $`j`$ for a fixed
sign equals what it would achieve as root exactly when $`i`$
has the same sign. The only possible difference is the label
on $`ij`$. Thus the right arm at $`i`$ can exclude a sign only
if it is the sign excluded by the right arm at $`j`$. At the
rightmost interior vertex this sign is positive by the
single-edge case. The same argument gives a positive excluded
sign on the left throughout, contradicting opposite signs.
This proves the path claim.

On a cycle, start with a vertex at the largest all-high total
and give it positive sign. The remaining path has this vertex
as a neighbor of each endpoint. Use the path claim, with the
two chosen edge labels absorbed into the endpoint offsets.
The endpoint totals are strictly below their all-high totals,
which are at most the total of the first vertex. Together with
leaf addition this proves the rule on all pseudoforests.

**Finite check.** The rule succeeds on every connected graph
through six vertices with all-low totals independently in
$`\{0,1\}`$ and all gaps independently in $`\{1,2\}`$.
The all-low totals are arbitrary inputs, since the lower vertex
labels can absorb the lower edge labels. The counts by order
were as follows.

| Vertices | Instances |
| ---: | ---: |
| 2 | 32 |
| 3 | 768 |
| 4 | 36,864 |
| 5 | 3,162,112 |
| 6 | 565,706,752 |

To reproduce the check, generate connected graphs with `geng -qc n`.
Enumerate the two choices for each all-low total and each gap.
For each instance, branch on the next vertex $`i`$ and its sign.
Its current total is final with the negative sign. With the
positive sign add $`b_i`$ and the gaps to all its unprocessed
neighbors, adding each such edge gap at that neighbor too.
Prune a branch if the final total at $`i`$ equals that of a
processed neighbor. Stop as soon as one full order succeeds.

### Two forbidden totals can obstruct an extension

Imposing separate target restrictions on the last two vertices
of a signed order can make their completion impossible even when
their targets are distinct. Take an edge $`xy`$ of gap one, with
all-low totals $`0,-3`$ and vertex gaps $`1,3`$. Forbid $`2`$
at $`x`$ and $`-3`$ at $`y`$. If the sign at $`y`$ is negative,
the edge must be high to avoid $`-3`$. The rule then forces a
positive sign at $`x`$, giving it forbidden total $`2`$. If
the sign at $`y`$ is positive and that at $`x`$ is negative,
the endpoints tie at either edge label. If both are positive,
the edge is high and $`x`$ again has total $`2`$. The ordinary
choices can use the high edge and both low vertex labels, giving
$`1,-2`$. Thus this extension argument would need to control
the old endpoints that supply the targets.

## Orders on the totals of a bipartite graph

Write $`a_e`$ for the positive gap between the two labels on edge $`e`$
and $`b_v`$ for the corresponding gap at vertex $`v`$.

**Theorem 9.** Each of the following conditions suffices for a bipartite
graph. The offsets of the lists are arbitrary.

1. Every integer relation $`\sum_e n_e a_e=0`$ has $`\sum_e n_e`$ even.
   There is no condition on the vertex gaps. Examples include any set
   of odd multiples of a fixed positive number and any set of distinct
   gap sizes linearly independent over the rationals.
2. In some common unit all gaps are positive integers, and on each
   edge $`uv`$ at least two of the following numbers agree.

   $`\displaystyle v_2(b_u),\quad v_2(a_{uv}),\quad v_2(b_v).`$
3. We can color the attainable totals with three ordered colors so
   that changing just a vertex label always changes its color, and
   changing the label on a tied edge never moves its common total
   from the middle color to the middle color.

The second condition allows all gaps to be chosen independently from
$`\{1,2,3,6,10\}`$. The third covers any gaps that in some common unit
are integers indivisible by three. This includes arbitrary powers of
two with nonnegative exponents. Just use the floor of the scaled
total modulo three as its color.

*Proof.* Let $`A,B`$ be the two parts. Choose a strict total order on
the finite set of all attainable totals. If $`f`$ gives the positions
in that order, choose the labels to maximize

```math
\sum_{u\in A} f(s_u)-\sum_{v\in B} f(s_v).
```

If $`uv`$ is tied, changing its edge label moves both endpoints by
the same amount and leaves the objective unchanged. So there are two
maximizers with the same vertex labels and common totals $`t`$ and
$`t+a_{uv}`$. At each maximizer the current total must beat the
alternative obtained by changing just the vertex label, higher in the
order for $`u\in A`$ and lower for $`v\in B`$.

**First order.** Let $`H`$ be the additive group generated by the edge
gaps. The first hypothesis says exactly that the map
$`\chi(\sum_e n_e a_e)=\sum_e n_e\bmod 2`$ is well-defined. Choose a
representative $`r`$ in each coset of $`H`$ meeting the attainable
totals. Give $`s`$ the bit $`\chi(s-r)`$. Put the zero bits first in
increasing numerical order, then the one bits in decreasing order.
Translating two totals by any edge gap reverses their comparison
whenever the translated totals are also attainable. Indeed both bits
flip and numerical order is preserved. Thus the same vertex label at
$`u`$ cannot be optimal at both maximizers. This proof only needs
two choices at one endpoint of each edge.

**Second order.** For a graph with an edge, scale to the common unit.
Let $`k`$ be the largest valuation of any gap. Order totals by the
low $`k+1`$ bits of
$`\lfloor s\rfloor`$, comparing the least significant bit first, with
one preferred to zero. Break remaining ties by numerical order. Bits
of negative integers are read modulo $`2^{k+1}`$.

Changing the vertex label at $`w`$ toggles bit $`v_2(b_w)`$ and
preserves all lower bits. Thus at a maximizer that bit is one on
$`A`$ and zero on $`B`$. A tie is impossible if the two vertex gaps
have the same valuation. Otherwise the edge gap has the valuation of
one of the vertex gaps. Changing the edge label then toggles precisely
the bit required at that endpoint, a contradiction.

**Third order.** Order by color, breaking ties arbitrarily. A vertex
in $`A`$ cannot have the bottom color since changing its vertex label
would improve it. Likewise a vertex in $`B`$ cannot have the top color.
Thus the common total must have the middle color at both maximizers,
contrary to the hypothesis. $`\square`$

The signed objective uses bipartiteness to cancel the contributions
of tied endpoints. [Theorem 40][bipartite] handles arbitrary gaps
by a different maximization.

## Adding pairs of vertices

**Theorem 10.** Let $`A`$ be an independent set in $`G`$, with
$`H=G-A`$ satisfying the [cut criterion](#a-cut-criterion-for-arbitrary-lists).
Suppose we can pair up the vertices of $`A`$ so that in each pair
$`a,b`$ the neighborhoods differ by at most one vertex. Then $`P_G`$
has a nonzero squarefree coefficient. In particular the lists may have
arbitrary gaps.

For example, take any bipartite graph and replace each vertex on one
side by two copies with the same neighbors. We can even add one edge
from one copy of each pair to the opposite side. The extra edges can
all go to the same vertex.

*Proof.* Write $`\tau`$ for the permutation exchanging the two members
of each pair. In $`D_G`$ orient the factors for $`A`$ with the variable
from $`A`$ first. Use the test polynomial

```math
Q=D_H\prod_{a\in A}\prod_{u\in N(\tau(a))}(z_a+z_u).
```

We have $`Q\in\mathcal P(X_G)`$. Indeed the proof of Theorem 6
puts $`D_H`$ in $`\mathcal P(X_H)`$. At a common neighbor of a
pair we use both actual edge forms. If $`u`$ is adjacent just to
$`a`$ in the pair, the test needs $`z_b+z_u`$ instead. Use

```math
z_b+z_u=(z_a+z_u)+z_b-z_a.
```

This uses only the edge form we had left over and the two unused
vertex forms in the pair. The expansions for different pairs use
disjoint slots.

To compute $`\langle D_G,Q\rangle`$, take independent complex variables
with density $`\pi^{-1}e^{-|z|^2}`$ in the plane. For polynomials with
real coefficients,

```math
\langle f,g\rangle=\mathbb E[f(z)\overline{g(z)}].
```

Indeed the angular integral gives zero for unequal powers of $`z`$
and $`\bar z`$, and the radial integral gives $`k!`$ for equal powers
$`k`$. Hold the variables $`w`$ of $`H`$ fixed and write

```math
F_a(t)=\prod_{u\in N(a)}(t-w_u)=\sum_j c_{a,j}(w)t^j.
```

The factors at $`a`$ are $`F_a(z_a)`$ in $`D_G`$ and
$`(-1)^{d_b}F_b(-z_a)`$ in $`Q`$, where $`b=\tau(a)`$ and
$`d_b=\deg_G(b)`$. Integrating in $`z_a`$ gives

```math
(-1)^{d_b} K_{ab}(w),\qquad
K_{ab}(w)=\sum_j(-1)^j j!\,c_{a,j}(w)\overline{c_{b,j}(w)}.
```

Since $`K_{ba}=\overline{K_{ab}}`$, the remaining integral, up to one
overall sign, is

```math
\mathbb E_w\!\left[
  |D_H(w)|^2\prod_{\{a,b\}\text{ paired}}|K_{ab}(w)|^2
\right].
```

It is strictly positive. The term $`j=0`$ of each $`K_{ab}`$ has
strictly higher total degree than every other term. In particular,
set the coordinates of $`w`$ to distinct positive numbers and multiply
them all by a sufficiently large constant. All factors are then
nonzero, and stay nonzero on a neighborhood. This proves the theorem
by the squarefree coefficient pairing. $`\square`$

The integration argument works for **any** pairing of an independent
set. Only the proof of $`Q\in\mathcal P(X_G)`$ used the neighborhood
condition and the cut criterion on $`H`$. For a proposed pairing we
can instead check the directional bounds for $`Q`$ directly. This
is finite. Replace the distinct positive absolute values in a
direction by $`1,\ldots,k`$, keeping all signs and zeros. This
preserves which factors of $`Q`$ and which forms in $`X_G`$ vanish.

## Separating two kinds of edge gaps

**Theorem 11.** Let $`G`$ be bipartite. Suppose that in some common
unit all edge gaps are integers. Write $`O`$ and $`E_0`$ for the
spanning graphs of odd and even gaps. The vertex lists are arbitrary.
Each of these conditions suffices for List 1-2.

1. $`O`$ has at most two components, counting isolated vertices.
2. $`E_0`$ has maximum degree at most two.
3. $`E_0`$ is a forest.
4. Within each component of $`E_0`$, the edge gaps satisfy the first
   condition of Theorem 9.

In particular we can allow any two 2-adic valuations among the edge
gaps. Divide by their largest common power of two. Then the remaining
even gaps, if any, are odd multiples of one number. For instance the
edge gaps can be chosen independently from $`\{1,3,8,24\}`$.

More generally, we can use any homomorphism from the additive group
generated by the edge gaps to $`\mathbb Z/2`$, calling gaps with
image one odd and the rest even. For example, if the distinct gap
sizes are $`1,\sqrt 2,1+\sqrt 2`$, we can make any one of the three
sizes even and the others odd.

### A problem with choices on one side

Consider a bipartite graph $`J`$ with parts $`C,N`$. At each vertex
of $`N`$ the vertex label is **fixed**. Each vertex of $`C`$ and
each edge still have two choices. Seek different totals on adjacent
vertices, subject to one extra requirement.

> At each $`v\in C`$, at least one of its vertex label and incident
> edge labels must take its larger value.

We first reduce the original bipartite problem to this one for a
subgraph of $`E_0`$ with at most one member of $`C`$ per component
of $`O`$.

Give each total a bit that toggles on translating by an odd edge gap
and stays put on translating by an even one. For integer edge gaps
use the parity of the floor. For a general homomorphism use coset
representatives as in the first order in Theorem 9. Prescribe opposite
bits on the two parts of $`G`$. Call a vertex a *defect* if it has
the wrong bit.

Choose labels with as few defects as possible. There is at most one
per component of $`O`$, since changing the labels along an odd-gap
path between two defects corrects both and preserves all other bits.
Also at a defect the two vertex labels give the same bit. Whether the
two labels give the same bit is independent of the edge choices,
since every edge change acts identically on both bits.

Whenever both vertex labels give the same bit, temporarily insist on
the lower one. This does not affect the minimum. Among these assignments
with the minimum number of defects, choose one maximizing

```math
\sum_{v\text{ a defect}} s_v-\sum_{w\text{ not a defect}}s_w.
```

Write $`C`$ for its defects and $`N`$ for the other vertices. Edges
within either set are already settled by their bits. Let $`J`$ consist
of all even-gap edges between the sets. We can change any labels on
$`J`$ freely without affecting the bits or the objective. Thus every
such change leaves us at a maximum.

Consider an odd-gap edge $`vw`$ with $`v\in C`$ and $`w\in N`$.
Changing its label exchanges the defect and changes both totals by
the same amount. The change in the objective is $`2(s_w-s_v)`$, so

```math
s_v\ge s_w \qquad\text{for every choice on }J.
```

Equality requires every edge of $`J`$ at $`v`$ to be at its lower
label. Otherwise decreasing such a label would violate the inequality,
since it does not affect $`w`$. Now restore both vertex choices at
$`C`$. Raising the label at $`v`$ makes the inequality strict. Thus the
extra requirement on $`J`$ rules out every remaining odd-gap tie.
The frozen edges merely give fixed offsets in the problem on $`J`$.
This proves the reduction.

### A second choice of bits

Here is a direct solution of the problem on $`J`$ in case 4. Work in
one nontrivial connected component of $`J`$ at a time. Isolated vertices
can use their higher labels whenever available. Use a **new** bit
$`p(t)`$ on totals, toggled by every edge change in this component.
Such a bit exists by the first construction of Theorem 9.

Start with all vertex labels in $`C`$ high. Suppose some $`v\in C`$
can toggle its bit by changing its vertex label. Prescribe opposite
bits on the two parts. We can achieve this prescription by changing
edge labels if the number of incorrect bits is even. Just pair up the
incorrect vertices and change edges along a path for each pair.

Try both prescriptions, interchanging zero and one. If either works
with the high vertex labels we are done. Otherwise choose the one in
which $`v`$ has the correct bit initially, starting with all edge labels
low. Lower its vertex label. There are now evenly many incorrect bits,
including the bit at $`v`$. The path correction must change an odd
number of edges at $`v`$. Thus at least one incident edge ends high,
as required.

It remains to consider the case where no vertex label toggles its
bit. With the vertex labels still high, put $`f(t)=(-1)^{p(t)}e^t`$
and choose edge labels maximizing

```math
\sum_{v\in C}f(s_v)-\sum_{w\in N}f(s_w).
```

Break ties by maximizing the sum of the edge labels. An edge change
by $`h`$ multiplies both endpoint values of $`f`$ by $`-e^h`$.
Consequently $`f(s_v)\ge f(s_w)`$ on each edge $`vw`$ with
$`v\in C`$, and a tied edge has its higher label.

If $`vw`$ is tied, changing its edge label preserves optimality and
reverses the sign of $`f(s_v)`$. Thus every other neighbor of $`v`$
has a value of $`f`$ at most the smaller of the two values at $`v`$.
Now lower the vertex label at every $`v\in C`$ incident to a tie,
leaving the edge labels as they were. This preserves the sign at
$`v`$ and strictly decreases the magnitude. The new value lies
strictly between the two just considered, so it differs from every
neighbor's value. The original tied edge gives the required higher
label. This proves case 4.

### Omitting one variable per vertex

A sufficient condition for the problem on $`J`$ is a nonzero squarefree
coefficient using no vertex variables at $`N`$ and omitting exactly one
variable from each group

```math
\{y_v\}\cup\{x_{vw}:w\in N_J(v)\},\qquad v\in C.
```

These groups partition the variables still available. Set each omitted
variable to its larger value and apply the Nullstellensatz to the
others. This even allows us to forbid an arbitrary single pattern in
each group by fixing the omitted variable opposite to that pattern.

Here is one way to find such a coefficient. For each nonisolated
$`v\in C`$ use $`y_v`$ and omit one incident edge variable. For an
isolated vertex omit $`y_v`$. On $`C`$ draw an arc $`v\to u`$ when
$`u\ne v`$ and there is a selected $`x_{vw}`$ with $`uw\in E(J)`$.
It suffices that this directed graph has no odd directed cycle.

Indeed, expand the product of the factors $`s_v-s_w`$, $`v\in C`$.
Each group at $`v`$ supplies as many variables as there are factors
at $`v`$. Using one in a factor at $`u\ne v`$ contributes a minus
sign and follows an arc $`v\to u`$. In a term giving the specified
monomial these moves balance at every vertex, so they split into
directed cycles. Thus every term has positive sign. There is at least
one term using only moves within groups. Order the edges at each
$`v`$ with the omitted one last, use $`y_v`$ in the first factor
and use each earlier edge variable in the next factor.

This works if $`|C|\le2`$. It also works for a forest. Root every
nontrivial tree in $`N`$ and omit the parent edge at each $`v\in C`$.
Every arc then goes down the tree. This proves cases 1 and 3.

### Two edges per vertex on the variable side

Suppose now that $`\deg_J(v)\le2`$ for $`v\in C`$, with no bound
on $`N`$. Order $`N`$ arbitrarily. At each nonisolated vertex in
$`C`$ omit the edge to its last neighbor and use the vertex variable.
To compute the coefficient use the pairing of Theorem 6. At a vertex
of degree one the two polynomials supply $`z_v-z_w`$ and $`z_v`$.
The exponents of $`z_v`$ must match, giving a factor one.

At degree two with neighbors $`i<j`$ the polynomials supply

```math
(z_v-z_i)(z_v-z_j),\qquad z_v(z_v+z_i).
```

Matching the exponents of $`z_v`$ and including their factorials
gives a choice of a scalar $`2`$, the pair $`(-z_i,z_i)`$, or the
pair $`(-z_j,z_i)`$. The last choice cannot contribute. It increases
the sum of the neighbor indices on the first side over the second,
and no other choice decreases it.

If $`k`$ vertices of degree two have the same first neighbor $`i`$,
their combined contribution after matching the powers of $`z_i`$ is

```math
M_k=\sum_{r=0}^k\binom kr 2^{k-r}(-1)^r r!
    =(-1)^k k!\sum_{j=0}^k\frac{(-2)^j}{j!}.
```

The coefficient is the product of these numbers. For $`k=0,\ldots,5`$
they are $`1,1,2,2,8,-8`$. The sum on the right is positive at
$`k=5`$ and stays positive, by grouping later terms in pairs starting
with the positive term at $`j=6`$. This proves case 2. $`\square`$

**Open step.** Does every bipartite graph have a coefficient omitting
exactly one variable per group as above? [Theorem 40][bipartite]
gives the weaker statement about avoiding the all-low pattern.

## Small vertex gaps

**Theorem 12.** On a bipartite graph, it suffices to have
$`a_{uv}>\min(b_u,b_v)`$ at every edge, with arbitrary real offsets.

*Proof.* Write $`A,B`$ for the parts. Give every vertex its higher
label. Choose the edge labels to maximize

```math
\sum_{u\in A}s_u^2-\sum_{v\in B}s_v^2,
```

breaking ties by maximizing the sum of the edge labels. On $`uv`$
with $`u\in A`$ a change of $`h`$ in the edge label changes the
objective by $`2h(s_u-s_v)`$. Thus a higher edge label implies
$`s_u\ge s_v`$, and a lower one implies $`s_u\le s_v`$. Every tied
edge has its higher label.

If $`uv`$ is tied at $`t`$, lowering its label gives another maximizer
of the quadratic objective. At both maximizers all other incident edges
keep the same labels. Hence no other neighbor of either endpoint has
a total strictly between $`t-a_{uv}`$ and $`t`$. Also $`u`$ has no
second tied edge. Such an edge would still have its higher label even
though its endpoint in $`A`$ now had the smaller total.

Consequently each component of tied edges is a star centered in $`B`$.
If the gap at the center is smaller than the largest edge gap in the
star, lower the vertex label at the center. Otherwise lower the vertex
labels at all the leaves. In the latter case the hypothesis guarantees
that each leaf gap is smaller than its incident edge gap.

Exactly one endpoint of every tie moves. A strict inequality cannot
be lost. Even when its higher endpoint moves, it stays above the old
total of the lower endpoint by the open interval property just proved.
$`\square`$

If all vertices in $`A`$ have smaller gaps than every edge incident
to them, we may leave all vertex labels in $`B`$ fixed arbitrarily
and always lower the leaves. Each vertex whose label we lower has
an incident edge with its higher label. So this also solves the
[problem with choices on one side][split] under that gap hypothesis.

The strict inequality matters in this proof. At equality the lower
endpoint of the open interval may itself be a neighbor's total.

### Combining the gap bound with a bit

Choose a homomorphism to $`\mathbb Z/2`$ on the additive group
generated by **all** the gaps. As before, call a gap odd or even by
its image and use the corresponding bit $`p(t)`$ on totals.

**Proposition.** On a bipartite graph the odd edge gaps can be
arbitrary. At each even edge gap $`a_{uv}`$ it suffices that

- both vertex gaps are odd, or
- at least one vertex gap is even and strictly smaller than $`a_{uv}`$.

Taking the zero homomorphism gives Theorem 12. With integer gaps,
for example, the ordinary parity map allows gap one on any edges,
and allows gap four on an edge with vertex gaps two and 100.

*Proof.* Put $`f(t)=(-1)^{p(t)}e^t`$. Keep the vertex labels with
even gaps high. Optimize the remaining choices by maximizing

```math
\sum_{u\in A}f(s_u)-\sum_{v\in B}f(s_v)
```

and then the sum of the edge labels. A vertex with odd gap has
positive $`f`$ on $`A`$ and negative $`f`$ on $`B`$, since changing
its label reverses the sign. On any edge $`uv`$ from $`A`$ to $`B`$,
changing its label multiplies both values by the same factor. This
factor is negative for an odd gap, and for an even gap is greater
than one when increasing the label and less than one when decreasing
it. Therefore

```math
f(s_u)\ge f(s_v)
```

on all odd edges and all edges at their higher label. The reverse
inequality holds on even edges at their lower label.

Every tied edge is high. Flipping it preserves the first maximum, so
the values of $`f`$ at other neighbors of either endpoint cannot lie
strictly between the old and new values. A tie on an odd edge also
requires both vertex gaps even, since the flip reverses both signs.
Ties with positive $`f`$ form stars centered in $`B`$, since flipping
one decreases the common value and precludes a second high tie at
its endpoint in $`A`$. For negative $`f`$ the centers are in $`A`$.

We can lower a vertex label of even gap if it meets a tied edge
of odd gap or of larger even gap. In either case the new value of
$`f`$ lies strictly between the two values for the edge flip. Each
tie has such an endpoint, by the hypothesis and the sign rule for
odd vertex gaps. In each star lower just the center if possible,
otherwise all the leaves. This breaks every tie. Every change moves
$`f`$ closer to zero without changing its sign. Between neighbors
of the same sign, the one farther from zero cannot reach or pass
the old value of the other, by the open interval property. Thus no
new equality arises. $`\square`$

## Cliques on one side of a cut

**Theorem 49.** Let $`N`$ be independent and let $`C=V\setminus N`$
induce a disjoint union of cliques. Use two choices per slot and
write $`b_i`$ for the vertex gaps. Assume the following.

- Within a clique the vertex gaps and internal edge gaps are all
  equal. Different cliques can use different gaps. On a clique of
  size two the edge label can be fixed arbitrarily.
- Split $`N`$ into $`N_0,N_1`$. We can fix the vertex labels
  on $`N_0`$ arbitrarily. For a crossing edge $`ij`$ with $`i\in C`$
  and gap $`a_{ij}`$, require
  $`a_{ij}>b_i`$ if $`j\in N_0`$ and
  $`a_{ij}>b_j`$ if $`j\in N_1`$.

Then List 1-2 holds, with arbitrary offsets. We can also forbid
one total at each vertex isolated in $`G[C]`$. In particular,
on a bipartite graph with one part fixed, one forbidden **total**
per vertex on the other side is possible whenever its vertex
gaps are strictly smaller than its incident edge gaps.

### Maximizing with the internal labels

Start with the vertex labels on $`N_1`$ high. On each clique of
size $`k\ge2`$ with gap $`b`$, allow any ordering of its vertices,
numbered from zero. Use the ordering to give them internal
increments

```math
0,b,2b,\ldots,(k-1)b
```

over the all-low choices. Indeed raise the edge between positions
$`i,j`$ if $`i+j\ge k`$, and the vertex at $`i`$ if $`2i\ge k`$.
Among all positions there are $`i`$ partners passing the test,
including the position itself exactly when we raise its vertex
label. For $`k=2`$ the internal edge is never used for an
increment.

At each singleton $`i`$ let $`F_i`$ be its forbidden total,
choosing one arbitrarily if necessary. Allow either vertex label
and let $`y_i`$ indicate high. Maximize over these choices, the
clique orders and the crossing labels

```math
\sum_{i\in C}s_i^2-\sum_{j\in N}s_j^2
      -2\sum_{i\text{ singleton}} F_i b_i y_i.
```

At every maximum the totals within each clique strictly increase
in the chosen order. Indeed their values before the internal
increments must be nondecreasing, since otherwise swapping two
increments increases the objective. At a singleton, if its total
with low label is $`r`$, the gain from high is
$`2b_i(r+b_i/2-F_i)`$. Thus its chosen total is strictly below
$`F_i`$ for low and strictly above for high.

### Repairing crossing edges

For each crossing edge prefer high if its end in $`N`$ belongs
to $`N_1`$. Otherwise prefer the same high or low choice as at
its vertex in $`C`$. Among maxima maximize the number of
preferences met.

As in [Theorem 12](#small-vertex-gaps), changing a crossing label
by $`h`$ changes the objective by $`2h(s_i-s_j)`$. Thus at
**every** maximum a high crossing edge has $`s_i\ge s_j`$ and
a low one has $`s_i\le s_j`$. Each tied crossing edge can be
flipped at no cost, so at the selected maximum it has its
preferred label.

At a vertex of $`C`$ there cannot be two high ties, since
lowering one would violate the inequality at the other. Likewise
there cannot be two low ties. At a vertex of $`N`$ all ties have
the same label. Lowering a high tie would violate the inequality
at a low tie there.

Make these changes to the **vertex** labels.

1. For each vertex of $`C`$ tied to $`N_0`$, flip its vertex label.
2. For each vertex of $`N_1`$ with a tie, lower its vertex label.

Ties of the first kind break immediately. On a tie of the second
kind the active vertex cannot move down, since that would
require a second high tie there. Thus this tie breaks too.

For each moved vertex mark one tied edge responsible for its
move. The direction of motion agrees with flipping the marked
edge, and the distance is strictly smaller. **Any matching of
tied edges** could have been flipped simultaneously, keeping
the same maximum of the quadratic objective, since the changes
have disjoint endpoints.

Consider a previously strict crossing comparison. If just one
end moved, flipping its marked edge would have preserved the
weak inequality on this comparison. The actual smaller change
preserves strictness. If both moved, their marked edges are
disjoint. Indeed the mark for the active vertex goes to $`N_0`$,
and the mark for the other vertex cannot be the comparison
itself. At all four combinations of flips the same weak
inequality holds. The actual difference is a convex combination
of the four differences with positive weight on the original
strict one.

Likewise the marks at two moved vertices in one clique are
disjoint. If they shared a passive endpoint, the two original
totals in the clique would have been equal. At all combinations
of flips the same clique order is still maximizing, hence the
comparison is strict throughout. At a singleton the original
and flipped crossing choices put the total strictly on the same
side of $`F_i`$. These arguments compare numerical totals only.
The final vertex labels need no longer follow the clique
ordering rule. $`\square`$

### Other possible sets of internal increments

The same proof works for a component of $`G[C]`$ with any finite
nonempty family of internal assignments satisfying the following
condition. For each vector $`w`$ of internal increments in the
family and each internal edge $`ij`$, the convex hull of the
family's vectors contains

```math
w+t(\mathbf e_i-\mathbf e_j)\qquad\text{for some }t\ne0.
```

Indeed if the totals at $`i,j`$ were equal this transfer would
increase the sum of squares by $`2t^2`$, impossible by convexity.
For the repair we need strictness also between the flip choices.
With the internal assignment fixed, its advantage over any other
internal assignment is affine in the crossing contributions.
Thus it stays maximizing throughout their convex hull, and the
same transfer still rules out equality there.

For instance it suffices to realize all indegree vectors of
orientations as internal increments. Reversing an edge gives the
transfer. On a path of two edges use unit gaps at the edges and
leaves and gap two at the middle. For middle indegree two raise
just its label. For zero raise both leaf labels. For one, raise
only the edge to the leaf of indegree one.

## Assigning comparisons to binary digits

Let $`G^+`$ be obtained by adding one new vertex $`*`$ adjacent to
every original vertex. Regard the vertex label at $`v`$ as the label
of $`v*`$. We still only compare totals on the original edges.

**Theorem 13.** Suppose all gaps in some common unit are positive
integers, with arbitrary real offsets. Give a label with gap $`a`$
the level $`v_2(a)`$. If every level induces a forest of edges in
$`G^+`$, then List 1-2 holds for this assignment.

There is no restriction on $`G`$. For example, each level can be
a matching, or we can take any ordering of $`V(G^+)`$ and give
all edges with the same earlier endpoint their own level. In the
latter construction each level is a star.

### A rank test

Work over $`\mathbb F_2`$. For a level $`k`$, form a matrix $`M_k`$
whose rows are the comparisons and whose columns are the labels at
that level. Its entry at $`uv,f`$ is one if $`f`$ meets exactly
one of $`u,v`$, and zero otherwise. In particular $`uv`$ cannot
control its own comparison.

It suffices that every $`F\subseteq E(G)`$ satisfies

```math
\sum_k\,\mathrm{rank}\,M_k[F,:]\ge |F|. \tag{5}
```

Indeed, for each edge we can choose one of its rows, in one of the
matrices, so that within each matrix the chosen rows are independent.
Here is a proof. View the row spaces as separate summands of a direct
sum. Each edge offers a set of vectors, one per level. Condition (5)
says that the vectors offered by any set of edges span at least as
many dimensions as there are edges in the set.

Induct on the number of edges, the cases of zero and one being clear.
If a nonempty proper subset attains equality, first choose independent
representatives there. They span the entire space offered by the
subset. Pass to the quotient by that space. The same condition holds
for any set of remaining edges, by applying it before the quotient to
their union with the tight subset. Apply induction again and lift.
If there is no such subset, pick any nonzero representative for one
edge and quotient by its span. All nonempty subsets of the remaining
edges had at least one dimension to spare, so induction applies.

Start all labels low. Process the levels in increasing order. At
level $`k`$ we want bit $`k`$ of the floors of the two totals to
differ on every edge assigned to this level. Changing a label here
adds an odd multiple of $`2^k`$ to each affected total. This toggles
bit $`k`$ and leaves lower bits alone, even at negative totals. The
desired changes of the comparisons therefore give a linear system
in the choices at level $`k`$, with the chosen rows as its matrix.
Row independence gives a solution for any right hand side. No later
level changes these bits. This proves the test.

### Counting the possible rank losses

Fix a set $`F`$ of comparisons. Keep only the columns for edges of
$`F`$ and for the vertex labels at their endpoints. These columns
split over the connected components of $`F`$, since the new vertex
has no total to compare. Consider one component with vertex set $`U`$,
$`r`$ vertices and $`q`$ edges.

Before taking differences, a column is the incidence vector on $`U`$
of an edge of $`G^+`$ with the new coordinate omitted. Within each
level these columns are independent. A nonempty subset summing to
zero would be a forest in which only the new vertex could have odd
degree, impossible since a nonempty forest of edges has at least
two leaves.

Taking differences along the $`q`$ edges has kernel the constant
vectors on $`U`$. Thus at most one dimension is lost at a level,
and only when the all-ones vector belongs to the span. Fix any
$`v\in U`$. Such a level must contain a retained column meeting
$`v`$. There are only $`1+\deg_F(v)\le r`$ such columns in total,
using simplicity of the graph. Starting from $`q+r`$ columns we
therefore retain at least $`q`$ dimensions summed over the levels.
Adding the components proves (5) and Theorem 13. $`\square`$

### Real gaps

We can first apply a rational-linear map on the rational span of all
labels. A separation of the images implies a separation of the original
totals by additivity. For example, suppose the distinct positive gap
sizes are linearly independent over the rationals, and for each size
the corresponding edges of $`G^+`$ form a forest. Map the sizes to
distinct powers of two, extending them to a basis and mapping the
other basis elements to zero. The theorem applies.

The rank test alone cannot treat general lists. With just one level
all the rows come from differences on the original vertices, so their
rank is at most $`|V(G)|-1`$ for a nonempty graph. Even one cycle
already makes (5) fail.

## Keeping the first bit fixed

The rank test can lose a lot when many gaps are odd. There is still
freedom after prescribing the first bit. We can switch all the labels
on a cycle of odd gaps. To use this freedom, we look at the next
digit and keep track of products of **pairs** of such switches.

Here is the simplest form of the test. We allow arbitrary offsets.

**Theorem 14.** Suppose all vertex and edge gaps are odd integers in
some common unit. Choose a cut, let $`H`$ be the spanning graph of the
edges within its two sides and put $`d=|E(H)|`$. Compute the set
$`W_H`$ from the [parity question][parity], using $`H`$ in place of
$`G`$. It suffices to find a set $`S`$ of $`2d`$ edges of $`G`$ such
that an odd number of orientations of $`S`$ have indegree vector
$`2\alpha`$ for some $`\alpha\in W_H`$.

Here the edge set being oriented need not even contain $`E(H)`$.
For example, a triangle has $`d=1`$ at a maximum cut. If $`uv`$ is
the internal edge and $`w`$ the third vertex, take $`S=\{uv,uw\}`$.
The only qualifying orientation points both edges to $`u`$.

### The coefficient after a parity choice

We prove a test that also allows even gaps. Scale all gaps to positive
integers. Work with the floors of the totals throughout. Each label
change adds an integer, so the floor just changes the initial offset.
An inequality between floors suffices for the original problem.

Start with any assignment. The first bits of its totals give the two
sides of a cut. We will preserve these bits, so we need only compare
the endpoints of the $`d`$ edges of $`H`$ inside the sides. Put
$`q_v=(s_v-p_v)/2`$, where $`s_v`$ now denotes the integer total and
$`p_v`$ its first bit. We want $`D_H(q)\ne0`$.

Use the graph $`G^+`$ from Theorem 13. Write $`z_*=0`$ and
$`L_{ij}=z_i+z_j`$, so $`L_{v*}=z_v`$. Choose

- a set $`T`$ of labels of even gap, and
- $`2k`$ cycles $`C_1,\ldots,C_{2k}`$ in the odd-gap edges of
  $`G^+`$, where $`|T|+k=d`$.

The cycles may overlap. Form the following polynomial over
$`\mathbb F_2`$, summing over all partitions of the cycle indices
into pairs.

```math
Q(z)=\prod_{f\in T} L_f
 \sum_{\pi}\ \prod_{\{i,j\}\in\pi}
      \left(\sum_{f\in C_i\cap C_j}L_f\right).
```

**Test.** It suffices that

```math
\sum_{\alpha\in W_H}[z^\alpha]Q(z)=1
\quad\text{in }\mathbb F_2. \tag{6}
```

*Proof.* Introduce a Boolean variable for switching each cycle, and
one for switching each label in $`T`$. A label switched twice returns
to its original value. At every vertex each cycle meets an even
number of incident labels, as required to preserve parity.

Regard every function of the switches as its unique multilinear
polynomial over the rationals, reducing squares of variables to the
variables themselves. Uniqueness follows by evaluating on subsets
of the switches in increasing order of size. Write $`q_v`$ in this
form.

1. A switch in $`T`$ occurs only as a linear term, with coefficient
   the signed half-gap at each endpoint.
2. A monomial on $`j\ge2`$ cycle switches has coefficient divisible
   by $`2^{j-2}`$. Indeed, the parity of the sum of Boolean variables
   $`t_i`$ is $`(1-\prod_i(1-2t_i))/2`$. Multiply by the signed
   gap and divide by two once more for $`q_v`$. In particular, the
   coefficient of $`t_it_j`$ modulo two counts the common labels
   of $`C_i,C_j`$ incident to $`v`$.
3. The constant and linear coefficients are integers since $`q_v`$
   is integer-valued.

Let $`h`$ be the minimum valuation defining $`W_H`$. Extract the
coefficient of the product of **all** switches in $`D_H(q)`$. Divide
by $`2^h`$ and by the product of the signed half-gaps in $`T`$. We
claim that the result is an integer whose parity is (6).

Consider a term $`c_\alpha\prod_v q_v^{\alpha_v}`$. It uses $`d`$
factors. For each vertex and each monomial chosen from $`q_v`$, let
$`r`$ count its occurrences. Grouping equal choices gives the
multinomial multiplier $`\alpha!/\prod r!`$. Write $`R`$ for the
sum of $`r-1`$ over the distinct choices used, keeping different
vertices separate. The factorials in the denominator cost at most
$`R`$ factors of two.

Among the $`d-R`$ distinct choices we must see every switch in
$`T`$. Factor out the signed half-gaps as claimed. At most $`k-R`$
distinct choices remain to cover all $`2k`$ cycle indices. By item 2
their coefficients supply at least $`2R`$ factors of two, since a
choice of degree $`j`$ supplies at least $`j-2`$. After division by
$`2^h`$ the result is an integer, and it is even whenever $`R>0`$.

For an odd contribution we must therefore have $`R=0`$ and
$`\alpha\in W_H`$. Each cycle choice must have degree exactly two.
A higher degree would give another factor of two, and a lower degree
would not leave room to cover all indices. The pairs are disjoint.
Assigning the members of $`T`$ and the pairs to vertices with these
multiplicities gives precisely $`[z^\alpha]Q`$, by items 1 and 2.
This proves the claim. A nonzero multilinear coefficient ensures a
nonzero value at some Boolean assignment. $`\square`$

### Recovering the orientation test

When all gaps are odd, first set the bits for the desired cut using
the vertex labels. Use $`T=\varnothing`$ and take the triangle
$`*ij*`$ for each $`ij\in S`$. The only label two distinct triangles
can share is a vertex label at a common endpoint of their edges.
So a contributing partition in (6) pairs the edges at their heads.
Conversely an orientation with indegree $`2\alpha_v`$ at $`v`$ has
an odd number of such pairings there. Pair the first edge with any
of the other $`2\alpha_v-1`$ edges and continue. This proves
Theorem 14. $`\square`$

### A related test with no assumption on the gaps

The even indegrees in Theorem 14 also arise in the original
squarefree coefficient problem. This time compute $`W`$ for **all**
of $`G`$. Let $`p`$ be the minimum number of odd entries of a vector
in $`W`$.

**Proposition.** Choose a vertex set $`U`$ of size $`p`$ and an edge
set $`S`$ of size $`m-p`$. Count the orientations of $`S`$ with
all indegrees even such that adding one at each vertex of $`U`$
gives a vector in $`W`$. An odd count implies a nonzero squarefree
coefficient of $`P_G`$, and hence List 1-2 for arbitrary real lists.

*Proof.* Work over $`\mathbb F_2`$ with the squares of all vertex
and edge variables set to zero. For a list $`L`$ of variables write
$`e_j(L)`$ for the sum of all products of $`j`$ different entries.
Let $`X_v`$ be the list of edge variables at $`v`$. Form

```math
R=\sum_{\alpha\in W}\prod_v e_{\alpha_v}(y_v,X_v).
```

This is the reduction of the squarefree part of $`P_G`$ **after**
dividing its coefficients by $`2^h`$. Indeed each squarefree term
in a power of a sum of variables has coefficient the factorial of
the exponent.

Use new vertex variables $`w_v=y_v+\sum_{x\in X_v}x`$. This is an
invertible change in this ring, since in characteristic two every
linear form squares to zero. The identity
$`e_1(X_v)e_j(X_v)=(j+1)e_{j+1}(X_v)`$ follows by counting which
variable came first. Consequently

```math
\begin{aligned}
e_{2r+1}(y_v,X_v)&=w_v e_{2r}(X_v),\\ {}
e_{2r}(y_v,X_v)&=e_{2r}(X_v)+w_v e_{2r-1}(X_v),
\end{aligned}
```

where $`e_{-1}=0`$. Every odd entry thus forces a vertex variable.
To use just $`p`$ of them we must take precisely those forced, and
take the first term at every even entry. The coefficient of
$`\prod_{v\in U}w_v\prod_{e\in S}x_e`$ is now exactly the parity in
the proposition. If it is one then $`R\ne0`$ in the original
variables as well. $`\square`$

More generally, we can take $`U`$ of any size and $`|S|=m-|U|`$.
Require even indegrees just **outside** $`U`$, and still add one
at each vertex of $`U`$ before testing membership in $`W`$. These
parities are exactly all the coefficients of $`R`$ in the new
variables. The minimum size $`p`$ is useful because then every
indegree must be even.

### Cuts leaving a matching

**Corollary.** Suppose some cut leaves a matching $`H`$ inside the
two sides. Then List 1-2 holds for arbitrary odd integer gaps in a
common unit.

*Proof.* Work in one connected component at a time. Every orientation
of $`H`$ gives a different squarefree monomial of $`D_H`$ with
coefficient $`\pm1`$. Thus the test asks for an odd number of
orientations of $`S`$ giving each matched pair indegrees zero and
two, and every unmatched vertex indegree zero.

Contract the matched pairs to nodes, retaining parallel edges. If
there are unmatched vertices, choose a spanning forest rooted at those
vertices, one per tree. Take the edges of this forest together with
all matching edges for $`S`$. Each pair needs one incoming forest
edge, forcing the forest to point away from the roots. Direct the
matching edge toward the endpoint receiving that edge. This is the
unique qualifying orientation.

Now suppose the matching is perfect. If the 3-core is empty, use
[Theorem 4][core]. Otherwise the nodes meeting the 3-core induce a
multigraph of minimum degree at least three. A pair meeting the core
in just one vertex has at least three edges from that vertex into
other such nodes. A pair contained in the core has at least four.
At an endpoint $`v`$ of a longest path in this multigraph, at least
three edges go to vertices of the path. In particular they lead into
one component of the contracted graph minus $`v`$.

Choose three such edges and one edge from $`v`$ into each other
component. Take these edges, a spanning tree in each component, and
all matching edges except the one at $`v`$. This gives $`2d`$ edges.
Each node other than $`v`$ needs one incoming edge from outside its
pair. Hence each tree must receive exactly one edge from $`v`$, after
which its orientations are forced as before. Of the three edges into
the distinguished component, two must point back to $`v`$ and land
at the same original vertex. There are three ways to choose them if
all three meet the same vertex and one way otherwise. Both counts
are odd. $`\square`$

### A finite check

At least one maximum cut passes Theorem 14 for every connected
noncomplete simple graph through ten vertices. This is experimental
evidence about the test. The corresponding count for ten vertices
alone is 11,716,570 graphs up to isomorphism. The restriction to
noncomplete graphs matters. For instance no maximum cut of $`K_6`$
passes this test, though [Theorem 8][multipartite] applies.

Here is a way to repeat the check. Enumerate connected graphs with
[`geng`][nauty] and cuts up to complementation. For each maximum cut
expand $`D_H`$ by multiplying one factor at a time over the integers,
then compute $`W_H`$. Start with $`A=\{2\alpha:\alpha\in W_H\}`$.
Branch on the edges $`ij`$ of $`G`$ in any fixed order.

- Skipping the edge leaves $`A`$ unchanged.
- Including it replaces $`A`$ by the symmetric difference of
  $`A-\mathbf e_i`$ and $`A-\mathbf e_j`$, discarding vectors with
  negative entries.

Discard vectors exceeding any remaining degree. An empty set is a
failure, and reaching the zero vector is a success. Indeed, $`A`$
records exactly the residual indegree demands obtainable in an odd
number of ways from the included edges. Reaching zero automatically
uses exactly $`2d`$ edges.

The proposition for unrestricted lists also passes on all connected
noncomplete graphs through nine vertices, including 261,079 on nine
vertices. For this second check, group the vectors in $`W`$ with
$`p`$ odd entries by the set $`U`$ of their odd coordinates. Try
each group as the starting set $`A`$ after subtracting one on
$`U`$. The rest of the search is unchanged.

### A symmetry obstruction

Neither Theorem 14 nor the proposition with $`|U|=p`$ can work on
all connected noncomplete graphs. Take $`K_{23}`$ minus one edge.
[Theorem 8][multipartite] already settles this graph.

Let $`T`$ be the 21 vertices adjacent to everyone else. Color the
vertices with two colors according to the cut in Theorem 14, or
membership in $`U`$ in the proposition. Put $`F=E(G)\setminus S`$.
In both tests $`|F|\le12`$.

- In Theorem 14 a cut has size at most $`11\cdot12=132`$. Thus
  $`|F|`$ is at most $`2\cdot132-252=12`$.
- In the proposition the entries on $`T`$ of every vector in $`W`$
  are distinct. Swapping two of the corresponding variables negates
  $`D_G`$, so equal exponents would force the coefficient to vanish.
  Only 11 of the integers from zero to 22 are odd. Including the
  two other vertices gives at most 13 odd entries, and their number
  must be even since all the entries sum to 252.

There must be a nonidentity color-preserving involution of $`F`$
fixing every vertex outside $`T`$. Otherwise among components of
$`F[T]`$ having no edge of $`F`$ to the outside there are

- at most two isolated vertices, one per color, and
- at most one component of size two. Its ends must have opposite
  colors and two such components could be exchanged.

In counting edges of $`F`$, a component of $`r`$ vertices meeting
an edge to the outside contributes at least $`r`$ edges, including
that edge. A component of size $`r\ge3`$ contributes at least
$`r-1\ge2r/3`$. Allowing both isolated vertices and one component of
size two still requires at least

```math
1+\tfrac23(21-2-2)>12
```

edges, a contradiction.

The involution preserves $`G`$ and hence $`S`$. It pairs the
qualifying orientations without fixed points. Indeed the required
indegrees on vertices of $`T`$ of the same color are distinct. For
Theorem 14 use the same sign change argument on $`D_H`$ within
each side of the cut. For the proposition the addition of one is
the same within each color. Thus both counts are even. This does
not obstruct the [rooted forest question][parity], where we can
omit more edges.

## Multiplying before taking coefficients

The [unrestricted parity test][fixed-bit] uses a minimum valuation.
We can choose which exponents to examine more freely by first
multiplying by a monomial in the vertex sums. This works with any
prime and imposes no conditions on the lists.

Fix a prime $`p`$ and $`q=p^r`$ with $`r\ge1`$. Use the notation
$`c_\alpha=[z^\alpha]D_G`$, taking it to be zero if any entry is
negative. Put $`Y_i=(y_i,X_i)`$, the vertex variable and incident
edge variables. Work over $`\mathbb F_p`$ modulo the squares of all
these variables.

**Lemma.** Choose $`\delta\ge0`$ integral with
$`m+|\delta|=n(q-1)+qt`$. Put
$`\gamma(k)=(q-1)\mathbf1+qk`$. It suffices for List 1-2 that

```math
\sum_{\substack{|k|=t\\0\le k_i<p}}
 c_{\gamma(k)-\delta} \prod_i k_i!\,e_{\gamma_i(k)}(Y_i)
\ne0.
```

Here and below the conclusion is a nonzero squarefree coefficient of
$`P_G`$ over the integers.

*Proof.* Start over the integers. Substitute the sums $`s_i`$ of
the variables in $`Y_i`$ in $`z^\delta D_G`$. The term with
exponent vector $`d`$ contributes to the squarefree part

```math
c_{d-\delta}\,d!\prod_i e_{d_i}(Y_i),
```

still working modulo squares. We have

```math
v_p(d!)=\sum_{j\ge1}\sum_i\lfloor d_i/p^j\rfloor
\ \ge\ \sum_{j=1}^r
\frac{m+|\delta|-n(p^j-1)}{p^j}=:h'.
```

The right side is integral by the degree assumption. Equality
requires all remainders modulo $`q`$ to equal $`q-1`$ and all
entries to be less than $`pq`$. These conditions also suffice.
Thus precisely the $`d=\gamma(k)`$ in the lemma attain equality.

After dividing by $`p^{h'}`$ and reducing modulo $`p`$, the
factorials for such $`d`$ give a common nonzero constant times
$`\prod_i k_i!`$. Indeed in each factorial the nonmultiples of
$`p`$ contribute $`(p-1)!`$ per full block and the factorial of
the remainder. Divide the multiples by $`p`$ and repeat. The number
of full blocks in all steps is $`h'`$, and the bottom $`r`$ digits
are all $`p-1`$.

Hence the test implies that $`P_G\prod_i s_i^{\delta_i}`$ has a
nonzero squarefree coefficient. If $`P_G`$ vanished modulo squares,
so would this multiple. $`\square`$

### An arbitrary set of odd positions

Take $`p=q=2`$. For **any** vertex set $`U`$ with
$`m-|U|=2t`$, use $`\delta=\mathbf1_{V\setminus U}`$. Write
$`q_i=e_2(X_i)`$. The test reduces to

```math
\sum_{|T|=t} c_{\mathbf1_U+2\mathbf1_T}\prod_{i\in T}q_i\ne0
\qquad\text{in }\mathbb F_2[x_e:e\in E]/(x_e^2:e\in E).
```

Indeed $`e_3(Y_i)=s_i q_i`$, by counting the three choices of
the first edge in a triple. Thus every term has a common factor
$`\prod_i s_i`$. Multiplying an edge polynomial by this product
is injective, as seen from the coefficient of $`\prod_i y_i`$.

Equivalently, choose $`m-|U|`$ edges and count their orientations
with indegrees zero or two. Weight each count by the number of
orientations of **all** edges with the same indegrees increased
by one on $`U`$. An odd total suffices. This uses ordinary
orientation counts modulo two throughout, even when the exponent
vectors being tested do not belong to $`W`$.

### Forcing the exponents modulo three

**Proposition.** Let $`G`$ be connected. Write $`A`$ for the
vertices of degree at least four and $`B=V\setminus A`$.
Suppose the following hold.

1. Each vertex of $`A`$ has degree $`4,5,7`$ or $`8`$ in $`G`$.
2. Each component of $`G[B]`$ contains a cycle.
3. In each component of $`G[A]`$, the cycle rank plus the number
   of vertices of degree four or seven in $`G`$ is at most one.

Then $`P_G`$ has a nonzero squarefree coefficient. For example,
in maximum degree four, the third hypothesis just asks that the
vertices of degree four form an independent set.

*Proof.* If $`A`$ is empty use [Theorem 4][core]. Otherwise every
component of $`G[B]`$ has maximum degree at most three and has a
vertex of degree at most two. No induced subgraph can be cubic,
since it could have no edges leaving it. Order $`A`$ arbitrarily
first, then delete vertices of current degree at most two until
none remain. In the corresponding leading term of $`D_G`$, the
exponents $`\alpha_i`$ are the degrees at deletion and
$`c_\alpha=\pm1`$.

Take $`p=q=3`$ in the lemma and set

```math
\gamma_i=\begin{cases}
2 & i\in B,\\ {}
5 & \deg_G(i)\in\{4,5\},\\ {}
8 & \deg_G(i)\in\{7,8\}.
\end{cases}
```

Use $`\delta=\gamma-\alpha\ge0`$. Each $`\gamma_i`$ is the largest
of $`2,5,8`$ at most $`|Y_i|`$. Thus no other exponent vector
in the lemma can contribute. Increasing any entry would demand
more variables than are available there.

It remains to show $`\prod_i e_{\gamma_i}(Y_i)\ne0`$ modulo
three. Take all the vertex variables. We need to select edges with
a number of orientations of indegrees $`\gamma_i-1`$ nonzero
modulo three.

In each component on $`B`$ take a spanning tree and one extra
edge. Each vertex needs one incoming edge, so there are two
orientations per component, one for each direction on the cycle.
All selected crossing edges must point into $`A`$.

Take all edges inside $`A`$, and initially all crossing edges.
Vertices of degree four or seven need every edge incoming. The
others can spare exactly one. In a tree component on $`A`$, if
there is a vertex needing every edge, direct the tree toward it.
Otherwise choose a vertex with a crossing edge, omit one such
edge there, and direct the tree toward that vertex. These directions
are forced. In a unicyclic component every vertex must send out
one edge, giving two choices. Thus the total count is a power
of two. $`\square`$

### Deleting a single vertex of a 4-regular graph

**Proposition.** Let $`G`$ be connected and 4-regular. Suppose
$`H=G-v`$ has a monomial in $`D_H`$ with all exponents at most
two and coefficient nonzero modulo three. Then $`P_G`$ has a
nonzero squarefree coefficient.

*Proof.* Write $`N=|V(H)|`$. The degree of $`D_H`$ is $`2N-2`$.
For any $`w\in V(H)`$ we may take the exponent at $`w`$ to be
zero and every other exponent two. Indeed use the invertible change
to $`z_w`$ and $`z_i-z_w`$ for $`i\ne w`$ in the ring modulo cubes
over $`\mathbb F_3`$. Translation invariance removes $`z_w`$, so
the only possible surviving monomial is the product of the squares
of the differences. Setting $`z_w=0`$ proves the assertion.

In each component of $`H`$ choose a spanning tree and one extra
edge, possible since its minimum degree is at least three. Some
edge of $`H`$ is omitted since $`2N-2>N`$. Take $`w`$ at an end
of an omitted edge. In $`D_G`$ use exponent four at $`v`$ and the
exponents just chosen on $`H`$. This gives a nonzero coefficient
modulo three by taking the leading power at $`v`$.

Apply the lemma with $`p=q=3`$, $`\delta_v=1`$, $`\delta_w=2`$
and zero elsewhere. Extract all vertex variables, the chosen edges
of $`H`$ and all four edges at $`v`$. Exactly one vertex must use
exponent five. Only $`v,w`$ could reach five, and $`w`$ lacks a
selected edge. So $`v`$ uses its entire star, leaving two
orientations per component on $`H`$ as before. $`\square`$

For example the hypothesis holds if $`H`$ has a unique proper
three-coloring up to permutations of the colors. Fix the color
zero at $`w`$ and sum $`D_H`$ over the remaining colors in
$`\mathbb F_3`$. The two proper colorings with that fixed color
give equal nonzero values, since their colors differ by negation
and $`2N-2`$ is even. In the sum only the monomial with every
other exponent two can contribute, by summing powers in the field
and using the total degree.

### A question about squares

Here is a way to use several coefficients together. Work over
$`\mathbb F_2`$ modulo $`z_i^4`$ at every vertex. Let $`W_k(G)`$
consist of the homogeneous multilinear polynomials $`p`$ of degree
$`k`$ such that

```math
p(z_1^2,\ldots,z_n^2)\in
\mathrm{span}\,\left\{
  \prod_{ij\in F}(z_i+z_j): F\subseteq E(G),\ |F|=2k
\right\}.
```

**Question.** Is $`p\mapsto p(q)`$ injective on $`W_k(G)`$ for
every 3-degenerate graph? Here $`q_i`$ is the sum of all pairs of
distinct incident edge variables, modulo their squares as above.

An affirmative answer suffices for every such graph. Its graph
polynomial survives modulo fourth powers, since a degeneracy order
gives a leading monomial with all exponents at most three and
coefficient one modulo two. Choose a surviving monomial with as
many odd exponents as possible and let $`U`$ be their positions.
Differentiate $`D_G`$ once at each position in $`U`$. This operation
is well defined since fourth powers have derivative zero.

Only monomials odd throughout $`U`$ survive, and none can be odd
elsewhere. Thus the result is a nonzero $`p(z_1^2,\ldots,z_n^2)`$.
The product rule puts $`p`$ in $`W_k(G)`$ for $`2k=m-|U|`$.
The [test at those odd positions](#an-arbitrary-set-of-odd-positions)
is exactly $`p(q)\ne0`$.

There is a restriction on a possible kernel. For $`k\ge1`$ write
$`p=p_0+z_v p_1`$ at a vertex of degree two or three, and let
$`H=G-v`$. Then $`p_1\in W_{k-1}(H)`$. Indeed, collect all terms
of the spanning expression using three edges at $`v`$. They have
the same three incident factors, and the coefficient of $`z_v^3`$
vanishes. Thus this whole group drops out. Extracting $`z_v^2`$
now just removes two incident factors.

Use $`q_i`$ and $`\ell_i=\sum_{e\ni i}x_e`$ on $`H`$. If $`p`$
evaluates to zero on $`G`$, then for every pair of distinct
neighbors $`a,b`$ of $`v`$,

```math
p_1(q)=\ell_a\ell_b\,(\partial_a\partial_b p_0)(q).
```

Indeed the new variable $`x_{vi}`$ adds $`x_{vi}\ell_i`$ to
$`q_i`$. Compare the coefficient of $`x_{va}x_{vb}`$, using
no other new variables. In particular every $`\ell_a`$ at a
neighbor annihilates $`p_1(q)`$. The difficulty is to rule out a
nonzero value satisfying all these identities.

The [two-square argument][two-squares] proves the question for
$`k\le2`$ without a degeneracy restriction. It also gives
reductions at bridges and at vertices where blocks meet.

## Induced trees in 4-regular graphs

**Theorem 15.** If a 4-regular graph admits a partition into two
induced trees, $`P_G`$ has a nonzero squarefree coefficient. In
particular List 1-2 holds for arbitrary real lists.

There is a version for odd order too. A *theta* consists of three
internally disjoint paths with the same two distinct endpoints.
By pruning we mean deleting leaves repeatedly.

In fact the proof of Theorem 15 needs only an induced tree on
$`k-1`$ vertices of a $`2k`$-vertex graph whose removal leaves
a connected graph pruning to a theta.

**Theorem 16.** Let $`G`$ be 4-regular of order $`2k+1`$. Suppose
there is a set $`S`$ of $`k-1`$ vertices inducing a tree, with
$`H=G-S`$ connected. Suppose the graph $`K`$ left by pruning $`H`$
contains a theta. Exclude two shapes for $`K`$.

- The complete graph on four vertices. Proper subdivisions are allowed.
- Four internally disjoint paths with the same two endpoints.

Then $`P_G`$ has a nonzero squarefree coefficient.

For example, Theorem 16 applies if the vertex set splits into an
induced tree and an induced cycle, with $`k\ge3`$. We verify this
after the proof.

### The two decompositions

In Theorem 15 write $`A,B`$ for the parts. Counting crossing edges
gives $`2|A|+2=2|B|+2`$. Write $`|A|=|B|=k`$. Take a leaf $`u`$
of $`G[B]`$ and put $`S=B\setminus\{u\}`$, $`H=G-S`$. Pruning
$`H`$ leaves a theta $`K`$. Indeed $`u`$ has three neighbors in
the tree on $`A`$. Their minimal subtree together with the three
edges to $`u`$ forms the theta.

In both theorems put $`T=V\setminus S`$, $`s=|S|=k-1`$,
$`t=|T|`$, $`n=s+t`$. Counting edges from the two sides gives

```math
e(T)=e(S)+2(t-s)=2t-s-1.
```

Thus $`K`$ has cycle rank $`t-s`$, two in Theorem 15 and three in
Theorem 16. All branches pruned off are trees attached at one vertex.

In the odd case fix a theta in $`K`$. There is just one extra
independent cycle. Hence we have either an additional path between
two distinct vertices of the theta, or an additional cycle joined
to the theta by a path of length zero or more. Indeed, contracting
the theta gives a connected graph with just one cycle, in which
only the contracted vertex can be a leaf.

Suppress the vertices of degree two in $`K`$, writing $`ab`$ for
a path between branch vertices and $`aa`$ for a cycle at $`a`$.
These are the six possibilities under the hypotheses of Theorem 16.
Repeated entries stand for different paths.

| Case | Paths of $`K`$ |
| :--- | :--- |
| 1 | $`ab,ac,ad,bc,bd,cd`$ |
| 2 | $`ab,ab,cd,cd,ac,bd`$ |
| 3 | $`ab,ab,ac,ac,bc`$ |
| 4 | $`ab,ab,ac,bc,cd,dd`$ |
| 5 | $`aa,ab,ac,bc,bc`$ |
| 6 | $`ab,ac,ac,ac,bb`$ |

For an extra path, its endpoints can be internal to different
theta paths, internal to the same path, or one internal and one
a branch vertex. These give cases 1–3. Two branch endpoints would
give four parallel paths. An extra cycle can have a positive length
connection to an internal vertex, meet it directly, or have a
positive length connection to a branch vertex. These give cases
4–6. A cycle meeting a branch vertex directly would give degree five.

In all six cases we can choose a degree-two vertex $`x`$ of $`K`$
whose deletion leaves a connected graph pruning to a theta.

- In case 1 choose an internal vertex of any subdivided edge.
- In cases 2 and 3 use an internal vertex of one of the two $`ab`$
  paths. At least one of them has such a vertex by simplicity.
- In cases 4–6 use an internal vertex of the extra cycle.

### An indegree vector with three orientations

Choose $`w\in S`$. In the even case choose a branch vertex $`v`$
of the theta. In the odd case choose a branch vertex $`v`$ of the
theta remaining after deleting $`x`$ and pruning. Put

```math
U=\begin{cases}
V\setminus\{w,v\}&(n\text{ even}),\\ {}
V\setminus\{w,v,x\}&(n\text{ odd}),
\end{cases}
\qquad \alpha=\mathbf1_U+2\mathbf1_T.
```

There are exactly three orientations with indegree vector $`\alpha`$.
The desired indegrees on $`S`$ sum to $`s-1`$, so the tree points
away from $`w`$ and every crossing edge points into $`T`$. We
therefore need outdegree one in $`H`$, except for outdegree two at
$`v`$ and, in the odd case, at $`x`$.

Pruned branches must point toward $`K`$, working in from the leaves.
In the odd case $`x`$ must now send both its edges outward, so delete
it and again direct pruned branches inward. In the remaining theta
we choose two of the three paths to run from $`v`$ to the other
branch vertex. The last path runs back to $`v`$. This proves the
count, so $`c_\alpha`$ is odd.

### Isolating a single term

In the ring over $`\mathbb F_2`$ with $`x_e^2=0`$, write
$`q_i=e_2(X_i)`$ for the sum of the six pair products on the four
edges at $`i`$. Since $`m-|U|=2t`$, the [preceding test][shift]
asks us to show that

```math
\sum_{|T'|=t} c_{\mathbf1_U+2\mathbf1_{T'}}\prod_{i\in T'} q_i
\ne0.
```

The term for $`T`$ occurs. We isolate it by multiplying by a quadratic
$`R_i`$ at every $`i\in S`$. Each $`R_i`$ will be a sum of two
distinct pair products at $`i`$. We have $`R_i q_i=0`$, since each
pair has just one complementary pair. This kills every term except
the one for $`T`$. It remains to get

```math
\prod_{i\in S}R_i\prod_{i\in T}q_i=\prod_{e\in E}x_e. \tag{7}
```

### A path reversal in the tree

Orient the edges meeting $`S`$ so that every vertex of $`S`$ has
indegree two. Call this a partial orientation. Let $`f`$ be the
parity of the number of completions to an Eulerian orientation,
one with indegree two everywhere.

It suffices to show $`f`$ is nonconstant. Indeed two partial
orientations are connected by reversals of directed paths starting
and ending in $`T`$ and running through $`S`$. The edges on which
they differ balance at every vertex of $`S`$, so pair arrivals
with departures there. There is no cycle inside $`S`$, since it
induces a tree. The two ends in $`T`$ may coincide.

Take one such reversal changing $`f`$. At each vertex of $`S`$ on
the path use the two incoming pairs before and after reversal as
the two terms of $`R_i`$. At each other vertex of $`S`$ use its
original incoming pair and any second pair reversing the status of
the edge toward the path in the tree.

The coefficient in (7) counts Eulerian orientations using one of
the two specified pairs at each vertex of $`S`$. Choices along
the path must agree, giving exactly the two path directions.
Off the path the original incoming pairs are forced, working
outward. Thus the coefficient is the sum of the two values of
$`f`$, which is one.

### Extending directions on the core

We now produce two partial orientations with different values of
$`f`$. For a fixed Eulerian orientation, other completions can
differ only on $`K`$. Indeed the edges reversed between completions
form a balanced directed graph in $`H`$, a union of directed cycles.
Thus we can count completions by orienting $`K`$ with prescribed
imbalances, meaning outdegree minus indegree.

Write $`F`$ for the graph left after removing the edges of $`K`$
and discarding isolated vertices. It is connected. It contains
the tree on $`S`$, and every pruned branch has a leaf adjacent to
$`S`$. Each vertex of $`K`$ still having a free edge thus reaches
$`S`$ directly or through a pruned branch.

Let $`b_i`$ denote the imbalances on $`K`$, zero off $`K`$. They
sum to zero and agree in parity with the degrees in $`F`$. We will
use $`b_i=0`$ at every vertex of degree four in $`K`$. To get an
Eulerian orientation we need imbalances $`-b_i`$ on $`F`$. This is
possible exactly when

```math
\left|\sum_{i\in X} b_i\right|\le|\delta_F(X)|
\qquad(X\subseteq V(F)). \tag{8}
```

Necessity follows by counting across the cut. For sufficiency,
assign each edge to a head by matching it to a slot at one of its
endpoints. Give $`i`$ exactly $`(\deg_F(i)+b_i)/2`$ slots. By (8)
the slots in each set $`X`$ suffice for its internal edges, giving
Hall's condition, and the total number of slots is correct.

If the positive imbalances sum to at most two, (8) is automatic.
The two sides have the same parity and every nontrivial cut has
size at least one. For positive sum three the only obstruction
is a bridge of $`F`$ separating all positive vertices from all
negative ones.

### Two counts for a theta

In Theorem 15 let $`a,b`$ be the branch vertices. Use imbalance
one at $`a`$ and minus one at $`b`$, zero elsewhere. This gives
three orientations, choosing which path runs back to $`a`$.

Next choose an internal vertex $`z`$ of a path. Give $`z`$
imbalance two and $`a,b`$ each minus one. The two segments from
$`z`$ point outward, and the other two paths must run in opposite
directions. This gives two orientations.

Both specifications extend by (8). Restrict the extensions to the
edges meeting $`S`$. Their completion counts have different parity,
as required for (7). This proves Theorem 15. $`\square`$

### Counts for three independent cycles

Use the path names in the table for Theorem 16. We write $`abc-dzz`$
for imbalances one at $`a,b,c`$, minus one at $`d`$, minus two
at $`z`$ and zero elsewhere. In case 1 take $`z`$ internal to
$`ab`$, relabeling the subdivided edge as needed. In cases 4 and 6
take $`z`$ internal to the extra cycle. In case 5 take two distinct
internal vertices $`y,z`$ on that cycle.

| Case | Odd choice | Count | Even choice | Count |
| :--- | :--- | ---: | :--- | ---: |
| 1 | $`abc-dzz`$ or $`abd-czz`$ | 3 | $`ab-cd`$ | 4 |
| 2 | $`ad-bc`$ | 5 | $`ab-cd`$ | 4 |
| 3 | $`b-c`$ | 5 | See below | |
| 4 | $`acd-bzz`$ or $`bcd-azz`$ | 3 | $`ab-cd`$ | 4 |
| 5 | $`byy-czz`$ or $`cyy-bzz`$ | 3 | $`b-c`$ | 6 |
| 6 | $`bc-zz`$ | 3 | $`b-c`$ | 6 |

Here are details for computing the table. Split each listed path
at the marked internal vertices. Every segment must run in one
direction. Starting with the constant 1, for each segment from
$`i`$ to $`j`$ multiply by

```math
X_i/X_j+X_j/X_i.
```

Read off the coefficient with exponents the prescribed imbalances.
For example in case 2 with $`ad-bc`$, the two paths between $`a,b`$
either both run toward $`b`$, forcing both paths between $`c,d`$ to
run toward $`c`$, or they split, forcing the other pair to split.
The two single paths are then determined, giving $`1+2\cdot2=5`$.
An unsplit loop contributes a factor of two.

In each entry offering two choices at least one extends. Indeed
the positive sets share a vertex, the negative sets share $`z`$,
and the two choices interchange two other vertices. Two bridges
separating the respective signs would lie on the path from the
common positive vertex to $`z`$ in a spanning tree of $`F`$.
Their positive sides would be nested, which the interchange forbids.
All entries with just one choice in the table extend automatically.

It remains to find an even count for case 3.

- If $`H`$ has a leaf, direct its three edges to $`S`$ into the
  leaf. There is no Eulerian completion. To orient the remaining
  edges meeting $`S`$, root its tree anywhere and work outward.
  Each vertex has at most two directions fixed when visited, its
  parent edge and possibly one edge to the leaf. Thus we can give
  each vertex of $`S`$ two edges in each direction.
- If $`bc`$ has an internal vertex $`z`$, use $`bc-zz`$. There
  are four orientations. Both doubled pairs must split.
- Otherwise $`H=K`$ and $`bc`$ is a single edge. Only $`b,c`$
  have degree three in $`K`$, and only $`a`$ has degree four.
  Each remaining vertex of $`K`$ has two distinct neighbors in
  $`S`$. Some leaf of the tree on $`S`$ has at least two such
  neighbors $`y,z`$ in $`K`$, since the two leaves together
  have six edges into $`K`$ and only two meet $`b,c`$. Here
  $`s\ge2`$ since the doubled paths need internal vertices.
  Neither edge from this leaf to $`y,z`$ is a bridge of $`F`$,
  as each lies on a cycle through the tree on $`S`$. Hence no
  bridge separates $`y`$ from $`z`$.

  Interchanging $`b,c`$ or $`y,z`$ if necessary, the positions
  can be listed as follows. The two vertices are on different
  $`ab`$ paths, or in order $`a,z,y,b`$ on one path, or $`z`$
  is on an $`ab`$ path and $`y`$ on an $`ac`$ path. In all
  three positions $`byy-czz`$ gives two orientations by the
  segment rule. This extends since a blocking bridge would have
  to separate $`y,z`$.

This finishes Theorem 16. $`\square`$

### A tree and a cycle

Suppose $`A`$ induces a tree and $`B`$ a cycle. Counting crossing
edges gives $`|B|=|A|+1=k+1`$. Each vertex of $`B`$ has two
neighbors in $`A`$. Choose consecutive vertices $`u,v`$ of $`B`$
with different pairs of neighbors. Such a choice exists since a
leaf of $`A`$ sees three cycle vertices and $`k+1\ge4`$.

Use $`S=B\setminus\{u,v\}`$. In the tree on $`A`$ let $`P,Q`$ be
the paths between the two neighbors of $`u,v`$ respectively.
Adjoin $`u,v`$ with their edges into $`A`$ and the edge $`uv`$.

- If $`P,Q`$ are disjoint, the unique path joining them and the
  edge $`uv`$ connect two cycles, giving case 2 after pruning.
- If they meet at a single vertex, this gives case 3.
- If they share a path of positive length, its endpoints and
  $`u,v`$ are the four branch vertices of case 1. At least one
  edge is subdivided, since the pairs of neighbors differ.

This proves the example claimed above.

### How often the tree hypotheses hold

Here is an exploratory count for connected simple 4-regular graphs
up to isomorphism. For even orders we test the partition in Theorem
15. For odd orders we test Theorem 16, including the two exclusions.

| Order | Graphs | Passing |
| ---: | ---: | ---: |
| 6 | 1 | 1 |
| 7 | 2 | 2 |
| 8 | 6 | 6 |
| 9 | 16 | 16 |
| 10 | 59 | 58 |
| 11 | 265 | 264 |
| 12 | 1,544 | 1,525 |
| 13 | 10,778 | 10,768 |
| 14 | 88,168 | 87,774 |

To repeat the count, enumerate with [`geng -qcd4D4 n`][nauty].
Try sets $`S`$ of size $`\lfloor n/2\rfloor-1`$ inducing trees
with connected complement $`H`$. For even orders look for a
degree-three vertex of $`H`$ whose removal leaves a tree. Moving
it to $`S`$ gives the desired partition. For odd orders prune
$`H`$ to get $`K`$. Try removing each degree-two vertex of $`K`$,
requiring connectivity and a theta after pruning again. To recognize
a theta in a connected graph of minimum degree two and cycle rank
two, look for a degree-three vertex whose removal leaves a tree.
Exclude the case of two degree-four vertices of $`K`$. In a graph
of cycle rank three containing a theta these can only occur for
the four parallel paths. The six cases above show that the test
finds all shapes covered by Theorem 16.

The first miss at even order consists of two copies of $`K_5`$
minus an edge, with the two missing pairs joined by a matching
across the copies. Each part of a partition into induced trees
must meet each copy. Within a copy one tree has at least three
vertices, hence must contain both ends of the missing edge to
avoid a triangle. The other tree cannot reach the other copy.

## Maximum degree four

**Theorem 17.** For every graph of maximum degree at most four,
$`P_G`$ has a nonzero squarefree coefficient. In particular the List
1-2 Conjecture holds for all these graphs, with arbitrary real lists.

We strengthen the statement on a bridgeless graph by allowing one
marked vertex of degree at most three. We want to handle one extra
factor at that vertex. This lets us put the pieces back together
at bridges.

The main point of the proof is a cut inequality for the intermediate
problems. Deleting vertices can leave a neighbor with no vertex
variable at all. The inequality keeps track of these losses. A tight
cut lets us split the problem. Without one, either a single vertex
can be deleted, a small calculation modulo three applies, or we are
still looking at the original graph. We start that graph by deleting
a set built from a shortest even cycle.

### A rule for splitting the graph

Write $`D_H=\prod_{ij\in E(H)}(z_i-z_j)`$ with signs chosen
arbitrarily. On an induced subgraph $`H`$ allow two vectors of
nonnegative integers, shifts $`b`$ and bounds $`\eta`$. A
certificate is a product $`Q`$ from a sublist of

```math
X(H,\eta)=(z_i\text{ with multiplicity }\eta_i:i\in V(H))
       \ \cup\ (z_i+z_j:ij\in E(H))
```

with $`\langle z^b D_H,Q\rangle\ne0`$, using the
[inner product of Theorem 6][cuts]. For zero shifts and bounds one
this is exactly the desired squarefree coefficient.

Here is a version of the deletion rule [8, Theorem 1]. Partition
$`V(H)`$ into $`U,R`$, and call each crossing edge a raise or a
decrease at its end in $`R`$. Require that the number of decreases
there be at most the current bound, **before** any raises. Adjust
the bounds on $`R`$ by these changes, leaving its shifts alone.

At $`i\in U`$ let $`c_i`$ be its number of crossing edges and $`a_i`$
the number marked as decreases. On $`U`$ take

```math
b'_i=b_i+c_i,\qquad \eta'_i=\eta_i+a_i. \tag{9}
```

Certificates on both induced subgraphs with these parameters give
one on $`H`$.

Indeed, for each decrease on $`ij`$, $`i\in U`$, realize the extra
copy of $`z_i`$ by $`(z_i+z_j)-z_j`$. This reserves the crossing edge
and one original vertex slot at $`j`$. For each raise realize the
extra $`z_j`$ on $`R`$ by $`z_i+z_j`$. The expansions use distinct
slots. The part of highest total degree in the $`U`$ variables in
$`z^b D_H`$ is, up to sign,

```math
\left(D_{H[U]}\prod_{i\in U}z_i^{b'_i}\right)
\left(D_{H[R]}\prod_{j\in R}z_j^{b_j}\right).
```

The first factor already has the degree of the certificate on
$`U`$. So only the $`z_j`$ part of each used raise can contribute.
The pairing factors up to sign, proving the rule by linearity.

For a single vertex $`i`$ of current degree $`d_i`$, the requirement
on $`U=\{i\}`$ is just $`b_i+d_i\le\eta_i+a_i`$.

### The cut inequality

Fix a connected bridgeless graph $`G`$ of maximum degree at most
four. We may mark one vertex of degree at most three. Initially take
bounds one and shifts $`b^0`$ equal to one at the mark, if present,
and zero elsewhere. Write $`D_i=\deg_G(i)+b^0_i\le4`$.

We prove a stronger claim on all induced subgraphs $`H`$ with
current degrees $`d_i`$. Require $`b_i\ge b^0_i`$ and

```math
d_i+b_i+p_i+q_i=D_i,\qquad
\eta_i=1+p_i-q_i\ge0 \tag{10}
```

for some nonnegative integers $`p_i,q_i`$. These count earlier
raises and decreases. An edge already counted in a shift counts
in neither. In particular $`d_i+b_i+\eta_i\le5`$.

Put $`h_i=\eta_i-b_i`$. Let $`\delta_H(S)`$ be the set of edges of
$`H`$ with exactly one end in $`S`$. Our other requirement is

```math
K_H(S)=|\delta_H(S)|+\sum_{i\in S}(h_i-1)\ge-1
\qquad(S\subseteq V(H)). \tag{11}
```

**Claim.** Every such problem has a certificate. This includes
the initial problem on $`G`$.

Take a counterexample with the fewest vertices, necessarily
connected. If a nonempty proper set $`S`$ has $`K_H(S)\le0`$, take
$`R=S`$ in the splitting rule and make every crossing edge a raise.
Both new problems satisfy (10). On subsets of $`S`$, the new cut
function agrees with the old one, since lost cut edges become
raises. On $`T\subseteq U`$ it equals

```math
K_H(T\cup S)-K_H(S)\ge-1.
```

Here edges to $`S`$ now count in the shifts on $`U`$. Both problems
are smaller, a contradiction. Thus every nonempty proper set has
$`K_H(S)\ge1`$.

We can delete a single vertex with all raises whenever
$`h_i\ge d_i`$. This includes the one-vertex case by (11). We are
left with

```math
h_i\le d_i-1,\qquad d_i+h_i\ge2,
```

the latter by the singleton cut. In particular $`d_i\ge2`$. Also
$`h_i\ge0`$, since otherwise we need $`d_i\ge3`$ and $`b_i\ge1`$,
forcing $`d_i+b_i=4`$ and $`\eta_i=1`$ by (10).

If $`h_i=d_i-1`$, all its neighbors must have bound zero. Otherwise
delete it with just one decrease, at a neighbor of positive bound.
On the remainder (10) still holds and each cut value drops by at
most two from a value at least one, so (11) holds too.

### When all neighbors have bound zero

The only way $`h_i`$ can exceed one is $`d_i=3`$, $`b_i=0`$,
$`\eta_i=2`$, by the inequalities above and $`d_i+b_i+\eta_i\le5`$.
Let $`B`$ consist of these vertices and $`Z`$ of all vertices with
$`h_i=0`$. By (11) on the whole graph,

```math
|Z|\le |B|+1.
```

Suppose $`B`$ is nonempty. All three neighbors of each of its
vertices have bound zero, hence shift zero, and belong to $`Z`$.
Vertices in $`Z`$ have degree at most three by (10). Counting the
$`3|B|`$ edges gives

```math
\sum_{j\in Z}(3-|N_H(j)\cap B|)\le3.
```

At most one member of $`Z`$ has fewer than two neighbors in $`B`$.
Let $`Y`$ be the others. Take $`U=B\cup Y`$ with all crossing edges
marked as raises. On $`R`$ conditions (10) and (11) persist. In
$`H[U]`$ every vertex has at least two neighbors across $`B,Y`$.
All shifts before the split were zero on $`U`$, all bounds on $`B`$
are two and all on $`Y`$ are zero.

We check (9) modulo three. Each component of $`H[U]`$ contains an
even cycle, since the bipartite edges alone have minimum degree
two. No component is $`K_4`$, since $`B`$ is independent and each
vertex has at least two neighbors on the opposite side. As in the
[cubic proof][core], take lowest powers off a shortest even cycle
in decreasing order of distance to it, then use the cycle with
at most one chord. The resulting term of $`z^c D_{H[U]}`$ has
exponents at most two, counting even the $`c_i`$ edges to $`R`$,
since the degrees in $`H`$ are at most three. Its coefficient is a
product of numbers $`\pm1,\pm2`$.

The substitution into label variables is injective modulo cubes
on the source and squares on the target, as in Theorem 3. To see
that the product of the squares survives, use both vertex slots
at each member of $`B`$ and any two edges to $`B`$ at each member
of $`Y`$. Every choice is forced, giving a power of two. This
proves the required certificate on $`U`$, a contradiction.

### Recognizing the original graph

Thus $`B`$ is empty and $`|Z|\le1`$. No degree-two vertex can have
$`h_i=1`$, since it would need two distinct neighbors of bound zero.
For every vertex with $`h_i=1`$ we now have $`d_i\ge3`$. Hence
$`b_i=0`$ and $`\eta_i=1`$ by the bound of five. By (10) we have
$`p_i=q_i=0`$, so it has all its original neighbors.

At the possible vertex with $`h_i=0`$, we have $`d_i=2`$ or $`3`$,
and $`b_i=\eta_i`$ is zero or one. If it is zero, $`q_i=p_i+1`$.
If it is one, $`p_i=q_i`$. In either case (10) forces
$`D_i=d_i+1`$, so at most one original incident edge is missing.

Thus at most one edge of $`G`$ leaves $`V(H)`$. Connectivity and
absence of bridges imply $`H=G`$, and (10) then gives exactly the
initial shifts and bounds. Every vertex has degree at least three,
except that the mark, if present, may have degree two.

### Choosing the first set

We will find $`U`$ inducing either an even cycle with at most one
chord, or one of four small graphs, such that every vertex on
either side of the cut meets at most two crossing edges.

Start with a shortest even cycle. One exists by the longest path
argument in the [cubic case][core], using the endpoint of degree
at least three. If the cycle has length at least six,
take its vertex set as $`U`$. No outside vertex has three neighbors
on the cycle. Two would be at even distance at most half the length,
giving a shorter even cycle. The cycle has at most one chord.
As before, two disjoint chords give a shorter even cycle. For two
chords at the same vertex, the arc between their other ends avoiding
that vertex is even and misses at least four cycle edges. Adding
the chords shortens the cycle.

If the graph has a four-cycle we have the following choices.

1. If there is a $`K_4`$, take it. A vertex outside seeing three
   of its vertices gives a $`K_5`$ minus one edge, which we take
   instead. If it sees all four, the graph is $`K_5`$, handled by
   [Theorem 6][cuts].
2. Otherwise if there is a diamond, a four-cycle with one chord,
   take it. An outside vertex seeing three or more of its vertices
   must see both degree-two vertices and one end of the chord,
   since there is no $`K_4`$. Include it. The result is a four-cycle
   with a universal hub, a wheel. Only the rim vertices can still
   have outside neighbors. If an outside vertex sees three of the
   four rim vertices, include it as well. If it sees all four we
   have the whole octahedral graph, a clique minus a matching,
   again covered by Theorem 6.
3. In the absence of both, take any four-cycle. An outside vertex
   seeing three of its vertices would give a diamond on that vertex
   and three consecutive cycle vertices.

Each enlargement ends either with the required cut property or
with at most two crossing edges in total. In the two cases giving
a whole 4-regular graph there can be no mark.

### Assigning raises and decreases

For $`i\in U`$ write $`t_i=b^0_i+c_i`$ for the new shift in (9).
At a vertex of internal degree two, $`t_i`$ is one or two. We
want exactly $`t_i-1`$ decreases among its crossing edges. At
internal degree three, $`t_i`$ is zero or one. Let $`T`$ be the set
of vertices of internal degree three with $`t_i=1`$. We want one
decrease at each of $`\lfloor |T|/2\rfloor`$ members of $`T`$, with
the others giving none. At internal degree four we have $`t_i=0`$
and there are no crossing edges.

These requirements can be met while preserving (10) and (11)
**on each component** of $`G[R]`$ separately. Here is the pairing
argument.

- At each vertex of internal degree two, pair its two crossing
  edges if it has two. If it has one, give a raise, except that a
  mark there with $`t_i=2`$ requires a decrease.
- Pair the crossing edges at members of $`T`$ arbitrarily, leaving
  one over if their number is odd. In that case give the leftover
  edge a raise unless the mark belongs to $`T`$, in which case
  give it a decrease. Indeed, only a mark in $`T`$ lacks its
  crossing edge.

Each pair is to receive opposite signs, with $`+`$ for a raise and
$`-`$ for a decrease. Ignore the fixed raises. There is at most
one fixed decrease, possible only when the mark lies in $`U`$.
Call the paired edges and that possible fixed decrease the
remaining edges.

On the $`R`$ side, pair the remaining edges at each vertex if
there are two. In each component of $`G[R]`$ pair the single ends
by edge-disjoint paths, leaving at most one single end over.
This can be done on a spanning tree by working up from the leaves.
Require opposite signs also in these pairs.

The two systems of pairs form alternating paths and even cycles
on the remaining edges. Thus the signs exist, even with the one
fixed decrease. If the mark lies in $`R`$, specify instead a raise
at the unpaired end in its component if there is one. At most
one decrease occurs at each vertex of $`R`$, as required.

Condition (10) is automatic. To see (11), each path pairing a
decrease in a set $`S`$ to a raise outside it can be charged to a
distinct cut edge. Pairs at the same vertex cancel. There is at
most one further unit of loss per component, either the mark or
an unpaired decrease. This proves (11) within each component.
Minimality gives certificates on all of them and hence on $`R`$.

### The cycle calculation

Suppose $`G[U]`$ is the even cycle with at most one chord. Let
$`D,L`$ be the products of differences and sums on the cycle
alone. Take the differences consistently around it. Without a
chord use $`g=t`$. With a chord $`uv`$ put $`g=t+\mathbf e_u`$,
naming the ends as follows.

- If both endpoint shifts are one, take $`u`$ to be the endpoint
  giving a decrease.
- Otherwise take $`u`$ of shift zero.

Thus $`g_i\le1+a_i`$ everywhere, and $`Q=z^gL`$ is available.
We must check its pairing with $`z^gD`$ without a chord, or with

```math
(z^g-z^{g-\mathbf e_u+\mathbf e_v})D
```

with a chord. We divide throughout by $`\prod_i(g_i+1)!`$.

First pair $`z^gD`$ with $`z^gL`$. Write $`s_i=g_i+1`$. The result
after division is

```math
2+\mathrm{tr}\,\prod_i M_{s_i},\qquad
M_s=\begin{pmatrix}1&-1/s\\ {}s+1&-1\end{pmatrix}. \tag{12}
```

Indeed match each orientation with itself. At a vertex, the row and
column record the preceding and following edges, each having two
states, choosing the earlier or later end in cyclic order. The later
choice on the following edge contributes a minus sign. The entry
includes the factorial of $`g_i`$ plus the number of times the vertex
is chosen, divided by $`s_i!`$. These matches give the trace. The
two directed cycles can also match each other, giving the extra
two. There are no other matches since the edges on which two
orientations disagree must be balanced at each vertex.

In the chord case let $`x=t_u+2`$, $`y=t_v+2`$. Both arcs from
$`u`$ to $`v`$ have even length. Write $`P,Q'`$ for the two matrix
products on their internal vertices, in order from $`u`$ to $`v`$.
The second pairing to subtract from (12), after division, is

```math
(1,-1/x)(P+Q')\binom{1}{y}. \tag{13}
```

Indeed the orientation from $`D`$ needs one more arrival at $`u`$
and one fewer at $`v`$ than the orientation from $`L`$. They differ
on just one arc, directed toward $`u`$ in the first orientation.
That arc contributes positive sign and its internal factorials
cancel. On the other arc they agree. Its first vertex has shift
$`g_u`$ after the arrival just counted and its last has shift
$`g_v+1`$. Thus the first edge gives the row $`(1,-1/x)`$ and
the last the column $`(1,y)^{\mathsf T}`$. Traversing this arc
backwards if necessary preserves the sign by even length.

Here is a short finite check valid for arcs of any length. Every
odd product in $`M_2,M_3`$ agrees with its reversal and belongs
to the convex hull of twelve matrices. Indeed $`M_j^2=-I/j`$, so
remove equal consecutive letters until an odd alternating word
remains. It is a palindrome. The removed scalar lies in
$`[-1/2,1]`$. For $`j=2,3`$ put

```math
W_k=(M_jM_{5-j})^k M_j .
```

The matrix in parentheses has trace $`-1`$ and determinant $`1/6`$,
so $`W_{k+3}=(5W_{k+1}+W_k)/6`$. Thus it suffices to take
$`W_0,W_1,W_2`$ for each $`j`$, and their multiples by $`-1/2`$.

Without a chord all $`s_i`$ are two or three. The minimum of
$`\mathrm{tr}(M_j P)`$ over the twelve choices of $`P`$ is
$`-1`$ for either $`j=2,3`$. With a chord, the expression to check is

```math
2+\mathrm{tr}(M_x P M_{y-1}Q')
 -(1,-1/x)(P+Q')\binom{1}{y}.
```

Reversal of $`Q'`$ was harmless by the preceding observation.
The expression is affine separately in each odd product, so the
following minima over the twelve choices for each give lower bounds.

| $`(x,y)`$ | Minimum | Words attaining it |
| :--- | ---: | :--- |
| $`(2,2)`$ | $`11/18`$ | 3 and 323 |
| $`(2,3)`$ | $`3/2`$ | 232 and 323 |
| $`(3,3)`$ | $`14/9`$ | 232 and 323 |

Here 323 means $`M_3M_2M_3`$, for example. This proves positivity
in every cycle case.

### The four small configurations

It remains to check $`K_4`$, $`K_5`$ minus one edge, the wheel
and the wheel with a sixth vertex. Now $`t=\mathbf1_T`$. Let
$`A\subseteq T`$ be the vertices giving decreases. In each row
we pair $`z^t D_{G[U]}`$ with

```math
Q=z^{\mathbf1+\mathbf1_A}\prod_{ij\in J}(z_i+z_j).
```

Number from zero. In the wheel $`W`$ the rim is $`01230`$ and
the hub is $`4`$. Write $`W'`$ for the wheel with vertex $`5`$
joined to $`1,2,3`$. In $`W'`$ we may interchange $`0,5`$ by
also interchanging $`2,4`$.

| Graph | $`T`$ | $`A`$ | Edges $`J`$ | Absolute pairing |
| :--- | :--- | :--- | :--- | ---: |
| $`K_4`$ | 0123 | 01 | 01 02 13 23 | 576 |
| $`K_4`$ | 012 | 0 | 01 02 03 13 | 48 |
| $`K_4`$ | 0 | – | 01 02 13 | 12 |
| $`K_5-01`$ | 01 | 0 | 02 03 12 13 24 | 384 |
| $`K_5-01`$ | 0 | – | 02 03 12 13 24 | 144 |
| $`W`$ | 0123 | 01 | 01 03 04 14 34 | 144 |
| $`W`$ | 0123 | 02 | 01 03 04 14 34 | 240 |
| $`W`$ | 012 | 0 | 01 03 04 14 34 | 24 |
| $`W`$ | 013 | 0 | 01 03 04 14 34 | 120 |
| $`W`$ | 0 | – | 01 03 04 14 | 20 |
| $`W'`$ | 05 | 0 | 01 03 04 12 14 23 | 96 |
| $`W'`$ | 0 | – | 01 03 04 12 14 23 | 144 |

These rows suffice up to symmetry. Indeed if $`|T|`$ is even
and some internal degree-three vertex is outside $`T`$, we may
add it to $`T`$ with no change to $`A`$. A certificate for this
larger shift implies one before increasing the shift. Move the
extra factor $`z_i`$ across the pairing as $`\partial_i`$. A
derivative of a sublist product is a sum of sublist products.

For a direct check, start two coefficient tables at $`t`$ and at
$`\mathbf1+\mathbf1_A`$, each with value one at its starting vector.
On the first table process every edge $`ij`$ of the indicated graph
with $`i<j`$. Replace each entry by two, increasing coordinate $`i`$
with the same sign or $`j`$ with opposite sign, adding at equal
vectors. On the second table process only $`J`$, keeping both signs
positive. Multiply corresponding entries and weight each product
at $`d`$ by $`d!`$ before summing. This gives the displayed values
up to sign.

This proves the certificate on the first set in every case.
It contradicts minimality and proves the claim for bridgeless
graphs.

### Putting back the bridges

It remains to prove the unmarked result for connected graphs with
bridges. Remove all bridges and contract the remaining components
to obtain a tree. At a leaf component take its vertex set as $`U`$
and give a raise on the unique crossing edge. Its endpoint in $`U`$
has degree at most three there and becomes the mark by (9). This
bridgeless problem has just been solved, including the possibility
of a single vertex. On the remainder ignore the extra bound and
induct on the number of bridges. The splitting rule now proves
Theorem 17. $`\square`$

## Three earlier neighbors

**Theorem 18.** Start with a triangle. Add vertices one at a time,
joining each to exactly three earlier vertices. There is no
restriction on the three chosen vertices. Then $`P_G`$ has a nonzero
squarefree coefficient, so List 1-2 holds for arbitrary real lists.

These are the 3-degenerate graphs with $`n\ge3`$ vertices and
$`3n-6`$ edges. Here 3-degenerate means there is an ordering with
at most three earlier neighbors at each vertex. The equality case
still allows arbitrarily large degrees. The argument below uses
the [test with an arbitrary set of odd positions][shift].

### Products of pairs of incident edges

Over $`\mathbb F_2`$ modulo squares of the edge variables write

```math
\ell_i=\sum_{e\ni i}x_e,\qquad
q_i=\sum_{\{e,f\}:\,e\ne f,\ i\in e\cap f}x_e x_f,\qquad
Q_S=\prod_{i\in S}q_i.
```

A sufficient condition for **any** 3-degenerate graph on $`n\ge2`$
vertices is that the products $`Q_S`$ for $`|S|=n-2`$ are linearly
independent. Indeed they are then independent at each smaller size
as well. In a relation at size $`k<n-2`$, multiply by a $`q_i`$
outside one of its terms. That term survives with its own coefficient
in the new relation, since $`q_i^2=0`$. Repeat up to size $`n-2`$.

In $`D_G`$ take the leading powers in reverse order of addition.
The exponents $`\alpha_i`$ count earlier neighbors and the coefficient
is $`\pm1`$. Write $`\alpha=\mathbf1_U+2\mathbf1_S`$, so that
$`S`$ omits at least the first two vertices. Then

```math
\sum_{|T|=|S|} c_{\mathbf1_U+2\mathbf1_T}Q_T\ne0
```

by independence, giving the test.

To prove this independence it suffices that the $`n`$ products

```math
P_i=Q_{V\setminus\{i\}}
```

have rank at least $`n-1`$. Indeed suppose a relation at size
$`n-2`$ has coefficient $`a_{ij}=a_{ji}`$ on the term omitting
$`i,j`$. Put $`a_{ii}=0`$. Multiplying by $`q_i`$ gives the relation
$`\sum_j a_{ij}P_j=0`$ for every row. If $`a_{ij}=1`$, rows
$`i,j`$ are independent, which is impossible.

### Preserving the rank

We will maintain two conditions as we add vertices.

1. The products $`P_i`$ have rank at least $`n-1`$.
2. Either $`Q_V\ne0`$ or at most two of $`R_i=\ell_i P_i`$ vanish.

Add a vertex $`v`$ with three earlier neighbors $`a,b,c`$, writing
$`x_a,x_b,x_c`$ for the new edge variables. Use primes for the new
products. Directly from the definitions,

```math
q'_i=q_i+x_i\ell_i\quad(i=a,b,c),\qquad
q'_v=x_ax_b+x_bx_c+x_cx_a.
```

In a relation among the new $`P'_i`$, the coefficient of $`P'_v`$
must be zero. Indeed, all the other products have degree at least
two in the new variables. The constant term of $`P'_v`$ is $`Q_V`$
and its three linear coefficients are $`R_a,R_b,R_c`$, at least
one of these four being nonzero. Taking the coefficient of
$`x_ax_b`$ in what remains gives the same relation among the old
$`P_i`$. Thus the dimension of the space of relations cannot grow.

The coefficient of $`x_ax_b`$ in $`Q'_{V\cup\{v\}}`$ is $`Q_V`$.
In $`R'_i`$ for each old vertex it is $`R_i`$. Thus if the second
condition could fail, the old $`Q_V`$ and the new full product would
both be zero and $`R'_v`$ would be zero. But

```math
[x_ax_bx_c]Q'_{V\cup\{v\}}=R_a+R_b+R_c,\qquad
[x_ax_b]R'_v=R_a+R_b.
```

The two other pairs give the corresponding sums. Vanishing of
these coefficients forces $`R_a=R_b=R_c=0`$, a contradiction.
This proves preservation of both conditions.

### Starting the induction

The graph on five vertices is $`K_5`$ minus an edge. Write $`J_k`$
for a triangle joined to every vertex of an independent set of
size $`k`$, so this is $`J_2`$. When adding a new vertex to $`J_k`$
the only parameter up to symmetry is the number $`j`$ of earlier
neighbors in the independent set. The case $`J_2,j=0`$ gives
$`J_3`$. In every other case on six vertices and every extension
of $`J_3`$ the two conditions hold.

| Start | $`j`$ | Rank of new $`P_i`$ | Term counts of new $`R_i`$ |
| :--- | ---: | ---: | :--- |
| $`J_2`$ | 1 | 6 | 0, 0, 1, 1, 1, 1 |
| $`J_2`$ | 2 | 6 | 2, 3, 3, 1, 1, 3 |
| $`J_3`$ | 0 | 6 | 24, 24, 24, 33, 33, 33, 33 |
| $`J_3`$ | 1 | 7 | 9, 9, 14, 22, 20, 20, 15 |
| $`J_3`$ | 2 | 7 | 28, 33, 33, 23, 23, 21, 25 |
| $`J_3`$ | 3 | 7 | 14, 14, 14, 30, 30, 30, 27 |

Here the triangle comes first, the independent set next and the
new vertex last. Choose the first $`3-j`$ triangle vertices and
the first $`j`$ independent vertices as neighbors.

To reproduce the table for $`P_i`$, start with one copy of the
empty edge set. At every vertex except $`i`$, extend each current
set in all ways by two unused incident edges, cancelling equal
results in pairs. Take the binary rank of the resulting lists as
indicator vectors on edge sets. To get $`R_i`$ extend by one
unused edge at $`i`$, again cancelling in pairs, and count the
survivors.

For the remaining graphs themselves, through five vertices we
can use Theorem 17. The graph $`J_3`$ is a clique with the three
edges of a triangle removed. It satisfies [Theorem 6][cuts].
Indeed on any chosen set of $`s`$ vertices the clique contribution
to (2) is at most $`\lfloor s/2\rfloor`$. Removing the triangle
adds at most three, and for $`s\le4`$ we already have
$`e(A,B)\le s^2/4\le s`$. This completes the proof. $`\square`$

The condition of exactly three earlier neighbors matters in the
induction. For two neighbors $`a,b`$, the linear coefficients
$`R_a,R_b`$ could both vanish, and even if both are nonzero,
$`R_a+R_b`$ can be zero without a third equation. The general
3-degenerate case remains open in this argument.

## Possible ties at an edge

For an edge $`uv`$ mark the pairs in $`L(u)\times L(v)`$ for which
**some** choices of the edge labels would give $`s_u=s_v`$. This only
uses the edges meeting exactly one of $`u,v`$. The choices witnessing
different marks can be unrelated.

**Theorem 19.** On any graph, suppose that at each edge the marked
pairs form a matching. Then List 1-2 holds for these lists.

Write $`a_f`$ for the gap at an edge and $`b_v`$ for the gap at a
vertex. One sufficient condition, for both ends $`v`$ of every
edge $`uv`$, is

```math
b_v\notin
\left\{\sum_{f:\,|f\cap\{u,v\}|=1}\epsilon_f a_f:
                     \epsilon_f\in\{-1,0,1\}\right\}.
```

Indeed, subtract the equations of two ties with the same choice at
$`u`$ and different choices at $`v`$. For example, the condition holds
if in a common unit all edge gaps are integers and all vertex gaps
are nonintegral. It also works when each vertex gap exceeds all the
corresponding sums of edge gaps. No condition is imposed on offsets.

### Choosing the vertex labels

Choose all the vertex labels and let $`H`$ consist of the edges where
the chosen pair is marked. Minimize $`|E(H)|`$ and, subject to this,
maximize $`\sum_v d_H(v)^2`$. Switching one vertex label removes
every incident edge of $`H`$, so

```math
2d_H(v)\le d_G(v).
```

Suppose $`uv\in E(H)`$, both ends have degree one in $`H`$, and
$`d_G(u)=2`$. Let $`w`$ be the other neighbor of $`u`$. Switching
at $`u`$ replaces $`uv`$ by $`uw`$, since otherwise the minimum
decreases. This changes the sum of squares by $`2d_H(w)`$. Hence
$`w`$ has degree zero in $`H`$.

### Counting the edge variables

Apply the [affine forms lemma](#the-affine-forms-lemma) with $`c=1`$
to the comparisons in $`H`$. Given $`F\subseteq E(H)`$, let $`S`$
be its endpoint set and $`\mu`$ the number of isolated edges of $`F`$.
Every edge of $`G`$ meeting $`S`$ occurs in some comparison of $`F`$
except those $`\mu`$ edges themselves. Thus

```math
2|D(F)|-4|F|=
\sum_{v\in S}\bigl(d_G(v)-2d_F(v)\bigr)+|\delta_G(S)|-2\mu,
```

where $`\delta_G(S)`$ is the set of edges leaving $`S`$. Every
summand in the sum is nonnegative. Each isolated edge $`uv`$ with
$`d_G(u)+d_G(v)\ge6`$ contributes at least two from its ends.
Otherwise both ends have degree one in $`H`$. Each end of degree
three in $`G`$ contributes one in the sum, and each end of degree
two has an edge leaving $`S`$ by the switching argument. These
cut edges are distinct since they have distinct ends in $`S`$.

This proves $`2|F|\le |D(F)|`$. We can therefore satisfy all the
comparisons in $`H`$ with the edge labels. The other comparisons
hold for every choice of those labels. $`\square`$

### Restricting just one part

On a bipartite graph with parts $`C,N`$ suppose that on every edge
$`vw`$, $`v\in C`$, at most one label at $`v`$ occurs in a marked
pair. Both choices at $`w`$ can occur with that label. This too
suffices. For example, the edge gaps and the vertex gaps in $`N`$
may be integers with the vertex gaps in $`C`$ nonintegral.

Choose at each $`v\in C`$ the label leaving fewer comparisons possible,
breaking ties arbitrarily. Again $`2d_H(v)\le d_G(v)`$ on $`C`$.
Keep the vertex variables in $`N`$ free. For each $`v\in C`$ with
$`k=d_F(v)>0`$, count its incident edge variables. If $`k\ge2`$
all of them occur, giving at least $`2k`$. For $`k=1`$ the only
possible loss is on an isolated edge of $`F`$, in which case we
can also count the vertex variable at its other end. The groups
so counted are disjoint, proving the support bound.

If the vertex labels in $`N`$ are fixed, the same hypothesis still
suffices **without** the extra requirement of [Theorem 11][split].
Break ties in the choices on $`C`$ by maximizing
$`\sum_{w\in N} d_H(w)^2`$. The counting proof just given loses
one only at an isolated edge $`vw`$ with $`d_G(v)=2`$.

Take an inclusion-minimal unsatisfiable family $`F`$ of comparisons.
For each such isolated $`vw`$, some other comparison of $`F`$ must
use the variable on the second edge $`vw'`$, by the
[minimality observation](#the-affine-forms-lemma). Thus
$`d_F(w')>0`$. Switching at $`v`$ exchanges $`vw`$ for $`vw'`$,
so maximality of the sum of squares gives $`d_H(w)>d_H(w')`$.

Hence $`w`$ has an edge $`uw`$ in $`H`$ missing from $`F`$.
The variable on $`uw`$ occurs at $`vw`$. If $`u`$ is outside the
endpoint set of $`F`$, this is a new variable. Otherwise the
group at $`u`$ has at least $`2(d_H(u)-d_F(u))-1`$ variables
to spare, enough for all its missing edges. This pays each loss
once and proves $`|D(F)|\ge2|F|`$, a contradiction.

For the extra requirement there is a useful special case. Suppose
we can give totals a bit that every edge change preserves and every
vertex change in $`C`$ toggles. At each $`v\in C`$ choose the bit
shared by fewer of its neighbors, choosing the higher label in
case of equality. Write $`k_v`$ for the number of neighbors with
the chosen bit. Select $`k_v`$ edge variables at $`v`$ going to
neighbors of the opposite bit and set all unselected variables
high. This ensures the extra requirement even at $`k_v=0`$.

Keep just the comparisons between vertices of the same bit,
oriented from $`C`$ to $`N`$. Their product has a positive coefficient
on the product of all selected variables. Indeed each selected
variable at $`v`$ occurs positively in every retained comparison
at $`v`$. If used in another group it occurs negatively and the
two groups have opposite bits. The number of such moves from bit
zero to bit one equals the number in the reverse direction, since
each group supplies as many variables as comparisons. All terms
therefore have positive sign and we can use every variable within
its own group. The Nullstellensatz finishes the argument.

## Degree two on the fixed side

Return to the [problem on one side][split] with two choices at
each vertex of $`C`$, fixed labels in $`N`$ and two choices on every
edge. We require at least one higher label in each group at $`C`$.

**Theorem 20.** Suppose every vertex of $`N`$ has degree at most
two. Then there is a nonzero squarefree coefficient omitting one
variable from each group at $`C`$, using no vertex variable in
$`N`$. In particular the problem on one side has a solution.

Theorem 11 handled degree two on the variable side. To handle
the fixed side we use the complex Gaussian integral from Theorem 10.
Each vertex of degree two in $`N`$ gives a factor in the integral
involving just its two neighbors. We expand this factor in a basis
in which all the resulting integrals at vertices of $`C`$ are
nonnegative. The choice to use a vertex variable at some degrees
is important for this sign condition.

### Two applications

1. In Theorem 11 we can replace condition 2 by the following.
   In each component of the even-gap graph, one part has maximum
   degree at most two. Indeed each connected component of the
   auxiliary graph $`J`$ with an edge inherits this bound on one
   of its two parts. Apply Theorem 11 or 20 as appropriate.
2. For arbitrary lists, consider a bipartite graph with parts
   $`C\cup W`$ and $`N`$. Suppose every vertex of $`N`$ has at most
   two neighbors in $`C`$ and at most one in $`W`$. Then $`P_G`$
   has a nonzero squarefree coefficient. In particular this works
   if all triples of neighbors of vertices in $`N`$ meet $`W`$
   exactly once and there are no other degrees in $`N`$.

For the second application, first take the test product from
Theorem 20 on $`C\cup N`$. For each edge $`wv`$ from $`W`$ to
$`N`$ multiply it by

```math
z_w=(z_w+z_v)-z_v.
```

This uses distinct available slots since no vertex variable in
$`N`$ was used and each $`v`$ is needed at most once. In the
pairing with $`D_G`$ we must take the highest power at every
$`w\in W`$. Thus the new pairing is the old one times
$`\prod_{w\in W}d_G(w)!`$ up to sign. Some sublist product works.

### The integral

We prove Theorem 20. It suffices to treat connected graphs with
an edge. If every vertex of $`C`$ has degree two, use the
[calculation for the variable side](#two-edges-per-vertex-on-the-variable-side).
Otherwise put

```math
S=\{i\in C:d(i)\in\{1,3,4\}\}.
```

Take independent standard complex Gaussians $`z_v`$ as in Theorem 10.
Write $`r_v=|z_v|^2`$ and consider the integral

```math
I=\mathbb E\left[
  \prod_{i\in S}r_i
  \prod_{iv\in E,\ i\in C}
       (z_i-z_v)(\bar z_i+\bar z_v)
\right].
```

This is a linear combination of the allowed coefficients. Indeed
in pairing $`D_G`$ with $`Q=\prod_{iv\in E}(z_i+z_v)`$, inserting
$`r_i`$ replaces $`Q`$ by $`(1+z_i\partial_i)Q`$. On matched
powers $`k`$ it replaces $`k!`$ by $`(k+1)!`$. The derivative
replaces one incident edge form by $`z_i`$. These operations for
different $`i\in C`$ use disjoint groups. It suffices to prove
$`I>0`$.

Integrate first at $`v\in N`$. For one neighbor $`i`$ the result
is $`r_i-1`$. For two neighbors $`i,j`$ the two factors together
give

```math
2-|z_i+z_j|^2+r_i r_j
=1+(r_i-1)(r_j-1)-x_i x_j-y_i y_j,
```

where $`z_i=(x_i+\mathrm i y_i)/\sqrt2`$ with $`x_i,y_i`$
independent real standard normals. Here $`x_i,y_i`$ are integration
coordinates only.

### Four colors

Drop the index $`i`$ for a moment. Define four real polynomials

```math
A_\pm=1+2r\pm\sqrt{13}\,x,\qquad
B_\pm=3r-5\pm\sqrt{13}\,y,\qquad
r=(x^2+y^2)/2.
```

Let $`F`$ run over these four and write $`F^*`$ for its partner
with the opposite sign. Direct multiplication gives

```math
1+(r_i-1)(r_j-1)-x_i x_j-y_i y_j
   =\frac1{26}\sum_F F(i)F^*(j).
```

Also $`r-1=(2(A_++A_-)+3(B_++B_-))/26`$. Thus we may color
the incidences at $`C`$ by these four polynomials. At a two-valent
vertex of $`N`$ use partner colors on its two edges. At a leaf
in $`N`$ all four colors are possible. The expansion weights are
positive.

At each $`i\in C`$ take the expectation of the product of its colors,
including the factor $`r_i`$ when $`i\in S`$. The moment calculation
below gives the following rules.

- At degree two the result is 26 for equal colors and zero for
  different colors, since the four polynomials are orthogonal with
  squared norm 26.
- At all other degrees the result is strictly positive.

There is a coloring satisfying the equalities at degree two.
Continue along paths through vertices of degree two, keeping the
color in $`C`$ and switching to its partner in $`N`$. There is
no component consisting entirely of such vertices. At the ends of
these paths any colors are allowed, even if the ends are the same
vertex. Therefore the integral is strictly positive.

### The moment calculation

For $`r\ge6`$ all four polynomials are nonnegative. Indeed the
absolute values of the terms involving $`x,y`$ are at most
$`\sqrt{26r}`$, which is at most both $`1+2r`$ and $`3r-5`$.
For $`r\ge64`$ all four are at least 88. For $`r\le6`$ they have
absolute value at most 26. Since $`r`$ has density $`e^{-r}`$ on
the nonnegative reals, the expectation of any product of $`d\ge54`$
colors is at least

```math
e^{-64}88^d-26^d>0.
```

Here $`e<11/4`$ and $`(11/4)^{64}<(88/26)^{54}`$.

For completeness here is a finite calculation for the lower
degrees. For four indeterminates $`a,b,c,h`$ in color order
$`A_+,A_-,B_+,B_-`$ put

```math
T=2(a+b)+3(c+h),\quad L=a+b-5(c+h),\quad
Q=\tfrac{13}2((a-b)^2+(c-h)^2).
```

The exponential generating function for the moments is

```math
M=\mathbb E\exp(aA_++bA_-+cB_++hB_-)
  =\frac{\exp(L+Q/(1-T))}{1-T},
```

by completing two squares. Including $`r`$ gives
$`W=M((1-T)^{-1}+Q(1-T)^{-2})`$, by differentiating in $`T`$
before substituting its value. The least moments, after multiplying
the coefficients by the factorials of their four exponents, are

| Degree | Function | Least moment |
| ---: | :---: | ---: |
| 1 | $`W`$ | 1 |
| 3 | $`W`$ | 9 |
| 4 | $`W`$ | 206 |
| 5 | $`M`$ | 338 |
| 6 | $`M`$ | 10,542 |
| 7 | $`M`$ | 268,006 |
| 8 | $`M`$ | 4,758,396 |
| 9 through 53 | $`M`$ | 111,392,128 |

Here is pseudocode to reproduce the table in rational polynomial
arithmetic. Subscripts denote homogeneous parts, with negative
subscripts interpreted as zero. The first recurrence comes from
scaling all four variables by a parameter and differentiating in it.

```text
M[0] = W[0] = 1
for d = 1,...,53
    d M[d] = (L + (2d-1)T) M[d-1]
           + (2Q - 2LT - (d-1)T^2) M[d-2]
           + (LT^2 - QT) M[d-3]
    if d <= 4
        W[d] = M[d] - T M[d-1] + Q M[d-2] + 2T W[d-1] - T^2 W[d-2]
    if d != 2
        Z = W[d] if d <= 4 else M[d]
        take the minimum of (i! j! k! l!) [a^i b^j c^k h^l] Z
            over nonnegative i,j,k,l with i+j+k+l = d
```

This proves the moment rules and finishes Theorem 20. $`\square`$

## Large degree ratios

**Theorem 21.** Suppose $`G`$ is bipartite with parts $`A,B`$, and
every edge $`ij`$ with $`i\in A`$ and $`j\in B`$ satisfies
$`d(i)\ge400d(j)`$. Then the coefficient of $`\prod_{e\in E}x_e`$
in $`P_G`$ is nonzero. Thus arbitrary two-element edge lists
suffice even with every vertex label fixed.

In particular we need no bound on the degrees in $`B`$. The
constant 400 is just a sufficient value. The same argument solves
the [problem on one side][split] with either part as the variable
side, by fixing all its vertex labels high.

### Separating the two ends

As in Theorem 20 write $`z=(x+\mathrm i y)/\sqrt2`$ with independent
standard normals $`x,y`$, and $`r=|z|^2`$. With independent copies
at the vertices, the coefficient up to sign is the expectation of
the product over the edges of

```math
(z_i-z_j)(\bar z_i+\bar z_j)
 = r_i-r_j+\mathrm i(y_i x_j-x_i y_j).
```

On this edge put $`D=d(j)`$ and take three independent uniform
signs $`a,b,c`$. The displayed quantity is the average of
$`F(i)H(j)`$, where

```math
F=r-8Da+4\sqrt D\,(b y-c x),\qquad
H=1+\frac{a r}{8D}+\frac{\mathrm i(b x+c y)}{4\sqrt D}.
```

Take the signs independently on all edges. For **any** fixed signs
we will get a strictly positive expectation at every vertex.
Independence of the vertex variables then proves the result.

### The smaller degrees

At a vertex in $`B`$ all $`D`$ factors use the same $`D`$. Write
them as $`H_j=1+\alpha_j r+\mathrm i u_j\cdot(x,y)`$, with
$`|\alpha_j|=\|u_j\|^2=1/(8D)=p`$. For a subset $`S`$ of these
factors write $`Z(S)=\mathbb E\prod_{j\in S}H_j`$. We prove

```math
Z(S)>\tfrac12 Z(S\setminus\{j\})\qquad(j\in S).
```

For indeterminates $`t_j`$ put $`L=\sum_j\alpha_j t_j`$ and
$`U=\sum_j t_j u_j`$. By Gaussian integration,

```math
\log \mathbb E\exp\left(\sum_j t_j H_j\right)
 =\sum_j t_j-\log(1-L)-\frac{U\cdot U}{2(1-L)}.
```

The coefficient $`w(T)`$ of the squarefree monomial indexed by
$`T`$ on this right side is $`1+\alpha_j`$ for $`T=\{j\}`$.
For $`k=|T|\ge2`$ it has absolute value at most

```math
(k-1)!p^k+\tfrac12 k!p^{k-1}.
```

Indeed in the last term choose the two indices in the scalar
product, of absolute value at most $`p`$, and order the other
$`k-2`$ indices. Exponentiating shows that $`Z(S)`$ sums the
products of $`w(T)`$ over partitions of $`S`$. Group by the block
containing $`j`$.

Start with $`Z(\varnothing)=1`$. By induction each term from a
block of size $`k\ge2`$, divided by $`Z(S\setminus\{j\})`$, has
absolute value at most $`2^{k-1}|w(T)|`$. Thus for $`D\ge2`$
the ratio in question differs from one by at most

```math
p\sum_{k\ge1}(2Dp)^{k-1}
  +\tfrac12\sum_{k\ge2} k(2Dp)^{k-1}
\le \frac1{12}+\frac7{18}<\frac12.
```

We used $`\binom{D-1}{k-1}\le D^{k-1}/(k-1)!`$. For $`D=1`$
only the singleton occurs. This proves the desired positivity.

### The larger degrees

At a vertex of degree $`d`$ in $`A`$ let $`M`$ be the largest of
the incident parameters $`D`$. We can assume $`d>0`$. Every factor
$`F`$ differs from $`r`$ by at most $`8M+8\sqrt{Mr}`$, so all
are nonnegative for $`r\ge80M`$.

For $`r\le80M`$ bound the absolute product by $`B(r)^d`$ with
$`B(r)=r+8M+8\sqrt{Mr}\le160M`$. The logarithmic derivative of
$`e^{-r} B(r)^d`$ is at least $`d/(160M)-1\ge1`$ in the open
interval. Thus the absolute contribution up to $`80M`$ is at most
$`e^{-80M}(160M)^d`$.

For $`r\ge400M`$ pair each point with its negative. For each factor,

```math
F(x,y)F(-x,-y)\ge (r-8M)^2-64Mr>(357M)^2.
```

The arithmetic mean of the two products is therefore at least
$`(357M)^d`$. This part contributes at least $`e^{-400M}(357M)^d`$.
It dominates the possible loss since $`d\ge400M`$ and
$`(357/160)^5>e^4`$. This finishes the proof. $`\square`$

## Degrees at most three against degrees at least seven

**Theorem 22.** Suppose $`G`$ is bipartite with parts $`A,B`$,
every vertex in $`B`$ has degree at most three, and every vertex
in $`A`$ has degree at least seven. Then $`P_G`$ has a nonzero
squarefree coefficient. If every vertex in $`A`$ has degree at
least twelve, we can leave all vertex labels in $`A`$ fixed and
solve the [problem on one side][split] with $`C=B`$.

Here we use four terms in place of the eight sign choices in
Theorem 21. We also use the vertex variables on both sides.
In the Gaussian integral we may insert a linear polynomial in
$`r_v`$ at **every** vertex. As in Theorem 20 this applies a
linear polynomial in $`z_v\partial_v`$ to the test product of
edge sums. Even at adjacent vertices this is legal. The two
derivatives cannot use the same edge form since its second
derivative vanishes. Each surviving term replaces some distinct
edge forms by distinct endpoint variables.

### A decomposition with three unit vectors

Use $`p=(x,y)`$ and $`r`$ as in Theorem 21. Let $`u_1,u_2,u_3`$
be unit vectors at angles $`0,120,240`$ degrees and $`v_k`$ their
clockwise quarter turns. Put

```math
a=\tfrac53,\quad b=-\tfrac{19}6,\quad
t=\tfrac{2\sqrt{10}}3,\quad h=\tfrac{2(a-b)}t.
```

Take the following polynomials on the two parts, with $`1\le k\le3`$.

```math
F_0=r-b,\quad F_k=r-a+t\,u_k\cdot p,\qquad
H_0=a-r,\quad H_k=r-b+\mathrm i h\,v_k\cdot p.
```

The $`u_k`$ sum to zero and their outer products sum to
$`\tfrac32 I`$. Thus on every edge $`ij`$ from $`A`$ to $`B`$,

```math
F_0(i)H_0(j)+\tfrac13\sum_{k=1}^3 F_k(i)H_k(j)
  =(a-b)(z_i-z_j)(\bar z_i+\bar z_j).
```

Expand the product, choosing one of the four terms at each edge.
On $`B`$ insert $`5-2r`$ at each vertex. On $`A`$ insert
$`5r-24`$ at degrees seven through eleven and use no multiplier
at higher degrees. With these choices **every term** has a
strictly positive expectation. This follows from the local moment
check below. The whole integral is then nonzero. When no multiplier
is used on $`A`$, each sublist product still omits exactly one
variable per group at $`B`$, proving the second assertion as well.

### Checking the signs

Use the [moment recurrence](#the-moment-calculation) of Theorem 20.
In the order $`0,1,2,3`$ use indeterminates $`s_0,s_1,s_2,s_3`$ and
put

```math
U=s_1+s_2+s_3,\qquad
V=s_1^2+s_2^2+s_3^2-s_1s_2-s_1s_3-s_2s_3.
```

Here $`V`$ is the squared length of $`\sum_{k=1}^3 s_k u_k`$.
Use the following inputs, scaling the colors to keep the
arithmetic integral in $`T,L,Q`$.

| Colors | $`T`$ | $`L`$ | $`Q`$ |
| --- | --- | --- | --- |
| $`6F`$ | $`6(s_0+U)`$ | $`19s_0-10U`$ | $`80V`$ |
| $`60H`$ | $`60(U-s_0)`$ | $`100s_0+190U`$ | $`-37845V`$ |

The minus sign in the last column comes from the imaginary
coefficient. Compute $`W[d]`$ through degree eleven where needed.
The minima over the indicated degrees, multiplying each coefficient
by the four factorials as before, are

| Colors | Degrees | Function | Least moment |
| --- | ---: | --- | ---: |
| $`60H`$ | 1 | $`5M-2W`$ | 240 |
| $`60H`$ | 2 | $`5M-2W`$ | 10,800 |
| $`60H`$ | 3 | $`5M-2W`$ | 196,200 |
| $`6F`$ | 7 | $`5W-24M`$ | 32,659,840 |
| $`6F`$ | 8 through 11 | $`5W-24M`$ | 8,792,997,120 |
| $`6F`$ | 12 through 63 | $`M`$ | 12,675,964,506,398,720 |

For $`d\ge64`$ use the unscaled $`F`$ colors. The linear term
in each $`F_k`$ has absolute value at most $`3\sqrt r`$. Thus all
colors are positive for $`r\ge13`$. Below 13 their absolute values
are at most $`r+10`$, so the absolute contribution is at most
$`e^{-13}23^d`$ by integrating the bound $`e^{-r}(r+10)^d`$,
whose logarithmic derivative exceeds one there.

At $`r\ge64`$ the product of a color at $`p`$ and at $`-p`$
is at least $`(r-5/3)^2-9r>57^2`$. Pairing opposite points as
in Theorem 21 gives a contribution at least $`e^{-64}57^d`$,
which dominates the possible loss. $`\square`$

## Averaging with prescribed bits

We give a different way to use the freedom left after choosing a cut.
The coefficient we look for will have the degree of the **internal**
graph polynomial, even if we use switches on long cycles.

Represent the vertex labels by edges to a new vertex $`*`$. As in
[Theorem 13][digits], call this graph $`G^+`$. Give the totals a bit
such that each label change either always toggles the bits at its
endpoints or always preserves them. Call the labels of the first
kind odd, and write $`O`$ for their graph on $`V\cup\{*\}`$. We
need no bit at $`*`$. For example, for integer gaps take the first
bit of the floor. More generally we can use a homomorphism to
$`\mathbb Z/2`$ on the group of all gaps, as in [Theorem 9][orders].

Take any **attainable** assignment of bits to the vertices. Let $`H`$
consist of the edges of $`G`$ with equal endpoint bits. Write
$`d=|E(H)|`$ and set $`z_*=0`$.

**Theorem 23.** Suppose there is a set $`T`$ of $`d`$ labels in
$`G^+`$ with

```math
\left\langle D_H,\prod_{ij\in T}(z_i+z_j)\right\rangle\ne0.
```

If every nonempty cut of $`O`$ has strictly fewer than half its
edges in $`T`$, the List 1-2 conclusion holds.

*Proof.* Start from a choice giving the desired bits. Write the label
on $`e`$ as $`c_e+h_e t_e`$, with $`t_e\in\{-1,1\}`$ and $`h_e\ne0`$,
choosing signs so the starting point has all $`t_e=1`$. The allowed
sets of sign changes are arbitrary on the even labels. On the odd
labels they must give even degree at every vertex, including $`*`$
by the handshaking lemma.

Take the uniform average of

```math
D_H(s)\prod_{e\in T}t_e
```

over these choices, where $`s`$ denotes the vector of totals.
After reducing $`t_e^2=1`$, a monomial of $`D_H(s)`$ indexed by
$`R`$ contributes its coefficient if $`R\triangle T`$ is a cut of
$`O`$, possibly empty, and zero otherwise. Indeed, a sign change
negating the product pairs the terms of the average. To avoid this,
$`R\triangle T`$ must contain no even label and meet every cycle of
$`O`$ evenly. These are exactly the cuts. In each component mark a
root zero and mark other vertices by the parity of the number of
edges of $`R\triangle T`$ on a path from the root. The cycle condition
makes this independent of the path.

For any nonempty cut $`K`$ of $`O`$,

```math
|T\triangle K|=d+|K|-2|T\cap K|>d.
```

Since $`D_H(s)`$ has degree at most $`d`$, only $`R=T`$ contributes.
Its coefficient is the displayed pairing times $`\prod_{e\in T}h_e`$,
by the calculation in [Theorem 6][cuts]. The average is nonzero,
so at some allowed choice $`D_H(s)\ne0`$. All comparisons outside
$`H`$ are settled by the bits. $`\square`$

### Routing the internal edges

Suppose all vertex labels are odd, so every assignment of bits is
attainable. Route each edge $`uv`$ of $`H`$ along a path from $`u`$
to $`v`$ of crossing edges. The paths must be edge-disjoint, and
each path must satisfy one of the following.

- All labels on the path are even.
- All labels on the path and the label on $`uv`$ are odd.

Then List 1-2 holds. In particular, for **all odd gaps** we need
only the edge-disjoint paths.

Indeed the path has even length, so $`z_u-z_v`$ is the alternating
sum of the forms $`z_i+z_j`$ along it. Expanding gives $`D_H`$ as
a combination of products using one edge of each path. At least one
has nonzero pairing with $`D_H`$. Each chosen odd edge lies on its
own cycle of odd edges obtained by closing the path with $`uv`$.
Each cut containing that edge also contains a second edge of the
cycle. These cycles are edge-disjoint. Moreover, every nonempty cut
of $`O`$ contains a vertex label, outside all those cycles. Thus the
inequality of Theorem 23 is strict.

There is a version using just cut sizes. Write $`B`$ for the crossing
edges. It suffices to have $`B_0\subseteq B`$ such that

```math
|\delta_H(S)|\le|\delta_{B_0}(S)|,\qquad
2|\delta_{B_0\cap O}(S)|<|\delta_O(S)|
\quad(\varnothing\ne S\subseteq V).
```

Here we identify graphs with their edge sets in intersections.
The first condition gives the same span argument as [Theorem 7][maxcut]
using only $`B_0`$. The second handles every product in that span.

### Using the internal edges themselves

Again let all vertex labels be odd. Take a maximum cut of the
odd edges of $`G`$, ignoring $`*`$. We can use $`T=E(H)`$ if
the pairing in Theorem 23 is nonzero. Indeed switching any
$`S\subseteq V`$ cannot increase the number of crossing odd edges,
so at most half the original odd edges leaving $`S`$ are in $`H`$.
The extra $`|S|`$ vertex labels give strictness for nonempty $`S`$.

For example, this works whenever $`H`$ is a forest with an even
number of edges in every component. Modulo two the pairing is the
determinant of $`M^\mathsf{T}M`$, with $`M`$ the vertex by edge
incidence matrix of $`H`$. Indeed the coefficient matrix on these
edge variables reduces to this matrix, and permanent and determinant
agree modulo two. On a tree the columns of $`M`$ are independent by
leaf deletion and span the vectors with even coordinate sum. Their
orthogonal complement consists of constant vectors. On an odd number
of vertices these spaces meet only at zero, as needed. $`\square`$

## Matching certificates at a maximum cut

Suppose all gaps are odd integers in a common unit. Take a maximum
cut and let $`H`$ consist of the internal edges. A *matching
certificate* on $`H`$ is a matching $`M`$ in $`H`$ and one endpoint
$`y_e`$ per matched edge such that

```math
\left\langle D_H,\,
 \prod_{ij\in E(H)\setminus M}(z_i+z_j)
 \prod_{e\in M}z_{y_e}\right\rangle\ne0.
```

**Theorem 70.** Given such a certificate, List 1-2 holds unless
some nonempty collection of matched edges satisfies both conditions.

1. On each of these edges the two vertex gaps are equal.
2. Moving all their endpoints across the cut gives a maximum cut
   again.

Moving every vertex counts. In particular it suffices that all
matched edges with equal vertex gaps are on one side of the cut.
Indeed moving a set $`S`$ from just one side decreases the cut
size by the sum over $`S`$ of crossing degree minus internal degree,
plus twice the number of internal edges in $`S`$. Each summand
is nonnegative and a whole matched edge makes the decrease positive.

For example, let the internal graph of a maximum cut have only
cliques and components of order at most nine other than $`C_5`$. These
have matching certificates by the [clique argument](#cliques) and the
[finite check][eleven]. Thus we can take arbitrary odd edge gaps
if the vertex gaps are odd and differ along every internal edge on
one specified side. The offsets are arbitrary.

### Allowing some even edges

Use the bits of [Theorem 23][average], with all vertex labels
odd. Write $`B`$ for the odd edges of the original graph. Choose
any bits for the totals, with internal graph $`H`$. In the
certificate we may replace $`E(H)`$ in the test product by any
edge set $`F`$ of the same size, keeping $`D_H`$. Require
$`M\subseteq F\cap B`$ and

```math
f(S)=|\delta_B(S)|-2|F\cap\delta_B(S)|\ge0
\qquad(S\subseteq V).
```

Replace condition 2 by $`f(S)=0`$ on the set of endpoints.
The original case takes $`F=E(H)`$, when $`f`$ is the loss in
cut size. We can also take $`F=E(H)`$ for a maximum cut of the
odd edges, provided the matched edges are odd.

### Which terms can cancel

*Proof.* Use signs $`t_e`$ and signed half-gaps $`h_e`$ as in
Theorem 23, starting at any assignment giving the chosen bits.
Denote the signed half-gap at a vertex $`i`$ by $`h_i`$.
For $`A\subseteq M`$ let $`V(A)`$ be its endpoint set. Put

```math
\mathcal A=\{A\subseteq M:f(V(A))=0\},\qquad
F_A=F\triangle\delta_B(V(A)).
```

Each $`F_A`$ for $`A\in\mathcal A`$ still contains $`M`$, has size
$`|F|`$ and satisfies the cut inequality. Indeed its loss at
$`S`$ is $`f(V(A)\triangle S)`$.

Suppose there is no solution. For $`R\subseteq M`$ and
$`A\in\mathcal A`$, define an array indexed by choices of one
endpoint $`x_e`$ per edge in $`R`$. Write $`x^A`$ for these choices
reversed on $`A\cap R`$. The entry is

```math
P_A^R(x)=\left\langle D_H,\,
 \prod_{ij\in F_A\setminus R}h_{ij}(z_i+z_j)
 \prod_{e\in R}h_{x_e^A}z_{x_e^A}\right\rangle.
```

We claim that **fixing membership in $`A`$ outside $`R`$**, the
sum of these arrays over the remaining $`A\in\mathcal A`$ is zero.

Choose one such $`A`$ if there is one. Use the labels of its
displayed product as $`T`$ in the average of Theorem 23. Write
$`Y`$ for the selected vertices. The average vanishes by assumption.
Taking the symmetric difference of $`T`$ with the odd cut at $`S`$,
including the vertex labels there, increases its size by

```math
f(V(A)\triangle S)+|S|+2|\delta_R(S)|-2|Y\cap S|.
```

This is nonnegative. Outside the first term, an unmatched vertex
in $`S`$ contributes one, a pair in $`R`$ meeting $`S`$ once contributes
one or three, and a full pair contributes zero. Thus a term can
contribute only when $`S=V(J)`$ for some $`J\subseteq R`$ and
$`A\triangle J\in\mathcal A`$. Each such term has full degree and
contributes exactly $`P_{A\triangle J}^R(x)`$. This proves the claim.

### Separating the two endpoints

We may additionally fix membership on **any** edges of $`R`$ with
unequal vertex gaps and still get zero. Induct on the number of
these extra restrictions, simultaneously for every $`R`$. For the
next edge $`e=ij`$, split the previous sum into $`U_0+U_1=0`$
according to absence or presence of $`e`$ in $`A`$. Hold the other
endpoint choices fixed and view each sum as a vector of length two.

In the first group divide the entries by $`h_i,h_j`$, respectively,
and add. This restores the factor $`z_i+z_j`$, so multiplying by
$`h_{ij}`$ gives the sum for $`R\setminus\{e\}`$, with absence of
$`e`$ now fixed outside that set. It vanishes by induction. In the
second group the two divisors are interchanged. Hence

```math
(1/h_i,1/h_j)\cdot U_0=0,\qquad
(1/h_j,1/h_i)\cdot U_1=0.
```

The two rows are independent since $`h_i^2\ne h_j^2`$. As
$`U_0=-U_1`$, both sums vanish.

Finally take $`R=M`$ and require absence on all edges with unequal
vertex gaps. By the hypothesis only $`A=\varnothing`$ remains.
Its array has a nonzero entry by the certificate, a contradiction.
$`\square`$

## A connected set of unused edges

There is a different certificate for odd edge gaps and **even**
vertex gaps. It also gives a question about arbitrary gaps, since
the certificate itself is a squarefree coefficient.

For a connected graph $`J`$ seek $`U\subseteq E(J)`$ and
$`Y\subseteq V(J)`$ of either of the following forms.

- $`U`$ is a spanning tree and $`Y`$ omits just one vertex.
- $`U`$ is a connected spanning graph with one cycle and $`Y`$
  contains every vertex.

Require

```math
\left\langle D_J,\,
   \prod_{i\in Y}z_i\prod_{ij\in E(J)\setminus U}(z_i+z_j)
 \right\rangle\ne0. \tag{28}
```

**Question.** Does every connected simple graph admit (28)?
Either form gives List 1-2 on $`J`$ for arbitrary lists, by
the [squarefree coefficient argument][cuts]. Connectedness will
help when using $`J`$ inside another graph.

**Theorem 71.** Let $`G`$ be connected, with odd edge gaps and even
vertex gaps in a common unit. Suppose we can attain a partition
into even and odd floors of the totals whose cut has at most one
edge fewer than a maximum cut. It suffices that every component
of the internal graph $`H`$ admits (28).

In particular this works when each component has at most nine
vertices. We may also start each component with a single vertex,
a cycle, or a connected graph on at most nine vertices and attach
arbitrarily many cliques and odd cycles, one at a time, each meeting
what is already present at just one vertex.

### Which cuts are available

The parity of the number of odd floors is fixed. Every edge switch
toggles two floors and a vertex switch toggles none. This is the
only constraint. To reach a specified pattern of the right parity,
pair the vertices needing changes and switch along paths connecting
the pairs. Interior vertices are toggled twice on a path.

Thus on odd order we can take any maximum cut, interchanging its
two bits if necessary. On even order, if a maximum cut has the
wrong parity, we may move a single vertex whose crossing degree
exceeds its internal degree by at most one, when such a vertex
exists. Check (28) **after** this move.

### Why connectedness helps

*Proof.* Use the given bits in [Theorem 23][average]. Take the
union of the tests (28) over the components of $`H`$, writing $`U`$
for the union of the unused edge sets. The pairing factors, hence
is nonzero. Only original edges are odd. Moving $`S`$ across the
cut costs at least $`-1`$ edge by hypothesis. Thus

```math
|\delta_G(S)|-2|\delta_{H\setminus U}(S)|
\ge -1+2|\delta_U(S)|.
```

This is positive if $`S`$ cuts any edge of $`U`$. Otherwise it cuts
no edge of $`H`$, by connectedness in each component. The left
side then equals $`|\delta_G(S)|`$, positive on every nonempty
edge cut. This proves the theorem. $`\square`$

### Attaching blocks

On an even cycle use all vertices and omit all edges. The coefficient
in $`D_J`$ with all exponents one is $`\pm2`$, from the two cyclic
orientations. A single vertex uses the empty product.

Suppose we have (28) and attach a clique or odd cycle at $`r`$.
Extend $`U`$ by a Hamiltonian path in the new block starting at $`r`$,
and extend $`Y`$ by all new vertices. The resulting sets still have
the required form.

In the pairing, the exponents on the new vertices must agree.
The two factors for the block are homogeneous of the same degree,
so the exponents contributed at $`r`$ by that block must agree too.
In fact they must both be zero in every nonzero contribution.

- On a clique the matching exponents must be a permutation of
  $`0,\ldots,s-1`$, where $`s`$ is the size of the clique. In the
  test product this counts orientations with the path forced
  away from $`r`$. Only the transitive orientation in path order
  works, and $`r`$ has indegree zero.
- On an odd cycle the only edge factor in the test is $`z_r+z_j`$
  for the other end $`j`$ of the path. Choosing $`z_r`$ would give
  all exponents one, with coefficient zero in the cycle polynomial
  since the cyclic orientations cancel. Choosing $`z_j`$ gives zero
  at $`r`$ and two at $`j`$, with a unique orientation.

Hence there is no extra factorial at $`r`$. The old pairing is
multiplied by the nonzero block pairing. This proves the attachment
claim, including odd cycles started at a single vertex.

### A finite check

Here are counts for connected graphs, trying the second form of
(28) first. In every graph in the last column, the first form
worked for **every** choice of omitted vertex.

| Order | One cycle | Tree needed |
| ---: | ---: | ---: |
| 2 | 0 | 1 |
| 3 | 0 | 2 |
| 4 | 2 | 4 |
| 5 | 11 | 10 |
| 6 | 89 | 23 |
| 7 | 788 | 65 |
| 8 | 10,935 | 182 |
| 9 | 260,510 | 570 |

To reproduce, generate with `geng -qc n` and expand $`D_J`$ as in
[Theorem 53][eleven]. If every nonzero monomial has some exponent
zero, skip the one-cycle test. Otherwise try sets of $`n`$ edges
giving a connected spanning subgraph, stopping at the first success.
For the tree test use sets of $`n-1`$ edges instead. It helps to try
Hamiltonian paths first, with one extra edge in the one-cycle case.
Evaluate (28) by the same exponent decrements as in Theorem 53,
modulo $`1\,000\,000\,007`$. Before multiplying by factorials the
absolute coefficients are at most $`2^{m-n+1}`$, where $`m`$ is the
edge count. Indeed after fixing orientations outside a spanning tree,
an indegree vector forces all remaining orientations by leaf deletion.
Since $`m-n+1\le28`$ here, the initial zero test is exact.

## Adding a universal vertex

**Theorem 24.** Let $`H`$ be 2-degenerate. Add a new vertex $`h`$
adjacent to every vertex of $`H`$. The resulting graph $`G`$ has a
nonzero squarefree coefficient in $`P_G`$, so List 1-2 holds for
arbitrary real lists.

Thus we allow an ordering with **at most** three earlier neighbors
provided the first vertex sees all the others. A graph is 2-degenerate
if it admits an ordering with at most two earlier neighbors at each
vertex. For example, one can start with any simple graph, subdivide
every edge once and then add the universal vertex.

### A ring for the parity test

For any graph use the ring over $`\mathbb F_2`$ with the edge
variables $`x_e`$ and vertex variables $`w_i`$ subject to

```math
x_e^2=0,\qquad w_i^2=e_2(X_i),
```

where $`X_i`$ lists the incident edge variables. In particular
$`w_i^4=0`$. The squarefree products of the $`w_i`$ form a basis
over the edge ring, by successive division by monic polynomials.
It suffices that $`D_G(w)`$ be nonzero in this ring. Indeed its
coefficients in that basis are precisely the expressions in the
[test with an arbitrary set of odd positions][shift].

Use $`t_i`$ for the edge variable on $`hi`$. Put

```math
\ell_i=\sum_{e\in E(H):\,e\ni i}x_e,\qquad
q_i=e_2(X_i\setminus\{t_i\}),\qquad
r_i=q_i+t_i\ell_i,\qquad q=e_2(t).
```

Change variables to $`u_i=w_i+w_h`$ for $`i\in V(H)`$, keeping
$`w_h`$. This is invertible, with $`u_i^2=r_i+q`$ and $`w_h^2=q`$.
In these variables

```math
D_G(w)=\left(\prod_{i\in V(H)}u_i\right)D_H(u).
```

The point is to use each $`t_i`$ to recognize the term $`t_i\ell_i`$.
The extra $`q`$ is the same at all vertices and its square vanishes.

### A connected base

Suppose first that $`H`$ is connected, with vertex set $`V`$ of
size $`n`$. Order its vertices with at most two earlier neighbors
at each. Let $`d_i`$ be the numbers of earlier neighbors. In the
last display $`u^{\mathbf1+d}`$ occurs with coefficient one, by
taking leading powers in reverse order. Let $`U`$ be the set of
odd positions in $`\mathbf1+d`$, and $`k`$ the number of vertices
with $`d_i\ge1`$. In particular $`k\le n-1`$.

Write $`c_S`$ for the coefficient at $`\mathbf1_U+2\mathbf1_S`$
before imposing the square relations. The coefficient of
$`\prod_{i\in U}u_i`$ after reduction is $`F+qJ`$, where

```math
F=\sum_{|S|=k}c_S r_S,\qquad
J=\sum_{|R|=k-1} b_R r_R,\qquad
b_R=\sum_{i\notin R}c_{R\cup\{i\}}.
```

Subscripts on products such as $`r_S`$ or $`\ell_S`$ mean to
multiply the indicated entries. We have $`F\ne0`$. Indeed the
only relation among the $`\ell_i`$ is their total sum, since
coefficients in a relation must agree along each edge. Independent
linear forms have nonzero product in the edge ring, since in
characteristic two any change of linear coordinates preserves
the square-zero relations. Thus $`[t_S]F=c_S\ell_S`$ is nonzero
for the leading term above.

Suppose $`F+qJ=0`$. At degree $`k+1`$ in $`t`$ we have, for every
$`T`$ of that size,

```math
\sum_{R\subseteq T,\,|R|=k-1} b_R\ell_R=0.
```

If $`k\le n-2`$, the forms at $`T`$ are independent, so their
distinct squarefree products are independent too. This gives
$`J=0`$, a contradiction. In particular the proof is finished if
we can start the order with two nonadjacent vertices.

### Detecting a cancellation on three paths

It remains to consider $`k=n-1`$. Put $`a_i=c_{V\setminus\{i\}}`$.
Then $`b_{V\setminus\{j,l\}}=a_j+a_l`$, so the $`a_i`$ cannot all
be equal. In fact at the first two vertices of the order they are
one and zero respectively. The first is the leading term. The
second would have exponent zero there, whereas the polynomial
contains every $`u_i`$ as a factor.

Let $`L`$ be the span of the $`\ell_i`$ in the space of internal
edge variables. Write $`\bar q_i`$ for $`q_i`$ modulo the ideal
generated by $`L`$. For every triple of distinct vertices we claim

```math
(a_j+a_l)\bar q_i+(a_i+a_l)\bar q_j+(a_i+a_j)\bar q_l=0.
```

Indeed take the coefficient of $`t_{V\setminus\{i\}}`$ in
$`F+qJ`$. Use the $`\ell_v`$ with $`v\ne i`$ as the first
coordinates of a linear basis, completing it arbitrarily.
Keep just the terms using $`n-3`$ of these first coordinates
and two of the others. The contribution of $`F`$ disappears.
In $`qJ`$ we used two $`t`$'s from $`q`$, so exactly one factor
of $`r_R`$ supplied an internal quadratic. To obtain the product
$`\ell_{V\setminus\{i,j,l\}}`$ this quadratic must be at $`i,j`$
or $`l`$. The coefficient on the remaining two coordinates is
precisely the claimed identity.

Suppose there are three internally disjoint paths between $`s,t`$.
Form two cycles, each using the first path and one other. Substitute
for every internal edge variable the sum of a square-zero variable
$`X`$ if it lies on the first cycle and a square-zero variable $`Y`$
if it lies on the second. Each $`\ell_i`$ goes to zero. The
coefficient of $`XY`$ in $`q_i`$ is the parity of the number of
incident edges common to the two cycles. Indeed the total number
of ordered choices of one incident edge from each cycle is even,
and we exclude equal choices. Thus just $`s,t`$ give coefficient
one.

Using a triple containing both $`s,t`$ gives $`a_s=a_t`$.
Using a triple containing just one shows that all other vertices
have the same value as each other. Consequently $`\{s,t\}`$ must
be an entire class of the two values of $`a`$. Two different
endpoint pairs are impossible. They would be complementary pairs
on four vertices, all of degree at least three, contrary to
2-degeneracy.

### Choosing the order

If there is a unique such pair $`s,t`$, we can start the order with
$`s,t`$. Take a maximal collection of internally disjoint paths
between them. Their union has no extra chord, and each remaining
component attaches at just one vertex. Indeed a chord or a path
through a remaining component between two distinct vertices of the
union would give a third path between those vertices, since any
two vertices of the union lie on a common cycle. This either gives
a new endpoint pair or enlarges our collection.

After $`s,t`$, order the path interiors successively along each
path. The remaining pieces, each including its attachment vertex,
have no such triple of paths. They can be ordered starting at that
vertex as described below. Now if $`s,t`$ are nonadjacent we have
two initial zeros. Otherwise $`a_s=1`$ and $`a_t=0`$, contradicting
the three-path calculation.

In a connected graph with no such triple of paths the blocks are
bridges or cycles. Indeed any chord or path outside a cycle between
two of its vertices would give three paths. Starting at any vertex,
we can visit the blocks outwards, walking around each cycle from
its attachment vertex. This also lets us prescribe a first edge.
If there are two blocks meeting at a vertex, start instead with
one neighbor from each block, then their common vertex. Continue
around those blocks and then outwards as before. The two initial
vertices are nonadjacent. A single cycle of length at least four
also allows two nonadjacent vertices first.

A single vertex has $`k=0`$. For a single edge the equation at
degree $`k+1`$ gives $`a_1+a_2=0`$. For a triangle it gives
$`\sum_i a_i\ell_i=0`$, so again all entries must be equal.
Both contradict the first two entries computed above. Thus in
every connected case we have found $`U`$ with both $`F\ne0`$ and
$`F+qJ\ne0`$.

### Components sharing the universal vertex

Choose such a coefficient separately for each component $`C`$ of
$`H`$, with notation $`F_C,J_C,k_C`$. Use the union of the chosen
odd positions. In the whole graph the coefficient becomes

```math
\prod_C F_C+q\sum_C J_C\prod_{B\ne C}F_B,
```

since $`q^2=0`$. Keep just degree $`2k_C`$ in the labels of each
component, counting its edges to $`h`$ as its own. In the summand
indexed by $`C`$, this replaces $`q`$ by $`q_C=e_2(t_i:i\in C)`$.
On each component choose a binary linear functional taking value
one on $`F_C`$ and zero on $`q_C J_C`$. This is possible since
$`F_C`$ is nonzero and differs from $`q_C J_C`$. Their tensor
product takes value one on the retained part. This proves the
theorem. $`\square`$

## Mixing two and three earlier neighbors

**Theorem 25.** Start with a triangle and add at least six vertices
with exactly three earlier neighbors each. Suppose the resulting
graph is not a triangle joined to an independent set. Now add
vertices with **two or three** earlier neighbors each, in any order.
The final graph has a nonzero squarefree coefficient in $`P_G`$.

We may even add a last group of vertices in which each has at most
three earlier neighbors and at least one neighbor **before the
group**. Thus the conclusion is still for arbitrary real lists.

### An absorbing condition

Use the notation of [Theorem 18][three]. On a graph with vertex
set $`A`$ consider the condition

```math
Q_A=\prod_{i\in A}q_i\ne0.
```

Equivalently, some set of $`2|A|`$ edges has an odd number of
orientations giving every vertex indegree two. All the products
$`Q_S`$ for $`S\subseteq A`$ are then independent. In a homogeneous
relation multiply by the product for the complement of a chosen
term. Only that term survives.

This condition persists when we add a vertex with at least two
earlier neighbors. In the new full product the coefficient of
any pair of new edge variables is the old full product. Thus
for additions with two or three earlier neighbors the argument
using leading powers in Theorem 18 applies at once.

### Getting a nonzero full product

Suppose the old full product is zero and we add a vertex with
three earlier neighbors $`a,b,c`$. By Theorem 18 the full product
stays zero exactly when $`R_a+R_b+R_c=0`$. Along such a step any
vanishing sum on three old vertices was already zero before the
step, by taking a pair of new edges. And if the three vectors
$`R_a,R_b,R_c`$ are not all zero, no new vanishing triple can
include the new vertex. Indeed the three pair coefficients of
any old $`R'_i`$ are identical, whereas those of the new $`R'_v`$
are $`R_a+R_b,R_a+R_c,R_b+R_c`$, which cannot all agree.

As before there are three cases for adding a sixth vertex to
$`J_2`$, indexed by the number $`j`$ of its neighbors in the
independent set. All three full products are zero. Here are the
counts of continuations on which the full product stays zero.
Each entry counts sequences of neighbor triples, with no symmetry
reduction after the sixth vertex.

| $`j`$ | Through 7 vertices | Through 8 | Through 9 |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 1 | 1 |
| 1 | 12 | 10 | 0 |
| 2 | 6 | 4 | 0 |

To check the small table, form all $`R_i`$ by the edge-set
recurrence in Theorem 18. For the full product extend by a
pair at every vertex. For each triple of vertices take the
symmetric difference of their three $`R_i`$ lists. For each
empty result count one extension and repeat on the extended
graph, stopping after testing triples on eight vertices.

In row zero the only vanishing triple at six vertices is the
original triangle. Its three $`R_i`$ have two terms each.
As long as the full product stays zero, the preceding observation
shows that this is the only possible triple at each step, and
its three entries stay nonzero. Thus if the product is still
zero at any size at least nine, we have a triangle joined to an
independent set. This proves the required initial condition.

### One last group

Suppose $`A`$ is the vertex set before the last group $`B`$.
Write $`q'_i`$ for the pair sum at $`i`$ in the full graph.
The products of the $`q'_i`$ for subsets of $`A`$ are independent
even over the square-zero ring on edges outside $`G[A]`$. Indeed
in a relation take the largest size with a nonzero coefficient
and then the highest possible degree in the old edges. This
leaves the corresponding products of the old $`q_i`$, independent
even after adjoining the new variables.

For each vertex let $`d_i`$ count earlier neighbors. As in
Theorem 18 take the leading powers $`d_i`$ in reverse order
and use the parity test at their odd positions. The term we want
is the product for $`S=\{i:d_i\ge2\}`$. By independence on $`A`$
we need only distinguish it from terms with the same $`S\cap A`$.
These all use the same number of vertices in $`B`$.

At each $`i\in S\cap B`$ select two edges to $`A`$ if possible,
otherwise its only edge there. In the coefficient of the product
of exactly these crossing variables, every selected vertex must
occur, since each crossing edge has only one end in $`B`$. This
isolates our term. The coefficient left over is the product of
the sums of the incident edges in $`G[B]`$ at those vertices
where we selected just one crossing edge.

In each component of $`G[B]`$ these vertices form a proper subset.
Indeed the first vertex of the component has either one earlier
neighbor and is outside $`S`$, or has two or more neighbors in
$`A`$. So the linear forms in the product are independent, and
their product is nonzero as in [Theorem 24][cone]. This finishes
the proof. $`\square`$

## One part of maximum degree three

**Theorem 26.** Let $`G`$ be bipartite with parts $`A,B`$. If
$`d(j)\le3`$ for every $`j\in B`$, then $`P_G`$ has a nonzero
squarefree coefficient. In particular the List 1-2 Conjecture
holds on these graphs with arbitrary real lists.

The four-term expansion in [Theorem 22][seven] runs into sign
problems at small degrees in $`A`$. We keep some edge factors intact,
so the integrals we have to make positive are on stars. The stars
come from a matching. The same matching tells us where to change
the four-term expansion.

### Choosing the stars

Take a smallest counterexample. A vertex of degree at most one
can be removed by the [splitting rule](#a-rule-for-splitting-the-graph)
with all crossing edges raises. The same holds for a shortest
cycle in the graph induced by vertices of degree at most three.
Indeed this cycle $`C`$ is induced and the shifts on it are at most
one. Raise all its shifts to one. This suffices since multiplying
the first argument of the pairing by a variable differentiates the
second, giving a sum of allowed products.

Pair $`D_C\prod_{i\in C}z_i`$ with the product of all vertex and
edge forms of $`C`$. Modulo three only powers two everywhere can
contribute, since the sum of the exponents is $`2|C|`$ and larger
factorials vanish. Each coefficient has absolute value two from
the two cyclic orientations, with equal signs since $`C`$ is even.
This gives the required nonzero pairing.

Consequently the vertices of degree at most three induce a forest.
Give vertices of $`A`$ of degrees $`2,3,4`$ respectively $`1,2,1`$
copies, and higher degrees none. Match copies to distinct neighbors
in $`B`$. We can cover all copies at degrees two and three. For
every nonempty set $`S`$ of these vertices the forest on
$`S\cup N(S)`$ gives

```math
|N(S)|\ge 1+\sum_{i\in S}(d(i)-1),
```

so Hall's condition holds. Augment to a maximum matching while
keeping these copies covered.

Start at the uncovered copies, go from a copy to every neighbor
and from a matched neighbor to its mate. Let $`L`$ be the reached
vertices of $`A`$, and put $`R=A\setminus L`$. All neighbors of
$`L`$ are matched into $`L`$, since an unmatched one would give an
augmenting path. Say a vertex of $`A`$ owns the vertices matched to
its copies.

In $`B\setminus N(L)`$ make sure every vertex of degree three gets
an owner in $`R`$. Allow capacities $`1,2,2`$ at degrees $`2,3,4`$
and $`d`$ at higher degrees. Start from an unowned vertex of degree
three and go from $`B`$ to all neighbors and from $`R`$ to all owned
vertices. If a vertex has room, augment along the path. If an
owned vertex of degree two is reached, release it and shift the
assignments along the path. Either operation preserves all lower
bounds. Otherwise all reached vertices in $`R`$ are full, and all
reached vertices in $`B`$ have degree three. There are more of the
latter than the sum of the reached capacities, but counting their
edges gives at most the sum of the reached degrees in $`R`$ divided
by three. Each capacity is at least a third of the degree, a
contradiction. Finally release any vertex of degree two owned by a
vertex of degree at least five.

Thus the numbers of owned vertices are as follows.

| Degree in $`A`$ | In $`L`$ | In $`R`$ |
| ---: | :---: | :---: |
| 2 | 1 | 1 |
| 3 | 2 | 2 |
| 4 | 0 or 1 | 1 or 2 |
| at least 5 | impossible | any number, all of degree 3 |

Each vertex of $`A`$ and the vertices it owns form a star. The
remaining singletons in $`B`$ have degree two. They and all vertices
owned by $`R`$ have all their neighbors in $`R`$.

### Multipliers on disjoint sets

As in [Theorem 21][ratios] take independent
$`z=(x+\mathrm i y)/\sqrt2`$ with $`x,y`$ independent standard
normals, and write $`r=|z|^2`$. Use $`X=\mathrm i x,Y=\mathrm i y`$
at vertices of $`B`$. On an edge $`ij`$ from $`A`$ to $`B`$ put

```math
I_{ij}=y_i X_j-x_i Y_j,\qquad
K_{ij}=r_i-r_j+I_{ij}=(z_i-z_j)(\bar z_i+\bar z_j).
```

We want the product of the $`K_{ij}`$ times a multiplier to have
nonzero expectation. We may use linear combinations of products
of $`r_i`$ and $`z_u\bar z_v`$ for distinct $`u,v`$, provided all
singletons and pairs in any one product are disjoint. Indeed in
the pairing with $`Q=\prod_{ij\in E}(z_i+z_j)`$ the first operation
applies $`1+z_i\partial_i`$ and the second applies $`z_v\partial_u`$
to $`Q`$. This follows by moving multiplication by $`z_u`$ across
the pairing as differentiation. The derivatives must hit distinct
edge forms and their replacements use distinct vertex slots. In
particular we may use

```math
I_{ij}=z_i\bar z_j-z_j\bar z_i,\qquad
C_{jk}=X_jX_k+Y_jY_k=-(z_j\bar z_k+z_k\bar z_j)
```

for $`i\in A`$ and $`j,k\in B`$ distinct.

Keep $`K_{ij}`$ intact if $`i`$ owns $`j`$. On all other edges
take parameters according to the part of $`A`$ containing $`i`$.

| Part | $`a`$ | $`b`$ | $`u`$ | $`v`$ |
| :--- | ---: | ---: | ---: | ---: |
| $`L`$ | 31/20 | −4/5 | 3/2 | 12/5 |
| $`R`$ | 21/10 | −9/5 | 13/10 | 14/5 |

Use four colors, taking the signs in order.

```math
F_{1,2}=r-a\pm ux,\qquad F_{3,4}=r-b\pm vy,
```

```math
H_{1,2}=r-b\mp(a-b)Y/u,\qquad
H_{3,4}=a-r\pm(a-b)X/v.
```

Directly,

```math
2(a-b)K_{ij}=\sum_{s=1}^4 F_s(i)H_s(j).
```

Expand by choosing a color on each such edge. We give a multiplier
on each star, independent of these choices, making the expectation
on the star strictly positive for **every** coloring. The expectation
of each expanded term then factors into positive numbers.

### Stars of small degree

For a singleton in $`B`$ use $`2-r`$. For a singleton in $`A`$
use $`23r-65`$. For an owned vertex give the types $`0,1,2,3,4`$
to the following possibilities for its other neighbors, in order.

```math
L,\quad R,\quad LL,\quad LR,\quad RR.
```

Write $`i`$ for the center, $`j,k`$ for the owned vertices in
nondecreasing order of type. In the tables $`*`$ means any allowed
type. For one owned vertex use the following coefficients in the
order $`1,r_i,r_j,r_i r_j,I_{ij}`$, omitting a final zero.

```text
part  degree  type    coefficients
L       2       *     -23 13 5 -3
L       4     0,1,2   -716 237 227 -76 -10
L       4       3     -167 55 60 -20
L       4       4     -15 5 6 -2
R       2       *     -30 18 8 -5
R       4       *     -85 34 32 -13
```

For two owned vertices concatenate the lists for $`h=0,1`$
in that order, where each list uses the basis

```math
r_i^h(1,r_k,r_j,r_j r_k),\quad
I_{ij}r_k^h,\quad I_{ik}r_j^h,\quad C_{jk}r_i^h.
```

Rows with eight entries use just the first four terms for each
$`h`$. Each $`s`$ independently stands for 0 or 1.

```text
part degree types  coefficients
L      3    ss,s2  -19 5 7 -2   21 -7 -6 2
L      3      s3   -44 19 8 -3   44 -17 -10 4
L      3      s4   -23 10 4 -2   27 -11 -7 3
L      3      22   -2242 603 603 -145 -72 -72 -53
                    1344 -416 -416 126 5 5 24
L      3      23   -1989 655 523 -158 -54 -100 -44
                    935 -325 -264 87 7 18 29
L      3      24   -1805 621 570 -193 -64 -45 -17
                    918 -333 -282 101 18 9 12
L      3      33   -3369 1132 1132 -349 -142 -142 -101
                    1411 -478 -478 149 19 19 68
L      3      34   -714 278 262 -102 -19 -10 -1
                    429 -165 -152 58 8 3 2
L      3      44   -69 30 30 -13   79 -32 -32 13
R      3      **   -206 85 85 -35   200 -80 -80 32
R      4      **   -1345 554 547 -225   516 -208 -206 83
```

Here is a finite check of the tables. Scale $`F_L,F_R,H_L,H_R`$
by $`20,10,240,140`$ respectively to have integer coefficients.
At a vertex in $`A`$ replace monomials with odd $`x`$ or $`y`$
exponent by zero and use

```math
\mathbb E r^t x^{2p}y^{2q}
=\frac{(t+p+q)!(2p)!(2q)!}{2^{p+q}p!q!(p+q)!}.
```

This follows by separating radius and angle. At a vertex in $`B`$
use the same formula with the sign $`(-1)^{p+q}`$ for $`X,Y`$.
The following loops give 8,469 values with minimum 21,280.

```text
for each allowed part, degree 2 to 4, m > 0 owned and sorted type list
    P = multiplier times the m intact K factors
    put degree - m copies of F of this part at the center
    at each owned vertex put the H factors indicated by its type
    for each choice of color multisets for identical factors at each vertex
        expand P times these scaled colored factors
        sum the coefficients times the products of the vertex moments
include the two singleton cases in the same way
```

### Centers of degree at least five

All colors here use the $`R`$ parameters. Insert $`1263-500r_j`$
at each owned vertex $`j`$. Write $`S`$ for this multiplier times
its two $`H`$ factors. Integrating there gives the linear form

```math
\mathbb E_j[K_{ij} S]=
r_i\mathbb E S-\mathbb E(r_j S)-x_i\mathbb E(Y_j S)+y_i\mathbb E(X_j S).
```

For the ten unordered pairs of colors, $`\mathbb E S>0`$. After
division by this number the form belongs to the convex hull of
the four $`F`$ and

```math
D_\pm=r+\tfrac14\pm\tfrac94 y.
```

To check, write the normalized form as $`r+c+kx+\ell y`$. Substitution
in the moment formula above gives, except for pairs 33 and 44,

```math
3|k|\le\tfrac95-c,\qquad
\tfrac{39}{28}|\ell|\le\tfrac{21}{10}+c.
```

These are exactly the conditions for the convex hull of the four
$`F`$. In the two exceptions $`k=0`$, $`1/4<c<9/5`$ and
$`|\ell|\le9/4`$, so adding the two $`D`$ suffices.

At the center we therefore need positive moments of all products of
$`d`$ of these six forms. Use the multiplier $`r-3`$ at degree five,
$`2r-7`$ at degrees six through thirteen, and one thereafter.
For $`5\le d\le31`$ use the [recurrence of Theorem 20](#the-moment-calculation)
with six variables $`s_1,\ldots,s_6`$ and all six forms scaled by
40. Put

```math
T=40\sum s_i,\qquad L=-84(s_1+s_2)+72(s_3+s_4)+10(s_5+s_6),
```

```math
Q=2(26s_1-26s_2)^2+2(56s_3-56s_4+45s_5-45s_6)^2.
```

The least coefficients multiplied by the factorials of their
exponents are as follows.

| Degrees | Polynomial | Minimum |
| :--- | :--- | ---: |
| 5 | $`W-3M`$ | 924647424 |
| 6–13 | $`2W-7M`$ | 438070935552 |
| 14–31 | $`M`$ | 103257840067498446013155917168640 |

For $`d\ge32`$ fix the angle. Each unscaled form becomes
$`f(r)=r+c+t\sqrt r`$, where $`(c,T)`$ with $`|t|\le T`$ is one of
$`(-21/10,2),(9/5,4),(1/4,16/5)`$. These forms are nonnegative
for $`r\ge13`$. On $`0\le r\le13`$ they satisfy

```math
f(r+20)\ge1.9|f(r)|.
```

Indeed for $`u=\sqrt r`$, the difference $`f(r+20)-1.9f(r)`$
is bounded below by the smaller of

```math
20-0.9(u^2+1.8)\pm4(\sqrt{u^2+20}-1.9u).
```

The plus expression is decreasing and the minus expression is
concave, and both are positive at both endpoints. For the sum
$`f(r+20)+1.9f(r)`$ use $`\sqrt{u^2+20}\le4.5+u^2/9`$.
The resulting lower bound

```math
20+2.9c+2.9u^2-T(4.5+u^2/9+1.9u)
```

is a quadratic with positive leading coefficient and negative
discriminant in all three cases.

Since $`1.9^{32}>(11/4)^{20}>\mathrm e^{20}`$, integration with
density $`\mathrm e^{-r}`$ on $`[20,33]`$ more than compensates
for any negative contribution on $`[0,13]`$. This proves positivity
at the remaining centers, finishing the proof. $`\square`$

### Why degree four needs another idea

The local calculation needs only the types and numbers of the edges
at each star. There is a limit to any such extension. Consider
pairing the two parts of a 4-regular bipartite graph by a perfect
matching and keeping the matched factors intact. One expansion for
the other edges, with a multiplier on each pair giving a strictly
positive moment for all choices of the six colors there, is
impossible.

Indeed the same calculation would work on two vertices joined by
four parallel edges, one of them in the matching. But the comparison
polynomial is $`(y_1-y_2)^4`$. It has no squarefree term, even though
the underlying single comparison is easy to satisfy. The sign
calculation would have to use some more information about how
the pairs are joined.

## Choosing pairs in a forest

**Theorem 27.** Order the vertices of a graph with at most three
earlier neighbors each. Let $`S`$ consist of the vertices with
two or three earlier neighbors. Suppose that for every nonempty
$`T\subseteq S`$,

```math
|N(T)\setminus T|\ge |T|+1. \tag{12}
```

Then $`P_G`$ has a nonzero squarefree coefficient. For example, start
with any forest and add an independent set of vertices, each joined
to two or three vertices of the forest. It suffices that any $`k>0`$
of the new vertices together see at least $`k+1`$ old vertices.

### Selecting the edges

Condition (12) is equivalent to being able to choose two incident
edges at each member of $`S`$, all the edges distinct and together
forming a forest. Necessity follows by counting the edges chosen
at $`T`$ on the vertex set $`T\cup N(T)`$.

For sufficiency make two requests per member of $`S`$, each offering
the binary incidence vectors of all edges at that vertex. We use the
[independent representatives argument][digits]. For a set of
requests coming from vertices $`T`$, consider the graph of all edges
offered. In each nontrivial component let $`T'`$ be the members of
$`T`$ it contains. There are at least $`2|T'|+1`$ vertices there by
(12). The incidence vectors of a spanning tree are independent by
leaf deletion, so the rank is at least $`2|T'|`$. Summing gives
at least the number of requests. Independent representatives give
the desired forest, since a cycle has dependent vectors.

Orient the chosen edges toward the vertices that requested them.
This is the unique orientation of these edges with even indegrees.
Indeed the set of edges on which two such orientations differ has
even degrees, hence is empty in a forest.

### Using the orientation

Take $`\alpha_i`$ to be the number of earlier neighbors of $`i`$.
The monomial $`z^\alpha`$ has coefficient $`\pm1`$ in $`D_G`$ by
taking leading powers in reverse order. Set $`U`$ equal to its odd
positions. In the [parity test][shift] use just the chosen edges.
Their unique even orientation has indegree vector
$`2\mathbf1_S=\alpha-\mathbf1_U`$, so the test gives one. This
proves the theorem. $`\square`$

In particular, the pairs we choose need not point to earlier
neighbors. More generally any monomial of odd coefficient in $`D_G`$
with exponents at most three will do, taking $`S`$ to be the positions
with exponents two or three.

### Starting with a graph already treated

There is a version with no bound on the density of an initial graph
$`H`$. Suppose $`D_H(w)\ne0`$ in the [ring of Theorem 24][cone].
Add a set $`B`$ of vertices in order with at most three earlier
neighbors each, counting all vertices of $`H`$ as earlier. Let
$`S\subseteq B`$ be the new vertices having at least two earlier
neighbors. Require (12) for $`S`$ after contracting $`H`$ to one
vertex, ignoring loops and parallel copies. Then $`D_G(w)\ne0`$
in the same test for the whole graph.

Choose the pairs after contraction and lift their edges back to
$`G`$, choosing one original per edge. Let $`F`$ be the resulting
forest. Keep only the old edge variables and those of $`F`$. Take
the coefficient of the product of all the latter variables and
of the $`w_i`$ at the odd positions of the earlier-neighbor counts
on $`B`$. Use the squarefree basis in the $`w_i`$.

In a contributing term each edge variable of $`F`$ comes from
exactly one endpoint, which we call its head. At a vertex in $`B`$
the variables always come in pairs, from the square relation.
After contraction the indegree of the contracted vertex is even
too, since there are $`2|S|`$ edges. So the orientation must be the
one chosen above. No edge of $`F`$ supplies a variable at an old
vertex.

Consequently on $`B`$ the original exponents have to be exactly
the earlier-neighbor counts. Indeed they have the prescribed parity
and acquire two units precisely on $`S`$. In reverse order these
are the leading powers, so the coefficient left on the old vertices
is exactly $`D_H(w)`$ with its old square relations. This proves
the extension.

### Adding just one vertex

For a single new vertex $`v`$ with two or three neighbors in $`H`$,
contraction cannot work. Here is a different sufficient condition.
Write $`P=D_H(w)`$ in the old ring. It suffices that

```math
\ell_i P\ne0\quad\text{for some }i\in N(v),\qquad
\ell_i=\sum_{e\in E(H):\,e\ni i}x_e.
```

Write $`x_i`$ for the new edge to $`i`$ and
$`q_v=\sum_{\{i,j\}\subseteq N(v)}x_ix_j`$. Let a prime mean
reducing a polynomial on the old vertices by the new square
relations $`w_i^2=q_i+x_i\ell_i`$ at the neighbors, with the old
$`q_i`$ as in Theorem 18. Take the coefficient of $`w_v`$ for
degree three, or its constant coefficient for degree two. It is

```math
\left(D_H(w)\sum_{\{i,j\}\subseteq N(v)} w_iw_j\right)'
       +q_v D_H(w)'.
```

Now take the coefficient of $`x_ix_j`$ for any other neighbor
$`j`$. The second summand gives $`P`$. The first gives a multiple
of $`\ell_i\ell_j`$, since those variables enter only through the
new square relations. Multiplying by $`\ell_i`$ kills this multiple
and leaves $`\ell_i P`$, as required.

This suggests a smaller obstruction to study. In a vertex-minimal
3-degenerate graph failing this ring test, deleting **any** vertex
of degree two or three must leave a nonzero $`P`$ killed by every
$`\ell_i`$ at its neighbors.

## A second bit with mixed edge gaps

**Theorem 28.** Let $`G`$ be bipartite with positive integer gaps in
some common unit and arbitrary real offsets. In each component of the
odd-gap edges, including isolated vertices, require at least one of
the following.

1. Some vertex gap in the component is odd.
2. All vertex gaps in the component are two modulo four, and each
   vertex there has at most one incident edge in $`G`$ with gap two
   modulo four.

Then List 1-2 holds. In particular gaps divisible by four can occur
on any edges, with no restriction on their values or number.

Use [Theorem 11][split] with the parity of the floor of a total.
A component of the first kind has no defect at a minimum. Indeed,
move any defect along an odd-gap path to a vertex with odd gap and
switch its vertex label. Thus in the resulting problem with choices
on just one side $`C`$, every vertex gap on that side is two modulo
four. Every remaining edge gap is even. Dividing the totals by two
leaves all vertex gaps on $`C`$ odd, with at most one odd edge gap
at each member of $`C`$. The next argument solves precisely this
problem, including the extra requirement.

### Spending even edges on the opposite bit

In the [one-sided problem][split] on $`J`$ with parts $`C,N`$, suppose
all vertex gaps at $`C`$ are odd. The vertex labels at $`N`$ are fixed.
Choose the odd-gap edge labels first. At $`N`$ the bits of the totals
are now fixed, since changing an even-gap edge label preserves the
parity of the floor. At $`C`$ we may still choose either bit.

At $`v\in C`$ let $`e_i,o_i`$ count its even-gap and odd-gap edges,
respectively, to neighbors of bit $`i`$. We seek a bit $`i`$ for which

```math
k_v=e_i+o_i\le e_{1-i}. \tag{13}
```

Indeed choose that bit by the vertex label. Keep the $`k_v`$
comparisons there between equal bits. Select $`k_v`$ even-gap edges
at $`v`$ to neighbors of the opposite bit. Set every unselected
even-gap edge high. Provided this leaves a higher label somewhere
in each group, we are done by the [positive coefficient
argument][possible]. To recall why, orient all comparisons from
$`C`$ to $`N`$. Every selected variable occurs positively in every
comparison in its group. Each use outside its group has negative
sign and goes to a group of the opposite bit. These moves balance
between the bits since each group supplies exactly as many
variables as comparisons. Thus all terms in the squarefree
coefficient have positive sign and there is at least one term.

For Theorem 28 set **all odd-gap edges high**. Each vertex of $`C`$
has $`o_0+o_1\le1`$, so (13) always has a solution. Otherwise adding
the two strict reverse inequalities would give $`o_0+o_1\ge2`$.
If there is no odd-gap edge at $`v`$, we leave at least half its
edges high. At an isolated vertex use its higher label. This proves
the theorem. $`\square`$

### Two odd gaps in a group

Here is a further case of the one-sided argument. Allow up to two
odd-gap edges per vertex of $`C`$. If there is one, require at least
two even-gap edges there. If there are two, require an even number
of even-gap edges, at least four.

Give bit zero to every vertex of $`N`$ incident with any odd-gap
edge. This can be done independently at those vertices, by changing
one incident label if necessary. Now $`o_1=0`$. If $`e_1\le e_0`$,
choose bit one at $`v`$. Otherwise $`e_1-e_0\ge o_0`$, since this
difference is even when $`o_0=2`$. Choose bit zero. In either case
(13) holds. Whenever $`o_0>0`$ the number of even-gap edges exceeds
$`o_0`$, so

```math
2k_v\le e_0+e_1+o_0<2(e_0+e_1).
```

This leaves at least one even-gap edge high, whatever happened
in prescribing the bits at $`N`$. Groups with no odd-gap edges work
as before.

## An exact parity criterion for a universal vertex

By a *cone* over $`H`$ we mean the graph $`G`$ obtained by adding
one vertex $`h`$ adjacent to every vertex of $`H`$.

**Theorem 29.** For a cone the following are equivalent.

1. $`D_G(w)`$ is nonzero in the [ring of Theorem 24][cone].
2. $`D_H`$ has a monomial with odd coefficient and all exponents
   at most two.

These conditions imply List 1-2 for arbitrary real lists. In
particular we can take **any graph whose 3-core has only cubic
components other than $`K_4`$** as the base $`H`$. We may also start
with any graph passing test 1 and attach any number of cones
satisfying 2, identifying the new apex each time with any one
existing vertex.

The proof uses two kinds of independence. A subdivision of $`K_4`$
with one additional path will give four independent edge variables
after all the incident sums are set to zero. This will give
independence of the products of the squares of the differences
$`w_i+w_h`$.

### Joining graphs at one vertex

In the ring test we may also specify a vertex $`v`$ and try a
second calculation, setting $`w_v=0`$ and **omitting** its square
relation. All edges at $`v`$ still enter the square relations at
their other ends. Call this the test at $`v`$.

Suppose $`A,B`$ meet just at $`v`$ and both pass the ordinary ring
test. If $`B`$ passes the test at $`v`$ as well, then $`A\cup B`$
passes the ordinary test. If both pass the test at $`v`$, their
union does too, by taking a product in disjoint variables.

To see the first assertion, use $`u_i=w_i+w_v`$ for $`i\ne v`$,
keeping $`w_v`$. Write $`q_A,q_B`$ for the sums of pairs of incident
edges at $`v`$ taken in $`A,B`$ separately. In either graph write
$`q_i`$ for the pair sum at $`i\ne v`$. The graph polynomials in
the new coordinates involve only the $`u_i`$. Reduce them with
$`u_i^2=q_i+t`$ for a common parameter $`t`$ with $`t^2=0`$. Write
the resulting expressions as

```math
A_0+tA_1,\qquad B_0+tB_1.
```

The tests at $`v`$ use $`t=0`$. The separate ordinary tests use
$`q_A,q_B`$ respectively. In the union use the product with
$`t=q_A+q_B+\ell_A\ell_B`$, where $`\ell_A,\ell_B`$ are the sums
of the incident edges at $`v`$ on the two sides.

Count both edge variables and $`u_i`$ with degree one. Keep the
part of degrees $`|E(A)|,|E(B)|`$ in the two groups of variables.
Since $`A_1,B_1`$ are each two degrees short in their own group,
this part is

```math
(A_0+q_A A_1)B_0+A_0(q_B B_1).
```

On the $`B`$ variables take a binary linear functional giving one
on $`B_0`$ and zero on $`q_B B_1`$. It exists because $`B_0`$ and
$`B_0+q_B B_1`$ are both nonzero. We obtain the ordinary test on
$`A`$, proving the assertion.

### What needs to survive on the base

For the cone, use $`v=h`$ in this change of coordinates. The
polynomial becomes

```math
\left(\prod_{i\in V(H)}u_i\right)D_H(u).
```

Every $`u_i^4`$ vanishes, so condition 2 is necessary. We show
that under condition 2 the cone passes both the ordinary test and
the test at $`h`$. By the joining argument we can work with one
connected component of $`H`$ at a time. For a 2-degenerate
component [Theorem 24][cone] already proves both assertions, by
showing that $`F+qJ`$ and $`F`$ there are nonzero.

Suppose then that $`H`$ is connected and contains a subgraph of
minimum degree at least three. It cannot contain $`K_4`$, since the
Vandermonde determinant on four vertices vanishes modulo the cubes
of the variables. Write $`V=V(H)`$ and $`n=|V|`$. Use the notation
of Theorem 24. Thus $`t_i`$ is the edge from $`h`$ to $`i`$,
$`\ell_i,q_i`$ use the edges of $`H`$ alone, and

```math
r_i=q_i+t_i\ell_i,\qquad q=e_2(t).
```

We will prove

```math
\prod_{i\in V} r_i\ne 0,\qquad
\prod_{i\in V}(r_i+q)\ne 0. \tag{14}
```

In either test these are the products of all the $`u_i^2`$.
Since the squares themselves square to zero, all their subproducts
are independent, by multiplying a homogeneous relation by the
product for the complement of a chosen term. The squarefree
$`u`$-monomials already form a basis over the edge ring. Thus all
monomials in the $`u_i`$ of exponents at most three are independent
over $`\mathbb F_2`$. This will prove sufficiency.

### Four variables on cycles

Set all $`\ell_i`$ to zero, writing $`\bar q_i`$ for the resulting
quadratics. We claim that there are three distinct vertices
$`i,j,k`$ with

```math
\bar q_i\bar q_j+\bar q_i\bar q_k+\bar q_j\bar q_k\ne0. \tag{15}
```

We can prove this by giving the edges linear forms in four
square-zero variables $`X,Y,Z,W`$, with sum zero at every vertex.
Unused edges get zero. In particular a variable can be added on
all edges of any cycle. At a vertex with three edge values
$`a,b,a+b`$ and all other values zero, the quadratic is $`ab`$.

Take a connected subgraph $`L`$ of minimum degree at least three.
If it has a cut vertex, take two end blocks. Each contains a
subdivision of $`K_4`$. If it has no cut vertex, $`L`$ itself
contains such a subdivision.

Here is the elementary fact used in both cases. A 2-connected
graph with an edge $`ab`$ and all vertices outside $`a,b`$ of
degree at least three contains a subdivision of $`K_4`$. If it
has a separating pair, take a component of the deletion avoiding
both $`a,b`$, possible since they are adjacent. Restore the pair
and join it by an edge. This smaller graph is still 2-connected,
since excursions outside it can be replaced by that edge. Induct,
using the pair as the new $`a,b`$. An added edge can be replaced
by a path through another component. Otherwise the graph is
3-connected, since a triangle cannot meet the degree requirement.
Take a cycle avoiding one vertex and use three paths from that
vertex to the cycle, disjoint except at their start, by Menger's
theorem. This gives the subdivision. An end block of $`L`$ cannot
be a bridge and we take its specified edge through its attachment.

In the case of two end blocks, take three internally disjoint
paths between two branch vertices in each subdivision, avoiding
the attachment as an endpoint. On the first three paths use
$`X,Y,X+Y`$, and on the other three use $`Z,W,Z+W`$. Only the
two endpoint pairs have nonzero quadratics, respectively $`XY`$
and $`ZW`$. Even at a shared attachment there is no cross term
since each sum there is zero. Take one endpoint from each pair
and any vertex outside both pairs. This gives (15).

Now suppose $`L`$ is 2-connected. In the subdivision some branch
path $`ab`$ has an internal vertex $`i`$ since $`K_4`$ is absent.
There is an extra path from $`i`$ to another vertex $`y`$ of the
subdivision with no internal vertex on it. Indeed take a third
edge at $`i`$ and use connectivity after deleting $`i`$. Choose
$`j`$ from $`a,b`$ and $`k`$ from the other two branch vertices
so that the branch path $`jk`$, including its ends, misses $`y`$.
At least one of these four paths works.

On the triangle of branch paths avoiding $`k`$ put $`X,Y,Z`$ in
order, with $`X`$ on $`ab`$. On each branch path going to $`k`$
put the sum of the two values at its other end. Add $`W`$ along
the extra path and along a simple return path in the subdivision.
Now $`\bar q_i=XW`$, and $`\bar q_k`$ modulo $`W`$ is
$`XY+XZ+YZ`$. So their product is $`XYZW`$. The product
$`\bar q_i\bar q_j`$ vanishes since one edge at $`j`$ carries $`X`$
or $`X+W`$. Also $`\bar q_j\bar q_k=0`$, since both quadratics
have the common factor carried along $`jk`$. This proves (15).

### Recovering the two products

Use $`i,j,k`$ from (15), with $`\bar q_i\ne0`$ after renaming.
Complete the independent $`\ell_s`$ for $`s\ne i`$ to a linear
basis of the internal edge variables. As in Theorem 24 this
change of variables preserves the square-zero ring. Write
$`t_S,\ell_S`$ for products indexed by $`S`$.

In the first product of (14) the coefficient of
$`t_{V\setminus\{i\}}`$ is $`\ell_{V\setminus\{i\}}q_i`$, nonzero
by the choice of $`i`$. For the second product expand as

```math
\prod_s r_s + q\sum_l\prod_{s\ne l} r_s.
```

Again take the coefficient of $`t_{V\setminus\{i\}}`$. In it take
the coefficient of exactly $`\ell_{V\setminus\{i,j,k\}}`$ in the
first $`n-1`$ basis variables. The first product has too many such
variables. In the second term we must take $`t_j t_k`$ from $`q`$.
The omitted index $`l`$ can be any of $`i,j,k`$, leaving the other
two to supply their quadratics modulo the incident sums. This
gives exactly (15), proving (14) and the equivalence.

### Cubic components of the core

In a connected cubic graph other than $`K_4`$ take a theta with
as few vertices as possible. One exists by the subdivision
argument above. It is induced. A chord of one path shortens it,
and an edge between interiors of different paths gives a
subdivision of $`K_4`$. Deleting the interior of any subdivided
branch path would give a smaller theta, and there must be such
a path.

Direct two paths of the theta one way and the third back. Order
the remaining vertices by increasing distance from the theta,
putting the theta first, and direct every remaining edge toward
the earlier end. Every vertex has an outgoing edge, so every
indegree is at most two. Another orientation with these indegrees
is obtained by reversing a balanced set of directed edges. Such
a set splits into directed cycles, so it lies in the theta. The
only choices are the empty set and either of its two directed
cycles. Thus the coefficient is odd.

Use these monomials on the core and take leading powers at the
vertices deleted on the way to the core, in deletion order.
Each leading power is at most two and preserves oddness. This
proves the stated special case. $`\square`$

## A universal vertex over a 4-regular graph

Let $`H`$ be connected and 4-regular on $`n`$ vertices. Write
$`\epsilon`$ for the parity of **half** the number of Eulerian
orientations. These have indegree two everywhere and occur in
reversal pairs. For distinct $`i,j`$ let $`B_{ij}`$ be the parity
of the number of orientations having indegree zero at $`i`$,
four at $`j`$ and two elsewhere. Put $`B_{ii}=0`$. Reversal
makes $`B`$ symmetric.

**Theorem 63.** If $`\epsilon=1`$ or $`B\ne0`$, the cone over
$`H`$ has a nonzero squarefree coefficient. The minimum valuation
at two among such coefficients is exactly $`n+1`$.

The test of Theorem 29 always fails here. The only chance for
exponents at most two on $`H`$ is the Eulerian count, which is
even. We will divide by one more factor of two and use quadratic
forms on the cycle space to distinguish the surviving terms.

For instance $`K_{4,4}`$ has 90 Eulerian orientations. In a
four-by-four matrix of zeros and ones with all row and column
sums two, choose the first row in six ways. According as the
second row is complementary, meets it once or agrees, the last
two rows have six, two or one completions. This gives
$`6(6+4\cdot2+1)`$. There are arbitrarily large examples. Take
two disjoint bases with $`\epsilon=1`$, delete one edge of each
and match the two pairs of ends across. In an Eulerian orientation
the two new edges point opposite ways across the cut. For either
choice each side has half its former count, since restoring its
deleted edge forces the direction. Thus $`\epsilon`$ stays one.

### The first possible valuation

Let $`s_i`$ be the sum of the slots at $`i`$, including its vertex
variable, and $`h`$ the analogous sum at the apex. Put
$`w_i=s_i-h`$. Up to sign the polynomial to be tested is

```math
\left(\prod_i w_i\right)D_H(w).
```

Work first over the integers with the square of every slot zero.
The power $`w_i^a`$ gives $`a!`$ times the elementary symmetric
polynomial on its signed slots. The exponents are one plus the
indegrees on $`H`$, hence between one and five with sum $`3n`$.
For exponents one through five the valuations of the factorials
are $`0,1,1,3,3`$. Thus the least possible total is $`n`$, only
for all threes. The only way to get $`n+1`$ is to replace two
threes by one and five. Indeed the excess is twice the number
of fours and fives minus the number of ones, and the number
of ones is at most the number of fours and fives.

The coefficient at all threes is even. Its half has parity
$`\epsilon`$, since reversal preserves the sign on $`2n`$ edges.
Divide the full polynomial in the slots by $`2^{n+1}`$ and work
modulo two. Every surviving exponent is odd. For a list $`X`$ of
variables with square zero,
$`e_{2k+1}(X)=e_1(X)e_{2k}(X)`$ in characteristic two. Hence
we can factor out $`\prod_i w_i`$. The remaining factor can be
evaluated with $`w_i=0`$ for every $`i`$. Indeed these forms
together with $`h`$ may replace the vertex variables in a linear
basis, and in characteristic two this preserves the square
relations. Multiplication by $`\prod_i w_i`$ is injective on the
ring in the remaining variables.

There is a caution about the [set $`W`$][parity]. Can we always
attain the minimum valuation with an **odd** ordinary graph
polynomial coefficient? On the cone over $`K_{4,4}`$ we have
$`B=0`$. With both exceptions in one part there are six
completions, choosing two of the four opposite vertices for
one of the remaining rows. With exceptions in different parts
the remaining three-by-three matrix is a permutation matrix
or its complement. Again there are six. Thus in the difference
coordinates only the all-threes term attains the minimum.
In the original vertex coordinates the minimum remains nine.
Use the divided monomials $`z^\alpha/\alpha!`$ as in the
[binary calculation][parity]. Expanding each divided cube of
a difference transfers zero, one, two or three units to the
apex. Their multinomial coefficient is odd just when there is
no binary carry. There are nine choices of location for each
of the two bits, giving 81 vectors. Each has total binary digit
sum 16, so its factorial has valuation $`24-16=8`$. Every
ordinary coefficient at this minimum is therefore even.

### The quadratic forms

For a quadratic $`q`$ in this ring let $`\Gamma(q)`$ be the
sum of products of unordered pairs of its distinct monomials.
Then $`\Gamma(q+q')=\Gamma(q)+qq'+\Gamma(q')`$ and
$`\Gamma(uv)=0`$ for linear forms $`u,v`$. For the latter,
on four distinct variables each assignment of two to $`u`$
and two to $`v`$ occurs twice. Thus $`\Gamma`$ commutes with
linear substitutions. We have $`\Gamma(e_2(X))=e_4(X)`$
since four objects have three pairings.

Use $`X_i`$ for the internal edge variables incident to $`i`$
and $`a_i`$ for its edge to the apex. Write

```math
\ell_i=e_1(X_i),\quad q_i=e_2(X_i),\quad
b_i=a_i+h,\quad c_i=\ell_i+h,\quad
p_i=q_i+b_i c_i,\quad A=e_2(b)+n h\sum_i b_i.
```

The pair sum on the slots of $`w_i`$, after setting all
$`w_i=0`$, is $`p_i+A`$. Indeed the pair sum on the slots of
$`s_i`$ becomes $`q_i+a_i\ell_i+h(a_i+\ell_i)`$. At the apex
it becomes $`e_2(a)+h\sum a_i=A`$. Their cross term is
$`s_i h=h^2=0`$ and the common slot cancels.

Write $`p_S=\prod_{i\in S}p_i`$, likewise for other families,
and use a bar for complement in $`V=V(H)`$. Put

```math
P(p)=\epsilon p_V+\sum_{i\ne j} B_{ij}
             \Gamma(p_j)p_{\overline{\{i,j\}}}.
```

By the valuation calculation we must prove $`P(p+A)\ne0`$,
adding the same quadratic to every entry. Put
$`d_i=\epsilon+\sum_j B_{ij}`$. Expansion gives

```math
\begin{aligned}
P(p+A)&=P(p)+A J(p),\\ {}
J(p)&=\sum_i d_i p_{\overline{\{i\}}}
 +\sum_{i,j,k\ \mathrm{distinct}} B_{ij}
       \Gamma(p_j)p_{\overline{\{i,j,k\}}}.
\end{aligned}
```

Indeed $`A^2=0`$ and all terms involving $`\Gamma(A)`$ cancel
on interchanging $`i,j`$.

### Relations on the cycle space

Write $`Q_i`$ for $`q_i`$ with all the $`\ell_j`$ set to zero.
These are alternating forms on the binary cycle space, the edge
vectors with even degree everywhere. The four incident entries
have sum zero, so $`\Gamma(Q_i)=0`$ by the formula for $`e_4`$.
Also $`\sum_i Q_i=0`$. Indeed, on two cycle vectors the value
of $`Q_i`$ is the parity of the number of common edges incident
to $`i`$, by expanding the pair sum and using even degrees.
Thus $`\sum_{i\in S}Q_i`$ counts common edges across the cut
of $`S`$. Two facts follow.

1. This sum vanishes on a cut of size two, since a cycle uses
   both edges or neither.
2. If the sum vanishes, $`S`$ cannot separate two vertices
   joined by three edge-disjoint paths. Use the cycles formed
   by the first and second paths and the first and third.
   Their common path would cross the cut oddly.

Every cut has even size. If some cut has size two, take two
disjoint inclusion-minimal nonempty shores $`L,R`$ of such
cuts, one inside each side. Each has at least five vertices
by simplicity and degree four. Within either shore every two
vertices have four edge-disjoint paths in $`H`$. Indeed a
separating two-edge cut would split the shore. If it crosses
the shore, cut submodularity gives a smaller two-edge shore
by intersection. For nested cuts take the smaller side inside
the shore. Now apply Menger's theorem. If there is no such
cut the same path conclusion holds throughout $`V`$.

Consequently in any relation among at most three distinct
$`Q_i`$ the coefficient of a vertex in $`L\cup R`$ is zero.
In the absence of a two-edge cut this holds for every vertex.
Also $`B_{ij}=1`$ requires four edge-disjoint paths, by
counting the net flow across any separating cut.

### Comparing coefficients

Suppose $`P(p+A)=0`$. The only relation among the $`\ell_i`$
is their sum. Hence the $`c_i`$ are independent for odd $`n`$,
and have just the sum relation for even $`n`$. Extend a basis
of their span to a basis in the internal edges and $`h`$. We
can read coefficients of products of the $`b_i`$ in this basis.
If every term contains at least $`k`$ factors from the span of
the $`c_i`$, its part with exactly $`k`$ of them uses the other
factors modulo that span. We may then also set $`h=0`$ in
these other factors, leaving the cycle space.

Take the coefficient of $`b_V`$ and keep just $`n-2`$ factors
from that span. Only $`e_2(b)J(p)`$ contributes. Indeed each
$`b_i`$ in $`p_i`$ or $`\Gamma(p_i)`$ brings $`c_i`$. We obtain

```math
\sum_{s<t} c_{\overline{\{s,t\}}}K_{st}=0,\qquad
K_{st}=d_s Q_t+d_t Q_s+
        \sum_{j\ne s,t}(B_{sj}+B_{tj})Q_j.
```

Here $`s,t`$ supply the pair from $`e_2(b)`$. In the last
sum we used $`\Gamma(p_j)=\Gamma(q_j)+b_j c_j q_j`$.
For odd $`n`$ every $`K_{st}`$ vanishes. For even $`n`$
eliminate any one $`c_u`$ by the sum relation. The coefficient
omitting $`s,t`$ in the remaining basis gives
$`K_{st}+K_{tu}+K_{us}=0`$. This holds in both cases.

Put $`D_{ij}=B_{ij}+d_i+d_j`$ for $`i\ne j`$. The triangle
relation reduces to

```math
(D_{st}+D_{su})Q_s+(D_{ts}+D_{tu})Q_t+
(D_{us}+D_{ut})Q_u=0.
```

We claim $`B`$ is constant off the diagonal. Without a two-edge
cut the three coefficients vanish, so all $`D_{ij}`$ equal a
constant $`a`$. Summing $`B_{ij}=a+d_i+d_j`$ over $`j\ne i`$
shows that all $`d_i`$ agree for even $`n`$. For odd $`n`$
use $`K_{st}=0`$. Substituting and using $`\sum Q_i=0`$ gives
$`d_s Q_s+d_t Q_t=0`$, so all $`d_i=0`$.

With a two-edge cut we still have $`D_{ij}=a`$ whenever
either end is in $`L\cup R`$, by the same triangle relation
and symmetry. Since $`B`$ is zero across each of the two cuts,
$`d`$ is constant outside $`L`$ and constant outside $`R`$.
If there is a vertex outside both, these constants coincide.
Then $`a=0`$, the rows indexed by either shore vanish and every
$`d_i=\epsilon`$. A remaining $`B_{tu}=1`$ would force
$`Q_t=Q_u`$ by a triangle through $`L`$. There can be no
second such entry $`B_{tv}=1`$ in the row, since the relation
$`Q_t+Q_u=0`$ would separate $`t,v`$. This contradicts the
even row sum.

If $`L,R`$ partition $`V`$, write $`d_L,d_R`$ for the two values.
Then $`a=d_L+d_R`$ and $`B`$ equals $`a`$ within each shore
off the diagonal. Taking row sums gives $`a=na`$, settling
even $`n`$. For odd $`n`$ use $`K_{st}=0`$ across the two
shores. Since the $`Q_i`$ sum to zero on each shore, we get
$`(d_R+a)Q_s+(d_L+a)Q_t=0`$, again forcing $`a=0`$.

### The constant case

Let $`B_{ij}=\beta`$ off the diagonal and
$`d=\epsilon+(n-1)\beta`$. In $`J`$ the triple sum cancels
by interchanging $`i,k`$. For odd $`n`$ we already have $`d=0`$
by $`K_{st}=0`$ and the existence of independent pairs of
$`Q_i`$. For even $`n`$ suppose $`d=1`$. Take the coefficient of
$`b_{\overline{\{s\}}}`$ and keep $`n-3`$ factors from the
span of the $`c_i`$, using the basis omitting $`s`$ there.
For the product missing $`t,u`$ in this basis we get

```math
Q_s Q_t+Q_s Q_u+Q_t Q_u=0.
```

Indeed $`A`$ must supply $`b_t b_u`$ and the missing index in
the first sum of $`J`$ is any of $`s,t,u`$.

Some triple violates this equation. Choose three vertices
whose deletion leaves a connected graph, by successively
removing leaves of a spanning tree. If they induce at most
two edges, prescribe arbitrary even incident vectors there,
up to complementing all four entries independently at each
vertex. The complements allow agreement on the shared edges
since these form a forest. Any consistent prescription extends
to a cycle vector, since the remaining graph is connected
and has an even number of parities to correct. Each local
form is unchanged by complementation in either argument.
On the even vectors modulo complements it is a nonzero
alternating form on two dimensions. Thus the three products
are distinct basis monomials in six variables. If the triple
is a triangle, make the same prescriptions with the parity
of disagreements around the triangle zero. This costs just
one linear equation. The sum of the three products cannot
vanish on a hyperplane. Indeed multiplying it by any nonzero
linear form gives a nonzero result, as its six possible
degree-five monomials are distinct.

We are left with $`J=0`$ and $`P(p)=0`$. For odd $`n`$
we have $`\epsilon=0`$, so $`\beta=1`$ by hypothesis. Take
$`b_{\overline{\{s\}}}`$ and keep exactly $`n-1`$ factors
from the span of the $`c_i`$. The remaining coefficient is
$`\sum_{j\ne s}Q_j=Q_s`$, nonzero for some $`s`$.
For even $`n`$ we have $`\epsilon=\beta=1`$. Take
$`b_{\overline{\{s,t\}}}`$ and keep $`n-2`$ such factors.
The remaining coefficient multiplying
$`c_{\overline{\{s,t\}}}`$ is

```math
Q_s Q_t+\Gamma(Q_s)+\Gamma(Q_t)
+(Q_s+Q_t)\sum_{j\ne s,t}Q_j=Q_s Q_t.
```

Some pair has nonzero product by the triple argument. Its
$`c`$-product is nonzero by independence. Both contradictions
prove the theorem. $`\square`$

### Two odd indegrees

The method also reaches the next valuation. Keep $`H`$ connected
and 4-regular. Suppose some seven of the $`Q_i`$ have nonzero
product. For instance this holds if deleting seven vertices
that induce a forest leaves a connected graph, by the same
prescription argument as for three vertices.

**Theorem 64.** Under the seven-vertex hypothesis, suppose an
odd number of orientations of $`H`$ realize some specified
indegrees with no zero and just two odd entries. Then the cone
has a nonzero squarefree coefficient of valuation at most
$`n+2`$.

If Theorem 63 does not apply, every squarefree coefficient
is divisible by $`2^{n+2}`$. For any indegree vector $`a`$ on
$`H`$ we have the exact formula

```math
v_2\left(\prod_i(a_i+1)!\right)
=n+\#\{i:a_i=0\}+\#\{i:a_i\text{ odd}\}.
```

Indeed for each $`a_i`$ between zero and four the valuation is
$`a_i-1`$ plus the two indicators. This time divide by
$`2^{n+2}`$ and take the coefficient of
$`\prod_{i\notin U}w_i`$ modulo two, where $`U`$ is the given
pair of odd positions. Every odd exponent of $`w_i`$ forces
a factor $`w_i`$, as before. Thus only vectors with the two
specified odd indegrees and no zero can contribute. Removing
the forced linear factors leaves indices two everywhere except
for a single four. More explicitly, let $`r_i=p_i+A`$.
The coefficient is

```math
\sum_j \rho_j\Gamma(r_j)r_{\overline{\{j\}}},
```

where $`\rho_j`$ is the parity for the indegrees
$`2\mathbf1-\mathbf1_U+2\mathbf e_j`$. These are all possible
vectors since they sum to $`2n`$. By hypothesis $`\rho\ne0`$.

Suppose the displayed expression vanishes. Set $`h=0`$, so
$`A=e_2(b)`$, $`\Gamma(A)=e_4(b)`$ and
$`A\Gamma(A)=e_6(b)`$. First suppose $`\rho`$ is nonconstant.
The terms using the most $`b`$ variables from $`A`$ and
$`\Gamma(A)`$ are

```math
e_6(b)\sum_{i<j}(\rho_i+\rho_j)p_{\overline{\{i,j\}}}.
```

For a set $`S`$ of seven vertices, fix $`s\in S`$. Take the
coefficient of $`b_{\overline{\{s\}}}`$, keeping just the
product $`\ell_{\bar S}`$ in the basis omitting $`\ell_s`$.
Every other term uses too many $`\ell`$ factors. As the six
indices from $`e_6`$ must be $`S\setminus\{s\}`$, we get

```math
\sum_{\{i,j\}\subset S}(\rho_i+\rho_j) Q_{S\setminus\{i,j\}}=0.
```

Choose $`u,v`$ with $`\rho_u\ne\rho_v`$ and use
$`S=\{u,v\}\cup T`$. The left side factors as

```math
\prod_{j\in T}(Q_j+Q_{f(j)}),
\qquad
f(j)\in\{u,v\},\qquad \rho_{f(j)}=\rho_j.
```

Indeed each nonzero summand omits one index of each type,
since the quadratics square to zero. Thus any five elements
of the span of these differences have zero product. All the
$`Q_i`$ lie in this span plus the span of $`Q_u,Q_v`$, so any
seven have zero product, a contradiction.

If $`\rho`$ is constant it is all ones. The terms in $`e_6(b)`$
cancel, leaving as highest terms in the common shift

```math
e_4(b)\sum_j p_{\overline{\{j\}}}.
```

The same extraction with a set $`S`$ of five vertices gives
$`\sum_{j\in S}Q_{S\setminus\{j\}}=0`$. Fix $`u\in S`$. This is
the product of $`Q_j+Q_u`$ over the other four vertices. Now
even a product of five $`Q_i`$ must vanish. This finishes the
proof. $`\square`$

For an example beyond Theorem 63, start with a triangle
$`a_1,a_2,a_3`$, an independent triple $`b_1,b_2,b_3`$ and an
edge $`xy`$. Join $`b_i`$ to $`x,y`$ and both triangle vertices
other than $`a_i`$. The Eulerian count is 96 and the counts
defining $`B`$ are all in $`\{4,6,8,10\}`$. But there are 13
orientations with indegrees one at $`a_1,x`$, four at $`a_2`$
and two elsewhere. These small counts can be checked by starting
with one copy of the zero vector and replacing each vector by
two copies, incrementing a different endpoint on each copy,
for each of the 16 edges.

To get the seven vertices, take this graph and four copies of
$`K_{4,4}`$. Delete one edge in each, call its ends left and
right, and join each right end to the next left end cyclically.
In any orientation balanced in total on each piece the links
must follow one of the two cyclic directions. The counts for
prescriptions in the first piece with balance elsewhere are
therefore multiplied by $`45^4`$. The same argument shows
$`B=0`$ for exceptions within any piece. Exceptions in different
pieces are impossible by the two-edge cut. Finally in each
bipartite piece we may delete two vertices on the same side
away from the ends of the link edges, leaving it connected.
Any seven of these eight vertices work.

## Extending a rooted forest certificate

For a graph $`H`$ write $`L_{ij}=z_i+z_j`$. A *rooted forest
certificate* consists of a spanning forest $`F`$ in $`H`$ and a set
$`R`$ containing one root of each tree, including each isolated
vertex, such that

```math
Q=\prod_{i\notin R}z_i\prod_{ij\in E(H)\setminus F} L_{ij},
\qquad \langle D_H,Q\rangle\ne0.
```

This is condition 2 of [Theorem 4][core]. A matching is allowed
as the edge set of $`F`$.

**Theorem 30.** Suppose $`H`$ has such a certificate. Add a vertex
$`v`$ with neighborhood $`N`$ to obtain $`G`$.

1. If $`N`$ meets each tree of $`F`$ at most once in each of its
   two color classes, then $`G`$ has a rooted forest certificate.
2. We may allow one exceptional tree meeting $`N`$ in at most
   three vertices, in any positions. Then $`P_G`$ has a nonzero
   squarefree coefficient.

In particular, part 1 allows arbitrary $`N`$ when $`F`$ is a
matching. For instance we can start with a disjoint union of
cliques, by the [clique calculation](#cliques), and then join a
new vertex to any subsets of those cliques. By Theorem 4 we may
follow this by arbitrary additions with at most two earlier
neighbors. Part 2 always allows $`|N|\le3`$. These conclusions
hold for arbitrary real lists.

### Prescribing heads on edges

For any graph $`G`$ let $`\mathcal B_G`$ be the real span of the
test products $`Q`$ for all rooted forests, before testing the
pairings. We claim that this space contains

```math
\prod_{ij\in K}z_{h(ij)}
\prod_{ij\in E(G)\setminus K} L_{ij}
```

whenever $`K`$ contains no even cycle and $`h`$ prescribes one
endpoint of each of its edges. The same head may occur many times.

Indeed fix signs on the differences $`M_{ij}=z_i-z_j`$. For a set
$`S`$ of edges put

```math
W_S=\prod_{ij\in S}M_{ij}\prod_{ij\notin S}L_{ij}.
```

First, $`\mathcal B_G`$ is exactly the span of the $`W_S`$ for
forests $`S`$. To see one inclusion, direct a rooted forest away
from its roots. Its product prescribes the heads on those edges.
Expand each prescribed head as $`(L_{ij}\pm M_{ij})/2`$. Conversely
this expansion has a nonzero coefficient on $`W_S`$ for the whole
forest, with all other terms from proper subsets. Induct on size.

Now on an odd cycle orient the differences cyclically. We have

```math
\prod_{\rm cycle}(L_{ij}+M_{ij})
=\prod_{\rm cycle}(L_{ij}-M_{ij}),
```

since each side is a power of two times the product of the vertex
variables of the cycle. Subtract and divide by two. The term with
all differences is present since the cycle is odd. Thus in $`W_S`$
we can replace an odd cycle of differences by terms using fewer
differences. This proves $`W_S\in\mathcal B_G`$ whenever $`S`$ has
no even cycle. Expanding the prescribed heads proves the claim.

More generally, add any ordered set of vertices to $`H`$. Let $`B`$
be all added edges, each having at least one new endpoint. If
$`F\cup B`$ has no even cycle, the enlarged graph has a rooted
forest certificate. Prescribe the old heads on $`F`$ and prescribe
the later endpoint on each new edge, counting $`H`$ first. The
product in the claim is $`Q`$ times the leading powers at the new
vertices, taken in reverse order of addition. Its pairing is the
old nonzero pairing times the factorials of those powers, up to
sign. For part 1 any cycle in $`F\cup B`$ uses $`v`$ and an odd
path between its neighbors in a tree. This proves part 1.

### One exceptional tree

Write $`d=|N|`$. It suffices to realize $`z_v^d Q`$, up to terms
divisible by $`z_v^{d+1}`$, as a linear combination of products
from $`X_G`$ without replacement. The extra terms pair to zero
with $`D_G`$, and the leading power at $`v`$ gives
$`\pm d!\langle D_H,Q\rangle`$.

Keep all old edge forms outside $`F`$. On each ordinary tree $`T`$
with root $`r`$ and $`k`$ neighbors of $`v`$ realize

```math
z_v^k\prod_{i\in T\setminus\{r\}}z_i
```

using the vertex forms of $`T`$, the edge forms of $`T`$ and the
$`k`$ new edge forms there. In particular we have saved the vertex
form at $`v`$.

To verify this by the [span lemma][cuts], take any direction $`a`$.
The vertex forms pay for all powers except that at $`v`$. If
$`a_v\ne0`$, each new edge pays for one unit of that power unless
$`a_i=-a_v`$ at its old end. To pay for the exceptions, count the
root if $`a_r\ne0`$ and the tree edges with $`a_i+a_j\ne0`$. If
there is an exception, that count is at least one by following
the path to the root. If there are two, their connecting path is
odd, so at least one edge on it is counted. If just one edge
in all of $`T`$ is counted, the entries alternate on each side of
it, with a nonzero entry on each side. Thus the root counts too.
This proves the required directional bounds.

On the exceptional tree the only cases left are two or three
neighbors. For two, use $`z_v`$ and $`L_{va}-z_a`$ with one
neighbor $`a`$. If $`a`$ is not the root, replace the old copy of
$`z_a`$ in $`Q`$ along the path to the root by the alternating
sum of the edge forms and the root variable, as in Theorem 4.

For three neighbors, pair them and the root by two edge-disjoint
paths, counting repeated vertices twice and allowing paths of
length zero. Such a pairing is obtained by passing at most one
unpaired end up each edge, pairing the others at each vertex.
Call the pairs $`a,r`$ and $`b,c`$, where $`r`$ is the root. If
the root is a neighbor, pair its two occurrences first. Use

```math
z_v(L_{va}-z_a)(L_{vb}-z_b).
```

Replace the old copy of $`z_a`$, if present, along its path to
$`r`$. Replace the old copy of $`z_b`$ along its path to $`c`$.
The latter replacement needs an extra copy of $`z_c`$. Use
$`L_{vc}`$ for that copy. The error has a factor $`z_v`$ on top
of the three powers just obtained. All slots used are distinct in
each expanded product. This proves part 2. $`\square`$

Part 2 leaves a question for induction. Can we always recover a
**rooted forest** certificate after adding a vertex with three
neighbors? An affirmative answer, including the cases of fewer
neighbors, would suffice for all 3-degenerate graphs.

## Adding four or five neighbors

Return to $`G=H+v`$ with $`N=N_G(v)`$ and $`d=|N|`$. Use an
inclusion-minimal forest $`F`$ giving a rooted forest certificate
on $`H`$, so no proper subforest works with any choice of roots.
Call a tree of $`F`$ ordinary if it meets $`N`$ at most once in
each color class, as in Theorem 30.

**Theorem 46.** Each of the following suffices for a nonzero
squarefree coefficient of $`P_G`$.

1. All trees are ordinary except one meeting $`N`$ in four
   vertices, two of them at odd distance in the tree.
2. All trees are ordinary except one meeting $`N`$ in five
   vertices. Four of them can be paired by two edge-disjoint
   odd paths in the tree.
3. There are two exceptional trees, each meeting $`N`$ in two
   vertices of the same color. Some edge of $`H`$ joins a
   neighbor of $`v`$ in one to a neighbor of $`v`$ in the other.

The cases with one exceptional tree go as far as possible for
the particular form of the test polynomial below. [Theorem 51][four-any]
uses a different polynomial on a hyperplane.

### Keeping the leading power

We may put the root of each tree wherever we like. Moving the
root across an edge gives two products whose **sum** is the
product for the forest with that edge deleted and both ends made
roots. By minimality its pairing is zero. Thus every such move
only changes the sign of the nonzero pairing.

Write $`Q`$ for the rooted product and $`t=z_v`$. As in Theorem 30
look for a polynomial in $`\mathcal P(X_G)`$ of the form

```math
t^d(Q+tR)
```

with $`R`$ independent of $`t`$. Only $`t^dQ`$ contributes to the
pairing with $`D_G`$, so this suffices. We will replace just one
factor $`\ell`$ of $`Q`$ by $`\ell+c t`$ before multiplying by
$`t^d`$.

Apply the [directional degree test][orientation-functions] with
$`b=0`$. Directions zero at $`v`$ work automatically. For the
others normalize to $`a_v=1`$. On each tree $`T`$ with root $`r`$
write

```math
B_T=\#\{ij\in T:a_i+a_j\ne0\},\qquad
D_T=\#\{i\in N\cap T:a_i=-1\}-B_T-\mathbf1_{a_r\ne0}.
```

The degree of $`t^dQ`$ in direction $`a`$ minus the allowed
degree is $`\sum_T D_T-1`$. Indeed the unused old slots are the
tree edges and roots, and a new edge pays for a power of $`t`$
unless its other end has value $`-1`$.

### Three possible values

Put $`p_i=\sigma_i a_i`$ with signs alternating on each tree.
Then $`B_T`$ counts edges with different $`p`$ values. Place a
request for $`p_i=-\sigma_i`$ at each neighbor in the tree, and
one for $`p_r=0`$ at the root. Thus $`D_T`$ is the number of
requests met minus $`B_T+1`$.

In any connected subtree, a group of requests for distinct
values has at most one success plus the number of changes of
$`p`$ in the subtree. Delete the edges with changes to see this.
Groups can use overlapping vertices, provided they use disjoint
edges. In particular $`D_T\le0`$ on ordinary trees since all their
requests are for distinct values.

In cases 1 and 2 choose a nonroot neighbor $`j`$ of the exceptional
tree and replace $`z_j`$ by $`z_j+t`$. The change in degree is
$`\mathbf1_{a_j=0}-\mathbf1_{a_j=-1}`$. So we simply change
the request at $`j`$ to zero. It now suffices to cover the
requests by two groups as above.

- For four neighbors, reserve an odd path between two of them.
  Of the other two take one as root and the other as $`j`$.
  Group the two requests at the root together. The other three
  request three different values.
- For five neighbors, let $`j`$ be the unpaired neighbor. Join
  $`j`$ to the nearer of the two given paths by a shortest route,
  meeting neither path before its end. Group these three requests
  together. Take an endpoint of the other path as root, so its
  extra request completes the other group.

For case 3 let $`ab`$ be the joining edge. Root the trees at
$`a,b`$ and replace $`z_a+z_b`$ by $`z_a+z_b+2t`$. Each of
the two terms $`D_T`$ is at most one. In fact it is at most
$`-a_r`$. If the second neighbor meets its request while the
root misses its nonzero request, the path between them costs
at least one change. This proves the bound for all three root
values. A degree increase is possible only if $`a_a+a_b=0`$,
when the two terms sum to at most zero. If they sum to two,
both root values are $`-1`$ and the replacement saves one degree.
This finishes all cases. $`\square`$

### Limits of the leading power test

Suppose $`t^d(Q+tR)`$ works, now with arbitrary $`R`$. In every
direction with $`a_v=1`$ we must have

```math
\sum_T D_T\le2.
```

Indeed $`Q=(1-t\partial_t)(Q+tR)`$, and this operator raises
directional degree by at most one. Also, for any fixed old
direction, at least one of its two extensions by $`a_v=\pm1`$
must allow the full degree of $`t^dQ`$. Otherwise write
$`z\mapsto z+s a`$ in the old variables. Setting $`t=\pm s`$,
both $`Q(z+s a)\pm sR(z+s a)`$ would have smaller degree in
$`s`$ than $`Q(z+s a)`$, contradicting their sum.

Take $`a`$ zero off a single tree, using alternating signs
throughout the tree. Four neighbors in one color class give
$`D_T\ge3`$ for one choice of signs. Three in each class give
$`D_T\ge2`$ for **both** choices. This rules out six or more
neighbors, and four in just one color class.

For five neighbors we are left with a split of three and two.
Join a source to the three vertices and join the other two to
a sink. Give all edges unit capacity, including the tree edges.
If there are no two edge-disjoint odd paths pairing four of
the neighbors, the maximum flow is at most one. A minimum cut
then gives a choice of $`p_i=\pm1`$ on the tree with at most
one missed neighbor request or change in total. Use the requested
sign of the three vertices on the source side and its opposite
on the sink side. Hence $`D_T\ge5-1-1=3`$, again impossible.

These obstructions apply to this form of lift. They leave open
the use of lower powers of $`t`$ and combinations of old products.

## Two unmatched vertex labels

**Theorem 50.** Suppose $`P_H`$ has a nonzero squarefree coefficient.
Write $`Y`$ for the vertices whose labels occur in that monomial and
$`F`$ for the edges whose labels do **not** occur. Thus
$`|Y|=|F|`$. Suppose the edges of $`F`$ joining $`Y`$ to its complement
contain a matching covering all but at most two vertices of $`Y`$.
Then adding a vertex with **any** neighborhood gives a graph with a
nonzero squarefree coefficient.

In particular the old monomial can use any two vertex labels, with
no restriction on the omitted edges. With three vertex labels it
suffices for one omitted edge to leave $`Y`$. There is no requirement
that $`F`$ be a forest.

### Restricting the directions

Write $`G=H+v`$, $`N=N_G(v)`$, $`d=|N|`$ and $`t=z_v`$. Consider

```math
Q=t^d \prod_{i\in Y}z_i
         \prod_{ij\in E(H)\setminus F}(z_i+z_j).
```

The leading power of $`t`$ in $`D_G`$ shows that
$`\langle D_G,Q\rangle`$ is the old coefficient times $`\pm d!`$.
We only need the restriction of $`Q`$ to

```math
t+\sum_{i\in V(H)}z_i=0
```

to be in the span of the corresponding restrictions of products of
distinct slots. Indeed, the difference then has the left hand side
as a factor. Its pairing with $`D_G`$ is zero by
$`(\partial_t+\sum_i\partial_i)D_G=0`$, since a common translation
does not change any difference. We can keep just the homogeneous
part of degree $`|E(G)|`$ in the span.

Apply the [span lemma][cuts] on this hyperplane. The directions
with zero coordinate at $`v`$ work automatically. Normalize the
others to have coordinate one at $`v`$. Thus the old coordinates
$`a_i`$ sum to $`-1`$. Comparing the degrees of the displayed
product and all the slots gives the sufficient condition

```math
\#\{i\in N:a_i=-1\}
\le 1+\#\{i\notin Y:a_i\ne0\}
       +\#\{ij\in F:a_i+a_j\ne0\}. \tag{25}
```

In fact this is the exact test for membership of the restriction
of $`Q`$ in that span when none of its factors restricts to zero.

### Counting the unmatched vertices

To prove (25) we may enlarge $`N`$ to all old vertices and count
only the matching edges in the last term. Cancelling the entries
$`-1`$ outside $`Y`$ leaves

```math
\#\{i\in Y:a_i=-1\}
-\#\{j\notin Y:a_j\notin\{0,-1\}\}
-\#\{ij\text{ matched}:a_i+a_j\ne0\}\le1.
```

Each matched pair $`i\in Y,j\notin Y`$ contributes at most zero.
If $`a_i=-1`$, either the edge is counted or $`a_j=1`$. Moreover,
at equality the pair has sum at most zero. Indeed it either sums
to zero or has $`a_i=-1`$ and $`a_j\in\{0,-1\}`$.

Failure therefore requires two unmatched vertices of $`Y`$, both
with entry $`-1`$, equality on every matched pair, and entries
$`0,-1`$ at all remaining vertices. The sum would be at most
$`-2`$, a contradiction. $`\square`$

### A test with edge derivatives alone

For $`F\subseteq E(H)`$ form the homogeneous polynomial of degree
$`|F|`$

```math
R_F=\prod_{ij\in E(H)\setminus F}(\partial_i+\partial_j)\,D_H.
```

**Corollary.** If any $`R_F`$ with $`|F|\le2`$ is nonzero, we can
add a vertex with arbitrary neighborhood as in Theorem 50.

Indeed $`R_F`$ is still translation invariant. A nonzero constant
or linear polynomial already has a squarefree term. A quadratic
without one would have the form $`\sum_i c_i z_i^2`$, and applying
$`\sum_i\partial_i`$ would give $`2\sum_i c_i z_i=0`$. Thus a
nonzero $`R_F`$ in these degrees supplies the required assignment
of vertex slots by taking its squarefree term.

For a small check, here are the numbers of connected graphs on two
through seven vertices classified by the least such $`|F|`$. Only
$`K_6,K_7`$ fail the test in this range.

| Least size | 0 | 1 | 2 | No set of size at most two |
| --- | ---: | ---: | ---: | ---: |
| Graphs | 408 | 555 | 30 | 2 |

To reproduce the counts use `geng -qc n` for each order. Expand
$`D_H`$ over the integers. Try the empty set, single edges and
edge pairs in turn. For each edge $`ij`$ outside the trial set,
replace each term $`c z^\alpha`$ by its two derivatives at $`i,j`$,
collecting terms after each step. Stop at the first nonzero result.
Translation invariance alone does not give the next case. For
example $`(z_i-z_j)^3`$ has no squarefree term.

## Four arbitrary neighbors

**Theorem 51.** If $`H`$ has a rooted forest certificate, adding
a vertex $`v`$ with **at most four arbitrary neighbors** gives a
graph $`G`$ with a nonzero squarefree coefficient of $`P_G`$.

Here is a second sufficient condition that allows up to six
neighbors. Take a forest $`F`$ giving a certificate, minimal under
inclusion. Partition the neighbors into at most two groups.

- Each group lies in one tree of $`F`$ and has size at most three.
- A group of three contains two vertices at odd distance.
- The minimal subtrees connecting the groups are edge-disjoint.
  They may share vertices.

For example, five neighbors in one tree suffice if they meet
both color classes. Six neighbors can be handled if they form
two triples as above.

### Orienting the paths

Let $`N=N_G(v)`$, $`d=|N|`$, $`t=z_v`$. Orient the edges of
$`F`$ arbitrarily, writing $`h(e)`$ for the head of $`e`$. Then

```math
Q=\prod_{e\in F}z_{h(e)}
  \prod_{ij\in E(H)\setminus F}(z_i+z_j)
```

has nonzero pairing with $`D_H`$, even if some heads repeat.
Indeed, by [Theorem 30][extend-forest], changing one head gives
two products whose sum belongs to the span for subforests
of $`F`$ missing that edge. Thus by minimality the pairing only
changes sign. Start with the orientation from the certificate.

Suppose we have the partition. In each group of two or three
choose a target, leaving the two nontargets in a triple at
odd distance. Orient its subtree towards the target. Choose one
edge entering each target. Write $`J`$ for the set of targets.
Finish the orientation arbitrarily.

In $`Q`$ replace the head factor $`z_j`$ on the chosen edge at
each $`j\in J`$ by $`z_j+t`$. Multiply by $`t^d`$ and call the
result $`Q'`$. Only the coefficient of $`t^d`$ contributes to

```math
\langle D_G,Q'\rangle=\pm d!\langle D_H,Q\rangle\ne0.
```

With two targets the degree in $`t`$ can be $`d+2`$, one more
than the number of slots containing $`t`$. As in
[Theorem 50][unmatched] we apply the span lemma on the hyperplane
$`t+\sum_{i\in V(H)}z_i=0`$.

### Paying for two groups

Take a direction on this hyperplane with old coordinates $`a_i`$.
Let $`U=\{i:a_i\ne0\}`$. Write $`c`$ for the number of components
of $`F[U]`$, counting isolated vertices, $`o`$ for the number of
edges of $`F`$ directed from $`U`$ to its complement, and $`b`$
for the number of edges $`ij`$ of $`F[U]`$ with $`a_i+a_j\ne0`$.

The old slots have $`c+o+b`$ more nonzero evaluations than the
factors of $`Q`$. Indeed the vertex slots contribute $`|U|`$,
the internal heads contribute $`|U|-c`$, and the internal edge
slots contribute $`b`$. Each edge entering $`U`$ gives both a
head and a slot, while an edge leaving it gives just a slot.
This already proves the degree bound for directions zero at $`v`$.

Otherwise normalize the entry at $`v`$ to one. Now $`U`$ is
nonempty since $`\sum_i a_i=-1`$, so $`c\ge1`$. Make one request
per neighbor. At $`j\in J`$ request $`a_j=0`$, and at all other
neighbors request $`a_i=-1`$. If $`r`$ requests are met, the excess
of the directional degree of $`Q'`$ over the slot bound is

```math
r-1-c-o-b.
```

Indeed a new edge fails to pay for a power of $`t`$ at an entry
$`-1`$. At a target the changed head cancels this loss and costs
one instead at an entry zero. The vertex slot at $`v`$ pays one.

Choose signs $`\sigma_i`$ alternating on the forest and put
$`p_i=\sigma_i a_i`$. In one group all the requested $`p`$ values
are distinct. From each successful nontarget in a pair or triple
follow the directed path to its target. Charge the first edge
where $`p`$ changes. Since the starting value is nonzero, the edge
counts in $`o`$ or $`b`$. Paths from two successes cannot charge
the same edge since they arrive with different values. If a path
has no change it accounts for the only uncharged success in its
group, since its value reaches the target. The target itself, or
a singleton, can also give at most one uncharged success.

The two subtrees share no edges. Hence $`r\le2+o+b`$, as needed.

### Finding the groups

For four neighbors in a single tree, pair them by edge-disjoint
paths, as in Theorem 30. For two in each of two trees use those
two pairs. All other distributions of at most four neighbors have
at most one exceptional tree, containing at most three neighbors,
and Theorem 30 applies directly.

For five neighbors in a tree choose a vertex whose deletion leaves
at most two neighbors in each branch. To find it, walk into any
branch containing at least three. Such a walk never backtracks.
Pair the neighbors in every branch with two. Of the remaining
neighbors, including the chosen vertex if necessary, leave one
single and pair the others through the chosen vertex. The paths
are edge-disjoint. The singleton can join either pair without
using any edge of the other pair's path. If both colors occur,
at least one choice gives a mixed triple. $`\square`$

## Adding two adjacent vertices

**Theorem 52.** Suppose $`H`$ has a rooted forest certificate with
a matching $`M`$ of size $`k`$ as its forest. Add adjacent vertices
$`v,w`$ with nonempty old neighborhoods $`A,B`$ of sizes $`a,b`$.
Write $`c=|A\cap B|`$ and let $`r`$ count the edges of $`M`$ with
one end in $`A`$ and the other in $`B`$. We can use the upper bound

```math
r\le\min\left(k,a,b,\lfloor |A\cup B|/2\rfloor\right).
```

The new graph $`G`$ has a nonzero squarefree coefficient of $`P_G`$
if some $`p\in\{0,1,2,3\}`$ satisfies

```math
(p\text{ odd or }a\ne b),\qquad
c-\mathbf1_{c>k+2}\le 2+p,\qquad r\le4-p.
```

For example, three common neighbors and three matching edges are
allowed with $`p=1`$. With at most one matching edge we can allow
six common neighbors by using $`p=3`$.

### Separating equal and opposite entries

Write $`t=z_v`$, $`u=z_w`$ and let $`Q`$ be the old test product.
Use

```math
Q'=t^{a-1}u^{b-1}(t-u)^p(t+u)^{3-p}Q.
```

Only the terms of highest total degree in $`t,u`$ in $`D_G`$
contribute to the pairing. They give $`\pm t^a u^b(t-u)D_H`$,
so $`\langle D_G,Q'\rangle`$ is the old pairing times

```math
\pm(3-2p)a!b!\big[(a+1)-(-1)^p(b+1)\big]\ne0.
```

Apply the [span lemma][cuts] on the hyperplane of coordinate
sum zero as in [Theorem 50][unmatched]. In a direction with
entries $`x,y`$ on $`v,w`$ and $`\alpha_i`$ on the old vertices,
the excess of active old slots over the degree of $`Q`$ is

```math
R=\#\{i\notin Y:\alpha_i\ne0\}
  +\#\{ij\in M:\alpha_i+\alpha_j\ne0\},
```

where $`Y`$ contains the chosen endpoint on each matching edge.
This pays for each nonzero entry, except that two nonzero opposite
entries on a matched pair get just one unit between them.

When $`x=y=0`$ there is nothing more to pay. When just $`x`$ is
nonzero the new degree is $`a+2`$. The vertex $`v`$, edge $`vw`$
and edges to $`A`$ pay for this, using $`R`$ for each entry $`-x`$
in $`A`$. The case with just $`y`$ nonzero is symmetric.

Suppose now that both are nonzero. Count a hit for each entry
$`-x`$ in $`A`$ and each entry $`-y`$ in $`B`$. Write $`h`$ for the
total, counting repetitions. The new slots contribute
$`a+b+2-h+\mathbf1_{x+y\ne0}`$. The new degree is $`a+b+1`$,
less $`p`$ if $`x=y`$ or $`3-p`$ if $`x=-y`$. Thus we need

```math
h-R\le 2+p\mathbf1_{x=y}+(2-p)\mathbf1_{x=-y}.
```

For $`x\ne\pm y`$ the hits are distinct and never opposite,
so $`h\le R`$. For $`x=-y`$ the only possible loss is one per
matched pair counted by $`r`$.

For $`x=y`$ normalize to $`x=y=1`$. The distinct hits are covered,
so $`h-R\le c`$. Equality requires a hit at each common neighbor
and exact payment for the distinct hits on every matched pair
and every unmatched vertex. Each matched pair then sums to zero
or has all its nonzero entries equal to $`-1`$. Each unmatched
entry is zero or $`-1`$. At most $`k`$ of the common hits can
occur on pairs of sum zero. Thus $`\sum_i\alpha_i\le -(c-k)`$,
impossible when $`c>k+2`$ since this sum is $`-2`$. This gives
the claimed improvement by one and proves the theorem. $`\square`$

### Nonadjacent vertices

For nonadjacent $`v,w`$ use the same test with $`p\in\{0,2\}`$,
omitting the condition on $`a,b`$. Change $`3-p`$ to $`2-p`$ in
the product. The coefficient of $`t^a u^b`$ in its new factors
is $`2-2p`$. The degree and slot count each drop by one whenever
$`x+y\ne0`$ and both are unchanged when $`x+y=0`$.

## Eleven vertices

**Theorem 53.** Every graph on at most eleven vertices has a
nonzero squarefree coefficient of $`P_G`$. Through ten vertices
there is even a rooted forest certificate. Thus the List 1-2
Conjecture also holds when every component of the 3-core has at
most ten vertices, by [Theorem 4][core].

Here are the details of the finite check. Work on connected
graphs, since we can multiply certificates. A single vertex
uses the empty product. All coefficient tests below are modulo
$`1\,000\,000\,007`$. A nonzero residue proves nonvanishing over
the integers.

### Matching certificates through nine vertices

Generate the graphs by `geng -qc n`. Try matchings in order of
increasing size $`k`$. For each, form $`Q`$ as in Theorem 52,
choosing the smaller endpoint on each edge. At the least successful
size it suffices to try this one choice. Adding the two products
for opposite choices gives the product for a smaller matching,
so changing one choice only changes the sign if all smaller
matchings failed. Here are the counts by least successful size.

| Order | 0 | 1 | 2 | 3 | 4 | None |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 0 | 1 | 0 | 0 | 0 | 0 |
| 3 | 1 | 1 | 0 | 0 | 0 | 0 |
| 4 | 2 | 3 | 1 | 0 | 0 | 0 |
| 5 | 8 | 10 | 2 | 0 | 0 | 1 |
| 6 | 37 | 58 | 15 | 2 | 0 | 0 |
| 7 | 360 | 419 | 69 | 5 | 0 | 0 |
| 8 | 6091 | 4382 | 602 | 41 | 1 | 0 |
| 9 | 181985 | 71843 | 6933 | 310 | 9 | 0 |

To reproduce a test, expand $`D_H`$ one factor at a time, collecting
terms. Multiply the coefficient of each $`z^\alpha`$ by $`\alpha!`$.
Decrement the exponent at each chosen vertex by one. For each edge
outside the matching, replace a term by the sum of two terms,
decrementing one endpoint exponent in each. Discard terms with a
negative exponent or with an exponent exceeding the number of
remaining edges at that vertex. Collect after each step. The final
constant is $`\langle D_H,Q\rangle`$. One can skip matchings leaving
two adjacent vertices with identical closed neighborhoods unmatched,
since transposing them reverses the sign of just $`D_H`$.

The exception is $`C_5`$. Remove a vertex, use the matching result
on the remaining path and apply [Theorem 30][extend-forest].
Likewise every connected ten-vertex graph has a vertex whose
deletion leaves a connected nine-vertex graph, for example a leaf
of a spanning tree. This proves the rooted assertion.

### Reductions on eleven vertices

If some vertex has degree at most four, delete it and use
[Theorem 51][four-any]. Generate the remaining graphs by
`geng -qcd5 11`. For each edge $`vw`$ leaving a connected graph
$`H=G-\{v,w\}`$, try the numerical test of Theorem 52, using the
displayed upper bound for $`r`$. Record the largest $`k`$ from
zero through four that passes for at least one such edge. A
smaller $`k`$ always works if a larger one does.

| Largest size | None | 0 | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Graphs | 10 | 0 | 173 | 11225 | 149307 | 22688795 |

Of these $`22\,849\,510`$ graphs, the last column is settled by
the nine-vertex row. Of the remaining $`160\,715`$, exactly $`3779`$
pass [Theorem 6][cuts], testing all disjoint vertex sets. In
$`156\,820`$ of the remaining $`156\,936`$, some edge as above
passes Theorem 52 with the **actual** least successful size for
its $`H`$ from the matching calculation. We can reuse sizes for
isomorphic graphs.

For each of the last $`116`$ graphs, try deleting a single vertex
and finding a matching certificate on the ten vertices left.
All succeed, so Theorem 30 finishes the proof. $`\square`$

### Speeding up the last check

It suffices to maximize the number of universal vertices after
deletion, breaking ties by maximizing the number of missing edges
and then taking the largest vertex index in the generated graph.
Write $`U`$ for the universal vertices left, $`s=|U|`$, and $`C`$
for the rest. Pair off $`\lfloor s/2\rfloor`$ disjoint pairs in
$`U`$ and try matchings within $`C`$.

In the test product replace the internal factor $`Q_U`$ by its
alternating projection in the variables of $`U`$. This preserves
the pairing since $`D_H`$ is alternating there and all other
factors of the product together are symmetric there. The projection
is a multiple of the Vandermonde $`\Delta_U`$ by divisibility and
degree. Its multiplier is

```math
\frac{\langle\Delta_U,Q_U\rangle}
     {\langle\Delta_U,\Delta_U\rangle}
=\pm\frac{\lfloor s/2\rfloor!}{s!}
```

by the [clique calculation](#cliques). Thus on both sides of the
pairing we can start with just the increasing exponent sequence
$`0,\ldots,s-1`$ on $`U`$. Process all edges from one vertex of
$`C`$ to $`U`$ at a time. Each step increments some subset of
the exponents on $`U`$ by one and gives the remaining powers to
the vertex in $`C`$, with the signs from the respective products.
Discard equal exponents on $`U`$ after each batch by alternation.
A sequence out of order cannot become strictly increasing in one
batch. Finally include the factors within $`C`$, pair equal
monomials with their factorials and multiply by $`s!`$ for the
permutations, in addition to the projection multiplier.

## Low-degree functions on orientations

Let $`\Omega_G`$ be the set of indegree vectors of the orientations of
$`G`$. Define the following function on this set, with one fixed sign
choice for each factor of $`D_G`$.

```math
g_G(\alpha)=\alpha!\,[z^\alpha]D_G.
```

For $`b=0,1`$ let $`K_b`$ be the span of functions of the following
form. Choose disjoint sets $`A,B`$ with $`S=A\cup B\ne\varnothing`$,
put $`r=e(A,B)-|S|+b`$ and use

```math
(-1)^{\sum_{i\in B}\alpha_i}
p(\alpha_S)\,q(\alpha_{V\setminus S}),\qquad \deg p<r.
```

Here $`q`$ is arbitrary and the degree is total degree. Thus only
cuts with $`r>0`$ contribute, and $`K_0\subseteq K_1`$.

**Theorem 31.** There is a rooted forest certificate if and only if
$`g_G\notin K_1`$. If $`g_G\notin K_0`$, then $`P_G`$ has a nonzero
squarefree coefficient.

For a bipartite graph there is a simpler version. Use
$`\alpha!`$ times the **number** of orientations with indegree vector
$`\alpha`$ in place of $`g_G`$. In the definition of the two spaces,
drop the sign and use just $`r=e(S)-|S|+b`$ for each nonempty $`S`$.
Both conclusions hold with these changes.

For example, on an even cycle the bipartite space for $`b=1`$
consists of the constants. Orienting the cycle cyclically gives
value two. Orienting every edge towards the same part gives
$`2^{|V|/2}`$. In particular the graph has a rooted forest
certificate.

### A directional degree test

For a spanning list $`X`$ of linear forms, let $`\mathcal P_1(X)`$
be the span of sublist products whose complementary sublist spans.
Write $`\mathcal P_0(X)=\mathcal P(X)`$ as in [Theorem 6][cuts].
We use the following variant of the span lemma there. Suppose the
forms, up to scaling, are coordinates or sums or differences of two
distinct coordinates. Repetitions are allowed. Then
$`f\in\mathcal P_b(X)`$ if and only if

```math
\deg_a f\le\#\{\ell\in X:\ell(a)\ne0\}-b
```

for every nonzero $`a`$ with entries in $`\{0,1,-1\}`$. If there are
only coordinates and differences, entries in $`\{0,1\}`$ suffice.

Necessity follows by counting factors. For sufficiency use the
deletion and restriction proof in Theorem 6. Restriction to
$`\ell=0`$ sets a coordinate to zero or identifies two coordinates
up to sign. Discard zero forms. The restricted list has the same
allowed types, and each test direction lifts to an allowed direction
annihilating $`\ell`$. For $`b=1`$ a spanning complement on restriction
lifts to a spanning complement by including $`\ell`$. Thus we can
subtract a combination of allowable products, leaving $`\ell h`$.
Division gives the bounds on $`h`$ for the deleted list. If deletion
loses rank and $`b=1`$, a test direction annihilating the deleted
list forces $`h=0`$. Such a direction exists since the equations
just set entries to zero or equate them up to sign. Otherwise use
induction, allowing nonspanning lists throughout for $`b=0`$. The
empty list case follows by testing the coordinate directions.

In degree $`m=|E|`$ we have

```math
\mathcal P_1(X_G)_m=\mathcal B_G.
```

Indeed the complement of a product has $`|V|`$ forms and must be
a basis. Consider the components formed by its edge forms. Each
component has as many forms as vertices, including the coordinate
forms there. Thus it is a tree with one coordinate or a unicyclic
graph with none. In the latter case the cycle must be odd, since
otherwise the alternating signs annihilate all the forms there.
Direct a tree away from its root and a unicyclic component around
its cycle and outwards. The heads are precisely the vertices whose
coordinates occur in the product. By the prescribed heads argument
in [Theorem 30][extend-forest], the product belongs to $`\mathcal B_G`$.
The converse holds since the complement for a rooted forest is a
basis, as one sees by solving along each tree from its root.

### From functions to polynomials

Pair functions with polynomials supported on $`\Omega_G`$ by the
ordinary dot product with the coefficient vector. In particular,
pairing $`g_G`$ with $`Q`$ gives $`\langle D_G,Q\rangle`$.
We claim that

```math
K_1^\perp=\mathcal B_G,\qquad
K_0^\perp\subseteq\mathcal P_0(X_G)_m.
```

Fix $`A,B`$ and take $`a`$ equal to one on $`A`$, minus one on $`B`$
and zero elsewhere. For each fixed exponent vector on $`V\setminus S`$,
extract that coefficient from $`Q`$, leaving a polynomial in $`z_S`$.
Orthogonality to the functions for this cut says precisely that
each such polynomial vanishes to order at least $`r`$ at $`a_S`$.
Indeed we can take $`q`$ to pick out any one coefficient. For $`p`$
use products of falling factorials. The resulting dot products give
the derivatives of orders below $`r`$, up to signs.

Let $`\delta(S)`$ count edges leaving $`S`$. The extracted polynomial
is homogeneous of degree at most $`e(S)+\delta(S)`$, since its
monomials come from orientations. Expand it by Taylor's formula
at $`a_S`$ and use homogeneity. Vanishing to order $`r`$ bounds the
degree in the direction $`a`$ by

```math
e(S)+\delta(S)-r
=|S|+\delta(S)+e(A)+e(B)-b.
```

This bound also holds for $`r\le0`$. It is exactly the directional
bound for $`X_G`$. This proves both inclusions from left to right.

For the reverse inclusion when $`b=1`$, each rooted forest product
is supported on $`\Omega_G`$. At most $`|S|-1`$ edges between $`A`$
and $`B`$ belong to the forest. All other such edges supply factors
$`z_i+z_j`$ vanishing at $`a_S`$, retained after any coefficient
extraction outside $`S`$. This proves the claim and hence the theorem
for general graphs.

Finally, on a bipartite graph negate the variables on one part in
both polynomials in the pairing. This preserves the pairing, turns
$`D_G`$ into $`\prod_{ij\in E}(z_i+z_j)`$ up to sign, and changes
the edge forms of $`X_G`$ into differences up to sign. Now only
indicator directions are needed. Every internal edge of $`S`$
outside the forest supplies a vanishing factor. The same proof
gives the stated bipartite version. $`\square`$

### A question about deleting one vertex

Here is one way to try induction on the number of vertices. Return
to the original signs, even on bipartite graphs. Write $`H=G-v`$ and
let $`\pi_H`$ discard all monomials outside $`\Omega_H`$. Put

```math
T_v Q=\left.
\left(\prod_{i\in N(v)}(\partial_v-\partial_i)\right)Q
\right|_{z_v=0}.
```

**Question.** Does the following inclusion always hold?

```math
\mathcal B_H\subseteq\pi_H T_v(\mathcal B_G).
```

An affirmative answer would give the full conjecture. Indeed
$`\langle D_G,Q\rangle=\pm\langle D_H,\pi_HT_v Q\rangle`$ by
adjointness and the support of $`D_H`$. Thus we could lift any
rooted forest certificate through an arbitrary vertex addition.

For two neighbors $`a,b`$ we can compute the right hand side on
$`H`$ alone. Write $`D=\partial_a+\partial_b`$ and $`E_i=z_i\partial_i`$.
Before projection, take the span of

```math
(1-z_aD)W_F,\qquad (1-z_bD)W_F,\qquad
\big((1+E_a)(1+E_b)-2\big)W_F
```

over all forests $`F`$ of $`H`$. Also include $`W_F`$ itself whenever
$`a,b`$ are in different components of $`F`$.

To see this, write $`t=z_v`$. For each forest the available extra
factors are spanned by

```math
t(t+z_a),\qquad t(t+z_b),\qquad (t+z_a)(t+z_b),
```

and also $`t^2`$ when both new edges can be put in the forest. This
follows from the difference and sum expansion in Theorem 30. Applying
$`T_v`$ with the first two factors gives the first two operators.
Subtracting those from the result for the third factor gives the
third operator. The last factor gives twice the identity.

The projection matters. It is insufficient to discard only monomials
whose individual exponents exceed vertex degrees. For example, take
$`H`$ with parts $`\{0,1,2,3\}`$ and $`\{4,a,b\}`$. Both $`a,b`$ see
all four vertices, and $`4`$ sees just $`0,1`$. Here are ranks over
the rationals.

| Exponents retained | Operator span | After adjoining $`\mathcal B_H`$ |
| --- | ---: | ---: |
| Individual degree bounds | 1,006 | 1,009 |
| Indegree vectors | 678 | 678 |

To reproduce the table, enumerate the subsets of the ten edges,
skipping those containing cycles. Expand $`W_F`$ by multiplication,
then apply the displayed operators to its monomials. Use one row
per resulting polynomial and one column per exponent vector, keeping
only the specified columns. For row two the column set is the support
of $`\prod_{ij\in E(H)}(z_i+z_j)`$. For the last column of the table
append the coefficient vectors of all $`W_F`$ before computing rank.
One can split each calculation into eight smaller ones by taking
the symmetric and antisymmetric parts for each of the swaps
$`(0,1),(2,3),(a,b)`$. These commute and preserve both spaces.

## One edge level at each chosen vertex

**Theorem 32.** On a bipartite graph with parts $`C,N`$, let the
vertex labels on $`N`$ be fixed. Give two choices at each vertex of
$`C`$ and on each edge. Suppose the edge gaps are integers in a
common unit, and at each $`v\in C`$ all incident gaps have the same
2-adic valuation $`k_v`$. There is no restriction on the vertex gaps.
We can distinguish adjacent totals and even avoid one prescribed
pattern of choices at each $`v\in C`$ and its incident edges.

The values of $`k_v`$ can vary arbitrarily within a connected
component. For example, in a complete bipartite graph, each row of
the array of edge gaps can have its own valuation, with different
odd multipliers at every entry. We also get the [one-sided problem
of Theorem 11][split] by forbidding the all-low patterns.

Call the labels in each forbidden pattern the default labels. Each
edge belongs to just one pattern. Handle isolated vertices directly.
Use bit $`k`$ of the floor of a total in the common unit, starting
at bit zero. Process the edge levels $`k`$ in increasing order.
The level consists of whole stars at the vertices with $`k_v=k`$.
Each edge change here toggles both endpoint bits. Later changes at
other levels cannot affect them.

Consider a connected component of this level containing an edge.
Whether the two vertex labels give different bits at $`v\in C`$ is
independent of all edge choices, since those changes toggle both
candidate bits together.

### A vertex with two different bits

Start with all vertex labels in the component on $`C`$ nondefault
and all edges default. Try to prescribe opposite bits on the two
parts. As in Theorem 11, this can be done by edge changes exactly
when the number of incorrect bits is even. Pair up incorrect vertices
and toggle along paths between them.

If neither prescription works, take a vertex $`v`$ with two different
bits and the prescription for which $`v`$ is correct initially.
Change its vertex label. Now the number of incorrect vertices is even,
and $`v`$ is one of them. The edge changes must leave an odd number
of nondefault edges at $`v`$, avoiding its forbidden pattern. Fix the
vertex labels on $`C`$ in this component.

### All vertex choices preserve their bits

Write $`p_v`$ for the bit at any vertex and let $`r_v`$ count the
nondefault edges incident to $`v`$. Maximize over the edge choices
in this component

```math
3\sum_{v\in C}p_v-2\sum_{w\in N}p_w
-2\#\{v\in C:p_v=1,\ r_v=0\},
```

with all sums restricted to the component. We claim that each
$`v\in C`$ agrees in bit with at most one neighbor, and with none
if $`r_v=0`$.

If $`p_v=0`$ and a neighbor has bit zero, toggle their edge.
This gains three at $`v`$ and costs two at the neighbor, unless
the change leaves $`r_v=0`$. Thus any such neighbor uses the unique
nondefault edge. If $`p_v=1`$ and $`r_v=0`$, toggling an edge to a
neighbor of bit one gains two at the neighbor and costs only one
at $`v`$. Finally, if $`p_v=1`$ with two neighbors of bit one,
toggle both edges. The bit at $`v`$ is unchanged, the gain at the
neighbors is four and the penalty can increase by at most two.
This proves the claim.

Postpone the vertex labels in these components until **all** edge
choices are fixed. The claim still holds, since later changes preserve
the bit just used. If all incident edges are default, use the nondefault
vertex label. Otherwise there is at most one neighbor whose final
total needs to be avoided and we have two choices. $`\square`$

## Two possible pairs per edge

**Theorem 33.** Mark the pairs of vertex labels at each edge as
in [Theorem 19][possible]. On any graph, if at most two pairs are
marked at every edge, the List 1-2 conclusion holds.

In particular the two pairs may share an entry. The end where
they share it can vary from edge to edge. For example, take
integer edge gaps and arbitrary vertex gaps, with the vertices
having integer gaps forming an independent set. At each edge
there is an end with nonintegral gap, so fixing the label at
the other end leaves at most one marked pair.

### Choosing the vertex labels

Enlarge the marked sets arbitrarily to size two. There are two
types of edges.

- On a matching of two pairs, give weight $`1/2`$ to each endpoint.
- If the pairs agree at one end, give weight one to that end and
  zero to the other.

Write $`w(e,v)`$ for these weights, summing to one on each edge.
Changing the label at $`v`$ switches between marked and unmarked
on exactly the incident edges with $`w(e,v)>0`$.

Choose the vertex labels and let $`H`$ consist of the edges whose
chosen pair is marked. Minimize

```math
\sum_{e\in H}\sum_{v\in e} w(e,v)^2.
```

Subject to this, maximize $`|E(H)|`$, then maximize
$`\sum_v d_H(v)^2`$. For an edge set $`J`$ put
$`a_J(v)=\sum_{e\in J:\,v\in e} w(e,v)`$. Switching one vertex
label gives

```math
p(v)=a_G(v)-2a_H(v)\ge0,
```

since the cost of a switched edge is its weight at that vertex.
Leave the vertex labels with $`a_G(v)=0`$ free, together with all
edge labels. We need only satisfy the comparisons in $`H`$.

### Paying for the isolated edges

Suppose there is an inclusion-minimal failing family $`F`$ of these
comparisons, with endpoint set $`S`$ and $`\mu`$ isolated edges.
Every variable occurring in it occurs at least twice, and the
number of such variables is less than $`2|F|`$, by the
[affine forms lemma](#the-affine-forms-lemma).

Every edge meeting $`S`$ supplies a variable except the $`\mu`$
isolated edges themselves. Counting these variables by the weights
at their ends in $`S`$ gives at least

```math
\sum_{v\in S}a_G(v)-\mu
=2|F|+\sum_{v\in S}p(v)+2\sum_{v\in S}a_{H\setminus F}(v)-\mu.
```

If an edge of $`H\setminus F`$ meets $`S`$ in just one endpoint,
we can also count the weight at its outside end. Thus each such
edge contributes at least one extra unit if it has one end in $`S`$,
and two extra units if it has both. This pays one unit for every
isolated edge of $`F`$ adjacent to another edge of $`H`$.

It remains to prove $`p(u)+p(v)\ge1`$ when $`uv`$ is isolated
even in $`H`$. Neither endpoint has $`a_G=0`$, since its free
vertex label would occur just once.

If $`w(uv,u)=1/2`$, then $`a_G(u)\ge1`$. Equality would mean just
one more edge $`uw`$ of positive weight at $`u`$, also of weight
$`1/2`$. Switching at $`u`$ replaces $`uv`$ by $`uw`$ at the same
cost and edge count. The change in the sum of squares is
$`2d_H(w)`$, so $`w`$ lies outside $`S`$. Now the edge variable
on $`uw`$ occurs just once, a contradiction. Thus $`p(u)\ge1/2`$,
and likewise at $`v`$.

In the remaining case say $`w(uv,u)=1`$. Then $`a_G(u)\ge2`$.
In case of equality the other positive weights there are either
one weight of one or two weights of $`1/2`$. The first case gives
the same exchange contradiction as above. In the second case
switching at $`u`$ replaces one edge by two at the same cost,
contrary to the choice of $`H`$. Thus $`p(u)\ge1/2`$. We also have
$`p(v)=a_G(v)\ge1/2`$.

This pays for all $`\mu`$ losses, contradicting minimal failure.
$`\square`$

## A linear test for mixed additions

**Theorem 34.** Start with any 3-degenerate graph having seven
vertices and 15 edges, or eight vertices and at least 17 edges.
Add vertices with two or three earlier neighbors in any order.
The resulting graph has a nonzero squarefree coefficient in $`P_G`$,
so List 1-2 holds for arbitrary real lists.

In particular the start may be a triangle with four successive
additions at triples, including four additions at the same triple.
We use a variant of the [ring test][cone] which keeps one more
term in the reduction modulo two.

### An integral change of variables

Put $`t=\sqrt2`$. Work over $`\mathbb Z[t]`$ with the edge variables
satisfying $`x_e^2=0`$. Write

```math
\ell_i=\sum_{e\ni i}x_e,\qquad q_i=e_2(x_e:e\ni i),\qquad
Q=\prod_i q_i,\quad P_i=\prod_{j\ne i}q_j,\quad R_i=\ell_iP_i.
```

Adjoin a variable $`w_i`$ for each vertex with the single relation

```math
w_i^2=t\ell_i w_i-q_i.
```

Then $`P_G`$ has a nonzero squarefree coefficient exactly when
$`D_G(w)\ne0`$ in this ring. Indeed $`\ell_i^2=2q_i`$, so that
$`(t w_i-\ell_i)^2=0`$. Over $`\mathbb Q(t)`$ the substitutions
$`y_i=t w_i-\ell_i`$ and $`w_i=(y_i+\ell_i)/t`$ are inverse
isomorphisms. They identify $`P_G`$ modulo squares with
$`t^m D_G(w)`$. The integral ring embeds in its extension to the
field since the relations are monic in the separate variables
and the squarefree monomials form a free basis.

Reducing modulo $`t`$ gives the old test $`w_i^2=q_i`$. Instead
reduce modulo $`2`$, keeping $`t`$ with $`t^2=0`$. Adjoin independent
variables $`z_i`$ satisfying $`z_i^4=0`$. In this ring the test for
$`D_G(w)\ne0`$ modulo two becomes

```math
D_G(z)\prod_i(z_i^2+q_i+t z_i\ell_i)\ne0. \tag{16}
```

Indeed each factor in the product squares to zero. Thus we may
first reduce $`D_G`$ by the relations for $`w_i`$ with $`z_i`$
in place of $`w_i`$. On the resulting polynomials of individual
degrees at most one, multiplication by the product is injective.
Modulo $`t`$ this follows by reading the terms with exponents two
or three at every vertex. If the input is divisible by $`t`$, the
same argument applies to its coefficient of $`t`$.

### Three edge degrees

Write $`[f]=D_G(z)f`$ in the ring with fourth powers zero, now
over $`\mathbb F_2`$. For 3-degenerate graphs $`[1]\ne0`$ by taking
leading powers in reverse order of addition. Reading (16) in edge
degrees $`2n,2n-1,2n-2`$ gives three sufficient conditions,
respectively,

```math
Q\ne0,\qquad L=\sum_i R_i [z_i]\ne0,\qquad
C=\sum_i P_i [z_i^2]\ne0.
```

In the middle degree we read the coefficient of $`t`$. The second
and third conditions follow in particular from $`\sum_i R_i\ne0`$
and $`\sum_i P_i\ne0`$, respectively. To see this, translate every
$`z_i`$ by the same $`h`$ with $`h^4=0`$. This fixes $`D_G`$. Take
the coefficient of $`h`$ or $`h^2`$.

### Preserving the first two tests

Add $`v`$ with neighbor set $`N`$ of size two or three. Write
$`x_i`$ for the new edge variable at $`i\in N`$, and use primes for
the enlarged graph. On old polynomials $`[f]\mapsto[f]'`$ is
well defined and injective. Multiply by
$`\prod_{i\in N}(z_v+z_i)`$ and read the leading power of $`z_v`$.

For any pair $`a,b\in N`$, the coefficient of $`x_a x_b`$ in $`Q'`$
is $`Q`$. In $`R'_i`$ for any old vertex it is $`R_i`$. Indeed
$`q'_v=e_2(x_i:i\in N)`$ already takes both variables. In
$`R'_v`$ that coefficient is $`R_a+R_b`$ by $`q'_i=q_i+x_i\ell_i`$
at the neighbors. Thus the coefficient in $`L'`$ is

```math
\sum_i R_i [z_i]' + (R_a+R_b)[z_v]'.
```

With two neighbors, $`[z_v]'`$ is independent of the old linear
forms by the coefficient of $`z_v^3`$. With three neighbors, if all
three displayed coefficients vanish, comparison gives equal
$`R_i`$ on the three neighbors, since $`[z_v]'\ne0`$ by translation.
In either case $`L'=0`$ implies $`L=0`$.

### Checking the starts

Here and below use `geng -qc n m` and discard a graph if repeated
deletion of vertices of degree at most three gets stuck. Count each
graph in the first applicable column.

| $`n`$ | $`m`$ | $`Q\ne0`$ | $`\sum R_i\ne0`$ | $`L\ne0`$ | Remaining |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 15 | 12 | 6 | 0 | 0 |
| 8 | 17 | 468 | 202 | 3 | 0 |
| 9 | 19 | 18,716 | 7,387 | 105 | 19 |

The first two rows suffice here. On eight vertices with 18 edges,
the first seven in a degeneracy order have 15 edges.

To reproduce the table, use sets of edge subsets with symmetric
difference as addition. Multiply a set by $`q_i`$ by adjoining each
possible pair of unused edges at $`i`$, cancelling equal results
in pairs. For $`\ell_i`$ adjoin just one edge. To test $`L`$, for
each edge subset $`F`$ form $`I_F=\{i:F\in R_i\}`$. Multiply
$`\sum_{i\in I_F}z_i`$ by the edge factors of $`D_G`$ one at a time,
discarding terms with an exponent above three and cancelling in
pairs. One nonempty result suffices. $`\square`$

## Two edges short of the maximum

**Theorem 35.** Every 3-degenerate graph with at least $`3n-8`$
edges has a nonzero squarefree coefficient in $`P_G`$.

*Proof.* For $`n\le8`$ each nonempty 3-core component has at most
$`3|V|-6`$ edges and hence cycle rank at most ten. Use Theorem 5.
Otherwise order the vertices with at most three earlier neighbors.
There are at most two units of slack in the bounds $`0,1,2,3,3,\ldots`$.

We may arrange that each vertex after the fourth has at least two
earlier neighbors. If some $`v`$ there has just one, it uses all
the slack. If it stays a leaf, delete it, use Theorem 18 and put it
back by Theorem 4. Otherwise move it just after its first later
neighbor. That neighbor and $`v`$ now each have two earlier neighbors.

If the first eight vertices have at least 17 edges, apply Theorem 34.
Otherwise the first nine have 19 edges and every remaining step uses
a triple. The first four give a connected graph since they have at
least four edges, so the third row of the table applies.

In all 19 remaining graphs $`\sum_i P_i\ne0`$, enough if we stop
here. On these graphs add a vertex at each of the 84 triples, counting
with multiplicity. The same calculation gives

| Starts | $`Q\ne0`$ | $`\sum R_i\ne0`$ | $`L\ne0`$ | Remaining |
| ---: | ---: | ---: | ---: | ---: |
| $`19\cdot84`$ | 192 | 1,401 | 0 | 3 |

The three remaining choices all add at a triple $`T`$. Here are
their nine-vertex starts, which also specify how to check the last
column. Join $`T`$ to an independent set $`A`$ by all possible edges.

- Take a triangle on $`T`$, five vertices in $`A`$ and one leaf.
  Attach the leaf either to a vertex of $`T`$ or to a vertex of $`A`$.
- Take just one edge on $`T`$ and six vertices in $`A`$.

If a later step first uses a different triple, retain nine vertices
of the same starting form containing that triple. This is possible
since we can keep the leaf and its neighbor when present, and at
most three other vertices of $`A`$ are specified. Add at the different
triple first. The table now gives $`Q\ne0`$ or $`L\ne0`$. Put the
omitted copies back at $`T`$ and continue by preservation.

If all steps use $`T`$, the two cases with a leaf follow by deleting
it and applying Theorems 18 and 4. In the other case pair up all
but at most one vertex of $`A`$. What remains after removing the
pairs satisfies the cut criterion since every induced subgraph has
at most as many edges as vertices. Apply Theorem 10. $`\square`$

## Routing pairs along paths

**Theorem 36.** Suppose $`D_G`$ has a monomial of odd coefficient
with all exponents at most three. Let $`S`$ consist of the vertices
of exponent two or three. Choose $`T\supseteq S`$ and a collection
of $`2|T|`$ edge-disjoint paths as follows.

1. Every path has at least one endpoint in $`T`$ and all internal
   vertices outside $`T`$. No two paths have the same endpoint
   outside $`T`$.
2. Direct each path toward one of its endpoints in $`T`$. The
   number of ways to give each vertex of $`T`$ exactly two incoming
   paths is odd.

Then $`P_G`$ has a nonzero squarefree coefficient. In particular,
for any order with at most three earlier neighbors, we can use
the set $`S`$ of vertices with at least two earlier neighbors.

*Proof.* In the characteristic-two ring of edge variables with
squares zero, give all edges on one path the same variable. Use a
separate variable for each path and set unused variables to zero.
This is a ring homomorphism. Recall $`q_i=e_2(x_e:e\ni i)`$.

At each internal vertex the two occurrences of the path variable
cancel from $`q_i`$. Their product is zero, and each product with
a further variable occurs twice. Thus $`q_i`$ vanishes outside
$`T`$ since at most one unpaired variable remains there. On $`T`$
it is the sum of all pairs of paths ending there, counting both
ends before orienting. By condition 2 the product of $`q_i`$ over
$`T`$ is the monomial using all the path variables.

Write the exponent vector as $`\mathbf1_U+2\mathbf1_S`$.
Multiply the sum from the [parity test][shift]

```math
\sum_{|J|=|S|} c_{\mathbf1_U+2\mathbf1_J}\prod_{j\in J} q_j
```

by $`\prod_{i\in T\setminus S}q_i`$ and apply the homomorphism.
Only $`J=S`$ can contribute, since $`q_i^2=0`$ and every other
$`J`$ contains a vertex outside $`S`$. Its contribution is
nonzero. For the last assertion take the leading monomial.
$`\square`$

In particular we can certify $`S`$ separately from the calculation
of $`D_G`$. Its product $`\prod_{i\in S}q_i`$ is outside the span
of all the other products with $`|S|`$ factors. The same argument
proves this even if only the path conditions are known.

### Building examples

In a directed solution with no directed cycles, no nonempty
collection of paths can be reversed while preserving all the
head counts. Indeed such a collection would have equal in- and
outdegrees at each vertex, so would contain a directed cycle.
Thus one can use an acyclic solution to verify oddness.

Here is a start that uses three solutions. Take a triangle
$`r,s,c`$ joined to two independent vertices $`a,b`$, in the order
$`r,s,c,a,b`$. Set $`T=S=\{c,a,b\}`$. Use the six paths

```math
ra,\quad sa,\quad ac,\quad bc,\quad brc,\quad bsc.
```

The first two must point into $`a`$, so the third points into
$`c`$. Exactly one of the last three must point into $`c`$.
This set $`S`$ cannot use the [forest condition][pair-forest],
since six edges on five vertices cannot form a forest.

Take any number of disjoint copies of this start. We can now
add vertices with zero or one earlier neighbor without changing
the paths. We can also add a vertex with two or three earlier
neighbors whenever at least two of them belong to the current
$`S`$. Use just two such edges and enlarge both $`S`$ and $`T`$ by
the new vertex. Both new paths must point into it. These steps
can be interleaved arbitrarily.

### How far does the criterion go?

**Question.** Does every 2-connected 3-degenerate graph of minimum
degree at least three other than $`K_4`$ admit such paths with
$`T=S`$ for some degeneracy order minimizing $`|S|`$?

The exception is necessary. On $`K_4`$ the six products $`q_i q_j`$
for unordered pairs sum to zero. In fact each four-edge subset
is connected with one cycle, and has exactly two orientations
with even indegrees, related by reversing that cycle. Both have
all indegrees at most two.

Here is a finite check for the question. For each vertex count
$`n`$ from five through nine, use `geng -qCd3 n 0:m` with
$`m=3n-6`$. Keep the graphs where the following recursion gives
a finite minimum.

1. To compute the minimum for an induced graph, try each possible
   last vertex of degree at most three. Add one to the minimum on
   deleting it if the degree was two or three, and zero otherwise.
   Start with zero on the empty graph and keep all minimizing sets
   $`S`$.
2. For each such $`S`$ delete vertices outside $`S`$ one at a time.
   At a deletion, pair some incident edges to continue paths through
   the vertex and leave at most one more edge ending there. Discard
   unused edges. Keep parallel paths distinct. If a resulting walk
   repeats a vertex, erase the portion between repetitions. This
   preserves its endpoints and edge-disjointness.
3. On the resulting paths multiply the pair sums on $`S`$ modulo
   squares, cancelling in pairs as in Theorem 34. A surviving
   monomial identifies a suitable set of paths.

The numbers of retained graphs are given below. Each had at least
one successful choice.

| Vertices | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Graphs | 2 | 14 | 101 | 1,620 | 42,437 |

## Arbitrary mixtures starting at five vertices

**Theorem 37.** Start with $`K_5`$ minus an edge. Add vertices
one at a time, each with two or three earlier neighbors. Then
$`P_G`$ has a nonzero squarefree coefficient. In particular
List 1-2 holds for arbitrary real lists on every such graph.

This is the five-vertex start obtained by adding twice at triples
from a triangle. We use the tests $`L,C`$ of [Theorem 34][linear-test].
If $`L`$ is ever nonzero, we are done by preservation. Assuming
$`L=0`$ throughout, we will show $`C\ne0`$. The idea is to track
three different coefficients of $`C`$ simultaneously. At each
triple we could lose some linear combinations of them. We show
that all such losses together still leave a nonzero combination.

### Coefficients of a symmetric matrix

Use the notation of Theorem 34. Form a matrix of edge polynomials

```math
M_{ii}=P_i,\qquad M_{ij}=\ell_i\ell_j\prod_{k\ne i,j}q_k
\quad(i\ne j).
```

Write $`s,s'`$ for the nonadjacent vertices and $`1,2,3`$ for
the triangle. Take three coefficients of each entry, using all
the initial edges except the triangle edge opposite $`i`$ for
coordinate $`i`$. With $`e_i`$ the coordinate vectors and
$`o=e_1+e_2+e_3`$, the initial table is

```math
\begin{aligned}
M_{ss}=M_{s's'}=M_{ss'}&=o,& M_{si}=M_{s'i}&=e_i,\\[2pt]
M_{ii}&=o+e_i,& M_{ij}&=o\quad(i\ne j\text{ on the triangle}).
\end{aligned}
```

For example, to check coordinate 1, take the four-cycle on
$`s,2,s',3`$ with hub 1. For each of the 16 orientations of the
cycle, the directions of the spokes are forced if possible.
Count modulo two, asking for indegree two everywhere except
zero at a diagonal index or one at each of two distinct indices.

When adding $`v`$ take the coefficient of the two new edge variables
at a pair $`a,b`$ of its neighbors. For the new matrix this keeps
the old block and gives

```math
M_{iv}=M_{ia}+M_{ib},\qquad M_{vv}=M_{ab}. \tag{17}
```

Indeed $`q_v`$ takes both variables in the old block. In a new
off-diagonal entry $`\ell_v`$ takes one of them. The other comes
from a change $`q_j\mapsto q_j+x_j\ell_j`$ or, for $`j=i`$,
$`\ell_i\mapsto\ell_i+x_i`$. For the new diagonal both come from
the changes in the pair sums.

At a triple $`N`$ our usual choice will be to **sum** these three
coefficient operations. This also keeps the old block, with

```math
M_{iv}=0\quad(i\ne v),\qquad
M_{vv}=h_v=\sum_{\{a,b\}\subset N}M_{ab}. \tag{18}
```

There is one more equation at a triple. Before taking the pair
coefficients there, take the coefficient of all three new edges
in $`L`$ for the enlarged graph. We get

```math
\sum_{i<v}\left(\sum_{j\in N}M_{ij}\right)[z_i]'
       +h_v[z_v]'=0. \tag{19}
```

Indeed the three variables in $`R_i'`$ come from $`q_v`$ and one
old factor for $`i<v`$, or from $`\ell_v`$ and two old factors
for $`i=v`$. Equation (19) holds for **any** choices of the
earlier coefficient operations, including single pairs at triples.

### Reading linear relations

Use a coordinate space over $`\mathbb F_2`$ with one coordinate
for each triangle vertex and one for each vertex added at a pair.
Assign vectors $`g_i`$ as follows.

- Give triangle vertices and additions at pairs their own unit
  vectors. Give both $`s,s'`$ the vector $`o`$ on the triangle.
- At a triple set $`g_v=\sum_{j\in N}g_j`$.

All these vectors have odd weight. Every linear relation among the
$`[z_i]`$ holds among the $`g_i`$. In the initial graph the only
relations are generated by identifying each of $`[z_s],[z_{s'}]`$
with $`[z_1+z_2+z_3]`$. The same holds for the squares. Indeed
on a $`K_4`$ the product is the sum over permutations of exponents
$`0,1,2,3`$. Multiplication by $`z_i`$ or $`z_i^2`$ gives terms
with a repeated exponent, each shared by just the two possible
indices. Every pair of indices occurs. Use both copies of $`K_4`$
and the injection on old brackets from Theorem 34.

At a pair $`a,b`$ the new $`[z_v]'`$ is independent of old linear
forms by reading $`z_v^3`$. Also $`[z_v^2]'`$ can be in the span
of old squares only if $`[z_a+z_b]=0`$, by the same reading.
At a triple, reading $`z_v^3`$ in a linear relation replaces $`z_v`$
by $`\sum_{j\in N}z_j`$. This proves the assertion about the $`g_i`$.
Moreover if $`[z_v]'`$ is in the span of old linear forms, reading
also $`z_v^2`$ gives

```math
\left[\sum_{i\in N} z_i^2+
      \sum_{\{i,j\}\subset N} z_i z_j\right]=0. \tag{20}
```

### The first nonzero diagonal at a triple

Choose a nonzero linear functional $`\theta`$ on the three initial
coefficients with $`\theta(o)=0`$. Apply it to the matrix and
write $`B`$ for the resulting scalar matrix, always using (18) at
triples. We will prove the following restriction.

**Claim.** If $`v`$ is the first triple addition with
$`\theta(h_v)=1`$, its neighbors include $`s`$ or $`s'`$.
No earlier triple addition has either of them as a neighbor.

Here and below the neighbors at an addition are its earlier
neighbors. Up to but excluding $`v`$, we have

```math
B_{ij}=g_i^t A g_j
```

for a symmetric matrix $`A`$ on the coordinate space so far,
with $`A g_p=0`$ for all additions $`p`$ at triples. Initially
$`A`$ is diagonal with the entries $`\theta(e_i)`$. At a pair
extend it by (17) on the coordinate vertices. This preserves all
the assertions since the new column on old indices is a sum of
two old columns. At a triple $`p`$ before $`v`$, apply the map
$`[z_i]\mapsto g_i`$ to (19). The two equal rows at $`s,s'`$
cancel, and earlier triple rows vanish. This gives $`A g_p=0`$,
as required by (18).

Now put $`x=g_v`$ and $`\eta_i=x^t g_i`$. The same reading at
$`v`$ gives

```math
Ax=x,\qquad \eta_i=\sum_{j\in N(v)} B_{ij}. \tag{21}
```

In particular $`\eta_p=0`$ at every earlier triple addition.
We need a stronger fact.

### Changing one coefficient

For **every neighbor** $`c`$ at **every** earlier triple addition
$`p`$, we have $`\eta_c=0`$.

To see this, restrict coordinate vectors to the coordinates before
$`p`$, denoting restriction by a bar. Use $`A_0`$ for the matrix
on those coordinates at that time. For each $`c\in N(p)`$ put
$`u_c=A_0 g_c`$ and $`d_c=B_{cc}`$, suppressing trailing zeros.
Then

```math
\sum_{c\in N(p)}u_c=0,\qquad g_p^t u_c=0,\qquad g_p^t g_p=1.
```

Change (18) at $`p`$ to (17) for the pair omitting $`c`$. Write
$`\Delta`$ for the difference in the scalar calculation. In column
$`p`$ this adds $`B_{ic}`$ at each $`i<p`$ and $`d_c`$ at $`p`$.
Indeed the old columns at the triple sum to zero, and
$`B_{ab}=B_{ac}+B_{bc}=B_{cc}`$ for the other two neighbors.

Set $`t_p=1`$, with $`t_i=0`$ at earlier vertices and at all
later triple additions. At subsequent pairs set $`t_i=t_a+t_b`$.
For $`i<p`$ and all $`j<v`$ we have

```math
\Delta B_{ij}=t_j B_{ic},\qquad
\Delta B_{pj}=B_{cj}+t_j d_c.
```

Both formulas follow by (17) and the zero off-diagonal in (18).
Later triples can have changed diagonals. Write $`b_r`$ for the
change of $`\theta(h_r)`$ at any triple $`p<r\le v`$. Subtract
the two equations (19), map to the coordinate vectors and restrict.
With $`t=\sum_{j\in N(r)}t_j`$ the result is

```math
t(u_c+d_c g_p)+\mathbf1_{r=v}\eta_c g_p+
\sum_{\substack{p<k<r\\ k\text{ added at a triple}}}
 b_k\left(\sum_{j\in N(r)} t^{(k)}_j\right)\bar g_k
=b_r\bar g_r. \tag{22}
```

Here $`t^{(k)}`$ is the same recursion starting at $`k`$. Indeed
the row at $`k`$ starts with only its changed diagonal and extends
by pair sums and zeros. Rows at later pair additions have zero
restricted coordinate vector. The term at $`p`$ uses
$`\sum_{j\in N(r)}B_{cj}=0`$ for $`r<v`$, and (21) for $`r=v`$.

If two of the three $`u_c`$ coincide, the third is zero and
all $`d_c`$ vanish. In fact the two equal columns give a common
diagonal equal to their mutual entry, which is zero since
$`\theta(h_p)=0`$. Dot (22) with $`g_p`$. Inductively
$`b_r g_p^t\bar g_r=0`$ for $`r<v`$. At $`v`$ the right side
still vanishes since $`g_p^t x=0`$, leaving $`\eta_c=0`$.

Otherwise the three $`u_c`$ are distinct and nonzero. Work with
all three changes, one for each $`c`$. Project (22) modulo the
line through $`g_p`$. At the first $`r`$ with $`t=1`$ the three
left sides would be the three distinct nonzero classes of $`u_c`$,
while the right sides have at most two values. Indeed at each
preceding step with $`t=0`$ we get inductively
$`b_r\bar g_r=0`$ modulo this line. So $`t=0`$ throughout.
Using (22) itself now gives $`b_r\bar g_r=0`$ for $`r<v`$.
Dotting at $`v`$ with $`g_p`$ again gives $`\eta_c=0`$.

### Locating the neighbors of the first triple

Write $`N=N(v)`$. At most one member of $`N`$ was added at a
triple, since those rows of $`B`$ are zero and
$`\sum_{\{i,j\}\subset N}B_{ij}=1`$.

Suppose first that none was. If $`N`$ contains a vertex added
at a pair, let $`w`$ be the latest such vertex, with parents
$`a,b`$. Write $`N=\{w,r,s_0\}`$. By (19) the new linear form
is in the old span, so (20) holds. Remove steps after $`w`$ by
injectivity and read $`z_w^3`$ there. This gives

```math
g_a+g_b+g_r+g_{s_0}=0.
```

By (17) and (21) all coordinates of $`x`$ before $`w`$ are zero.
Hence $`g_r=g_{s_0}`$ and $`g_a=g_b`$. Distinct vertices with
equal vectors are either the original twins or include a vertex
added at a triple, so $`B_{ab}=0`$. But then
$`1=\eta_w=B_{ww}=B_{ab}`$, impossible. If all three neighbors
are initial, the table gives just one twin and two triangle
vertices, since the sum of the three mutual entries is one.

It remains that $`N=\{w,r,p\}`$ where $`p`$ was added at a triple.
Then $`B_{wr}=1`$. Since $`x^t x=1`$ and $`\eta_p=0`$, arrange
$`\eta_w=1,\eta_r=0`$. We have $`B_{ww}=0`$ by (21).
In the vector $`g_p`$ every coordinate belonging to an addition at
a pair with $`\eta_i=1`$ vanishes. Indeed recursively expanding
earlier triples uses only neighbors with $`\eta_i=0`$ by the
preceding argument.

If $`w`$ was added at a pair, $`y=x+g_w`$ is therefore supported
on the triangle. The triangle coordinate killed by $`\theta`$ has
a zero row throughout, so it is absent from $`x`$ by (21) and
from $`y`$ as well. Thus $`y^tAy=y^ty`$. But $`A g_p=0`$ gives

```math
1=B_{wr}=g_w^tAy=(x+y)^tAy=x^ty+y^ty=0,
```

a contradiction. Hence $`w`$ is initial. It must be a twin, since
the only triangle vertex of zero diagonal has a zero row.

In both cases $`x`$ is supported on the triangle and has odd weight.
Thus $`\eta_s=\eta_{s'}=1`$, which excludes both twins from all
earlier triples. This proves the claim.

### Keeping a coefficient of the squares

There are three choices of $`\theta`$. If any gives a nonzero
diagonal at a triple, its first occurrence must be at the **first**
triple using either twin. Choose a nonzero $`\theta`$ killing both
$`o`$ and the vector $`h_v`$ there, or just $`o`$ if there is
no such triple. By the claim all triple diagonals now vanish.

With these coefficient operations $`C`$ gives
$`\sum_i B_{ii}[z_i^2]`$. Initially this is nonzero by independence
of the three triangle squares. It stays nonzero by injectivity at
each step with new diagonal zero. At a pair with nonzero new
diagonal, cancellation would require $`[z_a+z_b]=0`$, hence
$`g_a=g_b`$. As above this forces $`B_{ab}=0`$, contrary to (17).
Thus $`C\ne0`$ at the end. $`\square`$

## Starting from an odd orientation count

**Theorem 38.** Suppose $`H`$ is 3-degenerate and there is a
specified vertex $`i`$ such that an odd number of orientations
of $`H`$ have indegree zero at $`i`$ and two at every other vertex.
Starting with $`H`$, add vertices arbitrarily at pairs and triples.
Then $`P_G`$ has a nonzero squarefree coefficient.

For example, take $`K_{3,3}`$ with an edge added within one part,
and take $`i`$ at one end of the added edge. All edges there
point out. The other end must receive one more edge from the
opposite part. There are three choices and each forces the rest.
This start has no $`K_5`$ minus an edge.

### Relations at a triple

Use the fourth-power quotient and brackets of Theorem 34. Write
$`D`$ for the ordinary graph polynomial just before adding $`w`$
at $`a,b,c`$. Put $`u=z_a+z_b`$, $`v=z_a+z_c`$, $`W=z_a+z_w`$,
and $`\Delta=uv(u+v)`$. In these coordinates the new polynomial is

```math
D\big(W^3+(u+v)W^2+uvW\big).
```

The change of coordinates preserves the fourth-power relations.
If $`[z_w]'`$ depends linearly on old linear forms, then $`D`$ is
divisible by $`\Delta`$ in the fourth-power quotient. Indeed the
multiplier giving the dependence can be taken to be $`W+u+v`$
by reading $`W^3`$. Hence
$`D(u^2+uv+v^2)=D\Delta=0`$. If instead $`[z_w^2]'`$ depends
linearly on old squares, the multiplier can be taken to be
$`W^2+uv`$, again by reading $`W^3`$. Hence
$`D\Delta=Du^2v^2=0`$. This gives

```math
D\in (u^3,v^3,\Delta).
```

Here are the two annihilator calculations. In each case expand
in $`u,v`$ with all other variables as coefficients. Killing
$`\Delta`$ leaves only multiples of $`u^2+uv+v^2`$ in degree
two, and in degree three it leaves the span of $`u^3,v^3,\Delta`$.
Degrees zero and one vanish. Both extra equations kill the
degree-two term. Killing $`u^2+uv+v^2`$ also kills the coefficients
of $`u^3,v^3`$, and in degree four leaves just the span of
$`u\Delta,v\Delta`$. All higher degrees are multiples of
$`\Delta`$. For the second calculation the ideal
$`(u^3,v^3,\Delta)`$ already contains all terms of degree four
or higher since $`u^2v^2=u\Delta+u^3v`$.

### What survives modulo cubes

Return to the original coordinates and reduce further modulo the
individual cubes. In the linear case the enlarged polynomial is
zero there. Indeed $`\Delta`$ times the three new edge factors
is the Vandermonde on four vertices. In the square case every
surviving term has exponent two at $`w`$. For instance

```math
(z_a+z_b)^3(z_w+z_a)(z_w+z_b)
=(z_a+z_b)^3z_w^2
```

modulo cubes, and likewise for $`v^3`$.

Consequently on any 3-degenerate graph with $`D_H`$ nonzero
modulo cubes the $`[z_i]`$ are independent. Otherwise take the
last vertex of a relation in a degeneracy order. Remove the later
vertices by injectivity. The last vertex needs three earlier
neighbors, and the linear case contradicts survival modulo cubes
even after restoring the later vertices. The same reasoning shows
that in any nonempty relation among $`[z_i^2]`$ the last member
has exponent two in **every** term surviving modulo cubes. Here
zero or one earlier neighbor gives independence by the leading
power, and two would give a linear dependence at its two neighbors.

### Applying the matrix argument

In Theorem 38 we have $`m(H)=2|V(H)|-2`$. Start the matrix of
Theorem 37 by taking the coefficient of all the edges of $`H`$,
so the entries are scalars from the beginning. Explicitly

```math
B_{ij}=\left[\prod_{k\in H}z_k^2\right] D_H z_i z_j,
```

where the brackets here indicate coefficient extraction. At
least one diagonal is nonzero by hypothesis. Thus $`D_H`$
survives modulo cubes, and $`\sum B_{ii}[z_i^2]\ne0`$. Indeed
each included vertex has exponent **zero** in some surviving
term, ruling out the relation just described.

Assume again that $`L`$ stays zero. Use one coordinate per starting
vertex and one per addition at a pair. The starting $`g_i`$ are now
all unit vectors by linear independence, and $`A`$ starts at $`B`$.
If there is a first triple addition with nonzero diagonal, (19)
through (22) apply unchanged, with no twin rows to cancel. In
particular $`\eta_c=0`$ for every neighbor at an earlier triple.

As in Theorem 37, at most one neighbor at this first triple was
added at a triple. If there is one, write the neighbors as
$`w,r,p`$ with $`p`$ added at a triple and $`\eta_w=1`$,
$`\eta_r=0`$. Now $`g_p`$ vanishes at **all** coordinates with
$`\eta_i=1`$, by expanding recursively to unit vectors. Thus
$`x=g_w+g_r+g_p=g_w`$ since the support of $`x`$ is precisely
those coordinates. This gives $`g_r=g_p`$ and $`B_{wr}=0`$,
contrary to $`B_{wr}=1`$.

With no such neighbor, the latest addition at a pair is excluded
by (20) exactly as in Theorem 37. The three neighbors must then
all be in $`H`$. By (19) the new linear form depends on old ones.
The relation uses just the three neighbors and the new vertex.
We can therefore remove all intervening steps by injectivity,
adding this triple directly to $`H`$ first. By the linear case
$`D_H`$ is divisible by their $`\Delta`$. But the product of
$`\Delta`$ with $`z_a z_b+z_a z_c+z_b z_c`$ has just the six terms
permuting exponents $`0,2,3`$. Thus the sum of the three mutual
entries of $`B`$ vanishes, again a contradiction.

So every new triple diagonal is zero. The last argument of
Theorem 37 now preserves the nonzero coefficient of $`C`$.
$`\square`$

## Several vertices of indegree zero

**Theorem 39.** Let $`I`$ be an independent set, $`S=V\setminus I`$
and $`d_i=|N(i)\cap I|`$ for $`i\in S`$. Suppose $`d_i\le2`$.
For each $`i`$ with $`d_i=2`$, join its two neighbors in $`I`$ by
an edge, keeping parallel edges. Suppose this multigraph admits
an order with at most two earlier edges at each vertex.
The following two conditions suffice for a nonzero squarefree
coefficient of $`P_G`$.

1. In some spanning subgraph, an odd number of orientations have
   indegree zero on $`I`$ and two on $`S`$.
2. In $`G`$ itself some indegree vector occurs an odd number of
   times, with entries zero on $`I`$, at most two on its neighbors
   and at most three elsewhere.

One orientation count in the whole graph can give both conditions.
Once they hold, we may add vertices at any pairs or triples in
$`S`$, including newly added vertices in $`S`$ as we go. Use just
two new edges in the first test and all new edges in the second,
always prescribing the full new degree as indegree.

For instance take $`I=\{v_1,\ldots,v_k\}`$ with cyclic indices,
$`k\ge3`$. For each $`j`$ add a triangle $`v_j x_j y_j`$ and the
edge $`x_j v_{j+1}`$. The auxiliary multigraph is a cycle. With
all edges pointing out of $`I`$, we must direct $`x_j y_j`$ toward
$`y_j`$ to get indegree two throughout $`S`$. This gives exactly
one orientation before any additions.

### Removing one vertex

Work over $`\mathbb F_2`$, with separate variables of fourth power
zero. Some can already have square zero. Write $`v`$ also for
the variable at the vertex being removed, with $`v^4=0`$. Let
$`A`$ be its neighbors' variables of fourth power zero and $`B`$
those of square zero. We claim that for $`|B|\le2`$,

```math
\prod_{b\in B}(v+b)\prod_{a\in A}(v+a)(P+v^2 Q)=0
\quad\Longrightarrow\quad
Q\in (b:b\in B)+(a^2:a\in A), \tag{23}
```

where $`P,Q`$ are independent of $`v`$. Other variables play no
role and may even be set to zero.

Write $`Y_j`$ for the coefficient of $`v^j`$ after omitting the
product over $`B`$. Put $`e=\prod_{a\in A}a`$, and write $`e_r`$
for the sum of products omitting $`r`$ elements of $`A`$. Then

```math
Y_0=eP,\qquad Y_1=e_1P,\qquad Y_2=eQ+e_2P.
```

Take constant terms in $`B`$, denoted by a bar. Always
$`\bar Y_0=0`$ by the coefficient of $`v^{|B|}`$. Thus
$`\bar P\in J=(a^3:a\in A)`$. It suffices to show
$`\bar Y_2\in J`$, since then $`e\bar Q\in J`$.

For $`|B|\le1`$ we have $`\bar Y_2=0`$ by the same calculation
two degrees higher. For $`B=\{b,c\}`$ put $`s=b+c`$ and $`p=bc`$.
The coefficients of $`v^2,v^3`$ give

```math
Y_0=sY_1+pY_2,\qquad Y_1=sY_2+pY_3.
```

Since $`s^2=sp=0`$ we get $`Y_0=pY_2`$. Take the coefficient
of $`b`$ with $`c`$ absent. In $`P`$ this coefficient lies in
$`J`$ since $`eP=pY_2`$. In $`Y_1=e_1P`$ it therefore also lies
in $`J`$, and the second equation identifies it with $`\bar Y_2`$.
This proves (23).

The limit of two in (23) is sharp. For $`A`$ empty and
$`B=\{b,c,d\}`$, take $`P=bc+bd+cd`$ and $`Q=1`$. Multiplication
by $`(v+b)(v+c)(v+d)`$ gives zero.

### Isolating a product of squares

Suppose $`F`$ is a linear combination of products of distinct
$`z_i^2`$ in the fourth-power quotient, and $`D_G F=0`$. Under
condition 2 the coefficient of $`\prod_{i\in I}z_i^2`$ in $`F`$
must vanish.

Indeed, go through $`I`$ in the specified order. At each step
factor out the edges incident to the current vertex $`v`$ from
the remaining graph polynomial. Apply (23), taking the coefficient
of $`z_v^2`$ in the remaining multiplier. We still have a zero
product after deleting $`v`$ and changing the bounds on its
neighbors. At the first visit to a neighbor we kill its square.
At a second visit we set it to zero. No third visit occurs,
and $`|B|\le2`$ counts the earlier edges at $`v`$.

At the end $`D_{G-I}`$ survives under these bounds by condition 2.
Indeed setting the variables of $`I`$ to zero in $`D_G`$ gives
$`D_{G-I}\prod_{i\in S}z_i^{d_i}`$. In the remaining multiplier
the constant term is the desired coefficient, so it is zero by
homogeneity of $`D_{G-I}`$.

Now take in (16) the coefficient of the product of the edges of
the subgraph in condition 1, with $`t=0`$. This is $`D_G F`$
where the coefficient of $`\prod_{i\in I}z_i^2`$ in $`F`$ is
the parity in condition 1. Indeed $`\prod_{i\in S}q_i`$ assigns
two edges to each such vertex. The coefficient is one, so the
product is nonzero. $`\square`$

## An integral image and its reduction modulo two

Choose a sign for each edge, writing it as $`ij`$ in that order.
Consider the homomorphism

```math
\phi:\mathbb Z[t_i:i\in V]\longrightarrow
     \mathbb Z[x_e:e\in E]/(x_e^2:e\in E),\qquad
t_i\longmapsto\sum_{ij\in E}x_{ij}-\sum_{ji\in E}x_{ji}.
```

Let $`A`$ be its image and $`A_k`$ the part of degree $`k`$. The
following question uses the list $`X_G`$ of vertex forms $`t_i`$
and edge forms $`t_i+t_j`$.

**Question.** In every degree $`k`$, do the products of $`k`$
distinct slots of $`X_G`$ span $`A_k/2A_k`$ under $`\phi`$?

Forming the image over the integers first is important. For instance,
if $`i`$ has two incident edges $`e,f`$, then $`\phi(t_i^2)`$ is
$`\pm2x_ex_f`$. Its class modulo $`2A_2`$ depends on whether
$`x_ex_f\in A_2`$.

For $`m=|E|`$ we have

```math
\phi(t^\alpha)=\alpha!\,[z^\alpha]D_G(z)\prod_{e\in E}x_e
\qquad (|\alpha|=m).
```

Indeed, assigning each edge to a variable $`t_i`$ chooses its head.
The factorials order the choices at each vertex. Thus $`A_m`$ is
generated by the product of all edge variables times the gcd of
the signed counts with their factorials. The valuation of that gcd
is exactly $`h`$ from the [parity question][parity]. In degree
$`m`$ an affirmative answer says that some squarefree coefficient
of $`P_G`$ has valuation $`h`$. Here we allow all choices of slots,
including ones whose omitted edges contain a cycle.

### Some degrees where spanning holds

For a vertex set $`S`$, write $`d(S)`$ for the number of edges
leaving it and $`\rho(S)=|S|+d(S)`$. Call $`S`$ even if it meets
each component of $`G`$ in an even number of vertices.

**Proposition.** Spanning holds in degree $`k`$ if every nonempty
even $`S`$ with $`\rho(S)<k`$ has at most $`|S|`$ internal edges.
It also holds if there is at most one nonempty even $`S`$ with
$`\rho(S)<k`$, regardless of its internal edges.

*Proof.* Work over $`\mathbb F_2`$ and set
$`\sum_{i\in C}t_i=0`$ for each component $`C`$, as we may do in
the image. The test directions in this quotient are precisely the
indicators of even sets. The [span lemma][cuts] works over this
field as well. Its proof uses only restriction and polynomial
division, with the parameter in the directional degree still an
indeterminate. The bound in direction $`S`$ is $`\rho(S)`$.

If $`\phi(t^\alpha)\ne0`$, its expansion assigns $`k`$ distinct
edges to endpoints. Thus $`\sum_{i\in S}\alpha_i\le e(S)+d(S)`$,
which bounds the directional degree even after passage to the
quotient. This proves the first assertion.

For the second, suppose there is one exceptional direction $`S`$.
Take $`i\in S`$. Simplicity gives
$`\deg(i)+1\le |S|+d(S)`$. Reduce the polynomial modulo
$`t_i^{\deg(i)+1}`$, which vanishes under $`\phi`$. In doing this
use $`t_i`$ as one coordinate and choose the other coordinates
vanishing on the indicator of $`S`$. The remainder has directional
degree at most $`\deg(i)`$ in that direction and degree at most
$`k`$ in all others. The span lemma applies. $`\square`$

The question also survives adding a leaf. At a new leaf $`v`$,
the new image is the old image with one square-zero variable
$`x`$ adjoined. Indeed $`t_v`$ maps to $`\pm x`$ and only one old
generator changes, by $`\mp x`$. The old products still span after
setting $`x=0`$. Multiplying old products by $`t_v`$ spans the
remaining part. Disjoint unions work by taking tensor products.

### Why the cut powers alone are insufficient

For each $`S`$ there is an integral relation

```math
\left(\sum_{i\in S}t_i\right)^{d(S)+1}=0,
```

since the sum maps to a signed sum of cut edges. If we impose just
these relations modulo two, spanning can already fail on $`K_6`$
in degree 15. Define $`\mu(t^\alpha)=1`$ over $`\mathbb F_2`$
exactly for the five sorted exponent strings

```text
011355   111255   111345   123333   033333
```

This functional vanishes on all degree-15 multiples of the cut
powers and all degree-15 sublist products. Here are reproducible
checks. Start each check with the 396 distinct permutations of
the strings. To apply $`\sum_{i\in S}t_i^b`$, replace each vector
by its copies with $`b`$ subtracted at one position in $`S`$,
discarding negatives and cancelling repeats in pairs.

1. For each nonempty $`S`$ apply the operation once for each
   power of two $`b`$ in the binary expansion of $`d(S)+1`$.
   This implements the cut power by squaring. The set becomes
   empty in every case.
2. For $`0\le s\le6`$, choose the first $`s`$ vertex slots, by
   symmetry. Omit any $`s`$ of the 15 edges. Apply the operation
   with $`b=1`$ for each chosen vertex and each retained edge.
   All 9,949 tests give the empty set.

But $`\mu`$ cannot descend to $`A_{15}/2A_{15}`$. For example,
$`t_5^5t_6^5`$ already maps to zero since only nine edges meet
these two vertices. The first string violates this relation.
The actual top degree on $`K_6`$ passes by the clique argument
in the parity question.

## Two square factors

Recall the [question about squares](#a-question-about-squares). Over
$`\mathbb F_2`$, write $`q_i=\sum_{e<f:\,e,f\ni i}x_ex_f`$, with
$`x_e^2=0`$. A homogeneous multilinear polynomial $`p(w)`$ of degree
$`k`$ belongs to $`W_k(G)`$ if $`p(z_1^2,\ldots,z_n^2)`$ is in the
span of the products of $`2k`$ distinct edge sums, modulo $`z_i^4`$.

**Proposition.** The map $`p\mapsto p(q)`$ is injective on $`W_k(G)`$
for $`k\le2`$ on every simple graph.

In particular, suppose $`D_G`$ survives modulo fourth powers
in characteristic two, and some surviving monomial has at
least $`m-4`$ odd exponents. In the argument for the square
question we can take $`U`$ of maximum size, giving at most
two square factors. Thus $`P_G`$ has a nonzero squarefree
coefficient, which suffices for arbitrary real lists.

*Proof.* Two restrictions on $`p`$ follow from membership. A set
$`S`$ indexing a nonzero coefficient of $`p`$ must admit a choice
of two edges at every vertex in $`S`$, with all chosen edges
distinct. Indeed, a term $`\prod_{i\in S}z_i^2`$ can only come
from such a choice. Also, replacing every $`z_i`$ by $`z_i+t`$
with $`t^4=0`$ fixes every edge sum in characteristic two. The
coefficient of $`t^2`$ in the translated polynomial therefore
gives $`\sum_i\partial_{w_i}p=0`$.

The constant case is immediate. For $`k=1`$, every vertex
of degree at least two has two incident edges whose product
occurs in just its own $`q_i`$, by simplicity. Vertices of
smaller degree have coefficient zero by the first restriction.

For $`k=2`$, write $`p_{ij}`$ for the coefficient of $`w_iw_j`$
and suppose $`p(q)=0`$. For each set of four edges, orient
them with indegrees two at two vertices and zero elsewhere.
The sum of $`p_{ij}`$ over those orientations, with $`i,j`$ the
two heads of indegree two, must be zero. We use three instances.

- On a forest there is at most one orientation with even
  indegrees. The parity prescribes each leaf edge, and deleting
  it updates the required parity at its other end. Thus any
  pair realized on a forest has coefficient zero.
- On a four-cycle the two opposite pairs have equal coefficients.
- On a triangle with an extra edge to a new vertex, the two
  pairs formed by the attachment vertex and one of the other
  triangle vertices have equal coefficients. The extra edge
  must point into the triangle, and there are two choices for
  the second edge at its head.

First consider adjacent vertices $`i,j`$ each of degree at
least three. Choose two edges at each, avoiding $`ij`$. Their
union is a forest if the pairs of other endpoints differ.
The only exception is when both have degree three and the same
two other neighbors $`a,b`$. The triangle rule makes $`p_{ij}`$
equal to all four coefficients from $`\{i,j\}`$ to $`\{a,b\}`$.
If either $`a`$ or $`b`$ has a neighbor outside these four
vertices, the corresponding pair with $`i`$ has a forest
witness by the same choice of two edges avoiding their common
edge. Otherwise the four vertices form a whole component.
Pairs involving $`i`$ and another component have coefficient
zero, either by choosing disjoint two-edge stars or because
the other vertex has degree less than two. The translation
equation at $`i`$ now sums three equal coefficients and
forces them to be zero.

For an adjacent pair with both degrees two there are only three
incident edges in their union, so its coefficient is zero.
In the case $`\deg(i)=2`$ and $`\deg(j)\ge3`$, use both edges at
$`i`$ and choose two at $`j`$ other than $`ij`$. This gives a
forest unless $`j`$ has degree three and is adjacent to the
other neighbor $`a`$ of $`i`$. In that case the triangle rule
gives $`p_{ij}=p_{ja}`$. If $`a`$ has degree at least three,
the previous case gives zero. If $`a`$ has degree two, its
neighbors are $`i,j`$. A nonadjacent pair has a forest witness
by taking two edges at each end, whenever both degrees are at
least two and their two sets of other endpoints can differ.
In particular, every possible nonadjacent pair involving
$`i`$ has such a witness, since no further vertex can share
its two neighbors $`a,j`$. Thus the translation equation
at $`i`$ reduces to $`p_{ij}=0`$.

Finally a nonadjacent pair can escape the forest test and
the degree restriction only when both vertices have degree
two with the same two neighbors $`a,b`$. The four-cycle gives
$`p_{ij}=p_{ab}`$. If $`a,b`$ are adjacent both have degree at
least three, so their coefficient is already zero. If they
are nonadjacent, their coefficient also vanishes by the forest
test unless both have degree two. This leaves a four-cycle
component. The translation equation at $`i`$ then has only
the one potentially nonzero term $`p_{ij}`$. This proves
injectivity. $`\square`$

### Removing bridges in every degree

Suppose $`ab`$ is a bridge of a connected graph, separating
graphs $`G_1,G_2`$ containing $`a,b`$ respectively. Use new
coordinates consisting of $`z_a`$, the bridge form $`z_b+z_a`$,
and the differences from $`z_a`$ or $`z_b`$ within their own
sides. The change of coordinates preserves the fourth-power
ideal in characteristic two. Every product of edge sums has
degree at most one in the bridge coordinate and is independent
of $`z_a`$ in these coordinates. The polynomial $`p(z^2)`$
has only even exponents in every new coordinate. Thus it uses
neither the bridge coordinate nor $`z_a`$.

Setting the bridge coordinate to zero deletes all products
using that bridge. The remaining span in the difference
coordinates is a tensor product of the two sublist spans.
Its intersection with the subspace of even monomials is the
tensor product of each span's intersection with the even
subspace. To see this, first impose even exponents in the
first set of variables by taking coefficients in a basis
for the span on the second side. Then impose even exponents
on the second side. Each of the two intersections defines the
same $`W_k`$ on its side, since the sublist span there is
independent of the root coordinate and the change preserves
the subalgebra of squares. Keep all pairs of degrees adding
to $`k`$.

After setting $`x_{ab}=0`$, the evaluation $`p\mapsto p(q)`$
becomes the tensor product of the two evaluation maps on
disjoint edge sets. Injectivity on both sides therefore gives
injectivity on the joined graph. Disconnected graphs have the
same tensor product argument without changing coordinates.

### Attaching a graph at one vertex

Let $`B`$ have a specified vertex $`a`$. Suppose for every $`d`$
the coefficients of $`p(q_B)`$ on monomials using at most one
edge incident to $`a`$ determine $`p\in W_d(B)`$. If injectivity
holds on $`H`$ in every degree, it persists when we attach $`B`$
to $`H`$ by identifying $`a`$ with any vertex of $`H`$.

In the difference
coordinates from $`z_a`$ on both sides, the edge forms of
$`H`$ and $`B`$ use disjoint variable sets. By the tensor product
argument above the new square space is the product of the two
old spaces, with degrees adding. Take a nonzero $`p`$ and
let $`d`$ be the largest degree on the $`B`$ side with a
nonzero tensor. Write that tensor as $`\sum_j f_j g_j`$ with
$`f_j\in W_{k-d}(H)`$ and basis elements $`g_j\in W_d(B)`$.

Only the evaluation of $`w_a`$ differs from its local
evaluation on each side. On $`H`$ the added terms use only
new edge variables incident to $`a`$. On $`B`$ we add
$`q_a^H+\ell_a^H\ell_a^B`$, where $`\ell_a`$ is the sum of
incident edge variables on its indicated side. Either new
term replacing $`q_a^B`$ has no $`B`$ variable away from $`a`$.

For $`d>0`$, extract the coefficients of the new monomials of
degree $`2d`$ with at least $`2d-1`$ edges away from $`a`$.
Terms of smaller degree on the $`B`$ side cannot supply that
many edges away from $`a`$. In the top degree, replacing
$`q_a^B`$ by an added term also leaves at most $`2d-2`$ such
edges. With no replacement on $`B`$ all $`2d`$ new variables
are already accounted for, so we keep just the constant part
in new variables on the $`H`$ side. The coefficients extracted
are therefore those of $`\sum_j f_j(q_H)g_j(q_B)`$. This tensor
has nonzero projection on the extracted monomials by the two
injectivity hypotheses. For $`d=0`$ set the new variables to
zero and apply injectivity on $`H`$.

### Cycles and small blocks

On a cycle of length $`l`$, its first $`l-1`$ edge forms
$`L_1,\ldots,L_{l-1}`$ are difference coordinates and the last
is their sum. In these coordinates a sublist product has at
most one squared variable in each monomial. So $`W_k(C)=0`$
for $`k\ge2`$. In degree two the sublist span contains every
$`L_i^2`$ by multiplying the last form by $`L_i`$ and subtracting
the other products. Thus $`W_1(C)`$ has basis $`w_a+w_i`$ for
$`i\in V(C)\setminus\{a\}`$.

For each $`i\ne a`$, the two-edge product $`q_i`$ uses at
most one edge incident to $`a`$ and is different from every
other vertex's product. The attachment test therefore holds
at every vertex of a cycle.

The rank check below also gives the attachment test at every
vertex of the diamond and $`K_4`$. Thus the square question
holds in every degree on graphs whose blocks are edges,
cycles, diamonds or copies of $`K_4`$. Here are the counts
for all 2-connected graphs of order at most six.

| Vertices | All roots pass | Some but not all pass | No root passes |
| ---: | ---: | ---: | ---: |
| 3 | 1 | 0 | 0 |
| 4 | 3 | 0 | 0 |
| 5 | 8 | 2 | 0 |
| 6 | 31 | 23 | 2 |

The two exceptions on six vertices are $`K_6`$ and $`K_6`$
minus one edge. For both, $`W_5`$ has dimension one and
the projection at every root has rank zero in that degree.

To reproduce either this check or the unrestricted test,
work over $`\mathbb F_2`$ separately for each degree $`d`$.
For each set $`F`$ of $`2d`$ edges, expand its product of edge
sums modulo fourth powers. Write the row of coefficients as
$`(O_F,E_F)`$, with the columns having an odd exponent first and
the columns having only even exponents last. Row reduction
with the odd columns first gives a basis of $`W_d`$ from the
nonzero rows whose odd part is zero. For a basis row with
even part $`u`$, the coefficient of the edge monomial $`x_F`$
in its evaluation is $`u\cdot E_F`$. Both sides count the same
orientations with indegrees two at the chosen vertices and
zero elsewhere. Compute the rank of this matrix, retaining
only sets $`F`$ with at most one edge at the specified root
for the attachment test. Compare the rank to the basis size.
The counts for the attachment test use `geng -qC n`.

For the unrestricted test, this gave full rank in every degree
for every connected 3-degenerate graph through eight vertices,
including the 9,307 on eight vertices. It also gave full rank
on the 608 2-connected 3-degenerate graphs on nine vertices
of minimum degree three and maximum degree four. The inputs
are `geng -qc n` and `geng -qC -d3 -D4 9` respectively, keeping
the graphs that can be emptied by repeatedly deleting a vertex
of current degree at most three.

### A limit of the two restrictions

On $`K_4`$ take $`p=\sum_{|S|=3}\prod_{i\in S}w_i`$.
It satisfies the translation equation and each triple can
receive two edges per vertex. In fact its complement is
a single source and the triangle on the triple can be directed
cyclically in either direction. The two orientations give
$`p(q)=0`$. But $`W_3(K_4)=0`$. There is just one six-edge
product, and it has the term with exponents $`0,1,2,3`$
from a transitive orientation, with coefficient one. Thus
the restrictions used for two square factors cannot replace
membership in $`W_k(G)`$ in higher degree.

## Subdividing edges in the square test

**Proposition.** Let $`B`$ be a simple graph. Replace every edge of
$`B`$ by a path of length at least two, with disjoint new internal
vertices, to obtain $`G`$. Then $`p\mapsto p(q_G)`$ is injective
on $`W_k(G)`$ in every degree.

We can also subdivide just a selection of edges, replacing each by
a path of length at least three. In that case it suffices that
injectivity in every degree holds on each $`B-A`$, where $`A`$
is any subset of the edges selected for subdivision.

### Difference coordinates along the paths

Call the vertices of $`B`$ old. On each new path $`e`$ choose an
edge to omit. Take as coordinates the old variables and the edge
sums $`s_{e,i}`$ along every path except at the omitted edge. These
are independent coordinates, by recovering the internal vertex
variables along the two arms from the old ends. The omitted edge
form is $`L_e+\sum_i s_{e,i}`$, where $`L_e=z_a+z_b`$ for the
old endpoints $`a,b`$. The fourth-power ideal is unchanged under
this linear change of coordinates in characteristic two.

In any sublist product, a path can supply at most one squared
coordinate, since only its omitted factor can repeat any $`s_{e,i}`$.
Consequently a pure square $`p(z^2)`$ in the sublist span has
an expansion of the form

```math
p(z^2)
=\sum_{A,\mathbf i}
  \left(\prod_{e\in A}s_{e,i_e}^2\right)
  r_{A,\mathbf i}(z_{\mathrm{old}}^2).
```

Here $`A`$ is a set of subdivided edges of $`B`$, and $`i_e`$
chooses one nonomitted edge on each indicated path. Each
$`r_{A,\mathbf i}`$ belongs to $`W_{k-|A|}(B-A)`$. Indeed, to
extract the indicated square on a selected path we must use just
its factor $`s_{e,i_e}`$ and its omitted factor, with coefficient
one. On an unselected path the constant term in the new coordinates
comes from either using no factor or taking $`L_e`$ in the omitted
factor. Unsubdivided edges supply their old factors. This gives a
sublist expansion on $`B-A`$.

### A highest-weight term

Assign auxiliary weights to edge variables, used only to order
monomials. At each old vertex $`a`$ give all its incident variables
one weight $`h_a`$, so $`q_a`$ is homogeneous of weight $`2h_a`$.
Choose the omitted edges and weights so that each of the two arms
of a path has weights increasing from its old end towards the
omitted edge. The omitted edge itself also has larger weight than
the preceding edge on either nonempty arm.

When every path has length at least two, use distinct $`h_a`$ and
omit the last edge from the lower-weight end on each path. The
boundary weights are then strictly ordered and we can interpolate
the others. For a partial subdivision into paths of length at least
three, use $`h_a=0`$ for every old vertex. Omit an edge between two
new vertices and increase the weights from zero on the boundary
edges up to a common positive weight at the omitted edge.

For each nonomitted edge, let its child be the internal vertex
farther from the old end of its arm. Evaluating $`s_{e,i}^2`$
in the square test gives $`q_{\mathrm{parent}}+q_{\mathrm{child}}`$.
The child contribution is a single pair of adjacent edge variables
on that path. Its weight is strictly larger than the weight of
the parent contribution. If the parent is old, the two weights
being compared are $`2h_a`$ and the sum of the first two edge
weights on the path. If it is new, compare the two overlapping
pairs of consecutive edges.

In the expansion of $`p`$, assign each term its weight with every
child contribution chosen. Take a term of largest such weight
and then smallest $`|A|`$. Every term using a parent contribution
has weight below this maximum. We obtain a nonzero monomial there
with two edge variables on each path in $`A`$, the chosen child
pair, and at most one variable on each unselected subdivided path.
The old factors must therefore be evaluated with all variables
on selected paths set to zero.

When every edge was subdivided, take one nonzero monomial of
$`r_{A,\mathbf i}`$ of the chosen weight. Its old vertices can
each choose two incident edges of $`B-A`$, all distinct, by
membership in the sublist span. Use the corresponding boundary
variables at the chosen ends. In the expanded graph the old
incident edge sets are disjoint, so the coefficient of this
monomial in the old evaluation is one and its old vertex set
is uniquely determined.

For a partial subdivision all old factors have weight zero,
so the entire $`r_{A,\mathbf i}`$ belongs to the chosen weight.
On unselected subdivided paths identify the two boundary variables
with the edge variable of $`B-A`$ and set any interior edge
variables to zero. The old evaluation then becomes
$`r_{A,\mathbf i}(q_{B-A})`$, which is nonzero by hypothesis.
Some monomial of the old evaluation therefore has nonzero
coefficient and uses at most one boundary variable on each
unselected path, since a product of both is killed by identification.

In either case adjoin the selected child pairs to this old
monomial. A competing term of the chosen weight must also use
only child contributions. Its selected paths must lie in $`A`$,
since any selected path needs two variables. By minimality of
$`|A|`$ it must use all of $`A`$, and each pair of variables
identifies the same child. The old contribution is exactly the
nonzero coefficient already found. This proves injectivity.

In particular a smallest connected counterexample to the square
test in all degrees cannot have a path of length at least three
with internal vertices of degree two and distinct, nonadjacent
ends. Compressing that path to one edge and deleting that edge
give the two smaller graphs required by the partial subdivision
case.

As a check, take connected base graphs on two through four
vertices. In the full case use lengths two or three. In the
partial case use lengths one or three, with at least one path
of length three. Keeping the expanded graphs with at most
twelve edges gave 79 full and 121 partial subdivisions,
counting the choices on a base graph separately. The
[rank check](#cycles-and-small-blocks) gave injectivity in
every degree in both families.

## Five neighbors on a subdivided star

**Proposition.** Let $`H`$ have a [rooted forest certificate][extend-forest]
whose forest $`F`$ is minimal under inclusion. Suppose a tree $`T`$
of $`F`$ is a subdivided star with center $`r`$. Add one vertex
$`v`$ with five neighbors, one on each of five different arms
of $`T`$. On at least three of these arms both the neighbor
and the tip are at odd distance from $`r`$. Then $`P_{H+v}`$
has a nonzero squarefree coefficient.

This allows the five neighbors to be in one color class of the
tree, for example if they are five tips of a star.

*Proof.* Choose the two targets so the three nontarget arms
have the required odd distances. Orient the target arms outwards
from $`r`$. On each nontarget arm orient the path from the
neighbor towards $`r`$ and its remaining tail towards the tip.
Orient the rest of $`F`$ arbitrarily. The product $`Q`$ of
head variables on $`F`$ and edge sums off $`F`$ still gives a
nonzero pairing with $`D_H`$. Indeed, reversing one head only
changes the sign of the pairing by minimality, as in
[Theorem 51][four-any].

Write $`t=z_v`$. Multiply $`Q`$ by $`t^5`$ and replace the
head factor $`z_j`$ at each target $`j`$ on the edge towards
it from $`r`$ by $`z_j+t`$. Call the result $`Q'`$. Its pairing
with $`D_{H+v}`$ is $`\pm5!\langle D_H,Q\rangle`$ by the
leading power of $`t`$. We check the [span lemma][cuts] on the
hyperplane $`t+\sum_i z_i=0`$, as in Theorem 51. The pairing
is unchanged by reducing modulo that linear form.

Directions with zero at $`v`$ satisfy the bound since the
old head factors use at most as many nonzero evaluations as
the old slots. In any other direction normalize the entry at
$`v`$ to one. For the old entries $`a_i`$, let $`U=\{i:a_i\ne0\}`$
and let $`c`$ count components of $`F[U]`$, including isolated
vertices. Let $`o`$ count forest edges directed out of $`U`$,
and $`b`$ the internal forest edges of $`U`$ with $`a_i+a_j\ne0`$.
As in Theorem 51, the old slots exceed the active factors of
$`Q`$ by $`c+o+b`$. Make a request for $`a_i=-1`$ at each
nontarget and for $`a_i=0`$ at each target. If $`s`$ requests
are met, the excess degree of $`Q'`$ is $`s-1-c-o-b`$.

Multiply the old entries on $`T`$ by alternating signs, with
sign one at $`r`$. Call the results $`p_i`$. A successful
nontarget has $`p_i=1`$. Follow its directed path towards $`r`$
and charge the first change in $`p`$, if any. This edge counts
in $`o`$ or $`b`$. If $`a_r=0`$, every successful nontarget
pays and there are at most two other successes. Since $`c\ge1`$,
the bound holds.

If $`a_r\ne0`$, each successful target pays for the first
change on the outward path from $`r`$ to its zero entry.
No two charges use the same arm. So there are at most three
unpaid successes. A positive excess degree requires $`c=1`$,
three unpaid successes and every edge counted in $`o+b`$
used by a charge. The three inward paths then alternate all
the way to their common center, where $`a_r=1`$.

The support is connected in $`F`$ and contains $`r`$. Thus
it consists of prefixes of the arms of $`T`$. Any charged
outward path ending at a successful target must leave the
support, so that exit counts in $`o`$. An internal change
before the exit would cost a second edge. Other arms have
no charged internal edge either. Therefore every prefix
alternates starting with $`-1`$ at distance one from $`r`$.
The three inward prefixes must continue to their tips. If a
prefix stopped at or beyond the nontarget but before its tip,
it would have an uncharged outward edge leaving the support.
The three tips have odd distance, so each of those prefixes
contributes $`-1`$. All other prefixes contribute at most zero.
The sum of the old entries is at most $`1-3=-2`$, contradicting
the hyperplane condition.
This proves the span bound and the proposition. $`\square`$

## Verification

[`lean/Hypergraph123.lean`][lean] imports the affine forms lemma from
[`Antimagic.lean`](../lean/Antimagic.lean). To check it from the repo root,
run

```sh
cd lean
lake build Antimagic
lake env lean -DwarningAsError=true Hypergraph123.lean
```

This standalone file is outside the default `Notes` target. In the
namespace `LittleGrasshopper.Hypergraph123`, `exists_choice_of_dense`
formalizes the reduction, `weak_list123` and `strong_list` prove Theorems
1 and 2, and `distinguish_intersecting` proves the dual form. The arguments
about sharpness, offsets in weak weightings, arbitrary signs, two weights
and Theorems 3, 4, 6–52, 54–59 and 61–70 are handwritten. Theorem 5
also uses the finite calculation above. Theorems 17, 18, 25, 34 and 35
include tables of exact calculations. The moment checks in Theorems
20, 22 and 26 are finite. Theorems 53 and 60 include finite
verifications through eleven and eight vertices respectively.
The connected sets in Theorem 71 use a check through nine vertices.

The experimental checks in [ties among largest offers][ties] and for
[transfer sets][transfers] use [`check_greedy_ties.cpp`][check-ties]
and [`check_transfers.cpp`][check-transfers]. The first checks the
seven-vertex example and repeats the random searches in the table.
The second runs the exact test on graphs from [`geng`][nauty]. From
the repo root run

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
clang++ -std=c++20 -O2 scripts/0003/check_transfers.cpp \
    -o build/check_transfers
geng -qc 3 | build/check_transfers 3 -2 -1 1
geng -qc 4 | build/check_transfers 3 -2 -1 1
geng -qc 5 | build/check_transfers 4 -2 -1 1
geng -qc 6 | build/check_transfers 8 -2 -1 1 | grep none | cut -d' ' -f1 |
    build/check_transfers 12 -2 -1 1
```

The arguments of `check_transfers` are $`K`$, the coordinate sum, and
twice the two thresholds. Each run prints the size of the remaining
set for each graph. The last command takes about ten minutes.

## References

1. Patrick Bennett, Andrzej Dudek, Alan Frieze and Laars Helenius,
   "[Weak and strong versions of the 1-2-3 conjecture for uniform
   hypergraphs][bdfh]," *Electronic Journal of Combinatorics* **23**(2)
   (2016), P2.46. Numbering follows the arXiv version.
2. Hehui Wu and Ningyuan Yang, "[Proof of the weighted permanent
   conjecture][wu]," preprint (2026).
3. Noga Alon, "[Combinatorial Nullstellensatz][alon]," *Combinatorics,
   Probability and Computing* **8** (1999), 7–29.
4. Maciej Kalkowski, Michał Karoński and Florian Pfender, "[The 1-2-3
   conjecture for hypergraphs][kkp]," *Journal of Graph Theory* **85**
   (2017), 706–715. Numbering follows the arXiv version.
5. Jarosław Grytczuk, "[From the 1-2-3 Conjecture to the Riemann
   Hypothesis][grytczuk]," Section 5 (2020).
6. Tsai-Lien Wong and Xuding Zhu, "[Total weight choosability of
   graphs][wz]," *Journal of Graph Theory* **66** (2011), 198–212.
7. Kecai Deng and Hongyuan Qiu, "[Every graph is uniform-span
   (2,2)-choosable: Beyond the 1-2 conjecture][dq]," preprint (2025).
8. Tsai-Lien Wong and Xuding Zhu, "[Permanent index of matrices associated
   with graphs][index]," *Electronic Journal of Combinatorics* **24**(1)
   (2017), P1.25.
9. Yufei Zhao, [*Probabilistic Methods in Combinatorics*][lll], Chapter 6,
   Theorem 6.1.7.
10. T. Wu, J. Luo and Y. Gao, "[Some results on total weight
    choosability][wlg]," preprint (2024).
11. Tsai-Lien Wong and Xuding Zhu, "[Total weight choosability of
    d-degenerate graphs][degenerate]," arXiv version (2015).
12. Olga Holtz and Amos Ron, "[Zonotopal algebra][zonotopal],"
    *Advances in Mathematics* **227** (2011), 847–894.
13. Tsai-Lien Wong, Daqing Yang and Xuding Zhu, "[List total weighting
    of graphs][wyz]," *Fete of Combinatorics and Computer Science*,
    Bolyai Society Mathematical Studies **20** (2010), 337–353.
14. L. Addario-Berry, K. Dalal, C. McDiarmid, B. A. Reed and A. Thomason,
    "[Vertex-Colouring Edge-Weightings][abdmrt]," Lemma 2.3 and
    Theorem 2.2.

[note]: ../notes/0003/list-1-2-3-conjecture.md
[two]: #two-weights-without-twins
[full]: two-weights-without-twins.md
[versions]: two-weights-without-twins.md#two-element-lists
[core]: #reducing-to-the-3-core
[gap-relations]: #short-relations-between-gaps
[one-fixed]: #one-fixed-label-for-a-common-gap
[extremes]: #avoiding-a-different-extreme-at-each-vertex
[independent-gap]: #adding-an-independent-set-to-a-common-gap
[bipartite]: #all-bipartite-graphs
[active]: #allowing-edges-on-the-active-side
[greedy]: #where-the-greedy-construction-can-stop
[ties]: #ties-among-largest-offers
[transfers]: #a-sufficient-condition-using-transfers
[margin]: #a-margin-on-the-fixed-side
[ten]: #ten-independent-cycles
[cuts]: #a-cut-criterion-for-arbitrary-lists
[parity]: #a-parity-question-about-orientations
[maxcut]: #using-the-edges-of-a-maximum-cut
[flow]: #independent-changes-from-a-flow
[four-odd]: #four-vertices-of-odd-degree
[missing]: #moving-a-missing-total
[two-offsets]: #two-offset-vectors
[ordered-sequence]: #choosing-the-order-during-the-sequence
[decreasing]: #decreasing-the-old-contributions
[unavoidable]: #unavoidable-totals-on-a-clique
[edges-first]: #choosing-the-new-edges-first
[attach-cliques]: #attaching-cliques-with-arbitrary-gaps
[attach-small]: #attaching-small-graphs
[attach-trees]: #separate-targets-on-trees-and-cycles
[attach-one-cycle]: #one-cycle-with-trees-attached
[two-differences]: #two-forbidden-differences-on-a-tree
[cut-cliques]: #cliques-on-one-side-of-a-cut
[unmatched]: #two-unmatched-vertex-labels
[four-any]: #four-arbitrary-neighbors
[adjacent]: #adding-two-adjacent-vertices
[eleven]: #eleven-vertices
[multipartite]: #complete-multipartite-graphs
[signed-orders]: #choosing-all-remaining-labels-at-a-vertex
[orders]: #orders-on-the-totals-of-a-bipartite-graph
[paired]: #adding-pairs-of-vertices
[split]: #separating-two-kinds-of-edge-gaps
[digits]: #assigning-comparisons-to-binary-digits
[fixed-bit]: #keeping-the-first-bit-fixed
[shift]: #multiplying-before-taking-coefficients
[trees4]: #induced-trees-in-4-regular-graphs
[four]: #maximum-degree-four
[three]: #three-earlier-neighbors
[possible]: #possible-ties-at-an-edge
[fixed-two]: #degree-two-on-the-fixed-side
[ratios]: #large-degree-ratios
[seven]: #degrees-at-most-three-against-degrees-at-least-seven
[average]: #averaging-with-prescribed-bits
[match-cut]: #matching-certificates-at-a-maximum-cut
[connected-unused]: #a-connected-set-of-unused-edges
[cone]: #adding-a-universal-vertex
[mix]: #mixing-two-and-three-earlier-neighbors
[part-three]: #one-part-of-maximum-degree-three
[pair-forest]: #choosing-pairs-in-a-forest
[second-bit]: #a-second-bit-with-mixed-edge-gaps
[cone-test]: #an-exact-parity-criterion-for-a-universal-vertex
[cone-four]: #a-universal-vertex-over-a-4-regular-graph
[extend-forest]: #extending-a-rooted-forest-certificate
[four-five]: #adding-four-or-five-neighbors
[orientation-functions]: #low-degree-functions-on-orientations
[local-level]: #one-edge-level-at-each-chosen-vertex
[two-pairs]: #two-possible-pairs-per-edge
[linear-test]: #a-linear-test-for-mixed-additions
[two-short]: #two-edges-short-of-the-maximum
[paths]: #routing-pairs-along-paths
[five-start]: #arbitrary-mixtures-starting-at-five-vertices
[odd-start]: #starting-from-an-odd-orientation-count
[several]: #several-vertices-of-indegree-zero
[integral-image]: #an-integral-image-and-its-reduction-modulo-two
[two-squares]: #two-square-factors
[subdivided-squares]: #subdividing-edges-in-the-square-test
[five-arms]: #five-neighbors-on-a-subdivided-star
[check12]: ../scripts/0003/check_list12.cpp
[check-ties]: ../scripts/0003/check_greedy_ties.cpp
[check-transfers]: ../scripts/0003/check_transfers.cpp
[nauty]: https://pallini.di.uniroma1.it/
[small]: #two-weights-with-small-intersections
[total]: #the-list-1-2-conjecture
[lean]: ../lean/Hypergraph123.lean
[bdfh]: https://arxiv.org/pdf/1511.04569v2#page=3
[wu]: https://arxiv.org/pdf/2612.29378v1
[alon]: https://web.math.princeton.edu/~nalon/PDFS/null2.pdf#page=2
[kkp]: https://arxiv.org/pdf/1308.0611#page=10
[kkp12]: https://arxiv.org/pdf/1308.0611#page=11
[grytczuk]: https://arxiv.org/pdf/2003.02887#page=10
[wz]: https://doi.org/10.1002/jgt.20500
[dq]: https://arxiv.org/abs/2506.14253v8
[index]: https://arxiv.org/pdf/1510.00810
[lll]: https://yufeizhao.com/pm/6.pdf#page=3
[wlg]: https://arxiv.org/abs/2403.01492
[degenerate]: https://arxiv.org/pdf/1510.00809#page=13
[zonotopal]: https://arxiv.org/pdf/0708.2632#page=28
[wyz]: https://www.math.nsysu.edu.tw/~zhu/papers/total-weight-choosability/list-total-weighting-WYZ.pdf#page=7
[abdmrt]: https://problab.ca/louigi/papers/edgeweight.pdf#page=3
