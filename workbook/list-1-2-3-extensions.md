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
- [A density bound for List 1-2](#a-density-bound-for-list-1-2)
- [Reducing to the 3-core](#reducing-to-the-3-core)
- [Five independent cycles](#five-independent-cycles)
- [Ten independent cycles](#ten-independent-cycles)
- [A cut criterion for arbitrary lists](#a-cut-criterion-for-arbitrary-lists)
- [Using the edges of a maximum cut](#using-the-edges-of-a-maximum-cut)
- [Complete multipartite graphs](#complete-multipartite-graphs)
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
to two. The [density argument](#a-density-bound-for-list-1-2) covers
maximum average degree below $`28/9`$. The [3-core argument][core]
covers cliques and cubic components with arbitrary additions of
vertices having at most two earlier neighbors. It also lets us verify
the conjecture for [up to ten independent cycles][ten]. A different
[cut criterion][cuts] covers some dense graphs, including every clique
with a matching removed. On any graph, [a maximum cut][maxcut] supplies
enough edge variables to handle all inequalities within the two sides.
There is also a direct [maximization argument][multipartite] for all
complete multipartite graphs.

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

In the ordinary graph polynomial take leading powers at vertices off
the cycle, in decreasing order of distance to it. Each has a later
neighbor and hence exponent at most two. On the cycle ask for exponent
one everywhere. If there is a chord, increase the exponent at one of
its endpoints $`p`$ to two. The two cyclic orientations, with the chord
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
and Theorems 3, 4 and 6–8 are handwritten. Theorem 5 also uses the
finite calculation above.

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

[note]: ../notes/0003/list-1-2-3-conjecture.md
[two]: #two-weights-without-twins
[full]: two-weights-without-twins.md
[versions]: two-weights-without-twins.md#two-element-lists
[core]: #reducing-to-the-3-core
[ten]: #ten-independent-cycles
[cuts]: #a-cut-criterion-for-arbitrary-lists
[maxcut]: #using-the-edges-of-a-maximum-cut
[multipartite]: #complete-multipartite-graphs
[check12]: ../scripts/0003/check_list12.cpp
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
