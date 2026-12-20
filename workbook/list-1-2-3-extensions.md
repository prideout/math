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
- [Verification](#verification)
- [References](#references)

## Where to start

I'd start with [two weights without twins][two]. It asks whether, on
sufficiently large uniform edges, excluding vertices with identical
incidences lets us drop the third weight from the palette $`\{1,2,3\}`$.
We get two partial results below. Bounded vertex degrees allow even
arbitrary two-element lists. With [small intersections][small] we can
use $`\{1,2\}`$ with no degree bound. The case to tackle next combines
high degrees and large intersections.

For ordinary graphs the closest target is the [List 1-2 Conjecture][total].
Give each vertex two choices and reduce each edge list from three choices
to two. The polynomial method below works for connected graphs with
$`n`$ vertices and at most $`n+4`$ edges.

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

**Next case.** Large intersections can leave very few vertices with their
own independent labels. Try replacing the selection of $`M`$ vertices
by a rank bound on the remaining columns after conditioning. The issue
is to control what rank is lost when several labels are forced.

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

### Connected graphs with at most five independent cycles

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

**Next calculation.** For $`m=n+5`$ the two deletions leave total vertex
bound $`|E(H)|-2`$, one short even on the full product. A third deletion
needs to use a vertex with positive remaining bound. Dense graphs such
as $`K_5`$ already require a different choice of reductions, since every
adjacent pair has three common neighbors.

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
about sharpness, the weak bound with offsets, arbitrary signs, two weights
and vertex deletion are handwritten.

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

[note]: ../notes/0003/list-1-2-3-conjecture.md
[two]: #two-weights-without-twins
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
