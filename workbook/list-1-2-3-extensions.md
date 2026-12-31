# Beyond List 1-2-3

- [Introduction](#introduction)
- [The List 1-2 Conjecture](#the-list-1-2-conjecture)
- [Working on one topic](#working-on-one-topic)
- [Topics](#topics)
- [Shared terms](#shared-terms)
- [Results used across topics](#results-used-across-topics)
- [Verification](#verification)

## Introduction

By the [List 1-2-3 theorem][note], in a graph without isolated edges we can
label each edge from its own list of three real numbers so that adjacent
vertices have different sums of incident labels. This workbook extends the
theorem in two directions.

- **Hypergraphs.** Can we label the edges so that the vertex sums within each
  edge are not all equal, or are even all different? There are list versions
  [with three and more
  choices](list-1-2-3-extensions/hypergraphs.md#weak-weightings) per edge. The
  closest question is whether [two
  weights](list-1-2-3-extensions/two-weights.md#two-weights-without-twins)
  suffice when no two vertices lie in exactly the same edges.
- **Graphs with vertex labels.** The closest target is the [List 1-2
  Conjecture][total]. Give each vertex two choices and reduce each edge list
  from three choices to two. This is open, and most of the files are about it.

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
2. **Can we lift a coefficient through one vertex deletion?** The [inclusion
   after Theorem
   31](list-1-2-3-extensions/forest-certificates.md#a-question-about-deleting-one-vertex)
   would preserve a rooted forest certificate at every step. A different
   sufficient condition is [equation (28)][connected-unused] on every
   connected graph. It passes through nine vertices. The extra connectedness
   makes this a stronger demand than finding a squarefree coefficient. Failure
   of either test would still leave the original conjecture open.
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

## Working on one topic

The results are split by topic, so that you only need to read this file
and the file of the topic you are working on.

- Each topic file starts with an overview of its results and names the main
  results from other topics that it builds on.
- Follow a link into another topic only for a statement you need, and read
  just that section. `grep -n '^##' FILE` lists the sections of a file with
  their line numbers.
- Put new work in the file of its topic. Before changing a statement, look
  for its uses. `grep -rnF '#SECTION' workbook/list-1-2-3-extensions*` finds
  the links to its section, and the labels defined for them at the end of
  the files. Then search for those labels and for the theorem number.
- Theorem numbers are shared by all files. The tables below show where each
  theorem is. A new theorem gets the next number after the largest one, which
  you can find with

  ```sh
  grep -rhoE '^\*\*Theorem [0-9]+' workbook/list-1-2-3-extensions |
      sort -k2n | tail -1
  ```
- Equation numbers only have to be unique within a file.
- When the results change, update the overview of the topic file, and also
  the line in the tables below if it no longer fits. Proofs do not belong in
  this file.
- The programs are in `scripts/0003`. Describe how to run them, and what they
  found, in the file of the topic.
- Numbers in brackets refer to one
  [bibliography](list-1-2-3-extensions/references.md) shared by all files. Add
  new entries at its end and do not renumber the old ones.

## Topics

**Hypergraphs**

| Topic | Theorems | Read it for |
| :--- | :--- | :--- |
| [Weak and strong lists](list-1-2-3-extensions/hypergraphs.md) | 1, 2 | the affine forms lemma, sums not all equal or all different within each edge, offsets, negative labels, the Lean file |
| [Two weights](list-1-2-3-extensions/two-weights.md) | | twin-free uniform hypergraphs with bounded degrees or small intersections |

**List 1-2 for families of graphs, with arbitrary lists**

| Topic | Theorems | Read it for |
| :--- | :--- | :--- |
| [Bipartite graphs and greedy](list-1-2-3-extensions/greedy.md) | 40, 45 | all bipartite graphs with one side fixed, a polynomial-time algorithm, the greedy construction on any graph and its ties |
| [Density and the 3-core](list-1-2-3-extensions/three-core.md) | 3–5 | average degree below $`28/9`$, cliques and cubic components in the 3-core, up to ten independent cycles, calculations modulo three on trees and cycles |
| [Maximum degree four](list-1-2-3-extensions/degree-four.md) | 15–17 | induced trees in 4-regular graphs, deleting vertices with raises and decreases, a cut inequality |
| [3-degenerate graphs](list-1-2-3-extensions/three-degenerate.md) | 18, 25, 27, 34–39 | adding vertices with two or three earlier neighbors, which starting graphs work, expansion and path criteria |
| [Universal vertices](list-1-2-3-extensions/universal-vertex.md) | 24, 29, 63, 64 | cones over 2-degenerate, cubic and 4-regular graphs, a ring for the parity test |
| [Rooted forest certificates](list-1-2-3-extensions/forest-certificates.md) | 30, 31, 46, 50–53 | adding a vertex with up to five neighbors or two adjacent vertices, all graphs on at most eleven vertices, functions on orientations |
| [Multipartite graphs](list-1-2-3-extensions/transfers.md) | 8 | maximizing over an order, transfer sets, choosing all remaining labels at a vertex |
| [Gaussian integrals](list-1-2-3-extensions/gaussian-integrals.md) | 10, 20–22, 26 | adding pairs of vertices, bipartite graphs with one side of degree at most three or with large degree ratios |

**Extending a solution to a larger graph**

| Topic | Theorems | Read it for |
| :--- | :--- | :--- |
| [Adding a vertex](list-1-2-3-extensions/new-vertex.md) | 48, 54–56, 65 | several totals at the new vertex, solving the old graph for changing offsets, two forbidden differences on a forest |
| [Attaching graphs](list-1-2-3-extensions/attachments.md) | 57–62 | attaching cliques, graphs of order at most eight and graphs with one cycle, forbidden totals |

**Conditions on the lists**

| Topic | Theorems | Read it for |
| :--- | :--- | :--- |
| [Common gap](list-1-2-3-extensions/common-gap.md) | 66–69 | fixing one label, forbidding extremes, adding an independent set |
| [Tests on the gaps](list-1-2-3-extensions/gap-relations.md) | 19, 33 | relations between the gaps of a counterexample, bounds for integer gaps, which pairs of vertex labels can tie |
| [Flows and residues](list-1-2-3-extensions/residues.md) | 41–44, 47 | odd gaps with few vertices of odd degree or with three colors, prescribed residues |
| [Gaps on bipartite graphs](list-1-2-3-extensions/bipartite-gaps.md) | 9, 11, 12, 28, 32, 49 | orders on the totals, separating odd and even gaps, the problem with choices on one side, cliques on one side |
| [Binary digits](list-1-2-3-extensions/binary-digits.md) | 13, 14, 23, 70, 71 | rank tests by 2-adic valuation, prescribed bits, certificates on the internal edges of a cut |

**Tools for squarefree coefficients**

| Topic | Theorems | Read it for |
| :--- | :--- | :--- |
| [Cut criterion](list-1-2-3-extensions/cut-criterion.md) | 6, 7 | the span lemma, the pairing $`\langle D_G,Q\rangle`$, dense graphs, the edges of a maximum cut |
| [Coefficient tests](list-1-2-3-extensions/coefficient-tests.md) | | the parity question about orientations, an interpolation test, tests modulo a prime, the question about squares |
| [Squares](list-1-2-3-extensions/squares.md) | | spanning modulo two in every degree, two square factors, subdivided graphs |

## Shared terms

These terms and symbols are used in several topics. The links go to their
definitions. Any other special term is defined in the file that uses it.
Letters such as $`F`$, $`H`$, $`S`$, $`W`$ and $`q_i`$ have different
meanings in different sections.

- $`G`$ has $`n`$ vertices and $`m`$ edges. $`e(A)`$ is the number of edges
  inside $`A`$ and $`e(A,B)`$ the number between disjoint sets $`A,B`$.
- A *slot* is a vertex or an edge, with its own list. For two choices, the
  smaller is *low* and the larger is *high*. Their difference is the *gap*,
  usually written $`b_v`$ at a vertex and $`a_e`$ at an edge.
- The *total* $`s_v`$ is the label at $`v`$ plus the labels of its edges.
  An *offset* is a fixed real number added to it. We can absorb the low
  labels into the offsets.
- $`P_G`$, or just $`P`$, is the product of the differences of adjacent totals
  [above](#the-list-1-2-conjecture). A *squarefree coefficient* belongs to a
  product of distinct slot variables. If some squarefree coefficient is
  nonzero then $`G`$ is
  [*good*](list-1-2-3-extensions/three-core.md#a-density-bound-for-list-1-2),
  and List 1-2 holds on $`G`$ for arbitrary lists and offsets.
- $`D_G=\prod_{ij\in E}(z_i-z_j)`$ is the ordinary graph polynomial. The list
  $`X_G`$ consists of the forms $`z_i`$ for vertices and $`z_i+z_j`$ for
  edges, and $`\mathcal P(X)`$ is the [span of the products of
  sublists](list-1-2-3-extensions/cut-criterion.md#a-span-of-products) of
  $`X`$. The
  [*pairing*](list-1-2-3-extensions/cut-criterion.md#pairing-a-polynomial-with-itself)
  is $`\langle f,g\rangle=(g(\partial)f)(0)`$.
- $`c_\alpha=[z^\alpha]D_G`$ is a [signed
  count](list-1-2-3-extensions/coefficient-tests.md#a-parity-question-about-orientations)
  of the orientations with indegree vector $`\alpha`$.
- $`X_i`$ lists the variables of the edges at $`i`$. In the [parity
  tests](list-1-2-3-extensions/three-degenerate.md#products-of-pairs-of-incident-edges),
  $`\ell_i`$ is their sum and $`q_i=e_2(X_i)`$ is the sum of the products of
  pairs.
- $`v_2`$ is the exponent of two in an integer. Gaps are odd or even in a
  *common unit* if they are such integer multiples of one real number.
- For a cut, the edges between the two sides are *crossing* and the others
  are *internal*.
- The [*3-core*](list-1-2-3-extensions/three-core.md#reducing-to-the-3-core)
  is the largest induced subgraph of minimum degree at least three.
- When vertices are added in an order, the *earlier neighbors* of a vertex are
  those already present. A graph is *$`k`$-degenerate* if some order gives
  each vertex at most $`k`$ of them. To add *at a pair* or *at a triple* is to
  add a vertex with those two or three earlier neighbors.
- A [*rooted forest
  certificate*](list-1-2-3-extensions/forest-certificates.md#extending-a-rooted-forest-certificate)
  is a nonzero squarefree coefficient that omits the edges of a spanning
  forest and uses the labels of all vertices except one root per tree.
- The
  [*cone*](list-1-2-3-extensions/universal-vertex.md#an-exact-parity-criterion-for-a-universal-vertex)
  over $`H`$ is $`H`$ with one new vertex adjacent to all of its vertices.
- A [*spare edge*](list-1-2-3-extensions/greedy.md#keeping-a-spare-edge) at
  $`v`$ is a low edge $`vw`$ with $`s_v>s_w`$. An
  [*offer*](list-1-2-3-extensions/greedy.md#the-rule) is a total that an
  unfinished vertex could take in the greedy construction.

## Results used across topics

| Result | Where |
| :--- | :--- |
| Affine forms lemma | Weak and strong lists, [The affine forms lemma](list-1-2-3-extensions/hypergraphs.md#the-affine-forms-lemma) |
| Theorem on bipartite graphs and its margin | Bipartite graphs and greedy, [All bipartite graphs](list-1-2-3-extensions/greedy.md#all-bipartite-graphs) and [A margin on the fixed side](list-1-2-3-extensions/greedy.md#a-margin-on-the-fixed-side) |
| Injectivity modulo cubes | Density and the 3-core, [Connected sets of negative weight](list-1-2-3-extensions/three-core.md#connected-sets-of-negative-weight) |
| Pairing calculations on trees, cycles and cliques | Density and the 3-core, [The rank calculation](list-1-2-3-extensions/three-core.md#the-rank-calculation), [Cycles of cubic vertices](list-1-2-3-extensions/three-core.md#cycles-of-cubic-vertices) and [Cliques](list-1-2-3-extensions/three-core.md#cliques) |
| Conditions on the 3-core | Density and the 3-core, [Two sufficient conditions](list-1-2-3-extensions/three-core.md#two-sufficient-conditions) |
| Span lemma | Cut criterion, [A span of products](list-1-2-3-extensions/cut-criterion.md#a-span-of-products) |
| Coefficients as pairings | Cut criterion, [Pairing a polynomial with itself](list-1-2-3-extensions/cut-criterion.md#pairing-a-polynomial-with-itself) |
| Maximum cut theorem | Cut criterion, [Using the edges of a maximum cut](list-1-2-3-extensions/cut-criterion.md#using-the-edges-of-a-maximum-cut) |
| Parity test at odd positions | Coefficient tests, [An arbitrary set of odd positions](list-1-2-3-extensions/coefficient-tests.md#an-arbitrary-set-of-odd-positions) |
| Question about squares | Coefficient tests, [A question about squares](list-1-2-3-extensions/coefficient-tests.md#a-question-about-squares) |
| Ring test | Universal vertices, [A ring for the parity test](list-1-2-3-extensions/universal-vertex.md#a-ring-for-the-parity-test) |
| Splitting rule | Maximum degree four, [A rule for splitting the graph](list-1-2-3-extensions/degree-four.md#a-rule-for-splitting-the-graph) |
| Problem on one side | Gaps on bipartite graphs, [A problem with choices on one side](list-1-2-3-extensions/bipartite-gaps.md#a-problem-with-choices-on-one-side) |
| Positive coefficient argument | Tests on the gaps, [Possible ties at an edge](list-1-2-3-extensions/gap-relations.md#possible-ties-at-an-edge) |
| Graphs on at most eleven vertices | Rooted forest certificates, [Eleven vertices](list-1-2-3-extensions/forest-certificates.md#eleven-vertices) |

## Verification

Theorems 1 and 2 are [proved in
Lean](list-1-2-3-extensions/hypergraphs.md#verification). The other arguments
are handwritten, and some of them use finite calculations.

- Theorem 5 uses a [computer
  search](list-1-2-3-extensions/three-core.md#reproducing-the-check). Theorems
  53 and 60 include finite verifications through eleven and eight vertices
  respectively. The connected sets in Theorem 71 use a check through nine
  vertices.
- Theorems 17, 18, 25, 34 and 35 include tables of exact calculations.
- The moment checks in Theorems 20, 22 and 26 are finite.

[note]: ../notes/0003/list-1-2-3-conjecture.md
[gap-relations]: list-1-2-3-extensions/gap-relations.md#short-relations-between-gaps
[bipartite]: list-1-2-3-extensions/greedy.md#all-bipartite-graphs
[ties]: list-1-2-3-extensions/greedy.md#ties-among-largest-offers
[transfers]: list-1-2-3-extensions/transfers.md#a-sufficient-condition-using-transfers
[cuts]: list-1-2-3-extensions/cut-criterion.md#a-cut-criterion-for-arbitrary-lists
[ordered-sequence]: list-1-2-3-extensions/new-vertex.md#choosing-the-order-during-the-sequence
[eleven]: list-1-2-3-extensions/forest-certificates.md#eleven-vertices
[multipartite]: list-1-2-3-extensions/transfers.md#complete-multipartite-graphs
[four]: list-1-2-3-extensions/degree-four.md#maximum-degree-four
[match-cut]: list-1-2-3-extensions/binary-digits.md#matching-certificates-at-a-maximum-cut
[connected-unused]: list-1-2-3-extensions/binary-digits.md#a-connected-set-of-unused-edges
[paths]: list-1-2-3-extensions/three-degenerate.md#routing-pairs-along-paths
[two-squares]: list-1-2-3-extensions/squares.md#two-square-factors
[total]: #the-list-1-2-conjecture
