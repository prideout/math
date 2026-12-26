# Graceful sliding

- [Introduction](#introduction)
- [Forests with a missing length](#forests-with-a-missing-length)
- [Locks involving the unit edge](#locks-involving-the-unit-edge)
- [Staircases and token classes](#staircases-and-token-classes)
- [The homology reduction](#the-homology-reduction)
- [Eliminating a color](#eliminating-a-color)
- [Induction from both ends](#induction-from-both-ends)
- [Graceful labelings by doubling](#graceful-labelings-by-doubling)
- [Computational evidence](#computational-evidence)
- [References](#references)

## Introduction

Write $`[a,b]`$ for the integer interval from $`a`$ to $`b`$. An edge
$`\{i,j\}`$ on $`[0,N]`$ has length $`\lvert i-j\rvert`$. A *gracefully
labeled tree* on these labels uses each length $`1,\ldots,N`$ exactly once.
A *slide* replaces one edge by another of the same length and leaves a tree.
Write $`\mathcal S_N`$ for the graph of these trees and slides.

**Kotzig's sliding conjecture.** *For every $`N\ge1`$, the graph
$`\mathcal S_N`$ is connected.* The question is attributed to Kotzig in
[[1, §1.2.3]][ref]. It concerns all graceful labelings on a fixed label set,
including labelings of different tree shapes. The source project reports
exhaustive verification through **20 vertices** [[2]][ref]. The general
conjecture is open in that project.

The edge $`e_c=\{p_c,p_c+c\}`$ of length $`c`$ is represented by its lower
endpoint $`p_c`$. For four vertices the whole slide graph is the path

```math
(0,0,0)\ \longleftrightarrow\ (1,0,0)\
\longleftrightarrow\ (1,1,0)\ \longleftrightarrow\ (2,1,0).
```

The first and last vectors give the stars at 0 and 3. In general, to slide
$`e_c`$, choose a pair of length $`c`$ crossing the cut of $`T-e_c`$. The
unique longest edge $`\{0,N\}`$ stays fixed. For $`N\ge2`$, write $`A`$
for the component of $`T-e_1`$ that avoids the two extremes. The unit pairs
just below $`\min A`$ and just above $`\max A`$ both cross the cut, so a unit
slide is always available.

The exact reduction to [unit-edge locks](#locks-involving-the-unit-edge)
and the sufficient condition in [one homology group](#the-homology-reduction)
give two ways to attack connectivity. When $`N`$ is odd, the homology group
can also be presented by eliminating the edges of length two.

## Forests with a missing length

For $`D\subseteq[1,N]`$, let $`G_D`$ be the graph of forests on $`[0,N]`$
with one edge of each length in $`D`$ and no others. Two forests are adjacent
if they differ in one edge.

**Theorem.** *If $`D\subsetneq[1,N]`$ then $`G_D`$ is nonempty and connected.*
The following common-extension proof is from [[3, §3]][ref].

Fix $`j\ge1`$ and take $`D'\subseteq[j+1,N]`$. A forest of lengths $`D'`$
has at least $`j+1`$ components. Since the length-$`j`$ edges form $`j`$
residue-class paths, some length-$`j`$ edge joins two of its components.
In particular, an acyclic choice of all the longest lengths extends to a
gracefully labeled tree by adding lengths in descending order.

To lift an adjacency of $`G_{D'}`$, we need one length-$`j`$ edge that works
on both sides. Write the adjacent forests as $`F=\Psi+e`$ and
$`F'=\Psi+e'`$, and let $`q`$ be the number of components of $`F`$. On the
$`q+1`$ components of $`\Psi`$, merge the ends of each of $`e,e'`$. Any
length-$`j`$ edge across the resulting partition is legal in both forests.
There are at least $`q-1`$ blocks, so one exists when $`q\ge j+2`$, or when
$`e,e'`$ merge the same two components.

The only other case is $`D'=[j+1,N]`$. Suppose $`j\ge2`$ and no common
extension exists. Then the $`j`$ blocks of the merged partition must be the
$`j`$ residue classes. Any block untouched by the merges is a component of
$`\Psi`$ and must be a singleton. In a class of size $`s\ge2`$ a tree would
need $`s-1`$ different lengths from $`2j,3j,\ldots,(s-1)j`$. If there is
an untouched block, its size one forces all residue classes to have at most
two vertices. This rules out merging three components into a block, and
forces a merge of two singleton components to use the unavailable length
$`j`$. If there is no untouched block, then $`j=2`$ and the merges are
disjoint. All edges of $`\Psi+e+e'`$ would stay within parity classes, although
$`3\in D'`$. This proves common extension except possibly at $`j=1`$ with
$`D'=[2,N]`$.

Now induct by adjoining $`j=\min D`$ to $`D'=D\setminus\{j\}`$. Completions
of any one forest form a clique, and the common extension lifts every step
of a path in $`G_{D'}`$. The sole exception to the common-extension argument
occurs when the resulting set of lengths is all of $`[1,N]`$.

As a consequence, any two gracefully labeled trees on $`[0,N]`$ are joined
by same-length exchanges through forests if the extra label $`N+1`$ is
allowed. The missing length on the larger interval is $`N+1`$.

## Locks involving the unit edge

Delete the unit edge from a gracefully labeled tree. Every forest in
$`G_{[2,N]}`$ occurs, since the path of unit pairs crosses its two components.
Each fibre of this projection is a clique. An exchange in $`G_{[2,N]}`$
lifts to a single slide exactly when the two forests admit a common unit
edge.

To describe the obstruction, take a forest $`\Phi`$ using every length
except 1 and $`d`$. It has three components. A completion chooses one join
between components of each missing length, with the two joins distinct.
The graph of completions under slides of these two lengths is disconnected
exactly when the two sets of available joins coincide and have size two.
Call such a forest *locked*. Indeed, for equal sets of size three, the ordered
pairs of distinct joins form a six-cycle. If the sets differ, use a join
available in one set only to connect every completion by changing one
coordinate at a time. A singleton set fixes one of the joins.

**Equivalent problem.** *For every locked forest, the two ways to assign its
joins to the missing lengths are connected in the full slide graph.* A
component cut in $`\mathcal S_N`$ would project to a cut in the connected
$`G_{[2,N]}`$. A projected edge crossing the cut must have completions on
opposite sides. Those completions can differ only in lengths 1 and $`d`$,
so their common forest is locked. Conversely, connectivity would join all
completions. The same reduction works with length 2 in place of the unit
edge, since a forest missing only length 2 contains a unit edge and hence
its two components cannot be the parity classes. [[3, §4]][ref]

**Test case.** On $`[0,6]`$, abbreviate $`\{i,j\}`$ as $`ij`$. The forest
$`\Phi=\{06,05,26,03\}`$ is locked for 1 and 2. Its two classes contain
$`T=\Phi+\{13,34\}`$ and $`T'=\Phi+\{24,01\}`$. Both missing lengths can
attach each of the singleton components $`\{1\}`$ and $`\{4\}`$ to the
large component. Neither length joins the two singletons directly.
Even freeing any one additional length leaves $`T`$ and $`T'`$ disconnected
under the allowed slides. A route in the full graph is

```math
34\to45,\quad 03\to14,\quad 45\to23,\quad 26\to04,\quad
14\to03,\quad 23\to12,\quad 13\to02,\quad 12\to01,\quad
02\to24,\quad 04\to26.
```

The lengths held in $`\Phi`$ that move are 3 and 4, in the order
$`3,4,3,4`$. The example is [[3, Example 4.5]][ref].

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

The source reduces the first statement to the following question for general
prefixes. Let $`\Omega`$ be the block containing $`0,N`$, and let $`W`$ be an
interval containing every vertex outside $`\Omega`$. Suppose $`e_m`$ attaches
a subtree to a vertex of $`\Omega`$ outside $`W`$, and this subtree contains
both ends of some pair of length $`m`$. Can slides within the prefix fibre
place both ends of $`e_m`$ inside $`W`$? An affirmative answer for all
prefixes would give the staircase induction. The edge $`e_m`$ itself must
sometimes move before the route enters $`W`$. [[4, T38]][ref]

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

## The homology reduction

For $`N\ge3`$, contract $`\{0,N\}`$ in the complete graph on $`[0,N]`$ to
obtain the multigraph $`H_N`$. Keep the original lengths as edge colors,
including on parallel edges. A cycle is *rainbow* if its colors are distinct.
Parallel edges can form a cycle of length two. Let $`\Delta_N`$ be the
simplicial complex of edge sets with no rainbow cycle, and let $`K_N`$ be the
subcomplex of sets with at most one cycle. Thus $`K_N`$ allows forests and
sets whose only cycle repeats a color. In this section use coefficients in
$`\mathbb F_2`$.

**Sufficient condition.** *If $`\widetilde H_{N-2}(\Delta_N)=0`$, then
$`\mathcal S_N`$ is connected.* The same condition with $`K_N`$ in place
of $`\Delta_N`$ is equivalent. [[5, Propositions 12.76 and 12.103]][ref]

For the first implication, use the homological colorful reconfiguration
argument of [[6, Lemma 3.3]][ref]. A face containing one edge of every
color is a tree. The union of two such trees is a face of size $`N`$ exactly
when they differ by a slide. For a nonempty proper set $`I`$ of colors,
the forest complex on those colors has rank at least $`\lvert I\rvert+1`$.
Start with the star edges $`\{0,c\}`$ for $`c\in I`$. If $`1\notin I`$,
extend the forest at the isolated vertex 1 by an edge of any color in $`I`$.
If $`1\in I`$, use a unit edge at any isolated label in $`[1,N-1]`$.
Consequently the homology of that forest complex vanishes in degree
$`\lvert I\rvert-1`$ by matroid shellability. For any two colorful trees,
fill the difference of their restrictions to each $`I`$ recursively,
adding the fillings from the subsets with one color removed to form a
cycle. For the full set of colors, the resulting filling has a colorful
boundary consisting of the two trees. Each simplex of the filling that
contains all colors gives a slide, and those slides have odd degree only at
the two trees. They therefore join the trees.

For the equivalence, filter the relative chains of $`(\Delta_N,K_N)`$ by
the number of edges lying on cycles. Fix the set $`Q`$ of these edges in
one filtration layer. If $`Q`$ has $`k`$ connected components, counting
isolated vertices, and cycle rank $`b\ge2`$, then
$`\lvert Q\rvert=N-k+b`$. The remaining edges form any forest of $`H_N/Q`$,
with loops discarded. Deleting such an edge stays in the layer, and deleting
an edge on a cycle lowers the filtration. The summand for $`Q`$ is thus the
augmented forest chain complex of the contraction, shifted by
$`\lvert Q\rvert`$. Below its top homology degree
$`\lvert Q\rvert+k-2=N+b-2`$ it is acyclic. The relative homology vanishes
through degree $`N-1`$ and the inclusion gives the claimed isomorphism.
The same proof applies to any connected loopless multigraph and any family
of forbidden cycles.

One consequence of the source's cycle-deletion argument is that if rainbow
triangles through one chosen vertex of $`H_N`$ are allowed, the modified
one-cycle complex has zero homology in degree $`N-2`$. Thus one can always
route through sets with one edge of each length that are trees or have one
cycle, a rainbow triangle through the chosen vertex. This holds for any
choice of the vertex. Eliminating those detours is still open. The source
reduces the vanishing for $`K_N`$ to a sufficient ordering condition on the
rainbow triangles through the contracted vertex. [[5, §2ad and §2ai]][ref]

## Eliminating a color

The source eliminates the unit edges to give a boundary-matrix presentation
of $`\widetilde H_{N-2}(\Delta_N)`$ [[5, Proposition 12.77]][ref]. The same
presentation works with **any color class that is connected and spanning**.
The following proof uses a union of stars. In particular, it gives a
second presentation for odd $`N`$.

For a color $`c`$, let $`B_c`$ be the union of the closed stars of its
edges in $`\Delta_N`$. The closed star of $`e`$ consists of the faces
$`F`$ for which $`F\cup\{e\}\in\Delta_N`$. The intersection of the stars
indexed by any nonempty set $`A`$ of color-$`c`$ edges is the closed star
of the face $`A`$. In fact, a rainbow cycle of $`F\cup A`$ uses at most one
edge of $`A`$, so adjoining the edges separately suffices. Each such
intersection is a cone. The nerve is a simplex, hence $`B_c`$ is
contractible and the relative homology of $`(\Delta_N,B_c)`$ is the reduced
homology of $`\Delta_N`$.

Call a face *good for $`c`$* if it avoids $`c`$ and contains a rainbow path
between the ends of every edge of color $`c`$. These are precisely the
faces outside $`B_c`$, since adjoining any edge of color $`c`$ would close a
rainbow cycle. If the color class is connected and spanning, every good face
is connected and spanning. The relative chain complex starts at
degree $`N-2`$, with the good spanning trees as its basis. Its next
boundary takes a good unicyclic set to the sum of its good tree deletions.

```math
\widetilde H_{N-2}(\Delta_N)
 \cong
 \frac{\mathbb F_2^{\{\text{good trees}\}}}
      {\langle\,\sum_{e:\,S-e\ \text{good}}[S-e]
       : S\ \text{good},\ \lvert S\rvert=N\,\rangle}.
```

For $`c=1`$ the color class in $`H_N`$ is a Hamiltonian cycle. For
$`c=2`$ and odd $`N`$ it is a Hamiltonian path. Before contraction the
length-two edges give one path on each parity class, and the contraction
identifies an endpoint of each. This replaces the consecutive-pair path
conditions by distance-two pair conditions. In the small computations
below it gives more generators and different singleton boundaries.

To transfer a generator $`T`$ from the unit-edge presentation to the
length-two presentation, fill $`\partial T`$ by a chain $`D`$ in the
contractible $`B_1`$. Then $`T+D`$ is a cycle in $`\Delta_N`$ and deleting
its terms in $`B_2`$ gives the corresponding class for length two. Can one
choose a small filling for the near-stars that are hard to eliminate in the
unit-edge presentation? The source gives explicit boundary identities for
one infinite near-star family. [[5, §2ag]][ref]

## Induction from both ends

Work before contracting the extremes. Let $`Z_m`$ be the top cycle space of
the forest complex of the complete graph on $`[0,m]`$ with lengths as colors.
Its chains in top degree are sums of spanning trees and cycles are those
with zero simplicial boundary. For a non-rainbow cycle $`C`$, contract
its vertices and take a top cycle $`w`$ of the forest complex of the
contraction. Define a *piece* to be the chain $`(\partial C)*w`$, where
$`*`$ takes unions and expands linearly. It is a top forest cycle on
$`[0,m]`$ and the simplicial boundary of $`C*w`$, since
$`\partial w=0`$.

The open two-ended induction asks whether two types of chains span $`Z_m`$.

- pieces of non-rainbow cycles through 0 or $`m`$;
- shorter-interval forest cycles attached as a leaf at either end. For the
  endpoint $`m`$ these are $`\sum_i \{i,m\}*w_i`$ with
  $`w_i\in Z_{m-1}`$ and $`\sum_i w_i=0`$, and there is a reflected version
  at 0.

If $`Z_{m-1}`$ is spanned by non-rainbow cycle pieces, then the leaf terms
also lie in the span of such pieces at $`m`$, by expanding them as
$`(\{i,m\}+\{0,m\})*w_i`$. Spanning by pieces fills the top forest cycles in
the one-cycle complex. The vanishing in the uncontracted complex implies
the vanishing for $`K_m`$ via the link of the unique longest edge
$`\{0,m\}`$. [[5, §2aa and §2ai]][ref]

The two-ended step passed the exact tests through $`m=8`$ (nine labels).
The one-ended version already misses two dimensions at $`m=6`$. Keeping
only cycles with a repeated length incident to an endpoint also fails at
$`m=6`$, and adding all repetitions of length 1 still misses 14 dimensions
at $`m=8`$. Using every endpoint cycle of at most six edges sufficed at
$`m=7,8`$. An all-size proof would need to account for repeated lengths on
interior edges.
[[5, E122–E125]][ref]

## Graceful labelings by doubling

The source's earlier project studied the existence of graceful labelings for
trees of maximum degree three. One reusable construction uses a graceful
core and places the remaining vertices as leaves. Double the labels of the
core. If it has $`\lceil n/2\rceil`$ vertices, its labels now occupy all the
even positions in $`[0,n-1]`$ and its edge lengths are all the even lengths.

If $`w_i`$ leaves are to be attached at the core label $`2i`$, make $`w_i`$
slots at that position. Assign the odd labels to the slots bijectively so
that the absolute differences are precisely the odd lengths. This exact
matching formulation retains the multiplicities $`w_i`$ and allows the
same matching to be used for every graceful core with the prescribed slots.
The source obtains a recursion for complete binary trees, yielding
graceful labelings with every internal vertex even. It uses a fixed pattern
of defects around the middle and a finite set of matching certificates
[[4, T20 and T24–T32]][ref].

The slide problem has a halving reduction using the same construction. In a
doubled tree on $`[0,N]`$, every edge of even length joins even labels, and
every odd label is a leaf. If the slide graph on the even labels, rescaled
by two, is connected, all doubled trees are in one slide component. The
source moves between the matchings by temporarily sliding one even edge onto
two odd labels, exchanging their odd lengths and restoring the even edge. The
open step is to reach a doubled tree from every component. A strategy that
never increases the number of even lengths on odd labels has dead ends
already at 10 vertices. [[5, Propositions 12.39–12.40]][ref]

Doubling can fail for a full unrooted binary tree, in which each nonleaf has
degree three. A 22-vertex example is obtained from a path on three
vertices by subdividing each path edge once, adding a leaf at each subdivision
vertex, and attaching a cherry for each unused incidence at an original path
vertex. Here a cherry consists of a new neighbor and its two leaf children.
The source independently rechecked the obstruction to doubling this tree.
It also records an infinite family extending the example [[7]][ref].
For another positive result on the earlier problem, the source has a separate
Lean formalization for subcubic lobsters, using a finite certificate for the
spine language [[8]][ref].

## Computational evidence

The source directly enumerated the slide graph through 15 vertices and
verified larger cases through 20 vertices using token classes. The table
records the quotient sizes in the largest cases. At 20 vertices, each
class or its reflection reaches a star by increasing the lexicographic
word. This computation is compatible with the eventual failure of that
rule at 23 vertices. [[5, E71, E73, E77 and E105]][ref]

| Vertices | Token classes |
| ---: | ---: |
| 16 | 196,299,724 |
| 17 | 1,563,659,406 |
| 18 | 14,028,102,288 |
| 19 | 125,846,601,198 |
| 20 | 1,254,692,770,682 |

For homology, the source computes
$`\widetilde H_{N-2}(\Delta_N)=0`$ through 13 vertices. It also finds
shellings of the subcomplex of $`\Delta_N`$ with at most $`N`$ edges
through 10 vertices. These are separate finite checks. [[5, §2w and §2y]][ref]

The [small checker](../scripts/graceful-sliding/check_small.py) enumerates
all position vectors for the slide graph. In homology mode it enumerates
the good trees, adds one edge at a time, and takes the binary rank of the
boundary matrix. Any unicyclic set contributing a nonzero column contains a
good tree, so this finds every such column. Reproduce the small checks with

```sh
uv run scripts/graceful-sliding/check_small.py --max-vertices 10
uv run scripts/graceful-sliding/check_small.py --homology
```

The direct slide enumeration gives one component at every order through 10,
including all 23,576 trees at order 10. For the two presentations of the
homology at even orders, the checker gives the following counts. A singleton
boundary count is the number of distinct trees occurring alone in a column.

| Order | Trees (1) | Singletons (1) | Trees (2) | Singletons (2) | Dimension |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 0 | 0 | 1 | 1 | 0 |
| 6 | 6 | 6 | 12 | 12 | 0 |
| 8 | 700 | 586 | 1,181 | 990 | 0 |

## References

1. Frank Van Bussel, *Towards the Graceful Tree Conjecture*, MSc thesis,
   University of Toronto, 2000, §1.2.3, pp. 22–23. The source project uses
   this account for the attribution to Anton Kotzig, “Recent results and
   open problems in graceful graphs,” *Congressus Numerantium* **44**
   (1984), 197–219. [Thesis scan][thesis]
2. *Graceful Sliding*, source workbook. [Overview][source]
3. *Graceful Sliding*, “Partial results on Kotzig's conjecture on gracefully
   labelled trees.” [Draft and examples][draft]
4. *Graceful Sliding*, “Toolbox.” [Proofs of T20–T39][toolbox]
5. *Graceful Sliding*, “Slide connectivity.”
   [Proofs, data and open steps][ideas]
6. Ronen Wdowinski, “Hall's theorem for reconfigurations and higher
   dimensional topological connectedness,” arXiv:2511.04863 (2025).
   [Preprint](https://arxiv.org/abs/2511.04863)
7. *Graceful Sliding*, “Doubling,” Proposition 9.11.
   [Matching obstructions][doubling]
8. *Graceful Sliding*, Lean proof of
   `Lobster.every_subcubic_lobster_is_graceful`.
   [Formalization and certificate instructions][lobsters]

[ref]: #references
[thesis]: https://central.bac-lac.gc.ca/.item?app=Library&id=MQ53395&oclc_number=1006929582&op=pdf
[source]: https://github.com/prideout/graceful-sliding/tree/650a16ba3f5490951a242bd453b612630f4cc576
[draft]: https://github.com/prideout/graceful-sliding/blob/650a16ba3f5490951a242bd453b612630f4cc576/writeup/partial-results-draft.md
[toolbox]: https://github.com/prideout/graceful-sliding/blob/650a16ba3f5490951a242bd453b612630f4cc576/01-toolbox.md
[ideas]: https://github.com/prideout/graceful-sliding/blob/650a16ba3f5490951a242bd453b612630f4cc576/ideas/idea-12-slide-connectivity.md
[doubling]: https://github.com/prideout/graceful-sliding/blob/650a16ba3f5490951a242bd453b612630f4cc576/ideas/idea-9-doubling.md
[lobsters]: https://github.com/prideout/graceful-sliding/tree/650a16ba3f5490951a242bd453b612630f4cc576/lean-lobster-proof
