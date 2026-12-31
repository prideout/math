# The Graceful Sliding Conjecture

- [Introduction](#introduction)
- [The Consecutive Spokes Theorem](#the-consecutive-spokes-theorem)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

Let $`G = (V, E)`$ be a finite simple graph with $`N = |E|`$ edges. An injective
vertex labeling $`f : V \to \{0, 1, \ldots, N\}`$ assigns each edge $`uv \in E`$
an induced **length** $`|f(u) - f(v)| \in \{1, 2, \ldots, N\}`$. The labeling
$`f`$ is called **graceful** [[1]][ref] if all $`N`$ edge lengths are distinct,
so that they form the set $`\{1, 2, \ldots, N\}`$ without repetition.

When $`T`$ is a tree on $`N + 1`$ vertices, it has $`N`$ edges, so any graceful
labeling $`f : V(T) \to \{0, 1, \ldots, N\}`$ is a bijection. Identifying each
vertex with its label, we may regard a **gracefully labeled tree** of order
$`N + 1`$ simply as a spanning tree on the fixed vertex set
$`[0, N] = \{0, 1, \ldots, N\}`$ that uses each edge length $`1, 2, \ldots, N`$
exactly once. The well-known *Graceful Tree Conjecture* [[1]][ref] asks whether
every finite tree admits a graceful labeling. Here we consider a reconfiguration
question on the entire collection of gracefully labeled trees on $`[0, N]`$.

A natural way to visualize a gracefully labeled tree is by its **arc diagram**:
place the labels $`0, 1, \ldots, N`$ in order at equal spacing along a
horizontal line, and draw each edge $`\{i, j\}`$ ($`i < j`$) as a semicircular
arc above the line joining $`i`$ and $`j`$. In this picture, the length
$`d = j - i`$ of an edge is literally the horizontal span (and height) of its
arc. A spanning tree on $`[0, N]`$ is graceful if and only if its arcs have
every span $`1, 2, \ldots, N`$ once each.

![Arc diagrams of graceful and non-graceful trees on [0, 4]](figure1.svg)

*Figure 1. Arc diagrams on $`[0, 4]`$: two graceful trees and one failure.*

[Figure 1](figure1.svg) illustrates three trees on five vertices ($`N = 4`$):

- In (a), the edges $`\{0, 1\}, \{0, 2\}, \{0, 3\}, \{0, 4\}`$ form the **star
  at $`0`$**; every arc is anchored at $`0`$, and the lengths are
  $`1, 2, 3, 4`$.
- In (b), the nested arcs $`\{0, 4\}, \{1, 4\}, \{1, 3\}, \{2, 3\}`$ form a
  five-vertex path $`0\text{--}4\text{--}1\text{--}3\text{--}2`$, again with
  lengths $`1, 2, 3, 4`$.
- In (c), the tree $`2\text{--}0\text{--}4\text{--}3\text{--}1`$ uses length
  $`2`$ twice (on $`\{0, 2\}`$ and $`\{1, 3\}`$) and misses length $`3`$, so it
  is not graceful.

Because each length $`d \in \{1, \ldots, N\}`$ occurs once, a gracefully labeled
tree is uniquely encoded by its **position vector**
$`p = (p_1, p_2, \ldots, p_N)`$, where $`p_d \in \{0, 1, \ldots, N - d\}`$ is
the lower endpoint of the unique edge $`e_d = \{p_d, p_d + d\}`$ of length
$`d`$. For instance, the star at $`0`$ in [Figure 1(a)](figure1.svg) is
$`(0, 0, 0, 0)`$, and the path in [Figure 1(b)](figure1.svg) is
$`(2, 1, 1, 0)`$. Notice that $`p_N = 0`$ in every gracefully labeled tree,
since $`\{0, N\}`$ is the unique pair of vertices at distance $`N`$. Reflecting
every label via $`i \mapsto N - i`$ flips the arc diagram left-to-right and
sends each gracefully labeled tree to another (replacing $`p_d`$ by
$`N - d - p_d`$).

Given a gracefully labeled tree $`T`$ on $`[0, N]`$, a **slide** replaces one
edge $`e_d = \{p_d, p_d + d\}`$ by a different edge
$`e'_d = \{p'_d, p'_d + d\}`$ of the *same length* $`d`$ such that the resulting
graph $`T' = T - e_d + e'_d`$ is again a tree. In the arc diagram, a slide
literally shifts one rigid arc horizontally along the number line without
changing its width. Because $`T'`$ keeps the same multiset of edge lengths, it
is automatically another gracefully labeled tree on $`[0, N]`$.

Whether a proposed move of $`e_d`$ is legal is governed by a simple **cut
criterion**. Deleting $`e_d`$ from $`T`$ splits the vertex set $`[0, N]`$ into
two connected components, $`A`$ and $`B`$ (the *cut* of $`e_d`$). Replacing
$`e_d`$ by $`e'_d`$ produces a tree if and only if $`e'_d`$ has one endpoint in
$`A`$ and the other in $`B`$. If both endpoints lie in the same component, then
adding $`e'_d`$ closes a cycle inside that component and leaves the other
component disconnected.

![Cut criterion for sliding an edge of length 2 on [0, 5]](figure2.svg)

*Figure 2. Cutting $`\{0, 2\}`$, a legal slide, and an illegal slide.*

[Figure 2](figure2.svg) shows this criterion on $`[0, 5]`$ ($`N = 5`$) for the
tree $`T`$ with edges $`\{0, 5\}, \{0, 4\}, \{0, 3\}, \{0, 2\}, \{1, 2\}`$:

- In (a), removing the length-$`2`$ edge $`\{0, 2\}`$ splits $`T`$ into the
  blue component $`A = \{0, 3, 4, 5\}`$ and the orange component
  $`B = \{1, 2\}`$.
- In (b), sliding the arc of length $`2`$ one step right to $`\{1, 3\}`$ joins
  $`1 \in B`$ to $`3 \in A`$, bridging the cut and yielding a new gracefully
  labeled tree. Notice that the slide changes the underlying tree shape: vertex
  $`0`$ drops from degree $`4`$ to degree $`3`$, and the path hanging off $`0`$
  grows from length $`2`$ to length $`3`$.
- In (c), attempting to move the arc of length $`2`$ to $`\{3, 5\}`$ places both
  endpoints in $`A`$, creating the triangle $`0\text{--}3\text{--}5\text{--}0`$
  and stranding the component $`B = \{1, 2\}`$.

Define the **slide graph** $`\mathcal{S}_N`$ to be the graph whose vertices are
all gracefully labeled trees on $`[0, N]`$, with an edge between two trees
whenever one can be obtained from the other by a single slide.

**Graceful Sliding Conjecture** (Kotzig's sliding conjecture) [[2]][ref],
[[3]][ref]. *For every integer $`N \ge 1`$, the slide graph $`\mathcal{S}_N`$ is
connected.*

The conjecture has been open for more than four decades, though the original
*Congressus Numerantium* proceedings volume [[2]][ref] is difficult to obtain,
so the statement is often cited via [[3]][ref]. At the time of writing we do
not have a proof of the full conjecture, but we *do* have an interesting
partial result relating to the star at $`0`$, described in
[the next section](#the-consecutive-spokes-theorem).

Less formally: starting from any gracefully labeled tree on
$`\{0, 1, \ldots, N\}`$, one can transform it into any other—for instance, into
the star centered at $`0`$—by sliding one arc at a time horizontally to a new
position of the same length, remaining a tree at every step. A key feature of
the conjecture is that $`\mathcal{S}_N`$ pools together *all* gracefully labeled
trees on $`[0, N]`$, regardless of isomorphism type. Slides need not preserve
the shape of the tree, and in general a path in $`\mathcal{S}_N`$ must pass
through trees of different shapes even to connect two isomorphic labelings.

![The complete slide graph S_3 on four vertices](figure3.svg)

*Figure 3. The slide graph $`\mathcal{S}_3`$.*

[Figure 3](figure3.svg) displays the entire slide graph $`\mathcal{S}_3`$ on
four vertices ($`N = 3`$). There are four gracefully labeled trees in all,
forming a path of length three:

```math
(0, 0, 0) \;\longleftrightarrow\; (1, 0, 0)
          \;\longleftrightarrow\; (1, 1, 0)
          \;\longleftrightarrow\; (2, 1, 0).
```

Reading left to right, the outer arch $`\{0, 3\}`$ remains fixed overhead while
the unit edge slides right, then the length-$`2`$ edge slides right, and finally
the unit edge slides right once more. This sequence connects the star at $`0`$
to its reflection, the star at $`3`$, passing through two gracefully labeled
paths along the way.

Two elementary facts are immediately visible in the arc-diagram picture:

1. **The longest edge never moves.** For every $`N \ge 1`$, the arc
   $`\{0, N\}`$ spans the entire interval and has no alternative position.
2. **The unit edge can always slide.** For every $`N \ge 2`$, deleting the
   length-$`1`$ edge $`e_1`$ leaves two components: one containing both $`0`$
   and $`N`$ (joined by $`\{0, N\}`$), and a second component
   $`B \subseteq \{1, \ldots, N - 1\}`$. Setting $`a = \min B`$ and
   $`b = \max B`$, neither $`a - 1`$ nor $`b + 1`$ belongs to $`B`$, so the two
   distinct unit arcs $`\{a - 1, a\}`$ and $`\{b, b + 1\}`$ both cross the cut.
   Hence at least two valid positions of length $`1`$ always exist, and
   $`\mathcal{S}_N`$ has no isolated vertices for $`N \ge 2`$.

Despite this guaranteed move at length $`1`$, the conjecture is surprisingly
subtle. If one relaxes the problem by omitting any single length—considering
forests on $`[0, N]`$ that use each length in a proper subset
$`D \subsetneq \{1, \ldots, N\}`$ once—then the corresponding same-length
exchange graph is always connected, by a short induction adding lengths in
descending order. The obstruction appears only when all $`N`$ lengths are
present simultaneously, where certain cuts can temporarily lock pairs of
lengths against each other.

For small orders, the number of gracefully labeled trees on $`[0, N]`$ grows
rapidly:

| $`N`$ | Vertices $`N + 1`$ | Trees in $`\mathcal{S}_N`$ | Slides | Diameter |
| ----: | -----------------: | -------------------------: | -----: | -------: |
| $`1`$ | $`2`$ | $`1`$ | $`0`$ | $`0`$ |
| $`2`$ | $`3`$ | $`2`$ | $`1`$ | $`1`$ |
| $`3`$ | $`4`$ | $`4`$ | $`3`$ | $`3`$ |
| $`4`$ | $`5`$ | $`12`$ | $`16`$ | $`6`$ |
| $`5`$ | $`6`$ | $`40`$ | $`80`$ | $`7`$ |
| $`6`$ | $`7`$ | $`164`$ | $`422`$ | $`9`$ |

The conjecture has been verified computationally through $`20`$ vertices
($`N = 19`$) [[4]][ref] and remains open in general.

## The Consecutive Spokes Theorem

Call an edge of the form $`\{0, i\}`$ a **spoke** at $`0`$ (its length is $`i`$,
and its lower endpoint is $`p_i = 0`$). The star at $`0`$ is the tree in which
every edge is a spoke. A natural question is how many spokes a gracefully
labeled tree must already contain before a sequence of slides is guaranteed to
transform it into that star. Amazingly, a fixed number of the shortest
spokes is always enough, no matter how large the tree.

**Theorem (Consecutive Spokes Theorem).** *There exists an absolute integer
$`K`$ such that every gracefully labeled tree on $`[0, N]`$ containing the
spokes $`\{0, 1\}, \{0, 2\}, \ldots, \{0, K\}`$ can be transformed into the star
at $`0`$ by a finite sequence of slides.*

![Diptych: tree with consecutive spokes transformed into the star](figure4.svg)

*Figure 4. An example of the Consecutive Spokes Theorem in action.*

Note that the tree must stay a tree, so you can't simply drag each misplaced arc
directly to $`0`$. In [Figure 4](figure4.svg) only six edges are not yet spokes,
yet the shortest legal sequence to the star requires $`13`$ slides.

Three features of the theorem are worth unpacking carefully.

**First, $`K`$ does not depend on $`N`$.** As $`N`$ grows arbitrarily large,
the required spokes $`\{0, 1\}, \ldots, \{0, K\}`$ remain a fixed fan at the
left end of the arc diagram—an arbitrarily tiny fraction $`K / N`$ of the tree's
edges—yet their presence guarantees a slide sequence to the star at $`0`$.

**Second, the vertices $`1, \ldots, K`$ need not be leaves.** The theorem places
no degree restriction on the endpoints $`1, \ldots, K`$: arbitrarily large
subtrees built from the remaining $`N - K`$ lengths may hang off any of the
vertices $`0, 1, \ldots, K`$. Because the consecutive spokes already link
$`[0, m]`$ into a single star, deleting $`\{0, 1\}, \ldots, \{0, m\}`$ from any
tree containing them splits the remaining $`N - m`$ edges into $`m + 1`$
disjoint trees, one rooted at each vertex of $`[0, m]`$.

This acyclicity constraint does have one automatic side effect at the top of the
length range: whenever the spokes $`\{0, 1\}, \ldots, \{0, m\}`$ are present,
the $`m + 1`$ longest edges $`\{0, N - m\}, \ldots, \{0, N\}`$ are also forced
to be spokes at $`0`$. Indeed, $`\{0, N\}`$ is always forced; for length
$`N - 1`$, the only alternative $`\{1, N\}`$ would close the cycle
$`0\text{--}1\text{--}N\text{--}0`$ with $`\{0, 1\}`$; and inductively, for
every $`j \ge N - m`$, every non-spoke position $`\{p, p + j\}`$ has
$`p \in [1, m]`$ and $`p + j`$ already attached to $`0`$, creating a cycle. The
remaining $`N - 2m - 1`$ middle lengths, however, are free to build complex
branches on all $`m + 1`$ roots.

![Tree on [0, 10] with consecutive spokes {0, 1} and {0, 2}](figure5.svg)

*Figure 5. A graceful tree on $`[0, 10]`$ with consecutive spokes
$`\{0, 1\}, \{0, 2\}`$.*

[Figure 5](figure5.svg) illustrates this structure on $`[0, 10]`$ ($`N = 10`$)
with $`m = 2`$ consecutive spokes $`\{0, 1\}`$ and $`\{0, 2\}`$:

- The two consecutive spokes (black) automatically force the three longest
  arches $`\{0, 8\}, \{0, 9\}, \{0, 10\}`$ (light blue) to anchor at $`0`$.
- Deleting $`\{0, 1\}`$ and $`\{0, 2\}`$ separates the remaining eight edges
  into three rooted subtrees: the orange branch $`1\text{--}7\text{--}4`$ (using
  lengths $`6`$ and $`3`$), the green branch $`2\text{--}6`$ (length $`4`$), and
  the blue tree at $`0`$ with edges $`\{3, 10\}`$ and $`\{5, 10\}`$ hanging off
  $`10`$.

**Third, the initial spokes are a starting condition, not frozen edges.** The
slide sequence to the star is allowed—and in general *required*—to move the
initial spokes temporarily away from $`0`$.

![Reaching the star on [0, 7] by temporarily moving spokes 1 and 2](figure6.svg)

*Figure 6. Escaping a frozen-spoke trap on $`[0, 7]`$ in six slides.*

[Figure 6](figure6.svg) demonstrates this on $`[0, 7]`$ ($`N = 7`$) starting at
the tree $`(0, 0, 1, 3, 0, 0, 0)`$, which contains the consecutive spokes
$`\{0, 1\}, \{0, 2\}`$, the forced top spokes $`\{0, 5\}, \{0, 6\}, \{0, 7\}`$,
and two misplaced middle edges $`\{1, 4\}`$ (length $`3`$) and $`\{3, 7\}`$
(length $`4`$):

- If $`\{0, 1\}`$ and $`\{0, 2\}`$ are held fixed, the top spokes cannot move,
  and deleting $`\{3, 7\}`$ isolates vertex $`3`$, which has no other
  length-$`4`$ partner on $`[0, 7]`$. The only legal move is sliding length
  $`3`$ back and forth between $`\{1, 4\}`$ and $`\{4, 7\}`$, leaving
  $`(0, 0, 1, 3, 0, 0, 0)`$ and $`(0, 0, 4, 3, 0, 0, 0)`$ trapped in an
  isolated pair of trees.
- Once the initial spokes are allowed to slide, six moves reach the star at
  $`0`$: slide length $`1`$ ($`\{0, 1\} \to \{1, 2\}`$) and length $`2`$
  ($`\{0, 2\} \to \{1, 3\}`$) off $`0`$; slide length $`4`$
  ($`\{3, 7\} \to \{0, 4\}`$) and length $`3`$ ($`\{1, 4\} \to \{0, 3\}`$) into
  place at $`0`$; and restore lengths $`2`$ and $`1`$ to $`\{0, 2\}`$ and
  $`\{0, 1\}`$.

In relation to the full conjecture, the Consecutive Spokes Theorem reduces
sliding any gracefully labeled tree to the star at $`0`$ to a purely local
target: it suffices to reach *some* tree containing the first $`K`$ spokes at
$`0`$.

### Proof outline

Rather than untangling the whole tree at once, the proof proceeds by induction
on the number $`m \ge K`$ of consecutive spokes at $`0`$: we gain one additional
spoke $`\{0, m + 1\}`$ at a time until $`m \ge \lfloor N / 2 \rfloor`$, at which
point every remaining edge is automatically forced to be a spoke at $`0`$.

1. **Pass to a rooted forest on $`[0, m]`$.** Delete the first $`m`$ spokes
   $`\{0, 1\}, \ldots, \{0, m\}`$ to obtain a forest of long edges with one tree
   rooted at each label of $`[0, m]`$. An *omission theorem* lets us temporarily
   drop up to a small constant number of long edges and add equally many
   temporary short edges without ever leaving the original slide component,
   provided every connected component continues to meet $`[0, m + 1]`$.
2. **Follow the permutation cycle of $`m + 1`$.** Orient every long edge toward
   its root in $`[0, m]`$; assigning each outside vertex $`x > m`$ the length of
   its parent edge defines a permutation of $`[m + 1, N]`$ that fixes every
   length from $`N - m`$ upward. Following the cycle containing $`m + 1`$, we
   attach $`m + 1`$ by a temporary short edge to free its parent length, then
   walk around the cycle replacing each vertex $`x`$'s parent edge by the spoke
   $`\{0, x\}`$.
3. **Build a reattachment chain to every eligible length.** When a vertex $`x`$
   on the cycle already lies in the tree rooted at $`0`$, inserting $`\{0, x\}`$
   first would close a cycle, while dropping its parent edge first would detach
   a component from $`[0, m]`$. Define a set of *reachable* long lengths
   inductively: start with those whose branches meet a short window containing
   many distinct roots (so they can move directly via a short edge), and
   iteratively adjoin any length whose branch can be reattached to a fresh root
   using an already reachable length. A counting argument shows that every
   eligible length lies in this closure, yielding a finite chain of branches
   that free the lengths needed to reattach one another.
4. **Dislodge blocked roots two short edges at a time.** Earlier steps along
   this reattachment chain may have moved other pieces onto the root we want to
   use, forming an arbitrarily long chain of pieces stuck on that root. Rather
   than detaching all of them at once, we walk the detachment forward two pieces
   at a time so that at most two consecutive short edges coexist at any moment.
5. **Finish the cycle and induct.** With $`x`$'s branch moved off root $`0`$, we
   insert $`\{0, x\}`$, drop its old parent edge, and undo the temporary moves.
   Completing the cycle installs $`\{0, m + 1\}`$ and restores the first $`m`$
   spokes, advancing $`m`$ by one.

Across the entire procedure, at most six temporary short edges—and equally many
omitted long lengths—are ever active simultaneously, no matter how long the
reattachment chain or how large $`N`$ becomes. That uniform constant budget is
why a fixed constant number $`K`$ of consecutive spokes at $`0`$ suffices for
every $`N`$.

## References

1. Alexander Rosa, "On certain valuations of the vertices of a graph," *Theory
   of Graphs (International Symposium, Rome, 1966)*, Gordon and Breach (1967),
   349–355.
2. Anton Kotzig, "Recent results and open problems in graceful graphs,"
   *Congressus Numerantium* **44** (1984), 197–219.
3. Frank Van Bussel, *Towards the Graceful Tree Conjecture*, MSc thesis,
   University of Toronto (2000), §1.2.3, pp. 22–23. [Thesis scan][thesis]
4. *Graceful Sliding*, project repository. [Overview][source]

[ref]: #references
[thesis]: https://central.bac-lac.gc.ca/.item?app=Library&id=MQ53395&oclc_number=1006929582&op=pdf
[source]: https://github.com/prideout/graceful-sliding/tree/650a16ba3f5490951a242bd453b612630f4cc576

## Lean formalization

**Status:** The proof of the Consecutive Spokes Theorem is complete (verified
end-to-end with no `sorry`). The conjecture is open, and it is only stated.

[`lean/GracefulSliding.lean`](../../lean/GracefulSliding.lean) proves the
theorem as `consecutive_spokes`. The definitions are in
[`lean/GracefulSliding/Basic.lean`](../../lean/GracefulSliding/Basic.lean), and
the other modules in [`lean/GracefulSliding`](../../lean/GracefulSliding) have
the proof, including the omission theorem and the counting argument, which the
outline above only states.

```lean
/-- A gracefully labeled tree on `[0, N]`: a spanning tree with exactly one edge
of each length `1, …, N`. -/
structure IsGraceful (T : SimpleGraph (Fin (N + 1))) : Prop where
  isTree : T.IsTree
  existsUnique_length : ∀ d, 1 ≤ d → d ≤ N →
    ∃! e, e ∈ T.edgeSet ∧ length e = d

/-- `T'` is obtained from `T` by a slide: an edge is replaced by a different
edge of the same length, such that the result is again a tree. -/
def Slide (T T' : SimpleGraph (Fin (N + 1))) : Prop :=
  T'.IsTree ∧ ∃ e ∈ T.edgeSet, ∃ e', e' ≠ e ∧ length e' = length e ∧
    T'.edgeSet = insert e' (T.edgeSet \ {e})

/-- The slide graph. -/
def slideGraph (N : ℕ) :
    SimpleGraph {T : SimpleGraph (Fin (N + 1)) // IsGraceful T} :=
  .fromRel fun T T' ↦ Slide T.val T'.val

/-- The Graceful Sliding Conjecture, which is open. -/
def GracefulSlidingConjecture : Prop := ∀ N ≥ 1, (slideGraph N).Connected

/-- The Consecutive Spokes Theorem. -/
theorem consecutive_spokes : ∃ K : ℕ, ∀ (N : ℕ)
    (T : {T : SimpleGraph (Fin (N + 1)) // IsGraceful T}),
    (∀ i : Fin (N + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ K → T.val.Adj 0 i) →
    (slideGraph N).Reachable T ⟨starGraph 0, isGraceful_starGraph⟩
```

The formal proof follows the outline above, but it differs in these points:

- Forests are treated with linear algebra: a label is a basis vector, an edge is
  a difference of two labels, and two labels are in the same tree if and only if
  their difference is in the span of the edges.
- In Step 2, there is no permutation. Each replacement adds a spoke at
  $`0`$, so the length $`m + 1`$ becomes free after finitely many of them.
- New edges are inserted before old ones are removed, so the budget allows seven
  temporary short edges instead of six.

The proof does not give an explicit value for $`K`$.
