# A Disproof of the Graceful Sliding Conjecture

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [A component on 53 vertices](#a-component-on-53-vertices)
- [The Consecutive Spokes Theorem](#the-consecutive-spokes-theorem)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

A **gracefully labeled tree** on $`[0,N]=\{0,1,\ldots,N\}`$ has one
edge of each length $`1,\ldots,N`$, where $`\{i,j\}`$ has length
$`|i-j|`$. A **slide** replaces one edge by a different edge of the
same length, leaving a tree. The **slide graph** $`\mathcal S_N`$
has these labeled trees as vertices and slides as edges.

**Graceful Sliding Conjecture** (Kotzig's sliding conjecture)
[[2]][ref], [[3]][ref]. *For every $`N\ge1`$ the graph $`\mathcal S_N`$
is connected.*

We have discovered that the slide graph $`\mathcal S_{52}`$ has at least seven
components. Six of them have exactly $`1024`$ trees each. Thus, the conjecture
is false.

However we have also discovered an interesting theorem we're calling
[Consecutive Spokes Theorem](#the-consecutive-spokes-theorem), which guarantees
a route to the star centered at 0 when a fixed number of its shortest edges are
present.

Note that the *Graceful Tree Conjecture* [[1]][ref] is a somewhat related
conjecture that asks whether every finite tree with $`N`$ edges admits a
bijection of its vertices with $`[0,N]`$ that gives all $`N`$ lengths. It
remains an open conjecture at the time of this writing.

The sliding conjecture has likely been open for more than four decades, though
we were not able to obtain a copy of the *Congressus Numerantium* proceedings
volume [[2]][ref]; we came across the statement via [[3]][ref].

In an **arc diagram** we place the labels in order at equal spacing
along a horizontal line and draw each edge $`\{i,j\}`$, $`i<j`$, as
an arc above the line. The length $`d=j-i`$ is the horizontal span
of the arc. A tree on $`[0,N]`$ is graceful exactly when its arcs
have spans $`1,2,\ldots,N`$ once each.

![Arc diagrams of graceful and non-graceful trees on [0, 4]](figure1.svg)

*Figure 1. Two graceful trees and one failure on $`[0,4]`$.*

The conjecture can be stated informally as follows. Starting from any gracefully
labeled tree on $`\{0, 1, \ldots, N\}`$, you can transform it into any other by
sliding one arc at a time horizontally to a new position of the same length,
remaining a graceful tree at every step. A key feature of the conjecture is that
$`\mathcal{S}_N`$ pools together *all* gracefully labeled trees on $`[0, N]`$,
regardless of isomorphism type. Slides need not preserve the shape of the tree,
and in general a path in $`\mathcal{S}_N`$ must pass through trees of different
shapes even to connect two isomorphic labelings.

In [Figure 1](figure1.svg) the star at 0 and the path
$`0\text{--}4\text{--}1\text{--}3\text{--}2`$ have all four spans.
The third tree uses length 2 twice and misses length 3.

Record the tree by its **position vector** $`(p_1,\ldots,p_N)`$,
where $`p_d`$ is the lower endpoint of the edge $`e_d=\{p_d,p_d+d\}`$.
The star and path above have vectors $`(0,0,0,0)`$ and $`(2,1,1,0)`$.
A slide changes just one position, shifting the corresponding arc
horizontally. Reflecting the labels by $`i\mapsto N-i`$ replaces
each $`p_d`$ by $`N-d-p_d`$ and preserves slide adjacency.

**Cut criterion.** *Deleting $`e_d`$ splits a tree into two components.
A new pair of length $`d`$ gives a legal slide exactly when it crosses
between them.* Indeed, if the pair lies in one component it closes a
cycle there and leaves the graph disconnected.

![Cut criterion for sliding an edge of length 2 on [0, 5]](figure2.svg)

*Figure 2. Cutting $`\{0, 2\}`$, a legal slide, and an illegal slide.*

In [Figure 2](figure2.svg) the starting tree has position vector
$`(1,0,0,0,0)`$. Cutting $`\{0,2\}`$ separates $`\{0,3,4,5\}`$ from
$`\{1,2\}`$. Sliding to $`\{1,3\}`$ reconnects them and lowers the
degree of 0 from 4 to 3. Trying $`\{3,5\}`$ instead creates a triangle
through 0.

![The complete slide graph S_3 on four vertices](figure3.svg)

*Figure 3. The slide graph $`\mathcal{S}_3`$.*

The entire graph $`\mathcal S_3`$ in [Figure 3](figure3.svg) is a path
from the star at 0 to its reflection at 3.

```math
(0,0,0)\ \longleftrightarrow\ (1,0,0)
\ \longleftrightarrow\ (1,1,0)\ \longleftrightarrow\ (2,1,0).
```

Two elementary facts help explain the behavior of the slide graph.

1. **The longest edge never moves.** For every $`N \ge 1`$, the arc
   $`\{0, N\}`$ spans the entire interval and has no alternative position.
2. **The unit edge can always slide.** For every $`N \ge 2`$, deleting the
   length-$`1`$ edge $`e_1`$ leaves two components. One contains both
   $`0`$ and $`N`$, joined by $`\{0,N\}`$. The other has vertex set
   $`B \subseteq \{1, \ldots, N - 1\}`$. Setting $`a = \min B`$ and
   $`b = \max B`$, neither $`a - 1`$ nor $`b + 1`$ belongs to $`B`$, so the two
   distinct unit arcs $`\{a - 1, a\}`$ and $`\{b, b + 1\}`$ both cross the cut.
   Hence at least two valid positions of length $`1`$ always exist, and
   $`\mathcal{S}_N`$ has no isolated vertices for $`N \ge 2`$.

The following table gives the sizes and diameters at small orders.

| $`N`$ | Vertices $`N + 1`$ | Trees in $`\mathcal{S}_N`$ | Slides | Diameter |
| ----: | -----------------: | -------------------------: | -----: | -------: |
| $`1`$ | $`2`$ | $`1`$ | $`0`$ | $`0`$ |
| $`2`$ | $`3`$ | $`2`$ | $`1`$ | $`1`$ |
| $`3`$ | $`4`$ | $`4`$ | $`3`$ | $`3`$ |
| $`4`$ | $`5`$ | $`12`$ | $`16`$ | $`6`$ |
| $`5`$ | $`6`$ | $`40`$ | $`80`$ | $`7`$ |
| $`6`$ | $`7`$ | $`164`$ | $`422`$ | $`9`$ |

Computations in [[4]][ref] verify connectivity through 20 vertices.
We make no claim that 53 is the smallest order of a counterexample.

## Proof sketch

Root each tree at 0 and record the length $`t(v)`$ of the edge from
each nonzero label $`v`$ to its parent. These lengths form a permutation.
The idea is to find a permutation for which a slide can change the
parent of a vertex but almost never changes the child of the edge.

1. Choose the lengths so that **every** choice of parent at the
   prescribed distance gives a tree. It suffices that the lengths
   strictly increase on the way to the root.
2. Cut the edge from $`v`$ to its parent. A new edge must meet the
   branch at $`v`$. Check which proper descendants are far enough
   from one end of the interval to take an edge of length $`t(v)`$.
   Arrange that these descendants occur in pairs whose only possible
   partners at that distance are each other.
3. Allow one exception. Near the middle of the interval, a slide can
   exchange the parent lengths of two consecutive labels. Include both
   permutations in the construction. The unit edge can move, but its
   three possible positions all miss 0.

## A component on 53 vertices

### The parent lengths

Take $`N=52`$. For $`1\le v\le52`$ read $`t(v)`$ from the following
table. The row and column labels add to $`v`$. For example, $`t(2)=3`$,
$`t(25)=1`$ and $`t(26)=8`$. The entry at 0 is a placeholder.

```text
  v    +0  +1  +2  +3  +4  +5  +6  +7  +8  +9
  0    0  51   3   4  48  44  46  45  10  13
 10   12  39  31  23  38  26  22  35  29  24
 20   14  20  30  11  28   1   8  27   6   7
 30   16  25  15  33  34  21  32  19  37  17
 40   18  40  42  36  43   9  41  47   5  49
 50   50   2  52
```

Form a second list by **interchanging the entries at 25 and 26**.
For either list let each $`v\ne0`$ choose a parent independently from

```math
 P(v)=\{v-t(v),\,v+t(v)\}\cap[0,52].
```

Write $`\mathcal C`$ for the union of the two families. Three facts
can be read off the table.

- Each length from 1 to 52 occurs once.
- Each $`t(v)`$ is at most $`M(v)=\max(v,52-v)`$, so every
  $`P(v)`$ is nonempty.
- If $`w\in P(v)`$ then $`w=0`$ or $`t(w)>t(v)`$. For instance,
  23 can choose either 12 or 34, and the lengths 31 and 34 at
  those labels both exceed $`t(23)=11`$.

Thus every parent path reaches 0. Each choice gives a gracefully
labeled tree, and rooting that tree at 0 recovers all the choices.

### Testing the cuts

First consider the branch at 49. The edge joining it to 0 has length
49. Since 51 hangs on 49, we could try to replace this edge by
$`\{2,51\}`$. But 2 hangs on 5, which in turn hangs on 49.
The replacement would close a cycle. The same issue arises one level
lower. Cutting $`\{5,49\}`$ suggests replacing it by $`\{2,46\}`$,
but both 2 and 46 hang on 5.

![Cuts of lengths 49 and 44 in the branch at 49](branch.svg)

*Figure 4. In both cuts the dashed pair stays inside the blue branch.*

Here is the general check. Cut the parent edge at $`v`$, of length
$`d=t(v)`$. A replacement must have one endpoint in the branch at
$`v`$. If that endpoint is $`v`$, the replacement simply changes
its parent to another member of $`P(v)`$. Otherwise it is a proper
descendant $`u`$ with $`M(u)\ge d`$.

For $`v\notin\{0,25,26\}`$, the following are all such descendants in
every tree of $`\mathcal C`$, grouped in pairs. Omitted rows have none.

```text
 v  t(v)    pairs
 5    44    (2,46)
 7    45    (3,48)
18    29    (8,37)
22    30    (9,39) (10,40)
36    32    (13,45)
43    36    (12,48)
49    49    (2,51)
```

To check the table start at each $`u\ne0`$ and trace the possible
paths toward 0. Enter $`u`$ in the row of each successive ancestor
$`v`$ until reaching 0 or a length greater than $`M(u)`$. The
remaining lengths will only be larger.

- Outside 25 and 26 the only labels with two possible parents are
  $`20,21,23,28,29,30,32`$. Either choice stops the check immediately.
  For example at 23 the two parent lengths 31 and 34 exceed
  $`M(23)=29`$.
- From 25 and 26 the only ancestor within the bound can be the
  other one of these labels, treated separately below.
- The remaining paths are fixed. Only $`2\to5\to49`$ and
  $`48\to43\to7`$ give two entries each.

In every row the two members of each pair are at distance $`d>26`$.
No label in $`[0,52]`$ has two neighbors at such a distance. Thus the
only partner of each listed descendant lies inside the branch. None
can give a legal slide.

### The two central labels

Write $`h`$ for the label carrying 1 and $`z`$ for the one carrying 8.
No other label has either as a possible parent. Their choices are

| $`h`$ | $`P(h)`$ | $`z`$ | $`P(z)`$ |
| ---: | :--- | ---: | :--- |
| 25 | 24, 26 | 26 | 18, 34 |
| 26 | 25, 27 | 25 | 17, 33 |

The unit edge can only change the parent of the leaf $`h`$. When
$`h`$ hangs on $`z`$, cutting the edge of length 8 detaches
$`\{25,26\}`$. Either label can then be reattached by an edge of
length 8. Reattaching at $`h`$ reverses the orientation of the
unit edge toward the root and interchanges the two parent lengths.
When $`h`$ hangs elsewhere, cutting length 8 detaches only $`z`$.

Thus **every slide stays in $`\mathcal C`$**. For a fixed list we can
change parents one at a time. The interchange just described joins
the two lists, so $`\mathcal C`$ is a single component. Each list
gives two choices at each of nine labels. Hence

```math
 |\mathcal C|=2\cdot2^9=1\,024 .
```

Throughout the component $`p_1\in\{24,25,26\}`$. The star at 0 has
$`p_1=0`$, so it lies outside. This proves disconnection.

### Counting more components

We can vary four leaves to obtain two more copies of the component.
Take any row of the following table, with the first row giving the
original assignment.

| $`t(16)`$ | $`t(19)`$ | $`t(31)`$ | $`t(32)`$ |
| ---: | ---: | ---: | ---: |
| 22 | 24 | 25 | 15 |
| 25 | 22 | 24 | 15 |
| 22 | 15 | 24 | 25 |

No other label can have any of these four as a parent. In the second
row the new parents of 16, 19 and 31 are 41, 41 and 7. In the third
row 19 can hang on 4 or 34, while 31 and 32 hang on 7. In each row
just one of the four leaves has two choices, and every choice stops
the cut check at the first step. The proof applies unchanged. Rooting
at 0 recovers the row, so the three components are disjoint.

Reflecting every label by $`v\mapsto52-v`$ gives another three
components. Their edge of length 2 is $`\{1,3\}`$ while the original
three all have $`\{49,51\}`$. All six miss the star at 0. This proves
the lower bound of seven components.

A SAT solver helped find the first permutation. The proof uses only
the displayed data. A [short checker][check] verifies the cuts and
counts the trees without enumerating them. Disconnection is also
[formalized in Lean][formal].

[check]: ../../scripts/graceful-sliding/check_counterexample.py
[formal]: ../../lean/GracefulSliding/Counterexample.lean

## The Consecutive Spokes Theorem

Call an edge of the form $`\{0, i\}`$ a **spoke** at $`0`$ (its length is $`i`$,
and its lower endpoint is $`p_i = 0`$). The star at $`0`$ is the tree in which
every edge is a spoke. A natural question is how many spokes a gracefully
labeled tree must already contain before a sequence of slides is guaranteed to
transform it into that star. A fixed number of the shortest spokes
is enough, independent of the order of the tree.

**Theorem (Consecutive Spokes Theorem).** *There exists an absolute constant
$`K`$ such that every gracefully labeled tree on $`[0, N]`$ containing the
spokes $`\{0,i\}`$ for $`1\le i\le\min(K,N)`$ can be transformed into the
star at $`0`$ by a finite sequence of slides.*

![Tree with three consecutive spokes and the star at 0](figure4.svg)

*Figure 5. Reaching the star on fourteen vertices.*

Moving each misplaced arc directly to 0 can disconnect the tree.
In [Figure 5](figure4.svg) just six edges are missing from the
star, yet the shortest sequence to the star takes 13 slides.

**The bound is uniform.** The required spokes form a fixed fan at
the left end of the diagram. Their fraction $`K/N`$ tends to zero
as $`N`$ grows.

**The endpoints of the spokes may have other neighbors.** Suppose
that the first $`m`$ spokes are present. They already join
$`[0,m]`$ into a tree, so deleting them leaves one tree rooted at
each label of $`[0,m]`$.

The same spokes force the longest edges. For $`m<N`$ the edges of
lengths $`N-m,\ldots,N`$ must all be spokes. Indeed $`\{0,N\}`$
is forced. In descending order of length $`j`$, any other position
$`\{p,p+j\}`$ with $`p>0`$ would create a cycle. The first $`m`$
spokes join $`p\le m`$ to 0, and the longer spokes already join
$`p+j`$ to 0.

![Tree on [0, 10] with consecutive spokes {0, 1} and {0, 2}](figure5.svg)

*Figure 6. A graceful tree on $`[0, 10]`$ with consecutive spokes
$`\{0, 1\}, \{0, 2\}`$.*

In [Figure 6](figure5.svg) the two black spokes force the three
longest arcs $`\{0,8\},\{0,9\},\{0,10\}`$ at 0, drawn in light blue.
Deleting the black spokes leaves three trees. The orange and green
trees are the paths $`1\text{--}7\text{--}4`$ and $`2\text{--}6`$.
The blue tree at 0 includes two edges hanging off 10.

**The initial spokes can move.** Even when a route to the star exists,
it may require moving some of these spokes temporarily.

![Reaching the star on [0, 7] by temporarily moving spokes 1 and 2](figure6.svg)

*Figure 7. Escaping a frozen-spoke trap on $`[0, 7]`$ in six slides.*

[Figure 7](figure6.svg) demonstrates this on $`[0, 7]`$ ($`N = 7`$) starting at
the tree $`(0, 0, 1, 3, 0, 0, 0)`$, which contains the consecutive spokes
$`\{0, 1\}, \{0, 2\}`$, the forced top spokes $`\{0, 5\}, \{0, 6\}, \{0, 7\}`$,
and two misplaced middle edges $`\{1, 4\}`$ (length $`3`$) and $`\{3, 7\}`$
(length $`4`$).

- If $`\{0, 1\}`$ and $`\{0, 2\}`$ are held fixed, the top spokes cannot move,
  and deleting $`\{3, 7\}`$ isolates vertex $`3`$, which has no other
  length-$`4`$ partner on $`[0, 7]`$. The only legal move is sliding length
  $`3`$ back and forth between $`\{1, 4\}`$ and $`\{4, 7\}`$, leaving
  $`(0, 0, 1, 3, 0, 0, 0)`$ and $`(0, 0, 4, 3, 0, 0, 0)`$ trapped in an
  isolated pair of trees.
- With the initial spokes free, six moves suffice. Slide lengths
  1 and 2 to $`\{1,2\}`$ and $`\{1,3\}`$ in that order. Then put
  lengths 4 and 3 at $`\{0,4\}`$ and $`\{0,3\}`$. Finally restore
  lengths 2 and 1 to $`\{0,2\}`$ and $`\{0,1\}`$.

Thus a tree is in the star component exactly when it can reach a
tree with all the first $`\min(K,N)`$ spokes. In the component
constructed above even the first spoke is out of reach.

### Proof outline

The proof proceeds by induction on the number $`m\ge K`$ of consecutive
spokes at 0. We gain one additional spoke $`\{0,m+1\}`$ at a time.
When $`m\ge\lfloor N/2\rfloor`$, every remaining edge is forced to be
a spoke at 0.

1. **Pass to a rooted forest on $`[0, m]`$.** Delete the first $`m`$ spokes
   $`\{0, 1\}, \ldots, \{0, m\}`$ to obtain a forest of long edges with one tree
   rooted at each label of $`[0, m]`$. An *omission theorem* lets us drop a
   small constant number of long edges and add a small constant number of
   temporary short edges without leaving the original slide component, provided
   every connected component continues to meet $`[0, m]`$.
2. **Follow the permutation cycle of $`m + 1`$.** Orient every long edge toward
   its root in $`[0, m]`$. Assigning each outside vertex $`x > m`$ the length of
   its parent edge defines a permutation of $`[m + 1, N]`$ that fixes every
   length from $`N - m`$ upward. Following the cycle containing $`m + 1`$, we
   attach $`m + 1`$ by a temporary short edge to free its parent length, then
   walk around the cycle replacing each vertex $`x`$'s parent edge by the spoke
   $`\{0, x\}`$.
3. **Build a reattachment chain to every unforced long length.** When a vertex
   $`x`$ on the cycle already lies in the tree rooted at $`0`$, inserting
   $`\{0, x\}`$ first would close a cycle, while dropping its parent edge first
   would detach a component from $`[0, m]`$. Define a set of *reachable* long
   lengths inductively. Start with those whose branches meet a short window
   containing many distinct roots (so they can move directly via a short edge),
   and iteratively adjoin any length whose branch can be reattached to a fresh
   root using an already reachable length. A counting argument shows that every
   unforced long length $`d \in [m + 1, N - m - 1]`$ lies in this closure,
   yielding a finite chain of branches that free the lengths needed to reattach
   one another.
4. **Dislodge blocked roots two pieces at a time.** Earlier steps along this
   reattachment chain may have moved other pieces onto the root we want to use,
   forming an arbitrarily long chain of pieces on that root. We move pieces to
   a fresh root at most two at a time and undo each detour afterward, keeping
   the number of active temporary short edges bounded by a constant.
5. **Finish the cycle and induct.** With $`x`$'s branch moved off root $`0`$, we
   insert $`\{0, x\}`$, drop its old parent edge, and undo the temporary moves.
   Completing the cycle installs $`\{0, m + 1\}`$ and restores the first $`m`$
   spokes, advancing $`m`$ by one.

Across the entire procedure, at most six temporary short edges—and equally many
omitted long lengths—are ever active simultaneously, no matter how long the
reattachment chain or how large $`N`$ becomes. That uniform constant budget is
why a fixed constant number $`K`$ of consecutive spokes at $`0`$ suffices for
every $`N`$.

The formal proof represents edges by differences of basis vectors.
Two labels lie in the same tree of a forest precisely when their
difference is in the span of its edges. In step 2 each replacement
adds a spoke, so termination follows by counting spokes. The proof
inserts new edges before removing old ones, allowing seven temporary
short edges during these operations. It gives no explicit value of
$`K`$.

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

The [definitions](../../lean/GracefulSliding/Basic.lean), [general
test for a closed family](../../lean/GracefulSliding/ClosedFamily.lean),
[disproof](../../lean/GracefulSliding/Counterexample.lean) and
[Consecutive Spokes Theorem](../../lean/GracefulSliding.lean) are in
Lean. The disproof checks disconnection directly. The size and number
of components are separate calculations above.

```lean
def GracefulSlidingConjecture : Prop := ∀ N ≥ 1, (slideGraph N).Connected

theorem disconnected_52 : ¬ (slideGraph 52).Connected

theorem not_gracefulSlidingConjecture : ¬ GracefulSlidingConjecture

theorem consecutive_spokes : ∃ K : ℕ, ∀ (N : ℕ)
    (T : {T : SimpleGraph (Fin (N + 1)) // IsGraceful T}),
    (∀ i : Fin (N + 1), 1 ≤ (i : ℕ) → (i : ℕ) ≤ K → T.val.Adj 0 i) →
    (slideGraph N).Reachable T ⟨starGraph 0, isGraceful_starGraph⟩
```
