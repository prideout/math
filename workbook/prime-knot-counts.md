# Attack Plan: Counting Prime Knots

- [Where to start](#where-to-start)
- [Two ways to count](#two-ways-to-count)
- [What is known](#what-is-known)
- [Alternating knots](#alternating-knots)
- [Doubling a crossing](#doubling-a-crossing)
- [Bounds for the growth rate](#bounds-for-the-growth-rate)
- [The full conjecture](#the-full-conjecture)
- [Angles](#angles)
- [Next milestones](#next-milestones)
- [Reproducing the checks](#reproducing-the-checks)
- [References](#references)

## Where to start

Let $`P_n`$ be the number of prime knots with crossing number $`n`$, where a
knot and its mirror image count once. Let $`P'_n`$ be the same number when the
two images of a chiral knot count separately. There are two goals: better bounds
for these sequences, and the following conjecture.

**Monotonicity Conjecture.** *$`P_n \le P_{n+1}`$ for all $`n`$, and
$`P'_n \le P'_{n+1}`$ for all $`n \ne 3`$.*

The exception is real. There are two trefoils but only one figure-eight knot, so
$`P'_3 = 2`$ and $`P'_4 = 1`$. We did not find the conjecture in the literature.
The main points are:

1. The conjecture holds for **alternating** knots, in both ways of counting
   ([Theorem 1](#alternating-knots)). The proof is an explicit injection: find
   the largest rational piece of the knot, and add one crossing to it.
2. For all prime knots, we have a stronger conjecture that is easy to test:
   [doubling a crossing](#doubling-a-crossing) matches the knots with $`n`$
   crossings to different knots with $`n+1`$ crossings. It holds for
   $`5 \le n \le 12`$.
3. The growth rate of $`P_n`$ is **between 5.516 and 10.083**
   ([Theorem 4](#bounds-for-the-growth-rate)). The best bounds that we found in
   the literature are 4.52 and 10.399.
4. For alternating knots, the growth rate is between 5.516 and 6.086. The best
   upper bound before was the rate for alternating links, 6.148.
5. Bounds like these cannot prove the conjecture, but they give a weak form of
   it: for large $`n`$, we have $`P_m > P_n`$ whenever $`m \ge 1.36\,n`$.
6. For all knots, the hard part is to show that a doubled knot is prime, with
   exactly one more crossing. We prove the crossing number for adequate
   diagrams, and with one possible exception for knots whose Kauffman
   polynomial has the largest degree that a nonalternating knot allows
   ([Propositions 8 and 9](#the-full-conjecture)). For 88% of the nonalternating
   knots with 13 crossings, they apply to some crossing. Primeness stays open.
   We conjecture that both hold for all minimal diagrams, and found no exception
   among about 64,000 doublings. But a proof for all knots needs a lower bound
   for crossing numbers of a new kind
   ([Proposition 10](#why-a-new-idea-is-needed)).

**Status.** The proofs are ours. They have not been reviewed or formalized. The
lower bound in point 3 also relies on floating-point arithmetic. We have not
found points 1 to 5 in the literature, but the search was not exhaustive. The
ingredients of point 1 are standard, and the proof is short, so it may be known
to experts. The doubling move in point 2 is [from 2002](#doubling-a-crossing).
The propositions in point 6 follow quickly from known theorems [12], [15], so
they may be known too. The next step is to have Theorem 1 checked.

## Two ways to count

If $`A_n`$ is the number of amphichiral prime knots, then
$`P'_n = 2P_n - A_n`$. The table has all known values [1], [2]. The last column
counts alternating knots, with mirror images identified.

| $`n`$ | $`P_n`$ | $`A_n`$ | $`P'_n`$ | $`P_n / P_{n-1}`$ | alternating |
| -: | -: | -: | -: | -: | -: |
| 3 | 1 | 0 | 2 | | 1 |
| 4 | 1 | 1 | 1 | 1.00 | 1 |
| 5 | 2 | 0 | 4 | 2.00 | 2 |
| 6 | 3 | 1 | 5 | 1.50 | 3 |
| 7 | 7 | 0 | 14 | 2.33 | 7 |
| 8 | 21 | 5 | 37 | 3.00 | 18 |
| 9 | 49 | 0 | 98 | 2.33 | 41 |
| 10 | 165 | 13 | 317 | 3.37 | 123 |
| 11 | 552 | 0 | 1104 | 3.35 | 367 |
| 12 | 2176 | 58 | 4294 | 3.94 | 1288 |
| 13 | 9988 | 0 | 19976 | 4.59 | 4878 |
| 14 | 46972 | 274 | 93670 | 4.70 | 19536 |
| 15 | 253293 | 1 | 506585 | 5.39 | 85263 |
| 16 | 1388705 | 1539 | 2775871 | 5.48 | 379799 |
| 17 | 8053393 | ? | ? | 5.80 | 1769979 |
| 18 | 48266466 | ? | ? | 5.99 | 8400285 |
| 19 | 294130458 | ? | ? | 6.09 | 40619385 |
| 20 | 1847319428 | ? | ? | 6.28 | 199631989 |

So the conjecture holds for $`P_n`$ up to $`n = 20`$. It also holds for
$`P'_n`$, even where $`A_n`$ is unknown: if $`P_{n+1} \ge 2P_n`$, then
$`P'_n \le 2P_n \le P_{n+1} \le P'_{n+1}`$. In general, the two versions differ
only where the sequence grows by less than a factor of two. Both sequences have
the same growth rate, since $`P_n \le P'_n \le 2P_n`$.

## What is known

| Result | Growth rate | Source |
| :--- | :--- | :--- |
| Two-bridge knots | exactly 2 | Exact formula [3] |
| Alternating prime links | exactly $`(101 + \sqrt{21001})/40 \approx 6.1479`$ | [4] |
| Alternating prime knots | The limit exists | [5] |
| Prime knots, lower bound | 4, then 4.45, then 4.52 | [6], [7] |
| Prime knots and links, upper bound | 13.5, then $`(91 + \sqrt{13681})/20 \approx 10.3983`$ | [8] |

The lower bound 4.52 is from slides of a talk [7]. We did not find a paper with
the proof. It also comes from alternating knots. Alternating knots are
exponentially rare among all prime knots [5], but no explicit lower bound seems
to use the others.

Why is the conjecture hard? For alternating knots, we can read off the crossing
number from a diagram, and we know when two diagrams give the same knot. In
general, neither is true. Almost any way to turn a knot with $`n`$ crossings
into one with $`n+1`$ crossings needs a lower bound for the crossing number of
the result. It is not even known whether the crossing number is additive under
connected sum. Malyutin [9] shows how much depends on such questions: additivity
would contradict the conjecture that almost all prime knots are hyperbolic.
[Proposition 10](#why-a-new-idea-is-needed) makes this precise for the
Monotonicity Conjecture.

## Alternating knots

Let $`a_n`$ and $`a'_n`$ be the numbers of alternating prime knots with $`n`$
crossings, counted like $`P_n`$ and $`P'_n`$.

**Theorem 1.** *$`a_n < a_{n+1}`$ and $`a'_n < a'_{n+1}`$ for all
$`n \ge 4`$.*

For $`n = 3`$ we have $`a_3 = a_4 = 1`$, but $`a'_3 = 2`$ and $`a'_4 = 1`$.

The proof uses three classical facts. A reduced alternating diagram has the
smallest possible number of crossings. Two such diagrams of a prime knot are
related by flypes [10]. Whether the knot is prime can be seen from the diagram.

### Joining the ends of a tangle

A tangle in a knot diagram joins its four ends in pairs, in one of three ways:
$`h`$ (left to right, twice), $`v`$ (top to bottom, twice), or $`x`$ (opposite
ends). The rest of the diagram also joins these ends in one of the three ways.

**Lemma 2.** *If neither side contains a closed curve, then the diagram is a
knot if and only if the two ways are different.*

*Proof.* Two different ways to pair up four points form one cycle. Two equal
ways form two cycles. $`\square`$

A *rational tangle* is built from one crossing by adding crossings one by one,
either beside the tangle or below it. We write it as a positive fraction $`t`$.
A single crossing is $`1`$, a crossing beside $`t`$ gives $`t + 1`$, and a
crossing below $`t`$ gives $`t/(t+1)`$. Every positive fraction $`p/q`$ in
lowest terms occurs exactly once. Its type is $`h`$ if $`p`$ is even, $`v`$ if
$`q`$ is even, and $`x`$ if both are odd.

### Legs

Color the regions of a reduced alternating diagram black and white, and let
$`G`$ be the plane graph with a vertex for each black region and an edge for
each crossing. For a prime knot, $`G`$ is 2-connected. So it has a Tutte
decomposition: a tree whose nodes are bonds (parallel edges), polygons, and
3-connected graphs, glued together along *virtual* edges. The other edges are
the crossings. A flype only moves a crossing to another place in the same bond
or polygon, so the knot determines this tree.

Call a node a *branch node* if it is 3-connected, or if it has at least three
virtual edges. If there is no branch node, then the tree is a path of bonds and
polygons, and the knot is a two-bridge knot. Otherwise, a *leg* is one of the
following.

- A part of the tree that hangs from a branch node and has no branch node
  itself. This is a rational tangle with at least two crossings.
- A single crossing in a 3-connected node.

The *size* of a leg is its number of crossings. Different legs have no crossing
in common.

**Lemma 3.** *Every alternating prime knot that is not two-bridge has a leg.*

*Proof.* Take a branch node such that all other branch nodes lie in one
direction. At most one of its virtual edges leads there. If the node is a bond
or a polygon, then it has at least two more virtual edges, and they lead to
legs. If it is 3-connected, then it has at least six edges, and each of the
others is a crossing or leads to a leg. $`\square`$

### Proof of Theorem 1

**Two-bridge knots.** Their number is
$`b_n = \lfloor (2^{n-3} + 2^{\lfloor (n-3)/2 \rfloor} + 1)/3 \rfloor`$, or
$`1, 1, 2, 3, 7, 12, 24, \ldots`$ from $`n = 3`$ on [3]. If mirror images are
different, the sequence is $`2, 1, 4, 5, 14, 21, 48, \ldots`$, which is
$`(2^{n-2} - 1)/3`$ for even $`n`$, and $`(2^{n-2} + 2^{(n-1)/2} + c)/3`$ for odd
$`n`$, with $`c = 0`$ or $`c = 2`$. Both increase strictly from $`n = 4`$ on.

**Other knots.** We define an injection $`f`$ from those with $`n`$ crossings to
those with $`n+1`$ crossings. Take a leg $`t`$ of the largest size $`N`$. Let
$`O`$ be the way in which the rest of the knot joins its ends. By Lemma 2, the
type of $`t`$ is not $`O`$.

*Case 1: the leg is at a 3-connected node.* Replace $`t`$ by

```math
t' = \begin{cases}
t + 1 & \text{if } O = v, \text{ or if } O = x \text{ and } t \text{ has type } v, \\ 
t/(t+1) & \text{if } O = h, \text{ or if } O = x \text{ and } t \text{ has type } h.
\end{cases}
```

Going through the parities shows that $`t'`$ does not have type $`O`$ either. So
the result is a knot again.

*Case 2: the leg is at a bond or a polygon.* By symmetry, let it be a bond. Then
$`N \ge 2`$ and $`t = s/(s+1)`$ for a rational tangle $`s`$, since the crossings
beside $`t`$ would belong to the bond. Apply the rule of Case 1 to $`s`$, with
the last crossing of $`t`$ as part of the outside. This gives $`s'`$, and
$`t' = s'/(s'+1)`$.

In both cases, the new graph $`G`$ is still 2-connected. So the new diagram is
reduced, alternating and prime, and it has $`n+1`$ crossings. Its tree is the
old one with a longer leg. The other legs did not change, so the new leg is the
*only* one of size $`N+1`$, and all others are smaller.

Now $`f`$ is injective, because we can undo it. Given $`f(K)`$, find its unique
largest leg $`t'`$ and the type $`O`$ of the outside. In Case 1, $`t = t' - 1`$
if $`O = v`$, and $`t = t'/(1 - t')`$ if $`O = h`$. If $`O = x`$, then the first
formula applies if $`t' > 1`$, and the second if $`t' < 1`$. Case 2 is the same
with $`s'`$. The position of the leg does not matter, since a rational tangle
does not change under half-turns. Exchanging the two colors gives the mirror
image. It replaces $`t`$ by $`1/t`$ and swaps $`h`$ and $`v`$, and the rule
respects this. So the argument works for both ways of counting. $`\square`$

The proof gives a bit more: $`a_{n+1} - a_n \ge b_{n+1} - b_n`$, which is about
$`2^n/24`$. The true difference is much larger. The script
[`check_alternating.py`](../scripts/prime-knot-counts/check_alternating.py)
builds $`f(K)`$ for all alternating knots with at most 10 crossings and confirms
that the images are different knots.

## Doubling a crossing

Theorem 1 breaks down for other knots, since a minimal diagram no longer
determines a canonical tree. But the basic move still makes sense. In a knot
diagram, replace one crossing by a twist of two crossings with the same sign.
There are two directions for the twist. By Lemma 2, exactly one of them gives a
knot, because the two twists have types $`h`$ and $`v`$, and the outside has one
of these types. We say that this *doubles* the crossing.

This move is not new. It is the operator $`D`$ of Rankin, Schermann and Smith
[14], who proved that it turns a prime alternating knot into one with one more
crossing. With three more operators, they generate all prime alternating knots
with $`n+1`$ crossings from those with $`n`$. They do not compare the two
numbers. Their result does not do this by itself, since one knot can arise from
several others, and several knots can come from one.

Let $`D_n`$ be the bipartite graph between the prime knots with $`n`$ crossings
and those with $`n+1`$ crossings, where $`K`$ and $`K'`$ are joined if some
minimal diagram of $`K`$ becomes a diagram of $`K'`$ by doubling a crossing.

**Doubling Conjecture.** *For every $`n \ge 3`$, the graph $`D_n`$ has a
matching that covers all knots with $`n`$ crossings.*

This implies $`P_n \le P_{n+1}`$. The trefoil gives the figure-eight knot, and
the figure-eight knot gives $`5_2`$, so it holds for $`n = 3`$ and $`4`$. For
larger $`n`$ we used only one diagram for each knot, the one in the table of
Hoste and Thistlethwaite, and identified the results with SnapPy.

| $`n`$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| :--- | -: | -: | -: | -: | -: | -: | -: | -: |
| Prime knots | 2 | 3 | 7 | 21 | 49 | 165 | 552 | 2176 |
| Matched | 2 | 3 | 7 | 21 | 49 | 165 | 552 | 2176 |
| Nonalternating | 0 | 0 | 0 | 3 | 8 | 42 | 185 | 888 |
| Matched to nonalternating | 0 | 0 | 0 | 3 | 8 | 42 | 185 | 888 |

The last row is a separate matching that uses only nonalternating knots. So the
numbers of nonalternating knots seem to increase for the same reason.

A knot without any neighbor in $`D_n`$ would disprove the Doubling Conjecture.
In all of its minimal diagrams, doubling a crossing would never give a prime
knot with exactly one more crossing. There is none with at most 12 crossings.
In fact, every doubling of these diagrams gives a prime knot with exactly
$`n+1`$ crossings ([below](#the-strong-doubling-conjecture)).
The injection in Theorem 1 is not always a doubling, so the conjecture is open
even for alternating knots.

## Bounds for the growth rate

**Theorem 4.**

1. *For alternating knots,
   $`5.516 < \lim_{n \to \infty} \sqrt[n]{a_n} < 6.0854`$.*
2. *For all prime knots, $`5.516 < \liminf_{n \to \infty} \sqrt[n]{P_n}`$ and
   $`\limsup_{n \to \infty} \sqrt[n]{P_n} < 10.0822`$. In fact
   $`P_n \le 0.0047 \cdot 10.0822^n`$ for all $`n \ge 2`$.*
3. *For prime links, the upper growth rate is less than $`10.1426`$.*

The upper bounds are checked in exact rational arithmetic. The lower bound is a
numerical computation with a margin of about $`6 \cdot 10^{-5}`$.

The method is that of Sundberg and Thistlethwaite [4] for alternating links,
which Stoimenow [8] extended to all links. They cut a diagram into tangles along
circles that meet it in four points, and get an equation for the generating
function. We add two things: we keep track of how each tangle joins its ends, so
that we can count knots instead of links, and we remove more redundant diagrams
of nonalternating knots.

### An equation with three types

Let $`a(z)`$ count the alternating tangles of type $`h`$, up to flypes, by their
number of crossings. By symmetry, it also counts those of type $`v`$. Let
$`b(z)`$ count those of type $`x`$. We leave out all tangles that contain a
closed curve. Every tangle is of one of these kinds.

- A single crossing, of type $`x`$.
- A horizontal sum of at least two tangles. By flypes, its crossings can be
  moved to the right end. The other summands are vertical sums or polyhedral.
- A vertical sum, which is a horizontal sum turned by $`90^\circ`$.
- A *polyhedral* tangle: a 3-connected template with smaller tangles in its
  slots.

Types multiply in a horizontal sum: $`h`$ is the identity, $`x \cdot x = h`$,
and $`x \cdot v = v \cdot x = v`$. The product $`v \cdot v`$ contains a closed
curve, so we drop it. If $`N`$ is the generating function of the allowed
summands, with values in this algebra, then the horizontal sums are

```math
H = \frac{1}{1 - N} \cdot \frac{1}{1 - zx} - 1 - N - zx .
```

For the polyhedral tangles, we need to know how many ways to fill a template
give a tangle without closed curves. For a plane graph $`M`$ with $`E`$ vertices
of degree four, let $`Z_M(a, b)`$ be the sum of $`a^{\#h + \#v}\, b^{\#x}`$ over
all ways to choose a type at every vertex such that one closed curve results.
Then the polyhedral tangles of types $`h`$ and $`x`$ are counted by

```math
Q_h = \sum_M \frac{4}{|\mathrm{Aut}(M)|} \frac{\partial Z_M}{\partial b},
\qquad
Q_x = \sum_M \frac{4}{|\mathrm{Aut}(M)|}
\left( \frac{\partial Z_M}{\partial a} - \frac{\partial Z_M}{\partial b} \right).
```

Here $`M`$ runs over the medial graphs of 3-connected plane graphs, up to
homeomorphisms of the sphere. This follows from Lemma 2: remove a vertex from
$`M`$, and look at which types at this vertex close up the rest to a knot. We
computed the sums for all $`M`$ with $`E \le 25`$, which are the templates with
at most 24 slots. Without the restriction to one closed curve, we would only
need the number $`q_m`$ of templates with $`m`$ slots. These numbers grow like
$`4^m`$, and $`\sum_m q_m/4^m = 1/540`$ [8].

The numbers of alternating knots and of alternating tangles of type $`h`$ have
the same growth rate, since at least 2 and at most $`8(2n-3)`$ tangles close up
to the same knot [4], [5].

### The lower bound

If we leave out all templates with more than $`m`$ slots, then we count only
some of the knots, but we count them exactly. The growth rate is $`1/z_0`$,
where $`z_0`$ is the largest $`z`$ for which the system of equations has a
solution.

| Slots | 5 | 9 | 13 | 17 | 21 | 24 |
| :--- | -: | -: | -: | -: | -: | -: |
| Lower bound | 4.594 | 4.989 | 5.227 | 5.369 | 5.463 | 5.516 |

The first column uses only one template, the octahedron without a vertex, and
is already better than 4.52. Malyutin [6] asks for bounds
$`\alpha \le \liminf \sqrt[n]{P_n}`$ and $`\limsup \sqrt[n]{P_n} \le \beta`$ with
$`\alpha^3 > \beta^2`$. The slides [7] name $`\alpha > 4.765`$ as the next aim.
We have $`5.516^3 > 167`$ and $`10.0822^2 < 102`$.

To confirm that there is no solution at $`z = 1/5.516`$, we use a convexity
argument. If $`y = F(y)`$ is the system and $`y_i = e^{s_i}`$, then every
function $`F_i(e^s)\,e^{-s_i}`$ is convex in $`s`$, because $`F`$ has
nonnegative coefficients. We found weights $`u_i`$ with sum 1 such that the
minimum of $`\sum_i u_i F_i(e^s)\,e^{-s_i}`$ is larger than 1. At a solution it
would be equal to 1.

### The upper bound for alternating knots

Now we keep the templates with more than 24 slots, but count all their fillings,
even those with closed curves. There are $`q_m (2a+b)^m`$ of them for $`m`$
slots. If $`2a + b \le 1/4`$, they add up to at most $`1.1 \cdot 10^{-4}`$. To
prove that the series converge at a given $`z`$, it is enough to find positive
numbers $`y`$ with $`F(y) \le y`$. We found such numbers for
$`z = 1/6.0854`$.

### Fewer diagrams for nonalternating knots

Every prime knot has a diagram with the smallest possible number of crossings.
We may assume that its mirror image is chosen such that a given crossing is
positive. Removing this crossing leaves a tangle of type $`h`$ or $`v`$, so
$`P_n`$ is at most the number of such tangles with $`n - 1`$ crossings that
occur in minimal diagrams. Now each crossing has a sign, where all signs are
equal in an alternating tangle. Stoimenow [8] uses that a horizontal sum in a
minimal diagram cannot have crossings of both signs. We use two more rules.

**Rule A.** *In a minimal diagram, a horizontal sum with a positive crossing has
no summand that is a vertical sum with a negative crossing.*

*Proof.* By flypes, we may assume that the two crossings are next to each other.
So the sum contains a tangle $`T`$ with one crossing to its left and another one
above it. Since the signs are different, one strand passes over both crossings
or under both. This strand starts at one end of $`T`$, runs around $`T`$, and
crosses the strands at two other ends. If it runs around $`T`$ in the other
direction, then it only crosses the strand at the fourth end. This removes a
crossing. $`\square`$

**Rule B.** *We only need horizontal sums without crossings in which the
summands with positive crossings come before those with negative crossings.*
(Here "with positive crossings" means that the summand is a vertical sum that
has positive crossings itself.)

*Proof.* Let $`T`$ be a tangle, and let $`T^r`$ be $`T`$ turned by $`90^\circ`$.
Reading the proof of Rule A backwards, the vertical sum of a positive crossing
and $`T`$ is equal to the horizontal sum of a positive crossing and $`V`$, where
$`V`$ is the vertical sum of a negative crossing and $`T^r`$. The same holds
with the signs exchanged. So if a negative summand and a positive one are
neighbors, we can turn both around. This creates one horizontal crossing of each
sign, and they cancel. The number of crossings is the same as before, and the
two summands have exchanged their signs.

In this way we can sort the summands. Then we sort the horizontal and vertical
sums inside of them, by induction on the number of crossings. Sorting a sum on
the inside does not change its own kind, so the outer sum stays sorted.
$`\square`$

Let $`N_0`$ count the summands without crossings of their own, including the
polyhedral ones, and let $`N_1`$ count those with positive crossings. With
$`S = 1/(1 - N_0 - N_1)`$, the horizontal sums without crossings are
$`S + S N_1 S - 1 - N_0 - 2N_1`$, and those with positive crossings are
$`S\,zx/(1 - zx) - zx`$ if we collect the crossings in one place. Each rule
improves the bound.

| Upper bound for the growth rate | Links | Knots |
| :--- | -: | -: |
| Only cancel opposite crossings [8] | 10.3983 | |
| With Rule A | 10.1568 | 10.087 |
| With Rules A and B | 10.1426 | 10.0822 |

At $`z = 1/10.0822`$ we have $`2a \le 0.0463`$. Since $`P_n`$ is at most the
coefficient of $`z^{n-1}`$ in $`2a(z)`$, this gives the explicit bound in
Theorem 4.

### What this says about monotonicity

**Corollary 5.** *For all sufficiently large $`n`$, we have $`P_m > P_n`$ for
all $`m \ge 1.36\,n`$. In particular, $`P_{k+1} > P_k`$ for some $`k`$ with
$`n \le k < 1.36\,n`$.*

*Proof.* Otherwise $`5.516^m < P_m \le P_n < 10.0822^n`$ for some large $`n`$
and $`m \ge 1.36\,n`$. But $`\log 10.0822 / \log 5.516 < 1.354`$. $`\square`$

Better bounds bring the factor closer to 1. But even if we knew the growth rate
exactly, there could still be single steps where the sequence goes down.

### Where the true values may lie

Schaeffer and Zinn-Justin [11] conjecture that $`a_n`$ behaves like
$`c\,\mu^n n^{\gamma - 3}`$ with $`\gamma = -(1 + \sqrt{13})/6`$. If we fit this,
with a correction of order $`1/n`$, to the known values of $`a_n`$ up to
$`n = 20`$, $`22`$ and $`24`$, then we get $`\mu \approx 6.25`$, $`6.11`$ and
$`6.06`$. So the upper bound for alternating knots seems to be close to the
truth, and the lower bound is not. For all prime knots, Malyutin [7] expects a
growth rate of about 7.

## The full conjecture

Doubling is the natural way to go from $`n`$ to $`n+1`$ crossings. To prove the
Monotonicity Conjecture with it, two things are needed.

1. *Certification:* the doubled knot is prime, with exactly $`n+1`$ crossings.
2. *Recovery:* different knots can be sent to different knots.

For alternating knots, both follow from the flyping theorem, and Theorem 1 is
built on this. Here we prove certification for two large classes of
nonalternating knots, explain why a proof for all knots needs a new idea, and
collect patterns about recovery.

### Twist families

Let $`D`$ be a diagram of a knot $`K`$ with $`n`$ crossings, and let $`p`$ be a
crossing of $`D`$. By Lemma 2, the rest of the diagram has type $`h`$ or $`v`$.
Replace $`p`$ by a twist of $`|m|`$ crossings, in the direction in which the
twist never has the type of the rest, with crossings like $`p`$ if $`m > 0`$
and the opposite ones if $`m < 0`$. Call the result $`K_m`$. So $`K_1 = K`$,
$`K_2`$ doubles $`p`$, $`K_0`$ is a smoothing of $`p`$ and $`K_{-1}`$ changes
$`p`$. The other smoothing of $`p`$ gives a link $`L`$. We write
$`\langle K_m \rangle`$ and $`\langle L \rangle`$ for the Kauffman brackets of
these diagrams.

**Lemma 6.**

1. *Every $`K_m`$ is a knot, and the two strands of the twist run in opposite
   directions.*
2. *For the Kauffman bracket, and for $`\varepsilon = 1`$ or
   $`\varepsilon = -1`$ depending on $`p`$, we have
   $`(A^2 + A^{-2}) \langle K_m \rangle = A^{-\varepsilon m} X + (-A^{3\varepsilon})^m Y`$,
   where $`X`$ and $`Y = -\langle L \rangle`$ do not depend on $`m`$.*
3. *Unless all $`K_m`$ have the same Jones polynomial up to a factor
   $`\pm t^k`$, there is a constant $`C`$ such that
   $`|m| - C \le c(K_m) \le |m| + n - 1`$ for all $`m`$.*

*Proof.* (1) Say that the rest has type $`v`$; the other case is the same after
a rotation. Then the twist is horizontal, so it has type $`x`$ for odd $`m`$ and
$`h`$ for even $`m`$, and Lemma 2 applies. The rest joins the two left ends of
the twist to each other, so the knot leaves the twist at one of them and enters
it at the other.

(2) Smoothing the crossings of the twist one at a time, as in the usual
computation for a twist, gives
$`\langle K_m \rangle = A^{-\varepsilon m} \langle K_0 \rangle + f_m \langle L \rangle`$
with $`(A^2 + A^{-2}) f_m = A^{-\varepsilon m} - (-A^{3\varepsilon})^m`$. We
also checked the resulting recurrence numerically on several families.

(3) We have $`Y \ne 0`$, since the bracket of a link does not vanish. If
$`X = 0`$, then all $`K_m`$ have the same bracket up to a power of $`-A^3`$. If
$`X \ne 0`$, then for large $`|m|`$ the two terms in (2) have disjoint ranges of
degrees. So the span of $`\langle K_m \rangle`$ is $`4|m|`$ plus a constant,
and the span of the Jones polynomial is $`|m|`$ plus a constant. This span is a
lower bound for the crossing number, and $`K_m`$ has a diagram with
$`n - 1 + |m|`$ crossings. $`\square`$

The bracket is easier here than the Jones polynomial itself. Going from $`K_m`$
to $`K_{m+1}`$ reverses the direction of the knot along a part of the rest, and
the crossings between this part and the others change their sign.

So twisting at a crossing adds crossings at rate one. Baker and Motegi [18]
study the growth of crossing numbers under twisting in general. The Strong
Doubling Conjecture below says that for a minimal diagram nothing is lost, even
at the first crossing: $`c(K_m) = n + m - 1`$ for all $`m \ge 1`$.

### Adequate diagrams

Each crossing can be smoothed in two ways, called $`A`$ and $`B`$. Smoothing
every crossing the $`A`$ way gives disjoint circles, the *$`A`$-state*. The
diagram is *$`A`$-adequate* if no crossing joins a circle of its $`A`$-state to
itself, and *adequate* if it is $`A`$-adequate and $`B`$-adequate. An adequate
diagram has the smallest possible number of crossings [12].

When $`p`$ is doubled, smoothing both new crossings in the same way either cuts
out the bigon between them as a small circle, or runs along it. Let $`s`$ be
the state in which the bigon becomes a circle, and $`s'`$ the other one.

**Lemma 7.** *Doubling $`p`$ adds one circle to the $`s`$-state and none to the
$`s'`$-state. The new diagram is $`s`$-adequate if and only if all crossings of
$`D`$ other than $`p`$ are, and $`s'`$-adequate if and only if $`D`$ is.*

*Proof.* In the $`s`$-state, the two new crossings join the new circle to the
two arcs that $`p`$ joins in the $`s`$-state of $`D`$. In the $`s'`$-state, both
join the two arcs that $`p`$ joins there. Nothing else changes. $`\square`$

**Proposition 8.** *If $`D`$ is adequate, then $`c(K_m) = n + m - 1`$ for all
$`m \ge 1`$. If $`D`$ is adequate except that $`p`$ joins a circle of the
$`s`$-state to itself, then this still holds for all $`m \ge 2`$.*

*Proof.* Double the newest crossing of the twist again and again. By Lemma 7,
the diagrams of $`K_m`$ with $`m \ge 2`$ are adequate, and so is $`D`$ in the
first case. They have $`n + m - 1`$ crossings, so [12] applies. $`\square`$

If $`D`$ is prime and reduced, then so are these diagrams. A circle that meets
the new diagram in two points and goes through the new bigon crosses both of its
sides. In $`D`$ it would pass through two opposite corners of $`p`$, so $`p`$
would be nugatory. But we do not know whether the knot $`K_m`$ is prime. For
alternating diagrams this follows from the diagram. For adequate ones, Ozawa
[17] lists it as an open problem.

### The Kauffman polynomial

A *bridge* of a diagram is an arc that passes over crossings, and under none.
Thistlethwaite [15, Theorem 4] proved the following. If a diagram with $`n`$
crossings is prime, and its longest bridge passes over $`b`$ crossings, then the
Kauffman polynomial $`F(a, z)`$ has degree at most $`n - b`$ in $`z`$. For a
connected sum of diagrams, $`b`$ becomes the sum of the longest bridges of the
summands. A prime, reduced, alternating diagram has degree exactly $`n - 1`$
[15]. So the degree for a nonalternating prime knot is at most $`c(K) - 2`$. We
call the knot *Kauffman-tight* if equality holds.

**Proposition 9.** *Let $`D`$ be a diagram with $`n`$ crossings of a knot whose
Kauffman polynomial has degree $`n - 2`$ in $`z`$. Let $`p`$ be a crossing such
that two consecutive crossings along the knot, both different from $`p`$, are
both passed over, or both passed under. Then for all $`m \ge 1`$, the degree
for $`K_m`$ is $`n + m - 3`$. So $`c(K_m) \ge n + m - 2`$, and
$`c(K_m) = n + m - 1`$ unless $`K_m`$ is a prime alternating knot.*

*Proof.* Let $`\Lambda_m`$ be the Kauffman polynomial of the diagram of
$`K_m`$ above, before the correction for the writhe. It has the same degree in
$`z`$. The skein relation at a crossing of the twist gives

```math
\Lambda_{m+1} + \Lambda_{m-1} = z \, (\Lambda_m + a^{\pm m} \Lambda_L) ,
```

where $`\Lambda_L`$ belongs to the diagram of $`L`$ with $`n - 1`$ crossings.
The two consecutive crossings are still there, so a bridge of this diagram or of
its mirror image passes over at least two crossings. Mirroring does not change
the degree in $`z`$, so [15, Theorem 4] bounds the degree of $`\Lambda_L`$ by
$`n - 3`$. The degree of $`\Lambda_0`$ is at most $`n - 2`$, since the diagram
of $`K_0`$ has $`n - 1`$ crossings. By induction on $`m`$, the degree of
$`\Lambda_m`$ is $`n + m - 3`$.

Now let $`E`$ be a minimal diagram of $`K_m`$. If $`E`$ is a connected sum, or
prime and not alternating, then [15, Theorem 4] gives $`c(E) \ge n + m - 1`$.
Otherwise $`E`$ is prime, reduced and alternating. Then $`K_m`$ is a prime
alternating knot, and $`c(E) = n + m - 2`$. $`\square`$

In the tables, no doubling gives an alternating knot with fewer crossings, so
the exception does not occur for $`m = 2`$. It can often be excluded directly,
since a prime alternating knot with $`k`$ crossings has a Jones polynomial of
span $`k`$. The leading coefficient of $`F`$ does not help: it is
$`\kappa\, a^j (a + a^{-1})`$ with $`\kappa > 0`$ for prime alternating knots
[15], but almost always also for Kauffman-tight ones.

For the nonalternating knots in KnotInfo [19], the diagrams there give:

| Crossings | 8 | 9 | 10 | 11 | 12 | 13 |
| :--- | -: | -: | -: | -: | -: | -: |
| Nonalternating knots | 3 | 8 | 42 | 185 | 888 | 5110 |
| Kauffman-tight | 3 | 8 | 41 | 175 | 817 | 4433 |
| Adequate | 0 | 0 | 3 | 15 | 78 | 519 |
| A crossing where Proposition 8 or 9 applies | 3 | 8 | 41 | 178 | 825 | 4486 |
| Crossings where they apply | 100% | 100% | 98% | 96% | 93% | 88% |

So for most nonalternating knots with at most 13 crossings, and most of their
crossings, doubling provably does not lower the crossing number. It raises it
by one unless the result is alternating. But the share of Kauffman-tight knots
falls. By [15, Theorem 4], all minimal diagrams of a Kauffman-tight knot have
bridges of length at most 2, so we expect these knots to become rare.

### The Strong Doubling Conjecture

**Strong Doubling Conjecture.** *If $`D`$ is a minimal diagram of a prime knot
$`K`$, then doubling any crossing of $`D`$ gives a prime knot with crossing
number $`c(K) + 1`$.*

By induction, this gives $`c(K_m) = c(K) + m - 1`$ for all $`m \ge 1`$. It also
makes every doubling of every minimal diagram an edge of $`D_n`$, so the
Doubling Conjecture then only asks for a matching.

We doubled every crossing of the tabulated diagram of every prime knot with
$`5 \le n \le 12`$ crossings, 34,520 doublings in all. For the nonalternating
knots, we also doubled every crossing of about 2,500 other minimal diagrams,
which we found by random Reidemeister moves. This gave about 30,000 more
doublings. Each result was a prime knot with exactly $`n+1`$ crossings.

The conjecture works in one direction only. Merging the two crossings of a
bigon in a minimal diagram can lower the crossing number by more than one. In
the tabulated diagrams with 8 to 12 crossings, this happens for 282 of the
1,126 nonalternating knots, and the drop can be as large as 8. The first example
is `K8n1` in the table of Hoste and Thistlethwaite. One of its bigons merges
into a diagram of `K6a3` with 7 crossings. So `K8n1` comes from doubling a
crossing in a diagram of `K6a3` that is not minimal, and the conjecture really
needs $`D`$ to be minimal.

### Why a new idea is needed

**Proposition 10.** *For infinitely many $`n`$, we have
$`P_n > P_{n+1} / 10.0822`$.*

*Proof.* Otherwise $`P_{n+1} \ge 10.0822\, P_n`$ for all large $`n`$, and the
upper growth rate would be at least 10.0822, contrary to Theorem 4.
$`\square`$

So for infinitely many $`n`$, a proof of $`P_n \le P_{n+1}`$ has to find
almost a tenth of all prime knots with $`n+1`$ crossings, and show that they
have this crossing number. Every method that we know does this only for special
classes: reduced alternating diagrams, adequate diagrams [12], Montesinos
diagrams [12], and the Kauffman-tight knots of Proposition 9, whose minimal
diagrams have no bridge over three crossings. Alternating knots are
exponentially rare [5], [13]. We expect the same for the other classes, since
each of them excludes patterns that a large random diagram almost surely
contains. Then no proof can rely on these classes alone.

The Strong Doubling Conjecture is different. It bounds the crossing number of
$`K_2`$ by that of $`K`$, and not by an invariant of $`K_2`$ itself. So it is a
*relative* lower bound. The only general bound of this kind that we know is for
connected sums, and it loses a constant factor:
$`c(K \# K') \ge (c(K) + c(K'))/152`$ [20]. A proof that doubling adds exactly
one crossing would need a new kind of argument.

### Choosing the doubling

Even with certification, recovery needs a matching in $`D_n`$. In the tables,
a knot with $`n`$ crossings has on average 3.1, 3.9, 4.7, 6.0 and 6.7 different
children for $`n = 8, \ldots, 12`$. A child has only 1.5 to 1.9 parents on
average. Only one to five knots for each of these $`n`$ have a single child.

A canonical rule, as in Theorem 1, would be better than a matching. Making a
longest twist longer does not work: for $`n = 5`$, both knots go to the same
knot. One reason is that a doubling never makes a twist longer if its strands
run in the same direction (Lemma 6), so the longest twist need not be the one
that grows. The legs of Theorem 1 avoid this, since a rational tangle can grow
in both directions. Preferring doublings that start a new twist, and otherwise
making the shortest twist longer, leaves a matching for all $`n \le 12`$.

## Angles

**Angle 1: the Doubling Conjecture.** This is the most concrete route to
$`P_n \le P_{n+1}`$. For alternating knots, certification is automatic, so the
first goal is a matching for them that uses only doublings. A matching must
also exist if the knots have symmetries, and this seems to be the hard part.
Doubling a crossing can reverse a part of the knot, and then other twists change
their direction. The data suggest to prefer doublings that start a new twist.

**Angle 2: adequate knots.** By Proposition 8, doubling keeps a diagram
adequate, so certification only lacks primeness. So Theorem 1 may extend to
adequate knots. What is missing is a canonical diagram. For knots with many
Conway spheres, the topological decomposition along these spheres could replace
the tree. Montesinos knots are a good test case: their crossing numbers are
known [12], and they are classified by their rational tangles.

**Angle 3: fix the outside.** Let $`T`$ be the outside of a rational tangle, and
let $`T(p/q)`$ be the knots that we get by filling in $`p/q`$. These are Dehn
fillings of one manifold, the double branched cover of $`T`$. If every prime
knot had a canonical leg, then it would be enough to show for each $`T`$ that
the number of $`p/q`$ for which $`T(p/q)`$ has crossing number $`n`$ does not
decrease. This splits the conjecture into many statements about a single family.

**Angle 4: a better upper bound.** The bound stops where $`2a + b = 1/4`$,
because we count all fillings of the large templates. So we need to show that an
exponentially small part of these fillings is enough. There are two reasons for
this. A template has many regions with three or four sides, and some fillings
close up a curve around such a region. And if a strand passes over several
crossings in a row, it can often be moved to a shorter path.

**Angle 5: a better lower bound.** More templates help only slowly. It would be
better to use a lower bound for the fillings of large templates instead of
leaving them out. Going beyond the growth rate of alternating knots needs other
knots. Thistlethwaite [13] proved that a larger class of links grows strictly
faster than alternating links. An explicit version of this for knots, with
adequate diagrams, looks feasible.

**Angle 6: a relative lower bound.** Let $`D`$ be a minimal diagram of $`K`$
with $`n`$ crossings, and suppose that doubling a crossing gives a knot $`K_2`$
with a diagram $`E`$ with at most $`n`$ crossings. The new twist lies in a ball
whose boundary meets $`K_2`$ in four points. If this ball can be moved so that
$`E`$ shows it as a disk that contains just the twist, then putting one crossing
in place of the twist gives a diagram of $`K`$ with fewer than $`n`$ crossings,
which is impossible. So it would be enough to show that some minimal diagram of
$`K_2`$ shows the ball in this way. This is a question about how a sphere that
meets a knot in four points can sit in a minimal diagram. Known results of this
kind are about essential spheres, and this sphere is not essential, since it
bounds a rational tangle.

**Open question.** Is $`a_{n+1} \ge 2a_n`$ for all $`n \ge 6`$? This holds for
$`n \le 23`$, and the smallest ratio is $`41/18 \approx 2.28`$. For all prime
knots, the same inequality would make the two ways of counting equivalent for
the Monotonicity Conjecture.

## Next milestones

1. Have the proof of Theorem 1 checked, and turn it into a note.
2. Have the proofs of Rules A and B checked, since the upper bound depends on
   them. Replace the floating-point part of the lower bound by exact arithmetic.
3. Test the Doubling Conjecture for $`n = 13`$ and $`14`$, and in the version
   where mirror images are different.
4. Prove the Doubling Conjecture for alternating knots, or find out why the
   symmetric ones cause trouble.
5. Get below 10 in the upper bound with Angle 4.
6. Show that the doubled knots in Propositions 8 and 9 are prime, and remove
   the exception in Proposition 9.
7. Prove the Strong Doubling Conjecture for one class of diagrams where no
   invariant gives the crossing number (Angle 6).

## Reproducing the checks

The scripts are in
[`scripts/prime-knot-counts`](../scripts/prime-knot-counts/). Two of them need
[plantri](https://users.cecs.anu.edu.au/~bdm/plantri/) 5.5, which has to be
compiled by hand.

```sh
cd scripts/prime-knot-counts
uv run check_growth.py
uv run check_doubling.py
uv run check_kauffman.py
uv run check_alternating.py --plantri PATH
uv run make_templates.py --plantri PATH
```

- [`check_growth.py`](../scripts/prime-knot-counts/check_growth.py) checks
  Theorem 4 in about ten seconds. As a test, it reproduces 6.1479, and the
  numbers of alternating tangles with at most 12 crossings (OEIS A047051).
- [`check_doubling.py`](../scripts/prime-knot-counts/check_doubling.py) checks
  the Doubling Conjecture for $`5 \le n \le 11`$ in about ten seconds. With the
  argument `12` it does the last column, which takes about 40 seconds more. It
  also tries the rules for choosing the doubling, and counts the doublings that
  do not give a prime knot with $`n+1`$ crossings. With `--others`, it doubles
  other minimal diagrams too, which takes about two minutes for
  $`8 \le n \le 12`$. With `--merge`, it merges bigons instead.
- [`check_kauffman.py`](../scripts/prime-knot-counts/check_kauffman.py)
  computes the table after Proposition 9 from KnotInfo [19] in a few seconds.
- [`check_alternating.py`](../scripts/prime-knot-counts/check_alternating.py)
  lists all alternating diagrams with at most 10 crossings and sorts them by
  flypes. It confirms the numbers of alternating and two-bridge knots, the
  injection in Theorem 1, and the coefficients of $`a(z)`$ up to 8 crossings.
- [`make_templates.py`](../scripts/prime-knot-counts/make_templates.py)
  recomputes the polynomials $`Z_M`$ with
  [`templates.cpp`](../scripts/prime-knot-counts/templates.cpp), and compares
  them with
  [`templates.txt`](../scripts/prime-knot-counts/templates.txt). It stops at
  $`E = 21`$ unless told otherwise. The full table, up to
  $`E = 25`$, takes about ten minutes on ten cores.

The slides [7] have a table with the number of tangles that are not vertical
sums, for types $`v`$ and $`x`$: $`1, 0, 2, 2, 10, 28, 82, \ldots`$ We get
$`1, 0, 2, 2, 10, 32, 104, \ldots`$ with our reading of the definition. Our
numbers for type $`h`$ agree with the direct enumeration, so we think that the
definitions are different, but this should be cleared up.

## References

1. OEIS Foundation, sequences
   [A002863](https://oeis.org/A002863) (prime knots),
   [A002864](https://oeis.org/A002864) (alternating prime knots),
   [A051767](https://oeis.org/A051767), [A051768](https://oeis.org/A051768) and
   [A052400](https://oeis.org/A052400) (amphichiral prime knots),
   [A047051](https://oeis.org/A047051) (alternating tangles) and
   [A000287](https://oeis.org/A000287) (rooted polyhedral graphs), accessed
   December 22, 2026.
2. Morwen B. Thistlethwaite, "The enumeration and classification of prime
   20-crossing knots," *Algebraic & Geometric Topology* **25** (2025), 329–344,
   [doi:10.2140/agt.2025.25.329](https://doi.org/10.2140/agt.2025.25.329).
3. Claus Ernst and De Witt Sumners, "The growth of the number of prime knots,"
   *Mathematical Proceedings of the Cambridge Philosophical Society* **102**
   (1987), 303–315,
   [doi:10.1017/S0305004100067323](https://doi.org/10.1017/S0305004100067323).
   Cited from [OEIS A018240](https://oeis.org/A018240).
4. Carl Sundberg and Morwen Thistlethwaite, "The rate of growth of the number of
   prime alternating links and tangles," *Pacific Journal of Mathematics*
   **182** (1998), 329–358,
   [pdf](https://msp.org/pjm/1998/182-2/pjm-v182-n2-p06-s.pdf).
5. Harrison Chapman, "On the structure and scarcity of alternating knots,"
   preprint (2018), [arXiv:1804.09780](https://arxiv.org/abs/1804.09780).
6. Andrei Malyutin, "Growth in groups and the number of curves and knots,"
   extended abstract, *Polynomial Computer Algebra* (2020),
   [pdf](https://pca-pdmi.ru/2020/files/71/pca2020_Extended%20abstract_Malyutin-F.pdf).
7. Andrei Malyutin, "The number of prime knots and growth rates in
   (semi)groups," slides on joint work with Artem Aleshin, Tomsk (June 2025),
   [pdf](https://nomc.math.tsu.ru/company/partners/Malyutin.pdf).
8. Alexander Stoimenow, "On the number of links and link polynomials,"
   *Quarterly Journal of Mathematics* **55** (2004), 87–98,
   [preprint](https://stoimenov.net/stoimeno/homepage/papers/nlpol.pdf). The
   bound 13.5 is by Dominic Welsh (1992) and cited from there.
9. Andrei Malyutin, "On the question of genericity of hyperbolic knots,"
   *International Mathematics Research Notices* (2018),
   [arXiv:1612.03368](https://arxiv.org/abs/1612.03368).
10. William Menasco and Morwen Thistlethwaite, "The classification of
    alternating links," *Annals of Mathematics* **138** (1993), 113–171. Cited
    from [4].
11. Gilles Schaeffer and Paul Zinn-Justin, "On the asymptotic number of plane
    curves and alternating knots," *Experimental Mathematics* **13** (2004),
    483–493, [arXiv:math-ph/0304034](https://arxiv.org/abs/math-ph/0304034).
12. W. B. R. Lickorish and Morwen B. Thistlethwaite, "Some links with
    non-trivial polynomials and their crossing-numbers," *Commentarii
    Mathematici Helvetici* **63** (1988), 527–539,
    [doi:10.1007/BF02566777](https://doi.org/10.1007/BF02566777). Cited from
    secondary sources.
13. Morwen Thistlethwaite, "On the structure and scarcity of alternating links
    and tangles," *Journal of Knot Theory and Its Ramifications* **7** (1998),
    981–1004,
    [doi:10.1142/S021821659800053X](https://doi.org/10.1142/S021821659800053X).
    Cited from its abstract and [2].
14. Stuart Rankin, John Schermann and Ortho Smith, "Enumerating the prime
    alternating knots, part I," *Journal of Knot Theory and Its Ramifications*
    **13** (2004), 57–100,
    [arXiv:math/0211346](https://arxiv.org/abs/math/0211346).
15. Morwen B. Thistlethwaite, "Kauffman's polynomial and alternating links,"
    *Topology* **27** (1988), 311–318. Cited from [16].
16. Christine Ruey Shan Lee, "Jones slopes and coarse volume of near-alternating
    links," preprint (2017),
    [arXiv:1708.04900](https://arxiv.org/abs/1708.04900).
17. Makoto Ozawa, "Essential state surfaces for knots and links," *Journal of
    the Australian Mathematical Society* **91** (2011), 391–404,
    [arXiv:math/0609166](https://arxiv.org/abs/math/0609166).
18. Kenneth L. Baker and Kimihiko Motegi, "The stable crossing number of a twist
    family of knots and the satellite crossing number conjecture," *Annali della
    Scuola Normale Superiore di Pisa, Classe di Scienze*,
    [doi:10.2422/2036-2145.202404_011](https://doi.org/10.2422/2036-2145.202404_011),
    [arXiv:2404.05308](https://arxiv.org/abs/2404.05308).
19. Charles Livingston and Allison H. Moore, *KnotInfo: Table of Knot
    Invariants*, [knotinfo.org](https://knotinfo.org), through the Python
    package `database_knotinfo`, accessed December 22, 2026.
20. Marc Lackenby, "The crossing number of composite knots," *Journal of
    Topology* **2** (2009), 747–768,
    [arXiv:0805.4706](https://arxiv.org/abs/0805.4706).
