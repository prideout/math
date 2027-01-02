---
abstract: >-
  A knot in $S^3$ is slice if it bounds a smoothly embedded disk in $B^4$, and
  ribbon if the disk can be chosen so that the squared distance from the center
  of $B^4$ restricts to a Morse function on it with no interior local maxima.
  Every ribbon knot is slice. The Slice-Ribbon Conjecture, posed by Fox in 1962,
  states that the converse also holds. We state the conjecture, which remains
  open, note Lisca's proof for two-bridge knots, recall the Fox–Milnor Alexander
  polynomial obstruction, construct an explicit ribbon disk for the stevedore
  knot, and briefly survey recent work on fibered knots, cables, and homotopy
  four-sphere candidates.
---

# The Slice-Ribbon Conjecture

- [Introduction](#introduction)
- [Recent progress and candidate counterexamples](#recent-progress-and-candidate-counterexamples)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

A knot $`K \subset S^3 = \partial B^4`$ is **slice** if it is the boundary of a
smoothly embedded disk $`D \subset B^4`$. Notice the role of the extra
dimension: *inside three-dimensional $`S^3`$*, the only knot that bounds an
embedded disk is the unknot, because any disk bounded by a nontrivial knot in
$`S^3`$ must intersect itself. Viewing $`S^3`$ as the boundary of the
four-dimensional ball $`B^4`$ adds a fourth (radial) coordinate moving inward
toward the center. Just as lifting one strand of a crossing curve off a flat
sheet of paper into $`\mathbb{R}^3`$ removes the self-intersection, pushing
colliding sheets of a disk to slightly different radii inside $`B^4`$ can
eliminate self-intersections. A nontrivial knot is slice when this fourth
dimension lets it bound a smoothly embedded disk in $`B^4`$ even though it
cannot bound one in $`S^3`$.

A knot $`K`$ is **ribbon** if it bounds a smoothly embedded disk
$`D \subset B^4`$ on which the squared radial distance from the center of
$`B^4`$ is a Morse function with no local maxima in the interior of $`D`$. Thinking of the
radius as time running from the boundary of $`B^4`$ inward to the center, a
general slice disk traces out a movie of curves in $`S^3`$ in which loops can
split, merge, shrink away to a point (local minima), or appear out of nowhere
(local maxima). This [animation](critical-points.webp) shows all four events for
a disk bounded by the unknot, with curves that stay in a plane. For a ribbon
disk, no new loop is ever born in the interior: only saddles and minima occur.
Equivalently, $`K`$ bounds an immersed disk in $`S^3`$ whose only
self-intersections are *ribbon singularities*—arcs where one sheet of the disk
passes cleanly through the interior of another sheet, like a ribbon threaded
through a slit.

Every ribbon knot is slice by definition, since a ribbon disk is a special kind
of slice disk. The **Slice-Ribbon Conjecture** [[1]][ref] asserts that the
converse also holds:

```math
K \text{ is slice} \iff K \text{ is ribbon}.
```

The conjecture remains open in general, though it has been proved for several
classes of knots—most notably for all two-bridge knots [[3]][ref].

![The trefoil and the stevedore knot](figure1.svg)

*Figure 1. (a) The trefoil is not slice. (b) The stevedore knot is slice.*

A remarkable obstruction to being slice comes from a purely algebraic invariant,
the Alexander polynomial $`\Delta(t)`$:

**Fox–Milnor Theorem** [[2]][ref]. If a knot is slice, its Alexander polynomial
factors as

```math
\Delta(t) = \pm t^k f(t) f(t^{-1})
```

for some integer $`k`$ and some polynomial $`f`$ with integer coefficients.

Evaluating at $`t = -1`$ (where $`t^{-1} = -1`$) turns this four-dimensional
topological condition into a striking arithmetic test: the knot's determinant
must be a perfect square,

```math
|\Delta(-1)| = f(-1)^2.
```

The trefoil in [Figure 1(a)](figure1.svg) has Alexander polynomial
$`t^2 - t + 1`$ and determinant $`|\Delta(-1)| = 3`$, which is not a square, so
it cannot be slice. The stevedore knot in [Figure 1(b)](figure1.svg), listed as
$`6_1`$ in the knot tables, has Alexander polynomial $`2t^2 - 5t + 2`$ and
determinant $`9 = 3^2`$. It passes the full Fox–Milnor test with
$`f(t) = 2t - 1`$, since

```math
2t^2 - 5t + 2 = (2t - 1)(t - 2) = -t(2t - 1)(2t^{-1} - 1).
```

Passing this test does not by itself prove that a knot is slice, but the
stevedore knot does bound a ribbon disk.

![A slice disk for the stevedore knot in four steps](figure2.png)

*Figure 2. A slice disk for the stevedore knot, from the boundary of $`B^4`$
inward.*

An [animated version](figure2.webp) of Figure 2 shows the whole movie.

[Figure 2](figure2.png) builds a ribbon disk for the stevedore knot as a
four-stage movie in $`S^3`$:

- **Band move ((a) to (b)).** Attach the orange band in (a), which carries one
  half-twist, between two arcs of the blue knot. Cutting along the band means
  deleting the two short arcs where the band meets the knot and replacing them
  with the band's two long edges. This single move splits the knot into two
  separate loops, shown in blue and green in (b).
- **Untangling ((b) to (d)).** Although the blue and green loops cross over one
  another in (b), they are neither knotted nor linked. A smooth isotopy in
  $`S^3`$—moving the curves without cutting them or passing one through the
  other—pulls them apart through the intermediate stage (c) into the two flat,
  separated circles in (d).
- **Capping off (d).** Each circle in (d) now bounds a flat orange disk, and the
  two disks are completely disjoint.

To assemble these snapshots into a smooth surface inside $`B^4`$, think of
$`B^4`$ as a stack of concentric $`3`$-spheres shrinking from the boundary
inward toward the center. Place the stevedore knot on the outermost sphere and
carry the curves inward across spheres of decreasing radius. As the loops move,
they sweep out smooth tubes in $`B^4`$ that never intersect each other because
the loops never collide in the movie. At the radius of (a), the orange band
splits the single tube into two at a saddle; at the innermost radius (d), the
two orange disks cap the two tubes off.

Topologically, two disjoint disks joined by a single band form one connected
disk, so the resulting surface is a smoothly embedded disk $`D \subset B^4`$
whose boundary on $`\partial B^4`$ is the stevedore knot. Moreover, the squared
radial distance from the center of $`B^4`$ has just one saddle point (on the band in
(a)) and two local minima (one at the center of each capping disk in (d)), with
no local maxima in the interior. The stevedore knot is therefore ribbon.

![An immersed disk bounded by the stevedore knot](figure3.png)

*Figure 3. A disk in $`S^3`$ with two ribbon singularities, shown in red.*

[Figure 3](figure3.png) shows the equivalent description in $`S^3`$: an immersed
disk bounded by the stevedore knot, after an isotopy of the knot in
[Figure 1(b)](figure1.svg). It consists of two round disks joined by a band,
which carries one half-twist and passes once through each of the round disks.
The surface meets itself only in the two red arcs, and both are ribbon
singularities. Each red arc has two preimages in the disk: one lies in the
interior, and the other cuts across the band from edge to edge. Pushing a
neighborhood of each interior preimage into $`B^4`$ separates the sheets, which
gives an embedded disk.

## Recent progress and candidate counterexamples

Most concordance invariants—including Fox–Milnor [[2]][ref], Tristram–Levine
signatures, and Heegaard Floer invariants—obstruct sliceness itself, so they
vanish on every smoothly slice knot and cannot distinguish a hypothetical
non-ribbon slice knot from a ribbon knot. Recent work has focused on structured
families where ribbonness is unusually rigid:

- **Fibered knots and $`0`$-surgery.** Fibered potential counterexamples were
  connected to the Generalized Property R Conjecture and Andrews–Curtis moves
  in [[4]][ref]. It was shown in [[5]][ref] that either fibered knots
  supporting the tight contact structure are unique in their smooth concordance
  class, or there is a fibered counterexample to the Slice-Ribbon Conjecture.
  Fibered knots sharing the same $`0`$-surgery were further analyzed in
  [[6]][ref], which constructed fibered candidate counterexamples.
- **Cables of fibered knots.** The $`(2, 1)`$-cable of the figure-eight knot,
  known not to be ribbon, stood for decades as a leading potential
  counterexample until involutive Heegaard Floer homology was used to show it
  is not smoothly slice [[7]][ref]. Ribbon obstructions were extended to
  iterated cables of fibered knots in [[8]][ref], isolating new candidate
  families.
- **Large-scale searches and homotopy $`4`$-spheres.** A search of prime knots
  through $`19`$ crossings using ribbon concordances and slice obstructions
  found over $`1.6`$ million ribbon knots alongside potential slice knots
  constructed in homotopy $`4`$-spheres [[9]][ref]. Handle calculus was then
  used to prove that one of these homotopy $`4`$-spheres is standard
  [[10]][ref], establishing smooth sliceness in $`B^4`$ for a fibered knot
  whose ribbon status remains open.

## References

1. Ralph H. Fox, "Some problems in knot theory," in *Topology of 3-Manifolds and
   Related Topics (Proc. The Univ. of Georgia Institute, 1961)*, Prentice-Hall,
   Englewood Cliffs, 1962, 168–176.
2. Ralph H. Fox and John W. Milnor, "Singularities of 2-spheres in 4-space and
   cobordism of knots," *Osaka Journal of Mathematics* **3**(2) (1966), 257–267.
3. Paolo Lisca, "Lens spaces, rational balls and the ribbon conjecture,"
   *Geometry & Topology* **11**(1) (2007), 429–472.
4. Robert E. Gompf, Martin Scharlemann, and Abigail Thompson, "Fibered knots and
   potential counterexamples to the Property 2R and Slice-Ribbon Conjectures,"
   *Geometry & Topology* **14**(4) (2010), 2305–2347.
5. Kenneth L. Baker, "A note on the concordance of fibered knots," *Journal of
   Topology* **9**(1) (2016), 1–4.
6. Tetsuya Abe and Keiji Tagami, "Fibered knots with the same 0-surgery and the
   slice-ribbon conjecture," *Mathematical Research Letters* **23**(2) (2016),
   303–323.
7. Irving Dai, Sungkyung Kang, Abhishek Mallick, JungHwan Park, and Matthew
   Stoffregen, "The (2,1)-cable of the figure-eight knot is not smoothly slice,"
   *Inventiones Mathematicae* **238**(2) (2024), 371–390.
8. Jennifer Hom and JungHwan Park, "Ribbon knots and iterated cables of fibered
   knots," preprint (2025),
   [arXiv:2507.20455](https://arxiv.org/abs/2507.20455).
9. Nathan M. Dunfield and Sherry Gong, "Ribbon concordances and slice
   obstructions: experiments and examples," preprint (2025),
   [arXiv:2512.21825](https://arxiv.org/abs/2512.21825).
10. Trevor Oliveira-Smith, "A Dunfield–Gong 4-sphere is standard," preprint
    (2026), [arXiv:2603.23717](https://arxiv.org/abs/2603.23717).

[ref]: #references

## Lean formalization

**Status:** Not formalized. There is no Lean formalization for this note yet.
