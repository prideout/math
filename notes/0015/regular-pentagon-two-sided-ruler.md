# Constructing a Regular Pentagon with a Two-Sided Ruler

- [Introduction](#introduction)
- [Fundamentals](#fundamentals)
- [Step-by-step construction](#step-by-step-construction)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

A **two-sided ruler** (also called a *parallel straightedge* or *double
straightedge*) is an unmarked straightedge with two parallel edges separated by
a fixed unit width $`w = 1`$. Although it lacks a compass and any length
markings, a two-sided ruler can locate every point constructible by classical
compass and straightedge [[2–4]][ref], because its fixed width allows distances
and angles to be transferred directly across parallel strips.

**Construction** (David K. Butler [[1]][ref]). *Starting from an empty plane
and using only an unmarked two-sided ruler of width $`1`$, ten steps suffice to
construct the five vertices and five edges of a regular pentagon $`JKLMN`$ of
side length $`\sec 18^\circ \approx 1.0515`$ (in units of the ruler width).*

Less formally: with nothing more than an ordinary straight ruler whose
graduations are ignored, ten placements of the ruler produce an exact regular
pentagon, without simulating a compass construction.

The construction presented below is due to David K. Butler. We first define the
three fundamental operations used throughout—**Side Align**, **Cross Align**,
and **Rhombus**—and then give the regular pentagon construction step by step.
No proof is included here; a full geometric justification appears in [[1]][ref].

## Fundamentals

Like a classical one-sided straightedge, a two-sided ruler can draw a line
anywhere, a line through a given point, or the unique line through two given
points. Beyond those moves, its two parallel edges at fixed unit distance
$`w = 1`$ enable three basic operations that drive the pentagon construction.

![Side Align, Cross Align, and Rhombus operations](figure1.svg)

*Figure 1. Fundamental operations with a two-sided ruler of width $`1`$.*

### Side Align

To **side-align** a line, place one edge of the ruler directly along that line
and draw along the opposite edge ([Figure 1(a)](figure1.svg)). This produces a
new line parallel to the first and at perpendicular distance $`1`$ from it.

Two existing points $`A`$ and $`B`$ can also be side-aligned directly without
first drawing the line $`AB`$: place one edge of the ruler so that it passes
through both $`A`$ and $`B`$, and draw along the opposite edge. Because the
ruler can be placed on either side of the reference line (or of the line
through $`A`$ and $`B`$), there are always two ways to side-align, and each
step specifies which side of the line the ruler occupies.

### Cross Align

To **cross-align** two existing points $`A`$ and $`B`$ (or the endpoints of a
line segment $`AB`$), angle the ruler so that $`A`$ lies on one edge and $`B`$
lies on the opposite edge, then draw along one or both edges
([Figure 1(b)](figure1.svg)).

Cross-alignment is possible whenever the distance $`d`$ between $`A`$ and $`B`$
is at least the ruler width $`1`$. When $`d > 1`$, the fixed perpendicular
separation $`1`$ between the parallel edges forces the ruler edges to meet the
segment $`AB`$ at the acute angle $`\theta = \arcsin(1/d)`$. There are
therefore exactly two ways to cross-align $`A`$ and $`B`$—one tilted in each
direction across $`AB`$, shown solid and dashed in
[Figure 1(b)](figure1.svg).

### Rhombus

To draw a **rhombus** anywhere, place the ruler on the plane and draw along
both edges to obtain a pair of parallel lines at distance $`1`$; then rotate
the ruler to a different angle and draw along both edges again
([Figure 1(c)](figure1.svg)). Because both parallel strips have the same width
$`1`$, the four lines enclose a parallelogram whose adjacent sides are equal—a
rhombus. In particular, its diagonals bisect each other and meet at a right
angle.

A closely related construction builds a rhombus with a *given diagonal* $`AB`$
of length $`d > 1`$: cross-align $`A`$ and $`B`$ in both directions and draw
along both edges each time. The two pairs of parallel lines enclose a rhombus
having $`AB`$ as one diagonal.

## Step-by-step construction

The following ten steps construct a regular pentagon $`JKLMN`$ from a blank
plane. Vertex labels are introduced solely to name intersection points used in
later steps. In the figures below, **solid blue** lines (with arrowheads on
rays that must be extended) are kept for later alignments, intersections, or
pentagon sides, while **dashed red** marks serve only to locate an intersection
point and are never aligned to again.

![Steps 1 to 5 of the regular pentagon construction](figure2.svg)

*Figure 2. Steps 1–5: kept diagonals and baseline ray in blue; point-locating
marks for $`X`$ and $`Z`$ in dashed red.*

1. **Draw a rhombus anywhere.** Draw two pairs of ruler-width parallel lines
   crossing at an angle to enclose a rhombus, and label its vertices
   $`P, Q, R, S`$ in cyclic order ([Figure 2(a)](figure2.svg)).
2. **Draw both diagonals as alignment lines.** Draw the lines through $`P, R`$
   and through $`Q, S`$, extending both past the vertices
   ([Figure 2(a)](figure2.svg)). Because $`PQRS`$ is a rhombus, $`PR`$ and
   $`QS`$ meet at a right angle; both lines are side-aligned and intersected in
   Steps 3–5.
3. **Side-align $`QS`$ to mark $`X`$.** Side-align the diagonal $`QS`$ with the
   ruler on the $`R`$ side and make a short mark along the opposite edge just
   enough to cross $`PR`$. Call this intersection $`X`$
   ([Figure 2(b)](figure2.svg)). This mark only locates $`X`$ and is not used
   again.
4. **Side-align $`PR`$ to locate $`Y`$ and draw a long ray.** Side-align the
   diagonal $`PR`$ with the ruler on the $`S`$ side and draw a long line along
   the opposite edge, extending well past $`QS`$ on the side opposite $`X`$.
   Call $`Y`$ the point where it meets $`QS`$ ([Figure 2(c)](figure2.svg)).
   Unlike Step 3, this ray is kept: it carries the points $`Z`$ and $`J`$ in
   Steps 5 and 6.
5. **Side-align $`QS`$ on the opposite side to mark $`Z`$.** Side-align $`QS`$
   on the $`P`$ side (opposite Step 3) and make a short mark along the opposite
   edge just enough to cross the ray from Step 4. Call this intersection $`Z`$
   ([Figure 2(d)](figure2.svg)). This mark only locates $`Z`$.

![Steps 6 and 7 of the regular pentagon construction](figure3.svg)

*Figure 3. Steps 6–7: marking $`J`$ in dashed red, then cross-aligning $`Y`$
and $`J`$ to locate $`L, M`$ and extend rays $`YL, YM`$ in solid blue.*

6. **Side-align $`X`$ and $`Z`$ to mark $`J`$.** Side-align the points $`X`$
   and $`Z`$ so that the ruler lies on the side of the line $`XZ`$ opposite
   $`Y`$, and make a short mark along the opposite edge just enough to meet the
   ray $`YZ`$ from Step 4. Call this intersection $`J`$
   ([Figure 3(a)](figure3.svg)). The line $`XZ`$ need not be drawn, and the
   mark at $`J`$ serves only to locate $`J`$.
7. **Cross-align $`Y`$ and $`J`$ both ways to locate $`L, M`$ and extend rays
   $`YL, YM`$.** Cross-align $`Y`$ and $`J`$ in one direction and draw along
   both edges; then cross-align $`Y`$ and $`J`$ in the other direction and draw
   along both edges again ([Figure 3(b)](figure3.svg)). The four lines enclose
   a rhombus with diagonal $`YJ`$ and other vertices $`L`$ and $`M`$. The two
   lines through $`J`$ only locate $`L`$ and $`M`$, whereas the two rays
   $`YL`$ and $`YM`$ must be extended well past $`L`$ and $`M`$—they are
   intersected in Step 9 to locate $`K`$ and $`N`$ and carry the pentagon sides
   $`KL`$ and $`MN`$.

![Steps 8 to 10 of the regular pentagon construction](figure4.svg)

*Figure 4. Steps 8–10: drawing the kept alignment side $`LM`$, marking $`K`$
and $`N`$, and completing $`JKLMN`$.*

8. **Draw the line through $`L`$ and $`M`$.** Join $`L`$ and $`M`$ with a
   straight line ([Figure 4(a)](figure4.svg)). This kept line serves both as a
   side of the pentagon and as the alignment line for Step 9.
9. **Side-align $`LM`$ to mark $`K`$ and $`N`$.** Side-align the line $`LM`$ so
   that the ruler lies on the same side of $`LM`$ as $`J`$, and draw along the
   opposite edge just enough to cross both extended rays from Step 7
   ([Figure 4(a)](figure4.svg)). Call $`K`$ the intersection with $`YL`$ and
   $`N`$ the intersection with $`YM`$. This line only locates $`K`$ and $`N`$.
10. **Draw the lines $`JK`$ and $`JN`$.** Join $`J`$ to $`K`$ and $`J`$ to
    $`N`$ ([Figure 4(b)](figure4.svg)). Together with the segments $`KL`$,
    $`LM`$, and $`MN`$ already drawn in Steps 7 and 8, the five vertices
    $`J, K, L, M, N`$ form a regular pentagon.

As an immediate bonus, extending the five lines carrying the sides of
$`JKLMN`$—namely $`YL`$, $`YM`$, $`LM`$, $`JK`$, and $`JN`$—produces a regular
five-pointed star with $`JKLMN`$ as its central pentagon.

## References

1. David K. Butler, "[Two-sided ruler constructions 8: Equilateral triangle and
   regular pentagon][butler]," *Making Your Own Sense* (eight-part series on
   two-sided ruler constructions), 4 July 2026.
2. August Adler, "Ueber die zur Ausführung geometrischer Constructionsaufgaben
   zweiten Grades notwendigen Hilfsmittel," *Sitzungsberichte der Kaiserlichen
   Akademie der Wissenschaften, Mathematisch-Naturwissenschaftliche Classe*
   **99** (1890), 846–859.
3. William Wernick, "Geometric construction: the double straightedge," *The
   Mathematics Teacher* **64**(8) (1971), 697–704.
4. Sandra Kay Birrell, *Euclidean Constructions: Alternate Tools to the
   Traditional Compass and Straightedge*, Master's thesis, California State
   University, Northridge, 1983.

[ref]: #references
[butler]: https://davidkbutler.xyz/2026/07/04/two-sided-ruler-constructions-8-equilateral-triangle-and-regular-pentagon/

## Lean formalization

**Status:** Not formalized. There is no Lean formalization for this note yet.
