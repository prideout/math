# Constructing a Regular Hexagon with a Two-Sided Ruler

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

**Construction.** *Starting from an empty plane and using only an unmarked
two-sided ruler of width $`1`$, seven steps suffice to construct the six
vertices and six edges of a regular hexagon $`ABCDEF`$ of side length
$`2/\sqrt{3} \approx 1.1547`$ (in units of the ruler width).*

Less formally: with nothing more than an ordinary straight ruler whose
graduations are ignored, seven placements of the ruler produce an exact regular
hexagon, without simulating a compass construction.

The construction below builds directly on David K. Butler's equilateral
triangle and isometric grid constructions [[1]][ref]. We first define the three
fundamental operations used throughout—**Side Align**, **Cross Align**, and
**Rhombus**—and then give the regular hexagon construction step by step,
omitting the proof.

## Fundamentals

Like a classical one-sided straightedge, a two-sided ruler can draw a line
anywhere, a line through a given point, or the unique line through two given
points. Beyond those moves, its two parallel edges at fixed unit distance
$`w = 1`$ enable three basic operations that drive the hexagon construction.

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

The following seven steps construct a regular hexagon $`ABCDEF`$ from a blank
plane. Vertex labels are introduced solely to name the intersection points used
in subsequent steps.

![Steps 1 to 5 of the regular hexagon construction](figure2.svg)

*Figure 2. Steps 1–5: forming the rhombus $`PQRS`$, locating $`E`$ and $`A`$,
and cross-aligning $`A`$ and $`E`$ both ways.*

1. **Draw a rhombus anywhere.** Draw two pairs of ruler-width parallel lines
   crossing at an angle to enclose a rhombus, and label its vertices
   $`P, Q, R, S`$ in cyclic order ([Figure 2(a)](figure2.svg)).
2. **Draw one diagonal of the rhombus.** Draw the line through $`P`$ and $`R`$,
   extending well past both vertices ([Figure 2(a)](figure2.svg)). The other
   diagonal $`QS`$ does not need to be drawn; because $`PQRS`$ is a rhombus,
   the line through $`Q`$ and $`S`$ is perpendicular to $`PR`$.
3. **Side-align $`Q`$ and $`S`$ on one side to locate $`E`$.** Side-align the
   points $`Q`$ and $`S`$ with the ruler on the $`R`$ side and draw a long line
   along the opposite edge, extending well past $`PR`$ on the $`Q`$ side. Call
   $`E`$ the point where this line meets $`PR`$ ([Figure 2(b)](figure2.svg)).
4. **Side-align $`Q`$ and $`S`$ on the other side to locate $`A`$.** Side-align
   $`Q`$ and $`S`$ with the ruler on the $`P`$ side and draw a long line along
   the opposite edge, again extending well past $`PR`$ on the $`Q`$ side. Call
   $`A`$ the point where this line meets $`PR`$ ([Figure 2(c)](figure2.svg)).
5. **Cross-align $`A`$ and $`E`$ in both directions.** Cross-align $`A`$ and
   $`E`$ in one direction and draw along both edges of the ruler; then
   cross-align $`A`$ and $`E`$ in the other direction and draw along both edges
   again ([Figure 2(d)](figure2.svg)). On the $`S`$ side of $`PR`$, the two
   lines through $`A`$ and $`E`$ meet at a point $`F`$. On the $`Q`$ side of
   $`PR`$, the line through $`E`$ meets the line from Step 4 at $`B`$, and the
   line through $`A`$ meets the line from Step 3 at $`D`$.

![Steps 6 and 7 and the completed regular hexagon](figure3.svg)

*Figure 3. Steps 6–7: side-aligning $`AD`$ and $`EB`$ to locate $`C`$ and
complete the regular hexagon $`ABCDEF`$.*

6. **Side-align $`AD`$ to draw the side through $`B`$.** Side-align the line
   $`AD`$ (drawn in Step 5) with the ruler on the side containing $`B`$, and
   draw along the opposite edge ([Figure 3(a)](figure3.svg)). This line passes
   directly through $`B`$.
7. **Side-align $`EB`$ to locate $`C`$ and complete $`ABCDEF`$.** Side-align
   the line $`EB`$ (drawn in Step 5) with the ruler on the side containing
   $`D`$, and draw along the opposite edge ([Figure 3(b)](figure3.svg)). This
   line passes through $`D`$ and meets the line from Step 6 at a point $`C`$.
   Together with the four segments $`AB`$, $`AF`$, $`FE`$, and $`ED`$ already
   drawn in Steps 3–5, the six vertices $`A, B, C, D, E, F`$ form a regular
   hexagon ([Figure 3(c)](figure3.svg)).

As an immediate bonus, extending the six lines carrying the sides of $`ABCDEF`$
produces a regular six-pointed star with $`ABCDEF`$ as its central hexagon, and
repeatedly side-aligning the three families of parallel lines tiles the plane
with an isometric grid.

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
