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
plane. Vertex labels are introduced solely to name intersection points used in
later steps. Every solid blue line drawn in Steps 2–7 is kept—either as a
hexagon side or as an alignment or intersection line for a subsequent step.

![Steps 1 to 5 of the regular hexagon construction](figure2.svg)

*Figure 2. Steps 1–5: forming $`PQRS`$, drawing the top and bottom rays through
$`E`$ and $`A`$, and cross-aligning $`A, E`$ to produce $`F, B, D`$ and the
alignment diagonals $`AD, EB`$.*

1. **Draw a rhombus anywhere.** Draw two pairs of ruler-width parallel lines
   crossing at an angle to enclose a rhombus, and label its vertices
   $`P, Q, R, S`$ in cyclic order ([Figure 2(a)](figure2.svg)).
2. **Draw one diagonal as a baseline.** Draw the line through $`P`$ and $`R`$,
   extending well past both vertices ([Figure 2(a)](figure2.svg)). The other
   diagonal $`QS`$ need not be drawn; because $`PQRS`$ is a rhombus, the line
   through $`Q`$ and $`S`$ is perpendicular to $`PR`$. The line $`PR`$ is
   intersected in Steps 3 and 4.
3. **Side-align $`Q`$ and $`S`$ to locate $`E`$ and draw the bottom ray.**
   Side-align $`Q`$ and $`S`$ with the ruler on the $`R`$ side and draw a long
   ray along the opposite edge, extending well past $`PR`$ on the $`Q`$ side.
   Call $`E`$ the intersection with $`PR`$ ([Figure 2(b)](figure2.svg)). This
   ray is kept: it carries the hexagon side $`ED`$ and is intersected in Step 5
   to locate $`D`$.
4. **Side-align $`Q`$ and $`S`$ to locate $`A`$ and draw the top ray.**
   Side-align $`Q`$ and $`S`$ with the ruler on the $`P`$ side and draw a long
   ray along the opposite edge, again extending well past $`PR`$ on the $`Q`$
   side. Call $`A`$ the intersection with $`PR`$ ([Figure 2(c)](figure2.svg)).
   This ray carries the hexagon side $`AB`$ and is intersected in Step 5 to
   locate $`B`$.
5. **Cross-align $`A`$ and $`E`$ both ways to locate $`F, B, D`$ and draw
   diagonals $`AD, EB`$.** Cross-align $`A`$ and $`E`$ in one direction and
   draw along both edges; then cross-align $`A`$ and $`E`$ in the other
   direction and draw along both edges again ([Figure 2(d)](figure2.svg)). On
   the $`S`$ side of $`PR`$, the two lines through $`A`$ and $`E`$ meet at
   $`F`$ and form the hexagon sides $`AF`$ and $`EF`$. On the $`Q`$ side, the
   line through $`E`$ meets the top ray from Step 4 at $`B`$, and the line
   through $`A`$ meets the bottom ray from Step 3 at $`D`$; these two lines
   $`EB`$ and $`AD`$ are kept as alignment diagonals for Steps 6 and 7.

![Steps 6 and 7 and the completed regular hexagon](figure3.svg)

*Figure 3. Steps 6–7: side-aligning diagonals $`AD`$ and $`EB`$ to draw sides
$`BC`$ and $`DC`$ and locate $`C`$, completing $`ABCDEF`$.*

6. **Side-align $`AD`$ to draw side $`BC`$.** Side-align the alignment diagonal
   $`AD`$ (drawn in Step 5) with the ruler on the side containing $`B`$, and
   draw along the opposite edge ([Figure 3(a)](figure3.svg)). This line passes
   through $`B`$ and carries the hexagon side $`BC`$, which is intersected in
   Step 7 to locate $`C`$.
7. **Side-align $`EB`$ to draw side $`DC`$ and locate $`C`$.** Side-align the
   alignment diagonal $`EB`$ (drawn in Step 5) with the ruler on the side
   containing $`D`$, and draw along the opposite edge
   ([Figure 3(b)](figure3.svg)). This line passes through $`D`$ and meets the
   line from Step 6 at $`C`$. Together with the four segments $`AB`$, $`AF`$,
   $`FE`$, and $`ED`$ already drawn in Steps 3–5, the six vertices
   $`A, B, C, D, E, F`$ form a regular hexagon ([Figure 3(c)](figure3.svg)).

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
