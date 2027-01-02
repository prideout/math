---
abstract: >-
  An unmarked two-sided ruler—two parallel straight edges at a fixed unit
  width—is known to have the same constructive power as a compass and
  straightedge, yet allows direct geometric constructions that bypass circle
  simulations entirely. Building on David K. Butler's two-sided ruler
  constructions, we present visual step-by-step procedures for a regular
  pentagon of side length $\sec 18^\circ$ in ten steps, a regular hexagon of
  side length $2/\sqrt{3}$ in eight steps, and a regular octagon of side length
  $2(\sqrt{2} - 1)$ in six steps, and we prove that all three are exact. The
  procedures use three operations: side-aligning a line or pair of points,
  cross-aligning two points across opposite edges of the ruler, and forming a
  rhombus from two ruler-width strips. Each starts from an arbitrary rhombus,
  whose angles turn out not to matter because its diagonals are always
  perpendicular. The proofs are elementary. For the pentagon, two points at
  distance $1 + \sqrt{5}$ force a cross-alignment at exactly $18^\circ$; for the
  hexagon, two points at distance $2$ force one at $30^\circ$; and the sides of
  the octagon lie on eight evenly spaced tangents to a unit circle. The three
  constructions are also formalized in Lean.
---

# Constructing Regular Polygons with a Two-Sided Ruler

- [Introduction](#introduction)
- [Fundamentals](#fundamentals)
- [Two lemmas](#two-lemmas)
- [Regular pentagon](#regular-pentagon)
- [Regular hexagon](#regular-hexagon)
- [Regular octagon](#regular-octagon)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

A **two-sided ruler** (also called a *parallel straightedge* or *double
straightedge*) is an unmarked straightedge with two parallel edges separated by
a fixed unit width $`w = 1`$. Although it lacks a compass and any length
markings, a two-sided ruler can locate every point constructible by classical
compass and straightedge [[2–4]][ref], because its fixed width allows distances
and angles to be transferred directly across parallel strips.

**Theorem 1.** *Starting from an empty plane and using only an unmarked
two-sided ruler of width $`1`$, the step-by-step procedures below construct:*

- *a regular pentagon $`JKLMN`$ of side length
  $`\sec 18^\circ \approx 1.0515`$ in ten steps,*
- *a regular hexagon $`ABCDEF`$ of side length $`2/\sqrt{3} \approx 1.1547`$ in
  eight steps, and*
- *a regular octagon $`ABCDEFGH`$ of side length
  $`2(\sqrt{2} - 1) \approx 0.8284`$ in six steps.*

*Each procedure begins with a rhombus, and works for every choice of it.*

Less formally: with nothing more than an ordinary straight ruler whose
graduations are ignored, a handful of placements produce an exact regular
pentagon, hexagon, or octagon without simulating a compass construction.

The pentagon construction is due to David K. Butler [[1]][ref]; the hexagon and
octagon constructions build on his equilateral triangle, square, and rhombus
methods from the same series. Below we define the three fundamental ruler
operations—**Side Align**, **Cross Align**, and **Rhombus**—together with a
three-lifetime drawing convention, and prove two lemmas about them. We then
present each polygon as a grid of captioned diagrams, followed by a proof that
the result is regular. The proofs rest on one observation each: a
cross-alignment that makes an angle of exactly $`18^\circ`$ (pentagon) or
$`30^\circ`$ (hexagon), and eight lines that are tangent to one circle
(octagon).

## Fundamentals

Like a classical one-sided straightedge, a two-sided ruler can draw a line
anywhere, a line through a given point, or the unique line through two given
points. Beyond those moves, its two parallel edges at fixed unit distance
$`w = 1`$ enable three basic operations.

![Side Align, Cross Align, and Rhombus operations](figure1.svg)

*Figure 1. Fundamental operations with a two-sided ruler of width $`1`$.*

### Side Align

To **side-align** a line, place one edge of the ruler directly along that line
and draw along the opposite edge ([Figure 1(a)](figure1.svg)). This produces a
new line parallel to the first and at perpendicular distance $`1`$ from it. Two
existing points $`A`$ and $`B`$ can be side-aligned directly without first
drawing the line $`AB`$. Because the ruler can sit on either side of the
reference line, there are two ways to side-align.

### Cross Align

To **cross-align** two existing points $`A`$ and $`B`$ separated by distance
$`d > 1`$, angle the ruler so that $`A`$ lies on one edge and $`B`$ lies on the
opposite edge, then draw along one or both edges ([Figure 1(b)](figure1.svg)).
The fixed strip width $`1`$ forces the ruler edges to meet segment $`AB`$ at
the acute angle $`\theta = \arcsin(1/d)`$, giving exactly two cross-alignments
across $`AB`$ (shown solid and dashed).

### Rhombus

To form a **rhombus** anywhere, place the ruler on the plane and draw along
both edges to obtain a pair of parallel lines at distance $`1`$, then rotate
the ruler to a different angle and draw along both edges again
([Figure 1(c)](figure1.svg)). Because both strips have width $`1`$, the four
lines enclose a rhombus whose diagonals bisect each other at a right angle.
Cross-aligning two points $`A, B`$ ($`d > 1`$) in both directions likewise
encloses a rhombus with diagonal $`AB`$.

### Line lifetimes

To keep a hand-drawn construction clean on paper, the diagram grids below
distinguish three line lifetimes:

- **Ephemeral tick (red):** used only to mark a point—never drawn as a full
  line, only tapped with the pencil right where the ruler edge crosses an
  existing line.
- **Temporary line (dashed purple):** drawn lightly so that a subsequent step
  can intersect or align to it (arrowheads mark rays to extend), then erased
  once no longer needed.
- **Polygon side (solid blue / orange):** kept permanently as an edge of the
  finished regular polygon.

## Two lemmas

Every construction starts with a rhombus $`PQRS`$ whose angles are arbitrary.
The first lemma shows that they do not matter.

**Lemma 1.** The diagonals of a rhombus $`PQRS`$ formed by the ruler bisect each
other at a right angle. Let $`O`$ be the point where they meet, and take
coordinates with origin $`O`$, with $`P`$ on the positive $`x`$-axis and $`Q`$
on the positive $`y`$-axis. Then side-aligning $`Q, S`$ draws the lines
$`x = 1`$ (on the $`P`$ side) and $`x = -1`$ (on the $`R`$ side), and
side-aligning $`P, R`$ draws the lines $`y = 1`$ (on the $`Q`$ side) and
$`y = -1`$ (on the $`S`$ side).

*Proof.* Opposite sides of $`PQRS`$ are parallel, so it is a parallelogram. Its
area is the length of any side times the distance to the opposite side. That
distance is $`1`$ for both pairs of sides, so all sides have the same length.
Hence $`PQRS`$ is a rhombus, and its diagonals bisect each other at a right
angle. The lines $`QS`$ and $`PR`$ are then the coordinate axes, and
side-aligning draws the parallels at distance $`1`$. $`\blacksquare`$

**Lemma 2.** Let $`|AB| = d > 1`$ and $`\theta = \arcsin(1/d)`$. The two
cross-alignments of $`A`$ and $`B`$ are mirror images in the line $`AB`$, and
their edges make the angle $`\theta`$ with it. The four edges enclose a rhombus
with diagonal $`AB`$ and sides of length $`d / (2 \cos \theta)`$.

*Proof.* The edge through $`A`$ is a line at distance $`1`$ from $`B`$. If it
makes the angle $`\alpha`$ with $`AB`$, that distance is $`d \sin \alpha`$, so
$`\alpha = \theta`$. There are two such lines, which are mirror images in
$`AB`$, and the edges through $`B`$ are parallel to them. The four edges
therefore enclose a parallelogram whose diagonal $`AB`$ bisects its angles at
$`A`$ and $`B`$, which is a rhombus. Its other two corners lie on the
perpendicular bisector of $`AB`$, so half of the diagonal is
$`d/2 = \ell \cos \theta`$, where $`\ell`$ is the length of a side.
$`\blacksquare`$

## Regular pentagon

![Regular pentagon construction](figure2.svg)

*Proof of Theorem 1 for the pentagon.* Let $`\varphi = (1 + \sqrt{5})/2`$ and
$`s = \sec 18^\circ`$. In the coordinates of Lemma 1, Steps 3 to 5 give

```math
X = (-1, 0), \qquad Y = (0, -1), \qquad Z = (1, -1).
```

**Step 6 gives $`|YJ| = 2\varphi`$.** The line $`XZ`$ is $`x + 2y + 1 = 0`$, and
$`x + 2y + 1`$ is negative at $`Y`$. The normal vector $`(1, 2)`$ has length
$`\sqrt{5}`$, so side-aligning $`X, Z`$ on the side opposite to $`Y`$ draws the
line $`x + 2y + 1 = \sqrt{5}`$. It meets the ray $`y = -1`$ at
$`J = (1 + \sqrt{5}, -1)`$, and so $`|YJ| = 1 + \sqrt{5} = 2\varphi`$.

**Step 7 gives an angle of $`18^\circ`$.** By Lemma 2, the rays $`YL`$ and
$`YM`$ make the angle $`\theta`$ with $`YJ`$, where

```math
\sin \theta = \frac{1}{2\varphi} = \frac{\sqrt{5} - 1}{4} = \sin 18^\circ.
```

Hence $`\theta = 18^\circ`$, and $`YLJM`$ is a rhombus with sides of length
$`2\varphi / (2 \cos 18^\circ) = \varphi s`$. The isosceles triangle $`YLM`$ has
the angle $`36^\circ`$ at $`Y`$ and $`72^\circ`$ at $`L`$ and $`M`$, and its
base is $`|LM| = 2 \varphi s \sin 18^\circ = s`$.

**Step 9 gives four vertices.** The line $`KN`$ is parallel to $`LM`$ at
distance $`1`$, and the rays $`YL`$ and $`YM`$ make the angle $`18^\circ`$ with
the common normal $`YJ`$ of these lines. So $`|KL| = |MN| = \sec 18^\circ = s`$.
Since $`K`$ and $`N`$ lie beyond $`L`$ and $`M`$, the angles $`KLM`$ and $`LMN`$
are $`180^\circ - 72^\circ = 108^\circ`$. Thus $`K, L, M, N`$ are four
consecutive vertices of a regular pentagon with side $`s`$.

**The fifth vertex is $`J`$.** The diagonals of a regular pentagon are
$`\varphi`$ times as long as its sides. The fifth vertex is therefore the point
at distance $`\varphi s`$ from both $`L`$ and $`M`$ that is on the same side of
$`LM`$ as $`K`$. This point is $`J`$, because $`|JL| = |JM| = \varphi s`$ in the
rhombus $`YLJM`$. $`\blacksquare`$

## Regular hexagon

![Regular hexagon construction](figure3.svg)

*Proof of Theorem 1 for the hexagon.* Let $`s = 2/\sqrt{3}`$. We use Lemma 1
with the two axes exchanged, as in the figure: $`Q`$ is on the positive
$`x`$-axis and $`P`$ on the positive $`y`$-axis. Steps 3 and 4 give
$`E = (0, -1)`$ and $`A = (0, 1)`$, with horizontal rays through them.

**Step 5 gives five vertices.** Since $`|AE| = 2`$, the angle in Lemma 2 is
$`\arcsin(1/2) = 30^\circ`$. Let $`G`$ be the point where $`AD`$ and $`EB`$
meet. Then $`AFEG`$ is the rhombus of Lemma 2, with sides of length
$`1/\cos 30^\circ = s`$ and the angle $`60^\circ`$ at $`A`$ and $`E`$. Its
diagonal $`GF`$ divides it into two equilateral triangles, so $`|GF| = s`$. The
lines $`AD`$ and $`EB`$ make the angle $`30^\circ`$ with the vertical line
$`AE`$, hence $`60^\circ`$ with the horizontal rays. So $`GAB`$ and $`GED`$ are
equilateral triangles too, with sides of length $`|GA| = |GE| = s`$. Seen from
$`G`$, the points $`B, A, F, E, D`$ are therefore at distance $`s`$ in the
directions $`60^\circ, 120^\circ, 180^\circ, 240^\circ, 300^\circ`$.

**Steps 6 and 7 give the sixth.** The distance from $`B`$ to the line $`AD`$ is
the height of the triangle $`GAB`$, which is $`s \sqrt{3}/2 = 1`$. So the line
that Step 6 draws, parallel to $`AD`$ at distance $`1`$, passes through $`B`$.
In the same way, the line of Step 7 passes through $`D`$ and is parallel to
$`EB`$. Hence $`GBCD`$ is a parallelogram, and
$`\overrightarrow{GC} = \overrightarrow{GB} + \overrightarrow{GD}`$. The two
vectors on the right have length $`s`$ and directions $`\pm 60^\circ`$, so
their sum has length $`s`$ and direction $`0^\circ`$.

The six points are thus evenly spaced on the circle with center $`G`$ and radius
$`s`$. They form a regular hexagon, whose side is equal to the radius.
$`\blacksquare`$

## Regular octagon

![Regular octagon construction](figure4.svg)

*Proof of Theorem 1 for the octagon.* In the coordinates of Lemma 1, Steps 2 and
3 draw the four lines $`y = \pm 1`$ and $`x = \pm 1`$, so $`WXYZ`$ is a square
with center $`O`$. Its diagonals $`WY`$ and $`XZ`$ pass through $`O`$ and make
the angle $`45^\circ`$ with the axes. Steps 4 and 5 draw the four lines that are
parallel to these diagonals at distance $`1`$.

All eight lines have distance $`1`$ from $`O`$, so they are tangent to the unit
circle with center $`O`$. The points of contact are in the directions
$`0^\circ, 45^\circ, \dots, 315^\circ`$. The vertices $`A, B, \dots, H`$ are the
points where consecutive tangents meet. A rotation by $`45^\circ`$ about $`O`$
permutes the tangents, and hence takes each vertex to the next. So
$`ABCDEFGH`$ is the regular octagon that is circumscribed about the unit circle,
and its side is $`2 \tan 22.5^\circ = 2(\sqrt{2} - 1)`$. $`\blacksquare`$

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

**Status:** Complete (verified end-to-end with no `sorry`).

[`lean/TwoSidedRuler.lean`](../../lean/TwoSidedRuler.lean) proves Theorem 1 as
`pentagon`, `hexagon`, and `octagon`, with the definitions and proofs in
[`lean/TwoSidedRuler`](../../lean/TwoSidedRuler). A placement of the ruler is a
pair of parallel lines at distance $`1`$, and each numbered step is a condition
on such placements. For every rhombus, the theorems say that the steps can be
carried out, and that any points they give are the vertices of a regular polygon
with the stated side. The formal proofs use coordinates throughout, also where
the proofs above use angles.

```lean
/-- A placement of the two-sided ruler, given by a unit vector orthogonal to its
edges and the position of the first edge along this vector. -/
structure Ruler where
  normal : Plane
  norm_normal : ‖normal‖ = 1
  offset : ℝ

def Ruler.near (r : Ruler) : Set Plane := {x | ⟪r.normal, x⟫ = r.offset}
def Ruler.far (r : Ruler) : Set Plane := {x | ⟪r.normal, x⟫ = r.offset + 1}

/-- The line drawn when one edge of the ruler is placed along `A` and `B`, with
the ruler on the side of `U`. -/
def sideAlign (A B U : Plane) : Set Plane :=
  {X | ∃ r : Ruler, A ∈ r.near ∧ B ∈ r.near ∧ r.offset < ⟪r.normal, U⟫ ∧
    X ∈ r.far}

/-- `r₁` and `r₂` are the two cross-alignments of `A` and `B`. -/
def CrossAlign (A B : Plane) (r₁ r₂ : Ruler) : Prop :=
  r₁ ≠ r₂ ∧ (A ∈ r₁.near ∧ B ∈ r₁.far) ∧ (A ∈ r₂.near ∧ B ∈ r₂.far)

/-- The steps of the construction of a regular pentagon. -/
structure PentagonSteps (P Q R S X Y Z J K L M N : Plane) (r₁ r₂ : Ruler) :
    Prop where
  step1 : Rhombus P Q R S
  step3 : X ∈ sideAlign Q S R ∧ X ∈ line[ℝ, P, R]
  step4 : Y ∈ sideAlign P R S ∧ Y ∈ line[ℝ, Q, S]
  step5 : Z ∈ sideAlign Q S P ∧ Z ∈ sideAlign P R S
  step6 : J ∈ sideAlignOpp X Z Y ∧ J ∈ sideAlign P R S
  step7 : CrossAlign Y J r₁ r₂ ∧ L ∈ r₁.near ∩ r₂.far ∧ M ∈ r₁.far ∩ r₂.near
  step9 : K ∈ sideAlign L M J ∩ r₁.near ∧ N ∈ sideAlign L M J ∩ r₂.near

theorem pentagon (h : Rhombus P Q R S) :
    (∃ (X Y Z J K L M N : Plane) (r₁ r₂ : Ruler),
      PentagonSteps P Q R S X Y Z J K L M N r₁ r₂) ∧
    ∀ (X Y Z J K L M N : Plane) (r₁ r₂ : Ruler),
      PentagonSteps P Q R S X Y Z J K L M N r₁ r₂ →
        IsRegular ⟨![J, K, L, M, N]⟩ (1 / cos (π / 10))
```
