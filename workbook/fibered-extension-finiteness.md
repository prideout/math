# One-band disks of 18nh_00000601

- [The result](#the-result)
- [The question](#the-question)
- [Why the list is finite](#why-the-list-is-finite)
- [Proof of Theorem 1](#proof-of-theorem-1)
- [What it means for one-band disks](#what-it-means-for-one-band-disks)
- [The monodromy](#the-monodromy)
- [An extra constraint](#an-extra-constraint)
- [The first curve](#the-first-curve)
- [From curves to handlebodies](#from-curves-to-handlebodies)
- [Test knots](#test-knots)
- [The list for 18nh_00000601](#the-list-for-18nh_00000601)
- [What is not rigorous yet](#what-is-not-rigorous-yet)
- [Related work](#related-work)
- [Recommendation](#recommendation)
- [References](#references)

This note is about milestone 1 of the
[slice-ribbon workbook](slice-ribbon-conjecture.md): prove that
$`18nh_{00000601}`$ has no ribbon disk with one band. The proofs here are ours.
They have not been refereed or formalized.

## The result

**Claim.** *The closed monodromy of $`18nh_{00000601}`$ extends over exactly one
handlebody. The knot has no ribbon disk with one band.*

The claim depends on a computer search. All its comparisons are exact, but it
relies on Lemma 5 below, which nobody else has checked. So we do not call it a
theorem yet. See [What is not rigorous yet](#what-is-not-rigorous-yet). It says
nothing about ribbon disks with two or more bands.

## The question

Let $`K`$ be a fibered knot of genus $`g`$. Let $`\widehat{F}`$ be its closed
fiber and $`\varphi : \widehat{F} \to \widehat{F}`$ its closed monodromy.
Suppose that $`K`$ has a ribbon disk with one band. Then the exterior of the
disk fibers over the circle, its fiber is a handlebody $`H`$ with
$`\partial H = \widehat{F}`$, and $`\varphi`$ extends over $`H`$
([Proposition 9](slice-ribbon-conjecture.md#one-band)). So the plan is to list
all handlebodies over which $`\varphi`$ extends, and to rule out each one with
the [meridian test](slice-ribbon-conjecture.md#one-band).

A *compression* of $`\varphi`$ is an extension over a compression body $`C`$
with exterior boundary $`\widehat{F}`$. It is *trivial* if $`C`$ is a product,
and *minimal* if it is not a composition of two nontrivial compressions. If
$`\varphi`$ is pseudo-Anosov, it has only finitely many minimal compressions,
and an algorithm finds them all [1], [2, Theorem 1.8].

That does not make the list of handlebodies finite. A genus $`3`$ example in
[2, Example 6.3] is pseudo-Anosov and compresses to the identity map of a torus.
The torus bounds infinitely many solid tori, so the map extends over infinitely
many handlebodies.

## Why the list is finite

For $`18nh_{00000601}`$ the list is finite, and the reason is its Alexander
polynomial.

**Theorem 1.** *Let $`K`$ be a fibered knot of genus $`g`$ such that*

1. *$`\Delta_K(t) = f(t)\,f^*(t)`$ up to units, where $`f`$ is irreducible over
   $`\mathbb{Q}`$ of degree $`g`$ and is not a multiple of its reciprocal
   $`f^*(t) = t^g f(t^{-1})`$, and*
2. *$`\Delta_K(t)`$ is not a polynomial in $`t^k`$ for any divisor $`k \ge 2`$
   of $`g`$.*

*Then every nontrivial compression of $`\varphi`$ is an extension over a
handlebody, and it is minimal. If moreover the $`0`$-surgery on $`K`$ is
hyperbolic, then $`\varphi`$ extends over only finitely many handlebodies.*

**Corollary 2.** *The closed monodromy of $`18nh_{00000601}`$ extends over only
finitely many handlebodies.*

*Proof.* The knot has genus $`5`$ and

```math
\Delta_K(t)
= t^{10} - 2t^9 + t^8 - t^7 + 4t^6 - 7t^5 + 4t^4 - t^3 + t^2 - 2t + 1
= f(t)\,(t^5 - t^2 + 2t - 1),
```

where $`f(t) = t^5 - 2t^4 + t^3 - 1`$ is irreducible, even modulo $`2`$. The
second factor is $`-f^*(t)`$, and it differs from $`f(t)`$. The only divisor to
check is $`k = 5`$, and the coefficient of $`t^9`$ is not zero. The
$`0`$-surgery is hyperbolic, according to SnapPy. $`\square`$

## Proof of Theorem 1

Write $`V = H_1(\widehat{F}; \mathbb{Q})`$, with its intersection form
$`\omega`$. The map $`\varphi_*`$ on $`V`$ has characteristic polynomial
$`\Delta_K`$. By condition 1 the two factors are coprime and irreducible, so the
only invariant subspaces are $`0`$, $`V`$, $`\ker f(\varphi_*)`$ and
$`\ker f^*(\varphi_*)`$. The last two have dimension $`g`$.

They are isotropic. For $`x, y \in \ker f(\varphi_*)`$ we have
$`0 = \omega(f(\varphi_*)x, y) = \omega(x, f(\varphi_*^{-1})y)`$. Up to a power
of $`\varphi_*`$, the map $`f(\varphi_*^{-1})`$ is $`f^*(\varphi_*)`$, which is
invertible on $`\ker f(\varphi_*)`$. So $`\omega`$ vanishes there. The other
subspace is similar.

Let $`C`$ be a nontrivial compression, with interior boundary $`\partial_i C`$
of total genus $`g'`$. Let $`L`$ be the kernel of
$`V \to H_1(C; \mathbb{Q})`$. It is spanned by disjoint curves that bound disks,
so it is isotropic. It is invariant, has dimension $`g - g'`$, and
$`L^\perp / L \cong H_1(\partial_i C; \mathbb{Q})`$. An isotropic subspace has
dimension at most $`g`$, so there are two cases.

**Case 1: $`\dim L = g`$.** Then $`g' = 0`$. The interior boundary has no
spheres, so it is empty, and $`C`$ is a handlebody.

**Case 2: $`L = 0`$.** Then $`g' = g`$ and
$`V \cong H_1(\partial_i C; \mathbb{Q})`$. Since $`C`$ is not a product,
$`\partial_i C`$ has at least two components, and the extension permutes them.

- If there are two or more orbits, one of them spans a proper nonzero invariant
  subspace on which $`\omega`$ is nondegenerate. This is impossible, because the
  only candidates are isotropic.
- If there is one orbit, it has $`k \ge 2`$ components of genus $`g/k`$. Then
  $`\varphi_*`$ permutes $`k`$ blocks cyclically, and its characteristic
  polynomial is $`p(t^k)`$, where $`p`$ belongs to $`\varphi_*^k`$ on one block.
  Condition 2 excludes this.

So every nontrivial compression is a handlebody. A composition of two nontrivial
compressions would start with a nontrivial compression that has nonempty
interior boundary, and there is none. So every compression is minimal. If the
$`0`$-surgery is hyperbolic, then $`\varphi`$ is pseudo-Anosov, and it has
finitely many minimal compressions [2, Theorem 1.8]. $`\square`$

## What it means for one-band disks

**Corollary 3.** *There is a finite list of groups, all of them quotients of
$`\pi_1`$ of the $`0`$-surgery on $`18nh_{00000601}`$, such that the exterior of
every ribbon disk with one band has one of them as its fundamental group. If
none of the groups is generated by two conjugates of the meridian, then the knot
has no ribbon disk with one band.*

The handlebodies come in two kinds, according to whether the kernel on homology
is $`\ker f(\varphi_*)`$ or $`\ker f^*(\varphi_*)`$.
[Computation 11](slice-ribbon-conjecture.md#the-test-on-the-best-candidate)
rules out one handlebody, glued to the $`0`$-surgery in two ways, and both
gluings give the same kind.

## The monodromy

We computed the closed monodromies explicitly. The method finds an ideal
triangulation of the knot exterior that is stacked up in layers over the fiber.
Each tetrahedron is one flip of a triangulation of the fiber. For every result
below, the mapping torus rebuilt from the flips is isometric to the original
manifold. In a short scan of the $`63`$ knots of genus $`3`$, the method worked
for $`50`$. For the others it found no layered triangulation in the time
allowed.

If the puncture of the fiber is a $`1`$-prong point, the invariant foliations do
not survive on the closed surface. This happens for $`18nh_{00000601}`$. In that
case we drilled another closed curve from the $`0`$-surgery, for which the
puncture has at least two prongs. Three different curves gave the same
dilatation for $`18nh_{00000601}`$. The program flipper then finds the invariant
foliations with exact algebraic numbers.

| Knot | Genus | Dilatation | Singularities | Orientable |
|---|---|---|---|---|
| $`18nh_{00000601}`$ | $`5`$ | $`1.528946`$ | eight $`4`$-prong | yes |
| $`8_9`$ | $`3`$ | $`1.754878`$ | four $`4`$-prong | yes |
| $`10_{75}`$ | $`3`$ | $`3.147899`$ | two $`4`$-prong, one $`6`$-prong | yes |
| $`10_{153}`$ | $`3`$ | $`1.556030`$ | eight $`3`$-prong | no |
| $`12n_{318}`$ | $`3`$ | $`1.642819`$ | eight $`3`$-prong | no |

The dilatation of $`18nh_{00000601}`$ is a root of $`f(t)`$. It is as small as
the action on homology allows. This happens exactly when the invariant
foliations are orientable, and a direct check of the train track confirms it.

## An extra constraint

**Proposition 4.** *Let $`K`$ satisfy condition 1 of Theorem 1, and let
$`\varphi`$ be pseudo-Anosov with orientable foliations. Let $`u`$ and $`v`$ be
the classes in $`H^1(\widehat{F}; \mathbb{R})`$ of the two closed $`1`$-forms
that define the foliations. If $`\varphi`$ extends over a handlebody $`H`$, then
either $`u(\gamma) = 0`$ for all curves $`\gamma`$ that bound disks in $`H`$, or
$`v(\gamma) = 0`$ for all of them.*

*Proof.* We have $`\varphi^* u = \mu u`$ and $`\varphi^* v = \mu^{-1} v`$, where
$`|\mu|`$ is the dilatation. So $`\mu`$ is a root of $`f`$ or $`f^*`$. Say it is
a root of $`f`$. Then $`\mu^{-1}`$ is a root of $`f^*`$. If $`x`$ is in
$`\ker f^*(\varphi_*)`$, then $`0 = u(f^*(\varphi_*)x) = f^*(\mu)\,u(x)`$, and
$`f^*(\mu) \ne 0`$ because the factors are coprime. So $`u(x) = 0`$. In the same
way, $`v`$ vanishes on $`\ker f(\varphi_*)`$. By the proof of Theorem 1, the
classes of all $`\gamma`$ lie in one of the two kernels. $`\square`$

So a curve that bounds a disk must go up exactly as much as it goes down along
one of the two foliations. A curve that only follows a leaf and closes up nearby
cannot do this. It has to turn around at a singularity, and the two pieces must
have the same length. The next section makes this precise.

## The first curve

Let $`\varphi`$ be as in Proposition 4. The two foliations give a flat metric
with cone points, in which $`\varphi`$ stretches horizontal lengths by its
dilatation and shrinks vertical ones. Normalize the area to $`1`$. A
*separatrix* is a horizontal or vertical ray that starts at a singularity. There
are no horizontal or vertical saddle connections and no closed leaves, since
$`\varphi`$ is pseudo-Anosov.

For $`\varepsilon > 0`$, let $`M = M(\varepsilon)`$ be such that every
horizontal segment of length $`M`$ meets every vertical segment of length
$`\varepsilon`$.

**Lemma 5.** *Let $`\varphi`$ extend over a handlebody $`H`$ such that all
curves that bound disks in $`H`$ have vertical period $`0`$. Then for every
$`\varepsilon > 0`$ there is an essential simple curve $`c`$ that bounds a disk
in $`H`$ and is homotopic to a loop of the following form. It goes along two
vertical separatrices that leave the same singularity in the same direction, up
to the same height $`l \le \varepsilon`$. The two endpoints are joined by two
horizontal separatrices that leave a common singularity, of total length at most
$`2M`$.*

The same holds with horizontal and vertical exchanged.

*Proof.* This refines the argument of Casson and Long [1], [3, Lemma 8.7]. Let
$`\gamma`$ bound a disk in $`H`$. For large $`n`$, let $`A`$ and $`B`$ be the
geodesics of $`\varphi^{-n}(\gamma)`$ and $`\varphi^{n}(\gamma)`$. All saddle
connections in $`A`$ are long and almost vertical, and those in $`B`$ are long
and almost horizontal. Both curves bound disks $`D_A`$ and $`D_B`$, which we can
make disjoint except for arcs. Call a subarc of $`A`$ *complete* if its
endpoints are the endpoints of an arc of $`D_A \cap D_B`$.

*Step 1: two short arcs.* Let $`\alpha'`$ be a complete arc that is minimal
among those of length at least $`2\varepsilon`$. It exists, because each arc of
$`D_A \cap D_B`$ cuts $`A`$ into two complete arcs, and one of them is long. Let
$`\delta`$ be the arc of $`D_A \cap D_B`$ that belongs to $`\alpha'`$, and let
$`E \subset D_A`$ be the part between them.

- $`\alpha'`$ contains a straight piece of length at least $`\varepsilon`$. If
  it turns at two or more singularities, it contains a whole saddle connection.
  Otherwise it has at most two pieces.
- $`B`$ contains a straight piece longer than $`M`$, which crosses that piece of
  $`\alpha'`$. So $`E`$ contains other arcs of $`D_A \cap D_B`$ than
  $`\delta`$.
- The arcs in $`E`$ cut $`D_B`$ into regions. There are at least two such arcs,
  so at least two of them are outermost in $`D_B`$, and one of these is not
  $`\delta`$. It joins the ends of a complete arc $`\alpha''`$ that lies
  strictly inside $`\alpha'`$, and of an arc $`\beta'`$ of $`B`$ whose interior
  misses $`\alpha'`$.

Then $`c = \alpha'' \cup \beta'`$ is simple and bounds a disk in $`H`$. It is
essential, because $`A`$ and $`B`$ are in minimal position. By minimality,
$`\alpha''`$ is shorter than $`2\varepsilon`$, so it turns at most once. Every
straight piece of $`\beta'`$ misses a piece of $`\alpha'`$ of length
$`\varepsilon`$, so in the limit it is no longer than $`M`$. So $`\beta'`$
turns at most once as well.

*Step 2: the limit.* The curves $`c`$ have bounded length. So for infinitely
many $`n`$ they are homotopic to each other and converge to a loop of exactly
vertical and horizontal pieces. The vertical period of $`c`$ is $`0`$, and the
part of it that comes from $`\beta'`$ tends to $`0`$. So if $`\alpha''`$ does
not turn, or turns without changing its vertical direction, then its length
tends to $`0`$. The limit would be a closed horizontal path, which does not
exist. So $`\alpha''`$ consists of two pieces that leave a singularity in the
same direction. In the limit they have the same length $`l \le \varepsilon`$,
and $`l > 0`$ for the same reason as before.

*Step 3: the horizontal part.* If $`\beta'`$ turns, or its limit passes through
a singularity, we are done. Otherwise the limit is a horizontal segment at
height $`l`$ without singularities. Slide it down between the two separatrices.
It must hit a singularity before the height is $`0`$, since otherwise there
would be a horizontal saddle connection. This does not change the homotopy
class. $`\square`$

So the candidates are pairs of crossings of vertical and horizontal separatrices
at equal height. This is a finite list. To compute $`M`$, we use the
triangulation of the surface by the edges $`e`$ of the layered triangulation.
Each edge is the diagonal of a rectangle $`R_e`$ without singularities inside,
with width $`x_e`$ and height $`y_e`$. A vertical segment of length
$`\varepsilon = 3 \max y_e`$ crosses some $`R_e`$ from bottom to top. So we can
take for $`M`$ the maximum over $`e`$ of $`x_e`$ plus the longest return time of
the horizontal flow to the vertical section of $`R_e`$. The script checks that
the rectangles are empty. To be safe, it also enlarges $`\varepsilon`$ and $`M`$
by a quarter.

**Exact lengths.** Let $`\mu`$ be the dilatation. The widths $`x_e`$ and the
heights $`y_e`$ lie in the number field $`\mathbb{Q}(\mu)`$, which has degree
$`5`$ for $`18nh_{00000601}`$. The script checks exactly that $`\varphi`$
multiplies them by $`\mu`$ and $`\mu^{-1}`$. Every length that it compares is an
integer combination of them, and the test whether two lines cross inside a
triangle uses products of two such numbers. The script stores each number with
$`512`$ binary digits after the point. If $`a \ne 0`$ is such a number and
$`Da`$ is an algebraic integer, then the norm of $`Da`$ is at least $`1`$ in
absolute value. The other conjugates of $`a`$ are bounded, because the number of
terms is. This gives $`|a| > 2^{-384}`$, while the rounding errors are much
smaller. So the script decides correctly whether two lengths are equal, and
which one is larger.

A candidate is dropped if its horizontal part crosses the inside of its vertical
part. The curve of Lemma 5 is simple, so it is never dropped.

## From curves to handlebodies

Two exact computations with words in $`\pi_1(\widehat{F})`$ finish the job.

**Lemma 6.** *Let $`c`$ be a curve on $`\widehat{F}`$, and let $`N`$ be the
normal subgroup generated by some of the curves $`\varphi^n(c)`$. If
$`\pi_1(\widehat{F}) / N`$ is free of rank $`g`$, then there is at most one
handlebody $`H`$ over which $`\varphi`$ extends such that $`c`$ bounds a disk in
$`H`$. If moreover $`\varphi_*(N) = N`$, there is exactly one.*

*Proof.* If $`H`$ is such a handlebody, the kernel of
$`\pi_1(\widehat{F}) \to \pi_1(H)`$ contains $`N`$. So there is a surjection
from one free group of rank $`g`$ to another. Free groups are Hopfian, so the
kernel equals $`N`$, and it determines $`H`$. Conversely, every surjection of
$`\pi_1(\widehat{F})`$ onto a free group of rank $`g`$ comes from a handlebody,
and $`\varphi`$ extends over it if it preserves the kernel. $`\square`$

Other candidates $`c`$ bound a disk in a handlebody on the list, but their
images only generate a smaller subgroup. Then $`c`$ might bound in further
handlebodies. For these we use the growing step of [3, Section 8.2].

**Lemma 7.** *Let $`c`$ and $`d = \varphi^k(c)`$ bound disks in $`H`$ and be in
minimal position, with $`c \cap d \neq \emptyset`$. Then there are two crossings
that are consecutive along $`d`$, such that the arc of $`d`$ between them,
closed up by either arc of $`c`$, gives two essential simple curves that bound
disks in $`H`$. The same holds with $`c`$ and $`d`$ exchanged.*

*Proof.* Take an arc of intersection of the two disks that is outermost in the
disk of $`d`$. $`\square`$

There is one pair of new curves for each pair of consecutive crossings. All
curves that bound disks in $`H`$ have their class in the same subspace
$`\ker f(\varphi_*)`$ or $`\ker f^*(\varphi_*)`$, and this excludes most pairs.
We say that $`c`$ is *decided* if Lemma 6 applies to it, or if for some $`d`$
each remaining pair contains a decided curve. Then the handlebodies for $`c`$
are among those for the decided curves. The script expands the shortest curves
first, and never uses a curve to decide itself.

## Test knots

There are $`77`$ fibered slice knots of genus at most $`3`$ with at most $`13`$
crossings.

| Genus | Knots | Theorem 1 applies | Hyperbolic $`0`$-surgery as well |
|---|---|---|---|
| $`2`$ | $`14`$ | $`0`$ | $`0`$ |
| $`3`$ | $`63`$ | $`63`$ | $`62`$ |

Hyperbolicity was checked numerically.

**Genus $`2`$ never works.** If $`f`$ has degree $`2`$, then $`f(0) = \pm 1`$
because the knot is fibered, and $`f(1) = \pm 1`$ because
$`\Delta_K(1) = \pm 1`$. Up to sign this leaves $`t^2 - t + 1`$ and
$`t^2 - 3t + 1`$, which equal their reciprocals, and $`t^2 \pm t - 1`$, for
which $`\Delta_K(t) = t^4 - 3t^2 + 1`$ is a polynomial in $`t^2`$. So the tests
start at genus $`3`$.

We used $`8_9`$ and $`10_{75}`$, which have orientable foliations. The script
[`list_extensions.py`](../scripts/0004/list_extensions.py) lists their
handlebodies. It then searches a diagram for ribbon disks with one band. The
search knows nothing about monodromies.

| Knot | Candidates | Words up to $`\varphi`$ | Settled by Lemma 6 | Growing step | Handlebodies | Disks from the diagram |
|---|---|---|---|---|---|---|
| $`8_9`$ | $`262`$ | $`26`$ | $`26`$ | $`0`$ | $`4`$ | $`14`$ |
| $`10_{75}`$ | $`432`$ | $`68`$ | $`48`$ | $`20`$ | $`4`$ | $`20`$ |

The third column can count a curve more than once, because a curve that passes
through a singularity has a different word for each side.

Both tests pass. Each of the $`34`$ disk exteriors has the same low-index covers
(degree at most $`5`$, with their homology) as a handlebody on the list. The
test is weaker than it looks. For each knot, these invariants agree for all four
handlebodies, so they do not tell which of them belongs to which disk.

A third knot, $`12a_{477}`$, passes only in part. It has orientable foliations
and a large dilatation, $`5.048917`$. The script finds four handlebodies, and
all ten disks from the diagram match them. But some candidates stay undecided in
the growing step, so we do not know that this list is complete. In such a case
the script stops with an error.

## The list for 18nh_00000601

| Short direction | Crossings | Candidates | Words up to $`\varphi`$ | Settled by Lemma 6 | Growing step | Handlebodies |
|---|---|---|---|---|---|---|
| vertical | $`1491696`$ | $`0`$ | $`0`$ | $`0`$ | $`0`$ | $`0`$ |
| horizontal | $`1608285`$ | $`564`$ | $`49`$ | $`11`$ | $`38`$ | $`1`$ |

So there is exactly one handlebody. The script then finishes the argument for
the Claim:

1. The $`0`$-surgery group modulo the band relation of Computation 11 has a
   presentation with two generators and one relator. By Brown's criterion [7],
   the kernel of its map to $`\mathbb{Z}`$ is free of rank $`5`$. By Lemma 6 it
   belongs to a handlebody over which $`\varphi`$ extends, so it is the one on
   the list. This holds for both gluings, so they give the same extension.
2. The group maps onto a group of order $`160`$ such that the meridian of
   $`18nh_{00000601}`$ has order $`2`$. This group is not dihedral. By the
   [meridian test](slice-ribbon-conjecture.md#one-band), the handlebody does not
   come from a ribbon disk with one band.

Step 1 also removes the numerical gap in Computation 11. The band relation is
still found with floating-point numbers, but it no longer matters where it comes
from. Both steps are exact computations with this relation and the meridian.

The vertical direction finds nothing, although there are more than a million
crossings of separatrices to compare. This asymmetry is possible because the
knot is not reversible. A symmetry that reverses the knot would exchange the two
kinds of handlebodies. According to SnapPy, the only nontrivial symmetry of the
exterior preserves the class of the meridian.

**Checks.**

- With `--new`, the script finds another layered triangulation at random. Again
  one direction has no candidates, the other one gives one handlebody, and every
  candidate is decided. In that run the handlebody appeared in the vertical
  direction, because the triangulation gave $`\varphi^{-1}`$ instead of
  $`\varphi`$, which exchanges the two foliations.
- Earlier runs of the floating-point version with two more drilled curves agree,
  but one of them covered only one direction.
- Doubling $`\varepsilon`$ or $`M`$ gives nothing in the vertical direction. In
  the horizontal direction it adds a few candidates, and all of them bound disks
  in the same handlebody.
- An earlier version of the script used floating-point numbers. It gave the same
  candidates, although it missed one of the crossings.
- The exact comparisons agree with separate computations with polynomials in
  $`\mu`$, for $`4500`$ random combinations for each of the three knots.
- In the growing step, the number of crossings is the same when counted along
  either curve, and the new curves are simple. The second check only covers
  words with fewer than $`100`$ letters. No decision contradicts a handlebody in
  which the curve is known to bound.

## What is not rigorous yet

- **Lemma 5** is new, and the whole list depends on it. It needs an independent
  check. This is now the main risk.
- **Software.** We rely on SnapPy, flipper and Regina, and on our own code for
  words and crossings. In particular, SnapPy identifies the $`0`$-surgery and
  the mapping torus. According to its documentation, such an answer is rigorous
  when it finds an isometry.
- **The literature.** We could not read [1] itself. Lemma 5 has its own proof,
  but it follows the argument as given in [3]. Proposition 9 of the slice-ribbon
  workbook leans on published theorems.

## Related work

As of December 25, 2026 we found no paper that rules out one-band disks for this
knot, and no implementation of the algorithms of [1], [2] or [3]. We looked at
recent arXiv listings, at the papers that cite [2], [4] and [5], and at GitHub.
Such a search can miss work in progress.

- Alishahi and Lipshitz [3] turn the algorithm of [1] into one that uses
  bordered Floer homology. They give bounds but no code.
- Ackermann [6] proves a similar finiteness statement for pseudo-Anosov maps by
  the same kind of argument, under an extra condition on the laminations.
- The program flipper gave the invariant foliations of all maps used here. It
  gave up on some other drillings, with the error that the lamination is not
  filling.

We could not read [1] itself, which is not freely available. We rely on its
statement in [2] and on the similar proof in [3].

## Recommendation

1. **Have an expert check** Lemma 5 and the use of Proposition 9 of the
   slice-ribbon workbook. A gap there would sink the Claim, and no computation
   would reveal it.
2. *Done.* Make the list exact by working in the number field.
3. After the check, state the result as a theorem, and move it into the
   slice-ribbon workbook.
4. After that, try other fibered slice knots that are not known to be ribbon, or
   [two bands](slice-ribbon-conjecture.md#two-or-more-bands). Neither
   $`10_{153}`$ nor $`12n_{318}`$ is covered by the script, because their
   foliations are not orientable.

## References

1. Andrew J. Casson and Darren D. Long, "Algorithmic compression of surface
   automorphisms," *Inventiones Mathematicae* **81**(2) (1985), 295–303.
2. Ian Agol and Qiuyu Ren, "Ribbon concordance of fibered knots and compressions
   of surface homeomorphisms," preprint (2026),
   [arXiv:2603.10884](https://arxiv.org/abs/2603.10884).
3. Akram Alishahi and Robert Lipshitz, "Bordered Floer homology, handlebody
   detection, and compressing diffeomorphisms," preprint (2024),
   [arXiv:2408.06619](https://arxiv.org/abs/2408.06619).
4. Trevor Oliveira-Smith, "A Dunfield–Gong 4-sphere is standard," preprint
   (2026), [arXiv:2603.23717](https://arxiv.org/abs/2603.23717).
5. Nathan M. Dunfield and Sherry Gong, "Ribbon concordances and slice
   obstructions: experiments and examples," preprint (2025),
   [arXiv:2512.21825](https://arxiv.org/abs/2512.21825).
6. Robert Ackermann, "An alternative approach to extending pseudo-Anosovs over
   compression bodies," *Algebraic & Geometric Topology* **15** (2015),
   2383–2391, [arXiv:1303.3534](https://arxiv.org/abs/1303.3534).
7. Kenneth S. Brown, "Trees, valuations, and the Bieri–Neumann–Strebel
   invariant," *Inventiones Mathematicae* **90**(3) (1987), 479–504.
