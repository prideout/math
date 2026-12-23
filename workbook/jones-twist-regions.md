# A finite test for each twist number

- [The reduction](#the-reduction)
- [Where the Jones polynomial is one](#where-the-jones-polynomial-is-one)
- [Where the knot is trivial](#where-the-knot-is-trivial)
- [The shape of the solutions](#the-shape-of-the-solutions)
- [Testing each family](#testing-each-family)
- [An explicit crossing bound](#an-explicit-crossing-bound)
- [References](#references)

## The reduction

A *twist site* is a box containing two strands with an integer number of
signed half twists. Zero gives two straight strands. A *template* fixes
the boxes and the way their ends are joined. A twist region of a diagram
is a maximal chain of bigons with its crossings, or a single crossing
outside every such chain. Cancelling opposite crossings in the same
chain gives one twist site. The twist number of a knot is the minimum
number of twist regions over its diagrams.

**Theorem.** For each input $`r\ge1`$ there is a finite test of the
Jones unknot conjecture for **all** knots of twist number at most $`r`$.
More explicitly, if there is a counterexample in this class, there is
one with a diagram of at most

```math
r+12r^2(3\sqrt r)^r \qquad (1)
```

crossings. The test works at arbitrary braid index.

A more useful version treats a given template directly. Allow fixed
crossings outside its $`r`$ adjustable boxes. For each parity pattern
that gives a knot, write the numbers of half twists as $`p_i+2n_i`$
with $`p_i\in\{0,1\}`$. Thus $`n_i`$ counts additional **full** twists.

1. We can compute the locus $`V_K=1`$ as a finite union of affine
   lattices in $`\mathbb Z^r`$.
2. On each lattice it suffices to test at most $`13r+1`$ specified
   points for unknottedness. If any of these knots
   is nontrivial we have a counterexample. Otherwise the entire
   lattice consists of unknots.

For instance, two sites on a closed two-braid with exponents
$`2a+1,2b`$ give the lines $`a+b=0,-1`$. The knots on each line are
visibly unknots after combining powers. For a general template the
equations in step 1 need not correspond to visible cancellations.
Step 2 handles even those families without finding simplifying moves.

There is no uniform upper bound on the twist number of a possible
counterexample in this argument.

## Where the Jones polynomial is one

Use the twist bracket [[1, Proposition 2.1]][ref]. In the Kauffman
bracket let $`I`$ denote two straight strands, $`E`$ the joining at
both ends and $`\delta=-A^2-A^{-2}`$ the loop value. Then
$`E^2=\delta E`$. The positive braid crossing is $`X=AI+A^{-1}E`$, so

```math
\delta X^m=A^m(\delta I-E)+(-1)^m A^{-3m} E
\qquad(m\in\mathbb Z). \qquad (2)
```

Indeed $`E/\delta`$ and $`I-E/\delta`$ are complementary projections.
Choose an orientation of the knot. With the parities fixed its writhe
is $`w=w_0+\sum_i s_i m_i`$ for fixed $`s_i=\pm1`$ and $`m_i=p_i+2n_i`$.
Here $`w_0`$ comes from outside the boxes. As the orientation in a box
may be antiparallel, the local sign $`s_i`$ matters.

Normalize the bracket of one circle to one. The Jones equation in the
variable $`t=A^{-4}`$ is

```math
\delta^r\langle K\rangle-\delta^r(-A^3)^w=0. \qquad (3)
```

By (2) its left side is a finite sum
$`\sum_j c_j A^{b_j+u_j\cdot n}`$ with fixed integer data. This sum
vanishes precisely when the terms can be partitioned into groups with
equal exponent and coefficient sum zero in each group. Each partition
gives just integer linear equations. Extra coincidences between groups
do no harm. Solve the systems by Smith normal form, discarding the
inconsistent ones.

Equivalently, after combining identical terms pick any remaining term
and equate its exponent with that of a term of opposite sign. Branch
over the choices. A consistent new equality lowers the dimension, and
a branch succeeds when all terms cancel identically. This often avoids
enumerating most of the partitions.

## Where the knot is trivial

The issue is that one solution of (3) can belong to an infinite family.
The following statement uses only the topology of twisting.

**Lemma.** Let $`C_1,\ldots,C_s`$ be an unlink in the complement of a
knot $`J\subset S^3`$. Here the circles bound disjoint disks in $`S^3`$
that may meet $`J`$. On the $`i`$-th circle use Dehn filling slope

```math
\mu_i+L_i(z)\lambda_i,\qquad z\in\mathbb Z^d,
```

where $`\mu_i,\lambda_i`$ are the meridian and preferred longitude and
$`L_i`$ is an integer affine function. Either every resulting knot is
the unknot, or **all** parameters giving the unknot lie in a union of
at most $`13s`$ proper affine hyperplanes.

The fillings give $`S^3`$ since they are full twists on disjoint disks.
The lemma applies to the boxes by using a circle around the two strands
at each site. It allows the twist counts at different sites to depend
on the same parameters.

### Removing redundant circles

Let $`M`$ be the exterior of $`J\cup C_1\cup\cdots\cup C_s`$. The torus
of $`J`$ is left unfilled. Repeat the following operations as long as
possible.

- Perform any constant filling. The other circles still bound disjoint
  disks and retain their preferred longitudes.
- Discard any split part disjoint from $`J`$. Surgery on that sublink
  of the unlink contributes only a connected summand $`S^3`$.
- If two variable tori cobound a properly embedded annulus with the
  two preferred longitudes as boundary, twist along it. On the boundary
  this gives opposite Dehn twists on the two oriented boundary tori.
  Use the same orientation convention for all meridian-longitude pairs.
  Reversing the orientation of a longitude leaves its Dehn twist
  unchanged. Since each longitude meets its meridian once, we can make
  one filling meridional and change the other count to $`L_j+L_i`$.
  The homeomorphism fixes all other boundary tori. Delete the
  meridionally filled circle.

The last operation uses a different power of the annulus twist for each
$`z`$, but the new filling counts are still affine on the entire domain.
Each operation reduces the number of circles. With no circles the knot
is fixed and the lemma is immediate.

Otherwise the remaining nonsplit link has irreducible exterior with
incompressible boundary. If this is $`T^2\times I`$, filling one end
always gives a solid torus, so every knot is trivial. In all other cases
use its JSJ decomposition into hyperbolic and Seifert fibred pieces
[[2]][ref]. Each piece retains at least one boundary torus, either a
cutting torus or the torus of $`J`$.

### Hyperbolic pieces

Choose disjoint open horocusps with shortest slope at least one on
each cusp torus. To see this, expand all small horocusps until a
tangency, freeze the cusps involved, and continue expanding the others.
Every cusp ends tangent to another lift, possibly of itself. Place
its lift above height one in the upper half-space model. A tangent
horoball has diameter one, and its distinct translates under the cusp
lattice have disjoint interiors. Every nonzero translation thus has
length at least one.

On a fixed cusp there are at most thirteen integers $`j`$ for which
$`\mu_i+j\lambda_i`$ has length at most $`2\pi`$. Indeed two such
vectors differ by a vector of length at most $`4\pi<13`$, whereas
their difference has length at least the difference of their indices
in absolute value. Exclude the corresponding hyperplanes $`L_i(z)=j`$.
Outside them all these pieces remain hyperbolic by hyperbolic Dehn
filling [[3, Theorem 1.1]][ref]. The cusps can be shrunk slightly if
needed since the length inequalities are strict.

### Seifert pieces

The base of a Seifert piece embedded in $`S^3`$ is orientable and
planar [[2, Proposition 3.2]][ref]. On a variable boundary let $`f_i`$
be a regular fibre. Filling along a slope at distance $`a>0`$ from
$`f_i`$ caps the corresponding base boundary and adds a fibre of
multiplicity $`a`$, ordinary for $`a=1`$. Here distance is absolute
algebraic intersection.

If $`\lambda_i\ne\pm f_i`$, this distance is the absolute value of a
nonconstant affine function of $`L_i(z)`$. Exclude at most three
hyperplanes to ensure distance at least two.

Suppose instead that $`\lambda_i=\pm f_i`$. This filling is always at
distance one. No other variable boundary can belong to the same piece.
Indeed an arc between the two base boundaries avoiding exceptional
points lifts to an annulus between regular fibres. Thus the other fibre
$`f_j`$ has linking number zero with $`C_j`$, since $`\lambda_i`$ does
and the circles form an unlink. Hence $`f_j=\pm\lambda_j`$ and we would
already have merged the pair.

A Seifert manifold over a planar base with boundary has incompressible
boundary unless the base is a disk with at most one exceptional fibre.
For example, quotient the fundamental group by the infinite cyclic
fibre subgroup. The boundary loops of the base have infinite order in
the resulting free product except in those disk cases.

Check when such a disk can result. A piece with no fillings already
has incompressible boundary. If some filling adds an exceptional fibre,
the only way to obtain such a disk is to start with an annulus, no old
exceptional fibre and just one filling. This is $`T^2\times I`$, which
does not occur as a piece of the minimal decomposition here.

This leaves a single distance-one filling on a piece over an annulus
with one old exceptional fibre, of multiplicity $`a\ge2`$. Fill instead
along $`\mu_i`$ for the moment. This also has distance one, so the piece
becomes an embedded solid torus $`S`$ with $`C_i`$ a regular fibre of
winding number $`a`$. In meridian and preferred longitude coordinates of
$`S`$, a regular fibre on $`\partial S`$ has slope $`(b,a)`$ up to sign,
with $`\gcd(a,b)=1`$. Its linking number with $`C_i`$ is $`\pm ab\ne0`$.
But in the original piece an annulus connects this fibre to
$`\lambda_i`$, of linking number zero with $`C_i`$. This contradiction
excludes the last case.

### Gluing

Off the excluded hyperplanes, the remaining boundary tori of every
piece are incompressible. Gluing along the cutting tori preserves
injectivity of the fundamental group of the boundary of $`J`$, by the
normal form for amalgamated products. The filled exterior cannot be
a solid torus. Hence the knot is nontrivial. At most thirteen
hyperplanes were used per original circle. $`\square`$

## The shape of the solutions

**Corollary.** In the original full-twist coordinates $`n_1,\ldots,n_r`$,
the unknot locus is a finite union of sets given by equations

```math
\sum_{i\in B_j} n_i=c_j,\qquad 1\le j\le k,
```

where the $`B_j`$ are nonempty and pairwise disjoint. A singleton fixes
one coordinate. Coordinates outside the blocks are unrestricted. Both
the blocks and the constants can differ from one set to the next.

*Proof.* Start with independent counts, each on its own circle.
Throughout the removal process each surviving count is the sum on a
block disjoint from all others. Deleting a split circle leaves its
parameters free. Merging circles takes the union of their blocks.
If the lemma gives exceptional hyperplanes, each one fixes the sum on
one surviving block. On that hyperplane do the constant filling and
recurse with the other blocks. The parameters of the filled block no
longer affect the answer. The depth is at most $`r`$ and each step has
finitely many branches. $`\square`$

Thus one can look for a counterexample **without recognizing knots**.
Compute the maximal affine solution spaces of (3) with an integer
point, removing spaces contained in others. If even one cannot be
written in this block form, then the conjecture fails. For example, a
maximal line with direction $`(1,1,-2)`$ in a three-site template would
suffice. A line contained in a larger solution space would not.

Indeed, the integer points of a rational affine space with an integer
point cannot be covered by finitely many proper affine subspaces. Use
a large grid in a lattice basis. If every knot on a maximal space were
trivial, the corollary would put the space inside one block family.
All knots in that family have Jones polynomial one, so the same grid
argument puts the block family inside a solution space of (3).
Maximality forces equality. In particular the test on a line only
allows a coordinate direction or the difference of two coordinate
directions. The shape condition alone says nothing about isolated
solutions.

## Testing each family

Take one lattice of solutions of (3), parametrized by $`z\in\mathbb Z^d`$.
For $`d=0`$ just check the single knot. Otherwise write $`L_i(z)`$ for
the original full-twist counts. Every hyperplane in the lemma sets a
nonconstant subset sum of these functions equal to a constant.

Choose a direction $`v`$ in which every such sum varies. For example,
take $`v=(1,a,\ldots,a^{d-1})`$ and try successive positive integers
$`a`$. Each nonzero linear part rules out at most $`d-1`$ choices,
by the polynomial root bound. Check the knots at

```math
z=jv,\qquad 0\le j\le13r.
```

Each excluded hyperplane meets the line at most once. If every sample
is the unknot, the lemma forces the whole family to be trivial. Unknot
recognition is decidable [[4]][ref].

This test does not need the JSJ pieces, cusp lengths or hyperplanes as
input. It works even when the shape condition gives no obstruction.

## An explicit crossing bound

For a twist-number bound use templates with no outside crossings.
There are finitely many with at most $`r`$ boxes, by enumerating planar
pairings of the box ends with their cyclic orders. Assume there are
$`r`$ sites, since (1) is increasing. We bound the size of a witness
without choosing a basis of large vectors in a solution lattice.

In (2), the exponents of $`A`$ contributed by the boxes before expanding
the loop factors are $`\sum_i v_i m_i`$ with $`v_i\in\{1,-3\}`$.
The right hand term in (3) uses $`v_i=3s_i`$. In each bracket state
at most $`r+1`$ circles occur, since changing the pairing at one box
increases the number of components by at most one, starting with a knot.
Together with at most $`r`$ factors of $`\delta`$ from (2), this adds
an exponent of absolute value at most $`4r`$. The writhe term uses at
most $`2r`$.

Equate exponents in a cancelling group and substitute $`m=p+2n`$.
All variable coefficients are divisible by four. For two bracket
terms the constant difference is at most $`4r+4r+4r`$ in absolute
value. Against the writhe term the bound is $`6r+4r+2r`$. Thus after
dividing by four every consistent system has integer equations

```math
B n=b,\qquad |B_{ij}|\le3,\qquad |b_i|\le3r.
```

Suppose one such system gives a counterexample. Keep independent rows
and choose $`k`$ pivot columns forming a nonsingular matrix $`M`$,
where $`k`$ is the rank. Put $`D=|\det M|`$ and $`d=r-k`$, using $`D=1`$
at rank zero. For the free variables take their residues at the
counterexample modulo $`D`$, and allow each to vary by arbitrary multiples
of $`D`$. The pivots stay integral by Cramer's rule. This affine family
contains the counterexample.

Choose the free variables as $`u+D z`$ with $`0\le u_i<D`$.
The grid $`|z_i|\le7r`$ cannot be covered by $`13r`$ proper hyperplanes.
Indeed each covers at most $`(14r+1)^{d-1}`$ points for $`d>0`$.
By the lemma some grid point is still a counterexample. For $`d=0`$
keep the unique solution. Thus every free variable has absolute value
at most $`8rD`$.

Set $`H_k=(3\sqrt r)^k`$. Hadamard's bound gives $`D\le H_k`$ and the
same estimate when any pivot column is replaced by a free column.
Replacing it by $`b`$ gives $`rH_k`$. By Cramer's rule each pivot has
absolute value at most

```math
rH_k/D+8rdH_k\le (1+8d)rH_k\le3rH_r,
```

using $`1+8d\le3^{d+1}`$. The free variables satisfy the same final
bound since they occur only for $`d\ge1`$. Counting the crossings
$`\sum_i|p_i+2n_i|`$ proves (1). $`\square`$

## References

1. Abhijit Champanerkar and Ilya Kofman, “On links with cyclotomic
   Jones polynomials,” *Algebraic & Geometric Topology* **6** (2006),
   1655–1668. [arXiv:math/0605631][ck].
2. Ryan Budney, “JSJ-decompositions of knot and link complements in
   $`S^3`$,” [arXiv:math/0506523][budney].
3. David Futer, Efstratia Kalfagianni and Jessica S. Purcell, “Dehn
   filling, volume, and the Jones polynomial,” *Journal of Differential
   Geometry* **78** (2008), 429–464. [arXiv:math/0612138][fkp].
4. Benjamin A. Burton and Melih Ozlen, “A fast branching algorithm for
   unknot recognition with experimental polynomial-time behaviour,”
   [arXiv:1211.1079][bo].

[ref]: #references
[ck]: https://arxiv.org/abs/math/0605631
[budney]: https://arxiv.org/abs/math/0506523
[fkp]: https://arxiv.org/abs/math/0612138
[bo]: https://arxiv.org/abs/1211.1079
