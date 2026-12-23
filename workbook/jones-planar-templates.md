# Testing the Jones conjecture by twist number

- [The result](#the-result)
- [Enumerating the diagrams](#enumerating-the-diagrams)
- [Marking the sites](#marking-the-sites)
- [The Jones equation](#the-jones-equation)
- [A degree test](#a-degree-test)
- [Checking the topology](#checking-the-topology)
- [Reproducing the calculation](#reproducing-the-calculation)
- [References](#references)

## The result

**Theorem (computer-assisted).** If $`K`$ has a diagram with at most
seven twist regions and $`V_K(t)=1`$, then $`K`$ is the unknot.

A twist region consists of a maximal chain of bigons and its crossings,
or an isolated crossing not in such a chain. Cancel any opposite
crossings within each chain. Thus each region is a *site*, a two-strand
box with an arbitrary signed number of half twists. For example,
the usual diagram of a pretzel knot with six integer parameters has
at most six sites. A single site can contain arbitrarily many crossings.

We use the [affine families of the twist bracket][finite] and the
[annulus test][annuli]. The point here is to check **all** planar ways
of joining the boxes, with either relative orientation of the strands
inside each one. There is no restriction on braid index.

## Enumerating the diagrams

Assume a counterexample with the fewest sites. With at most one site,
the knot is either trivial or a two-braid closure, where detection is
known. No site has exponent zero, since reconnecting its strands would
remove the site.

Contract the boxes to vertices, keeping the cyclic order of the four
incident edges at each one. This gives a connected 4-regular graph on
the sphere, possibly with parallel edges. It is **4-edge-connected**.
Every cut has even size. A two-edge cut gives a connected sum, seen
by a circle meeting just the two edges. Indeed both sides of a minimal
edge cut are connected, and a boundary of a regular neighborhood of
one side separates them. The two summands have fewer sites. Their Jones
polynomials multiply to one, so both are one, since a knot polynomial
has value one and derivative zero at one. This contradicts minimality.
In particular a loop at a vertex is impossible.

### Smoothing a vertex

Every such graph on more than two vertices can be reduced to a smaller
one of the same kind. At a vertex $`v`$ there are two noncrossing ways
to pair the four ends after deleting $`v`$. At least one preserves
4-edge-connectivity.

To see this, suppose a smoothing has a bad cut on the remaining
vertices. Let $`d`$ count its edges already in $`G-v`$ and $`a`$ the
number of ends at $`v`$ going to the first side. Before smoothing,
putting $`v`$ on either side gives

```math
d+a\ge4,\qquad d+4-a\ge4.
```

The bad cut has size at most two. Thus $`d=a=2`$ and each smoothed
pair goes to a single side. If both smoothings fail, the corresponding
partitions cross. Their four intersections each contain the neighbor
at one of the four ends, and just one end goes to each intersection.
Consequently each intersection has at least three edges leaving it
in $`G-v`$. This requires at least six edges between intersections.
But every such edge belongs to at least one of the two cuts, giving
at most four. This proves the claim.

Reverse the operation. Start with two vertices and four parallel edges.
In a common face choose two distinct edges and bring them together at
a new vertex. The two arcs from the smoothing are incident to a common
face, so these insertions generate every required graph. Insertion
preserves the cut condition, since a cut splitting old vertices cannot
lose any edges, and the new vertex has degree four.

## Marking the sites

Number the ports at each vertex $`0,1,2,3`$ clockwise starting at top
left. A *marking* pairs adjacent ports into the two ends of the box.
Try both choices. In local coordinates the following are the relevant
pairings.

| Pairing | Pairs |
| --- | --- |
| $`I`$, straight strands | $`03,12`$ |
| $`X`$, odd crossing permutation | $`02,13`$ |
| $`E`$, the two ends | $`01,23`$ |

The enumeration can identify diagrams by relabeling ports, preserving
the cyclic orders and any markings, and by reversing all cyclic orders
at once. Reflection is harmless because we allow both signs of every
power. The script uses a deterministic numbering starting at a port,
and takes the least code over all starting ports and both directions.

Join the ports by $`E`$ at every vertex. Measure the length of a
resulting circle by the number of joining arcs on it. No circle has
length one or two. Length one gives a loop in the graph. Length two
would put two boxes end to end so that we can combine their twists.
Indeed the two connecting edges bound an empty bigon. At each box
the other two edges lie on the same side of the two-edge circuit, and
if the boxes faced opposite sides there would be a two-edge cut.
A length-two circle using both ends of just one box would isolate it.

There is a further saving. Choose a marking of the minimal example
maximizing the number of these circles. A site with just one crossing
can be turned a quarter turn by changing the sign of the exponent.
Thus at any site where switching $`E`$ to $`I`$ increases the circle
count, the absolute exponent must be at least two. The same holds if
the switch would produce a circle of length one or two. We impose
these exclusions when solving the equations.

## The Jones equation

Write $`s`$ for the number of sites, $`a_i`$ for their half-twist counts,
$`t=x^2`$, $`q=-t`$ and $`d=x+x^{-1}`$. Set $`p_i=a_i\bmod2`$. With
the parities fixed, use $`I`$ for even and $`X`$ for odd to follow the
strand from any port. Keep just the patterns giving one component.
This orients the knot, up to simultaneous reversal. Define

```math
w=\sum_i s_i a_i,\qquad H=(3w-\sum_i a_i)/2=\sum_i o_i a_i,
```

where $`(s_i,o_i)=(1,1)`$ on parallel strands and $`(-1,-2)`$ on
antiparallel strands. Here $`w`$ is the writhe.

Use $`E`$ at the slots of $`R`$ and $`I`$ elsewhere, obtaining $`c(R)`$
circles. As in the [braid calculation][powers], write

```math
P=\min_R(s-|R|+c(R)),\qquad h=s+1-P,
```

```math
T(a)=\sum_{S\subseteq\{1,\ldots,s\}} q^{\sum_{i\in S}a_i}
\sum_{R\supseteq S}(-1)^{|R|-|S|}
d^{s-|R|+c(R)-P}.
```

The bracket [twist formula][bracket] gives

```math
V_K(t)=(-1)^{w+c(\varnothing)-1} x^H d^{-h} T(a).
```

Indeed the factor from crossings and writhe in the bracket variable
$`A`$ is $`(-1)^w A^{\sum_i a_i-3w}`$ with $`x=A^{-2}`$.
Changing the loop value from $`-d`$ to $`d`$ gives the remaining sign,
since $`c(R)-|R|\equiv c(\varnothing)\pmod2`$.

In particular $`H+h`$ is even. One can see this directly by orienting
the diagram with just the parity crossings. The oriented smoothing
uses $`E`$ at the odd antiparallel sites, so its circle count is
congruent to $`c(\varnothing)`$ plus the number of those sites modulo
two. It is also congruent to one plus the number of odd sites.
Hence $`H\equiv 1-c(\varnothing)\equiv h\pmod2`$.

Set $`b=(H+h)/2`$. The equation to solve is

```math
T(a)=(-1)^{\sum_i p_i+c(\varnothing)-1-b}q^{-b}(1-q)^h.
```

If there is a parallel site, use $`b`$ in place of its exponent as
an independent integer, trying both parities. Recover the exponent
from $`H=2b-h`$. Otherwise $`b=h/2-\sum_i a_i`$ is integral already.
For each orientation pattern and sign this is an ordinary sum of
monomials with affine exponents. We use the [residue and linear
equation algorithm][linear] with modulus 16. The modulus only separates
terms. The final identity on every retained space is checked exactly.

## A degree test

Write $`A_S(q)`$ for the inner sum defining $`T`$. It is symmetric under
$`q\mapsto q^{-1}`$ since $`d^2=2-q-q^{-1}`$. Also $`P=c([s])`$ with
$`[s]=\{1,\dots,s\}`$, since each change from $`E`$ to $`I`$ increases
$`s-|R|`$ by one and changes $`c(R)`$ by one in either direction.

Suppose all the ends form one circle. Then $`h=s`$ and all
$`x_i=|a_i|\ge2`$ by the marking rule. Write $`J`$ for the set of
positive powers. The top degree of $`T`$ is $`\sum_{i\in J} x_i`$ plus
the degree of

```math
\sum_{D\subseteq [s]} A_{J\triangle D}(q)\,q^{-\sum_{i\in D}x_i}.
```

For the top degree of $`T(q^{-1})`$ replace $`J`$ by its complement.
Hence we may identify opposite sign patterns.

Start with lower bounds $`\ell_i=2`$. At both ends absorb the shifts
by $`-\ell_i`$ into the coefficients, leaving nonnegative unknowns
$`x_i-\ell_i`$. If the empty-set coefficient has strictly greater degree
than all the others at both ends, its two degrees $`u,v`$ give

```math
\mathrm{span}\,T=\sum_i x_i + u + v\ge\sum_i \ell_i+u+v.
```

If this exceeds $`h`$, the Jones equation fails. Otherwise, when terms
can compete, select a variable in a competing term. Either fix it at
its lower bound, adding the coefficients indexed with and without it,
or increase the bound by one, shifting each term containing it down
one degree. Try both cases. The script returns to the full solver if
the test is inconclusive or further splitting would give
$`\sum_i\ell_i>8s`$.

The degree computations use exact integers. Pack a polynomial $`A`$ as
$`B^L A(B)`$ where $`B=2^b`$ exceeds twice the sum of absolute values of
all the original coefficients. The offset $`L`$ allows for the initial
negative degrees and all $`8s`$ shifts. Every combination uses each
original coefficient at most once. A packed nonzero polynomial of
degree $`k-L`$ therefore has absolute value strictly between $`B^k/2`$
and $`B^{k+1}/2`$. Dividing its bit length by $`b`$ and rounding down
gives $`k`$. All shifts divide exactly by powers of $`B`$.

## Checking the topology

For each retained space, keep the parities of its free parameters
giving the prescribed orientation and sign. Write those parameters
as $`p'+2z`$. Each half-twist exponent now consists of a fixed power
plus an even linear form. Put a crossing circle around the strands at
each variable site. We need two extensions of the [braid test][annuli]
because a crossing circle can now have linking number zero with the knot.

- If its preferred longitude is trivial in the link group, Dehn's
  lemma gives an embedded disk bounded by the longitude in the link
  exterior. Extend to the core of the removed tube. The circle bounds
  a disk missing the rest of the link, so delete it and ignore its
  variable twists.
- If two preferred longitudes are conjugate up to inversion, combine
  their full-twist counts by addition. If both are trivial this is
  harmless by the first rule. Otherwise both belong to the nonsplit
  part containing the knot, since the circles alone form an unlink.
  The conjugacy holds in this part by projecting the free product
  onto its factor. The peripheral intersection theorem
  [[1, Proposition 3.6]][ref] again gives an annulus. Only the slopes
  matter, so inversion makes no difference to the addition rule.

For the Wirtinger presentation orient the meridians at the ports
**into** each box. An external edge identifies two such meridians
as inverses. Apply the [crossing and circle relations][relations] to
the top two meridians and identify the outputs with the inverses of
the bottom ones. Thus the same relations work for either orientation
of the knot strands. The script certifies the moves by simplification
of words and checks that the final fixed knot has cyclic group.
The order of eliminations can matter. The script can shift a free
parameter by two, renumber the sites cyclically, or rotate a box by
a half turn to try a different presentation of the same family.

## Reproducing the calculation

Run `uv run scripts/0005/check_twist_regions.py`. Use `--size 5`, for
example, to check just that size. `--start` and `--stop` select a
half-open range of indices in the sorted template list.

| Sites | Plane graphs | Marked templates | Parity classes checked |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 1 | 0 |
| 3 | 1 | 2 | 24 |
| 4 | 2 | 6 | 100 |
| 5 | 3 | 19 | 936 |
| 6 | 9 | 98 | 9818 |
| 7 | 18 | 522 | 110962 |

The template count is after removing short end circles. The last
column counts parity classes on the retained affine spaces after the
single-crossing exclusions. Each class can contain infinitely many
diagrams. The empty two-site case means that the Jones equation already
forces a reduction there.

**Checkpoint for eight sites.** The separate `--size 8` run is
incomplete. Of 3661 templates, 573 passed the full check, accounting
for 43160 parity classes. The first unstarted indices in residue
classes $`0,1,2,3`$ modulo four are $`476,741,386,703`$,
respectively. Below those stopping points only 709 and 695 need
a retry. A timeout leaves the template unchecked. The independent
degree test succeeded on all 926 one-circle templates at size eight.
The theorem above only uses the completed sizes.

The [driver][driver] uses the same [linear solver][solver] and
[group simplifier][groups] as the braid calculation. By default a
[C++ filter][filter] speeds up the residue step and an
[exact search][search] handles the branching. Use `--python` to
run the search in Python alone. The filter computes the sums
modulo $`q^m+1`$ separately at each exponent by a Walsh transform,
then uses first moments to reject inconsistent classes or classes
forcing an excluded power. Its input bounds keep all terms and sums
within $`2^{28}`$ in absolute value. An elimination can reach
$`2^{57}`$ in signed 64-bit arithmetic. If any new entry exceeds
$`2^{28}`$ in absolute value, the filter stops pruning that class.

The branching code saves the support after combining equal terms on
each affine space. Each combined term can use any one of its original
exponents for the residue test, since they agree at every compatible
point. A further rejection uses the second moments of exponents in
each residue class. For any solution, each exact exponent cancels, so
these quadratic forms vanish. If their rational span contains a
nonzero constant or a product of two excluded forms, there is no
solution in the class. We check this by elimination on coefficients
of degree-two monomials, using an extra coordinate equal to one.

The search bounds the entries before each elimination as in the
filter. If a bound would be exceeded, it skips the optional test or
returns the whole starting residue to Python. The same fallback
applies after 30000 branching steps on a residue. Python uses
arbitrary precision, including for the [higher moment tests][moments]
on difficult residues.

### Using a determinant to shorten the search

There is one further test on a residue class. Choose its representative
$`u`$ with coordinates in $`(-8,8]`$. Suppose that any two exponents
equal modulo 16 at $`u`$ are already equal as integers there. If
$`v`$ in the class solves the equation, each cancelling group at
$`v`$ therefore cancels at $`u`$ too. Its exponents are affine, so
the **entire line** $`u+z(v-u)`$ solves the equation for integer $`z`$.

Use this when some site has zero power at $`u`$. Such a site must vary,
since zero powers are excluded at $`v`$. If the end graph has at most
three vertices and no cut of size one or two, the
[determinant obstruction][end] applies. The graph is series-parallel
since its underlying simple graph is a subgraph of a triangle.
Try the subsets $`F`$ of the nonzero sites at $`u`$ with
$`C_F=0`$. Each gives a branch fixing the powers on $`F`$ to their
values at $`u`$. It suffices to keep inclusion-minimal such subsets.
If none exist the whole class fails. The loop counts suffice to check
connectivity after deleting edges, since a spanning tree changes the
end circles to just one circle.

## References

1. Filippo Cerocchi, “On the peripheral subgroups of irreducible
   3-manifold groups and acylindrical splittings,”
   [arXiv:1705.06124v2, Proposition 3.6][cerocchi].

[ref]: #references
[finite]: jones-twist-regions.md
[bracket]: jones-twist-regions.md#where-the-jones-polynomial-is-one
[annuli]: jones-braid-powers.md#recognizing-whole-families
[powers]: jones-braid-powers.md#the-polynomial-equations
[linear]: jones-braid-powers.md#covering-the-solutions
[relations]: jones-braid-powers.md#group-calculations
[driver]: ../scripts/0005/check_twist_regions.py
[solver]: ../scripts/0005/twist_lattices.py
[groups]: ../scripts/0005/twist_groups.py
[filter]: ../scripts/0005/twist_residues.cpp
[search]: ../scripts/0005/twist_search.hpp
[moments]: jones-lift-heights.md#a-finite-calculation
[end]: jones-end-graph.md#the-first-possible-coefficient
[cerocchi]: https://arxiv.org/pdf/1705.06124v2#page=14
