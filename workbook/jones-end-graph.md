# A determinant obstruction for twist families

- [The result](#the-result)
- [The end graph](#the-end-graph)
- [Retaining the slopes](#retaining-the-slopes)
- [The first possible coefficient](#the-first-possible-coefficient)
- [A nonvanishing test](#a-nonvanishing-test)
- [A parity test on any end graph](#a-parity-test-on-any-end-graph)
- [Capping only the odd slopes](#capping-only-the-odd-slopes)
- [One end circle](#one-end-circle)
- [A bound for individual diagrams](#a-bound-for-individual-diagrams)
- [References](#references)

## The result

Consider a planar knot diagram made of $`s`$ boxes joined by arcs without
crossings. Box $`i`$ contains $`a_i`$ signed half twists. If we cap off
each box by joining the two strands at each of its ends, we get a
collection of disjoint circles. The **end graph** $`G`$ has one vertex
per circle and one edge per box, joining the circles at its two ends.
Loops and parallel edges are allowed.

**Theorem.** Suppose $`G`$ is series-parallel and has no edge cut of
size one or two. Vary the half-twist counts by integer affine functions
of fixed parity, with at least one nonconstant. If the Jones polynomial
is constant throughout the family, cap off just the varying boxes.
At least one connected component of the resulting **projection**
represents a link of determinant zero.

Here a component of the projection includes all the strands joined
at crossings, and can represent a link of several components. We use
$`|V_L(-1)|`$ for the determinant of a link $`L`$. The theorem also holds
if the polynomial is constant up to a monomial factor.

In particular, some boxes must stay fixed. More precisely, the fixed
edges must contain a cycle. If they form a forest, each capped
projection component has determinant one. A single vertex with any
number of loops satisfies both graph hypotheses. In this case, if
every fixed power has magnitude at least two, **at least four boxes
must stay fixed**.

The number of sites is arbitrary. The proof uses the coefficient at
$`t=-1`$ after recording the slopes of the twists in a separate variable.
The determinant at any one member of the family would lose this
information.

There is a [second version](#a-parity-test-on-any-end-graph) that
drops the series-parallel hypothesis for families described by fixing
sums on disjoint sets of sites. These are precisely the shapes that
matter for [maximal families of unknots][shape].

For **every** nonconstant family on an end graph satisfying the cut
condition, one can [cap a nonempty subset](#capping-only-the-odd-slopes)
of the varying boxes and still force a determinant zero. This gives a
test for when a solution must be isolated.

## The end graph

We use series-parallel graphs in the following sense. Apart from loops
and one-vertex joins, they are two-terminal networks built from edges
by series and parallel composition. A series composition identifies the
end of one network with the start of another. A parallel composition
identifies their two pairs of terminals. We allow a single vertex.

This class is closed under contraction, discarding contracted loops.
One way to check this is to contract a single edge in a construction
of a network. The result is again a network with possible one-vertex
attachments, unless its terminals coalesce. In the latter case it is
a union of one-vertex joins. Indeed, identifying the two terminals of
a series composition puts its two parts in parallel, reversing one.
Identifying the terminals of a parallel composition identifies them
in each part, giving a one-vertex join. This proves the assertion by
induction. A cut after contraction is still a cut of the original graph.

The cut condition is natural for a diagram with the fewest possible
twist boxes. A bridge separates two parts joined by a single box.
A circle across that box meets the knot twice, giving a connected sum.
For a two-edge cut, in the absence of bridges, there are two connected
parts joined by two boxes. Each part is a tangle with two pairs of
ends. One can move all the twists of one joining box through a tangle
into the other box, reducing the number of sites.

To see the separation on the sphere, keep the end circles and draw
each site as a band between them. Thicken the circles and bands of
one part and take the boundary facing the other connected part.
It crosses just the connecting bands. To move one half twist, turn
the tangle over about the axis joining its two pairs of ends. This
exchanges the two strands at both ends, transferring the crossing.
The new picture inside the tangle is a reflection with overcrossings
and undercrossings interchanged, so uses the same number of boxes.
Repeat as needed. This observation is independent of the theorem.

## Retaining the slopes

Use the notation of the [planar calculation][planar]. Let $`E`$ be the
set of edges, $`p`$ the number of vertices and $`h=s+1-p`$. The graph is
connected. For $`D\subseteq E`$, change the caps to straight strands at
the edges of $`D`$ and write $`c_D`$ for the resulting number of circles.
Set

```math
q=-t,\qquad y=2-q-q^{-1},\qquad
g(D)=\frac{|D|+c_D-p}{2}.
```

The change at one site joins or splits two arcs, changing the circle
count by one. Thus $`g(D)`$ is a nonnegative integer. Expanding the
[twist bracket][formula] by choosing the straight term at $`D`$ gives

```math
T(a)=\sum_{D\subseteq E} y^{g(D)}
                 \prod_{i\notin D}(q^{a_i}-1).
```

This is the same $`T`$ as in the planar calculation. Up to a signed
monomial in $`q`$, it equals $`(1-q)^h V_K(-q)`$.

Take a line in the parameter space on which every varying count still
varies. Write $`a_i=u_i+m_i z`$ along the line. Let $`F`$ be the fixed
edges, where $`m_i=0`$, and $`A=E\setminus F`$. Introduce an indeterminate
$`X`$ and replace $`q^{a_i}`$ by $`q^{u_i}X^{m_i}`$, giving $`T(q,X)`$.

If the Jones polynomial is constant up to a monomial, then

```math
(1-q)^h\ \mid\ T(q,X).
```

Indeed group the terms by their $`X`$ exponents. On substituting
$`X=q^z`$ for large positive $`z`$, any two nonzero groups would produce
unbounded span as their supports separate. Hence only one group can
survive. It is divisible by $`(1-q)^h`$ by setting $`z=0`$.

## The first possible coefficient

Let $`k`$ be the number of components of the spanning subgraph $`(V,F)`$,
including isolated vertices. Put $`b=|F|+k-p`$, its cycle rank. Then
$`h-b=|A|+1-k>0`$, since contracting $`F`$ gives a connected graph with
at least one edge and no bridge.

At $`q=1`$, a term indexed by $`D`$ has order at least

```math
2g(D)+|F\setminus D|=|F|+|D\cap A|+c_D-p\ge b.
```

In fact the changes at $`D\cap F`$ leave at least one circle in each of
the $`k`$ components. Equality requires exactly one in each. After that,
each change at $`D\cap A`$ must join two distinct circles. This happens
precisely when $`D\cap A`$ is a forest in $`H=G/F`$, keeping the edges of
$`A`$ even when they become loops.

Since $`y=-(q-1)^2/q`$, the coefficient of $`(q-1)^b`$ is therefore

```math
C_F\ R_H(X),\qquad
R_H(X)=\sum_{B\text{ forest in }H}
                      \prod_{i\in A\setminus B}(X^{m_i}-1),
```

```math
C_F=\sum_{\substack{J\subseteq F\\ c_J=k}}
 (-1)^{(|J|+k-p)/2}\prod_{i\in F\setminus J}u_i.
```

This factors because joining two circles does not change $`g`$. The
number $`C_F`$ is the same leading coefficient calculation using just
the fixed boxes and capping the rest. It is the product of the
corresponding coefficients for the connected projection components.
For a connected diagram of a link the twist bracket still gives
$`T=(1-q)^h V_L(-q)`$ up to a unit at $`q=1`$ of absolute value one
(allow half-integral powers). Thus $`|C_F|`$ is the product of their
determinants. When $`F`$ is a forest only $`J=F`$ contributes, giving one.

The divisibility forces $`C_F R_H=0`$. All that remains is to show that
$`R_H`$ cannot be identically zero under our graph hypotheses.

## A nonvanishing test

Choose $`X`$ on the unit circle with $`X^{m_i}\ne1`$ on every edge of
$`H`$. Divide $`R_H`$ by the product of all $`X^{m_i}-1`$. The quotient is

```math
\sum_{B\text{ forest}}\prod_{i\in B} w_i,\qquad
w_i=\frac{1}{X^{m_i}-1},\qquad \mathrm{Re}\,w_i=-\frac12.
```

We give the boundary case of a series-parallel argument for the
Brown–Colbourn property [[1, Remark 3 in Section 4.1]][ref],
[[2]][ref]. Loops do not occur in forests and one-vertex joins give
products. Every cut within one of the resulting pieces extends to a
cut of the same size by taking each attached piece along with its
attachment vertex.

In a two-terminal network separate the forest sum into $`U`$ for
forests separating the terminals and $`W`$ for forests connecting them.
Use the effective weight $`w=W/U`$, which starts at $`w_i`$ for a
single edge. The rules are

| Composition | New $`U`$ | New $`w`$ |
| --- | --- | --- |
| Parallel | $`U_1U_2`$ | $`w_1+w_2`$ |
| Series | $`U_1U_2(1+w_1+w_2)`$ | $`w_1w_2/(1+w_1+w_2)`$ |

Indeed in parallel only the choice of two connecting forests creates
a cycle. In series both must connect to connect the new terminals.

Inductively $`U\ne0`$ and $`\mathrm{Re}\,w<-1/2`$ for every nonsingleton
network in the construction. Parallel composition is immediate. In
series the two children cannot both be single edges, since their
common vertex would have degree two within the piece. Thus
$`1+w_1+w_2`$ has strictly negative real part. Also

```math
1+\frac1w=\left(1+\frac1{w_1}\right)
          \left(1+\frac1{w_2}\right).
```

The condition $`\mathrm{Re}\,w\le-1/2`$ is equivalent to
$`|1+1/w|\le1`$. At least one factor is strictly inside the disk.

Finally, if $`w=-1`$, the network has a cut of at most two edges
separating its terminals. This is impossible for a single edge weight
on the given line. In parallel it requires two single edges by the
strict inequality. In series it requires a child of weight $`-1`$ by
the product formula, so use that child's cut. At the top this
contradicts the cut condition. Hence the forest sum $`U(1+w)`$ is
nonzero. This proves the theorem. $`\square`$

The calculation up to $`C_F R_H=0`$ works for arbitrary graphs.
Nonvanishing of $`R_H`$ as a Laurent polynomial for every assignment
of nonzero integer slopes is a more specific question than the
multivariate disk property, which fails in general [[2]][ref].

## A parity test on any end graph

**Proposition.** Retain the cut condition but allow any end graph.
The determinant conclusion still holds if, after dividing the slopes
on a chosen line by their common divisor, all even nonzero slopes are
positive. Here the line must vary every moving site.

In particular this works for any positive-dimensional family given,
in full-twist coordinates, by fixing sums on disjoint blocks. Use
slopes $`1,-1`$ in pairs on each even block. On each odd block of size
at least three use $`2,-1,-1`$ and fill the rest in pairs. Use one
on the unrestricted coordinates. The common factor two converting
these to half twists makes no difference, since replacing $`X`$ by a
power preserves Laurent identities.

*Proof.* In $`H`$ let $`D`$ be the even edges, with rank $`r`$ (the size
of a maximal forest in $`D`$). The first possible order of $`R_H`$ at
$`X=-1`$ is $`|D|-r`$. To attain it we must put a maximal forest
$`B`$ of $`D`$ in the chosen forest. The odd edges used must then form
a forest after contracting $`D`$, independently of the choice of $`B`$.
Every omitted even edge contributes $`-m_i`$ to the first coefficient
and every omitted odd edge contributes $`-2`$. Thus the coefficient is

```math
\left(\sum_B \prod_{i\in D\setminus B}(-m_i)\right)
\left(\sum_{B'\text{ forest in } H/D}
                  (-2)^{|A\setminus D|-|B'|}\right).
```

The first factor is nonzero by the signs. More generally this
factor alone is a test we can use even with mixed signs.

For the second factor, the end graph is planar. Draw the end circles
with an arc along each box, then contract the circles to vertices.
Contraction preserves planarity and the cut condition, so the planar
dual $`Q`$ of $`H/D`$ is simple. A forest in one graph is the complement
of a connected spanning set of edges in the other, by cycle-cut
duality. Thus the second factor is

```math
C(Q)=\sum_{L\text{ connected spanning}}(-2)^{|L|}.
```

For a connected simple graph on $`n`$ vertices, $`C(Q)`$ is nonzero of
sign $`(-1)^{n-1}`$. Indeed $`C`$ is one on a single vertex, and

```math
C(Q)=C(Q-e)-2 C(Q/e).
```

In the contraction delete parallel edges in pairs. All nonempty
choices from a pair contribute a total of $`-2-2+4=0`$ for the same
connectivity. No loop was created since $`Q`$ was simple. By induction
both terms of the recurrence have the claimed sign when nonzero.
At least one is nonzero, since deleting a nonbridge preserves
connectivity and contracting a bridge gives a connected simple graph.
This proves the proposition. $`\square`$

**Application.** On a template satisfying the cut condition, even a
single affine family with $`V_K=1`$ in which **every box varies** would
disprove the conjecture. If all its knots were unknots, the finite
[block description][shape] and the grid argument there would put the
family inside one such block family of unknots. Every box would still
vary. But capping all boxes gives just circles of determinant one,
contradicting the proposition. No maximality check is needed here.

## Capping only the odd slopes

**Theorem.** Suppose the end graph has no cut of size one or two.
Choose any line in a constant-Jones family on which some count varies.
Divide its vector of slopes by the greatest common divisor of its
entries. Cap just the boxes whose resulting slopes are odd. Then, at
every point of the line, some connected component of the remaining
projection has determinant zero.

*Proof.* Call the reduced slopes $`n_i`$, and the nonempty set of
odd slopes $`O`$. The polynomial $`T(q,X)`$ with these new slopes still
has only one $`X`$ exponent and is divisible by $`(1-q)^h`$. Indeed
substituting $`X^d`$ for $`X`$, where $`d`$ is the common divisor,
recovers the original polynomial.

Set $`X=-1`$. The factors at the sites of $`O`$ now have the form
$`-q^{u_i}-1`$. All other factors are $`q^{u_i}-1`$, even for sites
that actually vary on the line. Repeat the first coefficient
calculation with $`F=E\setminus O`$. Its order $`b`$ is strictly less
than $`h`$. The coefficient is

```math
C_F \sum_{B\text{ forest in } G/F} (-2)^{|O|-|B|}.
```

The forest sum is nonzero by the deletion and contraction argument.
It follows that $`C_F=0`$. We can take any point on the line as the
origin $`u`$. $`\square`$

Consequently, if every partial capping leaves only projection
components of nonzero determinant, the diagram belongs to no
positive-dimensional affine family with constant Jones polynomial.
The proof works just as well with bounded span along the line.

## One end circle

For one vertex all edges are loops, so $`R_H=\prod_i(X^{m_i}-1)`$ on
the varying edges. To see why four fixed boxes are needed when
$`|u_i|\ge2`$, mark the two ends of each fixed box on the circle.
Call two boxes interlaced if their ends alternate.

For $`|F|\le3`$ the formula simplifies to

```math
C_F=\left(\prod_{i\in F}u_i\right)
 \left(1-\sum_{\{i,j\}\text{ interlaced}}\frac1{u_i u_j}\right).
```

Only the empty set and pairs can have $`c_J=1`$. The first switch
splits the circle and the second joins it again precisely when the
pair is interlaced. The absolute value of the sum is at most $`3/4`$.
This excludes all four sizes $`0,1,2,3`$.

## A bound for individual diagrams

In the theorem's graph class, a single diagram with Jones span $`L`$
has at least one site with

```math
|a_i|\le s^{s/2}(L+3s).
```

In fact, either all sites satisfy this bound or a subset of sites
satisfying it gives a projection component of determinant zero after
capping the rest.

Expand $`T`$ into terms with exponents $`a_S+j`$ where
$`a_S=\sum_{i\in S}a_i`$ and $`|j|\le s`$. Equate the exponents within
each group of coincident terms at the given diagram. Between groups
that survive cancellation, prescribe their original exponent
differences. These have absolute value at most $`L+h`$. The resulting
system has entries in $`\{-1,0,1\}`$ and right sides bounded by
$`L+3s`$. On its solutions with the given parities the Jones polynomial
is constant up to a monomial.

For rank $`r>0`$ select $`r`$ independent rows and $`r`$ pivot columns.
Any coordinate fixed on the space is a pivot independent of the free
coordinates. Evaluate it at free coordinates zero over the rationals.
Cramer's rule and Hadamard's bound give
$`r^{r/2}(L+3s)`$ since the denominator is a nonzero integer. If any
coordinate varies, the integral solutions of the given parities still
span the rational space. Indeed we can add even integer multiples of
a basis of integral null vectors to the original solution. Apply the
theorem. In particular rank zero is impossible.

Thus the Jones span tends to infinity when the smallest absolute
twist count tends to infinity on a fixed template of this class.

Without the series-parallel assumption, keep just the cut condition.
If every partial capping passes the nonzero determinant test, then
the same argument bounds **every** $`|a_i|`$ by $`s^{s/2}(L+3s)`$.
Indeed a free coordinate would give a line, contradicting the last
theorem. For a counterexample to Jones detection in this subclass
there would thus be a diagram of at most $`3s^{s/2+2}`$ crossings.

## References

1. Alan D. Sokal, “Bounds on the complex zeros of (di)chromatic
   polynomials and Potts-model partition functions,”
   *Combinatorics, Probability and Computing* **10** (2001), 41–77.
   [arXiv:cond-mat/9904146](https://arxiv.org/abs/cond-mat/9904146).
2. Gordon Royle and Alan D. Sokal, “The Brown–Colbourn conjecture on
   zeros of reliability polynomials is false,” *Journal of Combinatorial
   Theory, Series B* **91** (2004), 345–360.
   [arXiv:math/0301199](https://arxiv.org/abs/math/0301199).

[ref]: #references
[planar]: jones-planar-templates.md#the-jones-equation
[formula]: jones-twist-regions.md#where-the-jones-polynomial-is-one
[shape]: jones-twist-regions.md#the-shape-of-the-solutions
