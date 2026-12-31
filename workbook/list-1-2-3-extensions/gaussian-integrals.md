# Pairs of vertices and Gaussian integrals

- [Overview](#overview)
- [Adding pairs of vertices](#adding-pairs-of-vertices)
- [Degree two on the fixed side](#degree-two-on-the-fixed-side)
- [Large degree ratios](#large-degree-ratios)
- [Degrees at most three against degrees at least seven](#degrees-at-most-three-against-degrees-at-least-seven)
- [One part of maximum degree three](#one-part-of-maximum-degree-three)

## Overview

Part of [Beyond List 1-2-3](../list-1-2-3-extensions.md), which defines the
shared notation.

With fully arbitrary gaps we can [add independent pairs][paired] with equal or
nearly equal neighborhoods to any graph satisfying the cut criterion.

For bipartite graphs there is also a [calculation with four
colors][fixed-two]. In the auxiliary problem of [Theorem 11][split], it allows
degree two on **either** side and unbounded degree on the other. This gives a
further class of graphs with one side of degree three and arbitrary lists.

Even with both minimum degrees large, a [bound on their ratios][ratios] gives
a result using just the edge variables. Using vertex variables too, we can
take [degrees at most three against degrees at least seven][seven]. The [star
argument][part-three] removes the lower bound entirely. It gives a squarefree
coefficient on **every bipartite graph with one part of maximum degree
three**.

**Builds on** the [cut criterion][cuts], the [problem with choices on one
side](bipartite-gaps.md#a-problem-with-choices-on-one-side) and the [splitting
rule](degree-four.md#a-rule-for-splitting-the-graph).

## Adding pairs of vertices

**Theorem 10.** Let $`A`$ be an independent set in $`G`$, with $`H=G-A`$
satisfying the [cut
criterion](cut-criterion.md#a-cut-criterion-for-arbitrary-lists). Suppose we
can pair up the vertices of $`A`$ so that in each pair $`a,b`$ the
neighborhoods differ by at most one vertex. Then $`P_G`$ has a nonzero
squarefree coefficient. In particular the lists may have arbitrary gaps.

For example, take any bipartite graph and replace each vertex on one
side by two copies with the same neighbors. We can even add one edge
from one copy of each pair to the opposite side. The extra edges can
all go to the same vertex.

*Proof.* Write $`\tau`$ for the permutation exchanging the two members
of each pair. In $`D_G`$ orient the factors for $`A`$ with the variable
from $`A`$ first. Use the test polynomial

```math
Q=D_H\prod_{a\in A}\prod_{u\in N(\tau(a))}(z_a+z_u).
```

We have $`Q\in\mathcal P(X_G)`$. Indeed the proof of [Theorem 6][cuts]
puts $`D_H`$ in $`\mathcal P(X_H)`$. At a common neighbor of a
pair we use both actual edge forms. If $`u`$ is adjacent just to
$`a`$ in the pair, the test needs $`z_b+z_u`$ instead. Use

```math
z_b+z_u=(z_a+z_u)+z_b-z_a.
```

This uses only the edge form we had left over and the two unused
vertex forms in the pair. The expansions for different pairs use
disjoint slots.

To compute $`\langle D_G,Q\rangle`$, take independent complex variables
with density $`\pi^{-1}e^{-|z|^2}`$ in the plane. For polynomials with
real coefficients,

```math
\langle f,g\rangle=\mathbb E[f(z)\overline{g(z)}].
```

Indeed the angular integral gives zero for unequal powers of $`z`$
and $`\bar z`$, and the radial integral gives $`k!`$ for equal powers
$`k`$. Hold the variables $`w`$ of $`H`$ fixed and write

```math
F_a(t)=\prod_{u\in N(a)}(t-w_u)=\sum_j c_{a,j}(w)t^j.
```

The factors at $`a`$ are $`F_a(z_a)`$ in $`D_G`$ and
$`(-1)^{d_b}F_b(-z_a)`$ in $`Q`$, where $`b=\tau(a)`$ and
$`d_b=\deg_G(b)`$. Integrating in $`z_a`$ gives

```math
(-1)^{d_b} K_{ab}(w),\qquad
K_{ab}(w)=\sum_j(-1)^j j!\,c_{a,j}(w)\overline{c_{b,j}(w)}.
```

Since $`K_{ba}=\overline{K_{ab}}`$, the remaining integral, up to one
overall sign, is

```math
\mathbb E_w\!\left[
  |D_H(w)|^2\prod_{\{a,b\}\text{ paired}}|K_{ab}(w)|^2
\right].
```

It is strictly positive. The term $`j=0`$ of each $`K_{ab}`$ has
strictly higher total degree than every other term. In particular,
set the coordinates of $`w`$ to distinct positive numbers and multiply
them all by a sufficiently large constant. All factors are then
nonzero, and stay nonzero on a neighborhood. This proves the theorem
by the squarefree coefficient pairing. $`\square`$

The integration argument works for **any** pairing of an independent
set. Only the proof of $`Q\in\mathcal P(X_G)`$ used the neighborhood
condition and the cut criterion on $`H`$. For a proposed pairing we
can instead check the directional bounds for $`Q`$ directly. This
is finite. Replace the distinct positive absolute values in a
direction by $`1,\ldots,k`$, keeping all signs and zeros. This
preserves which factors of $`Q`$ and which forms in $`X_G`$ vanish.

## Degree two on the fixed side

Return to the [problem on one side][split] with two choices at
each vertex of $`C`$, fixed labels in $`N`$ and two choices on every
edge. We require at least one higher label in each group at $`C`$.

**Theorem 20.** Suppose every vertex of $`N`$ has degree at most
two. Then there is a nonzero squarefree coefficient omitting one
variable from each group at $`C`$, using no vertex variable in
$`N`$. In particular the problem on one side has a solution.

[Theorem 11][split] handled degree two on the variable side. To handle
the fixed side we use the complex Gaussian integral from Theorem 10.
Each vertex of degree two in $`N`$ gives a factor in the integral
involving just its two neighbors. We expand this factor in a basis
in which all the resulting integrals at vertices of $`C`$ are
nonnegative. The choice to use a vertex variable at some degrees
is important for this sign condition.

### Two applications

1. In Theorem 11 we can replace condition 2 by the following.
   In each component of the even-gap graph, one part has maximum
   degree at most two. Indeed each connected component of the
   auxiliary graph $`J`$ with an edge inherits this bound on one
   of its two parts. Apply Theorem 11 or 20 as appropriate.
2. For arbitrary lists, consider a bipartite graph with parts
   $`C\cup W`$ and $`N`$. Suppose every vertex of $`N`$ has at most
   two neighbors in $`C`$ and at most one in $`W`$. Then $`P_G`$
   has a nonzero squarefree coefficient. In particular this works
   if all triples of neighbors of vertices in $`N`$ meet $`W`$
   exactly once and there are no other degrees in $`N`$.

For the second application, first take the test product from
Theorem 20 on $`C\cup N`$. For each edge $`wv`$ from $`W`$ to
$`N`$ multiply it by

```math
z_w=(z_w+z_v)-z_v.
```

This uses distinct available slots since no vertex variable in
$`N`$ was used and each $`v`$ is needed at most once. In the
pairing with $`D_G`$ we must take the highest power at every
$`w\in W`$. Thus the new pairing is the old one times
$`\prod_{w\in W}d_G(w)!`$ up to sign. Some sublist product works.

### The integral

We prove Theorem 20. It suffices to treat connected graphs with an edge. If
every vertex of $`C`$ has degree two, use the [calculation for the variable
side](bipartite-gaps.md#two-edges-per-vertex-on-the-variable-side). Otherwise
put

```math
S=\{i\in C:d(i)\in\{1,3,4\}\}.
```

Take independent standard complex Gaussians $`z_v`$ as in Theorem 10.
Write $`r_v=|z_v|^2`$ and consider the integral

```math
I=\mathbb E\left[
  \prod_{i\in S}r_i
  \prod_{iv\in E,\ i\in C}
       (z_i-z_v)(\bar z_i+\bar z_v)
\right].
```

This is a linear combination of the allowed coefficients. Indeed
in pairing $`D_G`$ with $`Q=\prod_{iv\in E}(z_i+z_v)`$, inserting
$`r_i`$ replaces $`Q`$ by $`(1+z_i\partial_i)Q`$. On matched
powers $`k`$ it replaces $`k!`$ by $`(k+1)!`$. The derivative
replaces one incident edge form by $`z_i`$. These operations for
different $`i\in C`$ use disjoint groups. It suffices to prove
$`I>0`$.

Integrate first at $`v\in N`$. For one neighbor $`i`$ the result
is $`r_i-1`$. For two neighbors $`i,j`$ the two factors together
give

```math
2-|z_i+z_j|^2+r_i r_j
=1+(r_i-1)(r_j-1)-x_i x_j-y_i y_j,
```

where $`z_i=(x_i+\mathrm i y_i)/\sqrt2`$ with $`x_i,y_i`$
independent real standard normals. Here $`x_i,y_i`$ are integration
coordinates only.

### Four colors

Drop the index $`i`$ for a moment. Define four real polynomials

```math
A_\pm=1+2r\pm\sqrt{13}\,x,\qquad
B_\pm=3r-5\pm\sqrt{13}\,y,\qquad
r=(x^2+y^2)/2.
```

Let $`F`$ run over these four and write $`F^*`$ for its partner
with the opposite sign. Direct multiplication gives

```math
1+(r_i-1)(r_j-1)-x_i x_j-y_i y_j
   =\frac1{26}\sum_F F(i)F^*(j).
```

Also $`r-1=(2(A_++A_-)+3(B_++B_-))/26`$. Thus we may color
the incidences at $`C`$ by these four polynomials. At a two-valent
vertex of $`N`$ use partner colors on its two edges. At a leaf
in $`N`$ all four colors are possible. The expansion weights are
positive.

At each $`i\in C`$ take the expectation of the product of its colors,
including the factor $`r_i`$ when $`i\in S`$. The moment calculation
below gives the following rules.

- At degree two the result is 26 for equal colors and zero for
  different colors, since the four polynomials are orthogonal with
  squared norm 26.
- At all other degrees the result is strictly positive.

There is a coloring satisfying the equalities at degree two.
Continue along paths through vertices of degree two, keeping the
color in $`C`$ and switching to its partner in $`N`$. There is
no component consisting entirely of such vertices. At the ends of
these paths any colors are allowed, even if the ends are the same
vertex. Therefore the integral is strictly positive.

### The moment calculation

For $`r\ge6`$ all four polynomials are nonnegative. Indeed the
absolute values of the terms involving $`x,y`$ are at most
$`\sqrt{26r}`$, which is at most both $`1+2r`$ and $`3r-5`$.
For $`r\ge64`$ all four are at least 88. For $`r\le6`$ they have
absolute value at most 26. Since $`r`$ has density $`e^{-r}`$ on
the nonnegative reals, the expectation of any product of $`d\ge54`$
colors is at least

```math
e^{-64}88^d-26^d>0.
```

Here $`e<11/4`$ and $`(11/4)^{64}<(88/26)^{54}`$.

For completeness here is a finite calculation for the lower
degrees. For four indeterminates $`a,b,c,h`$ in color order
$`A_+,A_-,B_+,B_-`$ put

```math
T=2(a+b)+3(c+h),\quad L=a+b-5(c+h),\quad
Q=\tfrac{13}2((a-b)^2+(c-h)^2).
```

The exponential generating function for the moments is

```math
M=\mathbb E\exp(aA_++bA_-+cB_++hB_-)
  =\frac{\exp(L+Q/(1-T))}{1-T},
```

by completing two squares. Including $`r`$ gives
$`W=M((1-T)^{-1}+Q(1-T)^{-2})`$, by differentiating in $`T`$
before substituting its value. The least moments, after multiplying
the coefficients by the factorials of their four exponents, are

| Degree | Function | Least moment |
| ---: | :---: | ---: |
| 1 | $`W`$ | 1 |
| 3 | $`W`$ | 9 |
| 4 | $`W`$ | 206 |
| 5 | $`M`$ | 338 |
| 6 | $`M`$ | 10,542 |
| 7 | $`M`$ | 268,006 |
| 8 | $`M`$ | 4,758,396 |
| 9 through 53 | $`M`$ | 111,392,128 |

Here is pseudocode to reproduce the table in rational polynomial
arithmetic. Subscripts denote homogeneous parts, with negative
subscripts interpreted as zero. The first recurrence comes from
scaling all four variables by a parameter and differentiating in it.

```text
M[0] = W[0] = 1
for d = 1,...,53
    d M[d] = (L + (2d-1)T) M[d-1]
           + (2Q - 2LT - (d-1)T^2) M[d-2]
           + (LT^2 - QT) M[d-3]
    if d <= 4
        W[d] = M[d] - T M[d-1] + Q M[d-2] + 2T W[d-1] - T^2 W[d-2]
    if d != 2
        Z = W[d] if d <= 4 else M[d]
        take the minimum of (i! j! k! l!) [a^i b^j c^k h^l] Z
            over nonnegative i,j,k,l with i+j+k+l = d
```

This proves the moment rules and finishes Theorem 20. $`\square`$

## Large degree ratios

**Theorem 21.** Suppose $`G`$ is bipartite with parts $`A,B`$, and
every edge $`ij`$ with $`i\in A`$ and $`j\in B`$ satisfies
$`d(i)\ge400d(j)`$. Then the coefficient of $`\prod_{e\in E}x_e`$
in $`P_G`$ is nonzero. Thus arbitrary two-element edge lists
suffice even with every vertex label fixed.

In particular we need no bound on the degrees in $`B`$. The
constant 400 is just a sufficient value. The same argument solves
the [problem on one side][split] with either part as the variable
side, by fixing all its vertex labels high.

### Separating the two ends

As in Theorem 20 write $`z=(x+\mathrm i y)/\sqrt2`$ with independent
standard normals $`x,y`$, and $`r=|z|^2`$. With independent copies
at the vertices, the coefficient up to sign is the expectation of
the product over the edges of

```math
(z_i-z_j)(\bar z_i+\bar z_j)
 = r_i-r_j+\mathrm i(y_i x_j-x_i y_j).
```

On this edge put $`D=d(j)`$ and take three independent uniform
signs $`a,b,c`$. The displayed quantity is the average of
$`F(i)H(j)`$, where

```math
F=r-8Da+4\sqrt D\,(b y-c x),\qquad
H=1+\frac{a r}{8D}+\frac{\mathrm i(b x+c y)}{4\sqrt D}.
```

Take the signs independently on all edges. For **any** fixed signs
we will get a strictly positive expectation at every vertex.
Independence of the vertex variables then proves the result.

### The smaller degrees

At a vertex in $`B`$ all $`D`$ factors use the same $`D`$. Write
them as $`H_j=1+\alpha_j r+\mathrm i u_j\cdot(x,y)`$, with
$`|\alpha_j|=\|u_j\|^2=1/(8D)=p`$. For a subset $`S`$ of these
factors write $`Z(S)=\mathbb E\prod_{j\in S}H_j`$. We prove

```math
Z(S)>\tfrac12 Z(S\setminus\{j\})\qquad(j\in S).
```

For indeterminates $`t_j`$ put $`L=\sum_j\alpha_j t_j`$ and
$`U=\sum_j t_j u_j`$. By Gaussian integration,

```math
\log \mathbb E\exp\left(\sum_j t_j H_j\right)
 =\sum_j t_j-\log(1-L)-\frac{U\cdot U}{2(1-L)}.
```

The coefficient $`w(T)`$ of the squarefree monomial indexed by
$`T`$ on this right side is $`1+\alpha_j`$ for $`T=\{j\}`$.
For $`k=|T|\ge2`$ it has absolute value at most

```math
(k-1)!p^k+\tfrac12 k!p^{k-1}.
```

Indeed in the last term choose the two indices in the scalar
product, of absolute value at most $`p`$, and order the other
$`k-2`$ indices. Exponentiating shows that $`Z(S)`$ sums the
products of $`w(T)`$ over partitions of $`S`$. Group by the block
containing $`j`$.

Start with $`Z(\varnothing)=1`$. By induction each term from a
block of size $`k\ge2`$, divided by $`Z(S\setminus\{j\})`$, has
absolute value at most $`2^{k-1}|w(T)|`$. Thus for $`D\ge2`$
the ratio in question differs from one by at most

```math
p\sum_{k\ge1}(2Dp)^{k-1}
  +\tfrac12\sum_{k\ge2} k(2Dp)^{k-1}
\le \frac1{12}+\frac7{18}<\frac12.
```

We used $`\binom{D-1}{k-1}\le D^{k-1}/(k-1)!`$. For $`D=1`$
only the singleton occurs. This proves the desired positivity.

### The larger degrees

At a vertex of degree $`d`$ in $`A`$ let $`M`$ be the largest of
the incident parameters $`D`$. We can assume $`d>0`$. Every factor
$`F`$ differs from $`r`$ by at most $`8M+8\sqrt{Mr}`$, so all
are nonnegative for $`r\ge80M`$.

For $`r\le80M`$ bound the absolute product by $`B(r)^d`$ with
$`B(r)=r+8M+8\sqrt{Mr}\le160M`$. The logarithmic derivative of
$`e^{-r} B(r)^d`$ is at least $`d/(160M)-1\ge1`$ in the open
interval. Thus the absolute contribution up to $`80M`$ is at most
$`e^{-80M}(160M)^d`$.

For $`r\ge400M`$ pair each point with its negative. For each factor,

```math
F(x,y)F(-x,-y)\ge (r-8M)^2-64Mr>(357M)^2.
```

The arithmetic mean of the two products is therefore at least
$`(357M)^d`$. This part contributes at least $`e^{-400M}(357M)^d`$.
It dominates the possible loss since $`d\ge400M`$ and
$`(357/160)^5>e^4`$. This finishes the proof. $`\square`$

## Degrees at most three against degrees at least seven

**Theorem 22.** Suppose $`G`$ is bipartite with parts $`A,B`$,
every vertex in $`B`$ has degree at most three, and every vertex
in $`A`$ has degree at least seven. Then $`P_G`$ has a nonzero
squarefree coefficient. If every vertex in $`A`$ has degree at
least twelve, we can leave all vertex labels in $`A`$ fixed and
solve the [problem on one side][split] with $`C=B`$.

Here we use four terms in place of the eight sign choices in
Theorem 21. We also use the vertex variables on both sides.
In the Gaussian integral we may insert a linear polynomial in
$`r_v`$ at **every** vertex. As in Theorem 20 this applies a
linear polynomial in $`z_v\partial_v`$ to the test product of
edge sums. Even at adjacent vertices this is legal. The two
derivatives cannot use the same edge form since its second
derivative vanishes. Each surviving term replaces some distinct
edge forms by distinct endpoint variables.

### A decomposition with three unit vectors

Use $`p=(x,y)`$ and $`r`$ as in Theorem 21. Let $`u_1,u_2,u_3`$
be unit vectors at angles $`0,120,240`$ degrees and $`v_k`$ their
clockwise quarter turns. Put

```math
a=\tfrac53,\quad b=-\tfrac{19}6,\quad
t=\tfrac{2\sqrt{10}}3,\quad h=\tfrac{2(a-b)}t.
```

Take the following polynomials on the two parts, with $`1\le k\le3`$.

```math
F_0=r-b,\quad F_k=r-a+t\,u_k\cdot p,\qquad
H_0=a-r,\quad H_k=r-b+\mathrm i h\,v_k\cdot p.
```

The $`u_k`$ sum to zero and their outer products sum to
$`\tfrac32 I`$. Thus on every edge $`ij`$ from $`A`$ to $`B`$,

```math
F_0(i)H_0(j)+\tfrac13\sum_{k=1}^3 F_k(i)H_k(j)
  =(a-b)(z_i-z_j)(\bar z_i+\bar z_j).
```

Expand the product, choosing one of the four terms at each edge.
On $`B`$ insert $`5-2r`$ at each vertex. On $`A`$ insert
$`5r-24`$ at degrees seven through eleven and use no multiplier
at higher degrees. With these choices **every term** has a
strictly positive expectation. This follows from the local moment
check below. The whole integral is then nonzero. When no multiplier
is used on $`A`$, each sublist product still omits exactly one
variable per group at $`B`$, proving the second assertion as well.

### Checking the signs

Use the [moment recurrence](#the-moment-calculation) of Theorem 20.
In the order $`0,1,2,3`$ use indeterminates $`s_0,s_1,s_2,s_3`$ and
put

```math
U=s_1+s_2+s_3,\qquad
V=s_1^2+s_2^2+s_3^2-s_1s_2-s_1s_3-s_2s_3.
```

Here $`V`$ is the squared length of $`\sum_{k=1}^3 s_k u_k`$.
Use the following inputs, scaling the colors to keep the
arithmetic integral in $`T,L,Q`$.

| Colors | $`T`$ | $`L`$ | $`Q`$ |
| --- | --- | --- | --- |
| $`6F`$ | $`6(s_0+U)`$ | $`19s_0-10U`$ | $`80V`$ |
| $`60H`$ | $`60(U-s_0)`$ | $`100s_0+190U`$ | $`-37845V`$ |

The minus sign in the last column comes from the imaginary
coefficient. Compute $`W[d]`$ through degree eleven where needed.
The minima over the indicated degrees, multiplying each coefficient
by the four factorials as before, are

| Colors | Degrees | Function | Least moment |
| --- | ---: | --- | ---: |
| $`60H`$ | 1 | $`5M-2W`$ | 240 |
| $`60H`$ | 2 | $`5M-2W`$ | 10,800 |
| $`60H`$ | 3 | $`5M-2W`$ | 196,200 |
| $`6F`$ | 7 | $`5W-24M`$ | 32,659,840 |
| $`6F`$ | 8 through 11 | $`5W-24M`$ | 8,792,997,120 |
| $`6F`$ | 12 through 63 | $`M`$ | 12,675,964,506,398,720 |

For $`d\ge64`$ use the unscaled $`F`$ colors. The linear term
in each $`F_k`$ has absolute value at most $`3\sqrt r`$. Thus all
colors are positive for $`r\ge13`$. Below 13 their absolute values
are at most $`r+10`$, so the absolute contribution is at most
$`e^{-13}23^d`$ by integrating the bound $`e^{-r}(r+10)^d`$,
whose logarithmic derivative exceeds one there.

At $`r\ge64`$ the product of a color at $`p`$ and at $`-p`$
is at least $`(r-5/3)^2-9r>57^2`$. Pairing opposite points as
in Theorem 21 gives a contribution at least $`e^{-64}57^d`$,
which dominates the possible loss. $`\square`$

## One part of maximum degree three

**Theorem 26.** Let $`G`$ be bipartite with parts $`A,B`$. If
$`d(j)\le3`$ for every $`j\in B`$, then $`P_G`$ has a nonzero
squarefree coefficient. In particular the List 1-2 Conjecture
holds on these graphs with arbitrary real lists.

The four-term expansion in [Theorem 22][seven] runs into sign
problems at small degrees in $`A`$. We keep some edge factors intact,
so the integrals we have to make positive are on stars. The stars
come from a matching. The same matching tells us where to change
the four-term expansion.

### Choosing the stars

Take a smallest counterexample. A vertex of degree at most one can be removed
by the [splitting rule](degree-four.md#a-rule-for-splitting-the-graph) with
all crossing edges raises. The same holds for a shortest cycle in the graph
induced by vertices of degree at most three. Indeed this cycle $`C`$ is
induced and the shifts on it are at most one. Raise all its shifts to one.
This suffices since multiplying the first argument of the pairing by a
variable differentiates the second, giving a sum of allowed products.

Pair $`D_C\prod_{i\in C}z_i`$ with the product of all vertex and
edge forms of $`C`$. Modulo three only powers two everywhere can
contribute, since the sum of the exponents is $`2|C|`$ and larger
factorials vanish. Each coefficient has absolute value two from
the two cyclic orientations, with equal signs since $`C`$ is even.
This gives the required nonzero pairing.

Consequently the vertices of degree at most three induce a forest.
Give vertices of $`A`$ of degrees $`2,3,4`$ respectively $`1,2,1`$
copies, and higher degrees none. Match copies to distinct neighbors
in $`B`$. We can cover all copies at degrees two and three. For
every nonempty set $`S`$ of these vertices the forest on
$`S\cup N(S)`$ gives

```math
|N(S)|\ge 1+\sum_{i\in S}(d(i)-1),
```

so Hall's condition holds. Augment to a maximum matching while
keeping these copies covered.

Start at the uncovered copies, go from a copy to every neighbor
and from a matched neighbor to its mate. Let $`L`$ be the reached
vertices of $`A`$, and put $`R=A\setminus L`$. All neighbors of
$`L`$ are matched into $`L`$, since an unmatched one would give an
augmenting path. Say a vertex of $`A`$ owns the vertices matched to
its copies.

In $`B\setminus N(L)`$ make sure every vertex of degree three gets
an owner in $`R`$. Allow capacities $`1,2,2`$ at degrees $`2,3,4`$
and $`d`$ at higher degrees. Start from an unowned vertex of degree
three and go from $`B`$ to all neighbors and from $`R`$ to all owned
vertices. If a vertex has room, augment along the path. If an
owned vertex of degree two is reached, release it and shift the
assignments along the path. Either operation preserves all lower
bounds. Otherwise all reached vertices in $`R`$ are full, and all
reached vertices in $`B`$ have degree three. There are more of the
latter than the sum of the reached capacities, but counting their
edges gives at most the sum of the reached degrees in $`R`$ divided
by three. Each capacity is at least a third of the degree, a
contradiction. Finally release any vertex of degree two owned by a
vertex of degree at least five.

Thus the numbers of owned vertices are as follows.

| Degree in $`A`$ | In $`L`$ | In $`R`$ |
| ---: | :---: | :---: |
| 2 | 1 | 1 |
| 3 | 2 | 2 |
| 4 | 0 or 1 | 1 or 2 |
| at least 5 | impossible | any number, all of degree 3 |

Each vertex of $`A`$ and the vertices it owns form a star. The
remaining singletons in $`B`$ have degree two. They and all vertices
owned by $`R`$ have all their neighbors in $`R`$.

### Multipliers on disjoint sets

As in [Theorem 21][ratios] take independent
$`z=(x+\mathrm i y)/\sqrt2`$ with $`x,y`$ independent standard
normals, and write $`r=|z|^2`$. Use $`X=\mathrm i x,Y=\mathrm i y`$
at vertices of $`B`$. On an edge $`ij`$ from $`A`$ to $`B`$ put

```math
I_{ij}=y_i X_j-x_i Y_j,\qquad
K_{ij}=r_i-r_j+I_{ij}=(z_i-z_j)(\bar z_i+\bar z_j).
```

We want the product of the $`K_{ij}`$ times a multiplier to have
nonzero expectation. We may use linear combinations of products
of $`r_i`$ and $`z_u\bar z_v`$ for distinct $`u,v`$, provided all
singletons and pairs in any one product are disjoint. Indeed in
the pairing with $`Q=\prod_{ij\in E}(z_i+z_j)`$ the first operation
applies $`1+z_i\partial_i`$ and the second applies $`z_v\partial_u`$
to $`Q`$. This follows by moving multiplication by $`z_u`$ across
the pairing as differentiation. The derivatives must hit distinct
edge forms and their replacements use distinct vertex slots. In
particular we may use

```math
I_{ij}=z_i\bar z_j-z_j\bar z_i,\qquad
C_{jk}=X_jX_k+Y_jY_k=-(z_j\bar z_k+z_k\bar z_j)
```

for $`i\in A`$ and $`j,k\in B`$ distinct.

Keep $`K_{ij}`$ intact if $`i`$ owns $`j`$. On all other edges
take parameters according to the part of $`A`$ containing $`i`$.

| Part | $`a`$ | $`b`$ | $`u`$ | $`v`$ |
| :--- | ---: | ---: | ---: | ---: |
| $`L`$ | 31/20 | −4/5 | 3/2 | 12/5 |
| $`R`$ | 21/10 | −9/5 | 13/10 | 14/5 |

Use four colors, taking the signs in order.

```math
F_{1,2}=r-a\pm ux,\qquad F_{3,4}=r-b\pm vy,
```

```math
H_{1,2}=r-b\mp(a-b)Y/u,\qquad
H_{3,4}=a-r\pm(a-b)X/v.
```

Directly,

```math
2(a-b)K_{ij}=\sum_{s=1}^4 F_s(i)H_s(j).
```

Expand by choosing a color on each such edge. We give a multiplier
on each star, independent of these choices, making the expectation
on the star strictly positive for **every** coloring. The expectation
of each expanded term then factors into positive numbers.

### Stars of small degree

For a singleton in $`B`$ use $`2-r`$. For a singleton in $`A`$
use $`23r-65`$. For an owned vertex give the types $`0,1,2,3,4`$
to the following possibilities for its other neighbors, in order.

```math
L,\quad R,\quad LL,\quad LR,\quad RR.
```

Write $`i`$ for the center, $`j,k`$ for the owned vertices in
nondecreasing order of type. In the tables $`*`$ means any allowed
type. For one owned vertex use the following coefficients in the
order $`1,r_i,r_j,r_i r_j,I_{ij}`$, omitting a final zero.

```text
part  degree  type    coefficients
L       2       *     -23 13 5 -3
L       4     0,1,2   -716 237 227 -76 -10
L       4       3     -167 55 60 -20
L       4       4     -15 5 6 -2
R       2       *     -30 18 8 -5
R       4       *     -85 34 32 -13
```

For two owned vertices concatenate the lists for $`h=0,1`$
in that order, where each list uses the basis

```math
r_i^h(1,r_k,r_j,r_j r_k),\quad
I_{ij}r_k^h,\quad I_{ik}r_j^h,\quad C_{jk}r_i^h.
```

Rows with eight entries use just the first four terms for each
$`h`$. Each $`s`$ independently stands for 0 or 1.

```text
part degree types  coefficients
L      3    ss,s2  -19 5 7 -2   21 -7 -6 2
L      3      s3   -44 19 8 -3   44 -17 -10 4
L      3      s4   -23 10 4 -2   27 -11 -7 3
L      3      22   -2242 603 603 -145 -72 -72 -53
                    1344 -416 -416 126 5 5 24
L      3      23   -1989 655 523 -158 -54 -100 -44
                    935 -325 -264 87 7 18 29
L      3      24   -1805 621 570 -193 -64 -45 -17
                    918 -333 -282 101 18 9 12
L      3      33   -3369 1132 1132 -349 -142 -142 -101
                    1411 -478 -478 149 19 19 68
L      3      34   -714 278 262 -102 -19 -10 -1
                    429 -165 -152 58 8 3 2
L      3      44   -69 30 30 -13   79 -32 -32 13
R      3      **   -206 85 85 -35   200 -80 -80 32
R      4      **   -1345 554 547 -225   516 -208 -206 83
```

Here is a finite check of the tables. Scale $`F_L,F_R,H_L,H_R`$
by $`20,10,240,140`$ respectively to have integer coefficients.
At a vertex in $`A`$ replace monomials with odd $`x`$ or $`y`$
exponent by zero and use

```math
\mathbb E r^t x^{2p}y^{2q}
=\frac{(t+p+q)!(2p)!(2q)!}{2^{p+q}p!q!(p+q)!}.
```

This follows by separating radius and angle. At a vertex in $`B`$
use the same formula with the sign $`(-1)^{p+q}`$ for $`X,Y`$.
The following loops give 8,469 values with minimum 21,280.

```text
for each allowed part, degree 2 to 4, m > 0 owned and sorted type list
    P = multiplier times the m intact K factors
    put degree - m copies of F of this part at the center
    at each owned vertex put the H factors indicated by its type
    for each choice of color multisets for identical factors at each vertex
        expand P times these scaled colored factors
        sum the coefficients times the products of the vertex moments
include the two singleton cases in the same way
```

### Centers of degree at least five

All colors here use the $`R`$ parameters. Insert $`1263-500r_j`$
at each owned vertex $`j`$. Write $`S`$ for this multiplier times
its two $`H`$ factors. Integrating there gives the linear form

```math
\mathbb E_j[K_{ij} S]=
r_i\mathbb E S-\mathbb E(r_j S)-x_i\mathbb E(Y_j S)+y_i\mathbb E(X_j S).
```

For the ten unordered pairs of colors, $`\mathbb E S>0`$. After
division by this number the form belongs to the convex hull of
the four $`F`$ and

```math
D_\pm=r+\tfrac14\pm\tfrac94 y.
```

To check, write the normalized form as $`r+c+kx+\ell y`$. Substitution
in the moment formula above gives, except for pairs 33 and 44,

```math
3|k|\le\tfrac95-c,\qquad
\tfrac{39}{28}|\ell|\le\tfrac{21}{10}+c.
```

These are exactly the conditions for the convex hull of the four
$`F`$. In the two exceptions $`k=0`$, $`1/4<c<9/5`$ and
$`|\ell|\le9/4`$, so adding the two $`D`$ suffices.

At the center we therefore need positive moments of all products of
$`d`$ of these six forms. Use the multiplier $`r-3`$ at degree five,
$`2r-7`$ at degrees six through thirteen, and one thereafter.
For $`5\le d\le31`$ use the [recurrence of Theorem 20](#the-moment-calculation)
with six variables $`s_1,\ldots,s_6`$ and all six forms scaled by
40. Put

```math
T=40\sum s_i,\qquad L=-84(s_1+s_2)+72(s_3+s_4)+10(s_5+s_6),
```

```math
Q=2(26s_1-26s_2)^2+2(56s_3-56s_4+45s_5-45s_6)^2.
```

The least coefficients multiplied by the factorials of their
exponents are as follows.

| Degrees | Polynomial | Minimum |
| :--- | :--- | ---: |
| 5 | $`W-3M`$ | 924647424 |
| 6–13 | $`2W-7M`$ | 438070935552 |
| 14–31 | $`M`$ | 103257840067498446013155917168640 |

For $`d\ge32`$ fix the angle. Each unscaled form becomes
$`f(r)=r+c+t\sqrt r`$, where $`(c,T)`$ with $`|t|\le T`$ is one of
$`(-21/10,2),(9/5,4),(1/4,16/5)`$. These forms are nonnegative
for $`r\ge13`$. On $`0\le r\le13`$ they satisfy

```math
f(r+20)\ge1.9|f(r)|.
```

Indeed for $`u=\sqrt r`$, the difference $`f(r+20)-1.9f(r)`$
is bounded below by the smaller of

```math
20-0.9(u^2+1.8)\pm4(\sqrt{u^2+20}-1.9u).
```

The plus expression is decreasing and the minus expression is
concave, and both are positive at both endpoints. For the sum
$`f(r+20)+1.9f(r)`$ use $`\sqrt{u^2+20}\le4.5+u^2/9`$.
The resulting lower bound

```math
20+2.9c+2.9u^2-T(4.5+u^2/9+1.9u)
```

is a quadratic with positive leading coefficient and negative
discriminant in all three cases.

Since $`1.9^{32}>(11/4)^{20}>\mathrm e^{20}`$, integration with
density $`\mathrm e^{-r}`$ on $`[20,33]`$ more than compensates
for any negative contribution on $`[0,13]`$. This proves positivity
at the remaining centers, finishing the proof. $`\square`$

### Why degree four needs another idea

The local calculation needs only the types and numbers of the edges
at each star. There is a limit to any such extension. Consider
pairing the two parts of a 4-regular bipartite graph by a perfect
matching and keeping the matched factors intact. One expansion for
the other edges, with a multiplier on each pair giving a strictly
positive moment for all choices of the six colors there, is
impossible.

Indeed the same calculation would work on two vertices joined by
four parallel edges, one of them in the matching. But the comparison
polynomial is $`(y_1-y_2)^4`$. It has no squarefree term, even though
the underlying single comparison is easy to satisfy. The sign
calculation would have to use some more information about how
the pairs are joined.

[cuts]: cut-criterion.md#a-cut-criterion-for-arbitrary-lists
[paired]: #adding-pairs-of-vertices
[split]: bipartite-gaps.md#separating-two-kinds-of-edge-gaps
[fixed-two]: #degree-two-on-the-fixed-side
[ratios]: #large-degree-ratios
[seven]: #degrees-at-most-three-against-degrees-at-least-seven
[part-three]: #one-part-of-maximum-degree-three
