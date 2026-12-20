# The Jones Unknot Conjecture

- [Introduction](#introduction)
- [Carmi and Cohen's proposed proof](#carmi-and-cohens-proposed-proof)
- [Flaw 1: The clasp move](#flaw-1-the-clasp-move)
- [Flaw 2: Failure of the degree bound](#flaw-2-failure-of-the-degree-bound)
- [The first nonzero coefficient](#the-first-nonzero-coefficient)
- [A writhe bound for four strands](#a-writhe-bound-for-four-strands)
- [Constraints on the folded braid](#constraints-on-the-folded-braid)
- [Alternating powers at writhe five](#alternating-powers-at-writhe-five)
- [Lifting the folded braid](#lifting-the-folded-braid)
- [Approximating the unknot](#approximating-the-unknot)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

The Jones polynomial [1] assigns to each oriented knot $`K \subset S^3`$ a
Laurent polynomial $`V_K(t) \in \mathbb Z[t,t^{-1}]`$. It is unchanged by
isotopy and takes the value $`1`$ on the unknot, a round circle.

**Jones Unknot Conjecture** [2]. If $`V_K(t)=1`$, then $`K`$ is the unknot.

The *span* of a Laurent polynomial is its largest exponent minus its smallest.
For a knot, the span is at most the minimum number $`c(K)`$ of crossings in
a diagram. Equality holds for alternating knots [3–5], which have a diagram
that alternates over and under. This proves the conjecture for them. Tuzun
and Sikora [14] verified it through $`24`$ crossings. Some nontrivial links
share the Jones polynomial of an unlink [10]. Reduced Khovanov homology,
a finer invariant, detects the unknot [11].

### Summary of findings

**The conjecture remains open.** This note examines Carmi and Cohen's proposed
proof [17], identifies two fatal flaws in their clasp-and-twist construction,
and gives several partial results.

- **Flaw 1 (wrong clasp move).** The argument in [17] needs a single crossing
  change, but the move drawn in [17, p. 46] flips the blue loop over—reversing
  its orientation and switching all four clasp crossings. On the trefoil
  (Figure 1), the drawn link has Jones value $`20`$ at $`t=-1`$, whereas the
  required link has value $`4`$.
- **Flaw 2 (false uniform degree bound).** Proposition 5.12(G2) of [17] claims
  a uniform bound on the degree in the Jones–Vassiliev expansion independent of
  the twist length $`L`$ (bound $`20`$ for the trefoil). In fact, the maximum
  degree is $`2L+11`$ for every odd $`L\ge5`$, attained uniquely in the
  all-positive state (already $`21>20`$ among the $`512`$ sign choices at
  $`L=5`$). More generally, the skein relation shows a uniform bound holds if
  and only if switching the original crossing already preserves $`V_K`$, making
  the strategy circular.
- **Novel shortcut for the final step.** If all four sign choices at two
  interlaced crossings gave $`V=1`$, the two-crossing skein relation yields a
  three-line contradiction without the machinery of [17, Theorem 6.8].
- **Novel sharp partial bound.** Adapting an argument of Ichihara and
  Kishimoto [19], we prove that whenever $`V_K\ne1`$, the first nonzero term of
  $`V_K(t)-1`$ at $`t=1`$ has order strictly less than $`\mathrm{span}\,V_K`$
  (and hence strictly less than $`c(K)`$, sharper than the $`3c(K)`$ threshold
  in [17]). The trefoil attains this bound; what remains open is whether every
  nontrivial knot satisfies $`V_K\ne1`$.
- **Four-strand braids.** If a four-braid closes to a knot with Jones
  polynomial $`1`$, its writhe (the sum of the crossing signs) has absolute
  value at most five. At writhe five, a signature argument and three exact
  evaluations exclude all six candidates from the numerical test in [16].
  We also give restrictions on the number and length of the powers in the
  associated three-braid, using a recent signature formula of Yanagida [25].
  Only two HOMFLY-PT polynomials remain possible up to mirroring. We give
  an exact criterion for a three-braid to be the fold of a four-braid
  knot with $`V_K(-1)=1`$.
- **Limits of finite tests.** Even among knots of braid index four, we
  can match any finite list of values and derivatives of the unknot's
  Jones polynomial at roots of unity. In the same examples, $`V_K`$ can
  be uniformly close to $`1`$ on the right semicircle while $`|V_K(2)|`$
  grows without bound.

## Carmi and Cohen's proposed proof

This section outlines the strategy of Carmi and Cohen [17]—and gives a short
skein-relation replacement for its final step—to pinpoint where their argument
breaks down.

Write $`x=t^{1/2}`$ and $`p=x-x^{-1}`$. At a crossing let $`+`$ and $`-`$
denote the two crossing signs and $`0`$ the *oriented smoothing*, which
reconnects the strands without crossing, respecting their directions.
The Jones skein relation [1] and its two-crossing version [17, (29)] are

```math
t^{-1}V_+-tV_-=pV_0,
```

```math
t^{-2}V_{++}-V_{+-}-V_{-+}+t^2 V_{--}=p^2 V_{00}. \qquad (1)
```

**A short proof of the final step (novel shortcut).** Choose two crossings
encountered in the order $`u,v,u,v`$ along the knot. Such a pair exists in any
nonempty minimal diagram [17, Lemma 6.4]. Smoothing $`u`$ splits the knot in
two, and smoothing $`v`$ joins the pieces back together, so the double
smoothing $`00`$ is again a knot.

If all four sign choices at $`u`$ and $`v`$ gave $`1`$, equation (1) would give
$`V_{00}=(x+x^{-1})^2`$ after canceling $`p^2`$. At $`t=1`$ this gives $`4`$,
yet every knot has value $`1`$ there. This gives an immediate shortcut to the
final contradiction in [17, Theorem 6.8]. The hard step is to pass from one
sign choice to all four.

**Carmi and Cohen's proposed bridge (where the proof fails).** To propagate
$`V=1`$ across crossing changes, the preprint [17] inserts a long twist with
clasps at each of the two crossings and claims a bound on the degree in $`p`$
independent of the twist length [17, Theorem 5.6 and Proposition 5.12]. With
more twists than this bound, the proof works down from the vanishing high
coefficients to propagate the value $`1`$. The next two sections use the skein
relation to test this construction directly and show why it fails.

## Flaw 1: The clasp move

Smooth one crossing of the positive trefoil. This leaves the gray Hopf
link in Figure 1. Add a blue loop with an odd number $`L`$ of twist crossings
between two *clasps*, each consisting of two crossings with a gray strand.
As in [17, Sections 2.2 and 5.1], vary the over and under choices at these
$`L+4`$ crossings while keeping the strands oriented as in (a).

![Three trefoil closures of the clasp construction](figure1.svg)

*Figure 1. The move drawn in [17, p. 46] starts at the all-positive
diagram (a) and ends at (b). Switching just the leftmost blue
self-crossing in (a) gives (c).*

At the upper left clasp crossing the blue loop goes over the gray strand
in (a) and (c), and under it in (b). All four clasp crossings have switched
in (b). Their signs agree with (c) only because the blue arrows have also
reversed. Thus the label on (b) specifies (c) in the original family.
We can distinguish the two links by the skein relation.

Let $`k`$ be the sum of the twist signs. Opposite neighbors cancel in pairs.
Smooth the upper crossing of each clasp. The two lower crossings become
removable curls, leaving an ordinary twist on oppositely directed strands.
Write $`P_k`$ for the Jones polynomial of this knot. One positive crossing
restores the trefoil, while a negative crossing gives the unknot. Thus

```math
P_1=t+t^3-t^4,\qquad P_{-1}=1.
```

For any odd $`k`$, mark one crossing and choose the remaining signs to sum
to $`k-1`$. Smoothing the marked crossing turns all the others into curls.
Thus $`t^{-1}P_k-tP_{k-2}`$ is independent of $`k`$. Subtract consecutive
relations and iterate to get

```math
P_k-P_{k-2}=t^{k-1}(P_1-P_{-1}) \qquad (k\text{ odd}). \qquad (2)
```

If either clasp has opposite signs, it cancels and the loop untwists
from the free end. Otherwise let $`a,b\in\{1,-1\}`$ be the signs of the two
clasps, each repeated twice. Apply (1) to the two upper crossings, holding
the lower signs fixed, and solve for the polynomial $`M_k^{a,b}`$ of this
link. Each of the other three terms has a canceling clasp. Thus

```math
M_k^{a,b}=R_{a,b}+ab\,t^{a+b}p^2 P_k, \qquad (3)
```

where $`R_{a,b}`$ is independent of $`k`$. For positive clasps, use
$`tp^2=(t-1)^2`$ in (2) and (3) to compare (a) and (c). We get

```math
M_3^{+,+}-M_1^{+,+}=t^3(t-1)^2(P_1-P_{-1}).
```

At $`t=-1`$ the difference is $`16`$. An independent
[bracket calculation](../../scripts/0005/check_clasps.py) gives $`20`$,
$`20`$ and $`4`$ for (a), (b) and (c), respectively.

**Structural circularity on any knot.** The same calculation works with any
exterior. For positive clasps the successive differences are
$`t^k(t-1)^2(P_1-P_{-1})`$. If $`P_1\ne P_{-1}`$, their highest exponents grow
without bound as $`k`$ increases. Conversely, if $`P_1=P_{-1}`$, (2) makes
$`P_k`$ constant, so (3) is independent of $`k`$ too. Since a bound on the
degree in $`p=x-x^{-1}`$ also bounds the exponents of $`x`$, the proposed
uniform bound is equivalent to the crossing-change equality the construction
seeks to prove.

## Flaw 2: Failure of the degree bound

We now give an explicit counterexample to [17, Proposition 5.12(G2)].
The preprint expands the Jones polynomial of a link uniquely as

```math
V=\sum_{q\ge0}(a_q+xb_q)p^q,\qquad f_q=(a_q,b_q),
```

using $`x^2=px+1`$ and $`x^{-1}=x-p`$ [17, Lemma 3.1]. Fix the exterior
of Figure 1. For the trefoil the threshold is $`3c(K)+11=20`$. For
$`q>20`$, (G2) asserts that if $`f_{q+1}`$ and $`f_{q+2}`$ vanish for all
$`2^{L+4}`$ sign choices, then $`f_q`$ vanishes in the all-positive state.

Take any odd $`L\ge5`$. The largest index with a nonzero coefficient among
all sign choices is $`q=2L+11`$, attained only in the all-positive state.

- In the normalized bracket sum [3], resolving $`n`$ crossings of a
  three-component link gives at most $`n+3`$ circles. Each crossing
  contributes at most two to the absolute $`x`$-exponent, and each circle
  after the first at most one, for a bound of $`3n+2`$. Canceling one clasp
  leaves at most four crossings, and canceling both leaves two. The
  corresponding factors in $`R_{a,b}`$ are $`t^{2a},t^{2b}`$ for one
  cancellation and $`-t^{2(a+b)}`$ for two. Thus the absolute exponents of
  $`x`$ in $`R_{a,b}`$ are at most $`\max(14+4,8+8)=18`$.
- By (2), for $`-L\le k\le L`$ the exponents of $`P_k`$ lie between
  $`1-L`$ and $`L+3`$. Only $`P_L`$ reaches the upper end, with coefficient
  $`-1`$. Thus the second term of (3) has $`x`$-exponents between
  $`-2L-4`$ and $`2L+12`$, reaching the upper end only for positive clasps
  and $`k=L`$.

For $`j>0`$, the leading term of $`x^j`$ in this expansion is $`xp^{j-1}`$,
while $`x^{-j}`$ has degree $`j`$. Thus the all-positive state has
$`f_{2L+11}=(0,-1)`$, proving the claim. Already $`L=5`$ gives $`q=21`$
with both higher coefficients zero for all $`2^9=512`$ choices. This
contradicts (G2), and no fixed increase in the threshold suffices.

## The first nonzero coefficient

Although [17] does not resolve the conjecture, we can prove a sharper
bound under the hypothesis $`V=V_K\ne1`$ (whereas [17,
Theorem 6.8] aimed for a nonzero term by order $`3c(K)`$ for every nontrivial
knot).

Let $`m`$ be the largest integer for which $`(t-1)^m`$ divides $`V-1`$.
Since $`t-1=xp`$, this is also the first positive index with $`f_m\ne0`$.
We adapt a power-series argument of Ichihara and Kishimoto [19, proof of
Theorem 1.1].

**Theorem.** We have $`2\le m<\mathrm{span}\,V\le c(K)`$. For $`m\ge3`$
the span is at least $`m+3`$, or at least $`m+6`$ if also $`V(-1)=1`$.

*Proof.* Every knot satisfies $`V(1)=1`$, $`V'(1)=0`$ and
$`V(e^{2\pi i/3})=1`$ [18, Sec. 2]. Hence $`m\ge2`$ and $`1-V`$ is divisible by

```math
F=(1-t)^m(1+t+t^2)=(1-t)^{m-1}(1-t^3).
```

If the exponent interval of $`V`$ contains zero, subtracting $`1`$ cannot
increase the span, so $`\mathrm{span}\,V\ge\deg F`$. Otherwise replace
$`t`$ by $`t^{-1}`$ if necessary so the least exponent $`r`$ is positive.
Then $`H=(1-V)/F`$ is a polynomial agreeing with $`1/F`$ through degree
$`r-1`$. Every coefficient of $`1/F`$ is positive by the second expression
for $`F`$. Thus $`\deg H\ge r-1`$, giving

```math
\mathrm{span}\,V=\deg F+\deg H-r\ge\deg F-1=m+1.
```

If $`m\ge3`$, then $`V(i)=\pm1`$ [18, Sec. 2] must equal $`1`$ since
$`(1-i)^3`$ divides $`1-V(i)`$ in $`\mathbb Z[i]`$ but does not divide
$`2`$. Including the extra factor $`1+t^2`$ in $`F`$ improves the bound by
two. The reciprocal still has positive coefficients, since it is now

```math
\frac{1+t}{(1-t)^{m-2}(1-t^3)(1-t^4)}.
```

If also $`V(-1)=1`$, then $`V(e^{\pi i/3})=1`$ by [19, Lemma 2.1]. The new
factors $`(1+t)(1-t+t^2)=1+t^3`$ replace $`1-t^3`$ by $`1-t^6`$ in the
denominator above, improving the bound by another three. $`\square`$

For the trefoil $`1-V=(1-t)(1-t^3)`$, so $`m=2`$ and the span is $`3`$.

## A writhe bound for four strands

Close a braid by joining corresponding top and bottom endpoints. Write
$`\sigma_i`$ for a positive crossing of strands $`i,i+1`$. The *writhe*
$`w`$ is the sum of the crossing signs. For a four-braid closing to a knot,
$`w`$ is odd since the strands are permuted by a four-cycle.

**Theorem.** If the closure of a four-braid has one component and Jones
polynomial $`1`$, then $`|w|\le5`$.

Korzun, Lanina and Sleptsov [16, Sec. 4.3] tested unitarity numerically for
a collection of braids. We choose a single evaluation point depending on
$`w`$ and use both matrix sizes in the Jones trace. The proof applies to
arbitrary word lengths.

### The two traces

Take $`x=e^{i\theta}`$, $`t=x^2`$ and $`0<\theta<\pi/4`$. Put

```math
d=x+x^{-1},\qquad g=d^2-1,\qquad f=d^4-3d^2+1.
```

Let $`A`$ be the three-dimensional reduced Burau matrix of the braid.
*Fold* the braid onto three strands by replacing $`\sigma_3`$ by
$`\sigma_1`$, including inverses. Let $`B`$ be the two-dimensional reduced
Burau matrix of this folded braid. In our convention the Jones trace
formula [16, Secs. 2.3–2.4] reads

```math
d V_K(t)=x^w(f+g\operatorname{tr} A+\operatorname{tr} B). \qquad (4)
```

Here is a way to check the normalization and unitarity. For $`A`$, take
three vectors with Gram matrix having diagonal $`d`$, adjacent entries
$`1`$ and other entries zero. This is positive definite since
$`d>\sqrt2`$. For $`B`$, use just two vectors and repeat the first as the
third. In each space put $`E_j=v_jv_j^*`$, where $`*`$ denotes conjugate
transpose. The generator acts by $`I-xE_j`$, with eigenvalue $`-t`$ along
$`v_j`$ and $`1`$ on its orthogonal complement. Thus both matrices are
unitary with determinant $`(-t)^w`$. For computations write
$`A_j=A(\sigma_j)`$. In a rescaled basis these are identity matrices
with row $`j`$ replaced, respectively, by

```math
(-t,1,0),\qquad(t,-t,1),\qquad(0,t,-t).
```

In the bracket expansion [3], $`E_j`$ joins the two adjacent strands at
both ends. Use loop value $`d`$ and multiply the normalized closure by
$`d`$ to count every circle. The change from loop value $`-d`$ changes
the sign of each joining and contributes the overall sign $`(-1)^3`$,
which cancels $`(-1)^w`$. This gives the factor $`x^w`$ in (4). The
remaining weighted trace counts the circles directly. On the identity it
is $`f+3g+2=d^4`$, with the one-dimensional summand sending every
$`E_j`$ to zero. On the other crossingless diagrams we get

| Product | Weighted trace |
| :------ | :------------- |
| One generator $`E_j`$ | $`d^3`$ |
| Two distinct generators | $`d^2`$ |
| Three distinct generators | $`d`$ |
| $`E_2 E_1 E_3 E_2`$ | $`d^2`$ |

These products and the identity exhaust the fourteen pairings, using
$`E_1E_3=E_3E_1`$. Each entry follows by multiplying the rank-one matrices.

### The discriminant

For a unitary matrix of size three with trace $`z`$, determinant $`u`$ and
eigenvalues $`a,b,c`$, the characteristic polynomial is
$`X^3-zX^2+u\bar z X-u`$. Its discriminant divided by $`u^2`$ is

```math
D(z,u)=|z|^4-8\operatorname{Re}(\bar u z^3)+18|z|^2-27
      =-|(a-b)(b-c)(c-a)|^2\le0. \qquad (5)
```

Indeed $`\overline{a-b}=-(a-b)/(ab)`$, and likewise for the other pairs.

*Proof of the theorem.* Mirror the braid if necessary and suppose
$`w\ge7`$. Choose $`\theta=2\pi/(3w)`$. Scale both matrices by $`x^{-w}`$.
Their new determinants are $`u=-x^{-w}=e^{i\pi/3}`$ and $`-1`$. Write
their new traces as $`z=X+iY`$ and $`im`$, respectively. In dimension two
the eigenvalues have the form $`r,-\bar r`$, so $`m`$ is real and
$`|m|\le2`$.

If $`V_K=1`$, (4) gives $`gz+im=du^2+fu`$. Taking real and imaginary
parts gives

```math
X=\frac{f-d}{2g},\qquad
Y\ge\frac{\sqrt3(f+d)-4}{2g}.
```

Now $`\theta<3/10`$, so $`1.91\le 2-\theta^2\le d\le2`$. Both right
sides increase with $`d`$, as is clear on using
$`(f\pm d)/g=d^2-2\pm1/(d\pm1)`$. Substitution gives
$`0.27\le X\le0.5`$ and $`Y\ge0.969`$.

On this rectangle $`D`$ increases in both coordinates. Indeed, putting
$`R=X^2+Y^2`$, the two derivatives are

```math
D_X=4XR+12(Y-\sqrt3 X)^2+12X(3-4X),
```

```math
D_Y=4YR+24XY+12\sqrt3(Y^2-X^2)+36Y.
```

But already $`D(0.27+0.969i,u)>0.03`$ using $`\sqrt3>1.732`$. This
contradicts (5). $`\square`$

### Only two possible HOMFLY-PT polynomials

This reduces the infinite family in [16, Theorem 3.2] to a single
nonconstant possibility up to mirroring. Use the HOMFLY-PT polynomial
$`P_K(v,z)`$ with unknot value one and skein relation
$`v^{-1}P_+-vP_-=zP_0`$. For $`w>0`$ and $`V_K=1`$ we have

```math
P_K(v,x-x^{-1})=
\begin{cases}
1 & w=1,3,\\[2pt]
1-\displaystyle\prod_{j\in\{-2,-1,1,2\}}(v^2-t^j) & w=5.
\end{cases}
```

Indeed, for a knot $`P_K`$ is even in both variables. Regard
$`P_K(v,x-x^{-1})-1`$ as a Laurent polynomial in $`v^2`$ over
$`\mathbb Q(x)`$. It vanishes at $`t^{\pm 2}`$ by the Jones specialization
and at $`t^{\pm 1}`$ by the skein relation. For the latter two values,
$`v=x`$ or $`x^{-1}`$ gives value one on knots and respectively $`-1`$
or $`1`$ on two-component links, with the same factor per extra component.

The Morton–Franks–Williams bounds [26] restrict the powers of $`v`$ in
$`P_K`$ to the interval $`[w-3,w+3]`$. For $`w=1,3`$, the difference
therefore has span at most three in $`v^2`$, so four roots force it to
vanish. For $`w=5`$ it has degree at most four and constant term $`-1`$,
giving the stated product.

## Constraints on the folded braid

A four-braid has many more degrees of freedom than the trace in (4).
There is one case where the trace recovers enough of the braid to
recognize the unknot. At writhe five we can instead put a lower bound on
the size of the folded trace.

### A case of unknot detection

**Proposition.** Suppose the folded braid is conjugate to an odd power of
the half twist $`\sigma_1\sigma_2\sigma_1`$. If $`V_K=1`$, then $`K`$ is
the unknot.

*Proof.* Folding preserves writhe. By the theorem and mirroring we have
$`w=3`$. The half twist has trace zero in dimension two, so (4) gives
$`\operatorname{tr}A=-t`$. Since $`\det A=-t^3`$, the characteristic
polynomial in (5) is $`(X+t)(X^2+t^2)`$. Hence $`A^4=t^4 I`$. This holds
on an arc of the unit circle and thus as a Laurent polynomial identity.

The standard braid $`\delta=\sigma_1\sigma_2\sigma_3`$ has the same
fourth power in the representation. By the faithfulness theorem of
Bharathram, Birman and Brendle [20], the original braid and $`\delta`$
have equal fourth powers in the braid group. They are conjugate by
González-Meneses [21]. The closure of $`\delta`$ is the unknot. $`\square`$

### The signature

Suppose now that $`w=5`$ and $`V_K=1`$. We first show that the signature
$`\sigma(K)`$, the signature of a symmetrized Seifert matrix, is zero.

Let $`a=\operatorname{tr} A`$ and $`b=\operatorname{tr} B`$. Since
$`b=-t^5\bar b`$, combining (4) with its complex conjugate eliminates
$`b`$. The reduced Burau formula [16, (2.4)] then gives the symmetric
Alexander polynomial

```math
\Delta_K(t)=\frac{1-a-t^5\bar a+t^5}{t(1+t+t^2+t^3)}
 =1-(2-t-t^{-1})(2-t^2-t^{-2}).
```

In particular $`\Delta_K(-1)=1`$, so the symmetrized Seifert matrix is
even and unimodular. Its signature is divisible by eight [22]. On the
other hand $`|\sigma(K)|\le\mathrm{span}\,\Delta_K=6`$. To see this,
for a Seifert matrix $`S`$ follow the Hermitian form
$`(1-t)S+(1-\bar t)S^T`$ along the upper unit semicircle from $`1`$ to
$`-1`$. Its signature starts at zero since $`S-S^T`$ is nonsingular and
skew-symmetric. Away from $`1`$ the signature can change only at roots of
$`\Delta_K`$, by at most twice the multiplicity. At most three roots lie
on the open upper semicircle by conjugation. Thus $`\sigma(K)=0`$.

The closure of the folded braid has signature within one of $`\sigma(K)`$.
Here we use the checkerboard argument of Feller [23, Sec. 3]. Color the
unbounded region white. The Goeritz matrix is the signed Laplacian of
the white regions joined across crossings, with the unbounded region
deleted. Folding identifies the innermost region with the unbounded one,
so it deletes one more row and column. The correction to the matrix
signature is the same signed count of outer generators before and after
folding. This argument allows negative letters too, since switching a
crossing reverses the corresponding signs on both sides. Interlacing gives
the claimed bound.

### An exact test at writhe five

**Theorem.** At writhe five, $`V_K=1`$ implies $`|b(-1)|\ge184`$.

*Proof.* Put $`F=(\sigma_1\sigma_2)^3`$, $`L=\sigma_1`$ and
$`R=\sigma_2^{-1}`$. By the three-braid normal forms in [24, Sec. 2],
the folded braid is conjugate to $`F^k W`$ for a word $`W`$ in $`L,R`$.
The periodic forms have writhe divisible by two or three, so are absent.
If the letter counts are $`p,q`$ then $`6k+p-q=5`$.

For $`p,q>0`$, Erle's signature formula [24, Theorem 2.6] gives
$`q-p-4k=2k-5`$, so $`k=2`$ or $`3`$. For a single letter type the
signature is still $`2k-5`$ for odd $`k`$, and for even $`k`$ one adds
$`\operatorname{sgn}(5-6k)`$. Only $`F^3R^{13}`$ survives in this case.

In the reduced Burau representation $`F`$ acts by $`t^3 I`$. At
$`t=-1`$ the matrices of $`L,R`$ are

```math
\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
\begin{pmatrix}1&0\\1&1\end{pmatrix}.
```

Thus $`|b(-1)|`$ is the trace of the product for $`W`$. It is at least
$`2+pq`$, since expanding each factor as identity plus a matrix unit gives
a contribution of one for every mixed pair. This makes the search up to
trace $`184`$ finite.

For each word, evaluate $`b`$ and use (4) to predict
$`a=(t^{-2}+t^{-3}-f-b)/g`$. Discard the word if $`D(a,-t^5)>0`$.
The [exact calculation](../../scripts/0005/check_four_braids.py) counts
words up to cyclic rotation. The columns give the numbers left after
successive tests at $`s=t+t^{-1}`$.

| $`k`$ | Initial | $`s=4/3`$ | $`s=1/2`$ | $`s=12/7`$ |
| :---- | ------: | --------: | --------: | ---------: |
| 2     |      78 |        10 |         6 |          2 |
| 3     |      41 |         6 |         5 |          0 |

All arithmetic uses rational pairs $`r+vt`$ with $`t^2=st-1`$. The two
survivors are $`L^2RLR^7LR^3`$ and $`L^2R^3LR^7LR`$. Both give trace
$`184`$, proving the bound. $`\square`$

The six words listed after (4.31) of [16] have traces at $`-1`$ equal to
$`-122,22,28,-26,-8,-8`$ in order. This excludes even other folded braids
with those same traces.

## Alternating powers at writhe five

Write a mixed folded word, up to cyclic rotation, as

```math
F^k W=F^k L^{a_1}R^{b_1}\cdots L^{a_j}R^{b_j},
\qquad a_i,b_i>0.
```

The trace bound leaves infinitely many words. We can exclude two infinite
families by using different parts of the unit circle.

**Theorem.** Under the same hypotheses, $`j\ge3`$. If $`k=3`$, at least
one exponent in $`W`$ is at least $`21`$.

### A short interval

Keep $`t=e^{2i\theta}`$, and put $`\phi=\pi/2-\theta`$,
$`r=2\cos\phi`$ and $`im=x^{-5} b`$. We first need the inequality

```math
m>1\quad\text{if}\quad
4\pi/11\le\phi\le3\pi/8. \qquad (6)
```

It follows from (5) by a polynomial sign check. On this interval
$`3/4\le r\le6/7`$. As before, $`u=-x^{-5}`$ and
$`gz=du^2+fu-im`$. For easy replication, write

```math
d^2=4-r^2,\qquad U_0=r^4-3r^2+1,\qquad V_0=r^5-5r^3+5r.
```

Then $`2x^5=dU_0+iV_0`$, and $`P=(2g)^4D(z,u)`$ is a polynomial in
$`r,m`$ of degrees at most $`44,4`$. Substitute
$`r=(3/4+6s/7)/(1+s)`$ and $`m=1-h`$. All $`225`$ coefficients of
$`(1+s)^{44}P`$ in $`s,h`$ are positive. The
[verification](../../scripts/0005/check_folded_powers.py) uses exact
interpolation on $`0\le s\le44`$, $`0\le h\le4`$ at integers. Thus
$`m\le1`$ would give $`D>0`$, including at the upper endpoint by the
leading coefficients.

### Excluding one or two pairs of powers

Multiply the Burau matrices of $`L,R`$ by $`i/x,-ix`$, respectively, to
obtain determinant-one matrices $`U,V`$. Then

```math
\operatorname{tr}U=\operatorname{tr}V=r,\qquad
\operatorname{tr}(UV)=r^2-1,\qquad
m=(-1)^{k+1}\operatorname{tr} W(U,V).
```

Suppose $`W=L^aR^bL^cR^e`$, allowing zero exponents for one pair. Write
$`p=a+c`$, $`q=b+e`$, $`N=p+q`$, $`C_n=\cos(n\phi)`$,
$`A_0=1/(2\sin^2\phi)`$, $`B_0=2-A_0`$. Then

```math
(-1)^{k+1}m=B_0 C_N + A_0 C_{q-p}
 -A_0 B_0(C_{a-c}-C_p)(C_{b-e}-C_q). \qquad (7)
```

This follows by substituting
$`U^n=C_n I+\sin(n\phi)(U-C_1 I)/\sin\phi`$ and likewise for $`V`$.
Equivalently, both sides obey the same second-order recurrence in each
exponent, so it suffices to check exponents zero and one.

- If $`k=2`$, then $`q-p=7`$. If $`N\phi`$ is a multiple of $`2\pi`$,
  then $`C_p=C_q`$ with absolute value $`H=|\cos(7\phi/2)|`$. Bounding
  the product in (7) by $`(1+H)^2`$ gives
  $`m\le2-(B_0-A_0 H)^2\le1`$, since $`H\le-C_2`$ throughout (6).
  Hence the interval in (6) contains no $`2\pi l/N`$ for integer $`l`$.
  In particular $`N<176`$.
- If $`k=3`$, then $`q-p=13`$. If any exponent $`n`$ has
  $`n\phi\in\pi\mathbb Z`$, one factor in the product vanishes, giving
  $`m\le B_0+A_0 C_{13}\le1`$, since $`C_{13}\le C_2`$ throughout (6).
  This excludes a single pair. Every exponent in two pairs must be below
  $`88`$.

For the two cosine comparisons, at $`\phi=4\pi/11`$ equality holds.
From there $`|\cos(7\phi/2)|`$ decreases while $`-C_2`$ increases, and
$`2\phi\le13\phi-4\pi\le\pi`$.

The same script checks the finite remainder. Swapping $`a,c`$ or $`b,e`$
does not affect (7). After the exclusions above there are $`11\,271`$
and $`4\,091`$ cases for $`k=2,3`$, respectively. Every one violates
(5) at one or more of the following rational values of $`r`$.

```math
3/4,\quad 6/7,\quad 2/3,\quad 1,\quad 6/5,\quad
9/10,\quad 13/10,\quad 4/5,\quad 1/2.
```

### A signature jump

For the second assertion we use Yanagida's formula for jumps of the
Levine–Tristram signature [25, Theorem B]. This is the signature of the
Hermitian form used above as $`t`$ traverses the upper semicircle.

Here $`\Delta_K=1-d^2(4-d^2)^2`$. Its two simple roots on this arc
correspond to the two positive roots of $`d^3-4d+1=0`$. Both have
$`t^4\ne1`$. Up to a positive factor and a diagonal change of basis,
$`-i\Omega`$ in [25, (4.4)] is our tridiagonal Gram matrix $`G`$.
For a simple eigenvalue $`e^{i\psi}`$ of $`A`$ passing through $`1`$,
with eigenvector $`v`$, the half-jump thus has sign

```math
-\operatorname{sgn}(\psi')\operatorname{sgn}(v^*Gv).
```

Indeed the jump form in [25] is $`v^*\Omega A'v`$. Differentiating the
eigenvector equation cancels the terms in $`v'`$ since $`A`$ preserves
$`\Omega`$. Derivatives here use increasing $`\theta`$.

At the first root $`G`$ is positive definite. At $`\theta=0`$ the
eigenvalues are $`i,-1,-i`$ since the braid permutes the strands in a
four-cycle. Until the first root, the eigenangles in $`(0,2\pi)`$ sum to
$`3\pi+10\theta`$ by the determinant. The root occurs after
$`\theta=\pi/10`$ and before $`\pi/4`$. Thus the sum exceeds $`4\pi`$
when one angle reaches an endpoint. It must reach $`2\pi`$ from below,
and simplicity gives $`\psi'>0`$. The jump is negative. Since the
ordinary signature is zero, the second jump must be positive.

**Claim.** At the second root, $`m<2`$. Put $`E=ix^5`$. One eigenvalue
is $`1`$. The others have product $`E^2`$, so write their sum as $`E h`$.
By (4),

```math
gh+m=(f+g)\sin(5\theta)-d\sin(10\theta).
```

Here $`0.254<d<0.255`$, by substitution in the cubic. Thus
$`0.127<\phi<0.128`$. Both sines are positive and $`f+g=d^2(d^2-2)<0`$.
If $`m\ge2`$, then $`-1<g<0`$ gives $`h>2`$. The other two eigenvalues
are then $`E`$ times distinct positive reciprocal numbers. Their eigenvectors
are isotropic for $`G`$ and span a plane of signature $`(1,1)`$. Since
$`G`$ has signature $`(2,1)`$, the eigenline at $`1`$ is positive.

Differentiate $`\det(I-A)=x^5d(d^2-2)\Delta_K`$ at this root. Canceling
$`x^5`$ gives

```math
\psi'(2\operatorname{Re}E-h)=d(d^2-2)\Delta_K'.
```

Both the parenthesis and the right side are negative, so $`\psi'>0`$.
This would give another negative jump, proving the claim.

### A long power is necessary

Suppose $`k=3`$, so $`m=\operatorname{tr}W(U,V)`$. Evaluate at the
second root. The trace of a word in two determinant-one matrices depends
only on the three traces above, by Cayley–Hamilton. We can therefore use
the following real matrices, which have those traces. Choose $`h>1`$
with $`h+h^{-1}=1/\sin\phi`$ and put

```math
J=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
U=\begin{pmatrix}\cos\phi&h\sin\phi\\-\sin\phi/h&\cos\phi\end{pmatrix},
\qquad V=JUJ.
```

Each pair $`U^aV^b`$ is $`(U^aJ)(U^bJ)`$. For $`1\le n\le20`$,
$`U^nJ`$ takes the cone of positive first coordinate and slope in
$`[-1/2,9/4]`$ strictly inside itself. Indeed, writing $`c=\cot(n\phi)`$,
the new slope of a vector of slope $`s`$ is

```math
\frac{c-s/h}{h+cs}.
```

Here $`h>7.7`$ and $`-1.6<c<8`$, since $`0.127<\phi<0.128`$ and
$`\pi-20\phi>0.58`$. These bounds give positive denominator and new
slope strictly between $`-1/2`$ and $`9/4`$.

If every exponent were at most $`20`$, the product would have strictly
positive entries in the basis of the two boundary rays. Its determinant
is one, so its diagonal entries have product greater than one and its
trace exceeds two. This contradicts the claim. $`\square`$

### What remains

Both trace-$`184`$ words have three pairs of powers and $`k=2`$. They
pass (5) on the **entire** unitary arc. For each word the script above
computes $`-(2g)^4D`$ as a degree-$`30`$ polynomial in $`r^2`$.
Substituting $`r^2=2s/(1+s)`$ and clearing $`(1+s)^{30}`$ gives all
positive coefficients.

This leaves a realization problem. The traces in (4) have to come from
the **same four-braid**. We have neither constructed such a braid at
writhe five nor excluded one. The other folds at absolute writhe one and
three and the general case of higher braid index also remain open.

## Lifting the folded braid

One can solve the realization problem exactly at $`t=-1`$. Fix a
three-braid of odd writhe $`w`$. By a *lift* we mean a four-braid
folding to it. Write $`B=B(-1)`$ for its two-dimensional matrix, and put

```math
D=2-\operatorname{tr}B,\quad
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad
Q(u)=u B J u^T,\quad \eta=(-1)^{(w-3)/2}.
```

**Theorem.** There is a lift closing to a knot with $`V_K(-1)=1`$ if and
only if some integral row $`u=(x,y)`$ satisfies

```math
Q(u)\equiv\eta-D\pmod{2D}. \qquad (8)
```

For $`D=0`$ read the congruence as equality.

*Proof.* Use the basis $`e_1,e_2,e_1+e_3`$ and set $`s=t+1`$. Write
$`e=(1,1)^T`$. The last column to first order and the other columns to
constant order take the form

```math
A=
\begin{pmatrix}
 B+O(s)&s((I-B)e-2BJ u^T)+O(s^2)\\[2pt]
 u+O(s)&1-s(2z+ue)+O(s^2)
\end{pmatrix}.
```

Indeed the three generators give $`(u,z)=(0,0),(0,0),((0,-1),1)`$
from the rows above. Multiplication gives the rule

```math
(B,u,z)(C,v,h)=(BC,uC+v,z+h+uC J v^T).
```

It follows that $`z`$ is odd exactly when $`u\ne0`$ modulo two. Over
$`\mathbb F_2`$ the indicator of a nonzero row is $`x+y+xy`$, which is
invariant under invertible matrices and has polar form $`J`$.

Conversely, all such pairs occur. Lifting with only the first two
generators gives $`(u,z)=(0,0)`$. Append braids that fold to the identity.
The braid $`\sigma_1^{-1}\sigma_3`$ gives $`u=(0,-1)`$, and conjugation by
a half twist gives the other coordinate up to sign. Their commutator
changes $`z`$ by two up to sign while fixing $`u`$.

Expanding the block determinant gives

```math
\det(I-A)=2s(Dz+Q(u))+O(s^2)
```

since $`\operatorname{adj}(I-B)B=B-I`$. For a knot this coefficient
is $`2\eta V_K(-1)`$. Indeed, the Burau formula gives
$`\det(I-A)=t^{(w-3)/2}(1+t)(1+t^2)\Delta_K`$, and the symmetric
Alexander and Jones polynomials agree at $`-1`$ by their skein relations.

The matrix $`B`$ modulo two is a transposition in
$`\mathrm{SL}_2(\mathbb F_2)\cong S_3`$ by odd writhe. Thus $`D`$ is
even. If $`Dz+Q(u)=\eta`$, then $`uB,u`$ are independent modulo two.
In particular $`u`$ is nonzero, so $`z`$ is odd. Also $`A(-1)^2`$ is
nonidentity modulo two by its bottom row. The matrices at $`-1`$ modulo
two are the same as at $`1`$, where they represent permutations.
Thus the braid permutation has order greater than two and, being odd,
is a four-cycle. Hence the equation gives a knot. Solving it for an odd
$`z`$ gives exactly (8). $`\square`$

### Examples

The two trace-$`184`$ words satisfy (8) with $`u=(5,-3),(3,3)`$,
respectively. The [explicit lifts](../../scripts/0005/check_lifts.py)
given by the proof have $`V_K(-1)=1`$ and $`V_K(4)\equiv70,8\pmod{101}`$,
respectively. Other lifts of these words remain possible.

For $`F^2 LR^4L^2RL^2R^7`$ the coefficient check above verifies (5)
on the whole arc, using $`(1+s)^{54}`$ to clear denominators. Yet

```math
B=\begin{pmatrix}317&43\\258&35\end{pmatrix},
\qquad D=-350,\qquad Q(u)\equiv2(x+3y)^2\pmod5.
```

This cannot equal $`-1`$ modulo five. Thus the lift condition detects an
obstruction invisible to the unitary trace test.

More generally, a mixed word $`W`$ cannot be a proper power. Otherwise
$`W=H^n`$ with $`n>1`$ odd by writhe. Let $`C`$ be the matrix of $`H`$
at $`-1`$, so $`\operatorname{tr} C>2`$. Put $`E=(-1)^k C`$, so that
$`B=E^n`$. Writing $`n=2j+1`$, the matrix

```math
E^{-j}+\cdots+I+\cdots+E^j
=\left(1+\sum_{i=1}^j\operatorname{tr}(E^i)\right)I
```

is an integer scalar of absolute value greater than one, since the
absolute traces grow by a factor greater than two at every step.
Multiplying by $`E^j(E-I)`$ gives $`B-I`$, so this scalar divides
both $`D`$ and every $`Q(u)`$. That contradicts (8).

## Approximating the unknot

How much can one infer from finitely many Taylor coefficients? Stanford
[27] uses braid commutators to match finite type invariants through any
given order. Kalfagianni [28, Theorem 1.2] matches colored Jones values at
prescribed roots of unity. Here we combine commutators with a theorem of
Thom [29] about words in unitary matrices.

**Theorem.** Fix finitely many roots of unity, an integer $`r\ge1`$ and
$`\epsilon>0`$. There are knots of braid index exactly four for which
$`V_K-1`$ vanishes to order at least $`r`$ at each prescribed root and

```math
\max_{|t|=1,\ \operatorname{Re}t\ge0}|V_K(t)-1|<\epsilon.
```

Among these knots $`|V_K(2)|`$ is unbounded. They can all be chosen with
writhe three and fold a half twist, the case of unknot detection above.

### Matching the derivatives

Include $`1,-1`$ among the roots and increase $`r`$ to at least four.
Let $`M`$ run through even multiples of the orders of all $`-\zeta`$ for
the prescribed roots $`\zeta`$. Put

```math
X=(\sigma_1\sigma_3^{-1})^M,\qquad Y=\sigma_2 X\sigma_2^{-1}.
```

Both braids fix the strands individually, have writhe zero and fold to
the identity.

At each $`\zeta\ne-1`$, the generators are diagonalizable with eigenvalues
$`1,-\zeta`$, so $`A(X)=A(Y)=I`$. At $`-1`$ we have
$`A(X)=I+M(e_1+e_3)e_2^T`$. Since $`A_2`$ fixes $`e_1+e_3`$, the two
matrices commute there. Thus every commutator specializes to $`I`$ at
all the roots. Further commutators double the guaranteed order of
vanishing at each step, by

```math
[G,H]-I=(GH-HG)G^{-1}H^{-1}.
```

Work first in the abstract free group on $`X,Y`$. Start with the free
pair $`XYX^{-1},X^2YX^{-2}`$ and repeatedly replace a pair $`P,Q`$ by
$`[P,Q],P[P,Q]P^{-1}`$. Each new pair is free, since the conjugates
$`P^j Q P^{-j}`$ freely generate by word reduction, and the new pair
consists of quotients of consecutive conjugates. After enough steps every
word $`\gamma`$ in the pair satisfies $`A(\gamma)=I+O((t-\zeta)^{r+1})`$
at every root. Every nonempty reduced word in the pair starts with a
positive power of $`X`$ and ends with a negative power when reduced in
$`X,Y`$.

### Uniform approximation

By Thom [29, Corollary 1.2], choose a nontrivial word in this last pair
whose value on **any** two unitary matrices of size three differs from
$`I`$ by less than $`\epsilon/5`$ in operator norm. Use the same word
$`\gamma`$ for all $`M`$. Close $`\gamma\delta`$ to get a knot $`K`$.
Subtract (4) for the unknot $`\widehat\delta`$. The folded terms cancel,
giving

```math
V_K-1=\frac{t(t^2+t+1)}{t+1}
\operatorname{tr}\big((A(\gamma)-I)A(\delta)\big).
```

The extra order covers the pole at $`-1`$. On the open right semicircle
the prefactor has modulus $`g/d\le3/2`$. In the unitary basis the trace
has modulus at most $`3\epsilon/5`$. The bound extends to the endpoints
by continuity.

### Distinguishing the knots

Now set $`t=2`$ and $`T=A_2`$. For each nonzero integer $`a`$, as
$`M\to\infty`$,

```math
2^{-M|a|}A(X^a)\longrightarrow
\begin{cases}
e_1\ell_1 & a>0,\\[2pt]
e_3\ell_3 & a<0,
\end{cases}
\qquad
\ell_1=(1,-1/3,0),\quad \ell_3=(0,-2/3,1).
```

These are the two extreme eigenprojections of $`A_1 A_3^{-1}`$, with
eigenvalues $`-2,-1/2`$. For $`Y`$ conjugate by $`T`$. In the reduced
word, successive powers alternate between $`X`$ and $`Y`$. Every
intermediate scalar $`\ell_i T^{\pm1}e_j`$ is nonzero for
$`i,j\in\{1,3\}`$. The trace closes the product with the scalar
$`\ell_3 A(\delta)e_1=-4/3`$ by the signs of the first and last powers.
Thus if $`N`$ is the reduced word length in $`X,Y`$, then
$`2^{-MN}\operatorname{tr}A(\gamma\delta)`$ tends to a nonzero limit.
This proves the assertion about $`V_K(2)`$.

Finally the *braid index* is the fewest strands needed to present the
knot. A knot of index at most three has a three-braid presentation, by
adding strands if needed. For its even writhe $`w`$ the analogue of (4)
is $`V_K=x^w(t+t^{-1}+\operatorname{tr}B)`$. Here
$`x^{-w}\operatorname{tr}B`$ is real near $`\theta=0`$ by unitarity and
determinant one after scaling. Taking imaginary parts of $`x^{-2w}V_K`$
and using $`V_K=1+O(\theta^4)`$ gives

```math
2\sin(w\theta)(\cos(2\theta)-\cos(w\theta))=O(\theta^4).
```

Thus $`w(w^2-4)=0`$. Since $`V_K(-1)=1`$, the trace at $`-1`$ is
$`2+(-1)^{w/2}`$. For $`w=0`$, trace three forces $`LR`$ in the normal
forms of [24] by the bound $`2+pq`$. For $`w=\pm2`$, trace one forces
the periodic form $`(\sigma_1\sigma_2)^{\pm1}`$. All these close to the
unknot, whereas $`|V_K(2)|>1`$ for large $`M`$. $`\square`$

## References

1. Vaughan F. R. Jones, "A polynomial invariant for knots via von Neumann
   algebras," *Bulletin of the American Mathematical Society* **12**(1) (1985),
   103–111.
2. Vaughan F. R. Jones, "Ten problems," in *Mathematics: Frontiers and
   Perspectives*, American Mathematical Society, Providence, 2000, 79–91.
3. Louis H. Kauffman, "State models and the Jones polynomial," *Topology*
   **26**(3) (1987), 395–407.
4. Kunio Murasugi, "Jones polynomials and classical conjectures in knot theory,"
   *Topology* **26**(2) (1987), 187–194.
5. Morwen B. Thistlethwaite, "A spanning tree expansion of the Jones
   polynomial," *Topology* **26**(3) (1987), 297–309.
6. Oliver T. Dasbach and Stefan Hougardy, "Does the Jones polynomial detect
   unknottedness?," *Experimental Mathematics* **6**(1) (1997), 51–56.
7. Jim Hoste, Morwen Thistlethwaite, and Jeff Weeks, "The first 1,701,936
   knots," *The Mathematical Intelligencer* **20**(4) (1998), 33–48.
8. Shuji Yamada, "How to find knots with unit Jones polynomials," in *Proc.
   Conf. Dedicated to Prof. K. Murasugi for his 70th Birthday (Toronto, July
   1999)*, 2000, 355–361.
9. Stephen Bigelow, "Does the Jones polynomial detect the unknot?," *Journal of
   Knot Theory and Its Ramifications* **11**(4) (2002), 493–505.
10. Shalom Eliahou, Louis H. Kauffman, and Morwen B. Thistlethwaite, "Infinite
    families of links with trivial Jones polynomial," *Topology* **42**(1)
    (2003), 155–169.
11. Peter B. Kronheimer and Tomasz S. Mrowka, "Khovanov homology is an
    unknot-detector," *Publications Mathématiques de l'IHÉS* **113** (2011),
    97–208. [arXiv:1005.4346](https://arxiv.org/abs/1005.4346).
12. Tetsuya Ito, "A kernel of a braid group representation yields a knot with
    trivial knot polynomials," *Mathematische Zeitschrift* **280** (2015),
    347–353.
13. Robert E. Tuzun and Adam S. Sikora, "Verification of the Jones unknot
    conjecture up to 22 crossings," *Journal of Knot Theory and Its
    Ramifications* **27**(3) (2018), 1840009.
14. Robert E. Tuzun and Adam S. Sikora, "Verification of the Jones unknot
    conjecture up to 24 crossings," *Journal of Knot Theory and Its
    Ramifications* **30**(3) (2021), 2150020.
    [arXiv:2003.06724](https://arxiv.org/abs/2003.06724).
15. Guillaume Pagel, "On the modular Jones polynomial," preprint (2020),
    [arXiv:2008.00716](https://arxiv.org/abs/2008.00716).
16. Dmitriy Korzun, Elena Lanina, and Alexey Sleptsov, "Closed 4-braids and the
    Jones unknot conjecture," *Annales de l'Institut Henri Poincaré D* **13**(4)
    (2026), 711–746.
    [arXiv:2402.02553](https://arxiv.org/abs/2402.02553).
17. Avishy Carmi and Eliahu Cohen, "On trivial Jones–Vassiliev polynomials,"
    preprint (2026), [arXiv:2606.22410v1](https://arxiv.org/abs/2606.22410v1).
    See [Proposition 5.12](https://arxiv.org/pdf/2606.22410v1#page=39) and
    [the clasp move](https://arxiv.org/pdf/2606.22410v1#page=45).
18. Kazuhiro Ichihara, "Purely cosmetic surgeries on knots with low-span Jones
    polynomials," [arXiv:2609.32507](https://arxiv.org/abs/2609.32507) (2026).
19. Kazuhiro Ichihara and Kengo Kishimoto, "Purely cosmetic surgeries on knots
    with low-span Jones polynomials, II,"
    [arXiv:2610.10019](https://arxiv.org/abs/2610.10019) (2026).
20. Vasudha Bharathram, Joan S. Birman and Tara E. Brendle, "The Burau
    representation of the braid group is faithful for $`n=4`$,"
    [arXiv:2607.05283v2](https://arxiv.org/abs/2607.05283v2) (2026).
21. Juan González-Meneses, "The $`n`$-th root of a braid is unique up to
    conjugacy," [arXiv:math/0306070](https://arxiv.org/abs/math/0306070).
22. Stanislav Jabuka, "The signature of an even symmetric form with vanishing
    associated linking form,"
    [arXiv:1204.4965](https://arxiv.org/abs/1204.4965).
23. Peter Feller, "A sharp signature bound for positive four-braids,"
    [arXiv:1508.00418](https://arxiv.org/abs/1508.00418).
24. Dieter Erle, "Calculation of the signature of a 3-braid link,"
    *Kobe Journal of Mathematics* **16**(2) (1999), 161–175.
    [Full text](https://doi.org/10.24546/E0003685).
25. Koki Yanagida, "Blanchfield pairings from the Burau representation and
    the topological slice genus of positive 3-braid knots,"
    [arXiv:2612.02280](https://arxiv.org/abs/2612.02280) (2026).
26. Tamás Kálmán, "Meridian twisting of closed braids and the Homfly
    polynomial," [arXiv:0803.0103](https://arxiv.org/abs/0803.0103).
27. Ted Stanford, "[Braid commutators and Vassiliev invariants][stanford],"
    *Pacific Journal of Mathematics* **174**(1) (1996).
28. Efstratia Kalfagianni, "[A note on quantum 3-manifold invariants and
    hyperbolic volume][kalfagianni]," Theorem 1.2.
29. Andreas Thom, "Convergent sequences in discrete groups,"
    [arXiv:1003.4093](https://arxiv.org/abs/1003.4093).

[stanford]: https://msp.org/pjm/1996/174-1/pjm-v174-n1-p08-p.pdf
[kalfagianni]: https://users.math.msu.edu/users/kalfagia/RTW4.pdf

## Lean formalization

The statement of the Jones Unknot Conjecture—representing oriented links as
closed braids up to Markov equivalence (by Alexander's and Markov's theorems)
and computing $`V_K(t)`$ in $`A = t^{-1/4}`$ via the Kauffman bracket state
sum—is formalized in [`lean/Jones.lean`](../../lean/Jones.lean), which also
verifies the clasp calculation and the span bounds above. The theorem
`four_braid_writhe` proves the writhe bound from the unitary trace formula.
The identification of that formula with the bracket, the signature argument
and the enumeration are outside this formalization.

```lean
/-- A braid word on `n + 1` strands. -/
abbrev Braid := Σ n : ℕ, List (Fin n × Bool)

/-- The trivial 1-strand braid, whose closure is the unknot. -/
def unknot : Braid := ⟨0, []⟩

/-- A closed braid is a knot (a single component) iff its induced permutation
acts transitively on the strands. -/
def IsKnot (b : Braid) : Prop :=
  ∀ i j : Fin (b.1 + 1), ∃ k : ℕ, (braidPerm b ^ k) i = j

/-- Ambient isotopy of oriented closed braids via Markov's theorem. -/
def MarkovEquiv : Braid → Braid → Prop :=
  Relation.EqvGen MarkovStep

/-- The Jones polynomial `V_K(t)` of a closed braid, expressed in the variable
`A = t⁻¹/⁴` (so `T (-4)` corresponds to `t`). -/
noncomputable def jonesPoly (b : Braid) : ℤ[T;T⁻¹] :=
  (-1 : ℤ[T;T⁻¹]) ^ (braidWrithe b).natAbs *
    T (-3 * braidWrithe b) * kauffmanBracket b

/-- **Jones Unknot Conjecture** (Jones, 2000): Every oriented knot whose Jones
polynomial equals `1` is isotopic to the unknot. -/
def JonesUnknotConjecture : Prop :=
  ∀ b : Braid, IsKnot b → jonesPoly b = 1 → MarkovEquiv b unknot
```
