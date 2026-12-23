# Five strands and a sixth root of unity

- [Two bounds on writhe](#two-bounds-on-writhe)
- [The Burau determinant](#the-burau-determinant)
- [The exceptional angles](#the-exceptional-angles)
- [The Jones derivative](#the-jones-derivative)
- [The Alexander value](#the-alexander-value)
- [Recovering the HOMFLY-PT polynomial](#recovering-the-homfly-pt-polynomial)
- [What remains](#what-remains)
- [References](#references)

## Two bounds on writhe

Let $`K`$ be the knot closure of a five-braid of writhe $`w`$, the sum of
its crossing signs. Write $`V_K`$ for the Jones polynomial, $`\Delta_K`$
for the symmetric Alexander polynomial with $`\Delta_K(1)=1`$, and
$`P_K`$ for the HOMFLY-PT polynomial. Set $`\zeta=e^{i\pi/3}`$. Use the
Levine–Tristram signature $`\sigma_t(K)`$ with the convention that the
positive trefoil has signature $`-2`$ at $`t=-1`$.

**Theorem 1.** If $`\Delta_K=1`$, then $`|w|\le4`$.

**Theorem 2.** If $`V_K(\zeta)=1`$ and $`V_K'(\zeta)=0`$, then

```math
|w+3\sigma_\zeta(K)|\le4.
```

Both bounds are sharp. The braids $`\sigma_1^{\pm1}\cdots\sigma_4^{\pm1}`$
with independent signs close to the unknot and realize every even writhe
from $`-4`$ to $`4`$. Writhe is even since a five-cycle is even.

**Corollary.** For knots of braid index at most five,

```math
V_K=1\quad\text{and}\quad\Delta_K=1
\quad\Longleftrightarrow\quad P_K=1.
```

In particular, none of the nonconstant candidates in
[[1, Theorem 3.4]][ref] for five strands can occur. This extends the
[interpolation argument](jones-unknot-conjecture.md#the-homfly-pt-polynomial)
for four strands. The fifth interpolation value is the Alexander
polynomial. Theorem 2 applies to $`V_K=1`$ even when this value is unknown.

The two proofs share a short list of possible spectra at $`\zeta`$. The
Alexander hypothesis lets us follow the angles all the way from $`1`$
and exclude the ends of the list by a tangency argument. The Jones
hypothesis controls the ends by the derivative of a second trace.

## The Burau determinant

For now let the number of strands be $`n\ge2`$ and set $`N=n-1`$.
Write $`x=e^{i\theta}`$, $`t=x^2`$, $`q=-t`$ and
$`[j]=\sin(j\theta)/\sin\theta`$. Take $`0<\theta<\pi/n`$.

Let $`A`$ be the reduced Burau matrix. A generator $`\sigma_i`$ acts by
the identity with row $`i`$ replaced by $`(t,-t,1)`$ in columns
$`i-1,i,i+1`$, omitting out-of-range entries. Thus $`\det A=q^w`$.
The generators preserve the Hermitian matrix $`H`$ with entries

```math
H_{ii}=1,\qquad H_{i,i+1}=-1/(1-q),\qquad H_{i+1,i}=q/(1-q)
```

and all other entries zero. Indeed the generator is
$`I-(1-q)e_i e_i^* H`$. After a diagonal change of phase both adjacent
entries become $`1/(2\cos\theta)`$. The eigenvalues are
$`1+\cos(j\pi/n)/\cos\theta`$ for $`1\le j\le N`$, all positive.

In this convention the Burau formula [[1, (2.4)]][ref] is

```math
\det(I-A)=x^w[n]\Delta_K(t). \qquad (1)
```

To fix the Laurent unit, at $`t=1`$ the braid acts as an $`n`$-cycle on
the standard representation, so the determinant on the left is $`n`$.
Also $`w\equiv N\pmod2`$. Unitarity gives
$`\overline{\det(I-A)}=(-1)^N q^{-w}\det(I-A)=t^{-w}\det(I-A)`$.
This fixes the phase since $`[n]`$ and $`\Delta_K(t)`$ are real.

Suppose $`\Delta_K(t)\ne0`$. Write the eigenvalues of $`A`$ as
$`e^{i\phi_j}`$ with $`0<\phi_j<2\pi`$. The signature formula
[[2, Theorem 4.3 and following remark]][ref] gives

```math
\sum_j\phi_j=N\pi+2w\theta+\pi\sigma_t(K). \qquad (2)
```

The matrices in [[2, §2]][ref] are inverse transposes of ours. Thus
their fractional angles are $`1-\phi_j/(2\pi)`$. The root-of-unity
formula extends by continuity wherever $`\Delta_K(t)\ne0`$.

For Theorem 1 we only need (2) with zero signature, and there is a
direct proof. When $`\Delta_K=1`$ no angle can cross zero by (1).
At $`\theta=0`$ the angles of the cycle sum to $`N\pi`$. Their sum
therefore stays equal to $`N\pi+2w\theta`$ by the determinant of $`A`$.

Put $`r=w\theta+\pi\sigma_t(K)/2`$. Factoring
$`1-e^{i\phi}=-2i e^{i\phi/2}\sin(\phi/2)`$ in (1) shows that
$`\Delta_K(t)`$ has sign $`(-1)^{\sigma_t(K)/2}`$. By (2) and strict
concavity of $`\log\sin`$ on $`(0,\pi)`$,

```math
|r|<N\pi/2,\qquad
[n]\,|\Delta_K(t)|=\prod_j 2\sin(\phi_j/2)
\le\big(2\cos(r/N)\big)^N. \qquad (3)
```

Equality in the product bound requires all angles equal.

## The exceptional angles

Take $`n=5`$ and $`\theta_0=\pi/6`$, so $`t=\zeta`$ and $`[5]=1`$.
Write

```math
\delta=\Delta_K(\zeta),\qquad h=w+3\sigma_\zeta(K).
```

Under either hypothesis $`\delta\equiv1\pmod3`$. Indeed,
$`\Delta_K(t)=D(t+t^{-1})`$ with $`D\in\mathbb Z[u]`$, so $`\delta=D(1)`$
is an integer congruent to $`D(-2)=\Delta_K(-1)=V_K(-1)`$ modulo three.
The last equality follows by specializing the skein relations on knots.
If $`V_K(\zeta)=1`$, reduce at $`\zeta\mapsto-1`$ in $`\mathbb F_3`$.
In particular $`\delta\ne0`$, so $`\sigma_\zeta(K)`$ is even.

Mirror to take $`h\ge0`$. By (3),

```math
h<12,\qquad 1\le|\delta|\le(2\cos(h\pi/24))^4.
```

This rules out $`h=10`$. Only $`8`$ and $`6`$ need attention.

### The case h = 8

Here $`\delta=1`$ and equality holds in (3). The common eigenangle is
$`5\pi/3`$, so $`A=\zeta^{-1}I`$. The sign rule gives
$`w\equiv8\pmod{12}`$.

Under $`\Delta_K=1`$ we have $`w=8`$. The two sides of
$`[5]\le(2\cos(2\theta))^4`$ agree at the interior point $`\theta_0`$.
But their logarithmic derivatives there are respectively

```math
5\cot(5\theta_0)-\cot\theta_0=-6\sqrt3,\qquad
-8\tan(2\theta_0)=-8\sqrt3.
```

This is impossible. Retain the scalar matrix for the Jones argument.

### The case h = 6

Now $`6\mid w`$, $`\det A=1`$ and (1) gives $`\det(I-A)=-d`$ with
$`d=|\delta|\in\{1,2,4\}`$. For $`d=4`$ equality would force
$`A=-iI`$, impossible over $`\mathcal O=\mathbb Z[\zeta]`$.

Write $`\mathrm{tr}\,A=(j+i\sqrt3\,k)/2`$ with $`j,k\in\mathbb Z`$ of
the same parity. Then $`j^2+3k^2\le64`$. To see how few traces remain,
choose representatives of the angles summing to zero and write them as

```math
a+b+c,\quad a-b-c,\quad -a+b-c,\quad -a-b+c.
```

Indeed $`a,b,c`$ are half the sums of the first angle with each of the
others. The real and imaginary parts of the trace are
$`4\cos a\cos b\cos c`$ and $`-4\sin a\sin b\sin c`$.
Let $`S,T,U`$ be the elementary symmetric functions of
$`\cos^2 a,\cos^2 b,\cos^2 c`$. The second elementary symmetric
function of the eigenvalues is $`4S-6`$. Expand $`\det(I-A)`$ and
the product of the three squared sines to get

```math
Z=4S=4+j-d,\qquad 64U=j^2,\qquad
L=64T=j^2+3k^2+16(j-d).
```

The arithmetic–geometric mean inequality on the three numbers and
on their pairwise products, followed by $`S^2\ge3T`$, gives

```math
Z^3\ge27j^2,\qquad L^3\ge1728j^4,\qquad 4Z^2\ge3L.
```

Here is the entire check, using $`|j|\le8`$ and $`|k|\le4`$.

| $`d`$ | $`j`$ after the first inequality | Surviving $`(j,\lvert k\rvert)`$ |
| --- | --- | --- |
| 1 | 0, 1, 2 | (2, 2) |
| 2 | 0, 1 | (1, 3) |

For $`d=1`$ the characteristic polynomial is
$`(X-\lambda)^2(X^2-\lambda)`$ with $`\lambda=\zeta^{\pm1}`$.
Since $`A`$ is diagonalizable, $`(A-\lambda I)(A^2-\lambda I)=0`$.
Modulo $`\rho=1+\zeta`$ we have $`\lambda=-1`$, so $`A^4\equiv I`$.

**Lemma.** An $`H`$-unitary matrix $`M`$ over $`\mathcal O`$ with
$`\det M=1`$ and $`M\equiv I\pmod\rho`$ is the identity.

*Proof.* Here $`\rho H`$ is integral, and $`\langle u,u\rangle_H`$
is an integer for every $`u\in\mathcal O^4`$. For the latter assertion,
each adjacent pair contributes $`(q\bar z-z)/\rho`$ for some
$`z\in\mathcal O`$, which is real and integral since
$`q\equiv1`$ and conjugation is trivial modulo $`\rho`$.
Write $`v=Me_i=e_i+\rho u`$. Then $`\langle e_i,v\rangle_H`$ belongs
to $`\mathcal O`$ and has modulus at most one. It cannot be zero, since
that would give $`2=\|v-e_i\|_H^2=3\|u\|_H^2`$. Thus it has modulus one.
Equality in Cauchy–Schwarz makes every $`e_i`$ an eigenvector.
Adjacent pairings are nonzero, so the eigenvalues coincide. A fourth
root of unity in $`\mathcal O`$ congruent to one modulo $`\rho`$ is one.
$`\square`$

Applying the lemma to $`A^4`$ contradicts the eigenvalue $`\lambda`$ of
order six. This excludes $`d=1`$ and completes Theorem 1.

For $`d=2`$ we have $`\delta=-2`$ and $`w\equiv0\pmod{12}`$.
The two characteristic polynomials are $`(X+1)(X-\zeta^{\pm1})^3`$.
The original angles in $`(0,2\pi)`$ sum to $`6\pi`$ by (2), so
$`\zeta^{-1}`$ occurs three times. In particular $`A^3=-I`$.

## The Jones derivative

Put $`u=t+t^{-1}`$. In a neighborhood of $`\theta_0`$ the five-strand
Jones formula has the form

```math
V_K(t)=x^w(u^2-1+u\,\mathrm{tr}\,A+\mathrm{tr}\,B), \qquad (4)
```

where $`B`$ is unitary of size five with $`\det B=q^{2w}`$.

### Normalization and unitarity

Here are details of (4) using the path model [[3, §§2–3]][ref]. Use
walks of length five from $`1`$ on the positive integers, with steps
$`\pm1`$. The possible endpoints $`6,4,2`$ give spaces of dimensions
$`1,4,5`$. The normalized closure weights for their traces are

```math
[6]/[2]=u^2-1,\qquad [4]/[2]=u,\qquad [2]/[2]=1.
```

The joining $`E_i`$ is zero unless heights at steps $`i-1,i+1`$ agree,
say at $`h_0`$. With all other heights fixed, the entry between choices
$`a,b`$ of the intermediate height is $`\sqrt{[a][b]}/[h_0]`$.
The straight path is killed by every joining. The other paths only use
$`[1],\ldots,[5]`$, all positive near $`\theta_0`$. Thus these matrices
are smooth there even though $`[6]=0`$ at $`\theta_0`$.

Take a positive crossing to $`I-xE_i`$ and include $`x^w`$ outside
the trace. These are the bracket conventions with loop value
$`[2]=x+x^{-1}`$ for a knot. Equivalently the crossing with the factor
included is $`xI-x^2 E_i`$. The weighted trace counts each closed loop
with weight $`[2]`$ and divides by $`[2]`$ once. The path trace identity
at $`\theta=\pi/k`$ for integers $`k\ge7`$ suffices, by real analyticity
from $`\theta=0`$ through $`\theta_0`$.

Since $`E_i^*=E_i`$ and $`E_i^2=[2]E_i`$, the generator is unitary
with eigenvalue $`q`$ on the image and one on the kernel. Its image
ranks on the two nontrivial spaces are one and two, by counting paths
returning to $`1`$ after step two for $`E_1`$ and using conjugacy.
On the four-dimensional space each path has just one down step. Write
$`E_i=v_i v_i^*`$. Nonadjacent vectors have disjoint support and
$`|v_i^*v_{i+1}|=1`$ by $`E_i E_{i+1} E_i=E_i`$. Rescaling these vectors
to unit length and choosing phases gives Gram matrix $`H`$.
Thus the first nontrivial block is $`A`$ and the second gives $`B`$.

### The remaining two spectra

From here on evaluate at $`t=\zeta`$. Write $`a=\mathrm{tr}\,A`$,
$`b=\mathrm{tr}\,B`$ and $`s=\zeta^{-w/2}`$. Under the hypotheses of
Theorem 2, equation (4) gives $`a+b=s`$.

- For $`h=8`$ we have $`s=-\zeta^{-1}`$ and $`A=\zeta^{-1}I`$.
  Hence $`b=-5\zeta^{-1}`$ forces $`B=-\zeta^{-1}I`$.
- For $`h=6`$ we have $`s=1`$ and $`a=3\zeta^{-1}-1`$. The cube of the
  braid closes to a knot $`J`$ since its permutation is still a five-cycle.
  As $`A^3=-I`$ and $`12\mid w`$, (1) gives $`\Delta_J(\zeta)=16`$.
  Thus $`V_J(-1)\equiv1\pmod3`$. The sixth-root evaluation
  [[4, Proposition 3.2]][ref] gives $`V_J(\zeta)=\pm1`$, with sign
  positive by reduction modulo $`\rho`$. Now (4) gives
  $`\mathrm{tr}(B^3)=5`$, hence $`B^3=I`$. Its trace
  $`b=2-3\zeta^{-1}`$ requires two eigenvalues $`1`$ and three
  eigenvalues $`-\zeta^{-1}`$.

Use $`\dot f=t\,df/dt`$ or, along the circle,
$`\dot f=(2i)^{-1}df/d\theta`$. In a smooth unitary realization of a
matrix $`M`$, the matrix $`C=M^*\dot M`$ is Hermitian, with trace the
logarithmic derivative of $`\det M`$. In an eigenbasis at the chosen
point, $`\mathrm{tr}(\dot M)=\mathrm{tr}(MC)`$ is a sum of the eigenvalues
with real coefficients totaling $`\mathrm{tr}\,C`$. For $`A,B`$ these
totals are $`w,2w`$ respectively.

Thus in both cases there is a real $`c`$ with

```math
\dot a+\dot b=-w\zeta^{-1}+(1+\zeta^{-1})c.
```

Indeed the baseline eigenvalues $`\zeta^{-1},-\zeta^{-1}`$ give the
first term. The other choices change them by $`\pm(1+\zeta^{-1})`$.
For $`h=8`$ we have $`c=0`$. Differentiating (4) and multiplying by
$`\zeta x^{-w}`$ now gives

```math
0=(w/2)\zeta s+(2+a)\zeta(2\zeta-1)-w+(1+\zeta)c.
```

For $`h=8`$ this reads $`0=10\zeta-8-3w/2`$, impossible. For $`h=6`$
it reads $`0=(w/2+7)\zeta-w-5+(1+\zeta)c`$. Comparing real coefficients
in the basis $`1,\zeta`$ gives $`w/2+7=-w-5`$, or $`w=-8`$, contrary to
$`12\mid w`$. This proves Theorem 2. $`\square`$

## The Alexander value

**Proposition (computer-assisted).** Under the hypotheses of Theorem 2,
the remaining possibilities satisfy the following table. Signs in
the first column are taken modulo twelve.

| $`w`$ | $`\Delta_K(\zeta)`$ |
| --- | --- |
| $`0,\ \pm2`$ | $`1,4`$ |
| $`\pm4`$ | $`-2,1,4`$ |
| $`6`$ | $`-8,-5,-2`$ |

*Proof.* Start with the identity matrix over $`\mathbb Z[\zeta]`$ and
close under left multiplication by the four Burau generators. Their
cubes are the identity. The [script][check] finds 155,520 matrices.
For each matrix take the two even $`w`$ modulo twelve with
$`q^w=\det A`$. Compute $`\delta=\zeta^{-w/2}\det(I-A)`$ by (1) and
require $`\delta\equiv1\pmod3`$. This gives the table with just three
additional entries.

- At $`w\equiv0`$ and $`\delta=-2`$, the sign rule forces
  $`\sigma_\zeta(K)\equiv2\pmod4`$. This contradicts Theorem 2.
- At $`w\equiv0`$ and $`\delta=16`$, equality in (3) gives $`A=-I`$.
  Then $`B=I`$ by (4) and unitarity. The derivative equation is
  $`0=3w/2-2(2\zeta-1)`$, impossible.
- At $`w\equiv\pm4`$ and $`\delta=-8`$, mirror to take $`w\equiv8`$.
  The same enumeration gives $`a=-2-\zeta`$ and second elementary
  symmetric function $`3\zeta`$, so the characteristic polynomial
  is $`(X+1)^3(X-\zeta^{-1})`$. Thus $`A^3=-I`$ and again $`B^3=I`$
  by the cube argument above. Here $`s=\zeta^2`$ and
  $`b=1+2\zeta=3+2\zeta^2`$. The eigenvalue choices for the derivative
  are the same as for $`h=6`$. The equation multiplied by $`\zeta`$
  becomes $`0=-3w/2+(1+\zeta)(1+c)`$ with $`c`$ real. This forces
  $`w=0`$, a contradiction. $`\square`$

## Recovering the HOMFLY-PT polynomial

Take $`x`$ indeterminate, $`t=x^2`$, $`u=t+t^{-1}`$. Use the convention
$`v^{-1}P_+-vP_-=zP_0`$ with unknot value one. For a knot $`P_K`$ is
even in both variables. If $`V_K=1`$, the Laurent polynomial
$`P_K(v,x-x^{-1})-1`$ in $`Y=v^2`$ vanishes at $`t^{\pm2}`$ by Jones
specialization and at $`t^{\pm1}`$ by the skein relation. In the latter
case the specialization only counts components, giving one on knots.
Consequently

```math
F(Y)=\prod_{j\in\{-2,-1,1,2\}}(Y-t^j)
```

divides the difference over $`\mathbb Z[x^{\pm1}]`$ since it is monic
with constant term one. At $`Y=1`$ the difference is $`\Delta_K(t)-1`$,
so for **any** braid index

```math
\Delta_K(t)-1=(u-2)^2(u+2)C(u),\qquad C\in\mathbb Z[u]. \qquad (5)
```

Indeed $`F(1)=(2-u)(4-u^2)`$ and the quotient is symmetric in $`t`$.
For a five-braid the Morton–Franks–Williams bounds [[5]][ref] put the
$`v`$-degrees of $`P_K`$ in $`[w-4,w+4]`$. If $`|w|\le4`$, the interval
also contains zero. After dividing the difference by $`v^{w-4}`$ we
therefore have a polynomial of degree at most four in $`Y`$. Its four
roots and value at one give

```math
P_K(v,x-x^{-1})=1+v^{w-4}F(v^2)C(u). \qquad (6)
```

Now if $`\Delta_K=1`$ then Theorem 1 supplies the writhe bound, and
$`C=0`$ gives $`P_K=1`$ since substitution of $`x-x^{-1}`$ is injective.
The converse is specialization. Adding strands by stabilization covers
braid index less than five. This proves the corollary. $`\square`$

## What remains

For the Jones unknot problem the missing implication on five strands is
$`V_K=1\Rightarrow\Delta_K=1`$, followed by the separate problem of
recognizing the unknot when $`P_K=1`$. Two restrictions are immediate.

- By (5), a nonconstant $`\Delta_K`$ must have exponent span at least
  six. In particular the corollary gives $`P_K=1`$ for a five-braid
  with $`V_K=1`$ and Alexander span less than six.
- If $`V_K=1`$ and $`|w|\ge6`$, Theorem 2 forces a nonzero signature
  at $`\zeta`$. The signature starts at zero near $`1`$ and is locally
  constant off the Alexander zeros. Thus there must be a zero on
  $`0<\arg t<\pi/3`$ on the unit circle. When $`w\equiv6\pmod{12}`$,
  the bound forces $`w+3\sigma_\zeta(K)=0`$ and $`\Delta_K(\zeta)<0`$.
  Since $`\Delta_K(-1)=1`$, a second zero lies on the upper semicircle
  beyond $`\zeta`$.

The [check script][check] also tests the arithmetic and normalizations
in Theorems 1 and 2. Neither theorem needs the finite image enumeration.

## References

1. Dmitriy Korzun, Elena Lanina and Alexey Sleptsov, “Closed 4-braids and
   the Jones unknot conjecture,” [arXiv:2402.02553][kls].
2. Jean-Marc Gambaudo and Étienne Ghys, “[Braids and signatures][gg],”
   *Bulletin de la Société Mathématique de France* **133** (2005), 541–579.
3. Dorit Aharonov, Vaughan Jones and Zeph Landau, “A polynomial quantum
   algorithm for approximating the Jones polynomial,”
   [arXiv:quant-ph/0511096][ajl].
4. Alexander Stoimenow, “[Polynomial values, the linking form and
   unknotting numbers][stoimenow],” *Mathematical Research Letters*
   **11** (2004), 755–769.
5. Tamás Kálmán, “Meridian twisting of closed braids and the Homfly
   polynomial,” [arXiv:0803.0103][mfw].

[ref]: #references
[check]: ../scripts/0005/check_five_braids.py
[kls]: https://arxiv.org/abs/2402.02553
[gg]: https://www.numdam.org/item/10.24033/bsmf.2496.pdf#page=33
[ajl]: https://arxiv.org/abs/quant-ph/0511096
[stoimenow]: https://doi.org/10.4310/MRL.2004.v11.n6.a4
[mfw]: https://arxiv.org/abs/0803.0103
