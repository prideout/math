# Closed Four-Braids with Jones Polynomial One

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [Two skein calculations](#two-skein-calculations)
- [A trace inequality](#a-trace-inequality)
- [A primitive tenth root](#a-primitive-tenth-root)
- [Reduction modulo five](#reduction-modulo-five)
- [The norm of an eigenvector](#the-norm-of-an-eigenvector)
- [Bounding the writhe](#bounding-the-writhe)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

**Theorem 1.** For a knot $`K\subset S^3`$ of braid index at most four,
$`V_K(t)=1`$ if and only if $`P_K(v,z)=1`$, where $`V_K`$ and $`P_K`$ are
the Jones and HOMFLY-PT polynomials. If these equalities hold, every
four-braid closing to $`K`$ has writhe $`\pm1`$ or $`\pm3`$.

The *closure* of a braid joins each bottom endpoint to the corresponding
top endpoint. The *braid index* of a knot is the fewest strands needed
to present it as such a closure. The *writhe* $`w`$ is the sum of the
exponents of the standard braid generators $`\sigma_j`$, where $`\sigma_j`$
crosses strands $`j,j+1`$ positively. A four-braid closes to a knot
precisely when its permutation is a four-cycle, so its writhe is then odd.

Both polynomials take the value one on the unknot. The Jones polynomial
is a specialization of the HOMFLY-PT polynomial. Korzun, Lanina and
Sleptsov [1] asked whether a closed four-braid could give a knot with
trivial Jones polynomial and nontrivial HOMFLY-PT polynomial. Theorem 1
rules this out. It leaves open whether a nontrivial knot on four strands
can have both polynomials equal to one.

The main restriction on the writhe comes from a single Jones value.

**Theorem 2.** Suppose a four-braid of writhe $`w`$ closes to a knot $`K`$
and $`\zeta`$ is a primitive tenth root of unity. If $`V_K(\zeta)=1`$,
then $`w\equiv\pm1,\pm3\pmod{20}`$.

All four residues occur. For example, $`\sigma_1\sigma_2\sigma_3^{\pm1}`$
and their mirrors close to unknots. In fact every integer in these
residue classes occurs under the hypothesis of Theorem 2, as we will
see from the trace formula.

## Proof sketch

1. The four-strand degree bound makes the HOMFLY-PT polynomial easy to
   recover when $`V_K=1`$ and $`|w|\le3`$. Four specializations suffice.
2. The Jones polynomial gives a linear relation between two traces.
   One is the reduced Burau trace of the braid. The other is the trace
   of its *fold*, obtained by replacing $`\sigma_3`$ by $`\sigma_1`$.
3. At a primitive tenth root, one complex embedding makes both matrices
   unitary. A cubic discriminant inequality leaves seven possible pairs
   of a forbidden writhe residue and a folded trace, up to mirroring.
   Reduction modulo the prime above five excludes four. For each of the
   last three, we compute the squared length of a primitive eigenvector
   in two ways. Its signs at both embeddings force a square modulo that
   prime, while the action of the braid forces a nonsquare.
4. Theorem 2 leaves a gap between absolute writhes three and seventeen.
   At a point of the unit circle chosen using $`w`$, the same discriminant
   inequality excludes every $`|w|\ge17`$.

## Two skein calculations

Use the normalization

```math
v^{-1}P_+-vP_-=zP_0,\qquad
V_L(t)=P_L(t,x-x^{-1}),\qquad t=x^2.
```

The subscripts denote a positive crossing, a negative crossing and the
oriented smoothing. Applying the skein relation to a curl gives a factor
$`(v^{-1}-v)/z`$ for adjoining an unlinked circle.

We use the same elementary calculation twice. Suppose a function of
four-braids is invariant under cyclic permutation and satisfies
$`\sigma_i^2=c\sigma_i+h`$ inside any word, with $`h`$ invertible.
This means that a square can be replaced by the indicated linear
combination. The function is determined by the eight increasing
subwords of $`\sigma_1\sigma_2\sigma_3`$.

Indeed, replace inverses by $`h^{-1}(\sigma_i-c)`$. By induction on
$`j`$, any word on the first $`j`$ generators reduces to a linear
combination of words using $`\sigma_j`$ at most once. Between consecutive
copies of $`\sigma_j`$, reduce to at most one $`\sigma_{j-1}`$. The other
letters commute past $`\sigma_j`$, so either the quadratic relation or
$`\sigma_j\sigma_{j-1}\sigma_j=\sigma_{j-1}\sigma_j\sigma_{j-1}`$
decreases the number of copies. The base case is the quadratic relation.
Now move the single $`\sigma_3`$, if present, to the end by cyclicity.
Repeat with $`\sigma_2`$ in the remaining word, moving any following
$`\sigma_1`$'s past $`\sigma_3`$ and around to the front. Reduce the
remaining power of $`\sigma_1`$.

### The degree bound

For $`v^{-w}P_{\widehat\beta}`$, where $`\widehat\beta`$ denotes closure,
the relation is $`\sigma_i^2=z\sigma_i+1`$. An increasing subword of
length $`k`$ closes to the $`(4-k)`$-component unlink. In each block of
consecutive generators we can remove the rightmost strand with its one
crossing, then repeat.
Its value is $`v^{-k}((v^{-1}-v)/z)^{3-k}`$. The reduction introduces
no powers of $`v`$. This gives the four-strand Morton–Franks–Williams
bound [2] in our convention,

```math
P_{\widehat\beta}(v,z)=\sum_{j=0}^3 C_j(z)\,v^{w-3+2j}. \qquad (1)
```

Suppose $`V_K=1`$ and $`|w|\le3`$. Regard $`P_K(v,x-x^{-1})-1`$ as a
Laurent polynomial in $`v^2`$ over $`\mathbb Q(x)`$. Its exponents lie
in an interval of length three by (1), since the interval includes zero.
It vanishes at four distinct values,

```math
v^2=t,\quad t^{-1},\quad t^2,\quad t^{-2}.
```

For $`v=x`$ and $`v=x^{-1}`$ the skein relation has solutions
$`(-1)^{r-1}`$ and $`1`$, respectively, on links with $`r`$ components.
For $`v=t`$ and $`v=t^{-1}`$ use $`V_K(t)=V_K(t^{-1})=1`$. Here
$`P_K`$ is even in $`z`$. Replacing $`z`$ by $`-z`$ multiplies the
polynomial of an $`r`$-component link by $`(-1)^{r-1}`$, by uniqueness
and the fact that smoothing changes the number of components by one.

Four roots force the difference to vanish. Since $`x-x^{-1}`$ is
transcendental over $`\mathbb Q`$, we get $`P_K(v,z)=1`$. It remains
to prove the writhe bound.

### The two traces

Let $`A`$ be the three-dimensional reduced Burau matrix of the braid.
The generator $`\sigma_j`$ acts by the identity with row $`j`$ replaced
by the corresponding row below.

```math
(-t,1,0),\qquad(t,-t,1),\qquad(0,t,-t).
```

For the two-dimensional matrix $`B`$ of the fold take the leading
two-by-two blocks for $`\sigma_1,\sigma_2`$ and use the first again
for $`\sigma_3`$. Put

```math
d=x+x^{-1},\qquad g=d^2-1,\qquad f=d^4-3d^2+1.
```

For a knot closure the Jones trace formula [3, Eq. (19)] is

```math
d V_K(t)=x^w(f+g\operatorname{tr}A+\operatorname{tr}B). \qquad (2)
```

To check signs, compare $`-d(-x)^{-w}V_{\widehat\beta}(t)`$ with
$`f+g\operatorname{tr}A+\operatorname{tr}B`$ on all four-braids.
Both satisfy $`\sigma_i^2=(1-t)\sigma_i+t`$, by the skein relation
and the generator matrices respectively. For each of the eight subwords,
both sides equal $`d^{4-k}x^{-k}`$ where $`k`$ is its length. Here are the
traces, writing $`ij`$ for $`\sigma_i\sigma_j`$ and similarly for three
letters.

| Word | $`\operatorname{tr}A`$ | $`\operatorname{tr}B`$ |
| :--- | ---: | ---: |
| Empty | $`3`$ | $`2`$ |
| $`1,2,3`$ | $`2-t`$ | $`1-t`$ |
| $`12,23`$ | $`1-t`$ | $`-t`$ |
| $`13`$ | $`1-2t`$ | $`1+t^2`$ |
| $`123`$ | $`-t`$ | $`0`$ |

This proves the identity, giving (2) for odd $`w`$. At a primitive
tenth root the quadratic relation has distinct roots $`1,-t`$, both
fifth roots of unity. Thus each generator matrix has fifth power the
identity. Since $`x^{20}=1`$, inserting $`\sigma_1^{20j}`$ preserves the
permutation, both matrices and $`x^w`$. This proves the assertion about
examples after Theorem 2.

## A trace inequality

Take $`|t|=1`$ and set $`q=-t`$, $`\rho=1-q`$. For $`\rho\ne0`$ the
matrix $`A`$ preserves the Hermitian form [4] with matrix

```math
H=\frac1\rho
\begin{pmatrix}\rho&-1&0\\ q&\rho&-1\\0&q&\rho\end{pmatrix}.
```

Indeed, the $`j`$th generator sends $`v`$ to
$`v-\rho e_j(e_j^*Hv)`$, multiplying $`e_j`$ by $`q`$ and fixing its
orthogonal complement. Here $`*`$ denotes conjugate transpose. The
leading two-by-two block works for $`B`$. The leading principal minors
of $`H`$ are $`1`$, $`1-1/d^2`$ and $`1-2/d^2`$, since $`|\rho|^2=d^2`$.
Thus when $`d^2>2`$ both matrices are unitary in suitable bases.

Suppose a matrix of size three preserves a nonsingular Hermitian form,
has trace $`Z`$ and determinant $`u`$. Then $`|u|=1`$ and the inverse
is similar to the conjugate transpose, so has trace $`\bar Z`$. The
characteristic polynomial is $`X^3-ZX^2+u\bar Z X-u`$. Its discriminant
divided by $`u^2`$ is

```math
D(Z,u)=|Z|^4-8\operatorname{Re}(\bar u Z^3)+18|Z|^2-27. \qquad (3)
```

If the form is positive definite, the eigenvalues $`a,b,c`$ have modulus
one and $`\overline{a-b}=-(a-b)/(ab)`$. Hence

```math
D(Z,u)=-|(a-b)(b-c)(c-a)|^2\le0. \qquad (4)
```

## A primitive tenth root

*Proof of Theorem 2.* Since $`V_K\in\mathbb Z[t,t^{-1}]`$, all primitive
tenth roots give the same equality by Galois conjugacy. Take
$`x=e^{3\pi i/10}`$, $`t=x^2=\zeta`$. Now

```math
q=e^{-2\pi i/5},\qquad s=q+q^{-1}=\frac{\sqrt5-1}{2},\qquad
\varphi=1+s.
```

Work in $`\mathcal O=\mathbb Z[q]`$. Since $`q^2=sq-1`$ we have
$`\mathcal O=\mathbb Z[s]+\mathbb Z[s]q`$ with real subring
$`\mathbb Z[s]`$, and $`s^2=1-s`$. Write $`\tau`$ for the automorphism
$`q\mapsto q^2`$. It commutes with complex conjugation and takes
$`s`$ to $`-\varphi`$. The two values of
$`d^2=2-s`$ are on opposite sides of two. Thus $`H`$ has signature
$`(2,1)`$, while $`\tau(H)`$ is positive definite. The leading two-by-two
block is positive definite at both embeddings.

Both $`A`$ and $`B`$ have determinant $`q^w`$. Normalize to determinant
one and write

```math
M=q^{-2w}A,\qquad N=q^{2w}B,\qquad
a=\operatorname{tr}M,\qquad b=\operatorname{tr}N.
```

Since $`g=1-s`$, $`g^{-1}=2+s`$ and $`f=-2s`$, the assumption
$`V_K(t)=1`$ gives

```math
g q^{2w}a+q^{-2w}b
=2s+t^{(1-w)/2}+t^{-(1+w)/2}. \qquad (5)
```

This depends only on $`w`$ modulo twenty. Mirroring negates $`w`$ and
conjugates the Jones value. It suffices to rule out $`w=5,7,9`$ modulo
twenty.

### A quartic test

Since $`N`$ is unitary of determinant one at both embeddings, $`b`$ is
real and $`|b|,|\tau(b)|\le2`$. Writing $`b=j+ks`$ gives
$`|k|\sqrt5\le4`$. The only possibilities are

```math
b\in\{0,\pm1,\pm2,\pm s,\pm\varphi\}.
```

The matrix $`\tau(M)`$ is unitary, so $`\tau(D(a,1))\le0`$ by (4).
We can apply this test to whole intervals of folded traces. Put
$`C=ga`$, given by (5). Then

```math
g^4D(a,1)=(C\bar C)^2-4g(C^3+\bar C^3)+18g^2 C\bar C-27g^4.
```

For each row below write $`C=r+hy`$ using (5). The slope $`h`$ is
$`\pm q^{-4w}`$, so $`C\bar C`$ is monic quadratic in $`y`$. Expanding
the display as $`y^4+c_3y^3+c_2y^2+c_1y+c_0`$ using $`q^2=sq-1`$ and
$`s^2=1-s`$ gives the following coefficients.

| $`w`$ | $`y`$ | $`c_3`$ | $`c_2`$ | $`c_1`$ | $`c_0`$ |
| ---: | :--- | ---: | ---: | ---: | ---: |
| 5 | $`b`$ | $`8-16s`$ | $`112-176s`$ | $`376-640s`$ | $`196-276s`$ |
| 7 | $`2-b`$ | $`4-14s`$ | $`93-149s`$ | $`324-492s`$ | $`36+12s`$ |
| 9 | $`b-\varphi`$ | $`6-4s`$ | $`135-216s`$ | $`270-432s`$ | $`81-108s`$ |

Every coefficient becomes strictly positive under $`\tau`$, since
$`-2<\tau(s)<-1`$. Hence $`\tau(y)<0`$. This excludes $`w=7`$
and leaves just the following seven cases.

```math
\begin{array}{c|l}
w & b\\ \hline
5 & -2,-1,s,\varphi\\[2pt]
9 & -2,-1,s
\end{array}
```

An [exact arithmetic check](../../scripts/0009/check_tenth_root.py)
reproduces the quartics and the substitutions below.

## Reduction modulo five

Modulo $`\rho=1-q`$ we have $`q=1`$ and
$`\mathcal O/(\rho)=\mathbb F_5`$, by evaluating the fifth cyclotomic
polynomial at one. Moreover

```math
5=\prod_{j=1}^4(1-q^j),\qquad s=2+\frac{\rho^2}{q},\qquad
\bar\rho=-\rho/q.
```

In particular $`\rho^4\mid5`$. Put $`S=\rho H`$. Its reduction is
alternating with radical spanned by $`r=e_1+e_3`$. The generators fix
$`r`$ modulo $`\rho`$. On the quotient, with basis $`e_1,e_2`$ and
$`e_3=-e_1`$, the action of $`M`$ is exactly that of $`N`$ modulo
$`\rho`$, and the form induced by $`S`$ is
$`J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)`$.

### The folded matrix

The two generators of the normalized fold are

```math
U=q^2\begin{pmatrix}q&1\\0&1\end{pmatrix},\qquad
L=q^2\begin{pmatrix}1&0\\-q&q\end{pmatrix}.
```

Their reductions are elementary shears generating
$`\mathrm{SL}_2(\mathbb F_5)`$. In fact reduction is injective on the
group they generate.

To see this, suppose $`N=\epsilon I+\rho E`$ with $`\epsilon=\pm1`$.
Preservation of the leading block of $`S`$ modulo $`\rho^2`$ gives

```math
JE=E^T J\pmod{\rho}, \qquad (6)
```

since $`\bar\rho\equiv-\rho\pmod{\rho^2}`$. Thus $`E`$ is scalar modulo
$`\rho`$. When $`\epsilon=1`$, the determinant forces that scalar to be
zero. Then $`2-b=\det(I-N)`$ is divisible by $`\rho^4`$. The only
traces congruent to two are $`2,s,-\varphi`$. The latter two fail
since $`2-s=-\rho^2/q`$ and $`2+\varphi=5+\rho^2/q`$. Therefore
$`b=2`$, and unitarity gives $`N=I`$.

Write $`T`$ for the reduction of $`U`$, the upper shear with entry one.
When $`b=s`$ or $`\varphi`$, the reduced trace is $`2`$ or $`-2`$.
Choose an eigenvector and complete it to a basis of determinant one.
Lifting this change of basis by conjugating the braid puts the reduction
of $`N`$ in the form $`\pm T^n`$. Since $`(UL)^3=-I`$, injectivity gives
$`N=\pm U^n`$. The traces of $`U^{\pm1}`$ and $`U^{\pm2}`$ are
$`-\varphi`$ and $`s`$, respectively. Thus

```math
N\equiv
\begin{cases}
T^n,\quad n=\pm2 & b=s,\\[2pt]
-T^n,\quad n=\pm1 & b=\varphi
\end{cases}
\pmod{\rho}. \qquad (7)
```

### Two first-order obstructions

Let $`p(X)=X^3-aX^2+\bar a X-1`$ be the characteristic polynomial of
$`M`$ and write $`D=D(a,1)`$ for its discriminant.

**Case $`b=-2`$.** Unitarity gives $`N=-I`$. Add multiples of $`r`$ to
$`e_1,e_2`$ to make $`M`$ reduce to $`\operatorname{diag}(-I,1)`$ in
the resulting basis with last vector $`r`$. The upper block of $`M`$
now has the form $`-I+\rho E`$ and again satisfies (6). Indeed, in
$`M^*SM=S`$ the lower left block of $`M`$ and the last row and column
of the transformed form all vanish modulo $`\rho`$. Thus their
contributions to the upper block vanish modulo $`\rho^2`$.

Choose $`h=-1+\rho c`$ with $`E\equiv cI\pmod\rho`$. In $`hI-M`$ the
upper block vanishes modulo $`\rho^2`$ and both off-diagonal blocks
vanish modulo $`\rho`$. Consequently $`\rho^4\mid p(h)`$. Each principal
two-by-two minor is divisible by $`\rho^2`$, so $`\rho^2\mid p'(h)`$.
Translating by $`h`$ preserves the discriminant. In the discriminant of
$`p(X+h)`$ every term contains the constant coefficient or the square of
the linear coefficient, so $`\rho^4\mid D`$. But substituting $`b=-2`$
in the quartics with $`s\equiv2+\rho^2\pmod{\rho^3}`$ gives

```math
D\equiv
\begin{cases}
3\rho^2 & w=5,\\[2pt]
\rho^2 & w=9
\end{cases}
\pmod{\rho^3}.
```

**Case $`b=s`$.** In the basis $`e_1,e_2,r`$, (7) gives

```math
M\equiv
\begin{pmatrix}1&n&0\\0&1&0\\u&v&1\end{pmatrix}
\pmod\rho,\qquad n=\pm2,\qquad Mr=r+\rho c.
```

Since $`Hr=(1,-1,1)^T`$ in the original basis, preservation of $`H`$
gives

```math
1=\langle Me_1,Mr\rangle_H
=\langle Me_1,r\rangle_H+(Me_1)^*Sc
\equiv 1+2u-c_2\pmod\rho.
```

Expanding $`\det(I-M)`$ along the last column now gives

```math
p(1)\equiv -nuc_2\rho\equiv-2nu^2\rho\pmod{\rho^2}.
```

On the other hand, substituting $`q=1-\rho`$, $`s\equiv2`$ in (5)
gives $`a\equiv3+\rho\pmod{\rho^2}`$ for both writhes. Thus
$`p(1)=\bar a-a\equiv-2\rho`$. This requires $`nu^2=1`$ in
$`\mathbb F_5`$, impossible for $`n=\pm2`$.

## The norm of an eigenvector

For the last three cases, substitute (5) into $`p`$. In each row the
indicated $`\lambda`$ satisfies $`p(\lambda)=0`$ and $`h=p'(\lambda)\ne0`$.
Here $`\mathcal N(z)=|z|^2|\tau(z)|^2`$ is the norm from $`\mathbb Q(q)`$
to $`\mathbb Q`$.

| $`w`$ | $`b`$ | $`a\bar a`$ | $`\lambda`$ | $`h`$ | $`\mathcal N(h)`$ |
| ---: | ---: | ---: | ---: | :--- | ---: |
| 5 | $`-1`$ | $`32+19s`$ | $`q`$ | $`-4-4q+q^3`$ | 121 |
| 9 | $`-1`$ | $`13+6s`$ | $`q^3`$ | $`-q-q^2`$ | 1 |
| 5 | $`\varphi`$ | $`8+4s`$ | $`-1`$ | $`-1-2q-2q^2`$ | 5 |

### A square modulo five

Choose a primitive eigenvector $`v\in\mathcal O^3`$ for $`\lambda`$,
so its coordinates generate the unit ideal. For completeness,
$`\mathcal O`$ is norm-Euclidean by the following rounding argument.
Write any element of the field as $`\sum_{j=0}^4 a_jq^j`$ with rational
coefficients. Add a common real number in $`[0,1]`$ to the coefficients
and round each to the nearest integer. The sum of the squared rounding
errors $`c_j^2`$ has mean $`5/12`$ over the shift, so choose a shift
giving at most this value. The shift cancels at every conjugate of
$`q`$. For the remainder $`z`$, Fourier orthogonality gives

```math
2(|z|^2+|\tau(z)|^2)
=5\sum c_j^2-\left(\sum c_j\right)^2\le25/12.
```

Thus $`\mathcal N(z)=|z|^2|\tau(z)|^2\le(25/48)^2<1`$. This permits
Euclidean division, so after clearing denominators we can divide out a
greatest common divisor of the coordinates.

Put $`m=v^*Hv`$. Each off-diagonal pair contributes a term of the form
$`(q\bar z-z)/\rho`$ with $`z\in\mathcal O`$, integral since conjugation
acts trivially modulo $`\rho`$. Thus $`m\in\mathbb Z[s]`$.

In all three rows $`|a|>3`$. Hence the other two eigenvalues cannot
both have modulus one. They form a reciprocal conjugate pair since
$`M^{-1}`$ is similar to $`M^*`$. Their eigenvectors are null and span
a plane of signature $`(1,1)`$, orthogonal to $`v`$. Indeed the three
eigenvalues are distinct, and the null vectors must pair nontrivially
by nonsingularity. Thus $`m>0`$, and $`\tau(m)>0`$ by definiteness.

In an eigenbasis the adjugate of $`\lambda I-M`$ has just one nonzero
diagonal entry, the product of the other two diagonal entries of
$`\lambda I-M`$. This product is $`h`$. Since the other two eigenvectors
span the orthogonal complement of $`v`$, the adjugate is $`h`$ times the
$`H`$-orthogonal projection onto $`v`$,

```math
\operatorname{adj}(\lambda I-M)=\frac{h}{\rho m}\,vv^*S. \qquad (8)
```

Multiply on the right by $`\operatorname{adj}S`$. We have
$`\det S=\rho(\rho^2+2q)=sq\rho`$, so $`(hsq/m)vv^*`$ is integral.
The entries of $`vv^*`$ generate the unit ideal by primitivity, and
$`sq`$ is a unit. Thus $`m\mid h`$ in $`\mathcal O`$. Therefore

```math
(m\,\tau(m))^2=\mathcal N(m)\mid\mathcal N(h).
```

By positivity and the table the integer $`m\,\tau(m)`$ is one or eleven.
Both reduce to one. Since $`\tau(m)\equiv m\pmod\rho`$, we conclude
$`m\equiv\pm1`$, a nonzero square in $`\mathbb F_5`$.

### A nonsquare modulo five

**Case $`b=-1`$.** Here $`\lambda`$ reduces to one, and the quotient
matrix $`N`$ has no such eigenvalue modulo $`\rho`$, since its trace is
$`-1`$. Thus $`v\equiv cr`$ with $`c\ne0`$ by primitivity. As $`Hr`$
is integral, expanding the norm of $`cr+\rho u`$ gives
$`m\equiv2c^2`$, a nonsquare.

**Case $`b=\varphi`$.** Now $`\lambda=-1`$, so $`v`$ cannot reduce to the
radical, on which $`M`$ acts as the identity. Its image in the quotient
is $`(c,0)^T`$ with $`c\ne0`$ by (7). Modulo $`\rho`$, the matrix
$`-I-M`$ is block lower triangular with diagonal blocks $`T^n-I`$ and
$`-2`$. Its adjugate therefore induces on the quotient

```math
-2\operatorname{adj}(T^n-I)=2n E_{12},
```

where $`E_{12}`$ is the matrix unit. But
$`h=-5+6\rho-2\rho^2`$, so $`h/\rho\equiv1`$. On the quotient
$`vv^*S`$ induces $`(c,0)^T(c,0)J=-c^2E_{12}`$. By (8) this makes
$`m\equiv-c^2/(2n)`$, a nonsquare since $`n=\pm1`$.

These contradictions finish the proof of Theorem 2. $`\square`$

## Bounding the writhe

*Proof of Theorem 1.* Suppose $`V_K=1`$. By Theorem 2, if $`|w|>3`$,
then $`|w|\ge17`$. Mirror if necessary so that $`w\ge17`$, and choose

```math
\theta=\frac{2\pi}{3w},\qquad x=e^{i\theta},\qquad t=x^2.
```

Now $`\theta<1/8`$, so $`2\ge d=2\cos\theta\ge2-\theta^2>1.98`$.
Both matrices are unitary in suitable bases. Scale each by $`x^{-w}`$.
The new determinants are $`u=-x^{-w}=e^{i\pi/3}`$ and $`-1`$. Write
the new traces as $`Z=X+iY`$ and $`im`$, respectively. In dimension
two the eigenvalues are $`r,-\bar r`$ for some $`|r|=1`$, so $`m`$ is
real and $`|m|\le2`$.

By (2), $`gZ+im=du^2+fu`$. Taking real and imaginary parts gives

```math
X=\frac{f-d}{2g},\qquad Y\ge\frac{\sqrt3(f+d)-4}{2g}.
```

Using $`(f\pm d)/g=d^2-2\pm1/(d\pm1)`$ gives $`0<X\le1/2`$ and

```math
2Y>1.73(1.92+1/3)-1.37>5/2.
```

Thus $`\pi/3<\arg Z<\pi/2`$, so $`\operatorname{Re}(\bar u Z^3)<0`$.
Already $`18Y^2>27`$. It follows that $`D(Z,u)>0`$, contradicting (4).

We have proved $`|w|\le3`$. The four specializations following (1) give
$`P_K=1`$, and the converse is the Jones specialization. A braid on fewer
strands can be brought to four strands by adding one strand at a time
with a single crossing, which preserves the knot type. $`\square`$

## References

1. Dmitriy Korzun, Elena Lanina and Alexey Sleptsov,
   "[Closed 4-braids and the Jones unknot conjecture][kls],"
   *Annales de l'Institut Henri Poincaré D* **13** (2026), 711–746.
2. Tamás Kálmán, "Meridian twisting of closed braids and the Homfly
   polynomial," equations (2)–(3).
   [arXiv:0803.0103](https://arxiv.org/abs/0803.0103).
3. A. Stoimenow, "[Properties of closed 3-braids][stoimenow],"
   equation (19) and Section 4.5.1 on recovering the Burau trace for
   four strands.
4. Craig C. Squier, "[The Burau representation is unitary][squier],"
   *Proceedings of the American Mathematical Society* **90** (1984),
   199–202.

[kls]: https://ems.press/journals/aihpd/articles/14299028
[stoimenow]: https://stoimenov.net/stoimeno/homepage/papers/mwf.pdf#page=25
[squier]: https://doi.org/10.1090/S0002-9939-1984-0727232-8

## Lean formalization

There is no Lean formalization of these results yet.
