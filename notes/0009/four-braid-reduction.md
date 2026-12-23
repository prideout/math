# The Jones and HOMFLY-PT Unknot Conjectures Coincide on Four-Braids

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

The Jones polynomial [[1]][ref] assigns to each oriented knot $`K \subset S^3`$
a Laurent polynomial $`V_K(t) \in \mathbb{Z}[t, t^{-1}]`$ that is invariant
under ambient isotopy and takes the value $`1`$ on the unknot.

**Jones Unknot Conjecture** [[2]][ref]. *If $`V_K(t) = 1`$, then $`K`$ is the
unknot.*

This remains one of the central open problems in knot theory. By Alexander's
theorem, every oriented knot can be presented as the *closure*
$`\widehat{\beta}`$ of a braid $`\beta`$ on $`n`$ strands, obtained by joining
each bottom endpoint to the corresponding top endpoint without introducing new
crossings. The *braid index* of $`K`$ is the fewest strands needed to present
$`K`$ in this way. Writing $`\sigma_j`$ for the standard braid generator that
crosses strands $`j`$ and $`j+1`$ positively, the *writhe* $`w`$ of a braid is
the sum of the exponents of its generators. A closed four-braid is a knot (a
single component) precisely when its induced permutation of the four strands is
a $`4`$-cycle, which is an odd permutation and therefore forces $`w`$ to be odd.

The Jones Unknot Conjecture is known for knots of braid index at most three,
making four-strand braids the first open frontier. A natural way to probe this
frontier is through the two-variable **HOMFLY-PT polynomial** $`P_K(v, z)`$, a
stronger invariant that also equals $`1`$ on the unknot and recovers the Jones
polynomial under the specialization $`V_K(t) = P_K(t, t^{1/2} - t^{-1/2})`$. A
one-parameter family of candidate nontrivial HOMFLY-PT polynomials specializing
to $`V_K(t) = 1`$ was constructed in [[3]][ref], raising the question of whether
any closed four-braid knot can have trivial Jones polynomial while keeping a
nontrivial HOMFLY-PT polynomial. We answer this question in the negative.

**Theorem 1.** *Let $`K \subset S^3`$ be an oriented knot of braid index at most
four. Then $`V_K(t) = 1`$ if and only if $`P_K(v, z) = 1`$. Moreover, whenever
these equalities hold, every four-braid closing to $`K`$ has writhe
$`w \in \{\pm 1, \pm 3\}`$.*

Theorem 1 settles a substantial special case of the Jones Unknot Conjecture: no
knot of braid index at most four with nontrivial HOMFLY-PT polynomial—and in
particular no closed four-braid knot with $`|w| \ge 5`$—can have Jones
polynomial $`1`$. Equivalently, on four strands the Jones Unknot Conjecture
reduces to the HOMFLY-PT unknot conjecture. Whether a nontrivial closed
four-braid of writhe $`\pm 1`$ or $`\pm 3`$ can have both polynomials equal to
$`1`$ remains open.

![Three closed four-braids: two unknots and a trefoil](figure1.svg)

*Figure 1. Three closed four-braids: (a) $`\sigma_1\sigma_2\sigma_3`$ and
(b) $`\sigma_1\sigma_2\sigma_3^{-1}`$ both close to the unknot;
(c) $`\sigma_1^3\sigma_2\sigma_3`$ closes to the right-handed trefoil.*

Figure 1 illustrates these definitions. Panels (a) and (b) show the four-braids
$`\sigma_1\sigma_2\sigma_3`$ (writhe $`3`$) and
$`\sigma_1\sigma_2\sigma_3^{-1}`$ (writhe $`1`$). Removing the single crossing
on strand $`4`$, then strand $`3`$, then strand $`2`$ untwists each closure to
the unknot; together with their mirrors, they realize all four allowed writhes
$`\pm 1, \pm 3`$. Panel (c) shows $`\sigma_1^3\sigma_2\sigma_3`$, which closes
to the right-handed trefoil ($`V(t) = t + t^3 - t^4`$) with writhe $`5`$.

Surprisingly, almost all of the writhe restriction already follows from
evaluating the Jones polynomial at a single root of unity.

**Theorem 2.** *Suppose a four-braid of writhe $`w`$ closes to a knot $`K`$ and
$`\zeta`$ is a primitive tenth root of unity. If $`V_K(\zeta) = 1`$, then
$`w \equiv \pm 1, \pm 3 \pmod{20}`$.*

For instance, the trefoil in Figure 1(c) has writhe $`5`$, so Theorem 2
guarantees $`V(\zeta) \ne 1`$ without further calculation (indeed
$`|V(\zeta)| = (1+\sqrt{5})/2`$). Conversely, every integer congruent to
$`\pm 1`$ or $`\pm 3 \pmod{20}`$ occurs under the hypothesis of Theorem 2:
starting from the unknots in Figure 1(a)–(b) and their mirrors, inserting
$`\sigma_1^{20j}`$ changes the writhe by $`20j`$ while preserving both the
strand permutation and the value $`V_K(\zeta)`$, as we verify below.

## Proof sketch

The proof rests on comparing two matrix representations of the same four-braid
$`\beta`$: its $`3 \times 3`$ reduced Burau matrix $`A`$, and the $`2 \times 2`$
reduced Burau matrix $`B`$ of its *fold*, the three-braid obtained by replacing
every $`\sigma_3^{\pm 1}`$ with $`\sigma_1^{\pm 1}`$ (Figure 2).

![Folding a four-braid of the stevedore knot onto three strands](figure2.svg)

*Figure 2. Folding the four-braid
$`\sigma_1^2\sigma_2\sigma_1^{-1}\sigma_3^{-1}\sigma_2\sigma_3^{-1}`$ of the
stevedore knot $`6_1`$ (braid index $`4`$) onto three strands by sending
$`\sigma_3 \mapsto \sigma_1`$ (highlighted in orange).*

The argument proceeds in four steps:

1. **From a writhe bound to $`P_K = 1`$.** A quadratic skein reduction gives
   the four-strand Morton–Franks–Williams bound, placing all $`v`$-exponents of
   $`P_K(v, z)`$ in $`[w - 3, w + 3]`$. When $`V_K = 1`$ and $`|w| \le 3`$, the
   difference $`P_K(v, x - x^{-1}) - 1`$ is a Laurent polynomial in $`v^2`$ of
   span at most $`3`$ with four distinct roots ($`v^2 = t^{\pm 1}, t^{\pm 2}`$),
   forcing $`P_K(v, z) = 1`$. Thus Theorem 1 reduces to showing $`|w| \le 3`$.
2. **Two traces and a cubic discriminant inequality.** The same skein reduction
   expresses $`V_K(t)`$ linearly in $`\operatorname{tr} A`$ and
   $`\operatorname{tr} B`$. On the unit circle $`|t| = 1`$, both matrices
   preserve Squier's Hermitian form $`H`$, which is positive definite whenever
   $`|x + x^{-1}| > \sqrt{2}`$. For any $`3 \times 3`$ unitary matrix, the
   normalized discriminant $`D(Z, u)`$ of its characteristic polynomial is
   nonpositive.
3. **Eliminating residues modulo $`20`$ at a tenth root (Theorem 2).** At a
   primitive tenth root of unity $`\zeta`$, work in the fifth cyclotomic ring
   $`\mathcal{O} = \mathbb{Z}[q]`$ ($`q = -\zeta`$). Its two real embeddings
   place $`H`$ in signature $`(2, 1)`$ at one embedding and positive definite at
   the conjugate embedding $`\tau`$, while the $`2 \times 2`$ block for $`B`$ is
   positive definite at both embeddings. This restricts the normalized folded
   trace $`b`$ to nine values. Applying $`\tau(D) \le 0`$ rules out
   $`w \equiv \pm 7 \pmod{20}`$ and leaves seven pairs $`(w, b)`$ up to
   mirroring. Reduction modulo the prime $`\rho = 1 - q`$ above $`5`$ eliminates
   four of them ($`b = -2, s`$). For the remaining three, computing the
   $`H`$-norm of a primitive eigenvector in two ways—from its positivity at both
   embeddings and from the braid action modulo $`\rho`$—yields a
   square-versus-nonsquare contradiction in $`\mathbb{F}_5`$.
4. **Ruling out $`|w| \ge 17`$ (Theorem 1).** Theorem 2 leaves no forbidden
   writhes between $`3`$ and $`17`$. For $`w \ge 17`$, evaluating at
   $`x = e^{2\pi i / (3w)}`$ puts both matrices in the unitary regime and forces
   $`D(Z, u) > 0`$, a contradiction.

## Two skein calculations

We normalize the HOMFLY-PT and Jones polynomials by $`P_{\text{unknot}} = 1`$
and the oriented skein relation

```math
v^{-1} P_+ - v P_- = z P_0, \qquad
V_L(t) = P_L(t, x - x^{-1}), \qquad t = x^2,
```

where $`L_+`$, $`L_-`$, and $`L_0`$ are identical outside a small ball in which
they display a positive crossing, a negative crossing, and the oriented
smoothing, respectively (Figure 3).

![Oriented skein triple](figure3.svg)

*Figure 3. The oriented skein triple: positive crossing $`L_+`$, negative
crossing $`L_-`$, and oriented smoothing $`L_0`$.*

Applying the skein relation to a Reidemeister I curl (where $`L_+`$ and $`L_-`$
are both isotopic to $`L`$ and $`L_0`$ is $`L`$ together with a disjoint unknot)
shows that adjoining an unlinked circle multiplies $`P`$ by
$`(v^{-1} - v) / z`$.

Both the degree bound and the Jones trace formula follow from the same
elementary reduction on four-strand braids.

**Lemma 1.** *Let $`\Phi`$ be a function of four-braids that is invariant under
cyclic permutation of braid words and satisfies a quadratic relation
$`\sigma_i^2 = c\sigma_i + h`$ inside any word, with $`h`$ invertible (meaning
that any occurrence of $`\sigma_i^2`$ may be replaced by the corresponding
linear combination of $`\sigma_i`$ and the empty subword). Then $`\Phi`$ is
uniquely determined by its values on the eight increasing subwords of
$`\sigma_1\sigma_2\sigma_3`$ (the empty word, $`\sigma_1, \sigma_2, \sigma_3`$,
$`\sigma_1\sigma_2, \sigma_2\sigma_3, \sigma_1\sigma_3`$, and
$`\sigma_1\sigma_2\sigma_3`$). Moreover, the reduction introduces no extra
factors beyond powers of $`c`$, $`h`$, and $`h^{-1}`$.*

*Proof.* First eliminate negative exponents using
$`\sigma_i^{-1} = h^{-1}(\sigma_i - c)`$. We show by induction on
$`j \in \{1, 2, 3\}`$ that any positive word in $`\sigma_1, \dots, \sigma_j`$
reduces to a linear combination of words containing $`\sigma_j`$ at most once.
For $`j = 1`$ this is the quadratic relation. For $`j > 1`$, consider a subword
between two consecutive copies of $`\sigma_j`$; by induction it reduces to words
using $`\sigma_{j-1}`$ at most once. All letters with index at most $`j - 2`$
commute past $`\sigma_j`$, leaving either $`\sigma_j^2`$ (reduced by the
quadratic relation) or the braid relation
$`\sigma_j\sigma_{j-1}\sigma_j = \sigma_{j-1}\sigma_j\sigma_{j-1}`$. Either
step decreases the number of copies of $`\sigma_j`$.

Finally, use cyclic invariance. If $`\sigma_3`$ appears (at most once), cycle it
to the end of the word. Reduce the preceding word in $`\sigma_1, \sigma_2`$ so
that $`\sigma_2`$ appears at most once; any $`\sigma_1`$'s after $`\sigma_2`$
commute past $`\sigma_3`$ and cycle around to the front. Reducing the resulting
power of $`\sigma_1`$ at the front leaves a linear combination of the eight
increasing subwords of $`\sigma_1\sigma_2\sigma_3`$. $`\square`$

### The degree bound

Consider $`\Phi(\beta) = v^{-w(\beta)} P_{\widehat{\beta}}(v, z)`$, which is
cyclically invariant because conjugate braids have isotopic closures and equal
writhes. Dividing the skein relation
$`v^{-1} P(\cdots \sigma_i^2 \cdots) - v P(\cdots 1 \cdots) = z P(\cdots \sigma_i \cdots)`$
by $`v^{w-1}`$ (where $`w`$ is the writhe of the word containing $`\sigma_i^2`$)
yields the quadratic relation $`\sigma_i^2 = z\sigma_i + 1`$.

An increasing subword of $`\sigma_1\sigma_2\sigma_3`$ of length $`k`$ closes to
the $`(4 - k)`$-component unlink: within each maximal block of consecutive
generators, the rightmost strand crosses only once and untwists by a
Reidemeister I move, and repeating removes $`k`$ strands. Hence its value under
$`\Phi`$ is $`v^{-k} ((v^{-1} - v) / z)^{3-k}`$. Since the reduction introduces
no powers of $`v`$, multiplying back by $`v^w`$ gives the four-strand
Morton–Franks–Williams bound [[4]][ref] in our convention:

```math
P_{\widehat{\beta}}(v, z) = \sum_{j=0}^{3} C_j(z)\, v^{w - 3 + 2j}. \qquad (1)
```

Now suppose $`K = \widehat{\beta}`$ is a knot with $`V_K(t) = 1`$ and
$`|w| \le 3`$. Replacing $`z`$ by $`-z`$ in the skein relation multiplies the
polynomial of an $`r`$-component link by $`(-1)^{r-1}`$ (by uniqueness, since
smoothing changes the number of components by $`\pm 1`$), so $`P_K(v, z)`$ is
even in $`z`$. Because $`w`$ is odd, every $`v`$-exponent in (1) is even, and
for $`|w| \le 3`$ the range $`[(w-3)/2, (w+3)/2]`$ of $`v^2`$-exponents has
length $`3`$ and contains $`0`$.

Regard $`Q(u) = P_K(v, x - x^{-1}) - 1`$ as a Laurent polynomial in $`u = v^2`$
over $`\mathbb{Q}(x)`$, of span at most $`3`$. It vanishes at four distinct
values of $`u`$:

```math
u = t, \quad t^{-1}, \quad t^2, \quad t^{-2}.
```

Indeed:

- At $`v = x^{-1}`$ ($`u = t^{-1}`$), the skein relation reads
  $`x P_+ - x^{-1} P_- = (x - x^{-1}) P_0`$, which is solved identically by
  $`P_L = 1`$ for every link $`L`$.
- At $`v = x`$ ($`u = t`$), the relation
  $`x^{-1} P_+ - x P_- = (x - x^{-1}) P_0`$ is solved by
  $`P_L = (-1)^{r-1}`$ on $`r`$-component links, giving $`1`$ on any knot.
- At $`v = t`$ ($`u = t^2`$), we have $`P_K(t, x - x^{-1}) = V_K(t) = 1`$.
- At $`v = t^{-1}`$ ($`u = t^{-2}`$), negating $`z`$ and inverting $`v`$
  interchanges $`L_+`$ and $`L_-`$, giving the mirror knot $`\overline{K}`$;
  since $`P_K`$ is even in $`z`$, we get
  $`P_K(t^{-1}, x - x^{-1}) = P_K(t^{-1}, -(x - x^{-1})) = V_{\overline{K}}(t) = V_K(t^{-1}) = 1`$.

A Laurent polynomial in $`u`$ of span at most $`3`$ with four distinct roots
must vanish identically. Since $`x - x^{-1}`$ is transcendental over
$`\mathbb{Q}`$, it follows that $`P_K(v, z) = 1`$. To prove Theorem 1, it
therefore suffices to prove the writhe bound $`|w| \le 3`$.

### The two traces

Let $`A`$ be the three-dimensional reduced Burau representation of the
four-strand braid group. Its generators
$`A(\sigma_1), A(\sigma_2), A(\sigma_3)`$ are

```math
\begin{pmatrix}-t & 1 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1\end{pmatrix}, \qquad
\begin{pmatrix}1 & 0 & 0 \\ t & -t & 1 \\ 0 & 0 & 1\end{pmatrix}, \qquad
\begin{pmatrix}1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & t & -t\end{pmatrix}.
```

Let $`B`$ be the two-dimensional reduced Burau representation of the folded
three-braid, obtained by taking the leading $`2 \times 2`$ blocks for
$`\sigma_1, \sigma_2`$ and using the first block again for $`\sigma_3`$:

```math
B(\sigma_1) = B(\sigma_3) = \begin{pmatrix}-t & 1 \\ 0 & 1\end{pmatrix}, \qquad
B(\sigma_2) = \begin{pmatrix}1 & 0 \\ t & -t\end{pmatrix}.
```

Set

```math
d = x + x^{-1}, \qquad g = d^2 - 1, \qquad f = d^4 - 3d^2 + 1.
```

For a knot closure $`K = \widehat{\beta}`$, the Jones trace formula
[[5, Eq. (19)]][ref] states

```math
d\, V_K(t) = x^w (f + g \operatorname{tr} A + \operatorname{tr} B). \qquad (2)
```

To verify (2) and all signs directly, compare
$`\Phi_1(\beta) = -d (-x)^{-w} V_{\widehat{\beta}}(t)`$ with
$`\Phi_2(\beta) = f + g \operatorname{tr} A + \operatorname{tr} B`$ on all
four-braids. Both are cyclically invariant and satisfy the quadratic relation
$`\sigma_i^2 = (1 - t)\sigma_i + t`$—for $`\Phi_1`$ by the Jones skein relation
$`t^{-1} V_+ - t V_- = (x - x^{-1}) V_0`$, and for $`\Phi_2`$ because each
generator matrix has minimal polynomial $`(X - 1)(X + t)`$. By Lemma 1, it
suffices to check equality on the eight increasing subwords of
$`\sigma_1\sigma_2\sigma_3`$. A subword of length $`k`$ closes to the
$`(4 - k)`$-component unlink, with $`V = (-d)^{3-k}`$, so
$`\Phi_1 = d^{4-k} x^{-k}`$. Direct matrix multiplication confirms the same
value for $`\Phi_2`$ using the traces below (writing $`ij`$ for
$`\sigma_i\sigma_j`$ and $`123`$ for $`\sigma_1\sigma_2\sigma_3`$):

| Word | $`\operatorname{tr} A`$ | $`\operatorname{tr} B`$ |
| :--- | ---: | ---: |
| Empty | $`3`$ | $`2`$ |
| $`1, 2, 3`$ | $`2 - t`$ | $`1 - t`$ |
| $`12, 23`$ | $`1 - t`$ | $`-t`$ |
| $`13`$ | $`1 - 2t`$ | $`1 + t^2`$ |
| $`123`$ | $`-t`$ | $`0`$ |

Since $`w`$ is odd for a knot closure, $`-(-x)^{-w} = x^{-w}`$, yielding (2).

This formula also proves the remark after Theorem 2 about realizing every
allowed residue modulo $`20`$. At a primitive tenth root of unity $`t = \zeta`$,
the eigenvalues $`1`$ and $`-t`$ of each generator matrix are distinct fifth
roots of unity, so every generator matrix satisfies $`A(\sigma_j)^5 = I`$ and
$`B(\sigma_j)^5 = I`$. Since $`x^{20} = 1`$, inserting $`\sigma_1^{20j}`$ into
any four-braid preserves the permutation, both matrices, and $`x^w`$, leaving
$`V_K(\zeta)`$ unchanged while shifting $`w`$ by $`20j`$.

## A trace inequality

Take $`|t| = 1`$ and set $`q = -t`$ and $`\rho = 1 - q`$. Whenever
$`\rho \ne 0`$, the representation $`A`$ preserves Squier's Hermitian form
[[6]][ref] with matrix

```math
H = \frac{1}{\rho}
\begin{pmatrix}
\rho & -1 & 0 \\ 
q & \rho & -1 \\ 
0 & q & \rho
\end{pmatrix}.
```

Indeed, writing $`*`$ for the conjugate transpose, $`\bar{q} = q^{-1}`$ and
$`\bar{\rho} = -\rho/q`$, so $`H^* = H`$, and each generator $`A(\sigma_j)`$
acts as the complex reflection $`v \mapsto v - \rho e_j (e_j^* H v)`$, which
multiplies $`e_j`$ by $`q`$ (of modulus $`1`$) and fixes its $`H`$-orthogonal
complement. The leading $`2 \times 2`$ block of $`H`$ is likewise preserved by
$`B`$. Because $`|\rho|^2 = |1 + t|^2 = d^2`$, the three leading principal
minors of $`H`$ are

```math
1, \qquad 1 - \frac{1}{d^2}, \qquad 1 - \frac{2}{d^2}.
```

By Sylvester's criterion, the $`2 \times 2`$ block is positive definite whenever
$`d^2 > 1`$, and all of $`H`$ is positive definite whenever $`d^2 > 2`$. In
particular, when $`d^2 > 2`$ both $`A`$ and $`B`$ are unitary in suitable bases.

**Lemma 2.** *Suppose a $`3 \times 3`$ matrix preserves a nonsingular Hermitian
form, with trace $`Z`$ and determinant $`u`$. Then $`|u| = 1`$, its
characteristic polynomial is $`X^3 - Z X^2 + u \bar{Z} X - u`$, and its
discriminant divided by $`u^2`$ is*

```math
D(Z, u) = |Z|^4 - 8\operatorname{Re}(\bar{u} Z^3) + 18|Z|^2 - 27. \qquad (3)
```

*If the Hermitian form is positive definite, then*

```math
D(Z, u) \le 0. \qquad (4)
```

*Proof.* Since $`M^* H M = H`$, taking determinants gives $`|u|^2 = 1`$, and
$`M^{-1} = H^{-1} M^* H`$ is similar to $`M^*`$ and therefore has trace
$`\bar{Z}`$. The second elementary symmetric function of the eigenvalues is
$`u \operatorname{tr}(M^{-1}) = u \bar{Z}`$, giving the stated characteristic
polynomial, whose cubic discriminant divided by $`u^2`$ expands to (3). When
$`H`$ is positive definite, $`M`$ is unitarily diagonalizable with eigenvalues
$`a, b, c`$ of modulus $`1`$. Then $`\overline{a - b} = -(a - b)/(ab)`$, and
similarly for the other two pairs, whence

```math
D(Z, u) = \frac{(a - b)^2 (b - c)^2 (c - a)^2}{(abc)^2}
= -|(a - b)(b - c)(c - a)|^2 \le 0. \qquad \square
```

## A primitive tenth root

*Proof of Theorem 2.* Because $`V_K(t) \in \mathbb{Z}[t, t^{-1}]`$, vanishing of
$`V_K(\zeta) - 1`$ at one primitive tenth root of unity implies vanishing at
all of them by Galois conjugacy. Fix $`x = e^{3\pi i / 10}`$ and
$`t = x^2 = \zeta`$, and set

```math
q = -t = e^{-2\pi i / 5}, \qquad
s = q + q^{-1} = \frac{\sqrt{5} - 1}{2}, \qquad
\varphi = 1 + s = \frac{\sqrt{5} + 1}{2}.
```

We work in the cyclotomic ring $`\mathcal{O} = \mathbb{Z}[q]`$. Since
$`q^2 = sq - 1`$, we have $`\mathcal{O} = \mathbb{Z}[s] + \mathbb{Z}[s]q`$ with
real subring $`\mathbb{Z}[s]`$ satisfying $`s^2 = 1 - s`$. Let $`\tau`$ denote
the Galois automorphism $`q \mapsto q^2`$, which commutes with complex
conjugation and sends $`s \mapsto -\varphi`$ and $`\varphi \mapsto -s`$.

The proof hinges on the contrast between the two embeddings of
$`\mathbb{Z}[s]`$: we have $`d^2 = 2 - s \approx 1.382 \in (1, 2)`$, whereas
$`\tau(d^2) = 2 + \varphi \approx 3.618 > 2`$. By the principal minor formulas
above, $`H`$ has signature $`(2, 1)`$ while $`\tau(H)`$ is positive definite,
and the leading $`2 \times 2`$ block is positive definite at both embeddings.

Both $`A`$ and $`B`$ have determinant $`(-t)^w = q^w`$. Since $`q^5 = 1`$, we
normalize both matrices to determinant $`1`$ by setting

```math
M = q^{-2w} A, \qquad N = q^{2w} B, \qquad
a = \operatorname{tr} M, \qquad b = \operatorname{tr} N.
```

Here $`g = 1 - s`$ (with inverse $`g^{-1} = 2 + s`$) and $`f = -2s`$. Dividing
(2) by $`x^w`$ and using $`V_K(t) = 1`$ gives

```math
g q^{2w} a + q^{-2w} b = 2s + t^{(1 - w)/2} + t^{-(1 + w)/2}. \qquad (5)
```

Since $`q^5 = 1`$ and $`t^{10} = 1`$, equation (5) depends only on $`w`$ modulo
$`20`$. Mirroring the braid negates $`w`$ and conjugates $`V_K(t)`$, so the ten
odd residues modulo $`20`$ split into five mirror pairs
$`\pm 1, \pm 3, \pm 5, \pm 7, \pm 9`$. It therefore suffices to rule out
$`w \equiv 5, 7, 9 \pmod{20}`$.

### A quartic test

Because $`N`$ is $`2 \times 2`$ unitary of determinant $`1`$ at both embeddings,
its eigenvalues at each embedding are complex conjugates of modulus $`1`$, so
$`b \in \mathbb{Z}[s]`$ satisfies $`|b| \le 2`$ and $`|\tau(b)| \le 2`$.
Writing $`b = j + ks`$ with $`j, k \in \mathbb{Z}`$ gives
$`|b - \tau(b)| = |k|\sqrt{5} \le 4`$, hence $`|k| \le 1`$. Checking $`j`$ for
each $`k \in \{-1, 0, 1\}`$ leaves just nine possible folded traces:

```math
b \in \{0, \pm 1, \pm 2, \pm s, \pm \varphi\}.
```

Meanwhile $`\tau(M)`$ preserves the positive-definite form $`\tau(H)`$, so
$`\tau(D(a, 1)) \le 0`$ by (4). Writing $`C = ga`$ from (5), we clear the factor
$`g^{-1}`$ by forming

```math
g^4 D(a, 1) = (C \bar{C})^2 - 4g(C^3 + \bar{C}^3) + 18 g^2 C \bar{C} - 27 g^4.
```

For each $`w \in \{5, 7, 9\}`$, introduce the shifted variable $`y`$ in the
table below and write $`C = r + hy`$ via (5). Since $`h = \pm q^{-4w}`$ has
modulus $`1`$, $`C \bar{C}`$ is monic quadratic in $`y`$, and expanding
$`g^4 D(a, 1) = y^4 + c_3 y^3 + c_2 y^2 + c_1 y + c_0`$ using $`q^2 = sq - 1`$
and $`s^2 = 1 - s`$ gives:

| $`w`$ | $`y`$ | $`c_3`$ | $`c_2`$ | $`c_1`$ | $`c_0`$ |
| ---: | :--- | ---: | ---: | ---: | ---: |
| 5 | $`b`$ | $`8-16s`$ | $`112-176s`$ | $`376-640s`$ | $`196-276s`$ |
| 7 | $`2-b`$ | $`4-14s`$ | $`93-149s`$ | $`324-492s`$ | $`36+12s`$ |
| 9 | $`b-\varphi`$ | $`6-4s`$ | $`135-216s`$ | $`270-432s`$ | $`81-108s`$ |

Since $`-2 < \tau(s) = -\varphi < -1`$, every coefficient $`\tau(c_i)`$ in all
three rows is strictly positive. If $`\tau(y) \ge 0`$, then
$`\tau(g^4 D(a, 1)) > 0`$, contradicting $`\tau(D(a, 1)) \le 0`$. Hence we must
have $`\tau(y) < 0`$.

For $`w = 7`$, we have $`\tau(y) = 2 - \tau(b) \ge 0`$ for all nine values of
$`b`$, which eliminates $`w = 7`$ completely. For $`w = 5`$, the condition
$`\tau(b) < 0`$ selects $`b \in \{-2, -1, s, \varphi\}`$ (recalling
$`\tau(s) = -\varphi`$ and $`\tau(\varphi) = -s`$). For $`w = 9`$, the condition
$`\tau(b) < \tau(\varphi) = -s`$ drops $`b = \varphi`$. Only seven cases remain:

```math
\begin{array}{c|l}
w & b \\ \hline
5 & -2, -1, s, \varphi \\[2pt]
9 & -2, -1, s
\end{array}
```

An [exact arithmetic check](../../scripts/0009/check_tenth_root.py) reproduces
the quartic coefficients above and all cyclotomic evaluations below.

## Reduction modulo five

Modulo $`\rho = 1 - q`$, we have $`q \equiv 1`$ and
$`\mathcal{O}/(\rho) \cong \mathbb{F}_5`$ (evaluating the fifth cyclotomic
polynomial $`1 + q + q^2 + q^3 + q^4`$ at $`q = 1`$ gives $`5`$). Moreover,

```math
5 = \prod_{j=1}^{4} (1 - q^j), \qquad
s = 2 + \frac{\rho^2}{q}, \qquad
\bar{\rho} = -\frac{\rho}{q}.
```

In particular, $`5`$ is a unit times $`\rho^4`$. Define the integral matrix
$`S = \rho H`$. Modulo $`\rho`$, $`S`$ reduces to the alternating matrix

```math
S \equiv
\begin{pmatrix} 0 & -1 & 0 \\ 1 & 0 & -1 \\ 0 & 1 & 0 \end{pmatrix}
\pmod{\rho},
```

whose radical is spanned by $`r = e_1 + e_3`$. Every generator of $`M`$ fixes
$`r`$ modulo $`\rho`$. On the quotient
$`(\mathcal{O}/\rho)^3 / \langle r \rangle`$, represented by the basis
$`e_1, e_2`$ with $`e_3 \equiv -e_1`$, the action of $`M`$ coincides with that
of $`N`$ modulo $`\rho`$, and the form induced by $`S`$ is the standard
symplectic matrix
$`J = \left(\begin{smallmatrix} 0 & -1 \\ 1 & 0 \end{smallmatrix}\right)`$.

### The folded matrix

The two generators of the normalized fold $`N`$ are

```math
U = q^2 \begin{pmatrix} q & 1 \\ 0 & 1 \end{pmatrix}, \qquad
L = q^2 \begin{pmatrix} 1 & 0 \\ -q & q \end{pmatrix}.
```

Modulo $`\rho`$, they reduce to the elementary shears generating
$`\mathrm{SL}_2(\mathbb{F}_5)`$. In fact, reduction modulo $`\rho`$ is
injective on the subgroup $`\langle U, L \rangle`$.

To verify this, suppose $`N = \epsilon I + \rho E`$ with
$`\epsilon \in \{1, -1\}`$. Expanding $`N^* S_2 N = S_2`$ modulo $`\rho^2`$
(where $`S_2`$ is the leading $`2 \times 2`$ block of $`S`$) and using
$`\bar{\rho} \equiv -\rho \pmod{\rho^2}`$ gives

```math
J E \equiv E^T J \pmod{\rho}. \qquad (6)
```

For $`2 \times 2`$ matrices this forces $`E`$ to be scalar modulo $`\rho`$. When
$`\epsilon = 1`$, $`\det N = 1`$ forces that scalar to vanish, so
$`N \equiv I \pmod{\rho^2}`$. Then $`2 - b = \det(I - N)`$ is divisible by
$`\rho^4`$. Among the nine allowed traces, only $`2, s, -\varphi`$ reduce to
$`2 \pmod{\rho}`$; the latter two fail since $`2 - s = -\rho^2/q`$ and
$`2 + \varphi = 5 + \rho^2/q`$. Thus $`b = 2`$, and unitarity forces $`N = I`$,
establishing injectivity.

Write $`T = \left(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\right)`$
for the reduction of $`U`$. When $`b = s`$ or $`\varphi`$, the reduced trace of
$`N`$ is $`2`$ or $`-2`$, respectively, so $`N \bmod \rho`$ has an eigenvector
for $`1`$ or $`-1`$. Completing it to a basis of determinant $`1`$ over
$`\mathbb{F}_5`$ and lifting that change of basis to a braid conjugation puts
$`N \bmod \rho`$ in the form $`\pm T^n`$. Since $`(UL)^3 = -I`$, injectivity
forces $`N = \pm U^n`$. Direct calculation gives
$`\operatorname{tr}(U^{\pm 1}) = -\varphi`$ and
$`\operatorname{tr}(U^{\pm 2}) = s`$, whence

```math
N \equiv
\begin{cases}
T^n, \quad n = \pm 2 & \text{if } b = s, \\[2pt]
-T^n, \quad n = \pm 1 & \text{if } b = \varphi
\end{cases}
\pmod{\rho}. \qquad (7)
```

### Two first-order obstructions

Let $`p(X) = X^3 - a X^2 + \bar{a} X - 1`$ be the characteristic polynomial of
$`M`$, and write $`D = D(a, 1)`$ for its discriminant.

**Case $`b = -2`$.** Unitarity forces $`N = -I`$. Adding multiples of $`r`$ to
$`e_1, e_2`$ puts $`M \bmod \rho`$ into block diagonal form
$`\operatorname{diag}(-I, 1)`$ in the resulting basis with last vector $`r`$.
The upper $`2 \times 2`$ block of $`M`$ now has the form $`-I + \rho E`$ and
still satisfies (6): in $`M^* S M = S`$, the lower-left block of $`M`$ and the
last row and column of the transformed $`S`$ all vanish modulo $`\rho`$, so
their products vanish modulo $`\rho^2`$.

Thus $`E \equiv c I \pmod{\rho}`$ for some $`c \in \mathcal{O}`$. Set
$`h = -1 + \rho c`$. In $`hI - M`$, the upper $`2 \times 2`$ block vanishes
modulo $`\rho^2`$ and both off-diagonal blocks vanish modulo $`\rho`$. It
follows that $`\rho^4 \mid p(h) = \det(hI - M)`$, and every principal
$`2 \times 2`$ minor of $`hI - M`$ is divisible by $`\rho^2`$, so
$`\rho^2 \mid p'(h)`$. Translating by $`h`$ preserves the discriminant; in the
cubic discriminant of $`p(X + h)`$, every term contains either the constant
coefficient $`p(h)`$ or the square of the linear coefficient $`p'(h)`$, forcing
$`\rho^4 \mid D`$. However, substituting $`b = -2`$ and
$`s \equiv 2 + \rho^2 \pmod{\rho^3}`$ into the quartic table gives

```math
D \equiv
\begin{cases}
3\rho^2 & \text{if } w = 5, \\[2pt]
\rho^2 & \text{if } w = 9
\end{cases}
\pmod{\rho^3},
```

a contradiction in both cases.

**Case $`b = s`$.** In the basis $`e_1, e_2, r`$, equation (7) gives

```math
M \equiv
\begin{pmatrix} 1 & n & 0 \\ 0 & 1 & 0 \\ u & v & 1 \end{pmatrix}
\pmod{\rho}, \qquad n = \pm 2, \qquad M r = r + \rho c.
```

In the original basis, $`S r = (\rho, q - 1, \rho)^T = \rho (1, -1, 1)^T`$, so
$`H r = (1, -1, 1)^T`$, giving $`e_1^* H r = 1`$ and $`r^* H r = 2`$. Since
$`M e_1 \equiv e_1 + u r \pmod{\rho}`$ and $`e_1^* S c \equiv -c_2 \pmod{\rho}`$
(with $`c_2`$ unchanged between the two bases), preservation of $`H`$ yields

```math
1 = \langle M e_1, M r \rangle_H
= \langle M e_1, r \rangle_H + (M e_1)^* S c
\equiv 1 + 2u - c_2 \pmod{\rho},
```

so $`c_2 \equiv 2u \pmod{\rho}`$. Expanding $`p(1) = \det(I - M)`$ along the
last column (whose entries are $`-\rho c_1, -\rho c_2, -\rho c_3`$) gives

```math
p(1) \equiv -n u c_2 \rho \equiv -2 n u^2 \rho \pmod{\rho^2}.
```

On the other hand, substituting $`q = 1 - \rho`$ and
$`s \equiv 2 \pmod{\rho^2}`$ into (5) gives $`a \equiv 3 + \rho \pmod{\rho^2}`$
for both $`w = 5`$ and $`w = 9`$, so
$`p(1) = \bar{a} - a \equiv -2\rho \pmod{\rho^2}`$. Comparing the two
expressions forces $`n u^2 \equiv 1 \pmod{5}`$, which is impossible for
$`n = \pm 2`$ because $`\pm 2`$ are nonsquares in $`\mathbb{F}_5`$.

## The norm of an eigenvector

Only three pairs $`(w, b)`$ survive. Substituting (5) into the characteristic
polynomial $`p(X)`$ exhibits an explicit root $`\lambda \in \mathcal{O}`$ with
nonzero derivative $`h = p'(\lambda)`$ in each case. Here
$`\mathcal{N}(z) = |z|^2 |\tau(z)|^2`$ is the field norm from
$`\mathbb{Q}(q)`$ to $`\mathbb{Q}`$:

| $`w`$ | $`b`$ | $`a\bar a`$ | $`\lambda`$ | $`h`$ | $`\mathcal N(h)`$ |
| ---: | ---: | ---: | ---: | :--- | ---: |
| 5 | $`-1`$ | $`32+19s`$ | $`q`$ | $`-4-4q+q^3`$ | 121 |
| 9 | $`-1`$ | $`13+6s`$ | $`q^3`$ | $`-q-q^2`$ | 1 |
| 5 | $`\varphi`$ | $`8+4s`$ | $`-1`$ | $`-1-2q-2q^2`$ | 5 |

### A square modulo five

Pick a primitive eigenvector $`v \in \mathcal{O}^3`$ for $`\lambda`$, meaning
that its coordinates generate the unit ideal. This is possible because
$`\mathcal{O}`$ is norm-Euclidean: write any element of $`\mathbb{Q}(q)`$ as
$`\sum_{j=0}^{4} a_j q^j`$ with $`a_j \in \mathbb{Q}`$, add a common shift in
$`[0, 1]`$ to every $`a_j`$, and round each to the nearest integer. The sum of
squared rounding errors $`\sum c_j^2`$ has mean $`5/12`$ over the shift, so
some shift achieves $`\sum c_j^2 \le 5/12`$. The shift cancels at every
conjugate of $`q`$, and Fourier orthogonality on the remainder $`z`$ gives

```math
2(|z|^2 + |\tau(z)|^2)
= 5 \sum_{j=0}^{4} c_j^2 - \left(\sum_{j=0}^{4} c_j\right)^2
\le \frac{25}{12},
```

so $`\mathcal{N}(z) = |z|^2 |\tau(z)|^2 \le (25/48)^2 < 1`$. Clearing
denominators and dividing out a greatest common divisor of the coordinates
yields a primitive $`v \in \mathcal{O}^3`$.

Set $`m = v^* H v`$. Each off-diagonal pair of $`H`$ contributes a term of the
form $`(q\bar{z} - z)/\rho`$ with $`z \in \mathcal{O}`$, which is integral
because complex conjugation acts trivially modulo $`\rho`$. Hence
$`m \in \mathbb{Z}[s]`$.

In all three rows of the table, $`a\bar{a} > 9`$, so $`|a| > 3`$. Consequently
the remaining two eigenvalues of $`M`$ cannot both lie on the unit circle; since
$`M^{-1}`$ is similar to $`M^*`$, they form a reciprocal conjugate pair
$`\mu, \bar{\mu}^{-1}`$ with $`|\mu| \ne 1`$. Because $`\lambda`$ has modulus
$`1`$, the three eigenvalues are distinct. The eigenvectors for $`\mu`$ and
$`\bar{\mu}^{-1}`$ are $`H`$-null and must pair nontrivially by nonsingularity
of $`H`$, so they span a plane of signature $`(1, 1)`$ orthogonal to $`v`$.
Because $`H`$ has signature $`(2, 1)`$, we must have $`m > 0`$. Meanwhile
$`\tau(H)`$ is positive definite, so $`\tau(m) > 0`$ as well.

In an eigenbasis of $`M`$, the adjugate of $`\lambda I - M`$ has only one
nonzero entry, the product of the other two eigenvalues of $`\lambda I - M`$,
which equals $`p'(\lambda) = h`$. Because the other two eigenvectors span the
$`H`$-orthogonal complement of $`v`$, this adjugate is $`h`$ times the
$`H`$-orthogonal projection onto $`v`$:

```math
\operatorname{adj}(\lambda I - M) = \frac{h}{\rho m}\, v v^* S. \qquad (8)
```

Multiply both sides on the right by $`\operatorname{adj} S`$. Since
$`\det S = \rho(\rho^2 + 2q) = s q \rho`$, the matrix $`(h s q / m) v v^*`$
has entries in $`\mathcal{O}`$. By primitivity of $`v`$, the entries of
$`v v^*`$ generate the unit ideal, and $`s q`$ is a unit in $`\mathcal{O}`$.
Therefore $`m \mid h`$ in $`\mathcal{O}`$, and taking field norms yields

```math
(m\,\tau(m))^2 = \mathcal{N}(m) \mid \mathcal{N}(h).
```

By the table and positivity of both $`m`$ and $`\tau(m)`$, the positive
rational integer $`m\,\tau(m)`$ divides $`1`$, $`1`$, or $`11`$, so
$`m\,\tau(m) \in \{1, 11\}`$. In either case $`m\,\tau(m) \equiv 1 \pmod{5}`$.
Because $`\tau(m) \equiv m \pmod{\rho}`$, we conclude $`m^2 \equiv 1 \pmod{5}`$,
so $`m \equiv \pm 1 \pmod{\rho}`$—a nonzero square in $`\mathbb{F}_5`$.

### A nonsquare modulo five

We now evaluate $`m`$ modulo $`\rho`$ directly from the braid action and obtain
a nonsquare in each case.

**Case $`b = -1`$.** Here $`\lambda \in \{q, q^3\}`$ reduces to
$`1 \pmod{\rho}`$. On the quotient, $`N \bmod \rho`$ has trace $`-1`$ and
determinant $`1`$, so $`\det(I - N) \equiv 3 \not\equiv 0 \pmod{5}`$ and $`1`$
is not an eigenvalue of $`N \bmod \rho`$. Therefore $`v`$ maps to zero in the
quotient, meaning $`v = c r + \rho u`$ with $`c \not\equiv 0 \pmod{\rho}`$ by
primitivity. Since $`H r = (1, -1, 1)^T`$ is integral and $`r^* H r = 2`$,
expanding $`m = v^* H v`$ gives $`m \equiv 2 c^2 \pmod{\rho}`$, a nonsquare in
$`\mathbb{F}_5`$.

**Case $`b = \varphi`$.** Here $`\lambda = -1`$. Since $`M`$ acts as the
identity on the radical $`r`$ modulo $`\rho`$, the vector $`v`$ cannot reduce
to a multiple of $`r`$. Its image in the quotient is therefore a nonzero
eigenvector of $`N \equiv -T^n \pmod{\rho}`$ for the eigenvalue $`-1`$, which
must be $`(c, 0)^T`$ with $`c \not\equiv 0 \pmod{\rho}`$ by (7).

Compare the induced action of both sides of (8) on the quotient modulo
$`\rho`$. Because $`-I - M`$ is block lower triangular modulo $`\rho`$ with
diagonal blocks $`T^n - I`$ and $`-2`$, its adjugate induces

```math
-2\operatorname{adj}(T^n - I) = 2n E_{12},
```

where $`E_{12}`$ is the matrix unit with $`1`$ in the top-right entry. On the
right-hand side, $`h = -1 - 2q - 2q^2 = -5 + 6\rho - 2\rho^2`$, so
$`h/\rho \equiv 1 \pmod{\rho}`$, while $`v v^* S`$ induces
$`(c, 0)^T (c, 0) J = -c^2 E_{12}`$. Equating the two sides of (8) gives
$`2n \equiv -c^2 / m \pmod{\rho}`$, hence $`m \equiv -c^2 / (2n) \pmod{5}`$.
Since $`n = \pm 1`$, we have $`-1/(2n) \equiv \pm 2 \pmod{5}`$, again a
nonsquare in $`\mathbb{F}_5`$.

These contradictions complete the proof of Theorem 2. $`\square`$

## Bounding the writhe

*Proof of Theorem 1.* Suppose $`K`$ has braid index at most four and
$`V_K(t) = 1`$. If $`K`$ is presented on fewer than four strands, add one
strand at a time with a single positive crossing (Markov stabilization), which
preserves the knot type, to obtain a four-braid presentation.

Let $`\beta`$ be any four-braid of writhe $`w`$ closing to $`K`$. By Theorem 2,
if $`|w| > 3`$, then $`|w| \ge 17`$. Mirror $`\beta`$ if necessary so that
$`w \ge 17`$, and evaluate at

```math
\theta = \frac{2\pi}{3w}, \qquad x = e^{i\theta}, \qquad t = x^2.
```

Then $`\theta \le 2\pi / 51 < 1/8`$, so

```math
2 \ge d = 2\cos\theta \ge 2 - \theta^2 > 1.98.
```

In particular $`d^2 > 2`$, so both $`A`$ and $`B`$ are unitary in suitable
bases. Rescale each matrix by $`x^{-w}`$. Since $`w`$ is odd and
$`x^{-w} = e^{-2\pi i / 3}`$, the rescaled matrices $`x^{-w} A`$ and
$`x^{-w} B`$ have determinants

```math
u = (-t)^w x^{-3w} = -x^{-w} = e^{i\pi/3}
\qquad \text{and} \qquad
(-t)^w x^{-2w} = -1,
```

respectively. Write their traces as $`Z = X + iY`$ and $`im`$. Because
$`x^{-w} B`$ is $`2 \times 2`$ unitary of determinant $`-1`$, its eigenvalues
have the form $`r, -\bar{r}`$ with $`|r| = 1`$, so $`m`$ is real with
$`|m| \le 2`$.

Multiplying (2) (with $`V_K(t) = 1`$) by $`x^{-2w} = u^2`$ and using
$`x^{-w} = -u`$ gives $`g Z + im = d u^2 + f u`$. Taking real and imaginary
parts (with $`u = \frac{1}{2} + i\frac{\sqrt{3}}{2}`$ and
$`u^2 = -\frac{1}{2} + i\frac{\sqrt{3}}{2}`$) yields

```math
X = \frac{f - d}{2g}, \qquad
Y \ge \frac{\sqrt{3}(f + d) - 4}{2g}.
```

From the identity $`(f \pm d) / g = d^2 - 2 \pm 1/(d \pm 1)`$ and
$`1.98 < d \le 2`$, we obtain $`0 < X \le 1/2`$ and

```math
2Y > 1.73\left(1.92 + \frac{1}{3}\right) - 1.37 > \frac{5}{2}.
```

Thus $`Y / X > 5/2 > \sqrt{3}`$, so $`\pi/3 < \arg Z < \pi/2`$. It follows that
$`2\pi/3 < \arg(\bar{u} Z^3) < 7\pi/6`$, making
$`\operatorname{Re}(\bar{u} Z^3) < 0`$. Already $`18|Z|^2 > 18 Y^2 > 27`$, so
(3) gives $`D(Z, u) > 0`$, contradicting (4).

Hence every four-braid closing to $`K`$ has $`|w| \le 3`$, i.e.,
$`w \in \{\pm 1, \pm 3\}`$. The four specializations following (1) then force
$`P_K(v, z) = 1`$. The converse holds immediately by the Jones specialization
$`V_K(t) = P_K(t, x - x^{-1})`$. $`\square`$

## References

1. Vaughan F. R. Jones, "A polynomial invariant for knots via von Neumann
   algebras," *Bulletin of the American Mathematical Society* **12**(1) (1985),
   103–111.
2. Vaughan F. R. Jones, "Ten problems," in *Mathematics: Frontiers and
   Perspectives*, American Mathematical Society, Providence, 2000, 79–91.
3. Dmitriy Korzun, Elena Lanina, and Alexey Sleptsov,
   "[Closed 4-braids and the Jones unknot conjecture][kls],"
   *Annales de l'Institut Henri Poincaré D* **13**(4) (2026), 711–746.
   [arXiv:2402.02553](https://arxiv.org/abs/2402.02553).
4. Tamás Kálmán, "Meridian twisting of closed braids and the Homfly
   polynomial," equations (2)–(3).
   [arXiv:0803.0103](https://arxiv.org/abs/0803.0103).
5. A. Stoimenow, "[Properties of closed 3-braids][stoimenow],"
   equation (19) and Section 4.5.1 on recovering the Burau trace for
   four strands.
6. Craig C. Squier, "[The Burau representation is unitary][squier],"
   *Proceedings of the American Mathematical Society* **90** (1984),
   199–202.

[ref]: #references
[kls]: https://ems.press/journals/aihpd/articles/14299028
[stoimenow]: https://stoimenov.net/stoimeno/homepage/papers/mwf.pdf#page=25
[squier]: https://doi.org/10.1090/S0002-9939-1984-0727232-8

## Lean formalization

**Status:** Complete (verified end-to-end with no `sorry`).

[`lean/FourBraid.lean`](../../lean/FourBraid.lean) proves both Theorem 1
(`jonesIffHomflyOnFourBraids`) and Theorem 2 (`tenthRootWritheResidues`), with
all supporting lemmas in [`lean/FourBraid`](../../lean/FourBraid). It works
with closed braids up to Markov equivalence, characterizing the HOMFLY-PT and
Jones polynomials axiomatically as any Markov-invariant functions satisfying
the skein relation and taking the value $`1`$ on the unknot (without
constructing them from scratch).

The formal proof of Theorem 2 differs from the one above in a few details. It
treats negative writhes with the inverse braid rather than the mirror image,
and it gets a primitive eigenvector from the fact that $`\mathcal{O}`$ is a
principal ideal domain rather than from the rounding argument.

```lean
/-- A link invariant of closed braids that equals `1` on the unknot and
satisfies the oriented skein relation `v⁻¹ P₊ - v P₋ = z P₀`. -/
structure IsSkeinInvariant {R : Type*} [CommRing R] (v : Rˣ) (z : R)
    (P : Braid → R) : Prop where
  markov : ∀ b c, MarkovEquiv b c → P b = P c
  unknot : P unknot = 1
  skein : ∀ (n : ℕ) (w₁ w₂ : List (Fin n × Bool)) (i : Fin n),
    ((v⁻¹ : Rˣ) : R) * P ⟨n, w₁ ++ (i, true) :: w₂⟩ -
      v * P ⟨n, w₁ ++ (i, false) :: w₂⟩ = z * P ⟨n, w₁ ++ w₂⟩

/-- **Theorem 1.** (A braid `⟨n, w⟩` has `n + 1` strands.) -/
def JonesIffHomflyOnFourBraids : Prop :=
  ∀ (P : Braid → Homfly) (V : Braid → LaurentPolynomial ℤ),
    IsHomflyPT P → IsJones V → ∀ b : Braid, b.1 ≤ 3 → IsKnot b →
      (V b = 1 ↔ P b = 1) ∧
        (b.1 = 3 → V b = 1 → writhe b ∈ ({-3, -1, 1, 3} : Set ℤ))

/-- **Theorem 2.** -/
def TenthRootWritheResidues : Prop :=
  ∀ V : Braid → LaurentPolynomial ℤ, IsJones V →
    ∀ b : Braid, b.1 = 3 → IsKnot b →
      ∀ x : ℂˣ, IsPrimitiveRoot ((x : ℂ) ^ 2) 10 →
        eval₂ (Int.castRingHom ℂ) x (V b) = 1 →
          writhe b % 20 ∈ ({1, 3, 17, 19} : Set ℤ)

theorem tenthRootWritheResidues : TenthRootWritheResidues

theorem jonesIffHomflyOnFourBraids : JonesIffHomflyOnFourBraids
```
