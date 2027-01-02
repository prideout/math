---
date: 2026-12-19
pdf: true
unlisted: true
abstract: >-
  We prove that the prime twelve-crossing knot $12n_{846}$ has infinite
  topological concordance order: for every integer $m \ge 1$, the oriented
  connected sum of $m$ copies of $12n_{846}$ bounds no locally flat properly
  embedded disk in the four-ball, and in particular is neither smoothly slice
  nor ribbon. This case was left undetermined by Collins, and a preprint of Wang
  settled it earlier by a closely related argument. Using the Kirk–Livingston
  twisted Alexander slice obstruction on the five-fold cyclic branched cover,
  whose first homology is $\mathbb{F}_{701}^2$ with deck eigenvalues $210$ and
  $464$ of order five, we reduce the cyclotomic ring modulo
  $2803 = 4 \cdot 701 - 1$ so that complex conjugation descends to the Frobenius
  automorphism. An exact finite-field calculation across the $140$ cosets of the
  order-five subgroup $H \subset \mathbb{F}_{701}^\times$ shows that a single
  norm-one root detects precisely the coset $H$ with multiplicity one on each
  eigencharacter axis. For any $m \ge 1$, the resulting coset-parity conditions
  on two orthogonal subspaces of $\mathbb{F}_{701}^m$ force $-1 \in H$,
  contradicting that $H$ has odd order.
---

# The Topological Concordance Order of 12n846

- [Introduction](#introduction)
- [Proof sketch](#proof-sketch)
- [A finite-field norm test](#a-finite-field-norm-test)
- [Five-fold cover and twisted determinants](#five-fold-cover-and-twisted-determinants)
- [Obstruction for arbitrary multiplicity](#obstruction-for-arbitrary-multiplicity)
- [References](#references)
- [Lean formalization](#lean-formalization)

## Introduction

An oriented knot $`K \subset S^3 = \partial B^4`$ is *topologically slice* if
it is the boundary of a locally flat properly embedded disk $`D \subset B^4`$.
Under oriented connected sum $`\#`$, equivalence classes of knots modulo
topologically slice knots form an abelian group, the *topological knot
concordance group*. The **topological concordance order** of $`K`$ is the
smallest integer $`m \ge 1`$ such that the $`m`$-fold connected sum
$`J_m = \#^m K`$ is topologically slice, or $`\infty`$ if no such $`m`$ exists.

**Theorem 1** [[5]][ref]. Let $`K`$ be the oriented prime knot $`12n_{846}`$
(given by the 12-crossing diagram below). For every integer $`m \ge 1`$, the
oriented connected sum $`J_m = \#^m K`$ does not bound a locally flat properly
embedded disk in the standard $`B^4`$. Thus $`12n_{846}`$ has infinite
topological concordance order.

In particular, no positive multiple of $`12n_{846}`$ (with either common choice
of mirror and orientation) is smoothly slice or ribbon, since every smooth
slice disk is locally flat.

![A 12-crossing diagram of the knot 12n846](figure1.svg)

*Figure 1. The 12-crossing diagram of $`12n_{846}`$ (Hoste–Thistlethwaite
notation).*

Less formally, taking connected sums of a knot with itself can sometimes cancel
knottedness in four dimensions: for instance, the figure-eight knot is not
slice, yet the connected sum of two copies of it is ribbon, giving it
concordance order $`2`$. Determining whether a low-crossing knot has finite or
infinite concordance order is often subtle. In a study of the concordance orders
of knots up to $`12`$ crossings [[1, §§8.1–8.2]][ref], $`12n_{846}`$ was left
undetermined, with the large character prime $`q = 701`$ in its five-fold
branched cover singled out as the main computational obstacle; the smooth
question was also listed in [[4, p. 12]][ref]. Theorem 1 settles both the
topological and smooth orders at once.

Theorem 1 was proved earlier in the preprint [[5]][ref], and the proof below is
closely related to that one. Both apply the same slice obstruction to the
five-fold branched cover, reduce the twisted determinants modulo the prime
$`2803`$, and finish with a parity argument. They differ in how they rule out
the last case: the proof in [[5]][ref] evaluates a mixed character at a second
point, while the proof below needs only one point and the characters on the two
eigenaxes.

## Proof sketch

We combine the twisted Alexander slice obstruction [[2]][ref], [[3]][ref] with a
finite-field reduction and a pure linear-algebraic parity argument that rules
out all $`m \ge 1`$ simultaneously:

1. **Five-fold branched cover (Lemma 2).** From the Wirtinger presentation of
   $`12n_{846}`$, the first homology of its five-fold cyclic branched cover
   $`B_5(K)`$ is $`\mathbb{F}_{701}^2`$. The deck transformation acts on the
   character space with eigenvalues $`\alpha = 210`$ and
   $`\beta = 464 = \alpha^{-1}`$ of order $`5`$, generating the subgroup
   $`H = \{1, 89, 210, 464, 638\} \subset \mathbb{F}_{701}^\times`$.
2. **Norm test at a finite prime (Lemma 1).** Choose the prime
   $`\ell = 2803 = 4 \cdot 701 - 1`$. Because $`\ell \equiv 3 \pmod 4`$ and
   $`\ell \equiv -1 \pmod{701}`$, reducing $`\mathbb{Z}[\zeta_{701}]`$ into the
   quadratic field $`L = \mathbb{F}_{2803}[\iota]/(\iota^2 + 1)`$ turns complex
   conjugation into the Frobenius map $`x \mapsto x^\ell`$. At a norm-one root
   $`r \in L \setminus \{1\}`$, any twisted Alexander polynomial that is a norm
   $`f \cdot f^*`$ (up to units and powers of $`t - 1`$) must have **even**
   multiplicity at $`t = r`$.
3. **Finite determinant calculation (Lemmas 3 and 4).** On $`J_m = \#^m K`$,
   the localized twisted Alexander polynomial factors into one $`55 \times 55`$
   determinant $`D(c_i, d_i)`$ per summand. An exact calculation over the
   $`140`$ cosets of $`H`$ in $`\mathbb{F}_{701}^\times`$ shows that along
   either eigencharacter axis, $`\rho D`$ is nonzero everywhere and has
   multiplicity $`1`$ at $`t = r`$ on $`H`$ and $`0`$ off $`H`$.
4. **Linear algebra kills every $`m \ge 1`$.** If $`J_m`$ were topologically
   slice, the annihilator of the deck-invariant metabolizer would split into
   two orthogonal subspaces $`U, V = U^\perp \subseteq \mathbb{F}_{701}^m`$
   with $`\dim U + \dim V = m`$, in which every vector has an even number of
   coordinates in $`H`$ (and hence even support size). Counting support sizes
   over affine hyperplanes forces $`2 \dim U \le m`$ and $`2 \dim V \le m`$,
   so both are equalities and the coordinates of $`U`$ pair up proportionally.
   A pair-supported vector $`(1, h) \in U`$ forces $`h \in H`$, while the
   orthogonal vector $`(1, -h^{-1}) \in V`$ forces $`-h^{-1} \in H`$, putting
   $`-1 \in H`$—impossible since $`|H| = 5`$ is odd.

## A finite-field norm test

For a knot $`J`$, let $`X`$ be its exterior, $`X_p`$ its connected $`p`$-fold
cyclic cover, and $`B_p(J)`$ the corresponding branched cover of $`S^3`$, with
$`G = H_1(B_p(J); \mathbb{Z})`$. For an odd prime $`q \ne p`$, put
$`\zeta = e^{2\pi i / q}`$, $`E = \mathbb{Q}(\zeta)`$, and
$`\Lambda = E[t^{\pm 1}]`$, equipped with the involution $`*`$ sending
$`\zeta \mapsto \zeta^{-1}`$ and $`t \mapsto t^{-1}`$. Each character
$`\chi : G \to \mathbb{F}_q`$ defines a twisted coefficient system
$`\Lambda_\chi`$ on $`X_p`$ whose first homology order (up to units of
$`\Lambda`$) is the twisted Alexander polynomial $`\Delta_\chi`$.

**Theorem** ([[2, Theorem 6.2]][ref]; [[3, Theorem 8.1]][ref]). *If $`J`$ is
topologically slice, there is a deck-invariant subgroup $`A \subset G`$ equal
to its own orthogonal complement under the nonsingular linking form
$`G \times G \to \mathbb{Q}/\mathbb{Z}`$ such that for every character
$`\chi : G \to \mathbb{F}_q`$ vanishing on $`A`$,*

```math
\Delta_\chi = \lambda t^j f \cdot f^* \cdot (t - 1)^e
```

*for some $`\lambda \in E^\times`$, $`j \in \mathbb{Z}`$, $`f \in \Lambda`$,
and $`e \in \{0, 1\}`$.*

Now fix the primes $`p = 5`$, $`q = 701`$, and $`\ell = 2803 = 4q - 1`$, and
write $`R = \Lambda[(t - 1)^{-1}]`$. Since $`\ell \equiv 3 \pmod 4`$, the
quotient $`L = \mathbb{F}_\ell[\iota]/(\iota^2 + 1)`$ is a field. Take

```math
z = 717 + 924\iota, \qquad r = 1344 + 2763\iota \in L.
```

Direct powering in $`L`$ verifies $`z^q = 1`$ with $`z \ne 1`$, and
$`r^{\ell + 1} = 1344^2 + 2763^2 = 1`$ with $`r \ne 1`$. Sending
$`\zeta \mapsto z`$ defines a surjective ring homomorphism
$`\rho : \mathbb{Z}[\zeta] \to L`$. Because $`z^\ell = z^{-1}`$, $`\rho`$
intertwines complex conjugation with the Frobenius map $`x \mapsto x^\ell`$;
extend $`\rho`$ coefficientwise to Laurent polynomials.

**Lemma 1.** Let $`P \in \mathbb{Z}[\zeta][t^{\pm 1}]`$ have nonzero reduction
$`\rho(P)`$. If $`P`$ is associated in $`R`$ to $`f \cdot f^*`$ for some
$`f \in \Lambda`$, then $`\mathrm{ord}_{t = r}\, \rho(P)`$ is even.

*Proof.* Localize $`\mathbb{Z}[\zeta]`$ at $`\ker \rho`$ to obtain a local ring
$`O`$ preserved by conjugation. Modulo $`\ell`$, the $`q`$-th cyclotomic
polynomial is square-free (as $`\ell \nmid q`$), so the maximal ideal of $`O`$
is $`\ell O`$, and every nonzero element of $`O`$ is a unit times a power of
$`\ell`$. Scale $`f`$ by a power of $`\ell`$ so its coefficients lie in $`O`$
with at least one unit.

The units of $`R`$ have the form $`c t^a (t - 1)^b`$ with $`c \in E^\times`$.
Writing $`P = c t^a (t - 1)^b f f^*`$ and clearing any negative power of
$`t - 1`$ to the left, both sides (excluding $`c`$) lie in $`O[t^{\pm 1}]`$
with nonzero reduction mod $`\ell O`$, forcing $`c \in O^\times`$. Reducing
modulo $`\ell O`$ yields an equality in $`L[t^{\pm 1}]`$. Under the induced
involution, $`t - r`$ maps to $`t^{-1} - r^\ell = t^{-1} - r^{-1}`$, an
associate of $`t - r`$. Hence $`\rho(f)`$ and $`\rho(f^*)`$ have the same order
at $`t = r`$, while $`t`$ and $`t - 1`$ have order $`0`$ since $`r \ne 0, 1`$.
$`\square`$

## Five-fold cover and twisted determinants

The 12-crossing planar diagram of $`12n_{846}`$ in Figure 1 has PD rows
$`[A, B, C, D]`$ (counterclockwise, with understrand $`A \to C`$ and overstrand
$`B \leftrightarrow D`$) and corresponding Wirtinger triples $`(a, b, g)`$
(relator $`x_a x_b x_a^{-1} x_g^{-1} = 1`$ on strands $`0, \dots, 11`$):

| PD row | $`(a, b, g)`$ | PD row | $`(a, b, g)`$ |
| :--- | :--- | :--- | :--- |
| `[1, 7, 2, 6]` | $`(2, 0, 11)`$ | `[18, 13, 19, 14]` | $`(6, 8, 9)`$ |
| `[12, 4, 13, 3]` | $`(1, 6, 5)`$ | `[15, 24, 16, 1]` | $`(11, 7, 8)`$ |
| `[14, 5, 15, 6]` | $`(2, 6, 7)`$ | `[2, 17, 3, 18]` | $`(8, 0, 1)`$ |
| `[7, 16, 8, 17]` | $`(8, 2, 3)`$ | `[4, 20, 5, 19]` | $`(9, 2, 1)`$ |
| `[22, 10, 23, 9]` | $`(4, 11, 10)`$ | `[10, 22, 11, 21]` | $`(10, 5, 4)`$ |
| `[20, 12, 21, 11]` | $`(5, 10, 9)`$ | `[8, 24, 9, 23]` | $`(11, 4, 3)`$ |

Dropping the twelfth (redundant) Wirtinger relation and lifting to the $`5`$-fold
cyclic branched cover with meridian $`\mu = x_{11}`$ killed gives $`55`$
generators $`e_{j, k}`$ ($`0 \le j < 11`$, $`k \in \mathbb{Z}/5\mathbb{Z}`$,
with $`e_{11, k} = 0`$) and $`55`$ relations

```math
e_{a, k} + e_{b, k + 1} - e_{a, k + 1} - e_{g, k} = 0.
```

**Lemma 2.** The group $`G_K = H_1(B_5(K); \mathbb{Z})`$ is isomorphic to
$`\mathbb{F}_{701}^2`$. Its character space $`\mathrm{Hom}(G_K, \mathbb{F}_{701})`$
has a basis $`U_0, V_0`$ on which the deck shift acts by $`\alpha = 210`$ and
$`\beta = 464 = \alpha^{-1}`$, respectively.

*Proof.* Exact elimination on the $`55 \times 55`$ lifted relation matrix $`M`$
gives $`\det M = 491401 = 701^2`$. Setting $`U_0(e_{j, k}) = u_j \alpha^k`$ and
$`V_0(e_{j, k}) = v_j \beta^k`$ using the strand vectors ($`j = 0, \dots, 11`$)

```math
\begin{aligned}
u &= (116, 674, 566, 539, 540, 541, 650, 681, 6, 2, 1, 0), \\ 
v &= (526, 26, 135, 161, 162, 163, 55, 168, 141, 2, 1, 0),
\end{aligned}
```

direct substitution verifies $`(1 - h) w_a + h w_b - w_g \equiv 0 \pmod{701}`$
on all twelve triples for $`(w, h) = (u, \alpha), (v, \beta)`$. Since
$`\alpha`$ and $`\beta`$ are distinct elements of order $`5`$ and
$`u_{10} = v_{10} = 1`$, $`U_0`$ and $`V_0`$ are independent and map $`G_K`$
surjectively—hence isomorphically, by the determinant—onto
$`\mathbb{F}_{701}^2`$. $`\square`$

Write $`(c, d)`$ for the character $`c U_0 + d V_0`$. Let $`S`$ be the
$`5 \times 5`$ cyclic shift matrix with $`1`$s on the superdiagonal and $`t`$
in entry $`(4, 0)`$, and put

```math
X_j(c, d) = \mathrm{diag}_{0 \le k < 5}
  \bigl(\zeta^{c u_j \alpha^k + d v_j \beta^k}\bigr)\, S.
```

Form the $`55 \times 55`$ Fox-derivative matrix $`F(c, d)`$ whose $`i`$-th block
row (for the $`i`$-th Wirtinger triple $`(a, b, g)`$, $`0 \le i < 11`$) places
blocks $`I - X_g`$ in column $`a`$, $`X_a`$ in column $`b`$, and $`-I`$ in
column $`g`$ (omitting column $`11`$), and set
$`D(c, d) = \det F(c, d) \in \mathbb{Z}[\zeta][t]`$.

**Lemma 3.** The branched-cover homology of $`J_m = \#^m K`$ decomposes
deck-equivariantly and orthogonally into $`m`$ copies of $`G_K`$. In the
resulting character coordinates $`(c_i, d_i)_{i=1}^m`$, set
$`P_\chi = \prod_{i=1}^m D(c_i, d_i)`$. Whenever $`P_\chi \ne 0`$, the twisted
homology is torsion and $`\Delta_\chi`$ is associated to $`P_\chi`$ in $`R`$.

*Proof sketch.* The $`5`$-fold branched cover of a connected sum is the
connected sum of the branched covers, so both first homology and the linking
form split orthogonally across the $`m`$ summands. Gluing exteriors along a
common meridian $`\mu`$ identifies all copies of $`x_{11}`$, giving $`11m`$
remaining generators and $`11m`$ relations. Over $`R`$, the common meridian
boundary block $`S - I`$ has invertible determinant $`t - 1`$, so projecting
away from it yields a block-diagonal presentation with blocks $`F(c_i, d_i)`$
and determinant $`P_\chi`$. $`\square`$

Let $`H = \langle \alpha \rangle = \{1, 89, 210, 464, 638\} \subset \mathbb{F}_{701}^\times`$.
Conjugating every $`X_j`$ by $`S`$ shifts the diagonal entries cyclically and
cancels in the determinant, giving the orbit invariance
$`D(hc, h^{-1}d) = D(c, d)`$ for all $`h \in H`$.

**Lemma 4.** For every $`s \in \mathbb{F}_{701}`$, both $`\rho D(s, 0)`$ and
$`\rho D(0, s)`$ are nonzero in $`L[t]`$, and each has multiplicity at
$`t = r`$ equal to $`1`$ if $`s \in H`$ and $`0`$ otherwise.

*Verification.* Let $`T`$ be the $`140`$ least positive representatives of the
cosets of $`H`$ in $`\mathbb{F}_{701}^\times`$. The standalone standard-library
script [`scripts/0008/check_12n846.py`](../../scripts/0008/check_12n846.py)
re-derives the Wirtinger triples, checks $`\det M = 701^2`$ in exact rational
arithmetic, and evaluates $`P_s = \rho D(s, 0)`$ and $`P_s = \rho D(0, s)`$
across all $`s \in T \cup \{0\}`$ in $`L`$ (using row-multilinearity for the
formal derivative $`P'_1(r)`$), giving on **both** axes:

| Quantity | Value in $`L = \mathbb{F}_{2803}[\iota]/(\iota^2 + 1)`$ |
| :--- | :--- |
| $`P_0(r)`$ | $`2704 + 2627\iota`$ |
| $`P_1(r)`$ | $`0`$ |
| $`P'_1(r)`$ | $`272 + 2441\iota`$ |
| $`\prod_{s \in T \setminus \{1\}} P_s(r)`$ | $`2428 + 1629\iota`$ |

The nonzero product rules out all cosets outside $`H`$, the nonzero derivative
shows the root at $`s = 1`$ is simple, and orbit invariance extends both facts
to every coset of $`H`$. Crucially, since $`|H| = 5`$ is odd, $`-1 \notin H`$,
so the root $`r`$ distinguishes $`H`$ from $`-H`$. $`\square`$

## Obstruction for arbitrary multiplicity

*Proof of Theorem 1.* Suppose $`m \ge 1`$ and $`J_m = \#^m K`$ bounds a locally
flat properly embedded disk in $`B^4`$. Apply the Kirk–Livingston obstruction
with $`p = 5`$ and $`q = 701`$. By Lemmas 2 and 3, $`G = H_1(B_5(J_m); \mathbb{Z})`$
is a $`2m`$-dimensional $`\mathbb{F}_q`$-vector space carrying a nonsingular
symmetric bilinear linking form preserved by the deck generator $`\tau`$.

Transporting the form to the dual $`G^\vee`$, the annihilator
$`C = \{\chi \in G^\vee : \chi(A) = 0\}`$ of the deck-invariant metabolizer
$`A = A^\perp`$ is a $`\tau`$-invariant, totally isotropic subspace of
dimension $`m`$. Projecting onto the two distinct deck eigenspaces splits
$`C = (U \times 0) \oplus (0 \times V)`$ for subspaces
$`U, V \subseteq \mathbb{F}_q^m`$ with $`\dim U + \dim V = m`$. Because neither
eigenvalue satisfies $`\lambda^2 = 1`$, each eigenline in a single copy of
$`G_K`$ is isotropic, so the cross pairing between $`U_0`$ and $`V_0`$ is a
fixed nonzero scalar across all $`m`$ identical summands. Total isotropy and
dimension counting therefore give

```math
V = U^\perp \qquad \text{for the standard dot product on } \mathbb{F}_q^m.
```

Now take any $`w \in U`$ (or $`w \in V`$) and consider the corresponding axis
character $`\chi`$. By Lemma 4, every factor $`\rho D(w_i, 0)`$ (or
$`\rho D(0, w_i)`$) is nonzero, so $`\rho(P_\chi) \ne 0`$. By Lemma 3, the
Kirk–Livingston theorem, and Lemmas 1 and 4,

```math
0 \equiv \mathrm{ord}_{t = r}\, \rho(P_\chi)
  = \#\{i : w_i \in H\} \pmod 2.
```

Applying this to every nonzero scalar multiple $`c w`$ ($`c \in \mathbb{F}_q^\times`$)
shows that every nonzero coset of $`H`$ appears an even number of times among
the entries of $`w`$. In particular, the support size $`|\mathrm{supp}(w)|`$ is
even for every vector in $`U`$ and every vector in $`V`$.

**Claim (Even-support dimension bound).** *Let $`W \subseteq \mathbb{F}_q^m`$
($`q`$ odd) be a subspace of dimension $`d`$ whose vectors all have even
support size. Then $`2d \le m`$, and equality holds only if no coordinate
vanishes identically on $`W`$ and the coordinate functionals partition into
$`d`$ proportional pairs with independent representatives.*

*Proof of claim.* Group the nonzero coordinate functionals on $`W`$ into
proportionality classes. Fix a class representative $`L_0`$ and sum
$`|\mathrm{supp}(w)|`$ over the affine hyperplane $`\{w \in W : L_0(w) = 1\}`$.
Every summand is even, so the total is even. On the other hand, each coordinate
functional in the class of $`L_0`$ is nonzero on all $`q^{d-1}`$ points of the
hyperplane (an **odd** contribution since $`q`$ is odd), whereas any functional
linearly independent of $`L_0`$ is nonzero on $`(q - 1) q^{d-2}`$ points (an
**even** contribution for $`d \ge 2`$, while no such functional exists when
$`d = 1`$). Thus every proportionality class has even size (at least $`2`$). Because the coordinate functionals span $`W^\vee`$,
there are at least $`d`$ classes, giving $`2d \le m`$. Equality leaves no room
for zero coordinates or classes of size $`\ge 4`$, forcing exactly $`d`$
classes of size $`2`$ whose representatives form a basis of $`W^\vee`$.

Applying the claim to both $`U`$ and $`V`$ gives $`2 \dim U \le m`$ and
$`2 \dim V \le m`$. Since $`\dim U + \dim V = m`$, both bounds are equalities
(in particular $`m`$ is even). Pick one proportional pair of coordinates
$`(i, j)`$ for $`U`$, so $`u_j = h u_i`$ for all $`u \in U`$ and some fixed
$`h \in \mathbb{F}_q^\times`$. Because class representatives form a basis of
$`U^\vee`$, there is a vector in $`U`$ supported exclusively on $`\{i, j\}`$
with entries $`(1, h)`$; evenness of its $`H`$-count forces $`h \in H`$. But
then the vector supported exclusively on $`\{i, j\}`$ with entries
$`(1, -h^{-1})`$ is orthogonal to every vector in $`U`$ (since
$`1 \cdot u_i + (-h^{-1})(h u_i) = 0`$), so it lies in $`V = U^\perp`$.
Evenness of its $`H`$-count forces $`-h^{-1} \in H`$. Multiplying gives
$`-1 = (-h^{-1}) h \in H`$, contradicting that $`H`$ has odd order $`5`$ in
odd characteristic. $`\square`$

## References

1. Julia Collins, "[On the concordance orders of
   knots](https://arxiv.org/abs/1206.0669)," PhD thesis, University of
   Edinburgh (2012), Chapter 8 (§§8.1–8.2).
2. Paul Kirk and Charles Livingston, "[Twisted Alexander invariants,
   Reidemeister torsion, and Casson–Gordon
   invariants](https://doi.org/10.1016/S0040-9383(98)00039-1)," *Topology*
   **38**(3) (1999), 635–661.
3. Chris Herald, Paul Kirk, and Charles Livingston, "[Metabelian
   representations, twisted Alexander polynomials, knot slicing, and
   mutation](https://arxiv.org/abs/0804.1355)," *Mathematische Zeitschrift*
   **265**(4) (2010), 925–949.
4. Francesco Donatone, Marc Kegel, Lukas Lewark, and Paula Truöl, "[The Conway
   knot has infinite concordance order](https://arxiv.org/abs/2606.30422v2),"
   preprint (2026), p. 12.
5. Zhonghan Wang, "[The knot 12n846 has infinite topological concordance
   order](https://github.com/Wangzhonghan311/12n846/releases/tag/v1.0.0),"
   preprint, version 1.0.0 (2026).

[ref]: #references

## Lean formalization

**Status:** Partial. Theorem 1 is proved on the assumption of the
Kirk–Livingston slice theorem [[2]][ref], [[3]][ref] combined with Lemma 3 (no
`sorry` and no axioms beyond Lean's standard three).

[`lean/Concordance.lean`](../../lean/Concordance.lean) states Theorem 1
(`InfiniteTopologicalOrder12n846`) for a polygonal representative of
$`J_m = \#^m(12n_{846})`$ in $`\partial \mathbb{R}^4_+`$ and proves it from the
hypothesis `KirkLivingston m` for every $`m \ge 1`$. The modules in
[`lean/Concordance/`](../../lean/Concordance/) prove the rest of the note:

- Lemma 1 (`norm_test`), via the localization of $`\mathbb{Z}[\zeta]`$ at
  $`\ker \rho`$, a discrete valuation ring;
- Lemma 2 (`lemma2`), for $`G_K`$ defined as the cokernel of the lifted
  relation matrix, with its deck shift and the characters $`U_0`$, $`V_0`$;
- the orbit invariance of $`D`$ and Lemma 4 (`lemma4U`, `lemma4V`), by a
  verified elimination that the Lean kernel runs for each of the $`140`$ coset
  representatives on both axes, without `native_decide`;
- the proof of Theorem 1 from these lemmas (`obstruction`), including the
  coset-parity claim (`no_orthogonal_coset_parity_pair`).

**Assumed:** `KirkLivingston m` says that if $`J_m`$ bounds a locally flat
disk, then there are a symmetric, nonsingular, deck-invariant form
$`B : G_K \times G_K \to \mathbb{Q}/\mathbb{Z}`$ and a deck-invariant subgroup
$`A \subseteq G_K^m`$, equal to its orthogonal complement under the sum of
$`m`$ copies of $`B`$, such that $`P_\chi`$ is associated in $`R`$ to some
$`f \cdot f^*`$ for every nonzero character $`\chi`$ vanishing on $`A`$ with
$`P_\chi \ne 0`$. This follows from the slice theorem and Lemma 3, whose
content (that $`G_K`$ is $`H_1(B_5(K); \mathbb{Z})`$, that $`B_5(J_m)`$ has
homology $`G_K^m`$ with the orthogonal sum of linking forms, and that
$`\Delta_\chi`$ is associated to $`P_\chi`$) is not formalized. Lean refutes
the conclusion of `KirkLivingston m`, so the hypothesis is equivalent to
Theorem 1 for $`J_m`$: what is checked is that these inputs imply Theorem 1.

```lean
def KirkLivingston (m : ℕ) : Prop :=
  (∃ f : Disk → HalfSpace, SliceDisk m f) →
    ∃ (B : GK →+ GK →+ QZ) (A : AddSubgroup (Fin m → GK)),
      (∀ x y, B x y = B y x) ∧
      (∀ x, (∀ y, B x y = 0) → x = 0) ∧
      (∀ x y, B (τ x) (τ y) = B x y) ∧
      (∀ x ∈ A, (fun i ↦ τ (x i)) ∈ A) ∧
      (∀ x, x ∈ A ↔ ∀ y ∈ A, ∑ i, B (x i) (y i) = 0) ∧
      ∀ χ : (Fin m → GK) →+ ZMod 701, χ ≠ 0 → (∀ x ∈ A, χ x = 0) →
        Pchi χ ≠ 0 → IsNormUpToUnits ((Pchi χ).map (algebraMap O K))

/-- **Theorem 1:** No positive connected sum `#^m (12n846)` bounds a locally
flat slice disk in `B⁴`. -/
def InfiniteTopologicalOrder12n846 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ¬ ∃ f : Disk → HalfSpace, SliceDisk m f

theorem infiniteTopologicalOrder12n846_of_kirkLivingston
    (h : ∀ m, 1 ≤ m → KirkLivingston m) : InfiniteTopologicalOrder12n846
```
