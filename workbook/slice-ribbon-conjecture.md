# Attack Plan: The Slice-Ribbon Conjecture

- [Problem setup and core obstacle](#problem-setup-and-core-obstacle)
- [Status as of December 2026](#status-as-of-december-2026)
- [Angle 1: Double branched covers and Donaldson's theorem](#angle-1-double-branched-covers-and-donaldsons-theorem)
- [Angle 2: Homotopy-ribbon and Floer-theoretic ribbon obstructions](#angle-2-homotopy-ribbon-and-floer-theoretic-ribbon-obstructions)
- [Angle 3: Counterexamples via shared 0-surgery and homotopy 4-spheres](#angle-3-counterexamples-via-shared-0-surgery-and-homotopy-4-spheres)
- [Angle 4: Counterexamples via fibered knots and iterated cables](#angle-4-counterexamples-via-fibered-knots-and-iterated-cables)
- [Angle 5: Splitting the conjecture through homotopy-ribbonness](#angle-5-splitting-the-conjecture-through-homotopy-ribbonness)
- [Angle 6: Computational and certificate-driven search](#angle-6-computational-and-certificate-driven-search)
- [Angle 7: Downward closure and confluence](#angle-7-downward-closure-and-confluence)
- [Angle 8: Disks with fibered exteriors](#angle-8-disks-with-fibered-exteriors)
- [Angle 9: Taming the bands of a ribbon disk](#angle-9-taming-the-bands-of-a-ribbon-disk)
- [Angle 10: Doubled disks and Gluck twists](#angle-10-doubled-disks-and-gluck-twists)
- [Summary of angles](#summary-of-angles)
- [Next milestones](#next-milestones)
- [References](#references)

## Problem setup and core obstacle

This workbook entry outlines a multi-angle plan for attacking Fox's
**Slice-Ribbon Conjecture** [1] (introduced in
[Note 0004](../notes/0004/slice-ribbon-conjecture.md)):

```math
K \subset S^3 \text{ is smoothly slice} \iff K \text{ is ribbon}.
```

A knot $`K`$ is *smoothly slice* if it bounds a smoothly embedded disk
$`D \subset B^4`$, and *ribbon* if $`D`$ can be chosen so that the radial
function on $`B^4`$ restricts to a Morse function on $`D`$ with no local maxima
(index-$`2`$ critical points) in the interior. The exterior
$`B^4 \setminus \nu(D)`$ of such a disk has a handle decomposition with only
$`0`$-, $`1`$-, and $`2`$-handles. A knot that bounds a disk with this weaker
property (no $`3`$-handles in the exterior) is called *handle-ribbon*, or
*strongly homotopy-ribbon*. Whether handle-ribbon knots are always ribbon is an
open question [18], so the two notions must be kept apart; see Angle 5.

Because there is no consensus on whether the conjecture is true or false, a
serious attack must work both sides simultaneously: proving
$`\text{slice} \implies \text{ribbon}`$ on structured families, while hunting
for a smoothly slice knot that can be obstructed from being ribbon.

The fundamental obstacle is an **asymmetry of invariants**:

- Nearly all modern concordance invariants—Fox–Milnor [2], Tristram–Levine
  signatures, Casson–Gordon invariants, Heegaard Floer
  $`\tau, \nu, \varepsilon, \Upsilon`$, Rasmussen's $`s`$-invariant, and involutive Heegaard Floer homology—obstruct
  *sliceness* itself. They vanish identically on every smoothly slice knot, so
  they cannot distinguish a hypothetical non-ribbon slice knot from a ribbon
  knot.
- Conversely, proving that a given slice disk can be isotoped to remove all
  local maxima runs directly into the hardest problems of four-dimensional
  handle calculus: trading $`3`$-handles, the Andrews–Curtis conjecture, and
  exotic smooth structures on $`S^4`$.

Each angle below targets a different way around this asymmetry.

## Status as of December 2026

We know of no proof and no counterexample. The facts that shape the plan are:

- **Data.** Among the $`352{,}152{,}252`$ nontrivial prime knots with at most
  $`19`$ crossings, Dunfield and Gong [9] found $`1{,}633{,}786`$ ribbon knots
  and left the smooth sliceness of $`11{,}383`$ knots undecided.
- **The best candidate.** The fibered knot $`18nh_{00000601}`$ (genus $`5`$) is
  slice in $`B^4`$, but no ribbon disk is known. Oliveira-Smith [10] proved that
  it is slice, and also that it is handle-ribbon. A computation in Angle 9
  indicates that one of its handle-ribbon disks is not a ribbon disk with one
  band.
- **The `openai/math` repository** [15] has nothing on slice or ribbon knots,
  but its family 381 (December 4, 2026) claims that exotic $`4`$-spheres exist.
  This matters here, because several routes pass through homotopy $`4`$-spheres.
- **Cinna Davis's proofs** [16] are in combinatorics and number theory, and none
  of them applies here. We borrow their layout: each result keeps its proof, its
  sources, and its finite checks apart.

**How far to trust family 381.** The manuscripts are not refereed. A Lean proof
in the repository covers one statement, that some smooth $`4`$-manifold is
homotopy equivalent but not diffeomorphic to $`S^4`$. We read that statement but
did not build the proof. The results that we use below, on handles and on
knotted spheres, are *not* part of the Lean proof. We mark whatever depends on
them as *conditional*.

### Consequences for this plan

**Lemma 1 (twins are handle-ribbon).** *Let $`K_1`$ be handle-ribbon in $`B^4`$,
and let $`S^3_0(K_1) \cong S^3_0(K_2)`$, preserving orientation. Glue the
exterior of the disk of $`K_1`$ to the trace $`X_0(K_2)`$ to get a homotopy
$`4`$-sphere $`\Sigma`$. Then $`K_2`$ is handle-ribbon in the homotopy ball
$`\Sigma \setminus B^4`$, and $`\Sigma`$ has a handle decomposition without
$`3`$-handles.*

*Proof.* Let $`W`$ be the exterior of the disk of $`K_1`$. The trace
$`X_0(K_2)`$ is a $`4`$-ball with one $`2`$-handle, so $`\Sigma \setminus B^4`$
is $`W`$ with a $`2`$-handle attached. The core of the $`2`$-handle of the trace
is a disk in $`\Sigma \setminus B^4`$ with boundary $`K_2`$, and its exterior is
$`W`$ again. By assumption $`W`$ has no $`3`$-handles. The sphere $`\Sigma`$ is
$`W`$ with a $`2`$-handle and a $`4`$-handle. $`\square`$

The lemma is elementary, and Oliveira-Smith's result on $`18nh_{00000601}`$ is
an instance. It has two consequences for Angle 3:

- If $`K_1`$ is ribbon and $`\Sigma \cong S^4`$, then $`K_2`$ can never be shown
  to be *not* homotopy-ribbon. An earlier version of this plan proposed exactly
  that.
- *Conditional.* The exotic spheres of [17, Theorem 1.1] need both $`1`$- and
  $`3`$-handles, so they never arise as such a $`\Sigma`$. The invariant that
  detects them is also trivial on every homotopy sphere without $`1`$-handles
  [15, "Gluing, sweep operators and skein width," Theorem 6.9]. Turning
  $`\Sigma`$ upside down shows that it is one of these.

**Proposition 2 (standardness must be used; conditional).** *There is a homotopy
$`4`$-ball $`V`$ in which the unknot is slice, and even homotopy-ribbon, but in
which no knot is handle-ribbon.*

*Proof.* Let $`V`$ be an exotic sphere of [17, Theorem 1.1] without a ball. The
unknot bounds a trivial disk near $`\partial V`$, whose exterior has fundamental
group $`\mathbb{Z}`$, generated by a meridian. If some knot bounded a
handle-ribbon disk in $`V`$, then adding a $`2`$-handle and a $`4`$-handle to
the exterior would give a decomposition of the closed sphere without
$`3`$-handles. $`\square`$

So a proof that slice knots are handle-ribbon has to use that the ball is the
standard $`B^4`$. An argument that works in every homotopy ball, such as one
that only uses $`\pi_1`$ and duality, proves too much.

**Lemma 3 (a link with Wall's D(2) problem).** *Let $`W`$ be the exterior of a
homotopy-ribbon disk in a homotopy $`4`$-ball. Then $`H_i(\widetilde{W}) = 0`$
for $`i \ge 3`$, and $`H^3(W; B) = 0`$ for all local coefficients $`B`$.*

*Proof.* The map $`\pi_1(\partial W) \to \pi_1(W)`$ is onto. Hence
$`H^3(W; B) \cong H_1(W, \partial W; B) = 0`$. With $`G = \pi_1(W)`$ we also
get $`H_3(\widetilde{W}) \cong H^1(W, \partial W; \mathbb{Z}G) = 0`$, and
$`H_4(\widetilde{W}) = 0`$ because $`W`$ has boundary. $`\square`$

These are the hypotheses of Wall's D(2) problem, which asks whether such a
complex is homotopy equivalent to a finite $`2`$-complex. The exterior of a
handle-ribbon disk always is. Family 321 of [15] claims a D(2) counterexample,
so there is no general algebraic reason for homotopy-ribbon disks to be
handle-ribbon. That counterexample is not a disk exterior in any obvious way: it
is detected by a character that is nontrivial on an element of finite order, and
for a disk exterior $`H_1(W) = \mathbb{Z}`$, so no such character exists. One
would need a version with higher-rank representations.

## Angle 1: Double branched covers and Donaldson's theorem

**Goal:** Prove $`\text{slice} \implies \text{ribbon}`$ for structured
topological families (extending Lisca's paradigm [3]), or isolate minimal
anomalies where lattice embeddings do not match ribbon moves.

**Mechanism.** If $`K`$ bounds a smooth slice disk $`D \subset B^4`$, then the
double cover of $`B^4`$ branched along $`D`$ is a smooth rational homology
$`4`$-ball $`W`$ with boundary $`\Sigma_2(K)`$, the double branched cover of
$`S^3`$ along $`K`$. If $`\Sigma_2(K)`$ also bounds a smooth negative-definite
$`4`$-manifold $`X`$ (typically a plumbing along a tree), then gluing $`X`$ to
$`-W`$ yields a closed smooth negative-definite $`4`$-manifold. By Donaldson's
diagonalization theorem, the intersection lattice $`(H_2(X; \mathbb{Z}), Q_X)`$
must embed isometrically into the standard diagonal lattice
$`(\mathbb{Z}^r, -I)`$.

Lisca (2007) [3] classified all embeddings of linear plumbing lattices for
lens spaces, thereby identifying every smoothly slice $`2`$-bridge knot and
verifying directly that each one is ribbon. Subsequent work has applied the
same template to Montesinos knots, $`3`$-braid closures, pretzel knots, and
quasi-alternating families.

**Concrete steps:**

1. **Extend lattice-embedding classifications** to larger families whose double
   branched covers are Seifert fibered spaces or graph manifolds—for example,
   $`4`$-tangle Montesinos knots, alternating knots with a bounded number of
   twist regions, and small arborescent trees.
2. **Pair lattice embeddings with band moves.** For every plumbing lattice
   embedding into $`(\mathbb{Z}^r, -I)`$, check whether the complementary
   rational ball is realized by an explicit ribbon band move on $`K`$. Any
   embedding that survives Donaldson's obstruction (and higher-order
   $`d`$-invariant / linking-form checks) yet admits no matching band move
   becomes a concrete candidate for a non-ribbon slice knot.
3. **Use prime-power branched covers.** When $`\Sigma_2(K)`$ gives no
   obstruction (e.g., for determinant-$`1`$ knots where $`\Sigma_2(K)`$ is a
   homology sphere), pass to $`p^k`$-fold branched covers $`\Sigma_{p^k}(K)`$
   or twisted $`\mathrm{HF}^+`$ / $`d`$-invariants.

**Limitation:** Donaldson's theorem only sees $`\Sigma_2(K)`$ (and hence only
obstructs sliceness, not ribbonness directly). Its power for Slice-Ribbon comes
from *rigidity*: on restricted families, the surviving slice candidates are
rare enough to check for ribbonness by hand or search.

## Angle 2: Homotopy-ribbon and Floer-theoretic ribbon obstructions

**Goal:** Develop and sharpen obstructions that vanish on *ribbon* knots (or
homotopy-ribbon knots) without automatically vanishing on all smoothly slice
knots.

**Mechanism.** Every ribbon knot $`K`$ is ribbon concordant to the unknot
$`U`$. Ribbon concordance imposes far tighter algebraic control than general
smooth concordance:

- **Fundamental group surjectivity.** If $`D \subset B^4`$ is a ribbon disk for
  $`K`$, the inclusion induces a surjection
  $`\pi_1(S^3 \setminus K) \twoheadrightarrow \pi_1(B^4 \setminus D)`$ (the
  definition of *homotopy-ribbon*). Gordon conjectured that ribbon concordance
  is a partial order; Agol (2022) [11] proved this using representation
  varieties into $`SO(N)`$.
- **Floer and Khovanov injectivity.** Zemke (2019) [12] proved that a ribbon
  concordance $`K_0 \le_r K_1`$ induces an injection on knot Floer homology
  $`\widehat{\mathrm{HFK}}(K_0) \hookrightarrow \widehat{\mathrm{HFK}}(K_1)`$
  (with analogous results in Khovanov homology and instanton Floer homology).
  While $`\widehat{\mathrm{HFK}}(U) \cong \mathbb{F}`$ injects into every knot,
  comparing a candidate $`K`$ against *intermediate* knots via ribbon
  concordance—or tracking the induced maps on $`\mathrm{HFK}^-`$ and the
  $`\mathrm{SL}_2(\mathbb{C})`$ character variety—yields genuine constraints
  on ribbon disks.
- **Twisted Alexander polynomials and representation extensions.** For any
  ribbon disk $`D`$, a representation $`\rho : \pi_1(S^3 \setminus K) \to G`$
  that extends over $`\pi_1(B^4 \setminus D)`$ constrains twisted Alexander
  polynomials via a twisted Fox–Milnor factorization, and for ribbon knots the
  surjectivity of $`\pi_1`$ forces the image of $`\rho`$ on the disk exterior
  to coincide with its image on the knot exterior (rather than enlarging inside
  a larger group $`G`$).

**What these tools can see.** They obstruct handle-ribbon disks, not only ribbon
disks. For example, Miller and Zemke [19] proved the injection on knot Floer
homology for strongly homotopy-ribbon concordances. We know of no invariant that
separates ribbon from handle-ribbon knots.

**Concrete steps:**

1. **Test $`\pi_1`$-surjectivity obstructions** (representation-variety
   dimension bounds, $`A`$-polynomials, and metabelian or
   $`\mathrm{SL}_2(\mathbb{C})`$ twisted Alexander polynomials) on candidate slice knots built from Angles 3
   and 4.
2. **Study ribbon-concordance rigidity of cables and satellites.** Determine
   when a satellite operator $`P(K)`$ can be ribbon only if $`P(U)`$ or $`K`$
   satisfies strict Floer-theoretic or genus bounds (combining Zemke's
   injectivity with Miller–Zemke's genus/Alexander-degree constraints).

## Angle 3: Counterexamples via shared 0-surgery and homotopy 4-spheres

**Goal:** Construct a **disproof** of the Slice-Ribbon Conjecture by exhibiting
a knot $`K_2`$ that is *proved* smoothly slice (without building a ribbon disk)
and *obstructed* from being ribbon.

**Mechanism.** Suppose two knots $`K_1`$ and $`K_2`$ have orientation-preserving
homeomorphic $`0`$-surgeries: $`S^3_0(K_1) \cong S^3_0(K_2)`$. If $`K_1`$ is
ribbon (hence slice in $`B^4`$), we can glue the exterior of $`K_1`$'s slice
disk to the $`0`$-trace $`X_0(K_2)`$ along $`S^3_0(K_1) \cong S^3_0(K_2)`$ to
build a smooth homotopy $`4`$-sphere $`\Sigma`$ in which $`K_2`$ bounds a
smooth slice disk. If $`\Sigma`$ is shown to be diffeomorphic to the standard
$`S^4`$ (via Kirby calculus), then $`K_2`$ is **guaranteed to be smoothly slice
in $`B^4`$**—even though the gluing destroys the radial Morse structure and
gives no ribbon disk for $`K_2`$. By Lemma 1, however, $`K_2`$ is always
handle-ribbon. This angle can therefore only separate handle-ribbon knots from
ribbon knots.

This is currently one of the most active counterexample routes in
$`4`$-manifold topology:

- **Gompf, Scharlemann, and Thompson (2010)** [4] linked fibered potential
  counterexamples to the Generalized Property R Conjecture and Andrews–Curtis
  moves.
- **Abe and Tagami (2016)** [6] studied fibered knots with the same
  $`0`$-surgery. They proved that the Slice-Ribbon Conjecture contradicts a
  modified form of the Akbulut–Kirby conjecture, which says that knots with the
  same $`0`$-surgery are concordant. They also gave a fibered potential
  counterexample.
- **Dunfield and Gong (2025)** [9] conducted large-scale searches producing
  slice knots via ribbon concordances and homotopy $`4`$-spheres, and
  **Oliveira-Smith (2026)** [10] proved via handle calculus that a
  Dunfield–Gong homotopy $`4`$-sphere is standard—making the resulting knot
  genuinely smoothly slice in $`B^4`$!

**Concrete steps:**

1. **Generate $`0`$-surgery twins $`(K_1, K_2)`$** using dualizable patterns,
   annulus twists, and RBG-link constructions, choosing $`K_1`$ to be ribbon
   with small fusion number.
2. **Certify standardness of $`\Sigma`$.** Apply automated and human-guided
   Kirby-calculus simplification (handle slides and $`1/2`$-handle
   cancellations, following Oliveira-Smith [10]) to prove
   $`\Sigma \cong S^4`$, certifying that $`K_2`$ is genuinely smoothly slice.
   By Lemma 1, $`\Sigma`$ comes from a link whose $`0`$-surgery is
   $`\#^n (S^1 \times S^2)`$, so this is a case of the Generalized Property R
   problem.
3. **Find an obstruction to being ribbon that handle-ribbon knots can fail.**
   Monodromy, $`\pi_1`$, and Floer injectivity are all blind here: if $`K_2`$ is
   fibered, then so is $`K_1`$, and both have the same closed monodromy. One
   place to look is the group of the disk exterior. For a ribbon disk it has a
   presentation with one more generator than relators, in which every generator
   is a meridian and every relator says that two generators are conjugate. For a
   handle-ribbon disk we only know the count of generators and relators. Such a
   test applies to one disk at a time, so it also needs some control over all
   disks of the knot. Angle 9 carries out a first test of this kind on
   $`18nh_{00000601}`$.

## Angle 4: Counterexamples via fibered knots and iterated cables

**Goal:** Use the extreme rigidity of **fibered** ribbon knots to either refute
the conjecture or uncover new smooth slice obstructions.

**Mechanism.** By a theorem of Casson and Gordon (1983) [13], a fibered knot
$`K`$ with closed monodromy
$`\widehat{\varphi} : \widehat{\Sigma} \to \widehat{\Sigma}`$ is
**homotopy-ribbon** in some homotopy $`4`$-ball if and only if
$`\widehat{\varphi}`$ extends to a homeomorphism of a handlebody $`H`$ bounding
$`\widehat{\Sigma}`$. This is a purely $`3`$-dimensional / mapping-class-group
criterion that directly obstructs *homotopy-ribbonness* without touching
$`4`$-dimensional slice disks! Note that the homotopy ball is not under control.
If exotic $`4`$-balls exist, a monodromy that extends over a handlebody need not
give a slice disk in $`B^4`$.

Using this rigidity, Miyazaki (1994) [14] proved that the $`(2, 1)`$-cable
$`C_{2, 1}(4_1)`$ of the figure-eight knot is **not ribbon**—and in fact not
homotopy-ribbon. (The figure-eight knot is negative amphichiral and has order
$`2`$ in concordance. Cabling does not always destroy ribbonness: if $`K`$ is
ribbon, so is $`C_{2, 1}(K)`$.) For decades, $`C_{2, 1}(4_1)`$ was a leading
candidate counterexample to Slice-Ribbon.

Agol and Ren (2026) [20] made the criterion effective. They gave an algorithm
that finds all knots below a given fibered knot in the order of strongly
homotopy-ribbon concordance, up to homotopy $`S^3 \times I`$. In particular it
decides whether a fibered knot is homotopy-ribbon in a homotopy $`4`$-ball.

Two recent breakthroughs reshaped this front:

- **Dai, Kang, Mallick, Park, and Stoffregen (2024)** [7] proved that
  $`C_{2, 1}(4_1)`$ is **not smoothly slice**, using involutive Heegaard Floer
  homology on its double branched cover—closing the flagship counterexample
  candidate.
- **Hom and Park (2025)** [8] analyzed **iterated cables of fibered knots**,
  extending Miyazaki's ribbon obstructions and mapping out which iterated
  cables remain open for smooth sliceness.

**Concrete steps:**

1. **Probe Hom–Park iterated cables** $`C_{p_k, q_k}(\cdots C_{p_1, q_1}(K))`$
   (where $`K`$ is amphichiral or already slice, e.g., $`K = 4_1`$, $`6_3`$, or
   a slice fibered knot) that are proved non-ribbon by Miyazaki / Hom–Park.
2. **Test involutive and $`\mathrm{Pin}(2)`$-equivariant Floer invariants.**
   Compute the involutive Heegaard Floer local equivalence class of
   $`\Sigma_2`$ (and higher branched covers) for these iterated cables. Either:
   - the involutive invariants obstruct sliceness (ruling out the family and
     strengthening evidence for Slice-Ribbon), or
   - a candidate survives every known smooth slice obstruction and becomes a
     top target for constructing an explicit slice disk (e.g., via Angle 3).
3. **Use Baker's dichotomy [5].** Baker proved that either fibered knots that
   support the tight contact structure are unique in their smooth concordance
   class, or there is a fibered counterexample to Slice-Ribbon. So two distinct
   concordant knots of this kind would refute the conjecture.
4. **Run the Agol–Ren algorithm on the undecided fibered knots.** Table 5 of [9]
   lists $`25`$ fibered knots. Two are settled by now ($`17ns_{29}`$, which is
   $`C_{2, 1}(4_1)`$, and $`18nh_{00000601}`$). The other $`23`$ have genus at
   least $`4`$. Each of them is either not homotopy-ribbon, and then a target
   for slice obstructions or a counterexample, or handle-ribbon in a homotopy
   ball.

## Angle 5: Splitting the conjecture through homotopy-ribbonness

**Goal:** Decompose the conjecture into sharper, structurally distinct questions
along the chain

```math
\text{ribbon} \implies \text{handle-ribbon} \implies \text{homotopy-ribbon}
  \implies \text{smoothly slice} \implies \text{topologically slice}.
```

We already know that the last implication is strict (for instance, the Conway
knot and the untwisted Whitehead double of the trefoil are topologically slice
but not smoothly slice). None of the first three is known to be strict in
$`B^4`$ [18]. Their converses are:

1. **5A**
   ($`\text{smoothly slice} \stackrel{?}{\implies} \text{homotopy-ribbon}`$).
   Does every smoothly slice knot bound *some* smooth disk $`D \subset B^4`$
   with $`\pi_1(S^3 \setminus K) \twoheadrightarrow \pi_1(B^4 \setminus D)`$?
   For fibered knots, the Casson–Gordon criterion (Angle 4) obstructs the
   conclusion, so a counterexample from Angle 4 would refute 5A. Angle 8 proves
   a small case of a weaker statement, in which the homotopy ball may change.
2. **5B**
   ($`\text{homotopy-ribbon} \stackrel{?}{\implies} \text{handle-ribbon}`$). Can
   the $`3`$-handles of the exterior be removed? By Lemma 3 the first
   obstruction is homotopy-theoretic, and an instance of Wall's D(2) problem.
   For fibered knots 5B holds if one allows the homotopy ball to change, because
   the mapping torus of a handlebody has no $`3`$-handles.
3. **5C** ($`\text{handle-ribbon} \stackrel{?}{\implies} \text{ribbon}`$). Is a
   disk whose exterior has no $`3`$-handles isotopic to a ribbon disk, or at
   least replaceable by one? This is close to the Andrews–Curtis and Generalized
   Property R problems. We know of no obstruction for a knot. The meridian test
   in Angle 9 obstructs single disks. All candidates from Angle 3 live here,
   including $`18nh_{00000601}`$.

**Concrete value of the split:** Every obstruction tool should be tagged by the
step it attacks. Casson–Gordon monodromy and twisted Alexander polynomials
attack 5A, and presentations of $`\pi_1(B^4 \setminus D)`$ attack 5B: if the
disk is handle-ribbon, this group has a presentation with one more generator
than relators. The Gluck twist test in Angle 10 attacks 5A and 5B together. The
statements also differ for disks and for knots. *Conditional:* a $`2`$-knot
$`S \subset S^4`$ with group $`\mathbb{Z}`$ that bounds no smooth $`3`$-ball is
claimed in family 381 of [15]. The sum of the trivial disk and $`S`$ is then a
homotopy-ribbon disk for the unknot in $`B^4`$ that is not smoothly isotopic to
the trivial disk. Is it handle-ribbon?

## Angle 6: Computational and certificate-driven search

**Goal:** Build a systematic software pipeline that separates low-complexity
knots into *certified ribbon*, *certified non-slice*, and a small *high-value
watchlist* of unresolved candidates.

**Starting point.** Dunfield and Gong [9] have done this at scale, using more
than $`100`$ CPU-years. Their code, data, and ribbon certificates are public, so
new work should start from their list of $`11{,}383`$ undecided knots rather
than repeat the search.

**Pipeline:**

1. **Algebraic and Floer pre-filtering.** Over knot censuses (e.g., hyperbolic
   knots up to $`19`$ crossings in `SnapPy`, $`0`$-surgery twins from Angle 3,
   and Hom–Park cables from Angle 4), filter out non-slice knots via:
   - Fox–Milnor factorization of $`\Delta_K(t)`$ and square determinant;
   - Tristram–Levine signatures and Casson–Gordon / metabelian obstructions;
   - Knot Floer invariants $`\tau, \nu, \varepsilon`$ (via
     `knot_floer_homology`) and Rasmussen's $`s`$-invariant;
   - Donaldson lattice-embedding tests on $`\Sigma_2(K)`$ (Angle 1).
2. **Automated ribbon-disk discovery.** On surviving knots, run stochastic /
   beam-search / RL-guided band-move searches (in the style of Dunfield–Gong
   [9]) looking for $`1`$-, $`2`$-, or $`3`$-band splits into unlinks
   (verified with `SnapPy` / `Regina` unlink recognition). Every success yields
   an explicit, machine-checkable ribbon certificate (the sequence of band
   attachments and isotopies).
3. **Deep triage on the residual watchlist.** Any knot that is *known* to be
   smoothly slice (via Angle 3) or passes every slice obstruction yet resists
   deep ribbon searches goes straight to:
   - **Monodromy / handlebody extension checks** (if fibered, using `Flipper`
     or train-track algorithms for Angle 4);
   - **Involutive Heegaard Floer** calculations (to detect subtle non-slice
     knots like $`C_{2,1}(4_1)`$);
   - **Kirby-calculus simplification** of the associated homotopy $`4`$-sphere
     (Angle 3).

## Angle 7: Downward closure and confluence

**Goal:** Replace "every slice knot is ribbon" by a statement about the order of
ribbon concordance, and attack that statement with rewriting theory.

Write $`R \ge K`$ if there is a ribbon concordance from $`R`$ down to $`K`$, so
that $`K`$ is ribbon if and only if $`K \ge U`$.

**Observation.** *A knot $`K`$ is slice if and only if $`R \ge K`$ for some
ribbon knot $`R`$.* If $`K`$ is slice, there is a ribbon knot $`J`$ such that
$`K \# J`$ is ribbon [9, Section 2.6], and $`K \# J \ge K`$ because
$`J \ge U`$. Conversely, $`R \ge K`$ makes $`K`$ concordant to a slice knot.
Hence

```math
\text{Slice-Ribbon} \iff
  \text{the set of ribbon knots is closed downward under } \ge.
```

So it suffices to study the knots *below* a known ribbon knot. For a fibered
ribbon knot there are finitely many of them, all fibered, and an algorithm lists
a finite set that contains them [20].

**Confluence.** Let $`\ge_h`$ be strongly homotopy-ribbon concordance in some
homotopy $`S^3 \times I`$. On fibered knots, $`K \ge_h J`$ means that the
monodromy of $`K`$ compresses to that of $`J`$ [20, Theorem 1.7]. The genus
drops at each proper step, so every chain is finite, and Newman's lemma applies:

> *Suppose that any two immediate predecessors of a fibered knot have a common
> lower bound under $`\ge_h`$. Then each fibered knot has exactly one minimal
> predecessor. In particular, if $`K`$ and $`J`$ are fibered, and both $`J`$ and
> $`K \# J`$ are homotopy-ribbon in homotopy balls, then so is $`K`$.*

For the last claim, $`K \# J`$ lies above both $`U`$ and $`K`$. Its only minimal
predecessor is $`U`$, which is then also the minimal predecessor of $`K`$.

The hypothesis is a local question about two compressions of one surface map.
Agol and Ren classify minimal compressions into six forms. This does not yet
make the question finite, because a step between two knots can be a *chain* of
minimal compressions that passes through closed surfaces. For example, the step
from $`K \# -K`$ to $`U`$ first compresses the curve parallel to the boundary
[20, proof of Theorem 1.13]. So one first has to classify the chains that
realize a single step between knots, and then compare pairs of chains.

Agol and Ren also state a partial result: hyperbolic fibered knots of genus at
most $`3`$ that are minimal, and that lie below a common fibered knot, are
equal. In general, Slice-Ribbon implies that a concordance class contains at
most one minimal fibered knot [20, Corollary 1.14]. Two different minimal
fibered knots below a common one would therefore give a counterexample to
Slice-Ribbon or an exotic $`S^3 \times I`$.

**A warning.** Confluence fails if closed components are allowed. The closed
monodromy of $`K \# -K`$ extends over a handlebody, but it also compresses to
a map of two closed surfaces that may not compress any further. The
hypothesis therefore has to be about knots, that is, about connected surfaces
with one boundary circle.

## Angle 8: Disks with fibered exteriors

**Goal:** Prove 5A for fibered knots, up to a change of the homotopy ball. Start
with slice disks whose exterior is itself fibered. For such a disk the problem
is three-dimensional.

The results in this section are ours. We did not find them in the literature,
but they use standard tools, and experts on cobordism of surface automorphisms
(Bonahon [21]) may know them. They have not been refereed or formalized. A
second AI agent checked the proofs and found no error in them.

**Theorem 4.** *Let $`K \subset S^3`$ be a fibered knot of genus $`2`$ with
closed monodromy $`\varphi : F \to F`$. Suppose that $`\varphi`$ extends to a
homeomorphism $`\Phi`$ of a compact connected orientable $`3`$-manifold $`M`$
with $`\partial M = F`$, and that $`\Phi_* - 1`$ maps $`H_1(M; \mathbb{Z})`$
onto itself. Then $`\varphi`$ extends over a handlebody.*

**Corollary 5.** *Let a fibered knot $`K \subset S^3`$ of genus $`2`$ bound a
smooth disk $`D`$ in an integral homology $`4`$-ball, such that the fibration of
the exterior of $`K`$ extends over the exterior of $`D`$. Then $`K`$ is
handle-ribbon in some homotopy $`4`$-ball.*

*Proof of the corollary.* The fiber $`M`$ of the disk exterior has boundary
$`F`$. The exterior has the homology of a circle, and the fibration is an
isomorphism on $`H_1`$, so $`M`$ is connected. The Wang sequence shows that
$`\Phi_* - 1`$ is onto. By Theorem 4 and Casson–Gordon [13], $`K`$ bounds a disk
in a homotopy ball whose exterior is the mapping torus of a handlebody. That
exterior has no $`3`$-handles. $`\square`$

In other words, suppose that a fibered knot of genus $`2`$ is slice but is not
homotopy-ribbon in any homotopy $`4`$-ball. Then the fibration of its exterior
extends over the exterior of no slice disk in $`B^4`$. The corollary does not
prove 5A for the knots that it covers, because Step 5 below does not control the
new homotopy ball. It could be exotic.

**The homology condition is needed over $`\mathbb{Z}`$.** Let $`K`$ be
$`C_{2, 1}(4_1)`$, which has genus $`2`$. Agol and Ren [20, Section 7.1] observe
that its monodromy compresses to a map that swaps two tori and whose square is
$`A^2`$, where

```math
A = \begin{pmatrix} 1 & 1 \cr 1 & 0 \end{pmatrix}.
```

Since $`\det A = -1`$, this map extends over $`T^2 \times I`$. So $`\varphi`$
extends over a $`3`$-manifold $`M`$ with
$`H_1(M) = \mathbb{Z}^2 \oplus \mathbb{Z}`$. Here $`\Phi_*`$ acts by $`A`$ on
the first summand and reverses the second modulo the first, and the cokernel of
$`\Phi_* - 1`$ has order $`|\det(A - 1)| \cdot 2 = 2`$. This is the rational
picture of a knot that is rationally slice but, by Miyazaki, not
homotopy-ribbon.

### Two lemmas

We use one algebraic fact throughout. Let $`\alpha`$ be an automorphism of a
finitely generated abelian group $`G`$ such that $`\alpha - 1`$ is onto. Then
$`\alpha - 1`$ is bijective on $`G`$, on every quotient by an invariant
subgroup, and hence on every invariant subgroup. Call this **(∗)**.

**Lemma 6 (tree lemma).** *Let $`\gamma`$ be an automorphism of a finite
connected graph $`\Gamma`$ that fixes a vertex. If $`\gamma - 1`$ is onto on
$`H_1(\Gamma; \mathbb{Z})`$, then $`\Gamma`$ is a tree.*

*Proof.* Let the vertex orbits have sizes $`1 = v_0, v_1, \dots, v_m`$. Let the
edge orbits have sizes $`e_j`$, and call an orbit *flipped* if a power of
$`\gamma`$ reverses one of its edges. The cellular chain complex gives

```math
\det(x - \gamma \mid H_1(\Gamma)) =
  \frac{\prod_{\text{unflipped}} (x^{e_j} - 1) \prod_{\text{flipped}} (x^{e_j} + 1)}
       {\prod_{i = 1}^{m} (x^{v_i} - 1)}.
```

At $`x = 1`$ the value must be $`\pm 1`$, so there are exactly $`m`$ unflipped
orbits, and $`2^{f} \prod e_j = \prod_{i \ge 1} v_i`$, where $`f`$ is the number
of flipped orbits. A flipped edge joins two vertices of the same orbit. The
unflipped orbits therefore connect the $`m + 1`$ vertex orbits, and they form a
tree. Root it at the fixed vertex. The orbit of the edge above the $`i`$-th
vertex orbit maps onto that vertex orbit, so its size is at least $`v_i`$.
Equality holds everywhere, and $`f = 0`$. So $`\Gamma`$ has one edge fewer than
it has vertices. $`\square`$

The fixed vertex is needed. The theta graph has an automorphism of order $`6`$
that swaps its vertices, with determinant $`1`$.

**Lemma 7 (torus lemma).** *Let $`Q`$ be a compact orientable $`3`$-manifold
with $`\partial Q`$ a torus $`T`$, let $`c \subset T`$ be an essential simple
closed curve, and let $`g`$ be an orientation-preserving homeomorphism of $`Q`$
with $`g(c) = \pm c`$. If $`g_* - 1`$ is onto on
$`H_1(Q; \mathbb{Z}) / \langle c \rangle`$, then $`g`$ acts on $`H_1(T)`$ as
$`1`$ or as $`-1`$.*

*Proof.* Let $`\lambda`$ be a primitive generator of the kernel of
$`H_1(T; \mathbb{Q}) \to H_1(Q; \mathbb{Q})`$, which has rank one. Then
$`g \lambda = \pm \lambda`$. Let $`g c = \varepsilon c`$. If
$`\lambda \ne \pm c`$, then $`g`$ preserves two different lines and has
determinant $`1`$, so it acts as $`\varepsilon`$. Suppose that
$`\lambda = \pm c`$. Then $`c`$ has finite order in $`H_1(Q)`$. Choose
$`\mu \in H_1(T)`$ that meets $`c`$ once, so that
$`g \mu = \varepsilon \mu + k c`$. In the free group
$`V = (H_1(Q) / \langle c \rangle) / \text{torsion}`$, the image of $`\mu`$ is
nonzero, and $`g`$ multiplies it by $`\varepsilon`$. By (∗), $`g - 1`$ is
bijective on $`V`$, so $`\varepsilon = -1`$. It is also bijective on the nonzero
free group $`\ker(g + 1) \subset V`$, where it is multiplication by $`-2`$. This
is a contradiction. $`\square`$

### Proof of Theorem 4

Maps are considered up to isotopy. Since $`\Delta_K(1) = \pm 1`$, the map
$`\varphi_* - 1`$ is bijective on $`H_1(F; \mathbb{Z})`$.

**Step 1: $`M`$ is irreducible.** Write $`M = M_0 \# M_1`$, where $`M_0`$ is
irreducible and contains $`F`$. After composing $`\Phi`$ with slide
homeomorphisms that fix $`F`$, we may assume that it preserves the splitting
[22, Lemma 1.2]. Slides preserve the subgroup $`H_1(M_0) \subset H_1(M)`$ and
act trivially on it. By (∗) the homology condition passes to $`M_0`$.

**Step 2: compress.** Let $`C \subset M`$ be the characteristic compression body
of $`F`$, which is unique up to isotopy [21], so that $`\Phi(C) = C`$. The
components $`N_j`$ of the rest have incompressible boundary. Collapse $`C`$ and
each $`N_j`$ to a vertex, with one edge for each component of the inner boundary
$`\partial_i C`$. The group $`H_1(M)`$ maps onto $`H_1`$ of this graph, and the
vertex of $`C`$ is fixed. By Lemma 6 each $`N_j`$ has connected boundary.

**Step 3: no tori.** Suppose that some $`\partial N_j`$ is a torus $`T`$, and
let $`\psi`$ be the first return map of $`\Phi`$ on $`T`$. It preserves the line
$`\ker(H_1(T; \mathbb{Q}) \to H_1(N_j; \mathbb{Q}))`$, so both eigenvalues are
the same $`\varepsilon = \pm 1`$. But $`H_1(F)`$ maps onto $`H_1(C)`$, which
contains $`H_1(\partial_i C)`$. On the orbit of $`T`$, the determinant of
$`\Phi_* - 1`$ is $`\pm \det(\psi - 1)`$. By (∗),
$`\det(\psi - 1) = 2 - 2 \varepsilon \in \{0, 4\}`$ would have to be $`\pm 1`$.
Since $`F`$ has genus $`2`$, either $`\partial_i C`$ is empty, and $`M = C`$ is
a handlebody, or $`F`$ is incompressible in $`M`$. Assume the latter.

Let $`P`$ be the union of the $`I`$-bundles over surfaces of negative Euler
characteristic in the characteristic submanifold of $`M`$ (Jaco–Shalen and
Johannson). Its horizontal boundary $`\partial_h P`$ is an essential subsurface
of $`F`$, and $`\chi(F) = -2`$. So either $`P`$ is empty, or it is connected
with a base $`B`$ of Euler characteristic $`-1`$.

**Step 4: $`P`$ is empty.** All other pieces are Seifert fibered or collars, and
meet $`F`$ in annuli, or they are simple and have finite mapping class group by
a theorem of Johannson. So a power $`\varphi^m`$ is a product of powers $`k_i`$
of Dehn twists along disjoint curves $`c_i`$.

*The map $`\varphi`$ is periodic.* If not, take the $`c_i`$ to be its canonical
reduction system, so that all $`k_i \ne 0`$. Disjoint separating curves in genus
$`2`$ are parallel, so if every $`c_i`$ separates, there is only one. Otherwise,
let $`U`$ be the smallest direct summand of $`H_1(F)`$ that contains the classes
of the $`c_i`$. Its rank is $`1`$ or $`2`$, the map $`\varphi`$ has finite order
on it, and $`\det(\varphi - 1 \mid U) = \pm 1`$ by (∗). This excludes rank
$`1`$. In rank $`2`$ it forces order $`6`$, so there are three nonseparating
curves, which $`\varphi`$ permutes cyclically, and no others. In both cases
$`\varphi`$ permutes the $`c_i`$ transitively, so all $`k_i`$ are equal. By
McCullough [22], the extension of $`\varphi^m`$ over $`M`$ makes it a product of
twists along disjoint annuli and disks in $`M`$ with boundary in the $`c_i`$.
There are no such disks. A twist along an annulus has opposite signs at its two
ends, so $`\sum k_i = 0`$, and all $`k_i`$ vanish. This is a contradiction.

*Periodic maps.* Now $`\varphi`$ has finite order, and its characteristic
polynomial on $`H_1(F)`$ is a product of cyclotomic polynomials with value
$`\pm 1`$ at $`1`$. The candidates are $`\Phi_{10}`$, $`\Phi_{12}`$, and
$`\Phi_6^2`$. The kernel of $`H_1(F; \mathbb{Q}) \to H_1(M; \mathbb{Q})`$ is an
invariant subspace of dimension $`2`$, which leaves $`\Phi_6^2`$. So $`\varphi`$
has order $`6`$. Counting the fixed points of its powers shows that the quotient
is a sphere with cone points of orders $`2, 2, 3, 3`$, and that the rotation
data are $`3, 3, 2, 4 \in \mathbb{Z}/6`$. Such a map is unique up to conjugation
and the choice of generator. It is the closed monodromy of $`3_1 \# -3_1`$,
which extends over (fiber of $`3_1`$) $`\times I`$, a handlebody.

**Step 5: $`P`$ is not empty.** If $`B`$ is closed, then $`M`$ is a twisted
$`I`$-bundle over a nonorientable surface. Then $`H_1(M)`$ has torsion subgroup
$`\mathbb{Z}/2`$, where $`\Phi_* - 1 = 0`$, which contradicts (∗).

So $`B`$ has boundary, and the rest of $`F`$ consists of annuli. Let $`Q_j`$ be
the components of $`M \setminus P`$. They meet $`P`$ in the vertical annuli over
$`\partial B`$, and every component of $`\partial Q_j`$ is a torus that contains
such an annulus, because $`F`$ is connected. Form the graph with a vertex for
$`P`$, a vertex for each $`Q_j`$, and an edge for each vertical annulus. The
vertex of $`P`$ is fixed, so by Lemma 6 the graph is a tree, and each $`Q_j`$
meets $`P`$ in a single annulus $`a_j`$ with core $`c_j`$. In particular
$`\partial Q_j`$ is connected. Let $`g`$ be the first return map on $`Q_j`$. The
group $`H_1(M)`$ maps onto
$`H_1(M, P) = \bigoplus_j H_1(Q_j) / \langle c_j \rangle`$, so $`g`$ satisfies
the hypothesis of Lemma 7. Hence $`g = \pm 1`$ on $`H_1(\partial Q_j)`$, and it
preserves every slope.

Choose a slope on $`\partial Q_j`$ that meets $`c_j`$ once, carry it around the
orbit of $`Q_j`$ by $`\Phi`$, and replace each $`Q_j`$ by a solid torus with
this meridian. The map on the boundary extends over the solid tori. Each solid
torus is a collar of its annulus $`a_j`$, so the new manifold is homeomorphic to
$`P`$. Its boundary is still $`F`$, with the map $`\varphi`$. Since
$`\partial B`$ is not empty, $`P`$ is a handlebody. $`\blacksquare`$

**Finite checks.** The script
[`check_fibered_disks.py`](../scripts/0004/check_fibered_disks.py) tests Lemma 6
on $`39{,}108`$ small graphs with an automorphism. Only $`167`$ of them satisfy
the hypothesis, and all of those are trees. It also recomputes the arithmetic in
Lemma 7, in Step 4, and in the example of $`C_{2, 1}(4_1)`$. These checks
support the proof but do not replace it.

### What is missing

- **Higher genus.** Steps 1 to 3 rule out torus components in every genus. Step
  5 works in every genus if $`F`$ is incompressible in $`M`$, the bundle $`P`$
  is connected, and $`F \setminus \partial_h P`$ consists of annuli. The open
  cases have several $`I`$-bundle pieces, or pieces $`Q_j`$ with boundary of
  higher genus, where the cores of the attaching annuli must stay primitive.
  Step 4 also uses genus $`2`$, for the list of reducing curves and of periodic
  maps.
- **Control of the homotopy ball.** To prove a case of 5A itself, one has to
  show that the new ball is the standard $`B^4`$.
- **Disks whose exterior is not fibered.** This is the main gap between Theorem
  4 and 5A. The infinite cyclic cover of the exterior still satisfies
  three-dimensional Poincaré duality over a field, which is the setting of
  Casson and Gordon's loop theorem [13].
- **The census has no test case.** The only undecided genus-$`2`$ fibered knot
  in [9, Table 5] was $`C_{2, 1}(4_1)`$. Genus $`4`$ is the first useful case,
  with $`20`$ knots.

## Angle 9: Taming the bands of a ribbon disk

**Goal:** Turn the infinite search for a ribbon disk into a finite one, by
reducing every complicated band to a simpler one. For one band on a fibered
knot, most of this is known. It is open for two or more bands. The results
without a citation are ours, and they have not been refereed or formalized.

**Why a plain search cannot prove a "no".** One can list all ribbon disks made
of unit squares in a cubic lattice of size $`N`$. If a knot is ribbon, then some
$`N`$ shows it. If nothing is found at size $`N`$, this says nothing about size
$`N + 1`$, because no bound is known on the complexity of the simplest ribbon
disk [9, Section 2.2]. For the unknot there is such a bound: Dynnikov proved
that a grid diagram of the unknot can be simplified without ever making it
larger [23]. The question is what could play this role for ribbon disks.

We describe a ribbon disk with $`n + 1`$ minima by $`n`$ bands attached to
$`K`$. Surgery along all the bands gives the unlink with $`n + 1`$ components.

### The number of windings

**Proposition 8.** *Let a band $`b`$ turn the knot $`K`$ into a link $`L`$ with
two components. Let $`c`$ be an unknotted circle in the complement of
$`K \cup b`$ such that twisting along $`c`$ does not change $`K`$, for example a
circle around one strand of $`K`$ and one strand of $`b`$. Let $`L_n`$ be the
link obtained from the band that is twisted $`n`$ times along $`c`$. If
$`L \cup c`$ is hyperbolic, then $`L_n`$ is an unlink for at most two values of
$`n`$, and two such values are consecutive.*

*Proof.* The exterior of $`L_n`$ is the Dehn filling of the exterior of
$`L \cup c`$ along the slope $`-1/n`$ on the torus around $`c`$. The exterior of
an unlink with at least two components is reducible. By Gordon and Luecke [24],
two reducible fillings have distance at most $`1`$, and the distance of $`-1/m`$
and $`-1/n`$ is $`|m - n|`$. $`\square`$

So the number of times that a band winds around a fixed circle is not a problem.
The problem is the infinite number of circles.

### One band

**Proposition 9.** *Let $`K`$ be a fibered knot of genus $`g \ge 1`$ with fiber
$`F`$. Let $`\widehat{\varphi} : \widehat{F} \to \widehat{F}`$ be its closed
monodromy. Let $`D`$ be a ribbon disk for $`K`$ with one band $`b`$.*

1. *The band $`b`$ can be isotoped into $`F`$.*
2. *The exterior of $`D`$ fibers over the circle, and the fiber is a handlebody
   $`H`$ with $`\partial H = \widehat{F}`$.*
3. *Let $`a \subset F`$ be parallel to one of the two components of
   $`\partial(F \setminus b)`$. Then all the curves $`\widehat{\varphi}^n(a)`$
   bound disks in $`H`$, the group $`\pi_1(H)`$ is the quotient of
   $`\pi_1(\widehat{F})`$ by these curves, and $`a`$ does not separate
   $`\widehat{F}`$.*

*Proof.* Parts 1 and 2 are due to Miller [25, Corollary 1.13]. Part 1 rests on a
theorem of Scharlemann and Thompson [26]: if surgery along a band raises the
maximal Euler characteristic $`\chi`$ of a Seifert surface without closed
components, then the band can be isotoped into a Seifert surface that is maximal
for the original link. Here $`\chi`$ goes from $`1 - 2g`$ to $`2`$, and $`F`$ is
the only maximal surface of $`K`$.

For part 3, let $`W`$ be the exterior of $`D`$, and let $`L_1 \cup L_2`$ be the
unlink $`\partial(F \setminus b)`$. In the complement of $`K \cup b`$ the curve
$`a`$ is a parallel copy of $`L_1`$ with framing $`-\mathrm{lk}(L_1, L_2) = 0`$.
So $`a`$ bounds a disk in the complement of the unlink, and it is trivial in
$`\pi_1(W)`$.

Let $`\alpha`$ be the core of $`b`$. Moving down past $`b`$ attaches a
$`2`$-handle to the exterior of $`K`$. Its attaching circle $`\gamma`$ is the
boundary of a thin disk that is normal to $`F`$ and contains $`\alpha`$. Seen
from the boundary, the two minima only add handles of index $`3`$ and $`4`$.
Hence
$`\pi_1(W) = \pi_1(S^3 \setminus K) / \langle\langle \gamma \rangle\rangle`$.
The circle $`\gamma`$ consists of two parallel copies of $`\alpha`$ on the two
sides of $`F`$, joined around $`K`$. Write $`a = \alpha \cup \delta`$ with
$`\delta`$ parallel to an arc of $`K`$. Modulo $`a`$, we can replace both copies
of $`\alpha`$ by copies of $`\delta`$, and $`\gamma`$ becomes a circle that
bounds a disk in the torus around $`K`$. The other component $`L_2`$ is trivial
for the same reason as $`L_1`$, and so is the longitude of $`K`$. Therefore
$`\pi_1(W) = \pi_1(S^3_0(K)) / \langle\langle a \rangle\rangle`$. The kernel of
the map to $`\mathbb{Z}`$ is $`\pi_1(H)`$, which gives the formula. The curves
bound disks by Dehn's lemma. If $`a`$ separated $`\widehat{F}`$, then $`H_1(H)`$
would have rank $`2g`$ instead of $`g`$. $`\square`$

So one band leads to one curve on a surface of genus $`g`$, and this curve
determines the exterior of the disk. Every candidate for $`H`$ is an extension
of the closed monodromy over a handlebody. If the monodromy is pseudo-Anosov, it
has only finitely many minimal compressions (Casson and Long [27]), and Agol and
Ren [20] list the minimal compressions of every surface homeomorphism up to
symmetry. An extension over a handlebody is a chain of minimal compressions. The
later steps of a chain can have infinitely many symmetries, so it is not
automatic that the list of extensions is finite.

**Corollary 10 (meridian test).** *Let $`W`$ be the exterior of a ribbon disk
for $`K`$ with one band. Then $`\pi_1(W)`$ is generated by two conjugates of the
meridian of $`K`$. In particular, every quotient of $`\pi_1(W)`$ in which the
meridian has order $`2`$ is a dihedral group or has order $`2`$.*

*Proof.* $`W`$ has one $`0`$-handle, two $`1`$-handles, and one $`2`$-handle.
The $`1`$-handles come from the minima and represent meridians. Two elements of
order $`2`$ generate a dihedral group. $`\square`$

The test does not mention the band at all, so one finite group can rule out
infinitely many bands.

### The test on the best candidate

Let $`K = 18nh_{00000601}`$, let $`J`$ be its ribbon twin, and let $`Z`$ be
their common $`0`$-surgery. We start from the link of [9, Table 11] that defines
both knots.

**Computation 11.** *The knot $`J`$ has a ribbon disk with a single band, which
has no twists and crosses no strand of a certain diagram with $`31`$ crossings.
Let $`W`$ be its exterior. By Lemma 1, $`W`$ is also the exterior of a
handle-ribbon disk $`D`$ for $`K`$ in a homotopy ball. The group $`\pi_1(W)`$
maps onto a group of order $`160`$ such that the meridian of $`K`$ has order
$`2`$. So $`D`$ is not a ribbon disk with one band. If $`D`$ is ribbon, it has
at least three minima.*

- The group of order $`160`$ is an extension of the dihedral group of order
  $`10`$ by $`(\mathbb{Z}/2)^4`$. Two conjugates of the meridian generate at
  most $`10`$ elements of it, and three can generate all of it.
- The meridian of $`J`$ has no such map, as Corollary 10 demands.
- $`Z`$ is hyperbolic, and its only nontrivial isometry reverses the
  orientation. So there are two ways to glue $`W`$ to $`Z`$. The result is the
  same for both. The band relation of each gluing also holds in all $`15`$
  transitive quotients of degree at most $`7`$ of the other, so the two may be
  the same extension.

The script [`check_one_band.py`](../scripts/0004/check_one_band.py) repeats the
computation with SnapPy [28]. The step that writes the band of $`J`$ in terms of
the meridian of $`K`$ uses hyperbolic structures in floating-point arithmetic.
It is strong evidence, but not a rigorous proof. The finite group theory is
exact.

**What this does not show.** It concerns the disks with this exterior, and not
all disks of $`K`$. Nor do we know whether $`D`$ is the disk of Oliveira-Smith
[10], because $`J`$ may have several ribbon disks.

**How to rule out every ribbon disk with one band.** Use Proposition 9. List the
extensions of the closed monodromy of $`K`$ over handlebodies, and apply the
meridian test to each. Two facts help. First, $`Z`$ is hyperbolic, so the closed
monodromy is pseudo-Anosov. Second, $`\Delta_K(t)`$ is $`f(t) f(t^{-1})`$ up to
units, where $`f(t) = t^5 - 2t^4 + t^3 - 1`$ is irreducible and differs from its
reciprocal. So the kernel of
$`H_1(\widehat{F}; \mathbb{Q}) \to H_1(H; \mathbb{Q})`$ is one of only two
subspaces. The extension above realizes one of them.

### Two or more bands

The theorem of Scharlemann and Thompson needs $`\chi`$ to go up, and with
several bands it can first go down.

**Proposition 12.** *Let $`K`$ be a fibered knot of genus $`g`$ with a ribbon
disk that has two bands $`b_1`$ and $`b_2`$. Let $`L_i`$ be the result of
surgery on $`K`$ along $`b_i`$ alone.*

1. *The band $`b_2`$ can be isotoped into a maximal Seifert surface of $`L_1`$,
   and $`b_1`$ into one of $`L_2`$.*
2. *If $`\chi(L_i) \ge 2 - 2g`$, then $`b_i`$ can be isotoped into the fiber of
   $`K`$.*

*Proof.* We have $`\chi(L_i) \le 2`$, and the unlink with three components has
$`\chi = 3`$. Apply [26] to the second band for part 1, and to the first band
for part 2. $`\square`$

The isotopies in the two parts can disturb the other band, so the proposition
does not put both bands in good position at once. This is the missing reduction
step. Miller [25, Theorem 1.7] shows what it would give: if all the bands can be
made disjoint and transverse to the fibration at the same time, then the
exterior of the disk is fibered by handlebodies.

> **Question 13.** *Let $`K`$ be a fibered knot. Can the bands of every ribbon
> disk for $`K`$ be made transverse to the fibration, possibly after sliding
> bands over each other?*

A positive answer would put all ribbon disks of $`K`$, and not only those with
one band, on the list of extensions of the closed monodromy. The first case to
study is two bands with $`\chi(L_1)`$ and $`\chi(L_2)`$ both at most $`-2g`$.

## Angle 10: Doubled disks and Gluck twists

**Goal:** Test a slice disk by gluing two copies of it to a knotted sphere. The
test asks whether a certain homotopy $`4`$-sphere is standard. Every
handle-ribbon disk in $`B^4`$ passes it, so it is aimed at 5A and 5B, and it
cannot help with 5C. The results without a citation are ours, and they have not
been refereed or formalized.

**Mechanism.** Let $`S`$ be a $`2`$-sphere in a $`4`$-manifold with a
neighborhood $`S^2 \times D^2`$. The *Gluck twist* along $`S`$ removes this
neighborhood and glues it back by the map
$`(x, \theta) \mapsto (r_\theta(x), \theta)`$ of $`S^2 \times S^1`$, where
$`r_\theta`$ is the rotation of $`S^2`$ by the angle $`\theta`$ about a fixed
axis [29]. Two such twists cancel, because
$`\pi_1(\mathrm{SO}(3)) = \mathbb{Z}/2`$. A Gluck twist of $`S^4`$ is a homotopy
$`4`$-sphere, and it is an open question whether it is always $`S^4`$ [30].

Let $`D`$ be a slice disk for $`K`$ in a homotopy $`4`$-ball $`B`$, with
exterior $`W`$. The double $`B \cup -B = \partial(B \times I)`$ contains the
sphere $`D \cup -D`$. Let $`G(D)`$ be the Gluck twist of the double along this
sphere. Let $`C_m`$ be $`W`$ with a $`2`$-handle attached along a meridian of
$`K`$ with framing $`m`$, where $`C_0 = B`$. Then:

- $`C_m`$ is contractible, and its boundary is the surgery $`S^3_{-1/m}(K)`$.
- The double of $`C_m`$ is $`B \cup -B`$ if $`m`$ is even, and $`G(D)`$ if $`m`$
  is odd [31, Remark 2.1]. Indeed, the double bounds $`C_m \times I`$, which is
  $`W \times I`$ with a $`5`$-dimensional $`2`$-handle, and the framing of such
  a handle only matters modulo $`2`$.

**Proposition 14 (handle-ribbon disks pass).** *If $`D`$ is handle-ribbon in
$`B`$, then $`G(D) \cong B \cup -B`$. In particular, $`G(D) \cong S^4`$ for
every handle-ribbon disk in $`B^4`$.*

*Proof.* Let $`Q`$ be the union of the $`0`$- and $`1`$-handles of
$`W \times I`$, and let $`\alpha : \pi_1(W) \to \mathbb{Z}/2`$ send the meridian
to $`1`$. A $`1`$-handle of $`Q`$ is $`I \times B^4`$. Twist it by a full
rotation of $`B^4`$, which generates $`\pi_1(\mathrm{SO}(4)) = \mathbb{Z}/2`$,
whenever $`\alpha`$ is $`1`$ on it. This gives a diffeomorphism $`g`$ of $`Q`$
that induces the identity on $`\pi_1(Q)`$. It changes the framing of a circle
$`c \subset \partial Q`$, relative to a fixed trivialization of the tangent
bundle of $`Q`$, by $`\alpha(c)`$.

The attaching circles of the $`2`$-handles are trivial in $`\pi_1(W)`$, so $`g`$
preserves their framings. It moves them to homotopic circles in $`\partial Q`$,
because $`\pi_1(\partial Q) = \pi_1(Q)`$. Homotopic families of disjoint circles
in a $`4`$-manifold are isotopic. Hence $`g`$ extends to a diffeomorphism of
$`W \times I`$. Since $`W`$ has no $`3`$-handles, we have
$`\pi_1(\partial(W \times I)) = \pi_1(W)`$, and the same argument applies to the
meridian. Now $`\alpha`$ is $`1`$, so $`g`$ carries the meridian to itself with
the other framing. So $`g`$ extends to a diffeomorphism from $`C_0 \times I`$ to
$`C_1 \times I`$. Their boundaries are $`B \cup -B`$ and $`G(D)`$. $`\square`$

For ribbon disks in $`B^4`$ this is Gluck's theorem on ribbon $`2`$-knots [29,
30], and Larson and Meier [32, Remark 4.7] cover fibered homotopy-ribbon disks.
We did not find the general case in the literature. The proof breaks down for
disks with $`3`$-handles in the exterior, because $`g`$ may change their
attaching spheres.

**Corollary 15 (a version for knots).** *Let $`K`$ be slice in $`B^4`$. Then
$`S^3_{1/m}(K)`$ embeds smoothly in $`S^4`$ for every even $`m`$. If $`K`$ is
handle-ribbon in $`B^4`$, this holds for every $`m`$.*

*Proof.* The surgery $`S^3_{1/m}(K)`$ lies in the double of $`C_{-m}`$, which is
$`S^4`$ for even $`m`$ and $`G(D)`$ for odd $`m`$. $`\square`$

Kim [31, Corollary 1.3] proved the second part for ribbon knots, and asks
whether it holds for all slice knots [31, Question 1.4]. So a slice knot $`K`$
for which some $`S^3_{1/m}(K)`$ does not embed in $`S^4`$ would refute the
Slice-Ribbon Conjecture. Unlike the test in Angle 9, this one does not depend on
the disk.

### What the test can and cannot do

- **It says nothing about $`18nh_{00000601}`$.** This knot is handle-ribbon in
  $`B^4`$, so it passes the version for knots. The same holds for every
  candidate from Angle 3 whose homotopy $`4`$-sphere is standard, by Lemma 1.
- **Passing proves nothing.** Let $`S`$ be the spun trefoil, and remove a small
  ball around a point of $`S`$ from $`S^4`$. What is left of $`S`$ is a slice
  disk for the unknot, and the group of its exterior is the trefoil group. The
  group $`\mathbb{Z}`$ does not map onto it, so the disk is not even
  homotopy-ribbon. But its double is the ribbon $`2`$-knot $`S \# -S`$, so it
  passes.
- **Failing would be hard to detect.** A failure would be an exotic
  $`4`$-sphere, and no Gluck twist of $`S^4`$ is known to be one. For odd $`m`$,
  the surgery $`S^3_{1/m}(K)`$ embeds in the homotopy $`4`$-sphere $`G(D)`$, so
  an obstruction must be able to tell homotopy $`4`$-spheres apart. Rasmussen's
  $`s`$-invariant cannot do this here: it vanishes on every knot that is slice
  in a Gluck twist of $`S^4`$ [33, Corollary 1.13].
- **The claimed exotic spheres are no failures.** *Conditional.* A Gluck twist
  of $`S^4`$ becomes standard after a connected sum with $`\mathbb{CP}^2`$, for
  either orientation [33]. Akhmedov and Park [34, Corollary 2] deduce from [17]
  that the exotic spheres of [17, Theorem 1.1] do not. So none of them is a
  Gluck twist of $`S^4`$.
- **It is open even for the unknot.** As above, every $`2`$-knot $`S`$ gives a
  slice disk for the unknot with double $`S \# -S`$. Gabai, Naylor, and Schwartz
  [30, Theorem 4.3] proved that this disk passes if $`S`$ is a union of two
  ribbon disks, one of which becomes trivial after a single band pass.

> **Question 16.** *Does every slice disk $`D \subset B^4`$ satisfy
> $`G(D) \cong S^4`$?*

A positive answer would also answer Kim's question, and it would show that this
test is useless. A negative answer for one disk would show that this disk is not
handle-ribbon, but the knot could still have another disk that is. The first
case to study is a disk with one local maximum. Its exterior has a single
$`3`$-handle, and the five-dimensional handle cancellation of [30] is a natural
tool.

## Summary of angles

| Angle | Direction | Target class | Primary tools | Main bottleneck |
| :---- | :-------- | :----------- | :------------ | :-------------- |
| 1. Branched covers | Prove | Alternating, Montesinos, arborescent | Donaldson's theorem, lattice embeddings | Needs negative-definite plumbing; doesn't obstruct ribbonness alone |
| 2. Ribbon obstructions | Both | General / satellite knots | Ribbon concordance, $`\widehat{\mathrm{HFK}}`$, $`\mathrm{SL}_2(\mathbb{C})`$ | Most obstructions are weak for $`U \le_r K`$ |
| 3. Shared $`0`$-surgery | Disprove (5C only) | $`0`$-surgery twins of ribbon knots | Dualizable patterns, Kirby calculus | Twins are always handle-ribbon (Lemma 1), and nothing obstructs ribbon from there |
| 4. Fibered & cables | Disprove / test | Iterated cables of fibered knots | Casson–Gordon monodromy, involutive HF | Involutive HF keeps killing candidates (e.g., $`C_{2,1}(4_1)`$) |
| 5. Homotopy-ribbon split | Structural | General knots | $`\pi_1`$-surjectivity, D(2) problem, handle calculus | 5C hits Andrews–Curtis / Property R barriers |
| 6. Computational search | Both | Census knots, twins, cables | `SnapPy`, `Regina`, band-move search | Finding high-fusion-number ribbon disks vs. true non-ribbonness |
| 7. Downward closure | Prove | Knots below fibered ribbon knots | Compressions of monodromies, Newman's lemma | Local confluence of minimal compressions |
| 8. Fibered disks | Prove 5A up to the choice of homotopy ball | Fibered knots, disks with fibered exterior | Characteristic submanifolds, homology | Higher genus, and disks whose exterior does not fiber |
| 9. Taming bands | Disprove, one number of bands at a time | Fibered handle-ribbon knots | Bands in the fiber, finite quotients | Listing all handlebody extensions; two or more bands (Question 13) |
| 10. Doubled disks | Disprove (5A and 5B only) | Slice disks with local maxima | Gluck twists, $`5`$-dimensional handles | A failure is an exotic $`4`$-sphere, and no known invariant detects one of this kind |

## Next milestones

Ranked by tractability:

1. **Rule out all ribbon disks with one band for $`18nh_{00000601}`$.** One
   extension of its closed monodromy is done (Computation 11). What remains is
   to list the others, with the algorithm of Casson–Long and Agol–Ren, and to
   apply the meridian test to each. A second task is to make the numerical step
   of Computation 11 rigorous.
2. **Have an expert check Theorem 4,** both for correctness and for novelty. The
   steps that lean most on the literature are the characteristic compression
   body in Step 2 and the characteristic submanifold in Steps 4 and 5.
3. **Extend Theorem 4 to genus $`3`$ and $`4`$,** where $`P`$ can have two
   components.
4. **Classify the chains of compressions** that realize one step between fibered
   knots (Angle 7). Then test local confluence on pairs of chains, starting with
   compressions inside periodic pieces.
5. **Decide the $`23`$ fibered knots** of Angle 4 with the Agol–Ren algorithm.
   We do not know of an implementation. Milestone 1 needs the same code.
6. **Answer Question 13 for two bands.** Without it, the meridian test says
   nothing about ribbon disks with more bands.
7. **Answer Question 16 for disks with one local maximum.** Either answer is
   useful, but it does not bear on the best candidate.
8. **Look for an invariant for 5C** that does not depend on the disk. Without
   one, or a complete list of disks, the Slice-Ribbon Conjecture cannot be
   refuted through Angle 3.

## References

1. Ralph H. Fox, "Some problems in knot theory," in *Topology of 3-Manifolds and
   Related Topics (Proc. The Univ. of Georgia Institute, 1961)*, Prentice-Hall,
   Englewood Cliffs, 1962, 168–176.
2. Ralph H. Fox and John W. Milnor, "Singularities of 2-spheres in 4-space and
   cobordism of knots," *Osaka Journal of Mathematics* **3**(2) (1966), 257–267.
3. Paolo Lisca, "Lens spaces, rational balls and the ribbon conjecture,"
   *Geometry & Topology* **11**(1) (2007), 429–472.
4. Robert E. Gompf, Martin Scharlemann, and Abigail Thompson, "Fibered knots and
   potential counterexamples to the Property 2R and Slice-Ribbon Conjectures,"
   *Geometry & Topology* **14**(4) (2010), 2305–2347.
5. Kenneth L. Baker, "A note on the concordance of fibered knots," *Journal of
   Topology* **9**(1) (2016), 1–4.
6. Tetsuya Abe and Keiji Tagami, "Fibered knots with the same 0-surgery and the
   slice-ribbon conjecture," *Mathematical Research Letters* **23**(2) (2016),
   303–323.
7. Irving Dai, Sungkyung Kang, Abhishek Mallick, JungHwan Park, and Matthew
   Stoffregen, "The (2,1)-cable of the figure-eight knot is not smoothly slice,"
   *Inventiones Mathematicae* **238**(2) (2024), 371–390.
8. Jennifer Hom and JungHwan Park, "Ribbon knots and iterated cables of fibered
   knots," preprint (2025),
   [arXiv:2507.20455](https://arxiv.org/abs/2507.20455).
9. Nathan M. Dunfield and Sherry Gong, "Ribbon concordances and slice
   obstructions: experiments and examples," preprint (2025),
   [arXiv:2512.21825](https://arxiv.org/abs/2512.21825).
10. Trevor Oliveira-Smith, "A Dunfield–Gong 4-sphere is standard," preprint
    (2026), [arXiv:2603.23717](https://arxiv.org/abs/2603.23717).
11. Ian Agol, "Ribbon concordance of knots is a partial ordering,"
    *Communications of the American Mathematical Society* **2** (2022), 374–379.
12. Ian Zemke, "Knot Floer homology obstructs ribbon concordance," *Annals of
    Mathematics* **190**(3) (2019), 931–947.
13. Andrew J. Casson and Cameron McA. Gordon, "A loop theorem for duality spaces
    and fibred ribbon knots," *Inventiones Mathematicae* **74**(1) (1983),
    119–137.
14. Katura Miyazaki, "Nonsimple, ribbon fibered knots," *Transactions of the
    American Mathematical Society* **341**(1) (1994), 1–44.
15. OpenAI, *Mathematics manuscript collection*, GitHub repository
    [openai/math](https://github.com/openai/math) (2026), families 321 and 381.
    Not refereed.
16. Cinna Davis, *Solved conjectures in combinatorics and number theory*, GitHub
    repository
    [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures)
    (2026).
17. OpenAI, "Exotic four-spheres detected by Khovanov homology," manuscript in
    [15] (December 4, 2026). Not refereed.
18. Maggie Miller and Alexander Zupan, "Equivalent characterizations of
    handle-ribbon knots," preprint (2020),
    [arXiv:2005.11243](https://arxiv.org/abs/2005.11243).
19. Maggie Miller and Ian Zemke, "Knot Floer homology and strongly
    homotopy-ribbon concordances," preprint (2019),
    [arXiv:1903.05772](https://arxiv.org/abs/1903.05772).
20. Ian Agol and Qiuyu Ren, "Ribbon concordance of fibered knots and
    compressions of surface homeomorphisms," preprint (2026),
    [arXiv:2603.10884](https://arxiv.org/abs/2603.10884).
21. Francis Bonahon, "Cobordism of automorphisms of surfaces," *Annales
    scientifiques de l'École Normale Supérieure* (4) **16**(2) (1983), 237–270.
22. Darryl McCullough, "Homeomorphisms which are Dehn twists on the boundary,"
    *Algebraic & Geometric Topology* **6** (2006), 1331–1340.
23. Ivan Dynnikov, "Arc-presentations of links: Monotonic simplification,"
    *Fundamenta Mathematicae* **190** (2006),
    [arXiv:math/0208153](https://arxiv.org/abs/math/0208153).
24. Cameron McA. Gordon and John Luecke, "Reducible manifolds and Dehn surgery,"
    *Topology* **35**(2) (1996), 385–409.
25. Maggie Miller, "Extending fibrations of knot complements to ribbon disk
    complements," *Geometry & Topology* **25**(3) (2021), 1479–1550,
    [arXiv:1811.09639](https://arxiv.org/abs/1811.09639).
26. Martin Scharlemann and Abigail Thompson, "Link genus and the Conway moves,"
    *Commentarii Mathematici Helvetici* **64**(4) (1989), 527–535.
27. Andrew J. Casson and Darren D. Long, "Algorithmic compression of surface
    automorphisms," *Inventiones Mathematicae* **81**(2) (1985), 295–303.
28. Marc Culler, Nathan M. Dunfield, Matthias Goerner, and Jeffrey R. Weeks,
    *SnapPy, a computer program for studying the geometry and topology of
    3-manifolds*, [snappy.computop.org](https://snappy.computop.org).
29. Herman Gluck, "The embedding of two-spheres in the four-sphere,"
    *Transactions of the American Mathematical Society* **104**(2) (1962),
    308–333.
30. David Gabai, Patrick Naylor, and Hannah Schwartz, "Doubles of Gluck twists:
    a five-dimensional approach," *Advances in Mathematics* **480** (2025),
    110455, [arXiv:2307.06388](https://arxiv.org/abs/2307.06388).
31. Min Hoon Kim, "A note on embedding homology 3-spheres in the 4-sphere,"
    *Kyungpook Mathematical Journal* **64**(3) (2024), 505–509,
    [doi:10.5666/KMJ.2024.64.3.505](https://doi.org/10.5666/KMJ.2024.64.3.505).
32. Kyle Larson and Jeffrey Meier, "Fibered ribbon disks," *Journal of Knot
    Theory and Its Ramifications* **24**(14) (2015), 1550066,
    [arXiv:1410.4854](https://arxiv.org/abs/1410.4854).
33. Ciprian Manolescu, Marco Marengon, Sucharit Sarkar, and Michael Willis, "A
    generalization of Rasmussen's invariant, with applications to surfaces in
    some four-manifolds," *Duke Mathematical Journal* **172**(2) (2023),
    231–311, [arXiv:1910.08195](https://arxiv.org/abs/1910.08195).
34. Anar Akhmedov and B. Doug Park, "Homotopy four-spheres, projective planes,
    and circle surgery," preprint (2026),
    [arXiv:2612.08655](https://arxiv.org/abs/2612.08655).
